//! Existential lowering is a final, scope-preserving backend adaptation.

use super::*;
use slang::ast::{CmdKind, Type};

fn assertion(formula: &str) -> Expr {
    let source = format!("method m(y: Int) {{ assert {formula} }}");
    let file = slang::parse_file(&source);
    assert!(file.parse_errors.is_empty(), "{:?}", file.parse_errors);
    assert!(file.tc_errors.is_empty(), "{:?}", file.tc_errors);
    let method = file.methods().into_iter().next().unwrap();
    let CmdKind::Assert { condition, .. } = &method.body.as_ref().unwrap().cmd.kind else {
        panic!("expected an assertion");
    };
    condition.clone()
}

fn assert_no_exists(expr: &Expr) {
    match &expr.kind {
        ExprKind::Quantifier(Quantifier::Exists, _, _) => panic!("unlowered exists: {expr}"),
        ExprKind::Prefix(_, body) | ExprKind::Quantifier(_, _, body) => assert_no_exists(body),
        ExprKind::Infix(left, _, right) => {
            assert_no_exists(left);
            assert_no_exists(right);
        }
        ExprKind::Ite(condition, yes, no) => {
            assert_no_exists(condition);
            assert_no_exists(yes);
            assert_no_exists(no);
        }
        ExprKind::FunctionCall { args, .. } => {
            for argument in args {
                assert_no_exists(argument);
            }
        }
        _ => {}
    }
}

#[test]
fn existential_becomes_negated_universal_with_the_same_binders_and_spans() {
    let original = assertion("exists x: Int :: x > y");
    let ExprKind::Quantifier(Quantifier::Exists, original_vars, original_body) = &original.kind
    else {
        panic!("expected exists");
    };
    let lowered = lower_exists(&original);
    assert_eq!(lowered.span, original.span);
    assert_eq!(lowered.ty, original.ty);
    let ExprKind::Prefix(PrefixOp::Not, universal) = &lowered.kind else {
        panic!("expected outer negation");
    };
    let ExprKind::Quantifier(Quantifier::Forall, variables, negated_body) = &universal.kind else {
        panic!("expected forall");
    };
    assert_eq!(universal.span, original.span);
    assert_eq!(variables[0].name, original_vars[0].name);
    assert_eq!(variables[0].ty, original_vars[0].ty);
    assert_eq!(variables[0].span, original_vars[0].span);
    let ExprKind::Prefix(PrefixOp::Not, body) = &negated_body.kind else {
        panic!("expected inner negation");
    };
    assert_eq!(negated_body.span, original_body.span);
    assert_eq!(body.span, original_body.span);
    assert_eq!(body.to_string(), original_body.to_string());
    assert_eq!(original.to_string(), "exists x: Int :: (x > y)");
}

#[test]
fn nested_quantifiers_and_all_boolean_expression_paths_are_lowered() {
    for formula in [
        "forall x: Int :: exists y: Int :: x == y",
        "exists x: Int :: forall x: Int :: exists y: Int :: x == y",
        "!(exists x: Int :: x > y)",
        "(exists x: Int :: x > y) ==> (exists x: Int :: x < y)",
        "true ? (exists x: Int :: x > y) : (exists x: Int :: x < y)",
    ] {
        let original = assertion(formula);
        let lowered = lower_exists(&original);
        assert_no_exists(&lowered);
        assert_eq!(lowered.span, original.span);
        assert_eq!(lowered.ty, Type::Bool);
        assert_eq!(lower_exists(&lowered).to_string(), lowered.to_string());
    }
}

#[test]
fn function_arguments_are_visited_without_changing_the_resolved_callee() {
    let file = slang::parse_file("function p(b: Bool): Bool { b }");
    assert!(file.parse_errors.is_empty());
    assert!(file.tc_errors.is_empty());
    let function = file.functions().into_iter().next().unwrap();
    let reference = file.get_function_ref(function.name.ident.clone());
    // Construct a Boolean argument directly to exercise the visitor even if
    // source-language contexts restrict quantified function arguments.
    let call = Expr::call(
        function.name.clone(),
        vec![assertion("exists x: Int :: x > y")],
        reference,
    );
    let lowered = lower_exists(&call);
    assert_no_exists(&lowered);
    let ExprKind::FunctionCall {
        function: target,
        args,
        ..
    } = &lowered.kind
    else {
        panic!("expected the original call");
    };
    assert_eq!(target.get().unwrap().name, function.name);
    assert_eq!(args[0].span, assertion("exists x: Int :: x > y").span);
    assert_eq!(lowered.ty, call.ty);
}

#[test]
fn formulas_without_existentials_keep_their_structure() {
    let original = assertion("forall x: Int :: x > y ==> x >= y");
    assert_eq!(lower_exists(&original).to_string(), original.to_string());
}
