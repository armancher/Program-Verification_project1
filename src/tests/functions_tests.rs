//! Structural checks for call-local recursive induction facts before SMT.

use super::*;

fn recursive_facts(body: &str, ensure: &str) -> Vec<Expr> {
    let source =
        format!("function f(x: Int, y: Int): Bool requires x >= 0 ensures {ensure} {{ {body} }}");
    let file = slang::parse_file(&source);
    assert!(file.parse_errors.is_empty(), "{:?}", file.parse_errors);
    assert!(file.tc_errors.is_empty(), "{:?}", file.tc_errors);
    let function = file.functions().into_iter().next().unwrap();
    let mut facts = Vec::new();
    collect_recursive_call_facts(function.body.as_ref().unwrap(), &function, None, &mut facts);
    facts
}

fn implication(expr: &Expr) -> (&Expr, &Expr) {
    let ExprKind::Infix(left, Op::Imp, right) = &expr.kind else {
        panic!("expected an implication, got {expr}");
    };
    (left, right)
}

#[test]
fn conditional_calls_keep_their_own_path_and_instantiated_requirement() {
    let facts = recursive_facts("x == 0 ? f(x, y) : f(y, x)", "result");
    assert_eq!(facts.len(), 2);
    for (fact, guard, requirement, call) in [
        (&facts[0], "(x == 0)", "(x >= 0)", "f(x, y)"),
        (&facts[1], "!(x == 0)", "(y >= 0)", "f(y, x)"),
    ] {
        let (path, guarded) = implication(fact);
        assert_eq!(path.to_string(), guard);
        let (actual_requirement, postcondition) = implication(guarded);
        assert_eq!(actual_requirement.to_string(), requirement);
        assert_eq!(postcondition.to_string(), call);
    }
}

#[test]
fn implication_guards_only_its_right_operand() {
    let facts = recursive_facts("f(x, y) ==> f(y, x)", "result");
    assert_eq!(facts.len(), 2);
    assert_eq!(implication(&facts[0]).0.to_string(), "(x >= 0)");
    let (path, guarded) = implication(&facts[1]);
    assert_eq!(path.to_string(), "f(x, y)");
    assert_eq!(implication(guarded).0.to_string(), "(y >= 0)");
}

#[test]
fn strict_boolean_operators_do_not_add_short_circuit_guards() {
    for operator in ["&&", "||"] {
        let facts = recursive_facts(&format!("f(x, y) {operator} f(y, x)"), "result");
        assert_eq!(facts.len(), 2);
        assert_eq!(implication(&facts[0]).0.to_string(), "(x >= 0)");
        assert_eq!(implication(&facts[1]).0.to_string(), "(y >= 0)");
    }
}

#[test]
fn outer_guards_are_not_captured_by_quantified_call_arguments() {
    for quantifier in ["forall", "exists"] {
        let facts = recursive_facts(
            &format!("x > 0 ==> ({quantifier} x: Int :: f(x, y))"),
            "result",
        );
        assert_eq!(facts.len(), 1);
        let (outer_guard, quantified) = implication(&facts[0]);
        assert_eq!(outer_guard.to_string(), "(x > 0)");
        let ExprKind::Quantifier(Quantifier::Forall, variables, local_fact) = &quantified.kind
        else {
            panic!("expected a universal call fact");
        };
        assert_eq!(variables[0].name.as_str(), "x");
        assert_eq!(implication(local_fact).0.to_string(), "(x >= 0)");
        assert_eq!(implication(local_fact).1.to_string(), "f(x, y)");
    }
}

#[test]
fn instantiated_contract_uses_simultaneous_capture_avoiding_substitution() {
    let facts = recursive_facts("f(y, x)", "forall y: Int :: result ==> x == y");
    assert_eq!(facts.len(), 1);
    let (requirement, postcondition) = implication(&facts[0]);
    assert_eq!(requirement.to_string(), "(y >= 0)");
    assert_eq!(
        postcondition.to_string(),
        "forall y_pv0: Int :: (f(y, x) ==> (y == y_pv0))"
    );
}

#[test]
fn nested_calls_are_collected_before_the_containing_call() {
    let facts = recursive_facts("f(f(x, y) ? x : y, y)", "result");
    assert_eq!(facts.len(), 2);
    assert_eq!(implication(&facts[0]).1.to_string(), "f(x, y)");
    assert!(matches!(
        implication(&facts[1]).1.kind,
        ExprKind::FunctionCall { .. }
    ));
}
