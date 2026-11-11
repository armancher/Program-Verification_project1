use crate::*;
use slang::{
    ast::{Cmd, Expr, Name, Type},
    Span,
};

fn encode_method_body(source: &str) -> IVLCmd {
    let file = slang::parse_file(source);
    assert!(file.parse_errors.is_empty(), "{:?}", file.parse_errors);
    assert!(file.tc_errors.is_empty(), "{:?}", file.tc_errors);

    let method = file.methods().into_iter().next().unwrap();
    let body = method.body.as_ref().unwrap();
    cmd_to_ivlcmd(&body.cmd).unwrap()
}

fn encode(source: &str) -> EncodedMethod {
    let file = slang::parse_file(source);
    assert!(file.parse_errors.is_empty(), "{:?}", file.parse_errors);
    assert!(file.tc_errors.is_empty(), "{:?}", file.tc_errors);

    let method = file.methods().into_iter().next().unwrap();
    encode_method(method.as_ref()).unwrap()
}

#[test]
fn initialized_variable_becomes_checks_then_assignment() {
    let source = "method m(y: Int) { var x: Int := 10 / y }";
    let ivl = encode_method_body(source);

    let IVLCmdKind::Seq(check, assignment) = &ivl.kind else {
        panic!("expected a sequence, got {ivl:?}");
    };

    let IVLCmdKind::Assert { condition, message } = &check.kind else {
        panic!("expected an assertion, got {check:?}");
    };
    assert_eq!(condition.to_string(), "(y != 0)");
    assert_eq!(message, "Division by zero might occur");
    assert_eq!(&source[check.span.start()..check.span.end()], "10 / y");

    let IVLCmdKind::Assignment { name, expr } = &assignment.kind else {
        panic!("expected an assignment, got {assignment:?}");
    };
    assert_eq!(name.as_str(), "x");
    assert_eq!(expr.to_string(), "(10 / y)");
    assert_eq!(
        &source[assignment.span.start()..assignment.span.end()],
        "var x: Int := 10 / y"
    );
}

#[test]
fn uninitialized_variable_becomes_havoc() {
    let source = "method m() { var x: Int }";
    let ivl = encode_method_body(source);

    let IVLCmdKind::Havoc { name, ty } = &ivl.kind else {
        panic!("expected havoc, got {ivl:?}");
    };
    assert_eq!(name.as_str(), "x");
    assert_eq!(ty, &Type::Int);
    assert_eq!(&source[ivl.span.start()..ivl.span.end()], "var x: Int");
}

#[test]
fn assignment_becomes_checks_then_assignment() {
    let source = "x := 10 / y";
    let y = Expr::ident("y", &Type::Int).with_span(Span::from_start_end(10, 11));
    let expr = Expr::num(10)
        .with_span(Span::from_start_end(5, 7))
        .div(&y)
        .with_span(Span::from_start_end(5, 11));
    let mut cmd = Cmd::assign(&Name::ident("x".to_owned()), &expr);
    cmd.span = Span::from_start_end(0, source.len());

    let ivl = cmd_to_ivlcmd(&cmd).unwrap();
    let IVLCmdKind::Seq(check, assignment) = &ivl.kind else {
        panic!("expected a sequence, got {ivl:?}");
    };

    let IVLCmdKind::Assert { condition, .. } = &check.kind else {
        panic!("expected an assertion, got {check:?}");
    };
    assert_eq!(condition.to_string(), "(y != 0)");
    assert_eq!(&source[check.span.start()..check.span.end()], "10 / y");

    let IVLCmdKind::Assignment { name, expr } = &assignment.kind else {
        panic!("expected an assignment, got {assignment:?}");
    };
    assert_eq!(name.as_str(), "x");
    assert_eq!(expr.to_string(), "(10 / y)");
    assert_eq!(
        &source[assignment.span.start()..assignment.span.end()],
        source
    );
}

#[test]
fn sequence_preserves_command_order() {
    let source = "method m() { var x: Int := 1; assert 10 / x > 0 }";
    let ivl = encode_method_body(source);

    let IVLCmdKind::Seq(assignment, remaining) = &ivl.kind else {
        panic!("expected an outer sequence, got {ivl:?}");
    };
    let IVLCmdKind::Assignment { name, expr } = &assignment.kind else {
        panic!("expected an assignment, got {assignment:?}");
    };
    assert_eq!(name.as_str(), "x");
    assert_eq!(expr.to_string(), "1");

    let IVLCmdKind::Seq(check, assertion) = &remaining.kind else {
        panic!("expected checks followed by an assertion, got {remaining:?}");
    };
    let IVLCmdKind::Assert {
        condition: check_condition,
        message,
    } = &check.kind
    else {
        panic!("expected a well-definedness assertion, got {check:?}");
    };
    assert_eq!(check_condition.to_string(), "(x != 0)");
    assert_eq!(message, "Division by zero might occur");
    assert_eq!(&source[check.span.start()..check.span.end()], "10 / x");

    let IVLCmdKind::Assert {
        condition: asserted_condition,
        ..
    } = &assertion.kind
    else {
        panic!("expected the original assertion, got {assertion:?}");
    };
    assert_eq!(asserted_condition.to_string(), "((10 / x) > 0)");
    assert_eq!(
        &source[ivl.span.start()..ivl.span.end()],
        "var x: Int := 1; assert 10 / x > 0"
    );
}

#[test]
fn match_checks_guards_in_source_order() {
    let source =
        "method m(x: Int, y: Int) { match { x > 0 => assert true, 10 / y > 2 => assert false } }";
    let ivl = encode_method_body(source);

    let IVLCmdKind::NonDet(first_enabled, first_disabled) = &ivl.kind else {
        panic!("expected the first guarded choice, got {ivl:?}");
    };

    let IVLCmdKind::Seq(first_assume, first_command) = &first_enabled.kind else {
        panic!("expected the first enabled branch, got {first_enabled:?}");
    };
    let IVLCmdKind::Assume { condition } = &first_assume.kind else {
        panic!("expected the first guard assumption, got {first_assume:?}");
    };
    assert_eq!(condition.to_string(), "(x > 0)");
    assert!(matches!(first_command.kind, IVLCmdKind::Assert { .. }));

    let IVLCmdKind::Seq(first_negated, remaining) = &first_disabled.kind else {
        panic!("expected the first disabled branch, got {first_disabled:?}");
    };
    let IVLCmdKind::Assume { condition } = &first_negated.kind else {
        panic!("expected the negated first guard, got {first_negated:?}");
    };
    assert_eq!(condition.to_string(), "!(x > 0)");

    let IVLCmdKind::Seq(second_check, second_choice) = &remaining.kind else {
        panic!("expected checks before the second guard, got {remaining:?}");
    };
    let IVLCmdKind::Assert { condition, message } = &second_check.kind else {
        panic!("expected a guard safety check, got {second_check:?}");
    };
    assert_eq!(condition.to_string(), "(y != 0)");
    assert_eq!(message, "Division by zero might occur");
    assert_eq!(
        &source[second_check.span.start()..second_check.span.end()],
        "10 / y"
    );

    let IVLCmdKind::NonDet(second_enabled, second_disabled) = &second_choice.kind else {
        panic!("expected the second guarded choice, got {second_choice:?}");
    };
    let IVLCmdKind::Seq(second_assume, second_command) = &second_enabled.kind else {
        panic!("expected the second enabled branch, got {second_enabled:?}");
    };
    let IVLCmdKind::Assume { condition } = &second_assume.kind else {
        panic!("expected the second guard assumption, got {second_assume:?}");
    };
    assert_eq!(condition.to_string(), "((10 / y) > 2)");
    assert!(matches!(second_command.kind, IVLCmdKind::Assert { .. }));

    let IVLCmdKind::Seq(_, fallthrough) = &second_disabled.kind else {
        panic!("expected the fall-through path, got {second_disabled:?}");
    };
    let IVLCmdKind::Assume { condition } = &fallthrough.kind else {
        panic!("expected a no-op, got {fallthrough:?}");
    };
    assert_eq!(condition.to_string(), "true");
}

#[test]
fn return_value_is_retained_while_its_safety_is_encoded() {
    let source = "method m(x: Int): Int { return 10 / x }";
    let encoded = encode(source);

    let return_expr = encoded.return_expr.as_ref().unwrap();
    assert_eq!(return_expr.to_string(), "(10 / x)");
    assert_eq!(
        &source[return_expr.span.start()..return_expr.span.end()],
        "10 / x"
    );

    let IVLCmdKind::Seq(check, return_nop) = &encoded.body.kind else {
        panic!("expected a safety check followed by a no-op");
    };
    let IVLCmdKind::Assert { condition, message } = &check.kind else {
        panic!("expected a return-expression safety check, got {check:?}");
    };
    assert_eq!(condition.to_string(), "(x != 0)");
    assert_eq!(message, "Division by zero might occur");
    assert_eq!(&source[check.span.start()..check.span.end()], "10 / x");

    let IVLCmdKind::Assume { condition } = &return_nop.kind else {
        panic!("expected the return to become a no-op, got {return_nop:?}");
    };
    assert_eq!(condition.to_string(), "true");
    assert_eq!(
        &source[return_nop.span.start()..return_nop.span.end()],
        "return 10 / x"
    );
}

#[test]
fn final_return_is_found_after_preceding_commands() {
    let source = "method m(x: Int): Int { var y: Int := x; return y }";
    let encoded = encode(source);

    let return_expr = encoded.return_expr.as_ref().unwrap();
    assert_eq!(
        &source[return_expr.span.start()..return_expr.span.end()],
        "y"
    );

    let IVLCmdKind::Seq(initialization, return_nop) = &encoded.body.kind else {
        panic!(
            "expected initialization followed by return, got {:?}",
            encoded.body
        );
    };
    let IVLCmdKind::Assignment { name, .. } = &initialization.kind else {
        panic!("expected an initialization assignment");
    };
    assert_eq!(return_expr.to_string(), name.as_str());
    assert!(matches!(return_nop.kind, IVLCmdKind::Assume { .. }));
}

fn obligations_for(source: &str) -> Vec<Obligation> {
    let encoded = encode(source);
    wp_obligations(&encoded.body, Vec::new()).unwrap()
}

fn method_obligations_for(source: &str) -> Vec<Obligation> {
    let file = slang::parse_file(source);
    assert!(file.parse_errors.is_empty(), "{:?}", file.parse_errors);
    assert!(file.tc_errors.is_empty(), "{:?}", file.tc_errors);

    let method = file.methods().into_iter().next().unwrap();
    let encoded = encode_method(method.as_ref()).unwrap();
    method_obligations(method.as_ref(), &encoded).unwrap()
}

#[test]
fn assertion_guards_later_obligations() {
    let source = "method m() { assert false; assert true }";
    let obligations = obligations_for(source);

    assert_eq!(obligations.len(), 2);
    assert_eq!(obligations[0].formula.to_string(), "false");
    assert_eq!(obligations[1].formula.to_string(), "(false ==> true)");
    assert_eq!(
        &source[obligations[0].span.start()..obligations[0].span.end()],
        "assert false"
    );
    assert_eq!(
        &source[obligations[1].span.start()..obligations[1].span.end()],
        "assert true"
    );
}

#[test]
fn assume_sequence_and_assignment_propagate_backwards() {
    let source = "method m(x: Int) { assume x > 0; x := x + 1; assert x > 1 }";
    let obligations = obligations_for(source);

    assert_eq!(obligations.len(), 1);
    assert_eq!(
        obligations[0].formula.to_string(),
        "((x > 0) ==> ((x + 1) > 1))"
    );
    assert_eq!(
        &source[obligations[0].span.start()..obligations[0].span.end()],
        "assert x > 1"
    );
}

#[test]
fn havoc_quantifies_each_downstream_obligation() {
    let source = "method m() { var x: Int; assert x > 0 }";
    let obligations = obligations_for(source);

    assert_eq!(obligations.len(), 1);
    let ExprKind::Quantifier(Quantifier::Forall, variables, body) = &obligations[0].formula.kind
    else {
        panic!("havoc must universally quantify the local declaration");
    };
    assert_eq!(variables.len(), 1);
    let name = variables[0].name.as_str();
    assert!(name.starts_with("@pv_local_x_"));
    assert_eq!(body.to_string(), format!("({name} > 0)"));
}

#[test]
fn nondeterministic_choice_keeps_obligations_from_both_branches() {
    let left = IVLCmd::assert(&Expr::bool(true), "left");
    let right = IVLCmd::assert(&Expr::bool(false), "right");
    let choice = left.nondet(&right);

    let obligations = wp_obligations(&choice, Vec::new()).unwrap();

    assert_eq!(obligations.len(), 2);
    assert_eq!(obligations[0].formula.to_string(), "true");
    assert_eq!(obligations[0].message, "left");
    assert_eq!(obligations[1].formula.to_string(), "false");
    assert_eq!(obligations[1].message, "right");
}

#[test]
fn assignment_substitution_avoids_variable_capture() {
    let source = "method m(x: Int, y: Int) { y := x; assert forall x: Int :: y > x }";
    let obligations = obligations_for(source);

    assert_eq!(obligations.len(), 1);
    assert_eq!(
        obligations[0].formula.to_string(),
        "forall x_pv0: Int :: (x > x_pv0)"
    );
}

#[test]
fn assignment_does_not_replace_a_shadowed_identifier() {
    let source = "method m(x: Int) { x := 1; assert forall x: Int :: x > 0 }";
    let obligations = obligations_for(source);

    assert_eq!(obligations.len(), 1);
    assert_eq!(
        obligations[0].formula.to_string(),
        "forall x: Int :: (x > 0)"
    );
}

fn substitute_result_in_ensure(source: &str) -> Expr {
    let file = slang::parse_file(source);
    assert!(file.parse_errors.is_empty(), "{:?}", file.parse_errors);
    assert!(file.tc_errors.is_empty(), "{:?}", file.tc_errors);

    let method = file.methods().into_iter().next().unwrap();
    let ensure = method.ensures().next().unwrap();
    let return_expr = final_return_expr(&method.body.as_ref().unwrap().cmd).unwrap();
    substitution::substitute_result(ensure, return_expr)
}

#[test]
fn result_substitution_without_capture_keeps_quantified_names() {
    let source = "method m(x: Int): Int ensures forall y: Int :: result > y { return x }";
    let substituted = substitute_result_in_ensure(source);

    assert_eq!(substituted.to_string(), "forall y: Int :: (x > y)");
}

#[test]
fn result_substitution_avoids_variable_capture() {
    let source = "method m(x: Int): Int ensures forall x: Int :: result > x { return x }";
    let substituted = substitute_result_in_ensure(source);

    assert_eq!(substituted.to_string(), "forall x_pv0: Int :: (x > x_pv0)");
}

#[test]
fn result_substitution_skips_fresh_names_that_are_already_used() {
    let source = "method m(x: Int, x_pv0: Int): Int ensures forall x: Int :: result > x && x_pv0 > 0 { return x }";
    let substituted = substitute_result_in_ensure(source);

    assert_eq!(
        substituted.to_string(),
        "forall x_pv1: Int :: ((x > x_pv1) && (x_pv0 > 0))"
    );
}

#[test]
fn requirements_restrict_body_and_postcondition_obligations_in_source_order() {
    let source = "method m(x: Int): Int requires x > 0 requires x < 10 ensures result > 0 { assert x != 5; return x }";
    let obligations = method_obligations_for(source);

    assert_eq!(obligations.len(), 2);
    assert_eq!(
        obligations[0].formula.to_string(),
        "((x > 0) ==> ((x < 10) ==> (x != 5)))"
    );
    assert_eq!(
        obligations[1].formula.to_string(),
        "((x > 0) ==> ((x < 10) ==> ((x != 5) ==> (x > 0))))"
    );
}

#[test]
fn requirement_safety_is_an_independent_entry_obligation() {
    let source = "method m(x: Int) requires 10 / x > 0 { assert x > 0 }";
    let obligations = method_obligations_for(source);

    assert_eq!(obligations.len(), 2);
    assert_eq!(obligations[0].formula.to_string(), "(x != 0)");
    assert_eq!(obligations[0].message, "Division by zero might occur");
    assert_eq!(
        obligations[1].formula.to_string(),
        "((x != 0) ==> (((10 / x) > 0) ==> (x > 0)))"
    );
}

#[test]
fn all_requirement_checks_are_available_to_later_obligations() {
    let source = "method m(x: Int, y: Int): Int requires 10 / x > 0 requires 20 / y > 0 ensures result > 0 { return x }";
    let obligations = method_obligations_for(source);

    assert_eq!(obligations.len(), 3);
    assert_eq!(obligations[0].formula.to_string(), "(x != 0)");
    assert_eq!(obligations[1].formula.to_string(), "(y != 0)");
    assert_eq!(
        obligations[2].formula.to_string(),
        "((x != 0) ==> ((y != 0) ==> (((10 / x) > 0) ==> (((20 / y) > 0) ==> (x > 0)))))"
    );
}

#[test]
fn ensure_checks_precede_independent_postconditions() {
    let source = "method m(x: Int): Int ensures 10 / result > 0 ensures result > 1 { return x }";
    let obligations = method_obligations_for(source);

    assert_eq!(obligations.len(), 3);
    assert_eq!(obligations[0].formula.to_string(), "(x != 0)");
    assert_eq!(obligations[0].message, "Division by zero might occur");
    assert_eq!(
        &source[obligations[0].span.start()..obligations[0].span.end()],
        "10 / result"
    );

    assert_eq!(
        obligations[1].formula.to_string(),
        "((x != 0) ==> ((10 / x) > 0))"
    );
    assert_eq!(obligations[1].message, "Postcondition might not hold");
    assert_eq!(
        &source[obligations[1].span.start()..obligations[1].span.end()],
        "ensures 10 / result > 0"
    );

    assert_eq!(obligations[2].formula.to_string(), "(x > 1)");
    assert_eq!(obligations[2].message, "Postcondition might not hold");
    assert_eq!(
        &source[obligations[2].span.start()..obligations[2].span.end()],
        "ensures result > 1"
    );
}

#[test]
fn return_safety_is_not_duplicated_when_result_is_substituted() {
    let source = "method m(x: Int): Int ensures result > 0 { return 10 / x }";
    let obligations = method_obligations_for(source);

    assert_eq!(obligations.len(), 2);
    assert_eq!(obligations[0].formula.to_string(), "(x != 0)");
    assert_eq!(obligations[0].message, "Division by zero might occur");
    assert_eq!(
        obligations[1].formula.to_string(),
        "((x != 0) ==> ((10 / x) > 0))"
    );
}

#[test]
fn method_without_result_keeps_postcondition_unchanged() {
    let source = "method m(x: Int) ensures x > 0 { assert true }";
    let obligations = method_obligations_for(source);

    assert_eq!(obligations.len(), 2);
    assert_eq!(obligations[0].formula.to_string(), "true");
    assert_eq!(obligations[1].formula.to_string(), "(x > 0)");
}
