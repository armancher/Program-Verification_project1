//! Ranking candidates, lexical call contexts, and mutual-recursion rejection.

use super::*;
use slang::ast::Quantifier;

#[test]
fn candidates_include_both_directions_negative_constants_and_parameter_differences() {
    let file = slang::parse_file(
        "function f(n: Int, end: Int, b: Bool): Int requires n >= -5 requires n <= end ensures result == 7 { n }",
    );
    assert!(file.parse_errors.is_empty(), "{:?}", file.parse_errors);
    assert!(file.tc_errors.is_empty(), "{:?}", file.tc_errors);
    let function = file.functions().into_iter().next().unwrap();
    let measures: Vec<_> = candidates(&function)
        .iter()
        .map(ToString::to_string)
        .collect();
    for expected in [
        "(n - 0)",
        "(0 - n)",
        "(n - -5)",
        "(-5 - n)",
        "(end - n)",
        "(n - end)",
    ] {
        assert!(
            measures.iter().any(|measure| measure == expected),
            "{measures:?}"
        );
    }
    assert_eq!(
        measures.len(),
        measures.iter().collect::<HashSet<_>>().len()
    );
    assert!(!measures
        .iter()
        .any(|measure| measure.contains('b') || measure.contains('7')));
}

#[test]
fn call_context_keeps_outer_guards_outside_shadowing_quantifiers() {
    let file = slang::parse_file(
        "function f(n: Int): Bool { n > 0 ==> (forall n: Int :: n > 0 ==> f(n - 1)) }",
    );
    assert!(file.parse_errors.is_empty(), "{:?}", file.parse_errors);
    assert!(file.tc_errors.is_empty(), "{:?}", file.tc_errors);
    let function = file.functions().into_iter().next().unwrap();
    let entry = Expr::ident("@entry", &Type::Int);
    let body = substitution::substitute_free_ident(function.body.as_ref().unwrap(), "n", &entry);
    let mut calls = Vec::new();
    collect_calls(&body, &function, &mut Vec::new(), &mut calls);
    assert_eq!(calls.len(), 1);
    assert_eq!(calls[0].args[0].to_string(), "(n - 1)");
    let check = calls[0].in_context(calls[0].args[0].lt(&entry));
    let ExprKind::Infix(guard, Op::Imp, quantified) = &check.kind else {
        panic!("expected the outer guard");
    };
    assert_eq!(guard.to_string(), "(@entry > 0)");
    let ExprKind::Quantifier(Quantifier::Forall, variables, inner) = &quantified.kind else {
        panic!("expected the local quantifier");
    };
    assert_eq!(variables[0].name.as_str(), "n");
    assert_eq!(inner.to_string(), "((n > 0) ==> ((n - 1) < @entry))");
}

#[test]
fn call_collector_visits_both_branches_and_nested_actual_arguments() {
    let file = slang::parse_file("function f(n: Int): Int { n == 0 ? f(0) : f(f(n - 1)) }");
    assert!(file.parse_errors.is_empty());
    assert!(file.tc_errors.is_empty());
    let function = file.functions().into_iter().next().unwrap();
    let mut calls = Vec::new();
    collect_calls(
        function.body.as_ref().unwrap(),
        &function,
        &mut Vec::new(),
        &mut calls,
    );
    assert_eq!(calls.len(), 3);
    assert_eq!(calls[0].args[0].to_string(), "0");
    assert_eq!(calls[1].args[0].to_string(), "(n - 1)");
    assert_eq!(calls[2].args[0].to_string(), "f((n - 1))");
    assert!(calls[0]
        .in_context(Expr::bool(true))
        .to_string()
        .starts_with("((n == 0) ==>"));
    assert!(calls[1]
        .in_context(Expr::bool(true))
        .to_string()
        .starts_with("(!(n == 0) ==>"));
}

#[test]
fn mutual_cycle_detection_excludes_self_recursion_and_acyclic_callers() {
    let file = slang::parse_file(
        "function caller(n: Int): Int { a(n) }
         function a(n: Int): Int { b(n) }
         function b(n: Int): Int { c(n) }
         function c(n: Int): Int { a(n) }
         function self_call(n: Int): Int { n == 0 ? 0 : self_call(n - 1) }
         function constant(): Int { 0 }",
    );
    assert!(file.parse_errors.is_empty(), "{:?}", file.parse_errors);
    assert!(file.tc_errors.is_empty(), "{:?}", file.tc_errors);
    assert_eq!(
        mutually_recursive(&file),
        HashSet::from(["a".into(), "b".into(), "c".into()])
    );
}
