//! Checks guard scope for both forall and exists before SMT conversion.
//!
//! End-to-end quantified-guard regressions currently use forall because the
//! smtlib-lowlevel constant collector panics on an original Exists term.
//! That separate backend limitation does not prevent checking the universally
//! quantified safety obligations generated here for existential expressions.

use crate::*;
use slang::ast::Op;

fn checks_for_assertion(formula: &str) -> (String, Vec<Obligation>) {
    let source = format!("method m(x: Int, y: Int) {{ assert {formula} }}");
    let file = slang::parse_file(&source);
    assert!(file.parse_errors.is_empty(), "{:?}", file.parse_errors);
    assert!(file.tc_errors.is_empty(), "{:?}", file.tc_errors);
    let method = file.methods().into_iter().next().unwrap();
    let CmdKind::Assert { condition, .. } = &method.body.as_ref().unwrap().cmd.kind else {
        panic!("expected an assertion");
    };
    let checks = well_definedness::proof_obligations(condition);
    (source, checks)
}

#[test]
fn outer_implication_guard_stays_outside_quantifiers() {
    for quantifier in ["forall", "exists"] {
        for bound_name in ["x", "y"] {
            let (source, checks) = checks_for_assertion(&format!(
                "x != 0 ==> ({quantifier} {bound_name}: Int :: 1 / {bound_name} == 1 / {bound_name})"
            ));
            assert_eq!(checks.len(), 2);
            for check in checks {
                let ExprKind::Infix(guard, Op::Imp, quantified) = &check.formula.kind else {
                    panic!(
                        "outer guard must remain outside the quantifier: {}",
                        check.formula
                    );
                };
                assert_eq!(guard.to_string(), "(x != 0)");
                let ExprKind::Quantifier(Quantifier::Forall, variables, condition) =
                    &quantified.kind
                else {
                    panic!("both quantifier kinds require universal safety checks");
                };
                assert_eq!(variables[0].name.as_str(), bound_name);
                assert_eq!(condition.to_string(), format!("({bound_name} != 0)"));
                assert_eq!(check.message, "Division by zero might occur");
                assert_eq!(
                    &source[check.span.start()..check.span.end()],
                    format!("1 / {bound_name}")
                );
            }
        }
    }
}

#[test]
fn outer_ite_guards_stay_outside_quantifiers() {
    for (formula, expected_guard) in [
        (
            "x != 0 ? (forall x: Int :: 1 / x == 1 / x) : true",
            "(x != 0)",
        ),
        (
            "x == 0 ? true : (exists x: Int :: 1 / x == 1 / x)",
            "!(x == 0)",
        ),
    ] {
        let (_, checks) = checks_for_assertion(formula);
        assert_eq!(checks.len(), 2);
        for check in checks {
            let ExprKind::Infix(guard, Op::Imp, quantified) = &check.formula.kind else {
                panic!("ITE guard must remain outside the quantifier");
            };
            assert_eq!(guard.to_string(), expected_guard);
            assert!(matches!(
                quantified.kind,
                ExprKind::Quantifier(Quantifier::Forall, _, _)
            ));
        }
    }
}

#[test]
fn guards_created_inside_a_quantifier_remain_inside() {
    let (_, checks) =
        checks_for_assertion("x != 0 ==> (forall x: Int :: x != 0 ==> 1 / x == 1 / x)");
    assert_eq!(checks.len(), 2);
    for check in checks {
        let ExprKind::Infix(_, Op::Imp, quantified) = &check.formula.kind else {
            panic!("expected an outer implication");
        };
        let ExprKind::Quantifier(Quantifier::Forall, _, body) = &quantified.kind else {
            panic!("expected a universal check");
        };
        assert_eq!(body.to_string(), "((x != 0) ==> (x != 0))");
    }
}

#[test]
fn unguarded_quantifiers_still_require_universal_safety() {
    for quantifier in ["forall", "exists"] {
        let (_, checks) = checks_for_assertion(&format!("{quantifier} x: Int :: 1 / x == 1 / x"));
        assert_eq!(checks.len(), 2);
        for check in checks {
            assert!(matches!(
                check.formula.kind,
                ExprKind::Quantifier(Quantifier::Forall, _, _)
            ));
        }
    }
}
