use crate::ivl::IVLCmd;
use crate::obligation::Obligation;
use crate::substitution;
use slang::{
    ast::{Expr, ExprKind, Op, Quantifier},
    Span,
};
use slang_ui::prelude::*;

struct Check {
    condition: Expr,
    span: Span,
    message: String,
}

/// Returns IVL assertions to execute before evaluating `expr`.
pub(crate) fn assertion_commands(expr: &Expr) -> Vec<IVLCmd> {
    collect(expr)
        .into_iter()
        .map(|check| IVLCmd::assert(&check.condition, &check.message).with_span(check.span))
        .collect()
}

/// Returns independently reportable proof obligations for evaluating `expr`.
///
/// Contracts and domain axioms are not executable commands, so their safety
/// conditions bypass IVL while retaining the same formulas, source spans, and
/// diagnostic messages used by [`assertion_commands`].
pub(crate) fn proof_obligations(expr: &Expr) -> Vec<Obligation> {
    collect(expr)
        .into_iter()
        .map(|check| Obligation::new(check.condition, check.span, check.message))
        .collect()
}

fn collect(expr: &Expr) -> Vec<Check> {
    let mut checks = Vec::new();
    collect_checks(expr, None, &mut checks);
    checks
}

fn collect_checks(expr: &Expr, guard: Option<&Expr>, checks: &mut Vec<Check>) {
    match &expr.kind {
        ExprKind::Prefix(_, inner) => collect_checks(inner, guard, checks),
        ExprKind::Infix(left, Op::Imp, right) => {
            collect_checks(left, guard, checks);

            let right_guard = extend_guard(guard, left);
            collect_checks(right, Some(&right_guard), checks);
        }
        ExprKind::Infix(left, op, right) => {
            collect_checks(left, guard, checks);
            collect_checks(right, guard, checks);

            let message = match op {
                Op::Div => Some(format!("Division by zero: `{right}` might be zero")),
                Op::Mod => Some(format!("Modulo by zero: `{right}` might be zero")),
                _ => None,
            };

            if let Some(message) = message {
                let nonzero = right.ne(&Expr::num(0));
                checks.push(Check {
                    condition: apply_guard(guard, &nonzero),
                    span: expr.span,
                    message,
                });
            }
        }
        ExprKind::Ite(condition, then_expr, else_expr) => {
            collect_checks(condition, guard, checks);

            let then_guard = extend_guard(guard, condition);
            collect_checks(then_expr, Some(&then_guard), checks);

            let negated_condition = !condition.as_ref().clone();
            let else_guard = extend_guard(guard, &negated_condition);
            collect_checks(else_expr, Some(&else_guard), checks);
        }
        ExprKind::Quantifier(_, variables, body) => {
            let mut body_checks = Vec::new();
            collect_checks(body, guard, &mut body_checks);

            // Conservatively require the body to be well-defined for every
            // value, for both universal and existential quantifiers.
            checks.extend(body_checks.into_iter().map(|check| Check {
                condition: Expr::quantifier(Quantifier::Forall, variables, &check.condition),
                ..check
            }));
        }
        ExprKind::FunctionCall { args, function, .. } => {
            let first_argument_check = checks.len();
            for argument in args {
                collect_checks(argument, guard, checks);
            }

            // Type checking has already resolved the reference and validated
            // its arity before verification starts. Keeping the assertion here
            // prevents a malformed AST from silently dropping parameters via
            // `zip`.
            let function = function
                .get()
                .expect("type-checked function call must have a resolved target");
            assert_eq!(
                function.args.len(),
                args.len(),
                "type-checked function call must have the declared arity"
            );

            let substitutions: Vec<_> = function
                .args
                .iter()
                .zip(args)
                .map(|(formal, actual)| (formal.name.as_str(), actual))
                .collect();

            // Argument checks precede the call's preconditions. Including
            // their formulas in the guard also preserves that dependency when
            // checks are emitted directly as contract/axiom obligations rather
            // than as sequential IVL assertions.
            let mut call_guard = guard.cloned();
            for argument_check in &checks[first_argument_check..] {
                call_guard = Some(extend_guard(call_guard.as_ref(), &argument_check.condition));
            }

            for requirement in function.requires() {
                let requirement = substitution::substitute_free_idents(requirement, &substitutions);
                let message = format!("Precondition `{requirement}` might not hold");
                checks.push(Check {
                    condition: apply_guard(call_guard.as_ref(), &requirement),
                    span: expr.span,
                    message,
                });
            }
        }
        _ => {}
    }
}

fn extend_guard(guard: Option<&Expr>, condition: &Expr) -> Expr {
    match guard {
        Some(guard) => guard.and(condition),
        None => condition.clone(),
    }
}

fn apply_guard(guard: Option<&Expr>, condition: &Expr) -> Expr {
    match guard {
        Some(guard) => guard.imp(condition),
        None => condition.clone(),
    }
}
