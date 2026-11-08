use crate::ivl::IVLCmd;
use crate::obligation::Obligation;
use slang::{
    ast::{Expr, ExprKind, Op, Quantifier},
    Span,
};
use slang_ui::prelude::*;

struct Check {
    condition: Expr,
    span: Span,
    message: &'static str,
}

/// Returns IVL assertions to execute before evaluating `expr`.
pub(crate) fn assertion_commands(expr: &Expr) -> Vec<IVLCmd> {
    collect(expr)
        .into_iter()
        .map(|check| IVLCmd::assert(&check.condition, check.message).with_span(check.span))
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
        .map(|check| Obligation::new(check.condition, check.span, check.message.to_owned()))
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
                Op::Div => Some("Division by zero might occur"),
                Op::Mod => Some("Modulo by zero might occur"),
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
        ExprKind::FunctionCall { args, .. } => {
            for argument in args {
                collect_checks(argument, guard, checks);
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
