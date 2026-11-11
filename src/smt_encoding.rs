//! Final expression adaptation for the SMT backend.
//!
//! `slang` can construct existential SMT terms, but the project's
//! `smtlib-lowlevel` version panics on `Exists` in both `all_consts` and
//! `strip_sort`. Before converting any Boolean formula, rewrite recursively:
//! `exists vars :: G` becomes `!(forall vars :: !G)`.
//!
//! This is a classical logical equivalence, not a change to well-definedness
//! policy. Safety checks, substitutions, and WP operate on the original AST;
//! only the final solver input is adapted. Bound names, types, references, and
//! source spans are preserved, and no dependency source is modified.

use slang::ast::{Expr, ExprKind, PrefixOp, Quantifier};
use slang_ui::prelude::*;

/// Converts a Boolean formula after eliminating backend-unsupported `Exists`
/// terms, including those nested under other operators or quantifiers.
///
/// Every formula sent to the solver must use this entry point. Function and
/// sort declarations contain no expression bodies and need no adaptation.
pub(crate) fn boolean<'st>(
    expr: &Expr,
    storage: &'st smtlib::Storage,
) -> Result<smtlib::Bool<'st>> {
    Ok(lower_exists(expr).smt(storage)?.as_bool()?)
}

/// Clones an expression, replacing existential binders without changing scope.
///
/// No substitution or fresh name is needed: both negations surround the same
/// quantified body and the original variables remain bound by that quantifier.
/// Synthesized nodes use the span of the expression they replace or wrap;
/// source-level diagnostics continue to use the original obligation's span.
fn lower_exists(expr: &Expr) -> Expr {
    let mut lowered = expr.clone();
    lowered.kind = match &expr.kind {
        ExprKind::Prefix(op, inner) => ExprKind::Prefix(*op, Box::new(lower_exists(inner))),
        ExprKind::Infix(left, op, right) => ExprKind::Infix(
            Box::new(lower_exists(left)),
            *op,
            Box::new(lower_exists(right)),
        ),
        ExprKind::Ite(condition, yes, no) => ExprKind::Ite(
            Box::new(lower_exists(condition)),
            Box::new(lower_exists(yes)),
            Box::new(lower_exists(no)),
        ),
        ExprKind::Quantifier(Quantifier::Exists, variables, body) => {
            let body = lower_exists(body);
            let body_span = body.span;
            let negated_body = (!body).with_span(body_span);
            let universal =
                Expr::quantifier(Quantifier::Forall, variables, &negated_body).with_span(expr.span);
            ExprKind::Prefix(PrefixOp::Not, Box::new(universal))
        }
        ExprKind::Quantifier(Quantifier::Forall, variables, body) => ExprKind::Quantifier(
            Quantifier::Forall,
            variables.clone(),
            Box::new(lower_exists(body)),
        ),
        ExprKind::FunctionCall {
            fun_name,
            args,
            function,
        } => ExprKind::FunctionCall {
            fun_name: fun_name.clone(),
            args: args.iter().map(lower_exists).collect(),
            function: function.clone(),
        },
        _ => expr.kind.clone(),
    };
    lowered
}

#[cfg(test)]
#[path = "tests/smt_encoding_tests.rs"]
mod tests;
