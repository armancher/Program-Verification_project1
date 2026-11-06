//! Capture-avoiding substitution for slang expressions.
//!
//! The substitution helper provided by `slang` replaces identifiers without
//! accounting for quantifier bindings. Weakest-precondition propagation needs
//! the standard logical substitution that replaces only free occurrences and
//! alpha-renames quantified variables when necessary to avoid capture.

use std::collections::HashSet;

use slang_ui::prelude::slang::ast::{Expr, ExprKind, Name};

/// Replaces the free occurrences of `from` in `expr` with `replacement`.
///
/// Quantifiers that bind `from` stop the traversal. A quantified variable that
/// occurs free in `replacement` is first alpha-renamed to a deterministic fresh
/// name of the form `<name>_pvN`.
pub(crate) fn substitute_free_ident(expr: &Expr, from: &str, replacement: &Expr) -> Expr {
    substitute_target(expr, Target::Identifier(from), replacement)
}

/// Replaces occurrences of the special `result` expression with `replacement`.
///
/// Quantifiers cannot bind `result`, but their variables are alpha-renamed when
/// they would otherwise capture a free identifier from `replacement`.
pub(crate) fn substitute_result(expr: &Expr, replacement: &Expr) -> Expr {
    substitute_target(expr, Target::Result, replacement)
}

#[derive(Clone, Copy)]
enum Target<'a> {
    Identifier(&'a str),
    Result,
}

impl Target<'_> {
    fn matches(self, expr: &Expr) -> bool {
        match (self, &expr.kind) {
            (Target::Identifier(target), ExprKind::Ident(name)) => target == name,
            (Target::Result, ExprKind::Result) => true,
            _ => false,
        }
    }

    fn is_bound_by(self, variables: &[slang_ui::prelude::slang::ast::Var]) -> bool {
        match self {
            Target::Identifier(target) => variables
                .iter()
                .any(|variable| variable.name.as_str() == target),
            Target::Result => false,
        }
    }
}

fn substitute_target(expr: &Expr, target: Target<'_>, replacement: &Expr) -> Expr {
    let replacement_free = free_identifiers(replacement);
    let mut used_names = all_identifiers(expr);
    used_names.extend(all_identifiers(replacement));
    if let Target::Identifier(name) = target {
        used_names.insert(name.to_owned());
    }

    let mut fresh_index = 0;
    substitute(
        expr,
        target,
        replacement,
        &replacement_free,
        &mut used_names,
        &mut fresh_index,
    )
}

fn substitute(
    expr: &Expr,
    target: Target<'_>,
    replacement: &Expr,
    replacement_free: &HashSet<String>,
    used_names: &mut HashSet<String>,
    fresh_index: &mut usize,
) -> Expr {
    if target.matches(expr) {
        return replacement.clone();
    }

    match &expr.kind {
        ExprKind::Prefix(op, inner) => substitute(
            inner,
            target,
            replacement,
            replacement_free,
            used_names,
            fresh_index,
        )
        .prefix(*op)
        .with_span(expr.span),
        ExprKind::Infix(left, op, right) => {
            let left = substitute(
                left,
                target,
                replacement,
                replacement_free,
                used_names,
                fresh_index,
            );
            let right = substitute(
                right,
                target,
                replacement,
                replacement_free,
                used_names,
                fresh_index,
            );
            left.op(*op, &right).with_span(expr.span)
        }
        ExprKind::Ite(condition, then_expr, else_expr) => {
            let condition = substitute(
                condition,
                target,
                replacement,
                replacement_free,
                used_names,
                fresh_index,
            );
            let then_expr = substitute(
                then_expr,
                target,
                replacement,
                replacement_free,
                used_names,
                fresh_index,
            );
            let else_expr = substitute(
                else_expr,
                target,
                replacement,
                replacement_free,
                used_names,
                fresh_index,
            );
            condition.ite(&then_expr, &else_expr).with_span(expr.span)
        }
        ExprKind::Quantifier(quantifier, variables, body) => {
            if target.is_bound_by(variables) {
                return expr.clone();
            }

            let mut variables = variables.clone();
            let mut body = body.as_ref().clone();

            for variable in &mut variables {
                let old_name = variable.name.as_str();
                if replacement_free.contains(old_name) {
                    let fresh_name = fresh_name(old_name, used_names, fresh_index);
                    body = rename_bound_occurrences(&body, old_name, &fresh_name);
                    variable.name.ident = fresh_name;
                }
            }

            let body = substitute(
                &body,
                target,
                replacement,
                replacement_free,
                used_names,
                fresh_index,
            );
            Expr::quantifier(*quantifier, &variables, &body).with_span(expr.span)
        }
        ExprKind::FunctionCall {
            fun_name,
            args,
            function,
        } => {
            let args = args
                .iter()
                .map(|argument| {
                    substitute(
                        argument,
                        target,
                        replacement,
                        replacement_free,
                        used_names,
                        fresh_index,
                    )
                })
                .collect();
            Expr::call(fun_name.clone(), args, function.clone()).with_span(expr.span)
        }
        _ => expr.clone(),
    }
}

fn fresh_name(base: &str, used_names: &mut HashSet<String>, index: &mut usize) -> String {
    loop {
        let candidate = format!("{base}_pv{index}");
        *index += 1;

        if used_names.insert(candidate.clone()) {
            return candidate;
        }
    }
}

/// Renames occurrences bound by the surrounding quantifier.
///
/// A nested quantifier that binds `from` shadows the surrounding variable, so
/// its body is deliberately left unchanged.
fn rename_bound_occurrences(expr: &Expr, from: &str, to: &str) -> Expr {
    match &expr.kind {
        ExprKind::Ident(name) if name == from => Expr::ident(to, &expr.ty).with_span(expr.span),
        ExprKind::Prefix(op, inner) => rename_bound_occurrences(inner, from, to)
            .prefix(*op)
            .with_span(expr.span),
        ExprKind::Infix(left, op, right) => rename_bound_occurrences(left, from, to)
            .op(*op, &rename_bound_occurrences(right, from, to))
            .with_span(expr.span),
        ExprKind::Ite(condition, then_expr, else_expr) => {
            rename_bound_occurrences(condition, from, to)
                .ite(
                    &rename_bound_occurrences(then_expr, from, to),
                    &rename_bound_occurrences(else_expr, from, to),
                )
                .with_span(expr.span)
        }
        ExprKind::Quantifier(_, variables, _)
            if variables.iter().any(|var| var.name.as_str() == from) =>
        {
            expr.clone()
        }
        ExprKind::Quantifier(quantifier, variables, body) => Expr::quantifier(
            *quantifier,
            variables,
            &rename_bound_occurrences(body, from, to),
        )
        .with_span(expr.span),
        ExprKind::FunctionCall {
            fun_name,
            args,
            function,
        } => Expr::call(
            fun_name.clone(),
            args.iter()
                .map(|argument| rename_bound_occurrences(argument, from, to))
                .collect(),
            function.clone(),
        )
        .with_span(expr.span),
        _ => expr.clone(),
    }
}

fn free_identifiers(expr: &Expr) -> HashSet<String> {
    fn collect(expr: &Expr, bound: &HashSet<String>, identifiers: &mut HashSet<String>) {
        match &expr.kind {
            ExprKind::Ident(name) if !bound.contains(name) => {
                identifiers.insert(name.clone());
            }
            ExprKind::Prefix(_, inner) => collect(inner, bound, identifiers),
            ExprKind::Infix(left, _, right) => {
                collect(left, bound, identifiers);
                collect(right, bound, identifiers);
            }
            ExprKind::Ite(condition, then_expr, else_expr) => {
                collect(condition, bound, identifiers);
                collect(then_expr, bound, identifiers);
                collect(else_expr, bound, identifiers);
            }
            ExprKind::Quantifier(_, variables, body) => {
                let mut nested_bound = bound.clone();
                nested_bound.extend(variables.iter().map(|var| var.name.ident.clone()));
                collect(body, &nested_bound, identifiers);
            }
            ExprKind::FunctionCall { args, .. } => {
                for argument in args {
                    collect(argument, bound, identifiers);
                }
            }
            _ => {}
        }
    }

    let mut identifiers = HashSet::new();
    collect(expr, &HashSet::new(), &mut identifiers);
    identifiers
}

fn all_identifiers(expr: &Expr) -> HashSet<String> {
    fn collect(expr: &Expr, identifiers: &mut HashSet<String>) {
        match &expr.kind {
            ExprKind::Ident(name) => {
                identifiers.insert(name.clone());
            }
            ExprKind::Old(Name { ident, .. }) => {
                identifiers.insert(ident.clone());
            }
            ExprKind::Prefix(_, inner) => collect(inner, identifiers),
            ExprKind::Infix(left, _, right) => {
                collect(left, identifiers);
                collect(right, identifiers);
            }
            ExprKind::Ite(condition, then_expr, else_expr) => {
                collect(condition, identifiers);
                collect(then_expr, identifiers);
                collect(else_expr, identifiers);
            }
            ExprKind::Quantifier(_, variables, body) => {
                identifiers.extend(variables.iter().map(|var| var.name.ident.clone()));
                collect(body, identifiers);
            }
            ExprKind::FunctionCall { args, .. } => {
                for argument in args {
                    collect(argument, identifiers);
                }
            }
            _ => {}
        }
    }

    let mut identifiers = HashSet::new();
    collect(expr, &mut identifiers);
    identifiers
}
