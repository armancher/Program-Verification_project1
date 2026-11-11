//! Capture-avoiding substitution for slang expressions.
//!
//! The substitution helper provided by `slang` replaces identifiers without
//! accounting for quantifier bindings. Weakest-precondition propagation needs
//! the standard logical substitution that replaces only free occurrences and
//! alpha-renames quantified variables when necessary to avoid capture.
//! The same helpers instantiate function/method contracts and replace `result`.
//! This module rewrites expressions only; it neither proves nor assumes them.

use std::collections::HashSet;

use slang_ui::prelude::slang::ast::{Expr, ExprKind, Name};

/// Replaces the free occurrences of `from` in `expr` with `replacement`.
///
/// Quantifiers that bind `from` stop the traversal. A quantified variable that
/// occurs free in `replacement` is first alpha-renamed to a deterministic fresh
/// name of the form `<name>_pvN`.
pub(crate) fn substitute_free_ident(expr: &Expr, from: &str, replacement: &Expr) -> Expr {
    substitute_free_idents(expr, &[(from, replacement)])
}

/// Simultaneously replaces several free identifiers in `expr`.
///
/// Replacements are inserted as complete expressions and are not traversed
/// again. Thus substituting `x -> g(y)` and `y -> z` in `x + y` yields
/// `g(y) + z`, not `g(z) + z`. Quantifiers remove substitutions for identifiers
/// they bind and alpha-rename variables that would capture a free identifier
/// from any remaining replacement.
pub(crate) fn substitute_free_idents(expr: &Expr, substitutions: &[(&str, &Expr)]) -> Expr {
    let substitutions: Vec<_> = substitutions
        .iter()
        .map(|(name, replacement)| Substitution {
            target: Target::Identifier(name),
            replacement,
        })
        .collect();
    substitute_targets(expr, &substitutions)
}

/// Replaces occurrences of the special `result` expression with `replacement`.
///
/// Quantifiers cannot bind `result`, but their variables are alpha-renamed when
/// they would otherwise capture a free identifier from `replacement`.
pub(crate) fn substitute_result(expr: &Expr, replacement: &Expr) -> Expr {
    substitute_targets(
        expr,
        &[Substitution {
            target: Target::Result,
            replacement,
        }],
    )
}

#[derive(Clone, Copy)]
struct Substitution<'a> {
    target: Target<'a>,
    replacement: &'a Expr,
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

fn substitute_targets(expr: &Expr, substitutions: &[Substitution<'_>]) -> Expr {
    let mut used_names = all_identifiers(expr);
    for substitution in substitutions {
        used_names.extend(all_identifiers(substitution.replacement));
        if let Target::Identifier(name) = substitution.target {
            used_names.insert(name.to_owned());
        }
    }

    let mut fresh_index = 0;
    substitute(expr, substitutions, &mut used_names, &mut fresh_index)
}

fn substitute(
    expr: &Expr,
    substitutions: &[Substitution<'_>],
    used_names: &mut HashSet<String>,
    fresh_index: &mut usize,
) -> Expr {
    if let Some(substitution) = substitutions
        .iter()
        .find(|substitution| substitution.target.matches(expr))
    {
        // Simultaneous substitution does not recurse into an inserted
        // replacement: it belongs to the caller, not to the original tree.
        return substitution.replacement.clone();
    }

    match &expr.kind {
        ExprKind::Prefix(op, inner) => substitute(inner, substitutions, used_names, fresh_index)
            .prefix(*op)
            .with_span(expr.span),
        ExprKind::Infix(left, op, right) => {
            let left = substitute(left, substitutions, used_names, fresh_index);
            let right = substitute(right, substitutions, used_names, fresh_index);
            left.op(*op, &right).with_span(expr.span)
        }
        ExprKind::Ite(condition, then_expr, else_expr) => {
            let condition = substitute(condition, substitutions, used_names, fresh_index);
            let then_expr = substitute(then_expr, substitutions, used_names, fresh_index);
            let else_expr = substitute(else_expr, substitutions, used_names, fresh_index);
            condition.ite(&then_expr, &else_expr).with_span(expr.span)
        }
        ExprKind::Quantifier(quantifier, variables, body) => {
            let active: Vec<_> = substitutions
                .iter()
                .copied()
                .filter(|substitution| !substitution.target.is_bound_by(variables))
                .collect();
            if active.is_empty() {
                return expr.clone();
            }

            let replacement_free: HashSet<_> = active
                .iter()
                .flat_map(|substitution| free_identifiers(substitution.replacement))
                .collect();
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

            let body = substitute(&body, &active, used_names, fresh_index);
            Expr::quantifier(*quantifier, &variables, &body).with_span(expr.span)
        }
        ExprKind::FunctionCall {
            fun_name,
            args,
            function,
        } => {
            let args = args
                .iter()
                .map(|argument| substitute(argument, substitutions, used_names, fresh_index))
                .collect();
            Expr::call(fun_name.clone(), args, function.clone()).with_span(expr.span)
        }
        _ => expr.clone(),
    }
}

/// Reserves the first generated name absent from both source and replacements,
/// including their bound names, so alpha-renaming cannot create a collision.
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

/// Collects free identifier leaves; quantifier-bound occurrences are excluded.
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

/// Collects free and bound names solely to reserve them during freshening.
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

#[cfg(test)]
mod tests {
    use super::*;
    use slang_ui::prelude::slang::ast::{Quantifier, Type, Var};

    #[test]
    fn simultaneous_substitution_does_not_rewrite_inserted_expressions() {
        let x = Expr::ident("x", &Type::Int);
        let y = Expr::ident("y", &Type::Int);
        let expression = x.add(&y);
        let one = Expr::num(1);

        let substituted = substitute_free_idents(&expression, &[("x", &y), ("y", &one)]);

        assert_eq!(substituted.to_string(), "(y + 1)");
    }

    #[test]
    fn simultaneous_substitution_respects_shadowing_and_avoids_capture() {
        let bound_x = Var {
            span: Default::default(),
            name: Name::ident("x".to_owned()),
            ty: Type::Int,
        };
        let x = Expr::ident("x", &Type::Int);
        let y = Expr::ident("y", &Type::Int);
        let quantified = Expr::quantifier(Quantifier::Forall, &[bound_x], &x.eq(&y));
        let one = Expr::num(1);

        let substituted = substitute_free_idents(&quantified, &[("x", &one), ("y", &x)]);

        // The substitution for the bound `x` is disabled. The binder is still
        // renamed because the replacement for free `y` contains a free `x`.
        assert_eq!(substituted.to_string(), "forall x_pv0: Int :: (x_pv0 == x)");
    }

    #[test]
    fn simultaneous_substitution_renames_every_capturing_binder() {
        let variables = ["y", "z"].map(|name| Var {
            span: Default::default(),
            name: Name::ident(name.to_owned()),
            ty: Type::Int,
        });
        let x = Expr::ident("x", &Type::Int);
        let y = Expr::ident("y", &Type::Int);
        let z = Expr::ident("z", &Type::Int);
        let replacement = y.add(&z);
        let quantified = Expr::quantifier(Quantifier::Forall, &variables, &x);

        let substituted = substitute_free_idents(&quantified, &[("x", &replacement)]);

        assert_eq!(
            substituted.to_string(),
            "forall y_pv0: Int, z_pv1: Int :: (y + z)"
        );
    }
}
