//! Conservative termination inference for directly recursive functions.
//!
//! Candidates are differences of integer parameters and requirement constants,
//! including zero. Trials are independent, silent SMT queries: only `unsat` of
//! a negated obligation proves a check; `sat` and `unknown` reject that trial.
//! One candidate must be nonnegative on entry and decrease at every recursive
//! call, whose argument safety and preconditions were already proved without
//! induction facts. No result/contract hypothesis or definition of the current
//! function is introduced here. Abstract functions have no body to check.
//! Successful trials authorize the induction/publication stages; their
//! nonnegativity and decrease formulas are not retained as solver lemmas.
//!
//! ## Measures and limits
//!
//! For integer parameters `p`, `q` and requirement constants `k` (plus zero),
//! try `p - k`, `k - p`, and `p - q`. Substitute every actual argument into the
//! whole measure at a call, including parameters used as bounds. The search
//! is incomplete: arbitrary expressions and lexicographic measures are not
//! inferred. Cycles between distinct function bodies are rejected before any
//! facts are published; a direct self-edge is checked by measure inference.
//!
//! ## Scope preservation
//!
//! Entry formals are renamed to internal proof-only names using the existing
//! simultaneous capture-avoiding substitution. This keeps the current measure
//! distinct from same-name variables bound around a recursive call. Path
//! guards and quantifiers are retained in lexical order, so outer guards never
//! move under an inner binder. Both quantifier kinds require universal checks.

use std::collections::{BTreeSet, HashMap, HashSet};

use super::{forall, imply_all};
use crate::{smt_encoding, substitution};
use slang::ast::{Expr, ExprKind, Function, Op, PrefixOp, Type, Var};
use slang_ui::prelude::*;

/// Verifies a ranking measure, or reports one error at the function name.
/// Returns immediately for a body with no direct self-calls. The caller must
/// reject mutually recursive definitions and prove body/call safety first.
pub(super) fn prove<'st, B>(
    cx: &'st slang_ui::Context,
    solver: &mut smtlib::Solver<'st, B>,
    function: &Function,
    body: &Expr,
    assumptions: &[Expr],
) -> Result<bool>
where
    B: smtlib::Backend,
{
    let formals: Vec<_> = function
        .args
        .iter()
        .enumerate()
        .map(|(index, formal)| {
            let mut formal = formal.clone();
            formal.name.ident = format!("@pv_term_{}_{index}", function.span.start());
            formal
        })
        .collect();
    let replacements: Vec<_> = formals
        .iter()
        .map(|formal| Expr::ident(formal.name.as_str(), &formal.ty))
        .collect();
    let substitutions: Vec<_> = function
        .args
        .iter()
        .zip(&replacements)
        .map(|(formal, replacement)| (formal.name.as_str(), replacement))
        .collect();
    let body = substitution::substitute_free_idents(body, &substitutions);
    let mut calls = Vec::new();
    collect_calls(&body, function, &mut Vec::new(), &mut calls);
    if calls.is_empty() {
        return Ok(true);
    }
    let assumptions: Vec<_> = assumptions
        .iter()
        .map(|expr| substitution::substitute_free_idents(expr, &substitutions))
        .collect();

    for template in candidates(function) {
        let current = substitution::substitute_free_idents(&template, &substitutions);
        if !is_valid(
            cx,
            solver,
            &formals,
            &assumptions,
            Expr::num(0).le(&current),
        )? {
            continue;
        }
        let mut decreases = true;
        for call in &calls {
            let actuals: Vec<_> = function
                .args
                .iter()
                .zip(&call.args)
                .map(|(formal, actual)| (formal.name.as_str(), actual))
                .collect();
            let next = substitution::substitute_free_idents(&template, &actuals);
            let obligation = call.in_context(next.lt(&current));
            if !is_valid(cx, solver, &formals, &assumptions, obligation)? {
                decreases = false;
                break;
            }
        }
        if decreases {
            return Ok(true);
        }
    }

    cx.error(
        function.name.span,
        "Cannot prove function termination with the supported integer-difference measures",
    );
    Ok(false)
}

/// A quiet trial never turns a failed candidate into a user-visible error.
fn is_valid<'st, B>(
    cx: &'st slang_ui::Context,
    solver: &mut smtlib::Solver<'st, B>,
    formals: &[Var],
    assumptions: &[Expr],
    formula: Expr,
) -> Result<bool>
where
    B: smtlib::Backend,
{
    let formula = forall(formals, imply_all(assumptions, formula));
    let formula = smt_encoding::boolean(&formula, cx.smt_st())?;
    let result = solver.scope(|solver| {
        solver.assert(!formula)?;
        solver.check_sat()
    })?;
    Ok(matches!(result, smtlib::SatResult::Unsat))
}

/// Generates a finite, deterministic search space without inspecting the
/// function's result or candidate postconditions. Integer literals include
/// negative constants; negation uses checked arithmetic for the i64 boundary.
fn candidates(function: &Function) -> Vec<Expr> {
    let integers: Vec<_> = function
        .args
        .iter()
        .filter(|arg| arg.ty == Type::Int)
        .map(|arg| Expr::ident(arg.name.as_str(), &arg.ty))
        .collect();
    let mut constants = BTreeSet::from([0]);
    for requirement in function.requires() {
        visit(requirement, &mut |expr| match &expr.kind {
            ExprKind::Num(value) => {
                constants.insert(*value);
            }
            ExprKind::Prefix(PrefixOp::Neg, inner) => {
                if let ExprKind::Num(value) = inner.kind {
                    if let Some(negative) = value.checked_neg() {
                        constants.insert(negative);
                    }
                }
            }
            _ => {}
        });
    }
    let mut candidates = Vec::new();
    let mut seen = HashSet::new();
    let mut push = |expr: Expr| {
        if seen.insert(expr.to_string()) {
            candidates.push(expr);
        }
    };
    for (index, parameter) in integers.iter().enumerate() {
        for constant in &constants {
            let constant = Expr::num(*constant);
            push(parameter.sub(&constant));
            push(constant.sub(parameter));
        }
        for (other_index, other) in integers.iter().enumerate() {
            if index != other_index {
                push(parameter.sub(other));
            }
        }
    }
    candidates
}

/// A call keeps the lexical ordering of guards and binders. Flattening these
/// into a conjunction under all binders could capture an outer guard's name.
struct RecursiveCall {
    /// Actual arguments after entry formals have been renamed for the proof.
    args: Vec<Expr>,
    /// Guards and local binders from the outermost scope to the call site.
    context: Vec<CallScope>,
}

#[derive(Clone)]
enum CallScope {
    Guard(Expr),
    Quantifier(Vec<Var>),
}

impl RecursiveCall {
    /// Wraps a check from the call site back out through its lexical scopes.
    fn in_context(&self, mut formula: Expr) -> Expr {
        for scope in self.context.iter().rev() {
            formula = match scope {
                CallScope::Guard(guard) => guard.imp(&formula),
                CallScope::Quantifier(variables) => forall(variables, formula),
            };
        }
        formula
    }
}

/// Collects self-calls without inlining. Actual arguments are visited first.
/// Implication and ITE are path-sensitive; other operators are strict, as in
/// well-definedness. Quantified calls are conservatively checked universally.
fn collect_calls(
    expr: &Expr,
    current: &Function,
    context: &mut Vec<CallScope>,
    calls: &mut Vec<RecursiveCall>,
) {
    match &expr.kind {
        ExprKind::Prefix(_, inner) => collect_calls(inner, current, context, calls),
        ExprKind::Infix(left, Op::Imp, right) => {
            collect_calls(left, current, context, calls);
            context.push(CallScope::Guard(left.as_ref().clone()));
            collect_calls(right, current, context, calls);
            context.pop();
        }
        ExprKind::Infix(left, _, right) => {
            collect_calls(left, current, context, calls);
            collect_calls(right, current, context, calls);
        }
        ExprKind::Ite(condition, yes, no) => {
            collect_calls(condition, current, context, calls);
            context.push(CallScope::Guard(condition.as_ref().clone()));
            collect_calls(yes, current, context, calls);
            context.pop();
            context.push(CallScope::Guard(!condition.as_ref().clone()));
            collect_calls(no, current, context, calls);
            context.pop();
        }
        ExprKind::Quantifier(_, variables, body) => {
            context.push(CallScope::Quantifier(variables.clone()));
            collect_calls(body, current, context, calls);
            context.pop();
        }
        ExprKind::FunctionCall { args, function, .. } => {
            for arg in args {
                collect_calls(arg, current, context, calls);
            }
            let target = function.get().expect("type-checked function reference");
            if target.name == current.name {
                assert_eq!(target.args.len(), args.len(), "type-checked call arity");
                calls.push(RecursiveCall {
                    args: args.clone(),
                    context: context.clone(),
                });
            }
        }
        _ => {}
    }
}

/// Finds every function belonging to a body-call cycle involving distinct
/// declarations. Reachability is computed before publishing any facts. A
/// direct self-edge is permitted and checked by ranking-measure inference;
/// a cycle through another function is explicitly unsupported, even if a
/// branch is operationally unreachable. Acyclic forward calls are unchanged.
pub(super) fn mutually_recursive(file: &slang::SourceFile) -> HashSet<String> {
    let mut graph = HashMap::new();
    for function in file.functions() {
        let mut callees = HashSet::new();
        if let Some(body) = &function.body {
            visit(body, &mut |expr| {
                if let ExprKind::FunctionCall { function, .. } = &expr.kind {
                    callees.insert(
                        function
                            .get()
                            .expect("type-checked function reference")
                            .name
                            .ident
                            .clone(),
                    );
                }
            });
        }
        graph.insert(function.name.ident.clone(), callees);
    }
    let mut unsupported = HashSet::new();
    for (name, callees) in &graph {
        for callee in callees.iter().filter(|callee| *callee != name) {
            let mut pending = vec![callee.as_str()];
            let mut visited = HashSet::new();
            while let Some(next) = pending.pop() {
                if next == name {
                    unsupported.insert(name.clone());
                    break;
                }
                if visited.insert(next) {
                    if let Some(callees) = graph.get(next) {
                        pending.extend(callees.iter().map(String::as_str));
                    }
                }
            }
        }
    }
    unsupported
}

/// Shared syntax-only walk for collecting requirement literals and call-graph
/// edges. This visitor deliberately does not expand referenced declarations.
fn visit(expr: &Expr, visitor: &mut impl FnMut(&Expr)) {
    visitor(expr);
    match &expr.kind {
        ExprKind::Prefix(_, body) | ExprKind::Quantifier(_, _, body) => visit(body, visitor),
        ExprKind::Infix(left, _, right) => {
            visit(left, visitor);
            visit(right, visitor);
        }
        ExprKind::Ite(condition, yes, no) => {
            visit(condition, visitor);
            visit(yes, visitor);
            visit(no, visitor);
        }
        ExprKind::FunctionCall { args, .. } => {
            for arg in args {
                visit(arg, visitor);
            }
        }
        _ => {}
    }
}

#[cfg(test)]
#[path = "tests/function_termination_tests.rs"]
mod tests;
