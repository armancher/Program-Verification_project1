//! # Extension Feature 6: user-defined functions
//!
//! Functions are represented by total SMT symbols. Concrete definitions are
//! checked before their logical facts are published; abstract functions supply
//! trusted contracts. All signatures are declared first, allowing forward
//! references without assuming an unchecked definition or postcondition.
//!
//! ## Definition pipeline
//!
//! For requirements `R`, body `B`, and each postcondition `E`:
//!
//! ```text
//! reject cycles between distinct function bodies
//! prove def(R) without assuming R
//! under R and proved requirement checks, prove def(E[result := f(args)])
//! for a concrete body:
//!     prove def(B), including call preconditions, without induction facts
//!     prove recursive termination before using induction facts
//!     for each E independently:
//!         prove its safety checks with result replaced by B
//!         use those proved checks to prove E[result := B]
//! publish facts only if every required check succeeds
//! ```
//!
//! Proofs universally quantify formal parameters. Safety is collected before
//! substituting `B` into postconditions, so the return expression's own safety
//! is not checked twice. Only proved safety checks are reused in later proofs.
//! Abstract functions omit body, termination, and implementation checks.
//!
//! ## Recursive reasoning
//!
//! After body safety and termination succeed, each direct recursive call
//! contributes `path && R[actuals] ==> E[result := f(actuals)]`. These facts
//! guard the implementation proofs under the same formal-parameter binders;
//! they are not independent universal solver assumptions. The current
//! definition is unavailable, and a recursive contract cannot justify its own
//! call's legality or hide an incorrect base case.
//!
//! [`termination`] searches for one integer-difference measure that is
//! nonnegative on entry and decreases at every recursive call. Failure to
//! find one prevents publication; it does not establish divergence. This gate
//! also prevents nonterminating recursion from circularly justifying an
//! inconsistent contract or introducing an inconsistent defining equation.
//!
//! ## Publication and calls
//!
//! Successful concrete verification publishes proved safety lemmas, the
//! definition `forall args :: R ==> f(args) == B`, and each postcondition
//! `forall args :: R ==> E[result := f(args)]`. Outside `R` these facts impose
//! no definition or postcondition. A failed function contributes only its
//! previously declared signature. Abstract contracts, like domain axioms,
//! remain trusted: their consistency is not checked.
//!
//! The following distinguishes pointwise proof assumptions from global lemmas:
//!
//! | Fact | Reused locally | Published after complete success |
//! |---|---|---|
//! | Proved requirement safety | Public contract safety, body, and implementation proofs | Yes |
//! | Proved body safety | Implementation safety and postcondition proofs | Yes |
//! | Proved public safety of `E[result := f(args)]` | Gates implementation checking; not added to its assumptions | Yes |
//! | Proved implementation safety of `E[result := B]` | Only that postcondition's truth proof | No |
//! | Guarded recursive-call contracts | Implementation safety and truth proofs after the termination gate | No |
//!
//! Local assumptions stay inside the proof's formal-parameter quantifier.
//! Global safety lemmas retain their proof guards and universal binders; they
//! are not unguarded facts about arbitrary inputs. Failed/unknown checks are
//! never retained, and any required failure prevents all publication for that
//! function. One postcondition's truth is not used to prove another.
//!
//! [`crate::well_definedness`] checks actual arguments and simultaneously
//! substitutes them into the callee's requirements. Calls remain expressions;
//! the solver uses the published axioms rather than an inlined call body.
//!
//! ## Limits and tests
//!
//! Function facts are published in source order. Proofs needing a later
//! declaration's facts may fail. Mutual recursion is rejected explicitly;
//! complex and lexicographic termination measures are unsupported. Call
//! legality cannot rely on an earlier recursive result's candidate contract.
//! No slang syntax is changed. Limited unfolding to control solver matching
//! loops is not implemented and is distinct from termination checking.
//!
//! `tests/function-*.slang` covers concrete/abstract functions, call safety,
//! recursive contracts, inferred termination, and rejected mutual recursion.

use crate::obligation::Obligation;
use crate::{encode_obligations, smt_encoding, substitution, verify_obligations, well_definedness};
use slang::ast::{Expr, ExprKind, Function, FunctionRef, Op, Quantifier, Specification};
use slang_ui::prelude::*;

#[path = "function_termination.rs"]
mod termination;

/// Declares every user-defined function signature without adding logical
/// constraints. Doing this before verification supports recursion and forward
/// references while keeping an invalid function otherwise uninterpreted.
pub(crate) fn declare_signatures<'st, B>(
    file: &slang::SourceFile,
    storage: &'st smtlib::Storage,
    solver: &mut smtlib::Solver<'st, B>,
) -> Result<()>
where
    B: smtlib::Backend,
{
    for function in file.functions() {
        solver.declare_fun(&function.smt(storage)?)?;
    }
    Ok(())
}

/// Rejects unsupported mutual recursion before publication, then verifies
/// remaining functions in source order. All signatures were declared earlier.
pub(crate) fn verify_all<'st, B>(
    cx: &'st slang_ui::Context,
    solver: &mut smtlib::Solver<'st, B>,
    file: &slang::SourceFile,
) -> Result<()>
where
    B: smtlib::Backend,
{
    let unsupported = termination::mutually_recursive(file);
    for function in file.functions() {
        if unsupported.contains(function.name.as_str()) {
            cx.error(
                function.name.span,
                "Mutually recursive functions are not supported",
            );
        } else {
            verify(cx, solver, file, &function)?;
        }
    }
    Ok(())
}

/// Verifies one function and publishes its facts only if the whole pipeline
/// succeeds. The file-wide call graph has already excluded mutual recursion.
fn verify<'st, B>(
    cx: &'st slang_ui::Context,
    solver: &mut smtlib::Solver<'st, B>,
    file: &slang::SourceFile,
    function: &Function,
) -> Result<()>
where
    B: smtlib::Backend,
{
    let function_ref = file.get_function_ref(function.name.ident.clone());
    let call = call_with_formals(function, function_ref);
    let requirements: Vec<_> = function.requires().cloned().collect();

    let requirement_checks: Vec<_> = requirements
        .iter()
        .flat_map(well_definedness::proof_obligations)
        .collect();
    let requirement_result =
        prove_checks(cx, solver, &function.args, &[], &requirement_checks, true)?;

    let ensures: Vec<_> = function
        .specifications
        .iter()
        .filter_map(|specification| match specification {
            Specification::Ensures { span, expr } => Some((*span, expr.clone())),
            _ => None,
        })
        .collect();

    let mut public_assumptions: Vec<_> = requirement_result
        .proved_checks
        .iter()
        .map(|check| check.formula.clone())
        .collect();
    public_assumptions.extend(requirements.iter().cloned());

    // The public form of each postcondition uses the function call as result.
    // Both its safety and truth are guarded by the function requirements, so
    // no property is imposed on the function's unspecified, illegal inputs.
    let mut public_ensure_checks = Vec::new();
    let mut postcondition_axioms = Vec::new();
    for (_, ensure) in &ensures {
        public_ensure_checks.extend(well_definedness::proof_obligations(ensure).into_iter().map(
            |mut check| {
                check.formula = substitution::substitute_result(&check.formula, &call);
                check
            },
        ));
        postcondition_axioms.push(guarded_contract(
            &function.args,
            &requirements,
            substitution::substitute_result(ensure, &call),
        ));
    }
    let public_ensure_result = prove_checks(
        cx,
        solver,
        &function.args,
        &public_assumptions,
        &public_ensure_checks,
        true,
    )?;

    let mut succeeded = requirement_result.all_proved && public_ensure_result.all_proved;
    let mut body_safety_lemmas = Vec::new();
    let mut definition_axiom = None;

    if let Some(body) = &function.body {
        // Candidate postconditions may be used only after their public safety
        // checks have all passed. They are induction hypotheses, not yet
        // globally published facts.
        if public_ensure_result.all_proved {
            let mut entry_assumptions: Vec<_> = requirement_result
                .proved_checks
                .iter()
                .map(|check| check.formula.clone())
                .collect();
            entry_assumptions.extend(requirements.iter().cloned());

            let body_checks = well_definedness::proof_obligations(body);
            let body_result = prove_checks(
                cx,
                solver,
                &function.args,
                &entry_assumptions,
                &body_checks,
                true,
            )?;
            succeeded &= body_result.all_proved;
            body_safety_lemmas.extend(body_result.proved_lemmas);

            // Termination must not be justified by the candidate contract.
            // Safety failures already prevent publication; avoid trying to
            // establish a ranking measure from ill-defined requirements/body.
            if requirement_result.all_proved
                && body_result.all_proved
                && !termination::prove(cx, solver, function, body, &entry_assumptions)?
            {
                return Ok(());
            }

            let mut implementation_assumptions = entry_assumptions;
            implementation_assumptions.extend(
                body_result
                    .proved_checks
                    .iter()
                    .map(|check| check.formula.clone()),
            );
            // Use induction facts only after requirement/body safety and the
            // termination gate pass. Keep them under the proof's formals.
            if requirement_result.all_proved && body_result.all_proved {
                collect_recursive_call_facts(body, function, None, &mut implementation_assumptions);
            }

            for (span, ensure) in &ensures {
                // Compute safety before substituting the body. This checks the
                // postcondition expression itself without evaluating `B` a
                // second time; `def(B)` was handled just above.
                let implementation_checks: Vec<_> = well_definedness::proof_obligations(ensure)
                    .into_iter()
                    .map(|mut check| {
                        check.formula = substitution::substitute_result(&check.formula, body);
                        check
                    })
                    .collect();
                let implementation_result = prove_checks(
                    cx,
                    solver,
                    &function.args,
                    &implementation_assumptions,
                    &implementation_checks,
                    false,
                )?;
                succeeded &= implementation_result.all_proved;

                let mut postcondition_assumptions = implementation_assumptions.clone();
                postcondition_assumptions.extend(
                    implementation_result
                        .proved_checks
                        .iter()
                        .map(|check| check.formula.clone()),
                );
                let postcondition = Obligation::new(
                    substitution::substitute_result(ensure, body),
                    *span,
                    "Function postcondition might not hold".to_owned(),
                );
                let postcondition_result = prove_checks(
                    cx,
                    solver,
                    &function.args,
                    &postcondition_assumptions,
                    std::slice::from_ref(&postcondition),
                    false,
                )?;
                succeeded &= postcondition_result.all_proved;
            }

            definition_axiom = Some(definition(function, &call, body, &requirements));
        } else {
            // Without well-defined induction hypotheses, continuing with the
            // recursive implementation checks would create derived failures.
            succeeded = false;
        }
    }

    if succeeded {
        // Publication is deliberately atomic: a failed definition leaves only
        // its previously declared uninterpreted signature in the solver.
        for lemma in requirement_result
            .proved_lemmas
            .into_iter()
            .chain(public_ensure_result.proved_lemmas)
            .chain(body_safety_lemmas)
        {
            solver.assert(smt_encoding::boolean(&lemma, cx.smt_st())?)?;
        }
        if let Some(definition_axiom) = definition_axiom {
            solver.assert(smt_encoding::boolean(&definition_axiom, cx.smt_st())?)?;
        }
        for postcondition in postcondition_axioms {
            solver.assert(smt_encoding::boolean(&postcondition, cx.smt_st())?)?;
        }
    }

    Ok(())
}

struct CheckResult {
    /// Original, pointwise checks. These can be placed in the antecedent of a
    /// later obligation under the same quantified formal parameters.
    proved_checks: Vec<Obligation>,
    /// Fully guarded and universally quantified formulas suitable for global
    /// publication after the complete function succeeds.
    proved_lemmas: Vec<Expr>,
    all_proved: bool,
}

/// Proves checks independently under the same pointwise assumptions.
///
/// Only checks actually proved are returned for use in later antecedents. The
/// assumptions, including call-local induction facts, stay inside the same
/// universal quantifier as the target. No candidate contract is asserted as
/// an independent solver axiom during these checks.
fn prove_checks<'st, B>(
    cx: &'st slang_ui::Context,
    solver: &mut smtlib::Solver<'st, B>,
    formals: &[slang::ast::Var],
    assumptions: &[Expr],
    checks: &[Obligation],
    retain_as_lemmas: bool,
) -> Result<CheckResult>
where
    B: smtlib::Backend,
{
    let mut proved_checks = Vec::new();
    let mut proved_lemmas = Vec::new();

    for check in checks {
        let mut guarded = check.clone();
        guarded.formula = imply_all(assumptions, guarded.formula);
        guarded.formula = forall(formals, guarded.formula);
        let encoded = encode_obligations(cx, vec![guarded.clone()])?;

        let proved = verify_obligations(cx, solver, encoded)?;

        if !proved.is_empty() {
            proved_checks.push(check.clone());
            if retain_as_lemmas {
                proved_lemmas.push(guarded.formula);
            }
        }
    }

    Ok(CheckResult {
        all_proved: proved_checks.len() == checks.len(),
        proved_checks,
        proved_lemmas,
    })
}

/// Builds the symbolic call used to express the public contract and definition.
fn call_with_formals(function: &Function, function_ref: FunctionRef) -> Expr {
    let arguments = function
        .args
        .iter()
        .map(|argument| Expr::ident(argument.name.as_str(), &argument.ty))
        .collect();
    Expr::call(function.name.clone(), arguments, function_ref).with_span(function.name.span)
}

/// Collects candidate postconditions only at direct recursive calls.
///
/// Callers must first prove the body's safety without these facts. Traversal
/// records expression evaluation paths, not executions or values: implication
/// and conditional branches extend the guard; ordinary operators are strict,
/// consistently with well-definedness. Actual arguments are visited first,
/// but the called body is never expanded. Only simultaneous, capture-avoiding
/// substitution instantiates its contract.
///
/// Quantified facts are conservatively universal for either quantifier kind.
/// Outer guards stay outside the binders to avoid capturing their free names.
/// Returned expressions are pointwise proof assumptions, not global lemmas.
fn collect_recursive_call_facts(
    expr: &Expr,
    current: &Function,
    guard: Option<&Expr>,
    facts: &mut Vec<Expr>,
) {
    match &expr.kind {
        ExprKind::Prefix(_, operand) => {
            collect_recursive_call_facts(operand, current, guard, facts)
        }
        ExprKind::Infix(left, Op::Imp, right) => {
            collect_recursive_call_facts(left, current, guard, facts);
            let right_guard = extend_path(guard, left);
            collect_recursive_call_facts(right, current, Some(&right_guard), facts);
        }
        ExprKind::Infix(left, _, right) => {
            collect_recursive_call_facts(left, current, guard, facts);
            collect_recursive_call_facts(right, current, guard, facts);
        }
        ExprKind::Ite(condition, then_expr, else_expr) => {
            collect_recursive_call_facts(condition, current, guard, facts);
            let then_guard = extend_path(guard, condition);
            collect_recursive_call_facts(then_expr, current, Some(&then_guard), facts);
            let negated_condition = !condition.as_ref().clone();
            let else_guard = extend_path(guard, &negated_condition);
            collect_recursive_call_facts(else_expr, current, Some(&else_guard), facts);
        }
        ExprKind::Quantifier(_, variables, body) => {
            let mut local_facts = Vec::new();
            collect_recursive_call_facts(body, current, None, &mut local_facts);
            for fact in local_facts {
                let quantified = forall(variables, fact);
                facts.push(match guard {
                    Some(guard) => guard.imp(&quantified),
                    None => quantified,
                });
            }
        }
        ExprKind::FunctionCall { args, function, .. } => {
            for argument in args {
                collect_recursive_call_facts(argument, current, guard, facts);
            }
            let target = function
                .get()
                .expect("type-checked function call must have a resolved target");
            if target.name != current.name {
                return;
            }
            assert_eq!(target.args.len(), args.len(), "type-checked call arity");
            let substitutions: Vec<_> = target
                .args
                .iter()
                .zip(args)
                .map(|(formal, actual)| (formal.name.as_str(), actual))
                .collect();
            let mut assumptions: Vec<_> = guard.cloned().into_iter().collect();
            assumptions.extend(target.requires().map(|requirement| {
                substitution::substitute_free_idents(requirement, &substitutions)
            }));
            for ensure in target.ensures() {
                let instantiated = substitution::substitute_free_idents(ensure, &substitutions);
                let instantiated = substitution::substitute_result(&instantiated, expr);
                facts.push(imply_all(&assumptions, instantiated));
            }
        }
        _ => {}
    }
}

/// Extends the evaluation path without changing the original expression.
fn extend_path(guard: Option<&Expr>, condition: &Expr) -> Expr {
    match guard {
        Some(guard) => guard.and(condition),
        None => condition.clone(),
    }
}

/// Guards the defining equation so illegal inputs remain unspecified.
fn definition(function: &Function, call: &Expr, body: &Expr, requirements: &[Expr]) -> Expr {
    let equation = call.eq(body);
    guarded_contract(&function.args, requirements, equation).with_span(function.span)
}

/// Closes a public fact as `forall formals :: requirements ==> formula`.
fn guarded_contract(formals: &[slang::ast::Var], requirements: &[Expr], formula: Expr) -> Expr {
    let guarded = conjunction(requirements)
        .map(|requirements| requirements.imp(&formula))
        .unwrap_or(formula);
    forall(formals, guarded)
}

fn conjunction(expressions: &[Expr]) -> Option<Expr> {
    expressions
        .iter()
        .cloned()
        .reduce(|left, right| left.and(&right))
}

fn imply_all(assumptions: &[Expr], mut formula: Expr) -> Expr {
    let span = formula.span;
    for assumption in assumptions.iter().rev() {
        formula = assumption.imp(&formula).with_span(span);
    }
    formula
}

fn forall(formals: &[slang::ast::Var], formula: Expr) -> Expr {
    if formals.is_empty() {
        formula
    } else {
        let span = formula.span;
        Expr::quantifier(Quantifier::Forall, formals, &formula).with_span(span)
    }
}

#[cfg(test)]
#[path = "tests/functions_tests.rs"]
mod tests;
