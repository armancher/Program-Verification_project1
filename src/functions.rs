//! # Extension Feature 6: user-defined functions
//!
//! User-defined functions are total SMT functions. All signatures are declared
//! before any definition is checked, so recursive calls and calls to later
//! declarations can be translated. A function's logical facts are published
//! only after every required verification step succeeds.
//!
//! For a function `f(args)` with requirements `R`, body `B`, and an `ensures`
//! clause `E`, the concrete-function pipeline proves:
//!
//! ```text
//! forall args :: def(R)
//! forall args :: def(R) ==> R ==> def(B)
//! forall args :: def(R) ==> R ==> def(E[result := f(args)])
//! forall args :: def(R) ==> R ==> def(B) ==> def(E[result := B])
//! forall args :: def(R) ==> R ==> def(B) ==> def(E[result := B])
//!                ==> E[result := B]
//! ```
//!
//! Body safety, including recursive-call preconditions, is checked without
//! the current function's candidate contract. Only after all body safety
//! checks pass and termination is proved do we collect induction facts at
//! actual recursive calls. Each
//! fact has the form `path && R[args := actuals] ==> E[result := f(actuals)]`.
//! These facts are additional pointwise antecedents of the last two checks,
//! inside the same `forall args`; they are never separate universal solver
//! assumptions. Thus a call in one branch cannot justify another branch or
//! make an inconsistent contract prove its own base case. The definition
//! equation is likewise unavailable during these checks.
//!
//! If every check succeeds, the verifier atomically publishes the proved
//! safety lemmas, the guarded definition
//! `forall args :: R ==> f(args) == B`, and guarded postconditions
//! `forall args :: R ==> E[result := f(args)]`. Guarding both facts leaves a
//! partial function unconstrained outside its precondition. At a valid call,
//! the call-site check establishes `R`, after which the published postcondition
//! is available for modular reasoning. Abstract functions omit the
//! body-related checks and definition equation, but still require their
//! requirements and postconditions to be well-defined under the same guard.
//! As with domain axioms, the verifier does not check consistency of these
//! trusted global contracts on legal inputs. A contradictory contract can
//! therefore still make the global SMT context inconsistent.
//!
//! Signatures are available for forward references, but verified facts are
//! published in source order. Self-recursion is supported through the
//! call-local induction hypotheses above. Cycles between distinct function
//! bodies are detected before any function facts are published and rejected
//! explicitly. Proofs needing facts of a later declaration remain incomplete.
//!
//! # Recursive termination without new slang annotations
//!
//! [`termination`] tries integer differences `p - k`, `k - p`, and `p - q`,
//! where `p`, `q` are distinct integer parameters and `k` is zero or an integer
//! constant occurring in the requirements. One measure must be nonnegative
//! under the requirements and strictly decrease at every direct recursive call
//! on its evaluation path. Call legality is established first and supplies
//! nonnegativity for the next invocation. Neither check uses the current
//! candidate postconditions. Failed/unknown candidate trials are silent;
//! failure of all candidates is a source error and prevents publication.
//!
//! Without this gate, recursion could circularly justify an inconsistent
//! contract (for example `ensures false` with an unconditional self-call),
//! poisoning the global solver. Inconsistent defining equations are another
//! risk. Abstract contracts remain trusted, as are domain axioms; no general
//! consistency check is performed for them.
//!
//! The search is deliberately incomplete: more complex or lexicographic
//! measures and mutual recursion are unsupported. slang itself is unchanged;
//! it has no function `decreases` field. Such a field could make the measure
//! explicit and support additional cases without heuristic inference.
//! Limited-function encoding to control SMT unfolding is a separate,
//! unimplemented refinement, not a proof of source-function termination.
//!
//! Requiring call legality without induction facts is conservative: a legal
//! call whose precondition needs an earlier recursive result may be rejected.
//!
//! Function calls are handled by [`crate::well_definedness`]: actual arguments
//! are checked recursively, formal parameters are simultaneously substituted
//! in every requirement, and each instantiated requirement becomes a safety
//! check at the call site. Bodies and postconditions are not expanded there;
//! the SMT solver instantiates the published universal axioms.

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
            // A candidate contract must never establish its own call's
            // legality. Collect facts only after every body check succeeds;
            // keep them under the same formal binders as the proof target.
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

fn definition(function: &Function, call: &Expr, body: &Expr, requirements: &[Expr]) -> Expr {
    let equation = call.eq(body);
    guarded_contract(&function.args, requirements, equation).with_span(function.span)
}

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
