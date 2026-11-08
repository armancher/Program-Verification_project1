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
//! For a directly recursive body, the last two checks are performed while the
//! function's candidate postconditions are available in a temporary solver
//! scope. This is the induction hypothesis used for recursion; the definition
//! equation is not in that scope, avoiding a direct circular proof. A
//! non-recursive body is checked without those candidate postconditions, so a
//! contradictory postcondition cannot prove itself through an inconsistent
//! temporary context.
//!
//! If every check succeeds, the verifier atomically publishes the proved
//! safety lemmas, the guarded definition
//! `forall args :: R ==> f(args) == B`, and guarded postconditions
//! `forall args :: R ==> E[result := f(args)]`. Guarding both facts leaves a
//! partial function unconstrained outside its precondition. At a valid call,
//! the call-site check establishes `R`, after which the postcondition remains
//! available as the induction hypothesis. Abstract functions omit the
//! body-related checks and definition equation, but still require their
//! requirements and postconditions to be well-defined under the same guard.
//! As with domain axioms, the verifier does not check consistency of these
//! trusted global contracts on legal inputs. A contradictory contract can
//! therefore still make the global SMT context inconsistent.
//!
//! Signatures are available for forward references, but verified facts are
//! published in source order. Self-recursion is supported through the
//! temporary induction hypotheses above; mutually recursive functions, or a
//! function proof that needs the contract of a later declaration, require a
//! separate dependency/SCC pipeline and are not implemented here. Termination,
//! and therefore the existence of a model for arbitrary recursive equations,
//! remains the programmer's responsibility; a limited-function encoding is
//! left to the corresponding total-correctness extension.
//!
//! Function calls are handled by [`crate::well_definedness`]: actual arguments
//! are checked recursively, formal parameters are simultaneously substituted
//! in every requirement, and each instantiated requirement becomes a safety
//! check at the call site. Bodies and postconditions are not expanded there;
//! the SMT solver instantiates the published universal axioms.

use crate::obligation::Obligation;
use crate::{encode_obligations, substitution, verify_obligations, well_definedness};
use slang::ast::{Expr, ExprKind, Function, FunctionRef, Quantifier, Specification};
use slang_ui::prelude::*;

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

/// Verifies one function and publishes its facts only if the whole pipeline
/// succeeds.
pub(crate) fn verify<'st, B>(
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
    let requirement_result = prove_checks(
        cx,
        solver,
        &function.args,
        &[],
        &requirement_checks,
        &[],
        true,
    )?;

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
        &[],
        true,
    )?;

    let mut succeeded = requirement_result.all_proved && public_ensure_result.all_proved;
    let mut body_safety_lemmas = Vec::new();
    let mut definition_axiom = None;

    if let Some(body) = &function.body {
        // Candidate postconditions are induction hypotheses only when the body
        // actually calls this function. Giving them to a non-recursive body
        // could make an inconsistent contract prove its own implementation.
        let induction_hypotheses: &[Expr] = if contains_self_call(body, function) {
            &postcondition_axioms
        } else {
            &[]
        };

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
                induction_hypotheses,
                true,
            )?;
            succeeded &= body_result.all_proved;
            body_safety_lemmas.extend(body_result.proved_lemmas);

            let mut implementation_assumptions = entry_assumptions;
            implementation_assumptions.extend(
                body_result
                    .proved_checks
                    .iter()
                    .map(|check| check.formula.clone()),
            );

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
                    induction_hypotheses,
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
                    induction_hypotheses,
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
            solver.assert(lemma.smt(cx.smt_st())?.as_bool()?)?;
        }
        if let Some(definition_axiom) = definition_axiom {
            solver.assert(definition_axiom.smt(cx.smt_st())?.as_bool()?)?;
        }
        for postcondition in postcondition_axioms {
            solver.assert(postcondition.smt(cx.smt_st())?.as_bool()?)?;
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
/// optional hypotheses are asserted in a fresh temporary scope for every
/// query; they are used for recursive reasoning and never escape that scope.
fn prove_checks<'st, B>(
    cx: &'st slang_ui::Context,
    solver: &mut smtlib::Solver<'st, B>,
    formals: &[slang::ast::Var],
    assumptions: &[Expr],
    checks: &[Obligation],
    hypotheses: &[Expr],
    retain_as_lemmas: bool,
) -> Result<CheckResult>
where
    B: smtlib::Backend,
{
    let hypothesis_formulas: Vec<_> = hypotheses
        .iter()
        .map(|hypothesis| -> Result<_> { Ok(hypothesis.smt(cx.smt_st())?.as_bool()?) })
        .collect::<Result<_>>()?;
    let mut proved_checks = Vec::new();
    let mut proved_lemmas = Vec::new();

    for check in checks {
        let mut guarded = check.clone();
        guarded.formula = imply_all(assumptions, guarded.formula);
        guarded.formula = forall(formals, guarded.formula);
        let encoded = encode_obligations(cx, vec![guarded.clone()])?;

        let proved = solver.scope(|solver| {
            for hypothesis in &hypothesis_formulas {
                solver.assert(*hypothesis)?;
            }
            verify_obligations(cx, solver, encoded)
        })?;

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

/// Returns whether `expr` contains a direct call to `current`.
///
/// Function references have already been resolved by type checking, so the
/// comparison uses the referenced declaration rather than only the spelling at
/// the call site. Calls nested in arguments and every composite expression are
/// inspected recursively. Mutual recursion intentionally requires a separate
/// call-graph/SCC analysis and is not detected here.
fn contains_self_call(expr: &Expr, current: &Function) -> bool {
    match &expr.kind {
        ExprKind::Prefix(_, operand) => contains_self_call(operand, current),
        ExprKind::Infix(left, _, right) => {
            contains_self_call(left, current) || contains_self_call(right, current)
        }
        ExprKind::Ite(condition, then_expr, else_expr) => {
            contains_self_call(condition, current)
                || contains_self_call(then_expr, current)
                || contains_self_call(else_expr, current)
        }
        ExprKind::Quantifier(_, _, body) => contains_self_call(body, current),
        ExprKind::FunctionCall { args, function, .. } => {
            let target = function
                .get()
                .expect("type-checked function call must have a resolved target");
            target.name == current.name
                || args
                    .iter()
                    .any(|argument| contains_self_call(argument, current))
        }
        _ => false,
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
