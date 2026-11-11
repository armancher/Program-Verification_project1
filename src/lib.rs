//! # Slang verifier
//!
//! This crate implements a source-labelled verification pipeline for slang
//! programs. Parsing and type checking are provided by `slang`; this crate
//! lowers the checked AST to an intermediate verification language (IVL),
//! propagates proof obligations backwards, converts them to SMT, and reports
//! failed obligations at their source locations.
//!
//! ## Core Feature A: loop-free methods
//!
//! Core Feature A provides the shared foundation for verifying a method whose
//! body contains declarations, assignments, sequences, `assume`, `assert`,
//! ordered `match` commands, contracts, and an optional final `return`.
//!
//! The verification pipeline is:
//!
//! ```text
//! checked slang AST
//!     -> supported-return-position check
//!     -> AST with unique local declaration names
//!     -> source-spanned IVL commands
//!     -> labelled proof obligations
//!     -> existential lowering and SMT conversion
//!     -> independent solver checks and diagnostics
//! ```
//!
//! ### AST and IVL encoding
//!
//! Before IVL translation, `scopes::resolve_locals` gives each local
//! declaration and for index a unique internal name, respecting lexical scope
//! and quantifier bindings. Method parameters and specifications retain their
//! names. The retained final return comes from the same resolved body as IVL,
//! so substituting `result` refers to the correct local declaration.
//!
//! Initialized declarations and assignments become IVL assignments;
//! uninitialized declarations become `Havoc`. Sequences retain source order.
//! An ordered `match` is encoded as nested nondeterministic choices: a guard is
//! considered only after all earlier guards were false, and execution falls
//! through when no guard is enabled.
//!
//! A final return expression is retained in `EncodedMethod` rather than in a
//! dedicated IVL command. It is substituted capture-avoidantly for `result`
//! in each postcondition. This representation relies on the Core A restriction
//! that a value-returning method ends with its return command.
//! `unsupported_returns` rejects earlier returns, including those inside
//! branches and loops, before translating the affected method.
//!
//! ### Proof obligations
//!
//! Every property is represented by an [`Obligation`] containing its formula,
//! source span, and failure message. Obligations remain slang expressions
//! until `encode_obligations` converts them to SMT. Keeping a list of
//! obligations preserves separate diagnostics for assertions, expression
//! safety, postconditions, and loop invariants.
//!
//! `wp_obligations` propagates an arbitrary continuation backwards through
//! IVL. In particular:
//!
//! - `Assume F` changes each downstream property `G` into `F ==> G`;
//! - `Assert F` creates an obligation for `F` and also guards downstream
//!   properties with `F`, preventing cascading diagnostics;
//! - assignments use capture-avoiding substitution of free occurrences;
//! - havoc universally quantifies the affected variable;
//! - sequences are processed backwards and nondeterministic choices preserve
//!   obligations from every branch.
//!
//! ### Contracts
//!
//! Preconditions restrict body and postcondition obligations rather than being
//! asserted globally in the solver. Their safety formulas are both independent
//! entry obligations and antecedents of body/exit obligations. Verification
//! therefore requires those checks as well as the properties they guard.
//! Each postcondition is guarded only by its own safety checks, which remain
//! separate exit obligations. Neither its truth nor its safety checks justify
//! a different postcondition, preserving independent diagnostics.
//!
//! Unlike function proofs, this method encoding does not dynamically select
//! successful checks before building later formulas: safety checks are both
//! required properties and logical antecedents. A method verifies only if all
//! its obligations pass. Its preconditions and safety formulas are not retained
//! as file-wide solver lemmas; parameter declaration anchors add no information.
//!
//! Multiple `requires` clauses form a conjunction, not an ordered sequence.
//! Their safety checks are proved without assuming any requirement. Thus
//! `requires x != 0` does not establish the safety of a separate
//! `requires 10 / x > 0`; a guard must occur inside the expression whose
//! evaluation it protects. The same rule applies to function requirements.
//!
//! Method parameters are made visible to SMT once per method using a
//! tautological declaration anchor. This works around the dependency's failure
//! to collect free constants occurring only inside a generated quantifier and
//! does not constrain parameter values.
//!
//! ### Expression safety
//!
//! Before an expression is evaluated, `well_definedness` generates checks
//! for division and remainder by zero. Executable expressions receive IVL
//! assertions, while contracts and axioms receive direct proof obligations.
//! Calls to user-defined functions also check their arguments and preconditions.
//! For quantified expressions the implementation conservatively requires the
//! body to be well-defined for every bound value. This is sound but may be
//! incomplete for existential formulas, which is permitted by the project
//! requirements.
//!
//! ### Source locations and diagnostics
//!
//! Locations flow from the slang AST to IVL commands and then to obligations.
//! `verify_obligations` checks the negation of every property in its own
//! solver scope: `unsat` proves it, `sat` reports its stored error, and
//! `unknown` produces a warning. Independent scopes prevent one obligation
//! from becoming an assumption for an unrelated one.
//! Unsupported return positions and function-termination failures are reported
//! directly rather than through this obligation-result dispatcher.
//!
//! ### Scope and tests
//!
//! Core Feature A deliberately excludes method calls, recursion, early
//! returns, and user-defined functions. Loop verification and domain support
//! are layered on the same shared obligation engine.
//!
//! Unit tests in `src/tests/` exercise every IVL propagation rule,
//! ordered matches, contracts, return handling, and capture avoidance.
//! End-to-end examples in `tests/core-a-*.slang` cover both successful and
//! failing verification, including the examples supplied by the assignment.
//!
//! ## Extension Feature 5: domains
//!
//! `domains` describes sort/function declarations, axiom safety checks, and
//! trusted global axioms. `smt_encoding` documents the shared solver boundary.
//!
//! ## Extension Feature 6: user-defined functions
//!
//! The private `functions` module documents the complete definition and call
//! pipeline. Run `cargo doc --no-deps --document-private-items --open` to read
//! it together with the shared simultaneous, capture-avoiding substitution and
//! expression-safety machinery.
//!
//! ## Extension Feature 11: break and continue in loops
//!
//! The private `loops` module documents loop exits and the scoped lowering of
//! `broke`. Body translation uses continuations: break discards the body suffix
//! and reaches the code after the loop, while continue discards the suffix and
//! checks invariant preservation and variant decrease. Interruptions in `for`
//! bodies remain unsupported. Examples and regressions are in
//! `tests/ext-11-*.slang`; the README example is included with explicit
//! invariants and a final return required by Core A.

mod domains;
mod functions;
pub mod ivl;
mod ivl_ext;
mod loops;
mod methods;
pub mod obligation;
mod scopes;
mod smt_encoding;
mod substitution;
mod well_definedness;

#[cfg(test)]
mod tests;

use ivl::{IVLCmd, IVLCmdKind};
use obligation::Obligation;
use slang::ast::{Case, Cmd, CmdKind, Expr, ExprKind, Method, Quantifier, Specification, Var};
use slang_ui::prelude::*;

/// Analysis hook connecting the verifier pipeline to slang-ui.
pub struct App;

/// Result of translating a method into the information needed for verification.
///
/// The executable body is represented in IVL, while the expression of the
/// final `return` is retained separately for substitution of `result` in
/// postconditions. This is sufficient while returns are restricted to the end
/// of a Core Feature A method.
struct EncodedMethod {
    body: IVLCmd,
    return_expr: Option<Expr>,
}

impl slang_ui::Hook for App {
    fn analyze(&self, cx: &slang_ui::Context, file: &slang::SourceFile) -> Result<()> {
        // Parsing and type-checking diagnostics have already been reported by
        // slang-ui. Do not send unresolved AST nodes to the SMT solver.
        if file.contains_error() {
            return Ok(());
        }

        // Keep shared domain/function facts in this solver; method queries
        // below use separate temporary scopes.
        let mut solver = cx.solver()?;

        // Domain declarations belong to the whole source file and must remain
        // available while every method and proof obligation is checked. The
        // smtlib wrapper has no public, tracked operation dedicated solely to
        // declaring a sort: `declare_fun` also declares every sort appearing
        // in the function signature. Each private zero-argument domain anchor
        // therefore forces its result sort to be declared before the actual
        // uninterpreted domain functions are registered.
        for declaration in domains::declarations(file, cx.smt_st())? {
            solver.declare_fun(&declaration)?;
        }

        // Declare every user-defined function before checking any body. A
        // declaration introduces only the signature, so recursion and forward
        // references are available without assuming an unverified contract or
        // definition.
        functions::declare_signatures(file, cx.smt_st(), &mut solver)?;

        // Domain-axiom safety is proved before any axiom is available, which
        // prevents circular justification. Proven checks are retained as
        // global lemmas; failed or unknown checks are only reported.
        let axioms = domains::axioms(file);
        let axiom_checks = axioms
            .iter()
            .flat_map(|axiom| well_definedness::proof_obligations(&axiom.expr))
            .collect();
        let axiom_checks = encode_obligations(cx, axiom_checks)?;
        let proved_checks = verify_obligations(cx, &mut solver, axiom_checks)?;
        for check in proved_checks {
            solver.assert(smt_encoding::boolean(&check.formula, cx.smt_st())?)?;
        }

        // Axioms are trusted domain assumptions rather than properties to
        // prove. They remain in the file-wide scope for every method.
        for axiom in axioms {
            solver.assert(smt_encoding::boolean(&axiom.expr, cx.smt_st())?)?;
        }

        // Function facts are published atomically by the feature pipeline:
        // an invalid function leaves its signature declared but contributes no
        // safety lemma, definition equation, or postcondition axiom.
        functions::verify_all(cx, &mut solver, file)?;

        // Verify each method independently using the shared global facts.
        for m in file.methods() {
            // Core A supports only a return at the end of the method body.
            // Reject unsupported control flow before translating any of this
            // method: a return lowered to nop must never allow verification
            // of statements that would not execute in the source program.
            if let Some(body) = &m.body {
                let unsupported = unsupported_returns(&body.cmd);
                if !unsupported.is_empty() {
                    for span in unsupported {
                        cx.error(span, "Early returns are not supported; return must be the final command of the method body");
                    }
                    continue;
                }
            }
            // Convert the method body to IVL and retain its final return value
            // so that `result` can be replaced in postconditions.
            let encoded = encode_method(m.as_ref())?;

            // Encode the complete method contract into independent,
            // source-labelled proof obligations.
            let obligations = method_obligations(m.as_ref(), &encoded)?;
            let obligations = encode_obligations(cx, obligations)?;
            let parameter_anchor = parameter_declaration_anchor(m.as_ref())
                .map(|anchor| smt_encoding::boolean(&anchor, cx.smt_st()))
                .transpose()?;

            // open a solver scope for this method
            solver.scope(|solver| {
                // Keep parameter declarations in the method scope so they are
                // available while every individual obligation is checked.
                if let Some(anchor) = parameter_anchor {
                    solver.assert(anchor)?;
                }

                let _ = verify_obligations(cx, solver, obligations)?;

                Ok(())
            })?;
        }

        Ok(())
    }
}

/// Verifies labelled obligations and returns exactly those proved valid.
///
/// Each negated formula is checked in its own temporary solver scope. A
/// negation that is unsatisfiable proves the original obligation; satisfiable
/// and unknown results are reported and are not returned to the caller.
fn verify_obligations<'st, B>(
    cx: &slang_ui::Context,
    solver: &mut smtlib::Solver<'st, B>,
    obligations: Vec<EncodedObligation<'st>>,
) -> std::result::Result<Vec<Obligation>, smtlib::Error>
where
    B: smtlib::Backend,
{
    let mut proved = Vec::new();

    for encoded in obligations {
        let obligation = encoded.source;
        let result = solver.scope(|solver| {
            solver.assert(!encoded.formula)?;
            solver.check_sat()
        })?;

        match result {
            smtlib::SatResult::Unsat => proved.push(obligation),
            smtlib::SatResult::Sat => cx.error(obligation.span, obligation.message),
            smtlib::SatResult::Unknown => cx.warning(
                obligation.span,
                format!("{}: the solver could not decide this", obligation.message),
            ),
        }
    }

    Ok(proved)
}

/// An obligation whose slang formula has been converted to SMT.
struct EncodedObligation<'st> {
    formula: smtlib::Bool<'st>,
    source: Obligation,
}

/// Converts obligation formulas to SMT before entering solver scopes.
///
/// SMT scopes can propagate only [`smtlib::Error`], while expression
/// conversion can also fail with slang translation errors. Keeping this phase
/// separate preserves those errors without complicating solver-scope code.
fn encode_obligations<'st>(
    cx: &'st slang_ui::Context,
    obligations: Vec<Obligation>,
) -> Result<Vec<EncodedObligation<'st>>> {
    obligations
        .into_iter()
        .map(|source| {
            Ok(EncodedObligation {
                formula: smt_encoding::boolean(&source.formula, cx.smt_st())?,
                source,
            })
        })
        .collect()
}

/// Builds a tautology that forces SMT declaration of all method parameters.
///
/// The `smtlib` dependency normally declares free constants automatically when
/// an assertion is submitted. Its constant collector does not currently visit
/// the body of a quantifier, however, so a parameter used only inside the
/// `forall` introduced for `havoc` would remain undeclared. Asserting one
/// conjunction such as `(x == x) && (y == y)` in the method scope makes those
/// declarations available to every obligation without constraining their
/// values or creating additional proof obligations.
fn parameter_declaration_anchor(method: &Method) -> Option<Expr> {
    method
        .args
        .iter()
        .map(|argument| {
            let parameter = Expr::ident(argument.name.as_str(), &argument.ty);
            parameter.eq(&parameter)
        })
        .reduce(|parameters, parameter| parameters.and(&parameter))
}

/// Resolves and translates a method body, retaining its final return expression.
///
/// A value-returning method must end in `return <expr>`. The returned
/// expression is cloned with its source span intact and stored outside the
/// IVL. Later, method postconditions can replace `result` with this expression
/// before weakest-precondition propagation.
/// Local declarations are first resolved to unique names. Both IVL and the
/// retained return expression come from this same resolved body.
/// The analysis entry point first rejects unsupported return positions using
/// [`unsupported_returns`]; this encoder does not implement early-return flow.
fn encode_method(method: &Method) -> Result<EncodedMethod> {
    let body = method
        .body
        .as_ref()
        .ok_or_else(|| eyre!("method `{}` has no body", method.name))?;
    let body = scopes::resolve_locals(&body.cmd)?;
    let return_expr = final_return_expr(&body).cloned();

    if method.return_ty.is_some() && return_expr.is_none() {
        bail!("method `{}` must end with a return expression", method.name);
    }

    Ok(EncodedMethod {
        body: cmd_to_ivlcmd(&body)?,
        return_expr,
    })
}

/// Builds all proof obligations for one encoded method.
///
/// The construction mirrors the method-declaration encoding
/// `assume requires; body; assert ensures`, while keeping every diagnostic
/// source separate:
///
/// 1. well-definedness checks for `ensures` and the postconditions themselves
///    form the continuation after the body;
/// 2. weakest-precondition propagation moves that continuation through the
///    body;
/// 3. well-definedness checks and formulas from `requires` restrict the
///    resulting obligations;
/// 4. the same well-definedness checks for `requires` are also prepended as
///    independent entry obligations.
///
/// Multiple postconditions are not encoded as sequential assertions. They are
/// independent obligations, so failure of one postcondition does not suppress
/// diagnostics for another one.
fn method_obligations(method: &Method, encoded: &EncodedMethod) -> Result<Vec<Obligation>> {
    let mut ensure_checks = Vec::new();
    let mut postconditions = Vec::new();

    for specification in &method.specifications {
        let Specification::Ensures { span, expr } = specification else {
            continue;
        };

        // Compute checks before replacing `result`. The returned expression is
        // evaluated by the return command, whose own checks are already in the
        // IVL body; traversing it again here would duplicate those checks.
        let checks: Vec<_> = well_definedness::proof_obligations(expr)
            .into_iter()
            .map(|mut obligation| {
                if let Some(return_expr) = &encoded.return_expr {
                    obligation.formula =
                        substitution::substitute_result(&obligation.formula, return_expr);
                }
                obligation
            })
            .collect();
        ensure_checks.extend(checks.iter().cloned());

        let formula = match &encoded.return_expr {
            Some(return_expr) => substitution::substitute_result(expr, return_expr),
            None => expr.clone(),
        };
        let postcondition =
            Obligation::new(formula, *span, "Postcondition might not hold".to_owned());

        // Guard this postcondition by its own safety checks, which also have
        // independent obligations. Do not assume another ensures' checks.
        let mut guarded_postcondition = vec![postcondition];
        for check in checks.iter().rev() {
            guarded_postcondition = imply_obligations(&check.formula, guarded_postcondition);
        }
        postconditions.extend(guarded_postcondition);
    }

    // Check all postconditions' well-definedness before checking their truth,
    // but preserve each check and each postcondition as a distinct obligation.
    ensure_checks.extend(postconditions);
    let mut obligations = wp_obligations(&encoded.body, ensure_checks)?;

    // A precondition is assumed, but evaluating it must itself be safe. Keep
    // these checks as independent entry obligations.
    let mut require_checks = Vec::new();
    for specification in &method.specifications {
        if let Specification::Requires { expr, .. } = specification {
            require_checks.extend(well_definedness::proof_obligations(expr));
        }
    }

    // Use the safety formulas and all preconditions as antecedents of body
    // and exit obligations; the safety checks must also hold independently.
    // Nested implications are equivalent to one conjunction in the antecedent:
    // `D1 ==> (D2 ==> (R1 ==> (R2 ==> G)))`
    // equals `(D1 && D2 && R1 && R2) ==> G`.
    let mut method_assumptions: Vec<_> = require_checks
        .iter()
        .map(|check| check.formula.clone())
        .collect();
    method_assumptions.extend(method.requires().cloned());
    for assumption in method_assumptions.iter().rev() {
        obligations = imply_obligations(assumption, obligations);
    }

    require_checks.extend(obligations);
    Ok(require_checks)
}

/// Finds the expression returned by the final command of a method body.
///
/// Sequential commands may be nested by the parser, so only the final command
/// of a sequence is inspected recursively. Returns elsewhere are intentionally
/// excluded by [`unsupported_returns`] before method translation, because early
/// returns are outside Core Feature A.
fn final_return_expr(cmd: &Cmd) -> Option<&Expr> {
    match &cmd.kind {
        CmdKind::Return { expr } => expr.as_ref(),
        CmdKind::Seq(_, second) => final_return_expr(second),
        _ => None,
    }
}

/// Returns source spans of returns outside the supported final position.
///
/// Only the right-hand suffix of a top-level sequence can contain the final
/// return. A return in a match, loop, or for body is always unsupported, even
/// when that enclosing command is last in the method. Every syntactic branch
/// is visited, including unreachable ones: this checks the supported language
/// subset, not path feasibility. Reporting all spans lets analysis skip only
/// the affected method and continue checking independent methods.
fn unsupported_returns(cmd: &Cmd) -> Vec<slang::Span> {
    fn collect(cmd: &Cmd, final_position: bool, spans: &mut Vec<slang::Span>) {
        match &cmd.kind {
            CmdKind::Return { .. } if !final_position => spans.push(cmd.span),
            CmdKind::Seq(first, second) => {
                collect(first, false, spans);
                collect(second, final_position, spans);
            }
            CmdKind::Match { body } | CmdKind::Loop { body, .. } => {
                for case in &body.cases {
                    collect(&case.cmd, false, spans);
                }
            }
            CmdKind::For { body, .. } => collect(&body.cmd, false, spans),
            _ => {}
        }
    }

    let mut spans = Vec::new();
    collect(cmd, true, &mut spans);
    spans
}

/// Encodes a slang command into IVL.
///
/// The encoding currently:
/// - inserts well-definedness assertions before evaluated expressions;
/// - translates initialized variable definitions into assignments;
/// - translates uninitialized variable definitions into havoc commands;
/// - preserves the source order of sequential commands;
/// - encodes ordered matches so that only the first enabled case runs and an
///   unmatched execution continues after the match.
/// - translates a supported final return into expression-safety checks and a
///   no-op; its value is retained separately by [`encode_method`].
///
/// Source-derived assignments and assertions retain command spans. Generated
/// safety assertions use the span of the expression that caused them;
/// synthetic control-flow nodes may have default spans.
///
/// Returns an error for command kinds that are not supported yet.
/// Production method bodies must first pass through [`scopes::resolve_locals`]
/// so assignments and loop havoc sets distinguish shadowed declarations.
pub(crate) fn cmd_to_ivlcmd(cmd: &Cmd) -> Result<IVLCmd> {
    cmd_to_ivlcmd_with_continuation(cmd, &IVLCmd::nop(), None)
}

/// Translates a command with its normal continuation and nearest loop targets.
///
/// Sequences construct the continuation first. Consequently, translation may
/// visit operationally unreachable commands after a break or continue. The
/// interruption discards that continuation: its commands and safety checks do
/// not occur in the final IVL or SMT. Translation errors (such as unsupported
/// commands) can still be reported while visiting that discarded suffix.
pub(crate) fn cmd_to_ivlcmd_with_continuation(
    cmd: &Cmd,
    next: &IVLCmd,
    context: Option<&loops::LoopContext>,
) -> Result<IVLCmd> {
    let lower = |expr: &Expr| match context {
        Some(context) => loops::replace_broke(expr, &context.broke),
        None => expr.clone(),
    };
    let translated = match &cmd.kind {
        CmdKind::Assert { condition, message } => {
            let condition = lower(condition);
            Ok(prepend_checks(
                &condition,
                IVLCmd::assert(&condition, message).with_span(cmd.span),
            ))
        }
        CmdKind::Assume { condition } => {
            let condition = lower(condition);
            Ok(prepend_checks(
                &condition,
                IVLCmd::assume(&condition).with_span(cmd.span),
            ))
        }
        CmdKind::Assignment { name, expr } => {
            let expr = lower(expr);
            Ok(prepend_checks(
                &expr,
                IVLCmd::assign(name, &expr).with_span(cmd.span),
            ))
        }
        CmdKind::VarDefinition { name, ty, expr, .. } => match expr {
            Some(expr) => {
                let expr = lower(expr);
                Ok(prepend_checks(
                    &expr,
                    IVLCmd::assign(name, &expr).with_span(cmd.span),
                ))
            }
            None => Ok(IVLCmd::havoc(name, ty).with_span(cmd.span)),
        },
        CmdKind::Seq(first, second) => {
            let second = cmd_to_ivlcmd_with_continuation(second, next, context)?;
            return Ok(
                cmd_to_ivlcmd_with_continuation(first, &second, context)?.with_span(cmd.span)
            );
        }
        CmdKind::Match { body } => {
            return Ok(cases_to_ivl(&body.cases, next, context)?.with_span(cmd.span));
        }
        CmdKind::Break => {
            let context = context.ok_or_else(|| {
                eyre!("break is supported only inside loop bodies, not for bodies")
            })?;
            return Ok(context.break_target.clone());
        }
        CmdKind::Continue => {
            let context = context.ok_or_else(|| {
                eyre!("continue is supported only inside loop bodies, not for bodies")
            })?;
            return Ok(context.iteration_end.clone());
        }
        CmdKind::Loop {
            invariants,
            variant,
            body,
            ..
        } => loops::loop_to_ivl(invariants, variant.as_ref(), body, cmd.span),
        CmdKind::Return { expr } => match expr {
            Some(expr) => Ok(prepend_checks(
                &lower(expr),
                IVLCmd::nop().with_span(cmd.span),
            )),
            None => Ok(IVLCmd::nop().with_span(cmd.span)),
        },
        CmdKind::MethodCall {
            name, args, method, ..
        } => {
            let args: Vec<_> = args.iter().map(lower).collect();
            methods::call_to_ivl(name.as_ref(), &args, method, cmd.span)
        }
        CmdKind::For {
            name,
            range,
            invariants,
            variant,
            body,
            ..
        } => {
            // A for is a loop boundary. Its encoder translates its body via
            // cmd_to_ivlcmd, with no outer context, so interruptions cannot
            // accidentally target an enclosing loop. Nested loops create their
            // own context as usual.
            loops::for_to_ivl(name, range, invariants, variant.as_ref(), body, cmd.span)
        }
        c => bail!("not yet implemented: cmd_to_ivlcmd {c:?}"),
    }?;
    // The empty continuation must not wrap every existing command in an
    // extra sequence. Keep source spans and the previous IVL shape intact.
    if next.span == slang::Span::default()
        && matches!(&next.kind, IVLCmdKind::Assume { condition } if matches!(condition.kind, ExprKind::Bool(true)))
    {
        Ok(translated)
    } else {
        Ok(translated.seq(next))
    }
}

/// Encodes ordered cases as nested choices.
///
/// A guard is evaluated only after all preceding guards were false. If no
/// guard is enabled, the resulting no-op lets execution continue after the
/// match. Each case receives the normal continuation separately, allowing an
/// interruption to discard it on just that path.
fn cases_to_ivl(
    cases: &[Case],
    next: &IVLCmd,
    context: Option<&loops::LoopContext>,
) -> Result<IVLCmd> {
    let Some((first, remaining)) = cases.split_first() else {
        return Ok(next.clone());
    };

    let condition = match context {
        Some(context) => loops::replace_broke(&first.condition, &context.broke),
        None => first.condition.clone(),
    };
    let command = cmd_to_ivlcmd_with_continuation(&first.cmd, next, context)?;
    let enabled = IVLCmd::assume(&condition)
        .with_span(first.condition.span)
        .seq(&command);

    let remaining = cases_to_ivl(remaining, next, context)?;
    let negated_condition = !condition.clone();
    let disabled = IVLCmd::assume(&negated_condition)
        .with_span(first.condition.span)
        .seq(&remaining);

    let choice = enabled.nondet(&disabled);
    Ok(prepend_checks(&condition, choice))
}

/// Prepend the checks required to evaluate `expr` to `command`.
pub(crate) fn prepend_checks(expr: &Expr, command: IVLCmd) -> IVLCmd {
    let mut commands = well_definedness::assertion_commands(expr);
    commands.push(command);
    IVLCmd::seqs(&commands)
}

/// Propagates labelled obligations backwards through an IVL command.
///
/// This is the source-labelled, list-based counterpart of the set-based
/// weakest-precondition transformer. Existing obligation spans and messages
/// are preserved while only their formulas are transformed.
fn wp_obligations(ivl: &IVLCmd, post: Vec<Obligation>) -> Result<Vec<Obligation>> {
    match &ivl.kind {
        IVLCmdKind::Assert { condition, message } => {
            // Treat an assertion as `assert condition; assume condition`.
            // This preserves safety while preventing failures of this
            // assertion from causing cascading diagnostics later.
            let mut obligations = imply_obligations(condition, post);
            obligations.insert(
                0,
                Obligation::new(condition.clone(), ivl.span, message.clone()),
            );
            Ok(obligations)
        }
        IVLCmdKind::Assume { condition } => Ok(imply_obligations(condition, post)),
        IVLCmdKind::Assignment { name, expr } => Ok(post
            .into_iter()
            .map(|mut obligation| {
                obligation.formula =
                    substitution::substitute_free_ident(&obligation.formula, name.as_str(), expr);
                obligation
            })
            .collect()),
        IVLCmdKind::Havoc { name, ty } => {
            let variable = Var {
                span: name.span,
                name: name.clone(),
                ty: ty.clone(),
            };
            Ok(post
                .into_iter()
                .map(|mut obligation| {
                    let formula_span = obligation.formula.span;
                    obligation.formula = Expr::quantifier(
                        Quantifier::Forall,
                        std::slice::from_ref(&variable),
                        &obligation.formula,
                    )
                    .with_span(formula_span);
                    obligation
                })
                .collect())
        }
        IVLCmdKind::Seq(first, second) => {
            let post = wp_obligations(second, post)?;
            wp_obligations(first, post)
        }
        IVLCmdKind::NonDet(left, right) => {
            let mut obligations = wp_obligations(left, post.clone())?;
            obligations.extend(wp_obligations(right, post)?);
            Ok(obligations)
        }
    }
}

/// Restricts every downstream obligation to executions satisfying `condition`.
fn imply_obligations(condition: &Expr, obligations: Vec<Obligation>) -> Vec<Obligation> {
    if matches!(condition.kind, ExprKind::Bool(true)) {
        return obligations;
    }

    obligations
        .into_iter()
        .map(|mut obligation| {
            let formula_span = obligation.formula.span;
            obligation.formula = condition.imp(&obligation.formula).with_span(formula_span);
            obligation
        })
        .collect()
}
