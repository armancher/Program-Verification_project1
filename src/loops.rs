//! # Loops: Core Feature B and Extensions 1, 4, 8 and 11
//!
//! This module groups the loop and for encoders. Unbounded loops are verified
//! through one arbitrary iteration rather than executed: invariants summarize
//! modified variables at the loop head, while unwritten variables retain their
//! facts. Literal-bounded for loops instead use exact unrolling. Break paths
//! retain their guards and body assignments when reaching the code after a loop.
//!
//! | feature | what this module adds |
//! |---|---|
//! | Core B | partial correctness of `loop` |
//! | Extension 8 | termination from a `decreases` measure |
//! | Extension 1 | bounded `for`, by unrolling |
//! | Extension 4 | unbounded `for`, via the `loop` encoding |
//! | Extension 11 | `break` and `continue`, and the `broke` expression |
//!
//! ## Core Feature B: the loop encoding
//!
//! ```text
//! assert I;          # the invariant holds on entry
//! havoc x̄;           # forget everything the body can change
//! assume I;          # ...but the invariant still holds
//! { assume c; body; assert I; assume false }   # one iteration restores I
//! [] { assume !c }                              # or the loop exits
//! ```
//!
//! `havoc x̄` is what makes one check stand for every iteration: afterwards the
//! modified variables hold arbitrary values satisfying only `I`. Variables the
//! body never writes are deliberately not havocked, so facts about them survive
//! the loop and framing is implicit.
//!
//! Without a break, `assume false` ends each body branch. Its job was to
//! re-establish the invariant; without the cut, verification would continue
//! into the code after the loop on a path where the loop had not exited.
//!
//! Branch selection mirrors `cases_to_ivl` in the crate root, so ordered guards
//! and guard safety behave identically in loops and matches. Each invariant
//! clause is asserted separately rather than as one conjunction, so a
//! diagnostic names the clause that actually failed, and entry, preservation
//! and break produce different messages at the same span.
//!
//! [`modified_variables`] collects the havoc set. It recurses into sequences,
//! matches, nested loops, `for` loops and method calls; missing any of those
//! would leave a fact about a variable the body changed, which is unsound.
//!
//! ## Extension 8: total correctness
//!
//! A `decreases V` clause adds two assertions per branch:
//!
//! ```text
//! assume c;
//! assert 0 <= V;     # bounded below
//! v := V;            # snapshot the measure
//! body;
//! assert I;
//! assert V < v;      # strictly decreased
//! ```
//!
//! The bound is not optional. `<` over the integers is not well founded, so a
//! strictly decreasing measure proves nothing on its own; `0 <= V` makes the
//! descending chain finite.
//!
//! The snapshot is an ordinary IVL assignment, which is what makes it free:
//! weakest-precondition propagation substitutes the body's assignments into
//! `V < v` and then substitutes `v` away entirely, so it never reaches the
//! solver. Both evaluations of the measure go through `prepend_checks`, because
//! a branch can make it undefined while an opaque term still cancels in linear
//! arithmetic.
//!
//! ## Extension 1: bounded `for`
//!
//! Literal numeral bounds have a known iteration count, so [`unroll`] emits
//! the body once per value with the index bound by an assignment. Nothing is
//! havocked and no invariant is required, which is why
//! `for i in 0..10 { acc := acc + i }; assert acc == 45` verifies with no
//! annotation — something the invariant encoding cannot do, and the reason both
//! paths are kept.
//!
//! Invariants are not required but are checked: before each iteration, and once
//! more after the last one with the index at its exit value. `MAX_UNROLL`
//! limits expansion to 1024 iterations to bound verification-condition size.
//! If supplied, the variant is checked before each unrolled iteration and its
//! decrease is compared between successive iteration entries. The symbolic
//! for encoding instead checks decrease after the body and generated step.
//!
//! ## Extension 4: unbounded `for`
//!
//! Other bound expressions use the invariant-based encoding. In particular,
//! when the bounds mention variables the iteration count is unknown, so
//! [`for_with_invariants`] lowers to the Core B encoding with a generated
//! guard, a generated step, and one generated invariant:
//!
//! ```text
//! first <= i && (i <= limit || i == first)
//! ```
//!
//! This holds for every `for` loop, so the programmer never writes it — and
//! without it nothing about the index would survive the havoc. The `i == first`
//! disjunct covers an empty range, where the body never runs.
//!
//! Both bounds are snapshotted. A `for` evaluates its range once, and the
//! snapshot is also what keeps the bound out of the havoc when the body assigns
//! to a variable the range mentions.
//!
//! Termination needs no proof on either path: the index increases by one toward
//! a fixed limit. A supplied `decreases` clause is nevertheless checked for
//! well-definedness, nonnegativity, and decrease rather than silently ignored.
//!
//! ## Extension 11: `break` and `continue`
//!
//! Loop bodies are translated with explicit continuations. A sequence builds
//! the continuation first, then translates the command in front of it; an
//! interruption simply discards the continuation it was handed, so code after a
//! `break` does not appear in that path's final IVL. No flag is tested at each
//! statement; the existing choice structure keeps other paths' continuations.
//!
//! [`LoopContext`] carries the nearest enclosing loop's two destinations.
//! Normal completion and `continue` re-establish the invariant, check the
//! variant, and end in `assume false`: one arbitrary iteration suffices for the
//! inductive check. `break` establishes the exit invariant with `broke` true and
//! leaves its path open, so it flows into the code after the loop carrying
//! everything the body established. There is no separate break-exit branch.
//!
//! The AST provides an `ExprKind::Broke` leaf, so an invariant may say
//! `broke ==> j == 7`. Each loop owns a private boolean, false at entry and
//! true only on break paths, and [`replace_broke`] rewrites the leaf to it
//! before safety checking and SMT. Nested loops resolve their own
//! interruptions; `for` encoders translate bodies without an enclosing context,
//! so an interruption inside a `for` is reported rather than silently targeting
//! an outer loop.
//!
//! Translation still visits a discarded suffix, so an unsupported construct
//! after a `break` is reported even though its commands never reach the IVL.
//!
//! ## Internal names
//!
//! Generated variables are prefixed `@pv_` and suffixed with the loop's source
//! offset: `@pv_broke_`, `@pv_variant_`, `@pv_for_first_`, `@pv_for_limit_`,
//! `@pv_for_variant_`. `@` cannot appear in a slang identifier, so they cannot
//! clash with program text, and the offset keeps nested loops distinct — a
//! shared variant snapshot would let an inner loop's assignment substitute into
//! the outer loop's pending obligation.
//! Each loop owns a fresh internal boolean for the contextual `broke`
//! expression. It is false at entry and true only on actual break paths.
//! Nested loops resolve their own interruptions. For encoders deliberately
//! translate bodies without an enclosing loop context: Extension 11 supports
//! interruptions in `loop`, not `for`.
//!
//! ## Encoding
//!
//! ```text
//! initialize broke = false; check entry invariants
//! havoc modified variables; assume invariants
//! choose the first enabled loop case, or exit when none is enabled
//! ```
//!
//! Each enabled case checks and snapshots its variant, if supplied. Normal
//! completion and continue check invariant preservation and strict decrease;
//! break sets `broke = true` and checks exit invariants without a decrease
//! check. Only break and the no-enabled-case path reach the code after the
//! loop. Nested loops establish their own targets and `broke` binding.
//!
//! ## Translation order and tests
//!
//! Continuations are built backwards, so translation can visit unreachable
//! suffixes after an interruption. Those suffixes are discarded from final
//! IVL/SMT, although unsupported constructs can still cause translation errors.
//! `tests/ext-11-*.slang` and the loop unit tests cover exits, continuations,
//! nesting, contextual `broke`, and invariant/variant failures.

use slang::{
    ast::{Block, Case, Cases, Cmd, CmdKind, Expr, ExprKind, Name, Range, Type},
    Span,
};
use slang_ui::prelude::*;

use crate::ivl::IVLCmd;
use crate::{cmd_to_ivlcmd, cmd_to_ivlcmd_with_continuation, prepend_checks};

/// Destinations belonging to the nearest enclosing loop, never a global flag.
pub(crate) struct LoopContext {
    /// Internal boolean replacing Broke expressions in this loop only.
    pub(crate) broke: Name,
    /// Shared normal/continue tail: invariant, variant, then assume false.
    pub(crate) iteration_end: IVLCmd,
    /// Sets broke, checks exit invariants, and leaves the break path open.
    pub(crate) break_target: IVLCmd,
}

/// Lowers contextual `broke` leaves before expression-safety checks and SMT.
///
/// The internal name contains `@`, which source identifiers cannot contain,
/// and the enclosing loop's source offset distinguishes nested loops. There
/// are no binders for the special Broke AST node. All source spans and types
/// are preserved, including the location of each replaced leaf.
pub(crate) fn replace_broke(expr: &Expr, name: &Name) -> Expr {
    let visit = |expr: &Expr| replace_broke(expr, name);
    let mut lowered = expr.clone();
    lowered.kind = match &expr.kind {
        ExprKind::Broke => return Expr::ident(name.as_str(), &Type::Bool).with_span(expr.span),
        ExprKind::Prefix(op, inner) => ExprKind::Prefix(*op, Box::new(visit(inner))),
        ExprKind::Infix(left, op, right) => {
            ExprKind::Infix(Box::new(visit(left)), *op, Box::new(visit(right)))
        }
        ExprKind::Ite(condition, yes, no) => ExprKind::Ite(
            Box::new(visit(condition)),
            Box::new(visit(yes)),
            Box::new(visit(no)),
        ),
        ExprKind::Quantifier(quantifier, variables, body) => {
            ExprKind::Quantifier(*quantifier, variables.clone(), Box::new(visit(body)))
        }
        ExprKind::FunctionCall {
            fun_name,
            args,
            function,
        } => ExprKind::FunctionCall {
            fun_name: fun_name.clone(),
            args: args.iter().map(visit).collect(),
            function: function.clone(),
        },
        _ => return lowered,
    };
    lowered
}

/// Encodes a loop's entry checks, havoc, assumptions, and ordered cases.
/// Each loop owns its break/continue targets and internal `broke` name.
pub(crate) fn loop_to_ivl(
    invariants: &[Expr],
    variant: Option<&Expr>,
    body: &Cases,
    span: Span,
) -> Result<IVLCmd> {
    let broke = Name::ident(format!("@pv_broke_{}", span.start()));
    let invariants: Vec<_> = invariants
        .iter()
        .map(|expr| replace_broke(expr, &broke))
        .collect();
    let variant = variant.map(|expr| replace_broke(expr, &broke));
    let initialize = IVLCmd::assign(&broke, &Expr::bool(false)).with_span(span);
    let entry = invariant_asserts(&invariants, "Invariant might not hold on entry");

    let havocs = IVLCmd::seqs(
        &modified_variables(body)
            .iter()
            .map(|(name, ty)| IVLCmd::havoc(name, ty))
            .collect::<Vec<_>>(),
    );

    let assumptions = IVLCmd::seqs(
        &invariants
            .iter()
            .map(|invariant| IVLCmd::assume(invariant).with_span(invariant.span))
            .collect::<Vec<_>>(),
    );
    let snapshot = Name::ident(format!("@pv_variant_{}", span.start()));

    let cases = loop_cases_to_ivl(
        &body.cases,
        &invariants,
        variant.as_ref(),
        &snapshot,
        &broke,
        1,
    )?;

    Ok(IVLCmd::seqs(&[initialize, entry, havocs, assumptions, cases]).with_span(span))
}

/// Encodes the ordered cases of a loop body.
///
/// Mirrors `cases_to_ivl` for matches. Normal completion and continue
/// re-establish the invariant and then stop; break checks the exit invariant
/// and stays open. The leaf reached when no guard is enabled is the normal
/// loop exit.
fn loop_cases_to_ivl(
    cases: &[Case],
    invariants: &[Expr],
    variant: Option<&Expr>,
    snapshot: &Name,
    broke: &Name,
    branch: usize,
) -> Result<IVLCmd> {
    let Some((first, remaining)) = cases.split_first() else {
        // No case is enabled: the loop terminates and execution continues
        // after it. Unlike a body branch, this path is NOT cut off.
        return Ok(IVLCmd::nop());
    };

    let preserved = invariant_asserts(
        invariants,
        &format!(
            "Invariant might not be preserved (branch {branch}: `{}`)",
            first.condition
        ),
    );

    let (bounded, snapshot_assignment, decreased) = match variant {
        Some(variant) => {
            let previous = Expr::ident(snapshot.as_str(), &variant.ty);
            (
                prepend_checks(
                    variant,
                    IVLCmd::assert(
                        &Expr::num(0).le(variant),
                        &format!(
                            "Variant might be negative (branch {branch}: `{}`)",
                            first.condition
                        ),
                    )
                    .with_span(variant.span),
                ),
                IVLCmd::assign(snapshot, variant).with_span(variant.span),
                prepend_checks(
                    variant,
                    IVLCmd::assert(
                        &variant.lt(&previous),
                        &format!(
                            "Variant might not decrease (branch {branch}: `{}`)",
                            first.condition
                        ),
                    )
                    .with_span(variant.span),
                ),
            )
        }
        None => (IVLCmd::nop(), IVLCmd::nop(), IVLCmd::nop()),
    };

    let iteration_end = preserved.seq(&decreased).seq(&IVLCmd::unreachable());
    let break_target = IVLCmd::assign(broke, &Expr::bool(true))
        .with_span(first.cmd.span)
        .seq(&invariant_asserts(
            invariants,
            &format!(
                "Invariant might not hold on break (branch {branch}: `{}`)",
                first.condition
            ),
        ));
    let context = LoopContext {
        broke: broke.clone(),
        iteration_end,
        break_target,
    };
    let condition = replace_broke(&first.condition, broke);
    let command =
        cmd_to_ivlcmd_with_continuation(&first.cmd, &context.iteration_end, Some(&context))?;
    let enabled = IVLCmd::assume(&condition)
        .with_span(first.condition.span)
        .seq(&bounded)
        .seq(&snapshot_assignment)
        .seq(&command);

    let remaining = loop_cases_to_ivl(remaining, invariants, variant, snapshot, broke, branch + 1)?;
    let negated_condition = !condition.clone();
    let disabled = IVLCmd::assume(&negated_condition)
        .with_span(first.condition.span)
        .seq(&remaining);

    // Guard safety is checked before the guard is assumed, and only once the
    // preceding guards have been found false.
    Ok(prepend_checks(&condition, enabled.nondet(&disabled)))
}

/// Asserts every invariant separately, each preceded by its safety checks.
///
/// Asserting one clause at a time keeps diagnostics on the invariant that
/// actually failed instead of on the whole conjunction.
fn invariant_asserts(invariants: &[Expr], message: &str) -> IVLCmd {
    IVLCmd::seqs(
        &invariants
            .iter()
            .map(|invariant| {
                prepend_checks(
                    invariant,
                    IVLCmd::assert(invariant, message).with_span(invariant.span),
                )
            })
            .collect::<Vec<_>>(),
    )
}

/// Every variable assigned anywhere in the loop body, with its type.
///
/// These are havocked before the loop: nothing is known about them at an
/// arbitrary iteration except what the invariant states.
///
/// The slang library offers `Cmd::assigned_vars()`, but [`IVLCmd::havoc`]
/// needs a [`Type`] and an assignment node carries only a name. The type is
/// therefore taken from the right-hand side, which is sound because the
/// program has already been type-checked. Duplicates are removed by name, so a
/// variable assigned in several branches is havocked once.
pub(crate) fn modified_variables(body: &Cases) -> Vec<(Name, Type)> {
    let mut found = Vec::new();
    for case in &body.cases {
        collect_assigned(&case.cmd, &mut found);
    }
    found
}

fn collect_assigned(cmd: &Cmd, found: &mut Vec<(Name, Type)>) {
    match &cmd.kind {
        CmdKind::VarDefinition { name, ty, .. } => push_unique(found, name, ty),
        CmdKind::Assignment { name, expr } => push_unique(found, name, &expr.ty),
        CmdKind::Seq(first, second) => {
            collect_assigned(first, found);
            collect_assigned(second, found);
        }
        CmdKind::Match { body } => {
            for case in &body.cases {
                collect_assigned(&case.cmd, found);
            }
        }
        CmdKind::Loop { body, .. } => {
            for case in &body.cases {
                collect_assigned(&case.cmd, found);
            }
        }

        CmdKind::For { name, body, .. } => {
            // The loop variable is assigned once per unrolled iteration.
            push_unique(found, name, &Type::Int);
            collect_assigned(&body.cmd, found);
        }

        CmdKind::MethodCall { name, method, .. } => {
            if let (Some(name), Some(callee)) = (name, method.get()) {
                if let Some(ty) = &callee.return_ty {
                    push_unique(found, name, ty);
                }
            }
        }

        // These assign nothing.
        CmdKind::Assert { .. }
        | CmdKind::Assume { .. }
        | CmdKind::Return { .. }
        | CmdKind::Break
        | CmdKind::Continue => {}
        _ => {}
    }
}

fn push_unique(found: &mut Vec<(Name, Type)>, name: &Name, ty: &Type) {
    if !found
        .iter()
        .any(|(existing, _)| existing.as_str() == name.as_str())
    {
        found.push((name.clone(), ty.clone()));
    }
}

/// Encodes a `for` command.
///
/// Literal numeral bounds are unrolled (Extension 1), so the solver sees the
/// exact sequence of assignments and no invariant is
/// required. Other bounds, including variable expressions, lower to
/// the same havoc-and-invariant encoding as `loop` (Extension 4).
///
/// Both paths are kept because they verify different programs. Unrolling proves
/// `for i in 0..10 { acc := acc + i }; assert acc == 45` with no annotation at
/// all, which the invariant encoding cannot do.
pub(crate) fn for_to_ivl(
    name: &Name,
    range: &Range,
    invariants: &[Expr],
    variant: Option<&Expr>,
    body: &Block,
    span: Span,
) -> Result<IVLCmd> {
    let Range::FromTo(start, end) = range;

    match (&start.kind, &end.kind) {
        (ExprKind::Num(first), ExprKind::Num(limit)) => {
            unroll(name, *first, *limit, invariants, variant, body, span)
        }
        _ => for_with_invariants(name, start, end, invariants, variant, body, span),
    }
}

fn unroll(
    name: &Name,
    first: i64,
    limit: i64,
    invariants: &[Expr],
    variant: Option<&Expr>,
    body: &Block,
    span: Span,
) -> Result<IVLCmd> {
    let iterations = limit.saturating_sub(first).max(0);
    if iterations > MAX_UNROLL {
        bail!("`for` range of {iterations} iterations exceeds the unrolling limit of {MAX_UNROLL}");
    }

    let snapshot = Name::ident(format!("@pv_for_variant_{}", span.start()));
    let mut commands = Vec::new();

    for value in first..limit {
        commands.push(IVLCmd::assign(name, &Expr::num(value)).with_span(name.span));
        commands.push(invariant_asserts(
            invariants,
            &format!("Invariant might not hold (iteration {value})"),
        ));

        // A finite range terminates by construction, but a measure the
        // programmer wrote is still an expression that must be well defined
        // and must mean what it says.
        if let Some(variant) = variant {
            commands.push(prepend_checks(
                variant,
                IVLCmd::assert(
                    &Expr::num(0).le(variant),
                    &format!("Variant might be negative (iteration {value})"),
                )
                .with_span(variant.span),
            ));
            if value > first {
                let previous = Expr::ident(snapshot.as_str(), &variant.ty);
                commands.push(prepend_checks(
                    variant,
                    IVLCmd::assert(
                        &variant.lt(&previous),
                        &format!("Variant might not decrease (iteration {value})"),
                    )
                    .with_span(variant.span),
                ));
            }
            commands.push(IVLCmd::assign(&snapshot, variant).with_span(variant.span));
        }

        commands.push(cmd_to_ivlcmd(&body.cmd)?);
    }

    // The invariant must also hold once the loop is over. The index at exit is
    // `limit` when the range ran and `first` when it was empty, which is their
    // maximum.
    commands.push(IVLCmd::assign(name, &Expr::num(first.max(limit))).with_span(name.span));
    commands.push(invariant_asserts(
        invariants,
        "Invariant might not hold on exit",
    ));

    Ok(IVLCmd::seqs(&commands).with_span(span))
}

fn for_with_invariants(
    name: &Name,
    start: &Expr,
    end: &Expr,
    invariants: &[Expr],
    variant: Option<&Expr>,
    body: &Block,
    span: Span,
) -> Result<IVLCmd> {
    let index = Expr::ident(name.as_str(), &Type::Int);

    // A `for` evaluates its range once. Snapshotting both bounds preserves
    // that, and it is also what keeps them out of the havoc: the body never
    // assigns to a snapshot, so the bound stays fixed even if the body assigns
    // to a variable the range mentions.
    let first_name = Name::ident(format!("@pv_for_first_{}", span.start()));
    let limit_name = Name::ident(format!("@pv_for_limit_{}", span.start()));
    let first = Expr::ident(first_name.as_str(), &Type::Int);
    let limit = Expr::ident(limit_name.as_str(), &Type::Int);

    let setup = IVLCmd::seqs(&[
        prepend_checks(
            start,
            IVLCmd::assign(&first_name, start).with_span(start.span),
        ),
        prepend_checks(end, IVLCmd::assign(&limit_name, end).with_span(end.span)),
        IVLCmd::assign(name, &first).with_span(name.span),
    ]);

    // Holds for every `for` loop, so the programmer never writes it. Without
    // it, nothing about the index survives the havoc. The `i == first`
    // disjunct covers an empty range, where the body never runs.
    let bounds = first
        .le(&index)
        .and(&index.le(&limit).or(&index.eq(&first)))
        .with_span(span);

    let mut all = vec![bounds];
    all.extend(invariants.iter().cloned());

    let entry = invariant_asserts(&all, "Invariant might not hold on entry");

    // The index is assigned by the generated step, not by the body, so it must
    // be added to the havoc set explicitly.
    let mut modified = Vec::new();
    push_unique(&mut modified, name, &Type::Int);
    collect_assigned(&body.cmd, &mut modified);
    let havocs = IVLCmd::seqs(
        &modified
            .iter()
            .map(|(n, t)| IVLCmd::havoc(n, t))
            .collect::<Vec<_>>(),
    );

    let assumptions = IVLCmd::seqs(
        &all.iter()
            .map(|i| IVLCmd::assume(i).with_span(i.span))
            .collect::<Vec<_>>(),
    );

    let guard = index.lt(&limit);
    let step = IVLCmd::assign(name, &index.add(&Expr::num(1))).with_span(name.span);
    let preserved = invariant_asserts(&all, "Invariant might not be preserved");

    // A `for` terminates by construction, so a `decreases` clause proves
    // nothing new -- but it is still an expression the programmer wrote, and
    // every other expression in the language is checked. Ignoring it would
    // accept `decreases 1 / 0` in silence. The encoding is the one Extension 8
    // uses for `loop`: bounded below before the body, strictly smaller after.
    let snapshot = Name::ident(format!("@pv_for_variant_{}", span.start()));
    let (bounded, snapshot_assignment, decreased) = match variant {
        Some(variant) => {
            let previous = Expr::ident(snapshot.as_str(), &variant.ty);
            (
                prepend_checks(
                    variant,
                    IVLCmd::assert(&Expr::num(0).le(variant), "Variant might be negative")
                        .with_span(variant.span),
                ),
                IVLCmd::assign(&snapshot, variant).with_span(variant.span),
                prepend_checks(
                    variant,
                    IVLCmd::assert(&variant.lt(&previous), "Variant might not decrease")
                        .with_span(variant.span),
                ),
            )
        }
        None => (IVLCmd::nop(), IVLCmd::nop(), IVLCmd::nop()),
    };

    let enabled = IVLCmd::assume(&guard)
        .with_span(span)
        .seq(&bounded)
        .seq(&snapshot_assignment)
        .seq(&cmd_to_ivlcmd(&body.cmd)?)
        .seq(&step)
        .seq(&preserved)
        .seq(&decreased)
        .seq(&IVLCmd::unreachable());

    let disabled = IVLCmd::assume(&!guard.clone()).with_span(span);

    Ok(
        IVLCmd::seqs(&[setup, entry, havocs, assumptions, enabled.nondet(&disabled)])
            .with_span(span),
    )
}
/// Unrolling is linear in the iteration count, so a very large constant range
/// would produce an unusable verification condition. The limit is arbitrary
/// but large enough for any example in the assignment.
const MAX_UNROLL: i64 = 1024;
