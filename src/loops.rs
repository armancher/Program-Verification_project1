use slang::{
    ast::{Case, Cases, Cmd, CmdKind, Expr, Name, Type},
    Span,
};
use slang_ui::prelude::*;

use crate::ivl::IVLCmd;
use crate::{cmd_to_ivlcmd, prepend_checks};

/// Called from `cmd_to_ivlcmd` for [`CmdKind::Loop`].
pub(crate) fn loop_to_ivl(
    invariants: &[Expr],
    variant: Option<&Expr>,
    body: &Cases,
    span: Span,
) -> Result<IVLCmd> {
    let entry = invariant_asserts(invariants, "Invariant might not hold on entry");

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

    let cases = loop_cases_to_ivl(&body.cases, invariants, variant, &snapshot, 1)?;

    Ok(IVLCmd::seqs(&[entry, havocs, assumptions, cases]).with_span(span))
}

/// Encodes the ordered cases of a loop body.
///
/// Mirrors `cases_to_ivl` for matches, with two additions: each enabled branch
/// re-establishes the invariant and then stops, and the leaf reached when no
/// guard is enabled is the loop exit.
fn loop_cases_to_ivl(
    cases: &[Case],
    invariants: &[Expr],
    variant: Option<&Expr>,
    snapshot: &Name,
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

    let enabled = IVLCmd::assume(&first.condition)
        .with_span(first.condition.span)
        .seq(&bounded)
        .seq(&snapshot_assignment)
        .seq(&cmd_to_ivlcmd(&first.cmd)?)
        .seq(&preserved)
        .seq(&decreased)
        // this branch has done its job; the code after the loop is verified
        // on the exit path, not here
        .seq(&IVLCmd::unreachable());

    let remaining = loop_cases_to_ivl(remaining, invariants, variant, snapshot, branch + 1)?;
    let negated_condition = !first.condition.clone();
    let disabled = IVLCmd::assume(&negated_condition)
        .with_span(first.condition.span)
        .seq(&remaining);

    // Guard safety is checked before the guard is assumed, and only once the
    // preceding guards have been found false.
    Ok(prepend_checks(&first.condition, enabled.nondet(&disabled)))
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

        
        CmdKind::For { .. } | CmdKind::MethodCall { .. } => {}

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
