//! # Extension Feature 2: mutually recursive methods
//!
//! A call is encoded from the callee's contract alone; its body is never
//! inspected. For `x := m(a₁, …, aₙ)` with requirements `R` and postconditions
//! `E`:
//!
//! ```text
//! @pv_arg_i := aᵢ;                        # snapshot the arguments
//! assert R[formals := @pv_arg];           # the caller establishes R
//! havoc x;                                # the result is unknown...
//! assume E[formals := @pv_arg, result := x]   # ...except what E states
//! ```
//!
//! Mutual and self recursion need no special treatment. Every method is
//! verified against its own contract independently, and a call consults only
//! contracts, so there is no circularity to break. This is why methods are far
//! simpler than the user-defined functions of Extension 6: a function publishes
//! its *definition* as an SMT axiom, so an unverified body would poison the
//! solver and the pipeline has to order and gate publication. A method
//! publishes nothing.

use crate::ivl::IVLCmd;
use crate::{prepend_checks, substitution};
use slang::ast::{Expr, MethodRef, Name};
use slang::Span;
use slang_ui::prelude::*;

pub(crate) fn call_to_ivl(
    name: Option<&Name>,
    args: &[Expr],
    method: &MethodRef,
    span: Span,
) -> Result<IVLCmd> {
    let callee = method
        .get()
        .ok_or_else(|| eyre!("type-checked method call must have a resolved target"))?;

    if callee.args.len() != args.len() {
        bail!("type-checked method call must have the declared arity");
    }

    let mut commands = Vec::new();

    // Arguments are evaluated before the call. Snapshotting them keeps the
    // pre-call values available after the result is havocked, which matters for
    // `x := m(x)`: substituting the raw argument would otherwise let the
    // havocked result stand in for its own input. The snapshots are assigned
    // before everything else, so weakest-precondition propagation substitutes
    // them away -- capture-avoidingly -- before any obligation reaches SMT.
    let mut actuals = Vec::with_capacity(args.len());
    for (index, argument) in args.iter().enumerate() {
        let snapshot = Name::ident(format!("@pv_arg_{}_{index}", span.start()));
        commands.push(prepend_checks(
            argument,
            IVLCmd::assign(&snapshot, argument).with_span(argument.span),
        ));
        actuals.push(Expr::ident(snapshot.as_str(), &argument.ty));
    }

    let substitutions: Vec<_> = callee
        .args
        .iter()
        .zip(&actuals)
        .map(|(formal, actual)| (formal.name.as_str(), actual))
        .collect();

    // The caller is responsible for the callee's precondition.
    for requirement in callee.requires() {
        let requirement = substitution::substitute_free_idents(requirement, &substitutions);
        let message = format!(
            "Precondition `{requirement}` of `{}` might not hold",
            callee.name
        );
        commands.push(prepend_checks(
            &requirement,
            IVLCmd::assert(&requirement, &message).with_span(span),
        ));
    }

    // Nothing is known about the result except the postconditions. A discarded
    // result is still havocked, into a name no program can mention.
    let result = match &callee.return_ty {
        Some(ty) => {
            let target = match name {
                Some(name) => name.clone(),
                None => Name::ident(format!("@pv_result_{}", span.start())),
            };
            commands.push(IVLCmd::havoc(&target, ty).with_span(span));
            Some(Expr::ident(target.as_str(), ty))
        }
        None => None,
    };

    for ensure in callee.ensures() {
        let mut formula = substitution::substitute_free_idents(ensure, &substitutions);
        if let Some(result) = &result {
            formula = substitution::substitute_result(&formula, result);
        }
        commands.push(IVLCmd::assume(&formula).with_span(span));
    }

    Ok(IVLCmd::seqs(&commands).with_span(span))
}
