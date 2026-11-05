pub mod ivl;
mod ivl_ext;
pub mod obligation;
mod well_definedness;

use ivl::{IVLCmd, IVLCmdKind};
use obligation::Obligation;
use slang::ast::{Cmd, CmdKind, Expr};
use slang_ui::prelude::*;

pub struct App;

impl slang_ui::Hook for App {
    fn analyze(&self, cx: &slang_ui::Context, file: &slang::SourceFile) -> Result<()> {
        // get reference to z3 solver
        let mut solver = cx.solver()?;

        // iterate all methods
        for m in file.methods() {
            // convert all the preconditions into smt
            let pres: Vec<smtlib::Bool<'_>> = m
                .requires()
                .map(|pre| Ok(pre.smt(cx.smt_st())?.as_bool()?))
                .collect::<Result<_>>()?;

            // get method body, convert to IVL
            let cmd = &m.body.clone().unwrap().cmd;
            let ivl = cmd_to_ivlcmd(cmd)?;

            // compute proof obligations with no additional postconditions yet
            let obligations = wp(&ivl, Vec::new())?;
            let obligations = obligations
                .into_iter()
                .map(|obligation| {
                    Ok((
                        obligation.formula.smt(cx.smt_st())?.as_bool()?,
                        obligation.span,
                        obligation.message,
                    ))
                })
                .collect::<Result<Vec<_>>>()?;

            // open a solver scope for this method
            solver.scope(|solver| {
                // assert all preconditions once per method
                for pre in pres {
                    solver.assert(pre)?;
                }

                for (soblig, span, message) in obligations {
                    // open a solver scope for this obligation
                    solver.scope(|solver| {
                        // assert the negation of theobligation
                        solver.assert(!soblig)?;
                        // check sat of !obligation
                        match solver.check_sat()? {
                            smtlib::SatResult::Sat => {
                                cx.error(span, message.clone());
                            }
                            smtlib::SatResult::Unknown => {
                                cx.warning(span, format!("{message}: unknown sat result"));
                            }
                            smtlib::SatResult::Unsat => (),
                        }

                        Ok(())
                    })?;
                }

                Ok(())
            })?;
        }

        Ok(())
    }
}

/// Encode a Cmd into IVL
fn cmd_to_ivlcmd(cmd: &Cmd) -> Result<IVLCmd> {
    match &cmd.kind {
        CmdKind::Assert { condition, message } => Ok(prepend_checks(
            condition,
            IVLCmd::assert(condition, message).with_span(cmd.span),
        )),
        CmdKind::Assume { condition } => Ok(prepend_checks(
            condition,
            IVLCmd::assume(condition).with_span(cmd.span),
        )),
        c => bail!("not yet implemented: cmd_to_ivlcmd {c:?}"),
    }
}

/// Prepend the checks required to evaluate `expr` to `command`.
fn prepend_checks(expr: &Expr, command: IVLCmd) -> IVLCmd {
    let mut commands = well_definedness::checks(expr);
    commands.push(command);
    IVLCmd::seqs(&commands)
}

/// Compute the weakest precondition of IVL program
fn wp(ivl: &IVLCmd, mut post: Vec<Obligation>) -> Result<Vec<Obligation>> {
    match &ivl.kind {
        IVLCmdKind::Assert { condition, message } => {
            post.insert(
                0,
                Obligation::new(condition.clone(), ivl.span, message.clone()),
            );
            Ok(post)
        }
        c => bail!("not yet implemented: wp of {:?}", c),
    }
}
