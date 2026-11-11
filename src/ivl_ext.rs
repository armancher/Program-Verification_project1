//! IVL constructors and diagnostic formatting.
//!
//! Constructors clone their inputs and use default spans. Translation sites
//! attach source locations with [`IVLCmd::with_span`] where needed. A no-op is
//! `assume true`; an unreachable continuation is `assume false`.

use slang::{
    ast::{Expr, Name, Type},
    Span,
};
use slang_ui::prelude::*;

use crate::ivl::{IVLCmd, IVLCmdKind};

impl IVLCmd {
    /// Creates an assignment without changing the variable's declared type.
    pub fn assign(name: &Name, expr: &Expr) -> IVLCmd {
        IVLCmd {
            span: Span::default(),
            kind: IVLCmdKind::Assignment {
                name: name.clone(),
                expr: expr.clone(),
            },
        }
    }
    /// Sequences this command before `other`.
    pub fn seq(&self, other: &IVLCmd) -> IVLCmd {
        IVLCmd {
            span: Span::default(),
            kind: IVLCmdKind::Seq(Box::new(self.clone()), Box::new(other.clone())),
        }
    }
    /// Sequences commands in slice order; an empty slice becomes a no-op.
    pub fn seqs(cmds: &[IVLCmd]) -> IVLCmd {
        cmds.iter()
            .cloned()
            .reduce(|a, b| IVLCmd::seq(&a, &b))
            .unwrap_or(IVLCmd::nop())
    }
    /// Creates a choice whose two feasible alternatives must both verify.
    pub fn nondet(&self, other: &IVLCmd) -> IVLCmd {
        IVLCmd {
            span: Span::default(),
            kind: IVLCmdKind::NonDet(Box::new(self.clone()), Box::new(other.clone())),
        }
    }
    /// Combines alternatives; an empty choice has no reachable path.
    pub fn nondets(cmds: &[IVLCmd]) -> IVLCmd {
        cmds.iter()
            .cloned()
            .reduce(|a, b| IVLCmd::nondet(&a, &b))
            .unwrap_or(IVLCmd::unreachable())
    }
    /// Restricts the current path without creating a proof obligation.
    pub fn assume(condition: &Expr) -> IVLCmd {
        IVLCmd {
            span: Span::default(),
            kind: IVLCmdKind::Assume {
                condition: condition.clone(),
            },
        }
    }
    /// Creates a labelled assertion; WP also assumes it for later obligations.
    pub fn assert(condition: &Expr, message: &str) -> IVLCmd {
        IVLCmd {
            span: Span::default(),
            kind: IVLCmdKind::Assert {
                condition: condition.clone(),
                message: message.to_owned(),
            },
        }
    }
    /// Forgets the variable's value while retaining its type for quantification.
    pub fn havoc(name: &Name, ty: &Type) -> IVLCmd {
        IVLCmd {
            kind: IVLCmdKind::Havoc {
                name: name.clone(),
                ty: ty.clone(),
            },
            span: Span::default(),
        }
    }
    /// Creates `assume true`, the identity for sequential composition.
    pub fn nop() -> IVLCmd {
        IVLCmd::assume(&Expr::bool(true))
    }
    /// Creates `assume false`, making downstream obligations vacuous.
    pub fn unreachable() -> IVLCmd {
        IVLCmd::assume(&Expr::bool(false))
    }
    /// Replaces this command's span without changing its operation or children.
    pub fn with_span(self, span: Span) -> IVLCmd {
        IVLCmd {
            span,
            kind: self.kind,
        }
    }
}

impl std::fmt::Display for IVLCmd {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.kind {
            IVLCmdKind::Assignment { name, expr } => write!(f, "{name} := {expr}"),
            IVLCmdKind::Havoc { name, .. } => write!(f, "havoc {name}"),
            IVLCmdKind::Assume { condition } => write!(f, "assume {condition}"),
            IVLCmdKind::Assert { condition, .. } => write!(f, "assert {condition}"),
            IVLCmdKind::Seq(c1, c2) => write!(f, "{c1} ; {c2}"),
            IVLCmdKind::NonDet(c1, c2) => write!(f, "{{ {c1} }} [] {{ {c2} }}"),
        }
    }
}
