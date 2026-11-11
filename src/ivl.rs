//! Intermediate commands consumed by weakest-precondition propagation.
//!
//! Source control flow lowers to sequences, assumptions, and nondeterministic
//! choices. Assignments remain explicit until WP substitutes their values;
//! this representation is not dynamic single assignment form.

use slang::{
    ast::{Expr, Name, Type},
    Span,
};
use slang_ui::prelude::*;

/// An intermediate command and its diagnostic source location.
#[derive(Debug, Clone)]
pub struct IVLCmd {
    /// Source location, or a default span for a synthetic command.
    pub span: Span,
    /// Operation interpreted by the WP transformer.
    pub kind: IVLCmdKind,
}

/// Operations supported by the shared verification-condition generator.
#[derive(Debug, Clone)]
pub enum IVLCmdKind {
    /// Updates a variable; WP substitutes the expression into later obligations.
    Assignment { name: Name, expr: Expr },
    /// Forgets a variable's value; WP universally quantifies later obligations.
    Havoc { name: Name, ty: Type },

    /// Restricts the path to states satisfying the condition.
    Assume { condition: Expr },
    /// Requires the condition, then assumes it to suppress cascading failures.
    Assert { condition: Expr, message: String },

    /// Executes the first command before the second.
    Seq(Box<IVLCmd>, Box<IVLCmd>),
    /// Requires both alternatives to verify on their feasible paths.
    NonDet(Box<IVLCmd>, Box<IVLCmd>),
}
