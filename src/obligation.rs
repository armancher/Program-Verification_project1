//! Source-labelled verification conditions for commands, contracts, and axioms.
//!
//! Obligations remain expressed as slang [`Expr`] values until the analysis
//! boundary converts them to SMT. Keeping the formula together with its source
//! location and diagnostic message allows the solver to report a failed
//! verification condition at the program construct that originated it.

use slang_ui::prelude::slang::{ast::Expr, Span};

/// A logical property that must hold for verification to succeed.
///
/// An obligation carries both the property to prove and the diagnostic
/// information needed if the SMT solver finds a counterexample. The formula's
/// own [`Expr::span`] remains available in addition to [`Self::span`]: the
/// former identifies the expression, while the latter identifies the source
/// construct that generated the obligation.
#[derive(Debug, Clone)]
pub struct Obligation {
    /// Formula checked for validity in the current solver context. Local
    /// assumptions, such as method preconditions, are encoded in the formula.
    pub formula: Expr,

    /// Source location of the construct that generated this obligation.
    pub span: Span,

    /// Diagnostic message to report when the formula cannot be proved.
    pub message: String,
}

impl Obligation {
    /// Creates an obligation from a formula and its diagnostic information.
    pub fn new(formula: Expr, span: Span, message: String) -> Self {
        Self {
            formula,
            span,
            message,
        }
    }
}
