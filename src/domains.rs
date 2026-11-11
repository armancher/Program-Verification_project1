//! # Extension Feature 5: custom type definitions
//!
//! This module encodes user-defined slang domains as uninterpreted SMT sorts,
//! their abstract functions as uninterpreted SMT functions, and their axioms
//! as file-wide solver assumptions.
//!
//! ## Declarations
//!
//! Slang's type checker resolves domain types before verification. For every
//! domain, [`declarations`] creates the SMT declarations for its abstract
//! functions. The `smtlib` API does not expose a tracked operation dedicated
//! solely to declaring a sort, but it declares every sort occurring in a
//! function signature. The encoding therefore also creates a private
//! zero-argument anchor for each domain. Its `@`-prefixed name cannot be
//! written as a slang identifier, and declaring it introduces the sort without
//! imposing a logical constraint. This also covers empty domains and sorts
//! used only under quantifiers.
//!
//! Domains are file-level declarations, so their sorts, functions, and axioms
//! remain available while every method is verified. Method parameters and
//! local variables still live only in the corresponding method scope.
//!
//! ## Axiom pipeline
//!
//! The analysis in [`crate::App`] processes domains in this order:
//!
//! ```text
//! declare all domain sorts and functions
//! generate safety obligations for every axiom
//! prove those obligations without assuming any domain axiom
//! retain only proved safety formulas as global lemmas
//! assert every original axiom
//! verify user-defined functions and publish their successful facts
//! verify each method in its own scope
//! ```
//!
//! Checking axiom well-definedness before asserting any axiom avoids circular
//! justification. Proved safety formulas may safely help later solver queries;
//! failed or unknown checks are reported but never retained as lemmas. The
//! original axiom is still asserted after a failed safety check so that the
//! verifier reports the originating error without producing failures caused
//! merely by a missing assumption.
//! Safety queries are independent: successful checks are asserted only after
//! the entire batch finishes, not used to justify other checks in that batch.
//! Once retained, those lemmas remain available to function and method proofs.
//!
//! Axioms are trusted assumptions. The verifier deliberately does not attempt
//! to prove that the complete set of axioms is consistent.
//!
//! ## Shared verification machinery
//!
//! Axiom safety uses [`crate::well_definedness::proof_obligations`], the same
//! recursive traversal used for contracts and executable expressions.
//! [`crate::encode_obligations`] converts the resulting labelled formulas to
//! SMT, and [`crate::verify_obligations`] returns exactly those proved valid so
//! they can be retained as global lemmas.
//!
//! ## Tests
//!
//! The `tests/domain-*.slang` integration tests cover abstract symbols,
//! quantified custom sorts, properties implied by axioms, and an axiom whose
//! expression is not well-defined. `domain-readme-bad.slang` currently yields
//! an `unknown` warning, not a confirmed counterexample.

use slang::ast::DomainAxiom;
use slang_ui::prelude::*;

/// Builds the SMT declarations required by user-defined domains.
///
/// Each domain receives a private zero-argument anchor whose declaration
/// forces `smtlib` to declare the corresponding sort. This also supports
/// empty domains and domains used only inside quantified axioms. The anchor
/// does not constrain the sort and its `@`-prefixed name cannot be written as
/// a slang identifier. Domain functions remain uninterpreted: only their
/// argument and result sorts are declared here.
pub(crate) fn declarations<'st>(
    file: &slang::SourceFile,
    storage: &'st smtlib::Storage,
) -> Result<Vec<smtlib::funs::Fun<'st>>> {
    let mut declarations = Vec::new();

    for domain in file.domains() {
        let sort = smtlib::sorts::Sort::new(storage, domain.name.as_str());
        declarations.push(smtlib::funs::Fun::new(
            storage,
            format!("@pv_domain_{}", domain.name),
            Vec::new(),
            sort,
        ));

        for function in domain.functions() {
            declarations.push(function.smt(storage)?);
        }
    }

    Ok(declarations)
}

/// Collects all domain axioms in source order.
///
/// Cloning the small AST nodes keeps their lifetime independent of the
/// temporary `Arc<Domain>` values returned by [`slang::SourceFile::domains`].
pub(crate) fn axioms(file: &slang::SourceFile) -> Vec<DomainAxiom> {
    file.domains()
        .into_iter()
        .flat_map(|domain| domain.axioms().cloned().collect::<Vec<_>>())
        .collect()
}
