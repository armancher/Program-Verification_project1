//! SMT declarations and axioms for user-defined slang domains.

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
