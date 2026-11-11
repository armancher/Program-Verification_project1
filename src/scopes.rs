//! Resolves local declarations to unique names before IVL translation.
//!
//! Slang type checking enforces lexical visibility but leaves identifiers as
//! source strings. IVL assignments and havoc therefore need a prior naming
//! pass to distinguish, for example, an outer `x` and an `x` declared inside a
//! match case. Each local declaration and for index receives a fresh internal
//! name. Parameters and method specifications keep their original names.
//!
//! The pass walks commands in source order, before continuations are built.
//! Scope frames store name bindings, not values: popping a frame restores
//! visibility but never rolls back assignments to outer variables. Declaration
//! initializers and for bounds are resolved before introducing their new names.
//! Quantifiers temporarily mask local bindings for the variables they bind.
//!
//! A cloned checked AST is returned with types, spans, and callee references
//! intact. The final return expression must be extracted from this resolved
//! body, so its identifiers agree with those subsequently lowered to IVL.

use std::collections::HashMap;

use slang::ast::{Case, Cases, Cmd, CmdKind, Expr, ExprKind, Name, Range};
use slang_ui::prelude::*;

/// Resolves every local declaration and its uses in a checked method body.
///
/// The reserved `@pv_local_` prefix cannot occur in source identifiers or
/// quantified variable names. A monotonically increasing declaration counter
/// distinguishes even declarations in different sibling scopes. Assignments
/// reuse the declaration's name; this is lexical renaming, not DSA conversion.
pub(crate) fn resolve_locals(body: &Cmd) -> Result<Cmd> {
    Resolver {
        frames: vec![HashMap::new()],
        next_local: 0,
    }
    .command(body)
}

/// Lexical name bindings; no execution state or variable values are stored.
struct Resolver {
    frames: Vec<HashMap<String, Name>>,
    next_local: usize,
}

impl Resolver {
    /// Finds the nearest binding, falling back to unchanged parameter names.
    fn name(&self, source: &Name) -> Name {
        let mut resolved = source.clone();
        resolved.ident = self.identifier(source.as_str()).to_owned();
        resolved
    }

    fn identifier<'a>(&'a self, source: &'a str) -> &'a str {
        self.frames
            .iter()
            .rev()
            .find_map(|frame| frame.get(source))
            .map_or(source, Name::as_str)
    }

    /// Creates a declaration binding while preserving its source name span.
    fn declare(&mut self, source: &Name) -> Name {
        let mut resolved = source.clone();
        resolved.ident = format!("@pv_local_{}_{}", source.ident, self.next_local);
        self.next_local += 1;
        self.frames
            .last_mut()
            .expect("the method scope always exists")
            .insert(source.ident.clone(), resolved.clone());
        resolved
    }

    /// Resolves an expression without changing the locations of its uses.
    ///
    /// Renaming visits identifier leaves directly so that each use retains its
    /// own span rather than acquiring the declaration's span. Quantifier frames
    /// bind names to themselves: a quantified `x` hides a local `x`, while other
    /// free identifiers still resolve through the enclosing frames.
    fn expression(&mut self, expr: &Expr) -> Result<Expr> {
        let mut resolved = expr.clone();
        resolved.kind = match &expr.kind {
            ExprKind::Ident(name) => ExprKind::Ident(self.identifier(name).to_owned()),
            ExprKind::Prefix(op, inner) => ExprKind::Prefix(*op, Box::new(self.expression(inner)?)),
            ExprKind::Infix(left, op, right) => ExprKind::Infix(
                Box::new(self.expression(left)?),
                *op,
                Box::new(self.expression(right)?),
            ),
            ExprKind::Ite(condition, yes, no) => ExprKind::Ite(
                Box::new(self.expression(condition)?),
                Box::new(self.expression(yes)?),
                Box::new(self.expression(no)?),
            ),
            ExprKind::Quantifier(quantifier, variables, body) => {
                self.frames.push(
                    variables
                        .iter()
                        .map(|variable| (variable.name.ident.clone(), variable.name.clone()))
                        .collect(),
                );
                let body = self.expression(body);
                self.frames.pop();
                ExprKind::Quantifier(*quantifier, variables.clone(), Box::new(body?))
            }
            ExprKind::FunctionCall {
                fun_name,
                args,
                function,
            } => ExprKind::FunctionCall {
                fun_name: fun_name.clone(),
                args: self.expressions(args)?,
                function: function.clone(),
            },
            // Old refers to parameters/globals at method entry, not to a local
            // shadowing them. Its existing downstream support is unchanged.
            ExprKind::Bool(_)
            | ExprKind::Num(_)
            | ExprKind::Old(_)
            | ExprKind::Result
            | ExprKind::Broke
            | ExprKind::Error => return Ok(resolved),
            other => bail!("scope resolution not implemented for expression {other:?}"),
        };
        Ok(resolved)
    }

    fn expressions(&mut self, expressions: &[Expr]) -> Result<Vec<Expr>> {
        expressions
            .iter()
            .map(|expr| self.expression(expr))
            .collect()
    }

    /// Each ordered case owns its declarations; assignments can still target
    /// enclosing declarations. Sibling cases always start in the same scope.
    fn cases(&mut self, cases: &Cases) -> Result<Cases> {
        let mut resolved = cases.clone();
        resolved.cases = cases
            .cases
            .iter()
            .map(|case| {
                self.frames.push(HashMap::new());
                let resolved = (|| -> Result<Case> {
                    Ok(Case {
                        condition: self.expression(&case.condition)?,
                        cmd: self.command(&case.cmd)?,
                    })
                })();
                self.frames.pop();
                resolved
            })
            .collect::<Result<_>>()?;
        Ok(resolved)
    }

    fn command(&mut self, cmd: &Cmd) -> Result<Cmd> {
        let mut resolved = cmd.clone();
        resolved.kind = match &cmd.kind {
            CmdKind::VarDefinition {
                name,
                ty,
                ty_span,
                expr,
            } => {
                // `var x := x + 1` reads the old x before declaring the new x.
                let expr = expr
                    .as_ref()
                    .map(|expr| self.expression(expr))
                    .transpose()?;
                CmdKind::VarDefinition {
                    name: self.declare(name),
                    ty: ty.clone(),
                    ty_span: *ty_span,
                    expr,
                }
            }
            CmdKind::Assignment { name, expr } => CmdKind::Assignment {
                name: self.name(name),
                expr: self.expression(expr)?,
            },
            CmdKind::Seq(first, second) => {
                let first = self.command(first)?;
                let second = self.command(second)?;
                CmdKind::Seq(Box::new(first), Box::new(second))
            }
            CmdKind::Match { body } => CmdKind::Match {
                body: self.cases(body)?,
            },
            CmdKind::Loop {
                invariants,
                variant,
                body,
            } => CmdKind::Loop {
                invariants: self.expressions(invariants)?,
                variant: variant
                    .as_ref()
                    .map(|expr| self.expression(expr))
                    .transpose()?,
                body: self.cases(body)?,
            },
            CmdKind::For {
                name,
                range,
                invariants,
                variant,
                body,
            } => {
                let Range::FromTo(start, end) = range;
                // Both bounds see the outer scope, even when the index has the
                // same source name as a variable used in a bound.
                let range = Range::FromTo(self.expression(start)?, self.expression(end)?);
                self.frames.push(HashMap::new());
                let scoped = (|| -> Result<CmdKind> {
                    let name = self.declare(name);
                    let invariants = self.expressions(invariants)?;
                    let variant = variant
                        .as_ref()
                        .map(|expr| self.expression(expr))
                        .transpose()?;
                    let mut body = body.clone();
                    self.frames.push(HashMap::new());
                    let command = self.command(&body.cmd);
                    self.frames.pop();
                    body.cmd = Box::new(command?);
                    Ok(CmdKind::For {
                        name,
                        range,
                        invariants,
                        variant,
                        body,
                    })
                })();
                self.frames.pop();
                scoped?
            }
            CmdKind::Assert { condition, message } => CmdKind::Assert {
                condition: self.expression(condition)?,
                message: message.clone(),
            },
            CmdKind::Assume { condition } => CmdKind::Assume {
                condition: self.expression(condition)?,
            },
            CmdKind::Return { expr } => CmdKind::Return {
                expr: expr
                    .as_ref()
                    .map(|expr| self.expression(expr))
                    .transpose()?,
            },
            CmdKind::MethodCall {
                name,
                fun_name,
                args,
                method,
            } => CmdKind::MethodCall {
                name: name.as_ref().map(|name| self.name(name)),
                fun_name: fun_name.clone(),
                args: self.expressions(args)?,
                method: method.clone(),
            },
            CmdKind::Break | CmdKind::Continue => return Ok(resolved),
            other => bail!("scope resolution not implemented for command {other:?}"),
        };
        Ok(resolved)
    }
}
