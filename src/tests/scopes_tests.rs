use crate::*;
use slang::ast::{Name, Range, Type};

fn resolved_body(source: &str) -> Cmd {
    let file = slang::parse_file(source);
    assert!(file.parse_errors.is_empty(), "{:?}", file.parse_errors);
    assert!(file.tc_errors.is_empty(), "{:?}", file.tc_errors);
    let method = file.methods().into_iter().next().unwrap();
    let original = &method.body.as_ref().unwrap().cmd;
    let original_name = declaration(top_level(original)[0]).0.clone();
    let resolved = scopes::resolve_locals(original).unwrap();
    // Resolving a cloned body must leave the shared checked AST unchanged.
    assert_eq!(declaration(top_level(original)[0]).0, &original_name);
    resolved
}

fn top_level(cmd: &Cmd) -> Vec<&Cmd> {
    match &cmd.kind {
        CmdKind::Seq(first, second) => {
            let mut commands = top_level(first);
            commands.extend(top_level(second));
            commands
        }
        _ => vec![cmd],
    }
}

fn declaration(cmd: &Cmd) -> (&Name, Option<&Expr>) {
    let CmdKind::VarDefinition { name, expr, .. } = &cmd.kind else {
        panic!("expected a declaration");
    };
    (name, expr.as_ref())
}

fn assertion(cmd: &Cmd) -> &Expr {
    let CmdKind::Assert { condition, .. } = &cmd.kind else {
        panic!("expected an assertion");
    };
    condition
}

#[test]
fn branch_bindings_are_popped_without_undoing_outer_assignments() {
    let source = "method m() { var x: Int := 42; match { true => var x: Int := 0; x := 1, true => x := 2 }; assert x == 42 }";
    let body = resolved_body(source);
    let commands = top_level(&body);
    let outer = declaration(commands[0]).0;
    let CmdKind::Match { body } = &commands[1].kind else {
        panic!("expected a match");
    };
    let first = top_level(&body.cases[0].cmd);
    let inner = declaration(first[0]).0;
    assert_ne!(outer.ident, inner.ident);
    let CmdKind::Assignment { name, .. } = &first[1].kind else {
        panic!("expected an assignment")
    };
    assert_eq!(name.ident, inner.ident);
    let CmdKind::Assignment { name, .. } = &body.cases[1].cmd.kind else {
        panic!("expected an assignment")
    };
    assert_eq!(name.ident, outer.ident);
    assert_eq!(
        assertion(commands[2]).to_string(),
        format!("({outer} == 42)")
    );
}

#[test]
fn initializer_uses_previous_binding_and_identifier_spans_survive() {
    let source =
        "method m() { var x: Int := 42; match { true => var x: Int := x + 1 }; assert x == 42 }";
    let body = resolved_body(source);
    let commands = top_level(&body);
    let outer = declaration(commands[0]).0;
    let CmdKind::Match { body } = &commands[1].kind else {
        panic!("expected a match")
    };
    let (inner, initializer) = declaration(&body.cases[0].cmd);
    let initializer = initializer.unwrap();
    let ExprKind::Infix(previous, _, _) = &initializer.kind else {
        panic!("expected addition")
    };
    assert_eq!(previous.to_string(), outer.as_str());
    assert_eq!(previous.ty, Type::Int);
    assert_ne!(outer.ident, inner.ident);
    for name in [outer, inner] {
        assert_eq!(&source[name.span.start()..name.span.end()], "x");
    }
    assert_eq!(&source[previous.span.start()..previous.span.end()], "x");
    assert_eq!(
        &source[initializer.span.start()..initializer.span.end()],
        "x + 1"
    );
}

#[test]
fn for_bounds_use_outer_binding_before_index_and_body_scopes() {
    let source = "method m() { var x: Int := 3; for x in x..(x + 1) invariant x >= 3 decreases 5 - x { var x: Int := x + 10 }; assert x == 3 }";
    let body = resolved_body(source);
    let commands = top_level(&body);
    let outer = declaration(commands[0]).0;
    let CmdKind::For {
        name: index,
        range,
        invariants,
        variant,
        body,
    } = &commands[1].kind
    else {
        panic!("expected a for");
    };
    let Range::FromTo(start, end) = range;
    assert_eq!(start.to_string(), outer.as_str());
    assert_eq!(end.to_string(), format!("({outer} + 1)"));
    assert_ne!(index.ident, outer.ident);
    assert_eq!(invariants[0].to_string(), format!("({index} >= 3)"));
    assert_eq!(
        variant.as_ref().unwrap().to_string(),
        format!("(5 - {index})")
    );
    let (inner, initializer) = declaration(&body.cmd);
    assert_ne!(inner.ident, index.ident);
    assert_eq!(initializer.unwrap().to_string(), format!("({index} + 10)"));
    assert_eq!(
        assertion(commands[2]).to_string(),
        format!("({outer} == 3)")
    );
}

#[test]
fn quantifiers_mask_only_the_names_they_bind() {
    let source = "method m() { var x: Int := 42; assert forall x: Int :: x == x; assert forall y: Int :: x == 42; assert x == 42 }";
    let body = resolved_body(source);
    let commands = top_level(&body);
    let outer = declaration(commands[0]).0;
    assert_eq!(
        assertion(commands[1]).to_string(),
        "forall x: Int :: (x == x)"
    );
    assert_eq!(
        assertion(commands[2]).to_string(),
        format!("forall y: Int :: ({outer} == 42)")
    );
    assert_eq!(
        assertion(commands[3]).to_string(),
        format!("({outer} == 42)")
    );
}

#[test]
fn sibling_declarations_have_distinct_names_even_with_different_types() {
    let source = "method m() { var x: Int := 42; loop { true => var x: Int := 0; break, true => var x: Bool := false; break } }";
    let body = resolved_body(source);
    let commands = top_level(&body);
    let outer = declaration(commands[0]).0;
    let CmdKind::Loop { body, .. } = &commands[1].kind else {
        panic!("expected a loop")
    };
    let first = declaration(top_level(&body.cases[0].cmd)[0]).0;
    let second = declaration(top_level(&body.cases[1].cmd)[0]).0;
    assert_ne!(first.ident, second.ident);
    assert_ne!(outer.ident, first.ident);
    assert_ne!(outer.ident, second.ident);
    let modified = loops::modified_variables(body);
    assert_eq!(modified.len(), 2);
    assert!(modified
        .iter()
        .any(|(name, ty)| name.ident == first.ident && *ty == Type::Int));
    assert!(modified
        .iter()
        .any(|(name, ty)| name.ident == second.ident && *ty == Type::Bool));
}
