use crate::*;

fn encoded(source: &str) -> EncodedMethod {
    let file = slang::parse_file(source);
    assert!(file.parse_errors.is_empty(), "{:?}", file.parse_errors);
    assert!(file.tc_errors.is_empty(), "{:?}", file.tc_errors);
    let method = file.methods().into_iter().next().unwrap();
    encode_method(method.as_ref()).unwrap()
}

#[test]
fn entry_and_preservation_are_distinct_obligations() {
    let source =
        "method m(n: Int) { var i: Int := 0; loop invariant i <= n { i <= n => i := i + 1 } }";
    let obligations = wp_obligations(&encoded(source).body, Vec::new()).unwrap();

    let messages: Vec<_> = obligations.iter().map(|o| o.message.as_str()).collect();
    assert!(messages.contains(&"Invariant might not hold on entry"));
    assert!(messages
        .iter()
        .any(|message| message.starts_with("Invariant might not be preserved (branch 1")));
}

#[test]
fn shows_the_encoding() {
    let source =
        "method m(n: Int) { var i: Int := 0; loop invariant i <= n { i <= n => i := i + 1 } }";
    // run with `cargo test -- --nocapture` and read the IVL
    println!("{}", encoded(source).body);
}

#[test]
fn interruptions_discard_body_suffix_from_final_ivl() {
    for interruption in ["break", "continue"] {
        let source =
            format!("method m() {{ loop {{ true => {interruption}; assert 1 / 0 == 1 }} }}");
        let body = encoded(&source).body;
        let obligations = wp_obligations(&body, Vec::new()).unwrap();
        // The unreachable assertion and its division check are absent, not
        // merely made vacuous by an assume false in the final IVL.
        assert!(obligations.is_empty(), "{obligations:?}");
        assert!(!body.to_string().contains("Division by zero"));
    }
}

#[test]
fn discarded_suffix_can_still_report_translation_errors() {
    // The inner for resets the loop context, even though its translation
    // will ultimately be discarded by the preceding break.
    let file =
        slang::parse_file("method m() { loop { true => break; for k in 0..1 { continue } } }");
    assert!(file.parse_errors.is_empty());
    assert!(file.tc_errors.is_empty());
    let method = file.methods().into_iter().next().unwrap();
    let error = encode_method(method.as_ref())
        .err()
        .expect("unsupported continue");
    assert!(error.to_string().contains("continue is supported only"));
}

#[test]
fn for_body_does_not_inherit_outer_loop_context() {
    for interruption in ["break", "continue"] {
        for range in ["0..1", "0..n"] {
            let source = format!(
                "method m(n: Int) {{ loop {{ true => for k in {range} {{ {interruption} }} }} }}"
            );
            let file = slang::parse_file(&source);
            assert!(file.parse_errors.is_empty(), "{:?}", file.parse_errors);
            assert!(file.tc_errors.is_empty(), "{:?}", file.tc_errors);
            let method = file.methods().into_iter().next().unwrap();
            let error = encode_method(method.as_ref()).err().expect("for boundary");
            assert!(error
                .to_string()
                .contains("supported only inside loop bodies"));
        }
    }
}

#[test]
fn broke_lowering_preserves_expression_span_and_type() {
    use slang::{
        ast::{Name, Type},
        Span,
    };

    let span = Span::from_start_end(12, 17);
    let original = Expr::broke().with_span(span);
    let name = Name::ident("@pv_broke_42".to_owned());
    let lowered = loops::replace_broke(&original, &name);
    assert_eq!(lowered.span, original.span);
    assert_eq!(lowered.ty, Type::Bool);
    assert!(matches!(lowered.kind, ExprKind::Ident(ref ident) if ident == name.as_str()));
}
