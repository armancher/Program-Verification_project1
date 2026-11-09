use super::*;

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
