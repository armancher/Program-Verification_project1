//! Supported return positions are checked before IVL or SMT translation.

use crate::*;

fn rejected_returns(source: &str) -> Vec<String> {
    let file = slang::parse_file(source);
    assert!(file.parse_errors.is_empty(), "{:?}", file.parse_errors);
    assert!(file.tc_errors.is_empty(), "{:?}", file.tc_errors);
    let method = file.methods().into_iter().next().unwrap();
    unsupported_returns(&method.body.as_ref().unwrap().cmd)
        .into_iter()
        .map(|span| source[span.start()..span.end()].to_owned())
        .collect()
}

#[test]
fn final_returns_remain_supported_after_nested_sequences() {
    for source in [
        "method m(): Int { return 1 }",
        "method m(): Int { var x: Int := 0; x := 1; return x }",
        "method m() { assert true; return }",
        "method m() { assert true }",
    ] {
        assert!(rejected_returns(source).is_empty());
    }
}

#[test]
fn earlier_returns_are_rejected_with_their_exact_source_span() {
    assert_eq!(
        rejected_returns("method m(): Int { return 0; return 1; return 2 }"),
        vec!["return 0", "return 1"]
    );
    assert_eq!(
        rejected_returns("method m() { return; assert false }"),
        vec!["return"]
    );
}

#[test]
fn returns_in_nested_bodies_are_rejected_even_in_final_or_unreachable_branches() {
    for source in [
        "method m(): Int { match { false => return 0, true => return 1 } }",
        "method m(): Int { loop { true => return 0 }; return 1 }",
        "method m(): Int { for i in 0..1 { return 0 }; return 1 }",
    ] {
        assert!(!rejected_returns(source).is_empty());
    }
}
