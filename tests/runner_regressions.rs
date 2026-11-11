//! Regressions for accepting/rejecting verifier results, not for source features.

mod support;

use datatest_stable::Utf8Path;
use slang_template::App;

#[test]
fn verified_program_passes() {
    let content = "method client() { assert 2 + 2 == 4 }";
    let result = slang_ui::test(App, content);
    assert!(result.error().is_none(), "{:?}", result.error());
    assert!(result.reports().is_empty());
    assert!(support::check_result(Utf8Path::new("verified.slang"), content, &result).is_ok());
}

#[test]
fn expected_verification_error_passes() {
    let content = "method client() {\n    // @CheckError\n    assert false\n}";
    let result = slang_ui::test(App, content);
    assert!(result.error().is_none(), "{:?}", result.error());
    assert!(result.has_errors());
    assert!(support::check_result(Utf8Path::new("expected-error.slang"), content, &result).is_ok());
}

#[test]
fn internal_error_without_reports_fails() {
    // This AST passes parsing/type checking but cannot be encoded because the
    // value-returning method lacks a final return. It produces Err, not a report.
    let content = "method client(): Int { assert true }";
    let result = slang_ui::test(App, content);
    assert!(result.error().is_some());
    assert!(result.reports().is_empty());
    let error = support::check_result(Utf8Path::new("missing-return.slang"), content, &result)
        .expect_err("an interrupted analysis must not pass as an error-free program");
    let message = error.to_string();
    assert!(message.contains("missing-return.slang"), "{message}");
    assert!(
        message.contains("must end with a return expression"),
        "{message}"
    );
}

#[test]
fn internal_error_after_expected_report_still_fails() {
    // Matching every expected report is insufficient: analysis can fail later,
    // leaving subsequent methods unchecked even though the report sets match.
    let content = "method first() {\n    // @CheckError\n    assert false\n}\nmethod second(): Int { assert true }";
    let result = slang_ui::test(App, content);
    assert!(result.error().is_some());
    assert_eq!(result.reports().len(), 1);
    let error = support::check_result(Utf8Path::new("interrupted.slang"), content, &result)
        .expect_err("expected reports must never hide an internal error");
    let message = error.to_string();
    assert!(message.contains("interrupted.slang"), "{message}");
    assert!(message.contains("second"), "{message}");
}
