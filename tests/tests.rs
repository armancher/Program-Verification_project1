//! File-based verifier tests using the professor's `@CheckError` convention.
//!
//! The result check is shared with `runner_regressions.rs`, so its regressions
//! exercise the same code used to accept or reject every `.slang` example.
//! Internal analysis errors always fail before source-report markers are
//! compared; expected verification errors still form successful negative tests.

mod support;

use datatest_stable::Utf8Path;
use slang_template::App;

datatest_stable::harness! {
    { test = test_verifier, root = "tests", pattern = r"(.*).\.slang" },
}
fn test_verifier(path: &Utf8Path, content: String) -> datatest_stable::Result<()> {
    let result = slang_ui::test(App, &content);
    support::check_result(path, &content, &result)
}
