//! Shared result validation for the file-based runner and its regressions.
//!
//! A verifier result has two independent channels: source reports and an
//! optional internal error. Reports can be expected by `@CheckError`; an
//! internal error means analysis did not complete and always fails the test,
//! including when the reports collected before the failure match all markers.

use datatest_stable::Utf8Path;
use itertools::Itertools;
use regex::Regex;
use slang_ui::prelude::slang::Position;
use std::collections::HashSet;

/// Rejects interrupted analyses before comparing `@CheckError` line markers.
///
/// Internal failures include the input path and the original error chain and
/// location. Expected verification failures remain valid negative tests. The
/// existing report-line comparison, including its treatment of warnings, is
/// preserved; this check does not redefine the marker syntax or severities.
pub fn check_result(
    path: &Utf8Path,
    content: &str,
    result: &slang_ui::TestResult,
) -> datatest_stable::Result<()> {
    // An empty report list does not prove success: encoding/SMT errors are
    // returned separately. Do not use has_errors() here, since it also includes
    // the source errors that negative tests are specifically meant to expect.
    if let Some(error) = result.error() {
        return Err(format!("Verifier analysis failed for {path}: {error:?}").into());
    }

    let actual = result
        .reports()
        .iter()
        .map(|x| Position::from_byte_offset(content, x.span.start()).line + 1)
        .unique()
        .sorted()
        .collect::<HashSet<_>>();
    let re = Regex::new(r"\s*//\s+(@CheckError)").unwrap();
    let expected = re
        .find_iter(content)
        .map(|c| Position::from_byte_offset(content, c.start() + 2).line + 2)
        .unique()
        .sorted()
        .collect::<HashSet<_>>();
    let extra_errors = actual.difference(&expected).collect::<HashSet<_>>();
    let missing_errors = expected.difference(&actual).collect::<HashSet<_>>();

    if !extra_errors.is_empty() && !missing_errors.is_empty() {
        Err(format!(
            "Extra errors in lines: {}. Missing errors in lines: {}.",
            extra_errors.iter().join(", "),
            missing_errors.iter().join(", ")
        )
        .into())
    } else if extra_errors.is_empty() && !missing_errors.is_empty() {
        Err(format!(
            "Missing errors in lines: {}.",
            missing_errors.iter().join(", ")
        )
        .into())
    } else if !extra_errors.is_empty() && missing_errors.is_empty() {
        Err(format!("Extra errors in lines: {}.", extra_errors.iter().join(", ")).into())
    } else {
        Ok(())
    }
}
