# Implementation documentation

Rustdoc is the canonical implementation documentation for this verifier. Each
feature has a module-level overview explaining its complete encoding, while
types and functions document their local responsibilities next to the code.

The crate-level documentation in `src/lib.rs` describes Core Feature A and the
shared verification pipeline. The `domains` module documents Extension Feature
5, the `functions` module documents Extension Feature 6, and `loops` describes
Extension Feature 11 (break, continue, and contextual `broke`). Other feature
modules should follow the same structure instead of creating
separate, duplicated design documents.

The `scopes` module documents the shared lexical naming pass before IVL:
local declarations and for indices get distinct internal names, scope exit
restores name visibility, and the retained return is taken from the resolved
body. Source types and spans are preserved. This is separate from assignment
substitution and DSA; assignments still update the same resolved declaration.

Generate the complete documentation, including private implementation modules,
with:

```text
cargo doc --no-deps --document-private-items
```

Unit tests for translation and loop encoding are grouped in `src/tests/`,
where they can access private implementation details. End-to-end verifier
tests remain in the top-level `tests/` directory. Small module-local unit
tests, such as those for substitution, stay next to their implementation.

## File-based test runner

`tests/tests.rs` runs the verifier on each `.slang` file. Result validation lives
in `tests/support/mod.rs` and is also exercised by `tests/runner_regressions.rs`,
a separate integration-test target automatically run by `cargo test`.

The runner first checks `TestResult::error()`. Any internal error means analysis
did not complete, so the test fails with the input path and the original error
details. This applies even if no source reports were emitted, or if all reports
emitted before interruption match the expected lines. An empty report list alone
is not evidence of successful verification.

Only after this check does the runner compare report lines with `@CheckError`
markers using the existing convention. Expected verification errors still pass
negative tests; internal errors cannot be made expected with `@CheckError`.
Warning/`unknown` handling is unchanged by this fix and remains a separate concern.

The runner regressions cover a verified program, an expected assertion failure,
an internal error with no reports, and an internal error after an expected report.
