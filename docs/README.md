# Implementation documentation

Rustdoc is the canonical implementation documentation for this verifier. Each
feature has a module-level overview explaining its complete encoding, while
types and functions document their local responsibilities next to the code.

## Reading guide

| Location | Responsibility |
|---|---|
| Crate documentation (`src/lib.rs`) | Core A, contracts, labelled WP, supported return positions, and solver results |
| `domains` | Feature 5: declarations, axiom safety, and trusted assumptions |
| `functions` | Feature 6: definition checks, call-local induction, and publication |
| `functions::termination` | Inferred ranking measures, lexical call scopes, and rejected mutual recursion |
| `loops` | Core B and Features 1, 4, 8, 11: loop abstraction, for encodings, variants, and interruptions |
| `methods` | Feature 2: modular method calls and partial correctness |
| `scopes` / `substitution` | Lexical declaration names and capture-avoiding expression substitution |
| `well_definedness` | Division/modulo safety and function-call preconditions |
| `smt_encoding` | Final existential lowering for backend compatibility |
| `ivl` / `ivl_ext` / `obligation` | Intermediate commands, constructors, and diagnostic metadata |

Feature overviews explain the pipeline, assumptions, limits, and tests. Local
comments explain non-obvious implementation choices rather than repeat Rust
syntax. Keep encoding details next to the code instead of duplicating them in
this index. [Error reporting](core-c.md) describes the cross-cutting diagnostic
policy. The [root README](../README.md) lists implemented features and run
commands; the [original assignment](project-specification.md) is preserved
separately from implementation documentation.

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
The checker currently compares all report severities by line, so an `unknown`
warning can satisfy a marker. Such a test is not evidence of a confirmed
counterexample; `domain-readme-bad.slang` is an example. Distinguishing warning
expectations from errors remains a separate improvement.

The runner regressions cover a verified program, an expected assertion failure,
an internal error with no reports, and an internal error after an expected report.
