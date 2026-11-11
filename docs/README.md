# Implementation documentation

Rustdoc is the canonical implementation documentation for this verifier. Each
feature has a module-level overview explaining its complete encoding, while
types and functions document their local responsibilities next to the code.

The `smt_encoding` module is the shared Boolean-formula conversion boundary.
It recursively rewrites `exists vars :: G` as `!(forall vars :: !G)` before
calling the provided SMT conversion. This works around unimplemented `Exists`
cases in `smtlib-lowlevel`'s constant collection and sort stripping without
modifying the dependency. It applies to proof obligations, domain axioms,
published function contracts/definitions, and safety lemmas. Earlier
well-definedness generation, substitutions, and WP are unchanged; types,
binders, references, and diagnostic source spans are preserved.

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

Before method translation, return positions are checked syntactically. Only a
return at the end of the top-level method body is supported. Earlier returns,
including those inside matches, loops, and for bodies, receive source errors
at their own spans; the affected method is not translated or verified. Other
methods are still checked. This deliberately rejects unsupported early-return
control flow rather than silently verifying a different program, and does not
implement Extension Feature 10. Unreachable branches are checked as well.

Function recursion uses call-local induction facts, documented in `functions`.
Body safety and recursive-call preconditions are proved first without the
current candidate contract. Termination is then checked. Only after those
checks pass are guarded facts collected at actual
recursive calls and included inside the implementation proof's formal-parameter
quantifier. They are not separate global assumptions and cannot justify the
function's base case. A failed function still publishes no logical facts.

The `functions::termination` module documents conservative termination
inference without changes to slang. It tries `p - k`, `k - p`, and `p - q`,
where `p` and `q` are distinct integer parameters and `k` is zero or an integer
constant in the requirements (including negative constants). A single measure
must be nonnegative under the preconditions and strictly decrease at every
recursive call under its path guards. All arguments are substituted together,
so a parameter used as a bound is not mistakenly treated as fixed. Quantified
call contexts retain their scopes and current entry parameters have separate
internal proof names. These queries use no candidate recursive postcondition.
Failed/unknown candidates are silent; if none works, one source error is
reported at the function name and no facts are published. This is an incomplete
search, not a claim that the rejected function necessarily diverges.

Before verifying any function, body-call cycles through distinct functions
are detected and rejected explicitly. Direct self-recursion uses the measure
search; acyclic functions need no measure. Mutual recursion, lexicographic
measures, and arbitrary ranking expressions remain unsupported. A future
function `decreases` field could let the programmer supply more general
measures, but the provided language is not modified here.

Without termination checking, recursion could circularly justify an
inconsistent contract or publish an inconsistent recursive equation, poisoning
unrelated solver queries. The termination gate prevents publication in those
cases. Abstract function contracts and domain axioms remain trusted; their
consistency is not checked. Limited unfolding is a separate solver-performance
technique, not a proof of source-function termination.

Regressions cover increasing/decreasing parameters, nonzero/negative limits,
parameter differences with both bounds changing, nondecreasing recursion,
missing lower bounds, incompatible measures across branches, contradictory
contracts/equations, and mutual cycles. Existing function examples remain in
the suite; the README's increasing recursive call now fails at termination,
while a terminating recursive example separately tests an incorrect base case.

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
