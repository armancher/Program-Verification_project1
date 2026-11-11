# Implementation documentation

Rustdoc is the canonical implementation documentation for this verifier. Each
feature has a module-level overview explaining its complete encoding, while
types and functions document their local responsibilities next to the code.
This file is the index: it records which features are implemented, how the
shared pipeline fits together, and the cross-cutting decisions that belong to
no single module.

Generate the complete documentation, including private implementation modules,
with:

```text
cargo doc --no-deps --document-private-items
```

## Implemented features

| | | |
|---|---|---|
| Core A | single loop-free method 
| Core B | partial correctness of loops 
| Core C | error reporting 
| Extension 1 | bounded `for` loops 
| Extension 2 | mutually recursive methods 
| Extension 4 | unbounded `for` loops 
| Extension 5 | custom type definitions 
| Extension 6 | user-defined functions 
| Extension 8 | total correctness of loops 
| Extension 11 | `break` and `continue` 



Every feature has at least one example that verifies and one that does not, in
the top-level `tests/` directory, named by feature prefix. Core Feature C has
only failing examples, as its specification requests.

## The pipeline

```text
checked slang AST
    -> AST with unique local declaration names
    -> source-spanned IVL commands
    -> labelled proof obligations
    -> SMT formulas
    -> independent solver checks and diagnostics
```

`App::analyze` in `src/lib.rs` drives it. Parsing and type checking are provided
by the `slang` crate; this crate lowers the checked AST to an intermediate
verification language, propagates proof obligations backwards, converts them to
SMT, and reports failures at their source locations.

Every property is represented by an `Obligation` carrying its formula, source
span, and failure message. Keeping a list of obligations rather than a single
verification condition is what preserves separate diagnostics for assertions,
expression safety, postconditions, and loop invariants.

Each obligation is checked by asserting its negation in its own solver scope: a
formula is valid exactly when its negation is unsatisfiable. `unsat` proves the
obligation, `sat` reports its stored error, and `unknown` produces a warning,
since an undecided query is not evidence that the program is wrong. Independent
scopes prevent one obligation from becoming an assumption for an unrelated one.

## Core Feature A and the shared foundation

The crate-level documentation in `src/lib.rs` describes Core Feature A: a method
body of declarations, assignments, sequences, `assume`, `assert`, ordered
`match` commands, contracts, and an optional final `return`. An ordered `match`
is encoded as nested nondeterministic choices, so a guard is considered only
after all earlier guards were false, and execution falls through when no guard
is enabled.

The `scopes` module documents the shared lexical naming pass before IVL: local
declarations and for indices get distinct internal names, scope exit restores
name visibility, and the retained return is taken from the resolved body. Source
types and spans are preserved. This is separate from assignment substitution and
DSA; assignments still update the same resolved declaration.

Before method translation, return positions are checked syntactically. Only a
return at the end of the top-level method body is supported. Earlier returns,
including those inside matches, loops, and for bodies, receive source errors at
their own spans; the affected method is not translated or verified. Other
methods are still checked. This deliberately rejects unsupported early-return
control flow rather than silently verifying a different program, and does not
implement Extension Feature 10. Unreachable branches are checked as well.

Expression safety is generated before an expression is evaluated: division and
remainder by zero, and the instantiated preconditions of function calls. Short-
circuit positions carry a guard, so the check for `10 / y` under
`y != 0 ==> ...` is itself guarded rather than unprovable. For quantified
expressions the implementation conservatively requires the body to be
well-defined for every bound value. This is sound but may be incomplete for
existential formulas, which is permitted by the project requirements.

## Loops: Core Feature B and Extensions 1, 4, 8 and 11

The `loops` module documents all five together, because they share one encoding
boundary.

A loop cannot be executed, so it is replaced by checks about a single arbitrary
iteration: the invariant holds on entry, the variables the body can change are
havocked, and one body branch must re-establish the invariant before being cut
off with `assume false`. Variables the body never writes are not havocked, so
framing is implicit. Branch selection mirrors the `match` encoding, so ordered
guards and guard safety behave identically. Each invariant clause is asserted
separately, so a diagnostic names the clause that actually failed.

A `decreases` measure adds a lower bound and a strict decrease per branch. The
bound is required rather than decorative: `<` over the integers is not well
founded, so a decreasing measure alone proves nothing. The previous value is
captured by an ordinary IVL assignment, which weakest-precondition propagation
substitutes away before the obligation reaches SMT. Both evaluations of the
measure are checked for well-definedness, because a branch can make the measure
undefined while an opaque term still cancels in linear arithmetic.

A `for` over a constant range is unrolled rather than abstracted. Unrolling
proves programs the invariant encoding cannot, including the feature's own
example, which carries no invariant; both paths are therefore kept and
`for_to_ivl` dispatches on the shape of the range. Invariants are optional on
this path but still checked: before each iteration and once more after the last,
with the index at its exit value.

A variable range lowers to the loop encoding with a generated invariant,
`first <= i && (i <= limit || i == first)`, which holds for every `for` loop and
without which nothing about the index would survive the havoc. The disjunct
covers an empty range, where the body never runs. Range bounds are snapshotted,
so the range is evaluated once and the bound stays out of the havoc set.

Termination of a `for` needs no proof on either path, since the index increases
by one toward a fixed limit. A `decreases` clause is nevertheless checked rather
than ignored, since it is an expression the programmer wrote and every other
expression in the language is checked.

`break` and `continue` use explicit continuations. A sequence builds its
continuation first; an interruption discards the continuation it was handed, so
code after a `break` does not reach the IVL at all and no flag is tested at each
statement. Normal completion and `continue` re-establish the invariant, check
the variant, and end in `assume false`. `break` establishes the exit invariant
with `broke` true and leaves its path open, flowing into the code after the loop
with everything the body established. Each loop owns a private boolean for the
contextual `broke` expression, so nested loops resolve their own interruptions;
`for` encoders translate bodies without an enclosing context, so an interruption
there is reported rather than silently targeting an outer loop. Translation
still visits a discarded suffix, so an unsupported construct after a `break` is
reported even though its commands never reach the IVL.

The havoc set is computed by walking the body for every assignment target,
recursing into sequences, matches, nested loops, `for` loops, and method calls.
Missing any of those would retain a fact about a variable the body changed.

## Core Feature C: error reporting

Error reporting is a property of every other feature rather than a module. Two
facts keep it manageable.

Every diagnostic passes through `verify_obligations`, the only place in the
crate that calls `cx.error`. An obligation's span and message are fixed where it
is constructed and never rewritten, so reporting quality is decided at the
construction sites while the final rendering stays in one place.

`slang_ui::Context` offers `error`, `warning`, `info`, and `report`, each taking
exactly one span. There is no label API, so anything that would be a second
underline lives in the message instead. A loop diagnostic names the branch
number and its guard, distinguishes entry from preservation from break, and
names the individual invariant clause. A call-site precondition failure names
the instantiated precondition, because every precondition of a call shares the
span of the call. `cx.info` is deliberately not used for related locations,
since the test runner reads `reports()`, which contains every severity, and an
informational report would register as an expected error line.

`tests/core-c-*.slang` contains one example per diagnostic kind.

## Method calls: Extension Feature 2

The `methods` module documents the call encoding. A call is encoded from the
callee's contract alone: arguments are snapshotted, the instantiated
preconditions are asserted, the result is havocked, and the instantiated
postconditions are assumed. The body is never inspected.

Mutual and self recursion therefore need no special treatment. Every method is
verified against its own contract independently and a call consults only
contracts, so there is no circularity to break. This is the main difference from
user-defined functions, whose definitions are published as solver axioms and
require the ordering, termination gate, and atomic publication described below.

Arguments are snapshotted so that `x := m(x)` is encoded correctly: after the
result is havocked, the raw argument would otherwise name the new value rather
than the one passed in.

## Custom types: Extension Feature 5

The `domains` module documents Extension Feature 5. A domain becomes an
uninterpreted SMT sort, its functions uninterpreted SMT functions, and its
axioms file-wide assumptions. The `smtlib` API has no operation dedicated to
declaring a sort, so each domain receives a private zero-argument anchor whose
result type is the sort; its `@`-prefixed name cannot be written as a slang
identifier. Axiom well-definedness is proved before any axiom is assumed, which
prevents an axiom from justifying its own safety.

## User-defined functions: Extension Feature 6

The `functions` module documents the complete definition and call pipeline.
Function recursion uses call-local induction facts. Body safety and
recursive-call preconditions are proved first without the current candidate
contract. Termination is then checked. Only after those checks pass are guarded
facts collected at actual recursive calls and included inside the implementation
proof's formal-parameter quantifier. They are not separate global assumptions
and cannot justify the function's base case. A failed function still publishes
no logical facts.

The `functions::termination` module documents conservative termination inference
without changes to slang. It tries `p - k`, `k - p`, and `p - q`, where `p` and
`q` are distinct integer parameters and `k` is zero or an integer constant in
the requirements (including negative constants). A single measure must be
nonnegative under the preconditions and strictly decrease at every recursive
call under its path guards. All arguments are substituted together, so a
parameter used as a bound is not mistakenly treated as fixed. Quantified call
contexts retain their scopes and current entry parameters have separate internal
proof names. These queries use no candidate recursive postcondition.
Failed/unknown candidates are silent; if none works, one source error is
reported at the function name and no facts are published. This is an incomplete
search, not a claim that the rejected function necessarily diverges.

Before verifying any function, body-call cycles through distinct functions are
detected and rejected explicitly. Direct self-recursion uses the measure search;
acyclic functions need no measure. Mutual recursion, lexicographic measures, and
arbitrary ranking expressions remain unsupported. A future function `decreases`
field could let the programmer supply more general measures, but the provided
language is not modified here.

Without termination checking, recursion could circularly justify an inconsistent
contract or publish an inconsistent recursive equation, poisoning unrelated
solver queries. The termination gate prevents publication in those cases.
Abstract function contracts and domain axioms remain trusted; their consistency
is not checked. Limited unfolding is a separate solver-performance technique,
not a proof of source-function termination.

Regressions cover increasing/decreasing parameters, nonzero/negative limits,
parameter differences with both bounds changing, nondecreasing recursion,
missing lower bounds, incompatible measures across branches, contradictory
contracts/equations, and mutual cycles. Existing function examples remain in the
suite; the specification's increasing recursive call now fails at termination,
while a terminating recursive example separately tests an incorrect base case.

## The SMT boundary

The `smt_encoding` module is the shared Boolean-formula conversion boundary. It
recursively rewrites `exists vars :: G` as `!(forall vars :: !G)` before calling
the provided SMT conversion. This works around unimplemented `Exists` cases in
`smtlib-lowlevel`'s constant collection and sort stripping without modifying the
dependency. It applies to proof obligations, domain axioms, published function
contracts/definitions, and safety lemmas. Earlier well-definedness generation,
substitutions, and WP are unchanged; types, binders, references, and diagnostic
source spans are preserved.

Method parameters are made visible to SMT once per method using a tautological
declaration anchor. The dependency's constant collector does not visit the body
of a quantifier, so a parameter used only inside the `forall` introduced for
`havoc` would otherwise remain undeclared. The anchor does not constrain
parameter values.

## Internal names

Generated variables are prefixed `@pv_` and, where several may coexist, suffixed
with a source offset: `@pv_domain_`, `@pv_broke_`, `@pv_variant_`,
`@pv_for_first_`, `@pv_for_limit_`, `@pv_for_variant_`, `@pv_arg_`,
`@pv_result_`, `@pv_term_`. The `@` character cannot appear in a slang
identifier, so none of them can clash with program text. The offset keeps nested
constructs distinct: a shared variant snapshot would let an inner loop's
assignment substitute into an enclosing loop's pending obligation.

## Line endings

`.gitattributes` normalises the working tree to LF. The test runner computes
expected error lines from byte offsets and assumes single-byte newlines; with
CRLF line endings and a blank line before an `@CheckError` comment, the computed
line is one too early. Normalising fixes this on every platform without
modifying the provided runner.

## Tests

Unit tests for translation, scopes, loops, functions, termination,
well-definedness, and SMT encoding are grouped in `src/tests/`, where they can
access private implementation details. End-to-end verifier tests remain in the
top-level `tests/` directory. Small module-local unit tests, such as those for
substitution, stay next to their implementation.

The two layers answer different questions. The `.slang` files run the whole
pipeline and check the verdict. The unit tests call the translation and
weakest-precondition functions directly and inspect the generated intermediate
code, its source spans, and the resulting formulas, which is the only way to
check design fidelity: that the commands after a `break` are absent from the
IVL rather than merely made vacuous, that a guard generated outside a quantifier
stays outside it, and that an obligation's span really covers the source text it
claims.

### File-based test runner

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
Warning/`unknown` handling is unchanged by this fix and remains a separate
concern.

The runner regressions cover a verified program, an expected assertion failure,
an internal error with no reports, and an internal error after an expected
report.

