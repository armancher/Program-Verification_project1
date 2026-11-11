# Core Feature C: error reporting

Status: implemented across the verification pipeline; illustrated by
`tests/core-c-*.slang` and the structural/termination regressions.

The shared pipeline is described in the crate documentation; this document
records what the verifier reports, where each diagnostic is created, and the
design decisions behind them.

## Scope

Core Feature C has two obligations: report the failure at the right source
position, and say why it failed. Both are properties of every other feature
rather than a feature of their own, so the work is distributed across the
modules that create obligations, and centralized at the single point where
solver results become diagnostics.

## Where diagnostics are produced

Diagnostics from proof obligations pass through one `match` in
`verify_obligations`:

```rust
match result {
    SatResult::Unsat   => proved.push(obligation),
    SatResult::Sat     => cx.error(obligation.span, obligation.message),
    SatResult::Unknown => cx.warning(obligation.span, /* ... */),
}
```

`obligation.span` and `obligation.message` are fixed where the obligation is
constructed and are never rewritten afterwards. Reporting quality is therefore
decided at construction sites; `verify_obligations` only chooses the severity.

Structural checks report directly through `cx.error`: unsupported return
positions, unsupported mutual function recursion, and failure to infer a
function termination measure do not pass through this dispatcher. Termination
candidate trials are silent; only failure of the whole search is reported.

## The diagnostics

| message | constructed in | span points at |
|---|---|---|
| the source `assert`'s own message | `cmd_to_ivlcmd`, `CmdKind::Assert` | the `assert` command |
| `Postcondition might not hold` | `method_obligations` | the `ensures` clause |
| `Invariant might not hold on entry` | `loops::invariant_asserts` | the invariant expression |
| ``Invariant might not be preserved (branch N: `guard`)`` | `loops::loop_cases_to_ivl` | the invariant expression |
| `Division by zero might occur` | `well_definedness::collect_checks` | the division expression |
| `Modulo by zero might occur` | `well_definedness::collect_checks` | the modulo expression |
| ``Precondition `P` might not hold`` | `well_definedness::collect_checks` | the call expression |
| `Function postcondition might not hold` | `functions::verify` | the `ensures` clause |
| `Early returns are not supported; ...` | method return-position validation | the unsupported `return` command |
| `Mutually recursive functions are not supported` | `functions::verify_all` | each function name in the cycle |
| `Cannot prove function termination ...` | `functions::termination::prove` | the function name |
| `<message>: the solver could not decide this` | `verify_obligations` | inherited from the obligation |

The last row is a warning rather than an error: an `unknown` result means the
solver did not decide the query, which is not evidence that the program is
wrong. Distinguishing the two matters because they call for opposite responses
from the programmer.

### Loop invariants

Loop diagnostics answer the two questions the assignment asks directly.

*Entry or iteration* is answered by checking the invariant before the havoc
and on normal/continue iteration completion, with different messages. Break
paths instead check exit invariants with a separate `on break` message.

*Which branch* is answered by numbering branches from 1 in source order and
naming the guard that selected the branch:

```
Invariant might not be preserved (branch 2: `step == 1`)
```

Invariants are asserted one clause at a time rather than as a single
conjunction, so a diagnostic names the clause that actually failed instead of
the whole invariant.

### Function preconditions

A call site may violate several preconditions, and all of them share the span
of the call expression. The message therefore carries the precondition itself,
already instantiated with the actual arguments:

```
Precondition `0 != 0` might not hold
```

Substituting before formatting makes the message describe this call rather than
the declaration, which is what the reader needs in order to see what is wrong.

## Design decisions

### No secondary source locations

`slang_ui::Context` exposes `error`, `warning`, `info` and `report`, and each
takes exactly one `Span`. There is no label or note API, so a diagnostic cannot
underline a second location. Everything that would have been a secondary label
is therefore part of the message — the branch guard being the clearest case.

### `info` is not used for related locations

Attaching a related location as a separate `cx.info` report was considered and
rejected. The `.slang` test harness reads `reports()`, which contains every
severity, and compares the resulting line numbers against `@CheckError`
annotations. An informational report at a related line would register as an
expected error there and break unrelated tests. `cx.pane` remains available for
supplementary output, because panes are a separate list from reports.

### Divisor text is not included in safety messages

The span already underlines the division expression, so the message stays
short. Preconditions include the instantiated formula because several
preconditions can fail at the same call span.

### Entry and preservation share a span

Both obligations point at the invariant expression. When a clause fails in both
ways the two diagnostics land on the same line and the harness reports it once.
This is intentional: the invariant is what the programmer must change in either
case, and the messages still distinguish the two failures.

### Line endings are normalized to LF

`.gitattributes` sets `* text=auto eol=lf`. The harness computes the expected
error line as

```rust
Position::from_byte_offset(&content, c.start() + 2).line + 2
```

where `c.start()` is the first whitespace byte before `//`. The `+ 2` assumes a
single-byte newline. With CRLF line endings and a blank line before an
`@CheckError` comment, those two bytes land on the blank line instead of the
comment line and the expected error is computed one line too early. Three tests
failed this way on a Windows checkout while passing elsewhere. Normalizing line
endings avoids this platform difference without changing the line-marker
convention. The shared result checker additionally rejects internal analysis
errors before comparing report lines.

## Examples

One file per diagnostic kind, each constructed so that exactly one diagnostic
fires — a file where two errors overlap illustrates neither.

| file | illustrates |
|---|---|
| `core-c-assertion-bad.slang` | a failing `assert` |
| `core-c-postcondition-bad.slang` | a postcondition not established by the body |
| `core-c-invariant-entry-bad.slang` | an invariant false on entry |
| `core-c-invariant-preservation-bad.slang` | an invariant not preserved by an iteration |
| `core-c-invariant-branch-bad.slang` | which branch breaks the invariant |
| `core-c-division-bad.slang` | division by zero |
| `core-c-modulo-bad.slang` | modulo by zero |
| `core-c-function-precondition-bad.slang` | a violated precondition at a call |
| `core-c-function-postcondition-bad.slang` | a function that does not satisfy its own contract |

The entry and preservation examples are deliberately asymmetric. In
`core-c-invariant-entry-bad.slang` the invariant `i >= 10` is false at `i := 0`
but is preserved by an increment, so only the entry obligation fails. In
`core-c-invariant-preservation-bad.slang` the invariant `i == 0` holds on entry
and breaks after one iteration, so only the preservation obligation fails.

## Known limitations

A derived failure is reported without reference to its cause. When a function
fails verification its facts are not published, so a later call site reports its
own unprovable assertion with no indication that the contract was unavailable —
visible in `function-postcondition-bad.slang`, where one broken function
produces two errors. Relating them would require either a secondary location,
which the reporting API does not offer, or a note in the call-site message,
which would mean threading function-verification results into method
verification.
