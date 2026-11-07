# Shared interface handoff for Core Feature B

Status: coordination note for design work. The Core Feature A foundation and
the shared verification-condition engine are implemented; loop support remains
to be added by Core Feature B.

This document contains only the information needed to start designing Core
Feature B and the decisions that affect both contributors. Decisions local to
the loop implementation should be documented separately in `core-b.md` by the
Core Feature B owner.

## Current implementation status

The shared loop-free translation and obligation-propagation foundation is now
implemented.

Currently implemented:

- parsing and type checking through the provided `slang` library;
- translation of Core A declarations, assignments, assumptions, assertions,
  sequences, ordered matches, and final returns into IVL;
- expression-safety assertions for division and modulo;
- ordered-match fall-through and first-enabled-case semantics;
- labelled-obligation propagation through every existing IVL command;
- capture-avoiding assignment substitution and universal havoc propagation;
- method-contract obligations, including precondition implications,
  reusable well-definedness assumptions, independent postcondition checks, and
  capture-avoiding `result` substitution;
- independent solver checks and source-labelled diagnostics;
- preservation of source spans through translation and propagation.

Not yet implemented:

- loop translation and invariant checking.

Core Feature B can now reuse the shared translation for loop bodies and the
existing propagation rules for `Assert`, `Assume`, `Assignment`, `Havoc`,
`Seq`, and `NonDet`.

## Existing IVL

`IVLCmdKind` currently contains:

```text
Assignment { name, expr }
Havoc      { name, ty }
Assume     { condition }
Assert     { condition, message }
Seq        (first, second)
NonDet     (left, right)
```

The intended shared design is to encode both loop-free commands and loops using
this IVL. For partial correctness, the existing operations are expected to be
enough: assertions express invariant checks, havoc forgets modified values,
assumptions establish symbolic states and branch guards, sequences compose
steps, and nondeterministic choice represents alternative executions.

The IVL is not fixed by the assignment. It may be extended if the loop design
reveals a genuine missing abstraction. Any change to `IVLCmdKind` is a shared
decision because it also requires constructors, obligation-propagation rules,
formatting, documentation, and tests.

## Shared obligation interface

The shared source-labelled property type is:

```text
Obligation
    formula: slang Expr
    span:    source location of the originating construct
    message: diagnostic for a failed proof
```

The verifier passes `Vec<Obligation>` through the verification-condition
generator and checks each resulting obligation independently. Method
preconditions are already embedded as implications in the relevant formulas.

Formulas remain slang `Expr` values until the analysis phase converts them to
SMT. Loop obligations should use the same representation rather than invoking
the solver directly from the loop translation.

The analysis phase now converts formulas with `encode_obligations` and checks
them through the shared `verify_obligations` helper. The helper returns the
obligations proved valid; method verification intentionally ignores that
return value, while domain verification retains proved axiom-safety lemmas.
This does not change the interface required by Core Feature B: loop encoding
still only produces `Vec<Obligation>`. Core Feature C should make shared
solver-result diagnostic changes inside `verify_obligations`.

The intended shared contract is that an IVL command transforms the list of
properties that must hold after it into the list that must hold before it. Core
Feature B should therefore accept and propagate an arbitrary continuation list;
it does not need to know how Core Feature A constructs `ensures` obligations.
Core Feature A retains the final return expression as method-level metadata and
substitutes it for `result` in postconditions before propagation. The
shared IVL therefore needs no dedicated return command or synthetic result
variable.

## Source locations and diagnostics

The agreed source-location flow is:

```text
slang AST span -> IVLCmd span -> Obligation span
```

The formula stored in an obligation also retains its own expression span. Core
Features A and B preserve these locations; Core Feature C will later decide the
final diagnostic wording and highlighted range.

Loop-specific obligations should retain enough origin information to
distinguish at least invariant initialization and invariant preservation. The
exact messages and presentation policy belong to Core Feature C, while the
loop implementation is responsible for preserving the relevant invariant and
branch locations.

## Relevant slang AST shape

A loop is represented by:

```text
CmdKind::Loop
    invariants: Vec<Expr>
    variant:    Option<Expr>
    body:       Cases
```

Each element of `Cases.cases` contains:

```text
Case
    condition: Expr
    cmd:       Cmd
```

Core Feature B requires partial correctness only, so the `variant` field is not
part of the required termination proof. The slang library also provides
`Cmd::assigned_vars()`, which may be useful when identifying variables modified
by a loop; its behavior and duplicate handling should be reviewed before it is
used as the final implementation.

## Interaction with Core Feature A

Core Feature A is expected to provide the common translation and obligation
propagation for loop-free commands, including commands that occur inside a loop
body. Core Feature B should provide the loop-specific lowering and invariant
obligations, then reuse the common engine for branch bodies.

The intended boundary is:

```text
Core A / shared engine
    basic command translation
    Assignment, Havoc, Assume, Assert, Seq, and NonDet propagation
    arbitrary downstream obligation lists

Core B
    loop AST handling
    invariant-specific proof obligations
    modified-variable handling for loops
    loop-specific source locations
```

The implementation functions are currently private and remain in `lib.rs`.
Before Core Feature B code is integrated, both contributors must agree whether
to expose them as crate-visible functions or move translation and obligation
generation into dedicated modules.

## Match and loop cases

An ordered `match` executes its first enabled case. If no case is enabled, it
behaves as a no-op and execution continues after the match. This fall-through
behavior is required by the `fib_iter` example in the project README.

A loop with no enabled case also continues after the loop, but loop branch
selection and invariant handling remain Core Feature B concerns. Although both
constructs use the same `Cases` AST type, their complete encodings should not
be assumed to be identical.

## Documentation expectations

The planned documentation structure is:

```text
docs/architecture.md  shared pipeline, module boundaries, IVL, obligations
docs/core-a.md        loop-free semantics and implementation decisions
docs/core-b.md        loop encoding and invariant reasoning
```

Rust modules, types, and functions should use `//!` and `///` rustdoc comments.
Generated HTML documentation is built with:

```text
cargo doc --no-deps --document-private-items
```

The Core Feature B owner should create `docs/core-b.md` while designing the
feature. It should document the selected loop encoding, proof obligations,
modified-variable analysis, source-span policy, limitations, and passing and
failing examples. It should not duplicate the common architecture document.

## Decisions requiring both contributors

The following choices affect the shared engine and should be agreed together:

1. Whether the existing IVL operations are sufficient or `IVLCmdKind` needs a
   new shared variant.
2. The final interface and module location for AST-to-IVL translation and
   obligation propagation, so loop bodies can reuse them.
3. The contract for propagating `Vec<Obligation>` through shared IVL commands.
4. How AST command, branch, and invariant spans are preserved when a source
   construct expands into multiple IVL commands.
5. Whether `Cmd::assigned_vars()` is sufficient as the shared modified-variable
   analysis, including deduplication and variable types.
6. Preservation of ordered-match fall-through when no case is enabled.
7. Which part of the common expression-safety traversal is reused for loop
   guards, invariants, and loop bodies.

The exact encoding of partial correctness, internal helper functions, and the
Core Feature B test cases are local Core Feature B decisions and are
intentionally not prescribed here.
