# Shared interface handoff for Core Feature B

Status: coordination note for design work. Core Feature A and the shared
verification-condition engine are not yet implemented.

This document contains only the information needed to start designing Core
Feature B and the decisions that affect both contributors. Decisions local to
the loop implementation should be documented separately in `core-b.md` by the
Core Feature B owner.

## Current implementation status

The repository is still close to the original template.

Currently implemented:

- parsing and type checking through the provided `slang` library;
- translation of one slang `assert` into IVL;
- generation of one labelled obligation for that assertion;
- conversion of a list of obligations to SMT;
- independent solver checks and source-labelled diagnostics;
- preservation of the source command span for the translated assertion.

Not yet implemented:

- sequential command translation;
- weakest-precondition propagation through sequences;
- assignments and local variable declarations;
- `assume` and `havoc` propagation;
- `NonDet` propagation;
- method postconditions and final returns;
- ordered `match` translation;
- expression-safety obligations;
- loop translation and invariant checking.

Core Feature B design can begin now, but implementation against the shared
engine may need to wait for the relevant base cases or be developed on an
agreed interface.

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
generator and checks each resulting obligation independently in the method's
precondition context.

Formulas remain slang `Expr` values until the analysis phase converts them to
SMT. Loop obligations should use the same representation rather than invoking
the solver directly from the loop translation.

The intended shared contract is that an IVL command transforms the list of
properties that must hold after it into the list that must hold before it. Core
Feature B should therefore accept and propagate an arbitrary continuation list;
it does not need to know how Core Feature A constructs `ensures` obligations or
connects a final return expression to them.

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

## Match and loop exit are different

The provisional Core Feature A decision is:

- a `match` with no enabled case makes that execution path unreachable;
- a `loop` with no enabled case terminates normally and execution continues
  after the loop.

The `match` decision must still be confirmed from the course semantics or with
the instructors. The distinction matters because both constructs use the same
`Cases` AST type but do not necessarily have the same no-enabled-guard behavior.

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
6. Confirmation of the provisional no-enabled-case semantics for `match`, while
   keeping it distinct from normal loop exit.
7. Which part of the common expression-safety traversal is reused for loop
   guards, invariants, and loop bodies.

The exact encoding of partial correctness, internal helper functions, and the
Core Feature B test cases are local Core Feature B decisions and are
intentionally not prescribed here.

