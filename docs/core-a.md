# Core Feature A: loop-free methods

Status: design proposal, not yet fully implemented.

This document describes the intended implementation of Core Feature A. It is
also a proposal for the interfaces shared with Core Features B and C. Shared
decisions should be reviewed by both contributors before implementation.

## Scope

Core Feature A verifies a slang program consisting of one method whose body:

- contains no `loop` or `for` commands;
- contains no method calls;
- uses no user-defined functions;
- has its `return`, when present, at the end of the method body.

The feature includes:

- local variable declarations, with or without initialization;
- assignments;
- sequential composition;
- `assume` and `assert` commands;
- ordered `match` commands;
- `requires` and `ensures` specifications;
- a final `return` command;
- safety conditions for partial expressions, such as division by zero.

The following are outside the scope of Core Feature A:

- loops, invariants, `break`, and `continue`;
- method calls and recursion;
- user-defined functions and domains;
- global variables, `modifies`, and `old` expressions;
- early returns.

## Verification pipeline

The proposed pipeline is:

```text
slang source
    -> parsed and type-checked slang AST
    -> intermediate verification language (IVL)
    -> source-labelled obligations
    -> SMT formulas
    -> solver result and diagnostics
```

Parsing, type checking, SMT expression conversion, and the user interface are
provided by the `slang` and `slang-ui` crates.

## Shared data structures

### IVL commands

The IVL currently contains the following commands:

| IVL command | Intended meaning |
| --- | --- |
| `Assignment` | Assign an expression to a variable. |
| `Havoc` | Give a variable an arbitrary value of its type. |
| `Assume` | Restrict execution to states satisfying a condition. |
| `Assert` | Introduce a property that must be proved. |
| `Seq` | Execute two commands in sequence. |
| `NonDet` | Represent a choice between two possible executions. |

Core Feature B should be able to encode loops using the same IVL operations,
without introducing a second weakest-precondition engine.

### Obligations

An obligation contains:

```text
formula  logical property to prove
span     source construct that generated the property
message  diagnostic to report if the property cannot be proved
```

The verifier works with a list of obligations rather than one tuple containing
one formula, one span, and one message. This permits assertions,
postconditions, expression-safety checks, and loop invariants to retain distinct
source locations and diagnostics.

Obligations remain slang AST expressions until the analysis phase converts
them to SMT. This avoids coupling the verification-condition generator to SMT
storage lifetimes.

## Source locations

Source locations must be preserved during translation:

```text
Cmd.span -> IVLCmd.span -> Obligation.span
```

An obligation can retain two useful locations:

- `obligation.span` identifies the source construct that generated it;
- `obligation.formula.span` identifies the formula contained in it.

Core Feature A is responsible for preserving these locations. Core Feature C
may later choose which location to display for each diagnostic category.

IVL constructors currently use `Span::default()`. The AST-to-IVL translation
must therefore attach the original command span explicitly.

## AST-to-IVL translation plan

The intended mapping is:

| Slang AST command | Proposed IVL representation |
| --- | --- |
| `Assert` | `Assert` |
| `Assume` | `Assume` |
| `Assignment` | `Assignment` |
| Initialized `VarDefinition` | Assignment-like initialization |
| Uninitialized `VarDefinition` | `Havoc` |
| `Seq` | Recursive `Seq` translation |
| `Match` | Ordered guarded branches combined with `NonDet` |
| Final `Return` | Handled together with method postconditions |

Unsupported AST variants must produce an explicit verifier error instead of
being silently ignored.

## Obligation propagation plan

The verification-condition generator propagates a list of obligations
backwards through IVL commands. The intended responsibilities are:

| IVL command | Effect on subsequent obligations |
| --- | --- |
| `Assert` | Add a new labelled obligation. |
| `Assume` | Restrict each subsequent obligation to states satisfying the assumption. |
| `Assignment` | Replace occurrences of the assigned variable in subsequent formulas. |
| `Havoc` | Require subsequent formulas to hold for an arbitrary value of the variable. |
| `Seq` | Process the second command, then propagate its result through the first. |
| `NonDet` | Propagate the same continuation through every possible branch. |

This shared engine is intended to support both loop-free code and the IVL
encoding introduced for loops by Core Feature B.

## Method contracts

Method preconditions are assumptions at method entry. They are added to the
solver context and are not properties that the method itself must prove.

Each method postcondition should become its own labelled obligation so that a
failure can be associated with the corresponding `ensures` specification.

For a method returning a value, occurrences of `result` in postconditions must
refer to the expression returned by the final `return` command. The exact
handling of the final `return` should be agreed before implementation; the
current IVL has no dedicated return command because Core Feature A permits
returns only at the end.

## Ordered matches

The assignment states that ordering matters for conditionals. Match cases must
therefore preserve source order, including when guards overlap.

The provisional project decision is that a `match` with no enabled guard makes
the current execution path unreachable. This is consistent with encoding the
missing branch as `assume false`, but it must be confirmed from the course
semantics or with the instructors before implementation. It is distinct from a
loop with no enabled guard, which terminates and continues after the loop.

## Expression safety

Assertions and postconditions are not the only possible sources of failure.
The verifier must identify the partial expression operations defined by slang.
At minimum, the treatment of division and remainder by zero must be confirmed.

Safety checks should be represented as labelled obligations so they retain the
location of the expression that generated them.

For quantified expressions, the encoding conservatively requires the body to
be well-defined for every value of the bound variables. Consequently, both
`forall x :: G` and `exists x :: G` generate the safety condition
`forall x :: def(G)`. This may reject some safe existential formulas, but it
preserves soundness; completeness is not required for this project.

Open questions:

- Which operators other than division and remainder are partial?
- Are safety checks required in `requires`, or are preconditions assumed to be
  well-defined at method entry?
- Which span and diagnostic message should be used for each partial operation?

## Diagnostics boundary

Core Feature A preserves formulas, spans, and diagnostic messages. Core Feature
C owns the final diagnostic policy, including message wording and which source
range to highlight.

The shared solver boundary accepts a list of obligations and checks each one in
the method's precondition context. A satisfiable negated obligation produces an
error; an unsatisfiable negated obligation proves the property.

## Testing plan

Tests will be added after each implementation increment. Every supported
construct should have:

- a program that verifies;
- a program that does not verify;
- a relevant edge case;
- a case combining it with previously implemented constructs.

The final Core Feature A examples must include at least two non-trivial
programs: one passing and one failing, as required by the assignment.

## Proposed implementation order

1. Confirm the shared obligation and source-location interfaces.
2. Translate sequential commands from AST to IVL.
3. Propagate obligations through `Assert`, `Assume`, and `Seq`.
4. Translate declarations and assignments.
5. Propagate obligations through `Assignment` and `Havoc`.
6. Integrate `requires`, `ensures`, and the final `return`.
7. Encode ordered `match` commands.
8. Add expression-safety obligations.
9. Complete integration with Core Feature C diagnostics.
10. Add combined feature tests and documentation examples.

## Decisions to review together

The following decisions affect more than Core Feature A and should be reviewed
before implementation continues:

1. Use `Vec<Obligation>` as the shared interface to the solver.
2. Preserve AST command spans in the corresponding IVL commands.
3. Keep obligation formulas as slang `Expr` values until SMT conversion.
4. Use the same IVL and obligation-propagation engine for Core Features A and B.
5. Represent every postcondition and safety condition as a separately labelled
   obligation.
6. Confirm the provisional semantics of a `match` with no enabled case.

The exact connection between the final return expression and postconditions is
an internal Core Feature A decision. Core Feature B only needs to propagate the
post-obligation list it receives.
