# Core Feature A: loop-free methods

Status: implementation in progress.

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
| Final `Return` | Safety checks followed by a no-op; its expression is retained at method level |

Unsupported AST variants must produce an explicit verifier error instead of
being silently ignored.

## Obligation propagation plan

The verification-condition generator propagates a list of obligations
backwards through IVL commands. The intended responsibilities are:

| IVL command | Effect on subsequent obligations |
| --- | --- |
| `Assert` | Add a new labelled obligation and use its condition to guard subsequent obligations. |
| `Assume` | Restrict each subsequent obligation to states satisfying the assumption. |
| `Assignment` | Replace occurrences of the assigned variable in subsequent formulas. |
| `Havoc` | Require subsequent formulas to hold for an arbitrary value of the variable. |
| `Seq` | Process the second command, then propagate its result through the first. |
| `NonDet` | Propagate the same continuation through every possible branch. |

This shared engine is intended to support both loop-free code and the IVL
encoding introduced for loops by Core Feature B.

Assertions are propagated as if each `assert F` were followed by `assume F`.
Thus, the assertion produces its own obligation `F`, while every downstream
obligation `G` becomes `F ==> G`. This preserves the overall safety condition
and prevents a failed assertion from causing cascading diagnostics for code
that would only execute after it succeeds.

Assignments use direct capture-avoiding substitution, as required for the core
feature. Only free occurrences of the assigned variable are replaced. Bound
variables are alpha-renamed to deterministic fresh names when substitution
would otherwise capture a free variable from the assigned expression. The DSA
transformation that avoids expression duplication belongs to Extension Feature
3 and is not part of this implementation.

## Method contracts

Method preconditions are assumptions at method entry. They are encoded into
each body or postcondition obligation rather than asserted globally in the
solver. Their well-definedness conditions are also available as assumptions
after being checked. For example, two preconditions transform an obligation
`G` into:

```text
D1 ==> (D2 ==> (R1 ==> (R2 ==> G)))
```

This is equivalent to `(D1 && D2 && R1 && R2) ==> G`.

The well-definedness of every precondition is checked independently before the
method assumptions. It is therefore not guarded by that precondition or by an
earlier precondition, but its formula can be used when proving all subsequent
body and postcondition obligations.

Each method postcondition should become its own labelled obligation so that a
failure can be associated with the corresponding `ensures` specification.

For a method returning a value, occurrences of `result` in postconditions must
refer to the expression returned by the final `return` command. Method
translation therefore produces an `EncodedMethod` containing both the IVL body
and an optional cloned return expression. The clone retains the expression's
source span.

The IVL translation of the final `return` contains the return expression's
safety checks followed by a no-op. During contract encoding, each postcondition
replaces `result` with the retained expression before weakest-precondition
propagation. Postcondition safety checks are computed before this substitution,
then receive the same substitution. This avoids rechecking the returned
expression, whose safety is already represented in the body.

All postcondition safety checks form independent exit obligations, followed by
all postcondition truth obligations. A postcondition truth obligation assumes
its own safety checks after they have been proved. It does not assume either
the truth or the safety checks of another `ensures`, so failures remain
independent. Each obligation is propagated backwards through the body and then
guarded by the method preconditions and their well-definedness conditions.

No synthetic result variable or dedicated IVL return command is needed while
Core Feature A permits returns only at the end. If early returns are later
supported, this representation must be reconsidered.

## Ordered matches

The assignment states that ordering matters for conditionals. Match cases must
therefore preserve source order, including when guards overlap. The first
enabled case is executed, and later guards are evaluated only if all preceding
guards were false.

If no guard is enabled, the `match` behaves as a no-op and execution continues
after it. This behavior is required by the `fib_iter` example in the project
README: its precondition makes both match guards false before execution
continues with the iterative implementation.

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

Remaining open questions:

- Which operators other than division and remainder are partial?
- Which final diagnostic wording should Core Feature C use for each category?

## Diagnostics boundary

Core Feature A preserves formulas, spans, and diagnostic messages. Core Feature
C owns the final diagnostic policy, including message wording and which source
range to highlight.

The shared solver boundary accepts a list of closed verification conditions.
Method preconditions have already been embedded as implications in the
relevant formulas. A satisfiable negated obligation produces an error; an
unsatisfiable negated obligation proves the property.

### SMT declarations for method parameters

The `smtlib` dependency normally declares constants that occur freely in a
submitted formula. Its current constant collector does not traverse the body
of a quantifier. Consequently, after `havoc y` produces
`forall y :: G(x, y)`, the bound variable `y` is declared by the quantifier but
the free method parameter `x` would not be declared for Z3.

At the start of each method solver scope, the verifier therefore asserts one
tautological declaration anchor containing all input parameters, for example:

```text
(x == x) && (z == z)
```

This causes the library to emit the required SMT constant declarations. The
anchor neither restricts parameter values nor becomes a proof obligation, and
it is asserted only once per method. The regression test
`havoc-free-parameter-bad.slang` covers a quantified obligation that still
contains a free method parameter.

## Testing plan

Tests will be added after each implementation increment. Every supported
construct should have:

- a program that verifies;
- a program that does not verify;
- a relevant edge case;
- a case combining it with previously implemented constructs.

The final Core Feature A examples must include at least two non-trivial
programs: one passing and one failing, as required by the assignment.

The integration examples `core-a-absolute-quotient-good.slang` and
`core-a-absolute-quotient-bad.slang` satisfy this requirement. Together they
exercise contracts, division safety, assignments, ordered matches, final
returns, and `result` substitution. The failing example permits `x == 0`, so
its strict positivity postcondition does not hold.

The two examples supplied in the project README are also preserved verbatim as
the end-to-end tests `core-a-readme-good.slang` and
`core-a-readme-bad.slang`. They act as acceptance tests in addition to the
project-specific integration examples above.

## Proposed implementation order

1. Confirm the shared obligation and source-location interfaces. (implemented)
2. Translate sequential commands from AST to IVL. (implemented)
3. Propagate obligations through `Assert`, `Assume`, and `Seq`. (implemented)
4. Translate declarations and assignments. (implemented)
5. Propagate obligations through `Assignment` and `Havoc`. (implemented)
6. Integrate `requires`, `ensures`, and the final `return`. (implemented)
7. Encode ordered `match` commands. (implemented)
8. Add expression-safety obligations. (implemented for division and modulo)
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
6. Preserve ordered-match fall-through when no case is enabled.

The final return expression is retained in `EncodedMethod` and is substituted
for `result` in postconditions. This is an internal Core Feature A
decision. Core Feature B only needs to propagate the post-obligation list it
receives.
