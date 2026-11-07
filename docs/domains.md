# Extension Feature 5: custom type definitions

Status: domain sorts, uninterpreted domain functions, axioms, and axiom
well-definedness are implemented on the `domain` branch.

## Encoding

Every slang domain becomes an uninterpreted SMT sort. Each domain function is
declared as an uninterpreted SMT function with the argument and result sorts
already resolved by slang's type checker.

The `smtlib` API declares custom sorts while declaring constants or functions,
but does not expose its tracked sort-declaration operation directly. The
verifier therefore declares one private zero-argument anchor per domain. Its
name starts with `@`, which is not a valid slang identifier. The anchor forces
the sort declaration without imposing a logical constraint and also covers
empty domains and sorts used only under quantifiers.

Domain declarations and axioms live in the file-wide solver scope because
slang domains are file-level declarations. Method parameters and local
variables remain confined to method verification.

## Axiom pipeline

The solver processes domains in this order:

```text
declare all domain sorts and functions
generate well-definedness obligations for all axioms
prove those obligations without assuming any domain axiom
retain only proved well-definedness formulas as global lemmas
assert every original domain axiom
verify each method in its own scope
```

Axioms are trusted assumptions rather than properties to prove. Their
well-definedness is nevertheless checked with the same recursive traversal
used for program expressions and contracts. An axiom is asserted even when a
safety check fails, so the original diagnostic is reported without causing
additional errors merely because the axiom is missing. Failed and unknown
safety checks are never retained as lemmas.

The verifier deliberately does not check whether the complete axiom set is
consistent.

## Shared solver interface

`encode_obligations` converts labelled slang formulas to SMT before entering a
solver scope. `verify_obligations` independently checks their negations,
reports failures and unknown results, and returns the source obligations whose
negations were unsatisfiable. Method verification ignores this return value;
domain verification uses it to retain proved well-definedness lemmas.

Core Feature B only needs to generate ordinary `Obligation` values. Core
Feature C should centralize changes to solver-result diagnostics in
`verify_obligations`.

## Well-definedness API

The shared traversal now exposes names that describe its two consumers:

- `well_definedness::assertion_commands` creates IVL assertions inserted
  before executable expressions;
- `well_definedness::proof_obligations` creates labelled obligations for
  specifications and axioms.

Both functions use the same internal recursive collection algorithm.

## Tests

- `domain-symbols-good.slang` exercises a custom sort and uninterpreted
  function without axioms;
- `domain-quantified-sort-good.slang` covers a sort used only by a quantified
  axiom and therefore exercises the private declaration anchor;
- `domain-readme-good.slang` verifies the `Pair` behavior established by its
  axioms;
- `domain-readme-bad.slang` rejects a property not implied by those axioms;
- `domain-axiom-well-definedness-bad.slang` rejects an unsafe quantified
  axiom.
