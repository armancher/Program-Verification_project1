# Slang verifier

A Rust verifier for the course's Slang language. It translates checked programs
to an intermediate verification language (IVL), generates source-labelled proof
obligations, and uses Z3 to check them.

## Requirements

- Rust and Cargo.
- Z3, available as `z3` on your `PATH`.

Run commands from the repository root. Cargo downloads the dependencies on the
first build.

## Run

Start the verification UI:

```sh
cargo run
```

Then open <http://localhost:3000/>. To check a file without the UI:

```sh
cargo run -- check tests/core-a-readme-good.slang
```

## Tests

```sh
cargo test
```

The `tests/` directory contains positive and negative integration examples.
Expected source errors are marked with `// @CheckError`; a passing negative
test means the expected diagnostic was produced, not that its program verified.
Core C instead uses examples illustrating different diagnostic kinds, as the
assignment requests. Structural unit tests are in `src/tests/`.

## Implemented features

| Feature | Description |
|---|---|
| Core A | Single loop-free method |
| Core B | Partial correctness of loops |
| Core C | Source locations and reasons for verification failures |
| Extension 1 | Bounded `for` loops |
| Extension 2 | Multiple and mutually recursive methods; partial correctness |
| Extension 4 | `for` loops with variable bounds |
| Extension 5 | Custom domain types, functions, and axioms |
| Extension 6 | User-defined functions with bodies and/or contracts |
| Extension 8 | Loop termination using `decreases` measures |
| Extension 11 | `break`, `continue`, and contextual `broke` in `loop` bodies |

## Documentation

- [Original assignment](docs/project-specification.md): the professor's project
  specification, preserved unchanged.
- [Implementation guide](docs/README.md): module index, documentation commands,
  and test-runner conventions.
- [Error reporting](docs/core-c.md): diagnostic locations, messages, and limits.
- Rustdoc: feature pipelines, retained lemmas, design choices, and supported
  subsets next to their implementation.

Generate and open Rustdoc, including private implementation modules:

```sh
cargo doc --no-deps --document-private-items --open
```

## Scope and limits

Method returns are supported only at the end of the top-level body. Break and
continue are supported in `loop`, not in `for` bodies. Function termination is
inferred using a finite search over integer differences; more complex measures
and mutual recursion between functions are rejected. Function facts are
published in source order, so some forward-reference proofs may fail.

Domain axioms and abstract function contracts are trusted assumptions; their
consistency is not checked. An SMT `unknown` is reported as a warning and is
not a verification proof or a confirmed counterexample. The current test
runner compares diagnostic lines across severities; see the implementation
guide for that limitation.
