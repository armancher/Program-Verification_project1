# Implementation documentation

This directory documents the design and implementation of the slang verifier.

- [Core Feature A](core-a.md): proposed semantics and implementation plan for
  loop-free methods.
- [Core Feature B handoff](core-b-handoff.md): current shared interfaces and
  coordination notes for starting the loop implementation.
- `architecture.md`: shared architecture documentation, to be added once the
  common design has been reviewed by both contributors.

The generated rustdoc documentation complements these files by documenting
individual Rust modules, types, and functions. Generate it with:

```text
cargo doc --no-deps --document-private-items
```
