# Implementation documentation

Rustdoc is the canonical implementation documentation for this verifier. Each
feature has a module-level overview explaining its complete encoding, while
types and functions document their local responsibilities next to the code.

The crate-level documentation in `src/lib.rs` describes Core Feature A and the
shared verification pipeline. The `domains` module documents Extension Feature
5, the `functions` module documents Extension Feature 6, and `loops` describes
Extension Feature 11 (break, continue, and contextual `broke`). Other feature
modules should follow the same structure instead of creating
separate, duplicated design documents.

Generate the complete documentation, including private implementation modules,
with:

```text
cargo doc --no-deps --document-private-items
```

Unit tests for translation and loop encoding are grouped in `src/tests/`,
where they can access private implementation details. End-to-end verifier
tests remain in the top-level `tests/` directory. Small module-local unit
tests, such as those for substitution, stay next to their implementation.
