# Implementation documentation

Rustdoc is the canonical implementation documentation for this verifier. Each
feature has a module-level overview explaining its complete encoding, while
types and functions document their local responsibilities next to the code.

The crate-level documentation in `src/lib.rs` describes Core Feature A and the
shared verification pipeline. The `domains` module documents Extension Feature
5. Other feature modules should follow the same structure instead of creating
separate, duplicated design documents.

Generate the complete documentation, including private implementation modules,
with:

```text
cargo doc --no-deps --document-private-items
```
