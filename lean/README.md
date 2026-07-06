# Lean formalization

Lean 4 / Mathlib formalization of *A normal number whose decimal prefixes are all
composite*. See the [repository README](../README.md) for the full description,
the theorem statement, the module map, and the mathematical background.

The main theorem is `exists_normal_with_no_prime_prefix` in
`NormalCompositePrefixes/Main.lean`. To verify:

```
lake exe cache get
lake build
```

The proof uses no `sorry` and no axioms beyond Lean's standard `propext`,
`Classical.choice`, `Quot.sound`:

```
#print axioms NormalCompositePrefixes.exists_normal_with_no_prime_prefix
```
