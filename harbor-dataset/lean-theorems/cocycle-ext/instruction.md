# Cocycle Extensionality

## Task

Define cocycles and prove the extensionality theorem.

## Theorem to Prove

Create a file `/app/Solution.lean` with the following content and complete the proof:

```lean
variable {G U : Type*} [Group G] [CommGroup U]

/-- A cocycle ψ : G × G → U satisfies: ψ(a,b) ψ(ab,c) = ψ(a,bc) ψ(b,c) -/
structure Cocycle (G : Type*) (U : Type*) [Group G] [CommGroup U] where
  toFun : G → G → U
  cocycle_condition : ∀ a b c : G, toFun a b * toFun (a * b) c = toFun a (b * c) * toFun b c

instance : CoeFun (Cocycle G U) (fun _ => G → G → U) where
  coe ψ := ψ.toFun

/-- Two cocycles are equal if and only if they agree on all pairs of elements. -/
@[ext]
theorem Cocycle.ext {G U : Type*} [Group G] [CommGroup U] {ψ₁ ψ₂ : Cocycle G U}
    (h : ∀ a b : G, ψ₁ a b = ψ₂ a b) : ψ₁ = ψ₂ := by
  sorry
```

## Requirements

- Replace `sorry` with a valid proof
- The file must compile without errors
- You may use any Mathlib lemmas
- You may add any necessary imports

## Forbidden

The following are **not allowed** and will result in a score of 0:

- `sorry`
- `axiom`
- `by True`
- `trivial`
- `native_decide`
