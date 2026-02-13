# Bent Functions Require Even Dimension

## Task

Complete the proof that classical bent functions can only exist in even dimensions.

## Theorem to Prove

Create a file `/app/Solution.lean` with the following content and complete the proof:

```lean
open scoped BigOperators

/-- The standard inner product on (ZMod 2)^n -/
def innerProduct {n : ℕ} (u v : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i, u i * v i

/-- The Walsh-Hadamard transform of a function F : (ZMod 2)^n → ℂ -/
noncomputable def walshHadamardTransform {n : ℕ}
    (F : (Fin n → ZMod 2) → ℂ) (u : Fin n → ZMod 2) : ℂ :=
  ∑ v : Fin n → ZMod 2, (-1 : ℂ) ^ (innerProduct u v).val * F v

/-- Classical bent function: Boolean function f : (ZMod 2)^n → ZMod 2 where
    |F̂(u)| is constant for all u -/
def IsBentFunction {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∃ c : ℝ, c > 0 ∧ ∀ u, ‖walshHadamardTransform (fun v => (-1 : ℂ) ^ (f v).val) u‖ = c

/-- Bent functions can only exist in even dimensions -/
theorem bent_requires_even {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (hf : IsBentFunction f) : Even n := by
  sorry
```

## Requirements

- Replace `sorry` with a valid proof
- The file must compile without errors
- You may use any Mathlib lemmas
- You may add any necessary imports
- You may define helper lemmas (e.g., orthogonality, Parseval's theorem, irrationality of √(2^n) for odd n)

## Forbidden

The following are **not allowed** and will result in a score of 0:

- `sorry`
- `axiom`
- `by True`
- `trivial`
- `native_decide`
