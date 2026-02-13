# Butson Matrix Invariance under Reindexing

## Task

Complete the proof that Butson matrices are invariant under bijective reindexing.

## Theorem to Prove

Create a file `/app/Solution.lean` with the following content and complete the proofs:

```lean
open Matrix

/-- The set of k-th roots of unity as matrix entries -/
def rootsOfUnitySet (k : ℕ) : Set ℂ :=
  {z : ℂ | z ^ k = 1}

/-- A matrix M ∈ M_n(⟨ζ_k⟩) is a Butson matrix if M M* = n I_n -/
def IsButsonMatrix (n k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i j, M i j ∈ rootsOfUnitySet k) ∧
  M * Mᴴ = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)

/-- Butson matrices are preserved under bijective reindexing. -/
theorem submatrix_bijective {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (e : Fin n → Fin n) (he : Function.Bijective e) :
    IsButsonMatrix n k M → IsButsonMatrix n k (M.submatrix e e) := by
  sorry

/-- Butson matrix property is equivalent for a matrix and its bijective reindexing. -/
theorem submatrix_bijective_iff {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (e : Fin n → Fin n) (he : Function.Bijective e) :
    IsButsonMatrix n k (M.submatrix e e) ↔ IsButsonMatrix n k M := by
  sorry
```

## Requirements

- Replace `sorry` with valid proofs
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
