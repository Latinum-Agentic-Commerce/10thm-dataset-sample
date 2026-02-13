# Fourier Matrix is Butson-Hadamard

## Task

Prove that the Fourier matrix of order n is a Butson-Hadamard matrix BH(n,n).

## Theorem to Prove

Create a file `/app/Solution.lean` with the following content and complete the proof:

```lean
open scoped BigOperators Matrix ComplexConjugate

/-- Primitive n-th root of unity -/
noncomputable def ζ_ (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

/-- The set of n-th roots of unity -/
def rootsOfUnitySet (n : ℕ) : Set ℂ := {z | z ^ n = 1}

/-- The Fourier matrix F_n has entries F_{i,j} = ζ_n^{ij} -/
noncomputable def fourierMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (ζ_ n) ^ (i.val * j.val)

/-- A matrix is Butson-Hadamard BH(n,h) if all entries are h-th roots of unity
    and M * M^H = n * I -/
structure BH (n h : ℕ) where
  entries_roots : ∀ i j, (fourierMatrix n) i j ∈ rootsOfUnitySet h
  orthogonality : (fourierMatrix n) * (fourierMatrix n)ᴴ = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)

/-- The Fourier matrix F_n is a Butson-Hadamard matrix BH(n,n) -/
theorem fourierMatrix_is_butson (n : ℕ) [NeZero n] :
    fourierMatrix n ∈ BH n n := by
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
