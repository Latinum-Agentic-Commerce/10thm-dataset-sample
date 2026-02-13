# Wiener-Khinchin Theorem (Fourier-Autocorrelation Identity)

## Task

Complete the proof of the Wiener-Khinchin theorem connecting autocorrelation and Fourier transform for functions on finite abelian groups. This expresses the row-vector multiplication as `transpose D^m` acting on a column vector.

## Theorem to Prove

Create a file `/app/Solution.lean` with the following content and complete the proof:

```lean
open scoped BigOperators Matrix

variable {m q h : ℕ} [NeZero q] [NeZero h]

/-- The primitive k-th root of unity ζₖ = exp(2πi/k) -/
noncomputable def primitiveRoot (k : ℕ) [NeZero k] : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / k)

notation "ζ_" k => primitiveRoot k

/-- The standard inner product on (ZMod q)^m -/
def innerProduct {m : ℕ} (q : ℕ) [NeZero q] (u v : Fin m → ZMod q) : ZMod q :=
  ∑ i, u i * v i

/-- Character sum: ∑_{x ∈ (ZMod q)^m} ζₕ^{f(x)} ζ_q^{-w·x} -/
noncomputable def characterSum {m : ℕ} (q h : ℕ) [NeZero q] [NeZero h]
    (f : (Fin m → ZMod q) → ZMod h) (w : Fin m → ZMod q) : ℂ :=
  ∑ x : Fin m → ZMod q,
    (ζ_ h) ^ (f x).val * (ζ_ q) ^ (q - (innerProduct q w x).val)

/-- Periodic autocorrelation of φ : (ZMod q)^m → ZMod h at shift w -/
noncomputable def autocorrelation {m : ℕ} (q h : ℕ) [NeZero q] [NeZero h]
    (φ : (Fin m → ZMod q) → ZMod h) (w : Fin m → ZMod q) : ℂ :=
  ∑ g : Fin m → ZMod q, (ζ_ h) ^ ((φ g).val + h - (φ (g + w)).val)

/-- The matrix D^m: the m-fold Kronecker power of the q×q Fourier matrix.
    (D^m)_{α,β} = ζ_q^{α·β} -/
noncomputable def Dm {m : ℕ} (q : ℕ) [NeZero q] :
    Matrix (Fin m → ZMod q) (Fin m → ZMod q) ℂ :=
  Matrix.of fun α β => (ζ_ q) ^ (innerProduct q α β).val

/-- Lemma 2 (Wiener-Khinchin): (AC_φ(α))_α · D^m = (|∑_x ζ_h^{φ(x)} ζ_q^{-β·x}|²)_β -/
theorem Lemma2 {m q h : ℕ} [NeZero q] [NeZero h]
    (φ : (Fin m → ZMod q) → ZMod h) :
    Matrix.mulVec (Matrix.transpose (Dm (m := m) q))
        (fun α : Fin m → ZMod q => autocorrelation q h φ α) =
      (fun β : Fin m → ZMod q => ((‖characterSum q h φ β‖ ^ 2 : ℝ) : ℂ)) := by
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
