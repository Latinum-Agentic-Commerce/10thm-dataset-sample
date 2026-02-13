# Vanishing Sums of Roots of Unity

## Task

Complete the proof of the following theorem in Lean 4. The theorem statement is provided - you must fill in the proof.

## Theorem to Prove

Create a file `/app/Solution.lean` with the following content and complete the proof:

```lean
namespace IsPrimitiveRoot

variable {K : Type*} [Field K] [CharZero K]
variable {p : ℕ} [Fact (Nat.Prime p)] {ζ : K}

/-- For a prime `p` and a primitive `p`-th root `ζ` in a characteristic zero field,
a ℚ-linear combination `∑ αᵢ ζ^i` vanishes if and only if all coefficients `αᵢ` are equal. -/
theorem sum_eq_zero_iff_eq_coeff (hζ : IsPrimitiveRoot ζ p) (α : Fin p → ℚ) :
    ∑ i : Fin p, (α i : K) * ζ ^ i.val = 0 ↔ ∀ i j : Fin p, α i = α j := by
  sorry

end IsPrimitiveRoot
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
