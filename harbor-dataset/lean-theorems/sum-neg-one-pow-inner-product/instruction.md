# Character Orthogonality over (ZMod 2)^n

## Task

Complete the proof of the fundamental orthogonality lemma for Walsh functions.

## Theorem to Prove

Create a file `/app/Solution.lean` with the following content and complete the proof:

```lean
open scoped BigOperators

/-- The standard inner product on (ZMod 2)^n -/
def innerProduct {n : ℕ} (u v : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i, u i * v i

/-- Character orthogonality: sum of (-1)^(u·v) over all u equals 2^n if v=0, else 0 -/
theorem sum_neg_one_pow_inner_product {n : ℕ} (v : Fin n → ZMod 2) :
    ∑ u : Fin n → ZMod 2, ((-1 : ℂ) ^ (innerProduct u v).val) =
      if v = 0 then (2 : ℂ) ^ n else 0 := by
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
