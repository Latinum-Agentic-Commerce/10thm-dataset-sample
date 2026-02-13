# Square Root of 2^n is Irrational for Odd n

## Task

Complete the proof that √(2^n) is irrational when n is odd.

## Theorem to Prove

Create a file `/app/Solution.lean` with the following content and complete the proof:

```lean
open Real

theorem sqrt_two_pow_odd_irrational {n : ℕ} (hn : Odd n) :
    Irrational (Real.sqrt ((2 : ℝ) ^ n)) := by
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
