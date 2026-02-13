# Pythagorean Theorem (Smoke Test)

## Task

Complete the proof of the Pythagorean theorem in Lean 4.

## Theorem to Prove

Create a file `/app/Solution.lean` with the following content and complete the proof:

```lean
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Pythagorean theorem: for orthogonal vectors, ‖x + y‖² = ‖x‖² + ‖y‖² -/
theorem pythagorean (x y : V) (h : ⟪x, y⟫_ℝ = 0) :
    ‖x + y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  sorry

end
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
