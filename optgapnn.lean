omit [DecidableEq A] [Nonempty S] [Nonempty A] in
/-- **`optGap` is nonnegative under `hgap`, with no nonemptiness side condition.**

If some action differs from `a*(s)`, every term of the `iInf` is positive.  If
none does, the index type is empty and `optGap` is Mathlib's `iInf` junk value
`0` for the empty type over `ℝ`, which is also `≥ 0`.  Either way the bound
holds, so the caller never has to case on `|A|`. -/
theorem optGap_nonneg (M : FiniteMDP S A) (astar : S → A) (s : S)
    (hgap : ∀ s a, a ≠ astar s → Qstar M s a < Qstar M s (astar s)) :
    0 ≤ optGap M astar s := by
  classical
  by_cases hne : Nonempty {a : A // a ≠ astar s}
  · haveI := hne
    refine le_ciInf fun a => ?_
    have := hgap s a.1 a.2
    linarith
  · rw [not_nonempty_iff] at hne
    simp [optGap, ciInf_of_empty]

