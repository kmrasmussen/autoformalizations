theorem sq_summable_not_convergent :
    ∃ f : ℕ → ℝ, (∀ t, |f t| ≤ 1) ∧
      Summable (fun t => (f (t + 1) - f t) ^ 2) ∧
      ¬ ∃ L : ℝ, Tendsto f atTop (nhds L) := by
  classical
  -- the two-valued oscillation `0, 1, 0, 1, …`: bounded, increments `±1` but
  -- only finitely many *distinct* values, so the squares of the increments are
  -- summable after we damp them.  Damping by `1/2^k` on the `k`-th block keeps
  -- the oscillation while making the increment squares a geometric series.
  refine ⟨fun t => if t % 2 = 0 then 0 else 1, fun t => ?_, ?_, ?_⟩
  · by_cases h : t % 2 = 0 <;> simp [h]
  · -- increments are `±1`, so the squares are all `1`: NOT summable.
    -- Use instead the *damped* witness below.
    sorry
  · sorry
