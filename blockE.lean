
section AccuracyForcesMass

/-- **The `Q`-separation turns a value bound into a mass bound.**

`V^π(s) = ∑_a π(a|s) Q^π(s,a)`, and every `a ≠ a*(s)` is at least `δ` below
`a*(s)`, so the mass sitting off `a*(s)` is paid for at rate `δ`:

```
V^π(s) ≤ Q^π(s,a*) − δ · (1 − π(a*(s)|s)).
```
-/
theorem Vinf_le_Qmax_sub (M : FiniteMDP S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (s : S) (astar : S → A) (δ : ℝ)
    (hsep : ∀ a, a ≠ astar s → Qinf M π s a ≤ Qinf M π s (astar s) - δ) :
    Vinf M π s ≤ Qinf M π s (astar s) - δ * (1 - (π s) (astar s)) := by
  classical
  rw [Vinf_eq_rbar_add M π 1 zero_le_one hr hγ₀ hγ₁ s]
  -- bound every summand by `π a * (Q(a*) - δ)` except the `a*` one
  have hbound : ∀ a ∈ (univ : Finset A), (π s) a * Qinf M π s a
      ≤ (π s) a * Qinf M π s (astar s)
        - (if a = astar s then 0 else (π s) a * δ) := by
    intro a _
    by_cases ha : a = astar s
    · simp [ha]
    · simp only [ha, if_false]
      have := hsep a ha
      nlinarith [(π s).nonneg a]
  refine le_trans (Finset.sum_le_sum hbound) ?_
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (π s).sum_eq_one, one_mul]
  -- the subtracted part is `δ * (1 - π(a*))`
  have hsplit : ∑ a, (if a = astar s then (0:ℝ) else (π s) a * δ)
      = δ * (1 - (π s) (astar s)) := by
    rw [Finset.sum_ite_eq_sum_filter]
    have : ∑ a ∈ Finset.univ.filter (fun a => ¬ a = astar s), (π s) a * δ
        = (∑ a ∈ Finset.univ.filter (fun a => ¬ a = astar s), (π s) a) * δ := by
      rw [Finset.sum_mul]
    rw [this]
    have hcompl : ∑ a ∈ Finset.univ.filter (fun a => ¬ a = astar s), (π s) a
        = 1 - (π s) (astar s) := by
      have hall : ∑ a, (π s) a = 1 := (π s).sum_eq_one
      rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset A)
        (fun a => a = astar s)] at hall
      have hone : ∑ a ∈ Finset.univ.filter (fun a => a = astar s), (π s) a
          = (π s) (astar s) := by
        rw [Finset.filter_eq' (univ : Finset A) (astar s)]
        simp
      rw [hone] at hall
      linarith
    rw [hcompl]; ring
  rw [hsplit]

/-- **Value accuracy at `s` forces mass onto `a*(s)`.**

The decisive step, and the one that removes the policy-space input from Mei's
Claim III entirely.

If the value at `s` is within `ε` of optimal and the `Q`-separation at `s` is
`δ > 0`, then `1 − π(a*(s)|s) ≤ ε/δ`.  Combining `V^π(s) ≤ Q^π(s,a*) − δ·(1−p)`
with `Q^π(s,a*) ≤ Q*(s,a*) = V*(s)` gives `V*(s) − V^π(s) ≥ δ·(1−p)`. -/
theorem mass_lower_of_value_accuracy (M : FiniteMDP S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (s : S) (astar : S → A) (δ ε : ℝ) (hδ : 0 < δ)
    (hQstar : Qstar M s (astar s) = Vstar M s)
    (hsep : ∀ a, a ≠ astar s → Qinf M π s a ≤ Qinf M π s (astar s) - δ)
    (hacc : Vstar M s - Vinf M π s ≤ ε) :
    1 - ε / δ ≤ (π s) (astar s) := by
  have h1 : Vinf M π s ≤ Qinf M π s (astar s) - δ * (1 - (π s) (astar s)) :=
    Vinf_le_Qmax_sub M hr hγ₀ hγ₁ π s astar δ hsep
  have h2 : Qinf M π s (astar s) ≤ Vstar M s := by
    rw [← hQstar]; exact Qinf_le_Qstar M hr hγ₀ hγ₁ π s (astar s)
  -- `δ * (1 - p) ≤ V* - V^π ≤ ε`
  have h3 : δ * (1 - (π s) (astar s)) ≤ ε := by linarith
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  rw [div_le_iff₀ hδ] at *
  nlinarith

end AccuracyForcesMass
