
section ValueToR2

/-- `Q*(s,a) − Q^π(s,a) = γ · ∑_{s'} P(s'|s,a) · (V*(s') − V^π(s'))`.

Both `Qstar` and `Qinf` are "reward now, discounted value next", with the same
reward, so the difference is one discounted step of the value gap. -/
theorem Qstar_sub_Qinf_eq (M : FiniteMDP S A) (π : Policy S A) (s : S) (a : A) :
    Qstar M s a - Qinf M π s a
      = M.γ * ∑ s', (M.P s a) s' * (Vstar M s' - Vinf M π s') := by
  show (M.r s a + M.γ * ∑ s', (M.P s a) s' * Vstar M s')
      - (M.r s a + M.γ * ∑ s', (M.P s a) s' * Vinf M π s')
    = M.γ * ∑ s', (M.P s a) s' * (Vstar M s' - Vinf M π s')
  rw [← Finset.sum_sub_distrib]
  ring_nf
  congr 1
  apply Finset.sum_congr rfl
  intro s' _
  ring

/-- **A uniform pointwise value gap bounds the `Q`-gap by the same amount.**

If `V*(s') − V^π(s') ≤ ε` at every state, then `Q*(s,a) − Q^π(s,a) ≤ γ·ε ≤ ε`.
The transition row sums to `1`, so no dimension factor appears. -/
theorem Qstar_sub_Qinf_le (M : FiniteMDP S A) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (ε : ℝ) (hε : 0 ≤ ε)
    (hV : ∀ s', Vstar M s' - Vinf M π s' ≤ ε) (s : S) (a : A) :
    Qstar M s a - Qinf M π s a ≤ ε := by
  rw [Qstar_sub_Qinf_eq]
  have hrow : ∑ s', (M.P s a) s' * (Vstar M s' - Vinf M π s')
      ≤ ∑ s', (M.P s a) s' * ε :=
    Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hV s') ((M.P s a).nonneg s')
  have hsum : ∑ s', (M.P s a) s' * ε = ε := by
    rw [← Finset.sum_mul, (M.P s a).sum_eq_one, one_mul]
  have h1 : ∑ s', (M.P s a) s' * (Vstar M s' - Vinf M π s') ≤ ε := by
    rw [← hsum]; exact hrow
  have h2 : (0:ℝ) ≤ ∑ s', (M.P s a) s' * (Vstar M s' - Vinf M π s') := by
    refine Finset.sum_nonneg fun s' _ => mul_nonneg ((M.P s a).nonneg s') ?_
    linarith [hV s']
  nlinarith

end ValueToR2
