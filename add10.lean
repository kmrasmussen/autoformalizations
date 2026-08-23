
/-- `Ṽ^π(s) ≤ (1 + τ·log A)/(1−γ)` — Mei's Eqs. (541)–(544). Sharper in `A` than
`Entropy.VsoftDisc_le_bound`, which carries `τ(|A|−1)`; the `log A` form is the
one Theorem 6's constant is calibrated against. -/
theorem VsoftDisc_le_logA (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (hτ : 0 ≤ τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) :
    VsoftDisc M π τ s ≤ (1 + τ * Real.log (Fintype.card A)) / (1 - M.γ) := by
  have hpos : (0:ℝ) < 1 - M.γ := by linarith
  have hV : Vinf M π s ≤ 1 / (1 - M.γ) :=
    (le_abs_self _).trans (abs_Vinf_le M π 1 zero_le_one hr hγ₀ hγ₁ s)
  have hH := (discEntropy_bounds M π hγ₀ hγ₁ s).2
  rw [VsoftDisc_split M π τ hr hγ₀ hγ₁ s]
  have : τ * discEntropy M π s ≤ τ * (Real.log (Fintype.card A) / (1 - M.γ)) :=
    mul_le_mul_of_nonneg_left hH hτ
  rw [div_add_div_same] at *
  have hrw : (1 + τ * Real.log (Fintype.card A)) / (1 - M.γ)
      = 1 / (1 - M.γ) + τ * (Real.log (Fintype.card A) / (1 - M.γ)) := by
    field_simp
  rw [hrw]; linarith

/-- `Ṽ*_τ(s) ≤ (1 + τ·log A)/(1−γ)` — the same bound at the supremum. -/
theorem VsoftStarDisc_le_logA (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 ≤ τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) :
    VsoftStarDisc M τ s ≤ (1 + τ * Real.log (Fintype.card A)) / (1 - M.γ) :=
  ciSup_le fun π => VsoftDisc_le_logA M π τ hτ hr hγ₀ hγ₁ s
