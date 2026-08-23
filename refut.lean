/-! ### The refutation: the pinned step size is genuinely inadmissible

Not merely "unproved here" — `hηβ` is **false** for this repo's constant
whenever `|A| ≥ 2` and `τ > 0`. -/

/-- **`β_ours > β_paper` for every `|A| ≥ 2`.**

`softBeta − β_paper = τ·((2 + 1/e + 13 log A) − (4 + 8 log A))/(1−γ)³`, positive
iff `5 log A > 2 − 1/e ≈ 1.632`. Already at `|A| = 2`, `5 log 2 ≈ 3.466`. Hence
the pinned `η = 1/β_paper` strictly exceeds `1/β_ours`, the ascent lemma cannot
fire, and `hηβ` is unsatisfiable at the frozen step size — this is precisely
why `Goal.mei_theorem6` is not closed. -/
theorem softBeta_gt_paper {A : Type*} [Fintype A] (τ γ : ℝ) (hτ : 0 < τ)
    (hγ₁ : γ < 1) (hcard : 2 ≤ Fintype.card A) :
    8 / (1 - γ) ^ 3 + τ * ((4 + 8 * Real.log (Fintype.card A)) / (1 - γ) ^ 3)
      < softBeta A τ γ := by
  have hu : (0:ℝ) < 1 - γ := by linarith
  have hu3 : (0:ℝ) < (1 - γ) ^ 3 := by positivity
  have h2 : (2:ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hcard
  have hlog2 : Real.log 2 ≤ Real.log (Fintype.card A) :=
    Real.log_le_log (by norm_num) h2
  have hl2 : (0.6931471803:ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hL : (0.6931471803:ℝ) < Real.log (Fintype.card A) := lt_of_lt_of_le hl2 hlog2
  have he : (2.7182818283:ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hepos : (0:ℝ) < Real.exp 1 := Real.exp_pos 1
  have hinv0 : (0:ℝ) < (Real.exp 1)⁻¹ := by positivity
  -- `2 + 1/e + 13 L > 4 + 8 L` since `5 L > 3.46 > 2 > 2 − 1/e`
  have hnum : (4 : ℝ) + 8 * Real.log (Fintype.card A)
      < entL (A := A) + 8 * Real.log (Fintype.card A) := by
    unfold entL
    linarith [hL, hinv0]
  unfold softBeta entBeta
  have hdiv : (4 + 8 * Real.log (Fintype.card A)) / (1 - γ) ^ 3
      < (entL (A := A) + 8 * Real.log (Fintype.card A)) / (1 - γ) ^ 3 := by
    apply div_lt_div_of_pos_left' <;> assumption
  nlinarith [hdiv, hτ]

