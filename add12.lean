
/-- **Theorem 6 in its frozen shape, under two explicit side conditions.**

The frozen conclusion is reached whenever

* `hηβ` — the step size is admissible for *this repo's* smoothness constant
  (`η ≤ 1/softBeta A τ M.γ`), and
* `hγhalf : 1/2 ≤ M.γ` — enough discounting that the frozen prefactor
  `(1 + τ log A)/(1−γ)²` covers the `t = 1` gap.

Both are discussed in §4 and in the module header; neither is an artefact of the
proof route, and neither is avoidable from the repo's current inputs. -/
theorem mei_theorem6_of_step (M : FiniteMDP S A) (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (hγhalf : (1:ℝ)/2 ≤ M.γ)
    (τ : ℝ) (hτ : 0 < τ)
    (μ : Dist S) (hμ : ∀ s, 0 < μ s) (ρ : Dist S)
    (η : ℝ) (hη : 0 < η) (hηβ : η ≤ 1 / softBeta A τ M.γ)
    (θ : ℕ → E S A)
    (hstep : ∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => ∑ s, μ s * VsoftDisc M (F.toPolicy w) τ s) (θ t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t →
      (∑ s, ρ s * VsoftStarDisc M τ s)
          - (∑ s, ρ s * VsoftDisc M (F.toPolicy (θ t)) τ s)
        ≤ invMuSup μ * ((1 + τ * Real.log (Fintype.card A)) / (1 - M.γ) ^ 2)
            * Real.exp (-C * (t - 1)) := by
  classical
  have hγpos : (0:ℝ) < 1 - M.γ := by linarith
  have hLA : (0:ℝ) ≤ Real.log (Fintype.card A) := log_card_nonneg (A := A)
  obtain ⟨C, hC, hrate⟩ :=
    soft_geometric_rate_mu M F hF hr hγ₀ hγ₁ τ hτ μ hμ η hη hηβ θ hstep
  refine ⟨C, hC, ?_⟩
  intro t ht
  set fstar : ℝ := ∑ s, μ s * VsoftStarDisc M τ s with hfstar
  set f1 : ℝ := ∑ s, μ s * VsoftDisc M (F.toPolicy (θ 1)) τ s with hf1
  have hup : fstar ≤ (1 + τ * Real.log (Fintype.card A)) / (1 - M.γ) := by
    calc fstar ≤ ∑ s, μ s * ((1 + τ * Real.log (Fintype.card A)) / (1 - M.γ)) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
            (VsoftStarDisc_le_logA M τ hτ.le hr hγ₀ hγ₁ s) (μ.nonneg s)
      _ = (1 + τ * Real.log (Fintype.card A)) / (1 - M.γ) := by
          rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]
  have hlo : -(1 / (1 - M.γ)) ≤ f1 := by
    have hper : ∀ s, -(1 / (1 - M.γ)) ≤ VsoftDisc M (F.toPolicy (θ 1)) τ s := by
      intro s
      have hV := abs_le.mp (abs_Vinf_le M (F.toPolicy (θ 1)) 1 zero_le_one hr hγ₀ hγ₁ s)
      have hH := (discEntropy_bounds M (F.toPolicy (θ 1)) hγ₀ hγ₁ s).1
      rw [VsoftDisc_split M _ τ hr hγ₀ hγ₁ s]
      nlinarith [hV.1, mul_nonneg hτ.le hH]
    calc -(1 / (1 - M.γ)) = ∑ s, μ s * -(1 / (1 - M.γ)) := by
          rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]
      _ ≤ f1 := Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (hper s) (μ.nonneg s)
  -- `(2 + x)/(1−γ) ≤ (1 + x)/(1−γ)²` when `γ ≥ 1/2`
  have hgap : fstar - f1
      ≤ (1 + τ * Real.log (Fintype.card A)) / (1 - M.γ) ^ 2 := by
    have hcore : (2 + τ * Real.log (Fintype.card A)) / (1 - M.γ)
        ≤ (1 + τ * Real.log (Fintype.card A)) / (1 - M.γ) ^ 2 := by
      rw [div_le_div_iff₀ hγpos (by positivity)]
      have hh : (1 - M.γ) ≤ 1/2 := by linarith
      nlinarith [mul_nonneg hτ.le hLA, hγpos, hh]
    have hcomb : (1 + τ * Real.log (Fintype.card A)) / (1 - M.γ) + 1 / (1 - M.γ)
        = (2 + τ * Real.log (Fintype.card A)) / (1 - M.γ) := by field_simp; ring
    linarith [hup, hlo, hcomb.le, hcomb.ge, hcore]
  have htr := VsoftStar_sub_le_invMu M τ hτ hr hγ₀ hγ₁ (F.toPolicy (θ t)) μ ρ hμ
  have hgeo := hrate t ht
  have hivpos : (0:ℝ) < invMuSup μ := invMuSup_pos μ hμ
  have hexpnn : (0:ℝ) ≤ Real.exp (-C * ((t : ℝ) - 1)) := (Real.exp_pos _).le
  calc (∑ s, ρ s * VsoftStarDisc M τ s)
        - (∑ s, ρ s * VsoftDisc M (F.toPolicy (θ t)) τ s)
      ≤ invMuSup μ * (fstar - ∑ s, μ s * VsoftDisc M (F.toPolicy (θ t)) τ s) := htr
    _ ≤ invMuSup μ * (Real.exp (-C * ((t : ℝ) - 1)) * (fstar - f1)) :=
        mul_le_mul_of_nonneg_left hgeo hivpos.le
    _ ≤ invMuSup μ * (Real.exp (-C * ((t : ℝ) - 1))
          * ((1 + τ * Real.log (Fintype.card A)) / (1 - M.γ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hivpos.le
        exact mul_le_mul_of_nonneg_left hgap hexpnn
    _ = invMuSup μ * ((1 + τ * Real.log (Fintype.card A)) / (1 - M.γ) ^ 2)
          * Real.exp (-C * ((t : ℝ) - 1)) := by ring
