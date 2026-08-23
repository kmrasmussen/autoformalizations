
/-! ## 4. Smoothness of the entropy-regularized objective `Ṽ^{π_θ}(μ)`

`Ṽ = V + τ·ℍ` (`Ent5.VsoftDisc_split`), so the derivative of `θ ↦ Ṽ^{π_θ}(μ)` is
`GJ + τ·(∑_s μ(s)·Hinf)` and its Lipschitz constant is the sum of the two
constants: `8/(1−γ)³` from `Mei4C.GJ_lipschitz` (AKM Lemma E.4) and `τ·entBeta`
from `Ent3.Hinf_lipschitz` (Lemma 14).

**THE CONSTANT DISCREPANCY, AND WHY IT BLOCKS THEOREM 6.**

The constant obtained is

  `softBeta A τ γ = (8 + τ·(2 + 1/e + 17 log A))/(1−γ)³`,

whereas Mei's Theorem 6 pins the step size at `η = (1−γ)³/(8 + τ(4 + 8 log A))`
— that is, at `1/β_paper` with `β_paper = (8 + τ(4 + 8 log A))/(1−γ)³`. The
ascent lemma (`VecRate.vec_ascent_step_gain`, Mei's Lemma 18) needs
`η ≤ 1/β`, and here

  `1/β_ours ≤ η = 1/β_paper  ⟺  β_paper ≤ β_ours  ⟺  4 + 8 log A ≤ 2 + 1/e + 17 log A`

which is **false in the direction we need**: `β_paper < β_ours` whenever
`9 log A > 2 − 1/e ≈ 1.632`, i.e. whenever `|A| ≥ 2`. So the frozen `η` is
*larger* than `1/β_ours`, and the ascent lemma does not apply. Even the weaker
"any improvement at all" range `η < 2/β_ours` fails once `τ · log A > 8 + 5.63 τ`.

This is the inherited `Ent2` slack (`entL`'s `5 log A` vs Mei's Eq. (469)
`3(1 + log A)`, plus the `12 log A` fixed-point slack in `DWH_lipschitz`), not a
defect of anything in this file. It is reported, not adjusted. -/

section SoftSmooth

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-- `β` for the entropy-regularized objective: `(8 + τ·entBetaNum)/(1−γ)³`,
where `entBetaNum = 2 + 1/e + 17 log A` is this repo's Lemma 14 numerator. -/
noncomputable def softBeta (A : Type*) [Fintype A] (τ γ : ℝ) : ℝ :=
  8 / (1 - γ) ^ 3 + τ * entBeta (A := A) γ

/-- The Fréchet derivative of `θ ↦ Ṽ^{π_θ}(μ)`, as `GJ + τ·(μ-average of Hinf)`. -/
noncomputable def GJsoft (M : FiniteMDP S A) (τ : ℝ) (μ : Dist S) (θ : E S A) :
    E S A →L[ℝ] ℝ :=
  GJ M μ θ + τ • ∑ s : S, μ s • Hinf M θ s

/-- `Ṽ^{π_θ}(μ) = V^{π_θ}(μ) + τ·∑_s μ(s)·ℍ(s, π_θ)`. -/
theorem VsoftDist_split (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (μ : Dist S) :
    VsoftDist M π τ μ
      = VinfDist M π μ + τ * ∑ s, μ s * discEntropy M π s := by
  unfold VsoftDist VinfDist
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by
    rw [VsoftDisc_split M π τ hr hγ₀ hγ₁ s]; ring

/-- `θ ↦ Ṽ^{π_θ}(μ)` is Fréchet differentiable with derivative `GJsoft`. -/
theorem hasFDerivAt_VsoftDist_split (M : FiniteMDP S A) (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (θ : E S A) :
    HasFDerivAt (fun w : E S A => VsoftDist M (F.toPolicy w) τ μ) (GJsoft M τ μ θ) θ := by
  have hV : HasFDerivAt (fun w : E S A => VinfDist M (F.toPolicy w) μ) (GJ M μ θ) θ :=
    hasFDerivAt_Jmu M F hF hr hγ₀ hγ₁ μ θ
  have hH : HasFDerivAt (fun w : E S A => ∑ s, μ s * discEntropy M (F.toPolicy w) s)
      (∑ s : S, μ s • Hinf M θ s) θ := by
    refine HasFDerivAt.sum fun s _ => ?_
    exact (hasFDeriv_discEntropy M F hF hγ₀ hγ₁ θ s).const_mul (μ s)
  have := hV.add (hH.const_smul τ)
  have heq : (fun w : E S A => VsoftDist M (F.toPolicy w) τ μ)
      = fun w : E S A => VinfDist M (F.toPolicy w) μ
          + τ • ∑ s, μ s * discEntropy M (F.toPolicy w) s := by
    funext w
    rw [VsoftDist_split M _ τ hr hγ₀ hγ₁ μ]
    simp
  rw [heq]
  exact this

/-- **The gradient map of `Ṽ^{π_θ}(μ)` is `softBeta`-Lipschitz.** -/
theorem GJsoft_lipschitz (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 ≤ τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (θ₁ θ₂ : E S A) :
    ‖GJsoft M τ μ θ₁ - GJsoft M τ μ θ₂‖ ≤ softBeta A τ M.γ * ‖θ₁ - θ₂‖ := by
  classical
  have hHdiff : (∑ s : S, μ s • Hinf M θ₁ s) - ∑ s : S, μ s • Hinf M θ₂ s
      = ∑ s : S, μ s • (Hinf M θ₁ s - Hinf M θ₂ s) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => (smul_sub (μ s) (Hinf M θ₁ s) (Hinf M θ₂ s)).symm
  have hH : ‖(∑ s : S, μ s • Hinf M θ₁ s) - ∑ s : S, μ s • Hinf M θ₂ s‖
      ≤ entBeta (A := A) M.γ * ‖θ₁ - θ₂‖ := by
    rw [hHdiff]
    refine le_trans (norm_sum_le _ _) ?_
    calc ∑ s : S, ‖μ s • (Hinf M θ₁ s - Hinf M θ₂ s)‖
        ≤ ∑ _s : S, μ _s * (entBeta (A := A) M.γ * ‖θ₁ - θ₂‖) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (μ.nonneg s)]
          exact mul_le_mul_of_nonneg_left (Hinf_lipschitz M hγ₀ hγ₁ θ₁ θ₂ s) (μ.nonneg s)
      _ = entBeta (A := A) M.γ * ‖θ₁ - θ₂‖ := by
          rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]
  have hV := GJ_lipschitz M hr hγ₀ hγ₁ μ θ₁ θ₂
  have hsplit : GJsoft M τ μ θ₁ - GJsoft M τ μ θ₂
      = (GJ M μ θ₁ - GJ M μ θ₂)
        + τ • ((∑ s : S, μ s • Hinf M θ₁ s) - ∑ s : S, μ s • Hinf M θ₂ s) := by
    unfold GJsoft; rw [smul_sub]; abel
  rw [hsplit]
  refine le_trans (norm_add_le _ _) ?_
  have hτnorm : ‖τ • ((∑ s : S, μ s • Hinf M θ₁ s) - ∑ s : S, μ s • Hinf M θ₂ s)‖
      = τ * ‖(∑ s : S, μ s • Hinf M θ₁ s) - ∑ s : S, μ s • Hinf M θ₂ s‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
  rw [hτnorm]
  have := mul_le_mul_of_nonneg_left hH hτ
  unfold softBeta
  nlinarith [hV, this]

end SoftSmooth
