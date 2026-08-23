
/-- **The entropy-regularized geometric rate at `μ` — the substance of
Theorem 6.**

Along entropy-regularized softmax gradient ascent at *any* admissible step size
`η ≤ 1/β`, the soft sub-optimality at the training distribution `μ` decays
geometrically:

  `Ṽ*_τ(μ) − Ṽ^{π_{θ_t}}(μ) ≤ e^{−C(t−1)} · (Ṽ*_τ(μ) − Ṽ^{π_{θ_1}}(μ))`,

with the explicit `C = η·K²/2` and
`K = √(2τ)·√(min_s μ(s))·c / (√|S|·√(‖1/μ‖_∞/(1−γ)))`, where `c > 0` is
Lemma 16's floor (`soft_c_positive`). Every ingredient is proved: Lemma 15
(`Ent5.soft_lojasiewicz`), Lemma 16 (`soft_c_positive`), Lemma 14 + AKM E.4
(`GJsoft_lipschitz`), and Lemma 18 (`vec_ascent_step_gain'`).

The hypothesis `hηβ : η ≤ 1/softBeta A τ M.γ` is the ascent lemma's side
condition. Mei's Theorem 6 pins `η = (1−γ)³/(8 + τ(4 + 8 log A)) = 1/β_paper`,
which does **not** satisfy it here, because this repo's Lemma 14 constant is
larger in `log A` — see §4. -/
theorem soft_geometric_rate_mu (M : FiniteMDP S A) (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (τ : ℝ) (hτ : 0 < τ)
    (μ : Dist S) (hμ : ∀ s, 0 < μ s)
    (η : ℝ) (hη : 0 < η) (hηβ : η ≤ 1 / softBeta A τ M.γ)
    (θ : ℕ → E S A)
    (hstep : ∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => ∑ s, μ s * VsoftDisc M (F.toPolicy w) τ s) (θ t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t →
      (∑ s, μ s * VsoftStarDisc M τ s)
          - (∑ s, μ s * VsoftDisc M (F.toPolicy (θ t)) τ s)
        ≤ Real.exp (-C * ((t : ℝ) - 1))
            * ((∑ s, μ s * VsoftStarDisc M τ s)
                - ∑ s, μ s * VsoftDisc M (F.toPolicy (θ 1)) τ s) := by
  classical
  have hγpos : (0:ℝ) < 1 - M.γ := by linarith
  set f : E S A → ℝ := fun w => VsoftDist M (F.toPolicy w) τ μ with hfdef
  have hfeq : (fun w : E S A => ∑ s, μ s * VsoftDisc M (F.toPolicy w) τ s) = f := rfl
  have hstep' : ∀ t, θ (t + 1) = θ t + η • gradient f (θ t) := by
    intro t; rw [hstep t, hfeq]
  -- smoothness
  have hβpos : (0:ℝ) < softBeta A τ M.γ := by
    have h1 : (0:ℝ) < 8 / (1 - M.γ) ^ 3 := by positivity
    have hLn := entL_nonneg (A := A)
    have hL := log_card_nonneg (A := A)
    have h2 : (0:ℝ) ≤ entBeta (A := A) M.γ := by unfold entBeta; positivity
    unfold softBeta; nlinarith [mul_nonneg hτ.le h2]
  have hfd : ∀ x : E S A, HasFDerivAt f (GJsoft M τ μ x) x := fun x =>
    hasFDerivAt_VsoftDist_split M F hF τ hr hγ₀ hγ₁ μ x
  have hgeq : ∀ x : E S A,
      gradient f x = (InnerProductSpace.toDual ℝ (E S A)).symm (GJsoft M τ μ x) :=
    fun x => (hfd x).hasGradientAt.gradient
  have hgradf : ∀ x : E S A, HasGradientAt f (gradient f x) x := by
    intro x; rw [hgeq x]; exact (hfd x).hasGradientAt
  have hsmooth : ∀ x y : E S A, ‖gradient f x - gradient f y‖
      ≤ softBeta A τ M.γ * ‖x - y‖ := by
    intro x y
    rw [hgeq x, hgeq y, ← map_sub, LinearIsometryEquiv.norm_map]
    exact GJsoft_lipschitz M τ hτ.le hr hγ₀ hγ₁ μ x y
  have hnormeq : ∀ x : E S A,
      ‖gradient f x‖
        = ‖fderiv ℝ (fun t : E S A => VsoftDist M (F.toPolicy t) τ μ) x‖ := by
    intro x; rw [hgeq x, LinearIsometryEquiv.norm_map, (hfd x).fderiv]
  -- Lemma 16: the uniform floor
  obtain ⟨c, hc0, hcle⟩ := soft_c_positive M F hF τ hτ hr hγ₀ hγ₁ μ η hη.le θ hstep'
  obtain ⟨smin, -, hsmin⟩ := Finset.exists_min_image (univ : Finset S)
    (fun s => μ s) univ_nonempty
  set sqm : ℝ := Real.sqrt (μ smin) with hsqmdef
  have hsqm : ∀ s, sqm ≤ Real.sqrt (μ s) := fun s =>
    Real.sqrt_le_sqrt (hsmin s (mem_univ s))
  have hsqmpos : 0 < sqm := Real.sqrt_pos.mpr (hμ smin)
  set m : ℝ := invMuSup μ / (1 - M.γ) with hmdef
  have hmpos : 0 < m := by have := invMuSup_pos μ hμ; rw [hmdef]; positivity
  have hSpos : (0:ℝ) < Real.sqrt (Fintype.card S) := by
    have : (0:ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
    exact Real.sqrt_pos.mpr this
  set K : ℝ := Real.sqrt (2 * τ) * (sqm * c)
                  / (Real.sqrt (Fintype.card S) * Real.sqrt m) with hKdef
  have hKpos : 0 < K := by
    have h1 : (0:ℝ) < Real.sqrt (2 * τ) := Real.sqrt_pos.mpr (by linarith)
    have h2 : (0:ℝ) < Real.sqrt m := Real.sqrt_pos.mpr hmpos
    rw [hKdef]; positivity
  set fstar : ℝ := ∑ s, μ s * VsoftStarDisc M τ s with hfstar
  have hfle : ∀ t, f (θ t) ≤ fstar := by
    intro t
    refine Finset.sum_le_sum fun s _ => ?_
    exact mul_le_mul_of_nonneg_left
      (VsoftDisc_le_VsoftStarDisc M τ hτ.le hr hγ₀ hγ₁ _ s) (μ.nonneg s)
  have hloja : ∀ t, K * Real.sqrt (fstar - f (θ t)) ≤ ‖gradient f (θ t)‖ := by
    intro t
    have hmle : ∀ s, dinfDist M (softOptimalPolicy M τ hτ hγ₀ hγ₁) μ s
        ≤ m * dinfDist M (F.toPolicy (θ t)) μ s := fun s =>
      dinfDist_le_mul_dinfDist M hγ₀ hγ₁ _ _ μ hμ s
    have h15 := soft_lojasiewicz M F hF τ hτ hr hγ₀ hγ₁ (θ t)
      (fun s a' => (θ t) (s, a')) (fun s a => hF (θ t) s a) μ hμ μ
      c (fun s a => hcle t s a) hc0.le sqm hsqm hsqmpos.le m hmpos.le hmle
    rw [hnormeq, hKdef, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity : (0:ℝ) < Real.sqrt (Fintype.card S) * Real.sqrt m)]
    calc Real.sqrt (2 * τ) * (sqm * c) * Real.sqrt (fstar - f (θ t))
        = Real.sqrt (2 * τ) * (sqm * (c * Real.sqrt (fstar - f (θ t)))) := by ring
      _ ≤ _ := h15
  set q : ℝ := 1 - η * K ^ 2 / 2 with hqdef
  have hδnn : ∀ t, 0 ≤ fstar - f (θ t) := fun t => by linarith [hfle t]
  have hcontr : ∀ t, fstar - f (θ (t + 1)) ≤ q * (fstar - f (θ t)) := by
    intro t
    rw [hstep' t]
    exact vec_geo_step hβpos hη hηβ hKpos.le hgradf hsmooth (θ t) (hfle t) (hloja t)
  have hq1 : q ≤ 1 := by rw [hqdef]; nlinarith [hη.le, sq_nonneg K, hKpos]
  have hq0 : 0 ≤ q := by
    by_contra hneg
    push_neg at hneg
    rcases eq_or_lt_of_le (hδnn 0) with heq | hlt
    · -- `δ 0 = 0`: then `δ 1 ≤ q·0 = 0`, so `δ 1 = 0`; iterate — but `q < 0`
      -- only contradicts through a positive `δ`, so use a positive one instead.
      have h1 := hcontr 0
      rw [← heq, mul_zero] at h1
      have h2 := hδnn 1
      have h3 : fstar - f (θ 1) = 0 := le_antisymm h1 h2
      -- every later gap is also `0`, so no contradiction arises from `δ`;
      -- instead `q < 0` contradicts `η·K²/2 ≤ 1`, which we get from `hq1`?
      -- Not available. Fall back: the ascent gain is at most the total gap.
      have hg := vec_ascent_step_gain' hβpos hη hηβ hgradf hsmooth (θ 0)
      rw [← hstep' 0] at hg
      have hgz : ‖gradient f (θ 0)‖ = 0 := by
        have : η / 2 * ‖gradient f (θ 0)‖ ^ 2 ≤ 0 := by
          have := hfle 1
          rw [← heq] at *
          nlinarith [hg, hδnn 1, h3]
        nlinarith [norm_nonneg (gradient f (θ 0)), this, hη]
      have := hloja 0
      rw [hgz, ← heq] at this
      simp at this
      nlinarith [hKpos, this]
    · have h1 := hcontr 0
      have h2 := hδnn 1
      nlinarith [h1, h2, hneg, hlt]
  refine ⟨η * K ^ 2 / 2, by positivity, ?_⟩
  intro t ht
  have hq' : 1 - q = η * K ^ 2 / 2 := by rw [hqdef]; ring
  have := geo_decay_exp (fun n => fstar - f (θ n)) q hq0 hq1 hδnn hcontr t ht
  rw [hq'] at this
  exact this
