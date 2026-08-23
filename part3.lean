
/-! ### 5. The infinite-horizon derivative and its Lipschitz constant -/

/-- **`Hinf` is the derivative of Mei's `ℍ`.**

`hasFDerivAt_of_tendstoUniformly`: the finite-horizon derivatives `DWH n`
converge uniformly (step 3) and the values converge pointwise (step 4). -/
theorem hasFDeriv_discEntropy (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (θ : E S A) (s₀ : S) :
    HasFDerivAt (fun t : E S A => discEntropy M (F.toPolicy t) s₀) (Hinf M θ s₀) θ :=
  hasFDerivAt_of_tendstoUniformly
    (f := fun n (t : E S A) => WH M n t s₀)
    (f' := fun n (t : E S A) => DWH M n t s₀)
    (g := fun t : E S A => discEntropy M (F.toPolicy t) s₀)
    (g' := fun t : E S A => Hinf M t s₀)
    (tendstoUniformly_DWH M hγ₀ hγ₁ s₀)
    (fun n x => hasFDeriv_WH M n x s₀)
    (fun x => WH_tendsto_discEntropy M F hF hγ₀ hγ₁ x s₀) θ

/-- **The gradient map of `ℍ` is `entBeta`-Lipschitz**, inherited from the
uniform-in-`n` finite-horizon bound `DWH_lipschitz` by `le_of_tendsto`. -/
theorem Hinf_lipschitz (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (θ₁ θ₂ : E S A) (s : S) :
    ‖Hinf M θ₁ s - Hinf M θ₂ s‖ ≤ entBeta (A := A) M.γ * ‖θ₁ - θ₂‖ := by
  have hlim₁ : Filter.Tendsto (fun n => DWH M n θ₁ s) Filter.atTop (nhds (Hinf M θ₁ s)) := by
    simpa using (tendstoUniformly_DWH M hγ₀ hγ₁ s).tendsto_at (x := θ₁)
  have hlim₂ : Filter.Tendsto (fun n => DWH M n θ₂ s) Filter.atTop (nhds (Hinf M θ₂ s)) := by
    simpa using (tendstoUniformly_DWH M hγ₀ hγ₁ s).tendsto_at (x := θ₂)
  have hcont : Filter.Tendsto (fun n => ‖DWH M n θ₁ s - DWH M n θ₂ s‖) Filter.atTop
      (nhds ‖Hinf M θ₁ s - Hinf M θ₂ s‖) := (hlim₁.sub hlim₂).norm
  exact le_of_tendsto hcont
    (Filter.Eventually.of_forall (fun n => DWH_lipschitz M hγ₀ hγ₁ n θ₁ θ₂ s))

/-! ### Mei Lemma 14 -/

/-- **Mei et al. (arXiv:2005.06392), Lemma 14 — smoothness of the discounted
entropy.**

**VERBATIM:**

> **Lemma 14 (Smoothness).** `ℍ(ρ, π_θ)` is `(4 + 8 log A)/(1 − γ)³`-smooth,
> where `A = |𝒜|` is the total number of actions.

Stated in `g7b_smoothness_proof`'s shape: no second derivative is constructed.
`hasFDeriv_discEntropy` identifies the gradient map of
`θ ↦ ℍ(s₀, π_θ)` as `Hinf`, `Hinf_lipschitz` shows that map is globally
`entBeta`-Lipschitz, and `norm_fderiv_le_of_lip'` turns the global Lipschitz
estimate into the bound on `fderiv (fderiv ℍ)` — vacuously true wherever the
second derivative fails to exist, since Mathlib's `fderiv` is then `0`.

**Constant.** The bound obtained is

  `entBeta A γ = (2 + 1/e + 17 log A)/(1−γ)³`,

**not** Mei's `(4 + 8 log A)/(1−γ)³`. The two are incomparable: sharper in the
additive term (`2 + 1/e ≈ 2.368 < 4`), weaker in the `log A` coefficient
(`17 > 8`). Both `(1−γ)⁻³` powers agree. The gap is inherited entirely from
`Ent2` and documented there — `entL`'s `5 log A` versus Mei's Eq. (469)
`3(1 + log A)`, plus the `12 log A` slack taken in the `DWH_lipschitz`
fixed-point check in exchange for a one-line verification. No inequality on
the route is an approximation. Per the brief, the discrepancy is reported
rather than papered over. -/
theorem discEntropy_smooth (M : FiniteMDP S A)
    (F : VecPolicy S A (EuclideanSpace ℝ (S × A)))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (θ : EuclideanSpace ℝ (S × A)) (s₀ : S) :
    ‖fderiv ℝ (fun t => fderiv ℝ (fun u => discEntropy M (F.toPolicy u) s₀) t) θ‖
      ≤ entBeta (A := A) M.γ := by
  have hpos : 0 < 1 - M.γ := by linarith
  have hβ : (0:ℝ) ≤ entBeta (A := A) M.γ := by
    have hLn := entL_nonneg (A := A)
    have hL := log_card_nonneg (A := A)
    unfold entBeta
    positivity
  have hfun : (fun t : E S A => fderiv ℝ (fun u : E S A => discEntropy M (F.toPolicy u) s₀) t)
      = fun t : E S A => Hinf M t s₀ :=
    funext fun t => (hasFDeriv_discEntropy M F hF hγ₀ hγ₁ t s₀).fderiv
  rw [hfun]
  exact norm_fderiv_le_of_lip' ℝ hβ
    (Filter.Eventually.of_forall (fun x => Hinf_lipschitz M hγ₀ hγ₁ x θ s₀))
