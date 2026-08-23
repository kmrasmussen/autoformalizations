
/-! ### 3c. Lemma 16 itself -/

section Lemma16Final

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-- **Mei's Lemma 16, per state**, with an explicit constant: along
entropy-regularized softmax gradient ascent at step size `η > 0`, every action's
probability at state `s` stays at or above `exp(|A|·L)/|A|`, where `L` is
computed from the *initial* logits, the barrier level `−Kadv/τ` and the uniform
per-step displacement `η·K₂/(1−γ)`. -/
theorem lemma16_state (M : FiniteMDP S A) (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 < τ) (hr : ∀ s a, |M.r s a| ≤ 1)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (η : ℝ) (hη : 0 ≤ η)
    (θ : ℕ → E S A)
    (hstep : ∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => VsoftDist M (F.toPolicy w) τ μ) (θ t))
    (s : S) (L : ℝ)
    (hL1 : ∀ a, L ≤ centLogit (fun a' => θ 0 (s, a')) a)
    (hL2 : L ≤ -softAdvBound A τ M.γ / τ
              - η * (softStepBound A τ M.γ / (1 - M.γ))) :
    ∀ t a, Real.exp ((Fintype.card A : ℝ) * L) / (Fintype.card A : ℝ)
      ≤ (F.toPolicy (θ t) s) a := by
  classical
  set f : E S A → ℝ := fun w => VsoftDist M (F.toPolicy w) τ μ with hf
  set u : ℕ → A → ℝ := fun t a => θ t (s, a) with hu
  set g : ℕ → A → ℝ := fun t a => η * (gradient f (θ t)) (s, a) with hg
  set δ : ℝ := η * (softStepBound A τ M.γ / (1 - M.γ)) with hδ
  set lε : ℝ := -softAdvBound A τ M.γ / τ with hlε
  have hγpos : (0:ℝ) < 1 - M.γ := by linarith
  -- the policy at `θ t` is the softmax of `u t`
  have hpol : ∀ t a, (F.toPolicy (θ t) s) a = (softmax (u t)) a := fun t a => hF _ _ _
  have hpolpos : ∀ t a, 0 < (F.toPolicy (θ t) s) a := by
    intro t a; rw [hpol]; exact softmax_pos _ a
  -- Lemma 10 in coordinates
  have hgrad : ∀ t a, (gradient f (θ t)) (s, a)
      = dinfDist M (F.toPolicy (θ t)) μ s
        * ((F.toPolicy (θ t) s) a * advSoft M (F.toPolicy (θ t)) τ s a) := by
    intro t a
    exact gradient_VsoftDist_coord M F hF τ hτ.le hr hγ₀ hγ₁ μ (θ t) s a
  have hdnn : ∀ t, 0 ≤ dinfDist M (F.toPolicy (θ t)) μ s := fun t =>
    dinfDist_nonneg M hγ₀ _ μ s
  have hdle : ∀ t, dinfDist M (F.toPolicy (θ t)) μ s ≤ 1 / (1 - M.γ) := fun t =>
    dinfDist_le_one_div M hγ₀ hγ₁ _ μ s
  -- (i) the recursion in coordinates
  have hurec : ∀ t a, u (t + 1) a = u t a + g t a := by
    intro t a
    simp only [hu, hg, hstep t]
    rfl
  -- (ii) the increments sum to zero
  have hgsum : ∀ t, ∑ a, g t a = 0 := by
    intro t
    have : ∑ a, g t a
        = η * dinfDist M (F.toPolicy (θ t)) μ s
            * ∑ a, (F.toPolicy (θ t) s) a * advSoft M (F.toPolicy (θ t)) τ s a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by simp only [hg, hgrad t a]; ring
    rw [this, sum_advSoft_self M _ τ hτ.le hr hγ₀ hγ₁ s, mul_zero]
  -- (iii) the increments are uniformly bounded
  have hgδ : ∀ t a, |g t a| ≤ δ := by
    intro t a
    have hK2 : |(F.toPolicy (θ t) s) a * advSoft M (F.toPolicy (θ t)) τ s a|
        ≤ softStepBound A τ M.γ :=
      abs_pi_advSoft_le M _ τ hτ.le hr hγ₀ hγ₁ s a (hpolpos t a)
    have : |g t a| = η * (dinfDist M (F.toPolicy (θ t)) μ s
        * |(F.toPolicy (θ t) s) a * advSoft M (F.toPolicy (θ t)) τ s a|) := by
      simp only [hg, hgrad t a, abs_mul, abs_of_nonneg hη, abs_of_nonneg (hdnn t)]
      ring
    rw [this, hδ]
    have hK2nn : (0:ℝ) ≤ softStepBound A τ M.γ := le_trans (abs_nonneg _) hK2
    have h1 : dinfDist M (F.toPolicy (θ t)) μ s
        * |(F.toPolicy (θ t) s) a * advSoft M (F.toPolicy (θ t)) τ s a|
        ≤ (1 / (1 - M.γ)) * softStepBound A τ M.γ := by
      apply mul_le_mul (hdle t) hK2 (abs_nonneg _) (by positivity)
    calc η * (dinfDist M (F.toPolicy (θ t)) μ s
          * |(F.toPolicy (θ t) s) a * advSoft M (F.toPolicy (θ t)) τ s a|)
        ≤ η * ((1 / (1 - M.γ)) * softStepBound A τ M.γ) :=
          mul_le_mul_of_nonneg_left h1 hη
      _ = η * (softStepBound A τ M.γ / (1 - M.γ)) := by field_simp
  -- (iv) the barrier
  have hbar : ∀ t a, (softmax (u t)) a ≤ Real.exp lε → 0 ≤ g t a := by
    intro t a hsm
    rw [← hpol] at hsm
    have hlog : Real.log ((F.toPolicy (θ t) s) a) ≤ lε := by
      have := Real.log_le_log (hpolpos t a) hsm
      rwa [Real.log_exp] at this
    have hadv : 0 ≤ advSoft M (F.toPolicy (θ t)) τ s a := by
      have hge := advSoft_ge M (F.toPolicy (θ t)) τ hτ.le hr hγ₀ hγ₁ s a
      have : τ * Real.log ((F.toPolicy (θ t) s) a) ≤ τ * lε :=
        mul_le_mul_of_nonneg_left hlog hτ.le
      have hτlε : τ * lε = -softAdvBound A τ M.γ := by
        rw [hlε]; field_simp
      linarith [hge, hτlε.le, hτlε.ge]
    rw [hg, hgrad t a]
    exact mul_nonneg hη (mul_nonneg (hdnn t) (mul_nonneg (hpolpos t a).le hadv))
  -- assemble
  have hcent := centLogit_ge_of_barrier u g δ lε L hurec hgsum hgδ hbar hL1 (by
    simpa [hδ, hlε] using hL2)
  intro t a
  rw [hpol t a]
  exact softmax_ge_of_centLogit_ge (u t) L (hcent t) a

end Lemma16Final
