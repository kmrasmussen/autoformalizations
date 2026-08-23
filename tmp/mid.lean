
/-! ### The paper's Lemma 2 — the expected-advantage bound -/

/-- **TRPO Lemma 2** (appendix eq. (28)), in occupancy form rather than
coupling form:

> `Ā(s) ≤ 2α max_{s,a} |A_π(s,a)|`

Since `∑_a π(a|s)·A_π(s,a) = 0` (`advGapInf_self`), the `π'`-averaged advantage
equals `∑_a (π'(a|s) − π(a|s))·A_π(s,a)`, which is bounded by
`‖π'(·|s) − π(·|s)‖₁ · ε ≤ 2αε`. This is exactly the paper's `2α·max|A_π|`;
the coupling argument is a probabilistic rephrasing of the same `ℓ¹` estimate. -/
theorem abs_advGapInf_le (M : FiniteMDP S A) (π π' : Policy S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (ε : ℝ) (hε : ∀ s a, |advInf M π s a| ≤ ε) (s : S) :
    |advGapInf M π π' s| ≤ 2 * tvMax π π' * ε := by
  have hεnn : 0 ≤ ε := le_trans (abs_nonneg _) (hε s (Classical.arbitrary A))
  have hzero : advGapInf M π π s = 0 := advGapInf_self M π hr hγ₀ hγ₁ s
  have hrw : advGapInf M π π' s = ∑ a, ((π' s) a - (π s) a) * advInf M π s a := by
    have : advGapInf M π π' s - advGapInf M π π s
        = ∑ a, ((π' s) a - (π s) a) * advInf M π s a := by
      unfold advGapInf
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [← this, hzero, sub_zero]
  rw [hrw]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hb : ∀ a ∈ (univ : Finset A), |((π' s) a - (π s) a) * advInf M π s a|
      ≤ |(π s) a - (π' s) a| * ε := by
    intro a _
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hε s a) (abs_nonneg _)
  refine le_trans (Finset.sum_le_sum hb) ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (l1_le_two_tvMax π π' s) hεnn

/-! ### Theorem 1 -/

/-- **TRPO Theorem 1** (`trpo_theorem1`), the policy improvement bound:

> `η(π_new) ≥ L_{π_old}(π_new) − (4γε/(1−γ)²)·α²`

Assembled from the three pieces above:

* `trpo_lemma1_proof`  — `η(π') − η(π) = ∑_s d^{π'}(s)·Ā(s)`;
* the surrogate is by definition `η(π) + ∑_s d^{π}(s)·Ā(s)`, so the error is
  `∑_s (d^{π'}(s) − d^{π}(s))·Ā(s)`;
* `dinf_l1_le`         — `∑_s |d^{π'}(s) − d^{π}(s)| ≤ 2α·γ/(1−γ)²`;
* `abs_advGapInf_le`   — `|Ā(s)| ≤ 2αε`.

Their product is `(2αγ/(1−γ)²)·(2αε) = 4γεα²/(1−γ)²`, **exactly** the paper's
constant. No discrepancy: the repo's unnormalized `dinf` matches the paper's
unnormalized `ρ_π` from eq. (3). -/
theorem trpo_theorem1_proof (M : FiniteMDP S A) (π π' : Policy S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (ε : ℝ) (hε : ∀ s a, |advInf M π s a| ≤ ε) (s₀ : S) :
    trpoSurrogate M π π' s₀ - 4 * M.γ * ε / (1 - M.γ) ^ 2 * tvMax π π' ^ 2
      ≤ Vinf M π' s₀ := by
  have hεnn : 0 ≤ ε := le_trans (abs_nonneg _) (hε s₀ (Classical.arbitrary A))
  have hαnn : 0 ≤ tvMax π π' := tvMax_nonneg π π'
  have hpos : (0:ℝ) < (1 - M.γ) ^ 2 := by positivity
  -- the surrogate error
  have hL : trpoSurrogate M π π' s₀
      = Vinf M π s₀ + ∑ s, dinf M π s₀ s * advGapInf M π π' s := rfl
  have hη : Vinf M π' s₀
      = Vinf M π s₀ + ∑ s, dinf M π' s₀ s * advGapInf M π π' s := by
    have := trpo_lemma1_proof M π π' hr hγ₀ hγ₁ s₀
    have h2 : ∑ s, dinf M π' s₀ s * ∑ a, (π' s) a * advInf M π s a
        = ∑ s, dinf M π' s₀ s * advGapInf M π π' s := rfl
    rw [h2] at this
    linarith
  have hgap : trpoSurrogate M π π' s₀ - Vinf M π' s₀
      = ∑ s, (dinf M π s₀ s - dinf M π' s₀ s) * advGapInf M π π' s := by
    rw [hL, hη, ← Finset.sum_sub_distrib]
    have : ∀ s ∈ (univ : Finset S),
        dinf M π s₀ s * advGapInf M π π' s - dinf M π' s₀ s * advGapInf M π π' s
          = (dinf M π s₀ s - dinf M π' s₀ s) * advGapInf M π π' s :=
      fun s _ => by ring
    rw [Finset.sum_congr rfl this]
    ring
  -- bound the error
  have hbound : |trpoSurrogate M π π' s₀ - Vinf M π' s₀|
      ≤ (2 * tvMax π π' * (M.γ / (1 - M.γ) ^ 2)) * (2 * tvMax π π' * ε) := by
    rw [hgap]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hb : ∀ s ∈ (univ : Finset S),
        |(dinf M π s₀ s - dinf M π' s₀ s) * advGapInf M π π' s|
          ≤ |dinf M π' s₀ s - dinf M π s₀ s| * (2 * tvMax π π' * ε) := by
      intro s _
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left
        (abs_advGapInf_le M π π' hr hγ₀ hγ₁ ε hε s) (abs_nonneg _)
    refine le_trans (Finset.sum_le_sum hb) ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (dinf_l1_le M π π' hγ₀ hγ₁ s₀)
      (by positivity)
  -- unwind
  have hle : trpoSurrogate M π π' s₀ - Vinf M π' s₀
      ≤ (2 * tvMax π π' * (M.γ / (1 - M.γ) ^ 2)) * (2 * tvMax π π' * ε) :=
    le_trans (le_abs_self _) hbound
  have hconst : (2 * tvMax π π' * (M.γ / (1 - M.γ) ^ 2)) * (2 * tvMax π π' * ε)
      = 4 * M.γ * ε / (1 - M.γ) ^ 2 * tvMax π π' ^ 2 := by
    field_simp
    ring
  rw [hconst] at hle
  linarith
