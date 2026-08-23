
/-! ## 7. The bounded regime, and the final reduction

§6(c) removes the diverging case, so everything now sits in the regime where
`g_t = θ_t(s,a₀) - θ_t(s,b)` is **bounded**.  That regime is much more rigid
than the general one, and this section records exactly how rigid, because it is
where any future proof must work.

If `|g_t| ≤ K` then `π_t(a₀|s)/π_t(b|s) = exp g_t ∈ [e^{-K}, e^{K}]`, so the two
tied masses are comparable; and since the mass on `Z` tends to `1`, both are
bounded **away from zero**.  `Resid.tendsto_pi_adv_zero` then upgrades from
`π_t(a|s)A^{(t)}(s,a) → 0` to `A^{(t)}(s,a) → 0` *individually* for both tied
actions — the advantages themselves vanish, not merely their mass-weighted
versions.

`bounded_gap_forces_comparable_mass` proves the comparability.  Together with
§5 and §6 the final position is:

> `g_t` is bounded, its increments are `η d^{(t)}_μ(s)(p_tα_t - q_tβ_t)` with
> `p_t, q_t` bounded away from `0` and `1`, `d^{(t)}_μ(s) ∈ [μ s, 1/(1-γ)]`,
> `α_t, β_t → 0`, and `∑_t (p_tα_t - q_tβ_t)² < ∞`.  Show `g_t` converges.

Every hypothesis in that list is now proved.  What is missing is a reason why
the *signed* series `∑_t (p_tα_t - q_tβ_t)` converges, and the list above is
consistent with it diverging: take `p_tα_t - q_tβ_t = 1/t`.  So the missing
ingredient is not any further estimate of the individual factors — all of them
are pinned — but a **cancellation between consecutive terms**, i.e. exactly the
Abel decomposition `Conv7` §5 asks for.  This file has reduced the problem to
that single question and shown that no combination of the facts now available
answers it. -/

/-- **A bounded tied gap forces comparable tied masses.**  If the logit gap is
bounded by `K`, the mass ratio is bounded by `exp K` in both directions. -/
theorem bounded_gap_forces_comparable_mass
    (F : VecPolicy S A (EuclideanSpace ℝ (S × A)))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (θ : ℕ → EuclideanSpace ℝ (S × A)) (s : S) (a₀ b : A) (K : ℝ)
    (hbdd : ∀ t, |(θ t) (s, a₀) - (θ t) (s, b)| ≤ K) (t : ℕ) :
    (F.toPolicy (θ t) s) a₀ ≤ Real.exp K * (F.toPolicy (θ t) s) b ∧
      (F.toPolicy (θ t) s) b ≤ Real.exp K * (F.toPolicy (θ t) s) a₀ := by
  have hid : ∀ c : A, (F.toPolicy (θ t) s) c
      = Real.exp ((θ t) (s, c) - (θ t) (s, b)) * (F.toPolicy (θ t) s) b := by
    intro c; rw [hF, hF]; exact softmax_ratio (fun a' => (θ t) (s, a')) c b
  have hid' : ∀ c : A, (F.toPolicy (θ t) s) c
      = Real.exp ((θ t) (s, c) - (θ t) (s, a₀)) * (F.toPolicy (θ t) s) a₀ := by
    intro c; rw [hF, hF]; exact softmax_ratio (fun a' => (θ t) (s, a')) c a₀
  have hbp : 0 < (F.toPolicy (θ t) s) b := by rw [hF]; exact softmax_pos _ b
  have hap : 0 < (F.toPolicy (θ t) s) a₀ := by rw [hF]; exact softmax_pos _ a₀
  obtain ⟨h1, h2⟩ := abs_le.mp (hbdd t)
  constructor
  · rw [hid a₀]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h2) hbp.le
  · rw [hid' b]
    have : (θ t) (s, b) - (θ t) (s, a₀) ≤ K := by linarith
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr this) hap.le

/-- **The bounded tied masses are bounded below.**  Consequence of the previous
lemma and `π_t(a₀|s) + π_t(b|s) ≤ 1`: whichever is larger is at least half their
sum, so both exceed `(sum)/(2 exp K)`. -/
theorem bounded_gap_mass_lower
    (F : VecPolicy S A (EuclideanSpace ℝ (S × A)))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (θ : ℕ → EuclideanSpace ℝ (S × A)) (s : S) (a₀ b : A) (K : ℝ)
    (hbdd : ∀ t, |(θ t) (s, a₀) - (θ t) (s, b)| ≤ K) (t : ℕ) (m : ℝ)
    (hm : m ≤ (F.toPolicy (θ t) s) a₀ + (F.toPolicy (θ t) s) b) :
    m / (1 + Real.exp K) ≤ (F.toPolicy (θ t) s) a₀ ∧
      m / (1 + Real.exp K) ≤ (F.toPolicy (θ t) s) b := by
  obtain ⟨h1, h2⟩ := bounded_gap_forces_comparable_mass F hF θ s a₀ b K hbdd t
  have hE : (0:ℝ) < Real.exp K := Real.exp_pos K
  have hden : (0:ℝ) < 1 + Real.exp K := by linarith
  constructor
  · rw [div_le_iff₀ hden]
    nlinarith [h2, hm]
  · rw [div_le_iff₀ hden]
    nlinarith [h1, hm]
