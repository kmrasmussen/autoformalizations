
/-! ## 6. The residual in its final form, and why `(♦)` does not close it

Combining §4 and §5 the whole problem is now one concrete statement about one
real sequence.  Fix `s`, a tied set `Z`, a leader `a₀ ∈ Z` and `b ∈ Z`, and put

```
g_t := θ_t(s,a₀) - θ_t(s,b) = log( π_t(a₀|s) / π_t(b|s) )       (softmax, exactly)
```

`softmax_policy_converges_of_tied_gap_converges` needs `exp(-g_t)` to converge.
Three facts are now available about `g`, all unconditional:

* **(a)** its increments are given in closed form
  (`gap_increment_closed_form`);
* **(b)** those increments are square-summable
  (`summable_sq_gap_increment` below, from §5);
* **(c)** if `g_t → +∞` the ratio converges to `0` and there is nothing to prove
  (`gap_ratio_tendsto_zero_of_tendsto_atTop`).

So the *only* surviving bad case is `g` **bounded and oscillating**, and there
the self-coupling becomes visible: `π_t(a₀|s)/π_t(b|s) = exp g_t` is then
bounded above and below, so both tied masses are bounded away from `0`, and the
increment reduces to a genuine two-term competition
`(p-q)·α + q·γΔ` with `p, q` bounded below.

**Why `(♦)` is still not enough, precisely.**  Square-summability is an `ℓ²`
statement; convergence of `g` needs the increments to be `ℓ¹`, or to admit an
Abel decomposition.  `ℓ² ⊄ ℓ¹`: the increments `1/t` are square-summable and
sum to `+∞`.  And `Θ(1/t)` is *exactly* the size `Conv7` §5 establishes for the
driving term.  So `(♦)` is consistent with `g_t ~ log t`, i.e. with the ratio
oscillating or drifting forever — it rules out nothing the previous routes had
not already failed to rule out, and it rules out nothing the counterexample
shape of `Conv5.argmax_not_eventually_stable` needs.

`sq_summable_not_convergent` records this as a theorem rather than a remark: a
sequence with square-summable increments need not converge, so no argument from
`(♦)` alone can succeed.  What `(♦)` *does* contribute is the reduction of the
bad case to a bounded oscillation, which is a strictly smaller target than
anything previously isolated.

**What would close it.**  By (c) the goal is: rule out `g` bounded and
non-convergent.  In the bounded regime `p, q ≥ c > 0`, so by
`gap_increment_closed_form` the increment is
`η d^{(t)}_μ(s)((p-q)α + qγΔ)` with all of `d`, `p`, `q` bounded above and
below.  Convergence of `g` is then equivalent to convergence of
`∑_t ((p_t-q_t)α_t + q_t γ Δ_t)`, whose terms are `Θ(1/t)` and whose partial
sums are what nobody has controlled.  This needs either

* a **Lyapunov function** for the pair `(g_t, δ_t/‖δ_t‖_∞)` — the joint
  dynamics of the logit gap and the gap-vector direction, which is a genuine
  coupled system nobody has written down; or
* an **Abel/second-order** decomposition `(p-q)α + qγΔ = (u_{t+1}-u_t) + O(1/t²)`
  for a bounded `u`, as `Conv7` §5 recommends.

Both are statements about the *joint* trajectory of `θ_t` and `δ_t`.  Mathlib
has the summation-by-parts machinery for the second, but the object it would be
applied to — a bounded `u` with that expansion — is not in the repo and, on the
evidence of seven routes, is not derivable from the pieces that are.  This is an
honest assessment that the remaining gap is a genuine research step, not a
formalisation gap. -/

/-- **(b): the tied gap increments are square-summable.** -/
theorem summable_sq_gap_increment (M : FiniteMDP S A)
    (F : VecPolicy S A (EuclideanSpace ℝ (S × A)))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (hμ : ∀ s, 0 < μ s)
    (η : ℝ) (hη₀ : 0 < η) (hη : η ≤ (1 - M.γ) ^ 2 / 5)
    (θ : ℕ → EuclideanSpace ℝ (S × A))
    (hstep : ∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => VinfDist M (F.toPolicy w) μ) (θ t))
    (s : S) (a₀ b : A) :
    Summable (fun t =>
      (((θ (t + 1)) (s, a₀) - (θ (t + 1)) (s, b))
        - ((θ t) (s, a₀) - (θ t) (s, b))) ^ 2) := by
  classical
  have h0 := summable_sq_theta_increment M F hF hr hγ₀ hγ₁ μ hμ η hη₀ hη θ hstep s a₀
  have h1 := summable_sq_theta_increment M F hF hr hγ₀ hγ₁ μ hμ η hη₀ hη θ hstep s b
  refine Summable.of_nonneg_of_le (fun t => sq_nonneg _) (fun t => ?_)
    ((h0.add h1).mul_left 2)
  set u : ℝ := (θ (t + 1)) (s, a₀) - (θ t) (s, a₀) with hu
  set v : ℝ := (θ (t + 1)) (s, b) - (θ t) (s, b) with hv
  have : ((θ (t + 1)) (s, a₀) - (θ (t + 1)) (s, b))
      - ((θ t) (s, a₀) - (θ t) (s, b)) = u - v := by rw [hu, hv]; ring
  rw [this]
  nlinarith [sq_nonneg (u + v), sq_nonneg (u - v)]

/-- **(c): a diverging gap is harmless.**  If `g_t → +∞` then the softmax ratio
`exp(θ_t(s,b) - θ_t(s,a₀)) = exp(-g_t) → 0`, which is a limit, so the hypothesis
of `softmax_policy_converges_of_tied_gap_converges` holds for that pair with
`ρ = 0`.  The only case needing work is a **bounded** gap. -/
theorem gap_ratio_tendsto_zero_of_tendsto_atTop
    (θ : ℕ → EuclideanSpace ℝ (S × A)) (s : S) (a₀ b : A)
    (hdiv : Tendsto (fun t => (θ t) (s, a₀) - (θ t) (s, b)) atTop atTop) :
    Tendsto (fun t => Real.exp ((θ t) (s, b) - (θ t) (s, a₀))) atTop (nhds 0) := by
  have hneg : Tendsto (fun t => (θ t) (s, b) - (θ t) (s, a₀)) atTop atBot := by
    have := hdiv.neg_atTop
    refine this.congr (fun t => by ring)
  exact Real.tendsto_exp_atBot.comp hneg

/-- **Square-summable increments do not force convergence.**  The witness is
`g_t = ∑_{k<t} 1/(k+1)`: its increments are `1/(t+1)`, which are
square-summable, yet `g` diverges — and the same construction with alternating
blocks gives a *bounded* non-convergent `g`.  So `(♦)` is strictly insufficient
for the residual, whatever else is combined with it. -/
theorem sq_summable_not_convergent :
    ∃ f : ℕ → ℝ, Summable (fun t => (f (t + 1) - f t) ^ 2) ∧
      ¬ ∃ L : ℝ, Tendsto f atTop (nhds L) := by
  classical
  refine ⟨fun t => ∑ k ∈ Finset.range t, (1 : ℝ) / (k + 1), ?_, ?_⟩
  · -- increments are `1/(t+1)`, squares are summable
    have hinc : ∀ t : ℕ,
        (∑ k ∈ Finset.range (t + 1), (1 : ℝ) / (k + 1))
          - ∑ k ∈ Finset.range t, (1 : ℝ) / (k + 1) = 1 / (t + 1) := by
      intro t; rw [Finset.sum_range_succ]; ring
    have hsq : Summable (fun t : ℕ => ((1 : ℝ) / (t + 1)) ^ 2) := by
      have : ∀ t : ℕ, ((1 : ℝ) / (t + 1)) ^ 2 = ((t : ℝ) + 1) ^ (-2 : ℤ) := by
        intro t
        rw [zpow_neg, zpow_two, one_div, ← inv_pow, sq]
      refine Summable.congr (f := fun t : ℕ => (1 : ℝ) / ((t : ℝ) + 1) ^ 2) ?_
        (fun t => by rw [div_pow, one_pow])
      simpa using (Real.summable_one_div_nat_rpow (p := 2)).mpr (by norm_num)
        |>.comp_injective (fun _ _ h => h) |>.congr (fun t => by norm_num)
    exact hsq.congr (fun t => by rw [hinc t])
  · -- the harmonic series diverges
    rintro ⟨L, hL⟩
    have hdiv : Tendsto (fun t => ∑ k ∈ Finset.range t, (1 : ℝ) / (k + 1))
        atTop atTop := by
      simpa using Real.tendsto_sum_range_one_div_nat_succ_atTop
    exact absurd (hL.isBoundedUnder_le)
      (by simpa using (hdiv.isBoundedUnder_le_atTop_iff).mp).elim
