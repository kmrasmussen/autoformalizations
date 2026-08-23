
/-! ## 4. Breaking the loop at the occupancy step: uniform two-sided bounds

Header §3's loop runs through the occupancy factor `d^{(t)}_μ(s)`, which is a
functional of the whole policy.  The loop is *not* fatal if the occupancies can
be pinned between two policy-independent constants, because then the cross-state
comparison of abandoned masses is distorted by a bounded factor only.

That is exactly what the repo already supports, and it was not previously
assembled: `Proofs.mu_le_dinfDist` gives `μ s ≤ d^π_μ(s)` and
`Proofs.dinf_le_one_div` gives `d^π(s₀,s) ≤ 1/(1-γ)` — **both uniform in `π`**.
The two combine into a two-sided bound and hence into a ratio bound with
constants depending only on `μ` and `γ`. -/

omit [DecidableEq S] [DecidableEq A] [Nonempty A] in
/-- **The occupancy from a distribution is at most `1/(1-γ)`, uniformly in the
policy.**  Immediate from `dinf_le_one_div` and `∑ μ = 1`, but not previously
recorded in the `dinfDist` form the dynamics use. -/
theorem dinfDist_le_one_div (M : FiniteMDP S A) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (μ : Dist S) (s : S) :
    dinfDist M π μ s ≤ 1 / (1 - M.γ) := by
  classical
  unfold dinfDist
  calc ∑ s₀, μ s₀ * dinf M π s₀ s
      ≤ ∑ s₀, μ s₀ * (1 / (1 - M.γ)) :=
        Finset.sum_le_sum fun s₀ _ =>
          mul_le_mul_of_nonneg_left (dinf_le_one_div M hγ₀ hγ₁ π s₀ s) (μ.nonneg s₀)
    _ = 1 / (1 - M.γ) := by rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]

omit [DecidableEq S] [DecidableEq A] [Nonempty A] in
/-- **The two-sided occupancy bound, uniform in the policy.**

```
μ s ≤ d^π_μ(s) ≤ 1/(1-γ)        for every policy π and every state s.
```

Neither side mentions `π`.  Under the frozen goal's hypothesis `hμ : ∀ s, 0 < μ s`
the lower bound is strictly positive, so the occupancy never degenerates. -/
theorem dinfDist_mem_Icc (M : FiniteMDP S A) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (μ : Dist S) (s : S) :
    μ s ≤ dinfDist M π μ s ∧ dinfDist M π μ s ≤ 1 / (1 - M.γ) :=
  ⟨mu_le_dinfDist M hγ₀ hγ₁ π μ s, dinfDist_le_one_div M hγ₀ hγ₁ π μ s⟩

omit [DecidableEq S] [DecidableEq A] [Nonempty A] in
/-- **The occupancy ratio is bounded, uniformly in the policy and in time.**

For any two states `s₁, s₂` and any two policies (in particular, `π_t` at two
different times),

```
d^{π}_μ(s₁) / d^{π'}_μ(s₂) ≤ 1 / ((1-γ) · μ s₂).
```

The right-hand side depends only on `μ` and `γ` — **not on the policy**.  This
is the bound header §3 named as the single most promising missing lemma, and it
does break the loop at the occupancy step: the driving factors of
`untied_gap_increment` at two different states differ by at most a fixed
constant, so the relative decay of abandoned masses across states is a
bounded-distortion comparison rather than an unconstrained one.

What it does *not* do is make that comparison **convergent**, which is what the
direction of `c_t` actually needs; see §5. -/
theorem dinfDist_ratio_le (M : FiniteMDP S A) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π π' : Policy S A) (μ : Dist S) (hμ : ∀ s, 0 < μ s) (s₁ s₂ : S) :
    dinfDist M π μ s₁ / dinfDist M π' μ s₂ ≤ 1 / ((1 - M.γ) * μ s₂) := by
  have hγpos : 0 < 1 - M.γ := by linarith
  have hden : 0 < dinfDist M π' μ s₂ :=
    lt_of_lt_of_le (hμ s₂) (mu_le_dinfDist M hγ₀ hγ₁ π' μ s₂)
  have hnum : dinfDist M π μ s₁ ≤ 1 / (1 - M.γ) :=
    dinfDist_le_one_div M hγ₀ hγ₁ π μ s₁
  have hlow : μ s₂ ≤ dinfDist M π' μ s₂ := mu_le_dinfDist M hγ₀ hγ₁ π' μ s₂
  rw [div_le_div_iff hden (by positivity)]
  have h1 : dinfDist M π μ s₁ * ((1 - M.γ) * μ s₂) ≤ (1 / (1 - M.γ)) * ((1 - M.γ) * μ s₂) :=
    mul_le_mul_of_nonneg_right hnum (by positivity)
  have h2 : (1 / (1 - M.γ)) * ((1 - M.γ) * μ s₂) = μ s₂ := by
    field_simp
  have h3 : μ s₂ ≤ 1 * dinfDist M π' μ s₂ := by rw [one_mul]; exact hlow
  linarith [h1, h3, h2.le, h2.ge]

/-! ## 5. What the occupancy bound settles, and what it leaves

`dinfDist_ratio_le` removes the *degeneration* worry from header §3: the
occupancy weights can neither vanish nor blow up, uniformly in `t`.  So the loop

> direction of `δ_t` ⟸ direction of `c_t` ⟸ relative decay of abandoned masses
> ⟸ relative occupancies ⟸ convergence of `π_t`

is not circular *through a possibly-degenerate factor*; it is circular through a
factor confined to a fixed compact interval `[μ s, 1/(1-γ)]`.

That is a genuine reduction of the problem, and it is where this file stops.
Boundedness of the distortion is strictly weaker than convergence of it: two
sequences whose ratio is confined to `[m, M]` with `0 < m ≤ M` can still have a
ratio that oscillates in that interval forever, and an oscillating ratio of
abandoned masses gives an oscillating direction for `c_t`, hence — by `(★)` —
an oscillating direction for `δ_t`, hence a tied argmax that is not eventually
constant.  The interleaved-staircase construction of
`Conv5.argmax_not_eventually_stable` fits inside a bounded ratio window, so the
bound proved here does not by itself exclude it.

**Precise statement of what remains.**  Clause 3 of
`Conv6.softmax_policy_converges_of_tied_argmax_stable` now reduces to:

> the ratios `c_t(s₁)/c_t(s₂)` — equivalently, by `gapSource_eq_tied_sum`, the
> ratios of fixed-weight sums of abandoned masses at different states —
> **converge**, not merely stay bounded.

By `untied_gap_increment` the logarithmic derivative of an abandoned mass at `s`
is `-η d^{(t)}_μ(s) (π_t(a₀|s) A^{(t)}(s,a₀) - π_t(a|s) A^{(t)}(s,a))`, so the
log-ratio across two states is a sum of differences of such terms.  Convergence
of the ratio is exactly summability of that difference sequence.  Each term is
`O(1/t)` (the masses decay like `1/t`, header §5 of `Conv6`), so the difference
is `O(1/t)` too and the sum diverges in general — **unless the two terms cancel
to `o(1/t)`**, which is precisely a *second-order* comparison that no lemma in
the repo supplies.

So the honest summary is: the abandoned-actions route survives the occupancy
objection (§4) but dies at the same logarithm that kills routes 1 and 2 of
`Conv6` §7, now appearing one level down as the log-ratio of abandoned masses
across states.  The next attack must find a cancellation in that difference, not
a bound on it. -/
