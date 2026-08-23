
/-! ## 3. Mei's Lemma 16 — the uniform floor along the ascent trajectory

**VERBATIM, Mei et al. (arXiv:2005.06392), Lemma 16:**

> **Lemma 16.** Using Algorithm 1 with the entropy regularized objective, we
> have `c := inf_{t≥1} min_{s,a} π_{θ_t}(a|s) > 0`.

**The proof here is NOT Mei's.** Mei's route (Eqs. 541–568) argues by
contradiction through a *limit* policy `π_{θ_∞}`: it writes "Suppose
`π_{θ_t}(a|s) → π_{θ_∞}(a|s)`" and then analyses the sets `A₀(s)`, `A₊(s)`.
That convergence is asserted, not proved — the iterates live in an unbounded
`ℝ^{S×A}` and nothing in the paper rules out non-convergence — so the argument
is not formalizable as written.

What follows is a **direct barrier argument** giving an *explicit* `c`, with no
limit and no contradiction. Two structural facts drive it:

* **The logits at a state have an invariant sum.** By Lemma 10
  (`dVsoftDist_single`) the gradient coordinate at `(s,a)` is
  `d_μ(s)·π(a|s)·Ã(s,a)`, and `∑_a π(a|s)·Ã(s,a) = 0` (`sum_advSoft_self`,
  Mei's Eqs. 558–560). So `∑_a θ_t(s,a)` never moves.
* **A vanishing probability has a non-negative gradient.** `Ã(s,a) =
  Q̃(s,a) − τ log π(a|s) − Ṽ(s)`, and `|Q̃|, |Ṽ|` are bounded, so once
  `−τ log π(a|s)` exceeds that bound the coordinate `θ(s,a)` cannot decrease.
  This is Mei's Eqs. (548)–(551), used **without** passing to a limit.

Centering the logits (`centLogit`, legitimate because the sum is invariant),
the second fact says the centred coordinate is non-decreasing below the level
`−Kadv/τ`, so it can never fall more than one step's worth below that level;
one step is bounded because `π(a|s)·|Ã(s,a)|` is bounded **uniformly**
(`π·|τ log π| ≤ τ/e`, `neg_mul_log_le_inv_e`). The invariant sum then converts
a floor on each centred coordinate into a ceiling on the largest, and hence
into the probability floor. -/

section Lemma16

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-- `Kq := 1 + γ·B` bounds `|Q̃^π|` for every `π`. -/
noncomputable def softQBound (A : Type*) [Fintype A] (τ γ : ℝ) : ℝ :=
  1 + γ * softValBound A τ γ

/-- `Kadv := Kq + B`. Then `Ã^π(s,a) ≥ −Kadv − τ·log π(a|s)`, so once
`π(a|s) ≤ exp(−Kadv/τ)` the soft advantage is non-negative. -/
noncomputable def softAdvBound (A : Type*) [Fintype A] (τ γ : ℝ) : ℝ :=
  softQBound A τ γ + softValBound A τ γ

/-- `K₂ := Kadv + τ/e` bounds `π(a|s)·|Ã^π(s,a)|` uniformly. -/
noncomputable def softStepBound (A : Type*) [Fintype A] (τ γ : ℝ) : ℝ :=
  softAdvBound A τ γ + τ * (Real.exp 1)⁻¹

theorem softQBound_nonneg (τ γ : ℝ) (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    0 ≤ softQBound A τ γ := by
  have := softValBound_nonneg (S := S) (A := A) τ γ hτ hγ₁
  unfold softQBound; nlinarith

theorem softAdvBound_nonneg (τ γ : ℝ) (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    0 ≤ softAdvBound A τ γ := by
  have h1 := softValBound_nonneg (S := S) (A := A) τ γ hτ hγ₁
  have h2 := softQBound_nonneg (S := S) (A := A) τ γ hτ hγ₀ hγ₁
  unfold softAdvBound; linarith

/-- `|Q̃^π(s,a)| ≤ softQBound`, for every policy `π`. -/
theorem abs_QsoftDisc_le' (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (hτ : 0 ≤ τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) (a : A) :
    |QsoftDisc M π τ s a| ≤ softQBound A τ M.γ := by
  have hexp : |∑ s', (M.P s a) s' * VsoftDisc M π τ s'| ≤ softValBound A τ M.γ := by
    calc |∑ s', (M.P s a) s' * VsoftDisc M π τ s'|
        ≤ ∑ s', |(M.P s a) s' * VsoftDisc M π τ s'| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s', (M.P s a) s' * softValBound A τ M.γ := by
          refine Finset.sum_le_sum fun s' _ => ?_
          rw [abs_mul, abs_of_nonneg ((M.P s a).nonneg s')]
          exact mul_le_mul_of_nonneg_left
            (abs_VsoftDisc_le M π τ hτ hr hγ₀ hγ₁ s') ((M.P s a).nonneg s')
      _ = softValBound A τ M.γ := by
          rw [← Finset.sum_mul, (M.P s a).sum_eq_one, one_mul]
  unfold QsoftDisc softQBound
  calc |M.r s a + M.γ * ∑ s', (M.P s a) s' * VsoftDisc M π τ s'|
      ≤ |M.r s a| + |M.γ * ∑ s', (M.P s a) s' * VsoftDisc M π τ s'| := abs_add_le _ _
    _ ≤ 1 + M.γ * softValBound A τ M.γ := by
        rw [abs_mul, abs_of_nonneg hγ₀]
        exact add_le_add (hr s a) (mul_le_mul_of_nonneg_left hexp hγ₀)

/-- **The barrier inequality — Mei's Eqs. (548)–(551).**

`Ã^π(s,a) ≥ −Kadv − τ·log π(a|s)`. In particular the soft advantage is
non-negative as soon as `τ·log π(a|s) ≤ −Kadv`. -/
theorem advSoft_ge (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (hτ : 0 ≤ τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) (a : A) :
    -softAdvBound A τ M.γ - τ * Real.log ((π s) a) ≤ advSoft M π τ s a := by
  have h1 := abs_le.mp (abs_QsoftDisc_le' M π τ hτ hr hγ₀ hγ₁ s a)
  have h2 := abs_le.mp (abs_VsoftDisc_le M π τ hτ hr hγ₀ hγ₁ s)
  unfold advSoft softAdvBound
  linarith [h1.1, h2.2]

/-- **The uniform step bound.** `π(a|s)·|Ã^π(s,a)| ≤ K₂`, using
`−x log x ≤ 1/e` to absorb the `τ log π` term even as `π(a|s) → 0`. -/
theorem abs_pi_advSoft_le (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (hτ : 0 ≤ τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (s : S) (a : A) (hpos : 0 < (π s) a) :
    |(π s) a * advSoft M π τ s a| ≤ softStepBound A τ M.γ := by
  have hle1 : (π s) a ≤ 1 := (π s).le_one a
  have h1 := abs_le.mp (abs_QsoftDisc_le' M π τ hτ hr hγ₀ hγ₁ s a)
  have h2 := abs_le.mp (abs_VsoftDisc_le M π τ hτ hr hγ₀ hγ₁ s)
  have hxlog : -((π s) a * Real.log ((π s) a)) ≤ (Real.exp 1)⁻¹ :=
    neg_mul_log_le_inv_e hpos
  have hxlog2 : (π s) a * Real.log ((π s) a) ≤ 0 := by
    have := Real.log_nonpos hpos.le hle1
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le this
  have hKq : 0 ≤ softQBound A τ M.γ := softQBound_nonneg (S := S) τ M.γ hτ hγ₀ hγ₁
  have hB : 0 ≤ softValBound A τ M.γ := softValBound_nonneg (S := S) (A := A) τ M.γ hτ hγ₁
  have hexpand : (π s) a * advSoft M π τ s a
      = (π s) a * QsoftDisc M π τ s a - τ * ((π s) a * Real.log ((π s) a))
        - (π s) a * VsoftDisc M π τ s := by unfold advSoft; ring
  rw [hexpand, abs_le]
  unfold softStepBound softAdvBound
  constructor
  · nlinarith [hpos.le, h1.1, h2.2, mul_nonneg hτ (neg_nonneg.mpr hxlog2)]
  · nlinarith [hpos.le, h1.2, h2.1, mul_le_mul_of_nonneg_left hxlog hτ]

end Lemma16
