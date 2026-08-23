/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import PolicyGradient.Proofs.Ent5
import PolicyGradient.Proofs.Mei4C
import PolicyGradient.Proofs.VecRate

/-!
# Ent6 — the soft (entropy-regularized) `c > 0` bound, and Mei Theorem 6

`Ent5.soft_lojasiewicz` (Mei's Lemma 15) takes a hypothesis
`(c : ℝ) (hc : ∀ s a, c ≤ (F.toPolicy θ s) a) (hc0 : 0 ≤ c)` — a **uniform**
lower bound on every action's probability, at every state. This file supplies
such a `c`, twice: once for the soft-optimal policy `π*_τ`, and once, uniformly
in `t`, along the entropy-regularized ascent trajectory (Mei's Lemma 16). It
then assembles Theorem 6 as far as the repo's constants allow.

## Contents

1. **`softmax_ge_of_range`** — a softmax over logits of range `≤ R` has every
   coordinate `≥ e^{−R}/|A|`. Self-contained.
2. **`softOptimalPolicy_ge`** — the explicit floor for `π*_τ`:
   `π*_τ(a|s) ≥ exp(−2(1 + γB)/τ)/|A|`, `B = (1 + τ(|A|−1))/(1−γ)`.
3. **`soft_c_positive`** — **Mei's Lemma 16**: `∃ c > 0, ∀ t s a, c ≤ π_{θ_t}(a|s)`
   along ascent at *any* step size `η ≥ 0`.
4. **`GJsoft_lipschitz`** — the entropy-regularized objective's gradient map is
   `softBeta = (8 + τ(2 + 1/e + 13 log A))/(1−γ)³`-Lipschitz.
5. **`vec_ascent_step_gain'` / `vec_geo_step` / `geo_decay_exp`** — the geometric
   rate spine, which `VecRate` does not have (it has only the `O(1/T)` one).
6. **`soft_geometric_rate_mu`** and **`mei_theorem6_of_step`** — Theorem 6.

## Lemma 16: the proof here is NOT Mei's

Mei's Eqs. (541)–(568) argue by contradiction through a *limit* policy: they
write "Suppose `π_{θ_t}(a|s) → π_{θ_∞}(a|s)`" and analyse `A₀(s)`, `A₊(s)`.
That convergence is **asserted, not proved** — the iterates live in an unbounded
`ℝ^{S×A}` and nothing in the paper rules out non-convergence — so the argument
is not formalizable as written.

What is proved here instead is a **direct barrier argument** with an explicit
`c`, no limit and no contradiction, resting on two structural facts:

* the logits at a state have an **invariant sum** (Lemma 10 plus
  `sum_advSoft_self`, i.e. Mei's Eqs. 558–560), so centring them
  (`centLogit`) is legitimate and the centred coordinates move by exactly the
  gradient increments;
* a coordinate whose probability has fallen below `exp(−Kadv/τ)` has
  **non-negative** gradient (Mei's Eqs. 548–551, used without a limit), and one
  step's displacement is bounded **uniformly** because `π·|Ã| ≤ Kadv + τ/e`
  (`neg_mul_log_le_inv_e` absorbs the `τ log π` blow-up).

An induction then floors every centred logit, and the invariant sum converts
that floor into a ceiling on the largest, hence into the probability floor
`exp(|A|·L)/|A|`.

## Theorem 6: what is closed, and what is NOT

`soft_geometric_rate_mu` proves the substance — geometric convergence of
`Ṽ*_τ(μ) − Ṽ^{π_{θ_t}}(μ)` with an explicit rate constant — from Lemma 15,
Lemma 16, Lemma 14 + AKM E.4 and Lemma 18. `mei_theorem6_of_step` delivers the
frozen conclusion verbatim. **Both carry side conditions that `Goal.mei_theorem6`
does not**, and neither is removable from this repo's current inputs:

**(A) The pinned step size is inadmissible for this repo's Lemma 14 constant.**
The ascent lemma needs `η ≤ 1/β`. Mei pins
`η = (1−γ)³/(8 + τ(4 + 8 log A)) = 1/β_paper`. Here
`β_ours = (8 + τ(2 + 1/e + 13 log A))/(1−γ)³ > β_paper` as soon as
`9 log A > 2 − 1/e ≈ 1.632`, i.e. for **every `|A| ≥ 2`**. So `η > 1/β_ours` and
the ascent lemma does not fire. Even the weaker "any improvement" range
`η < 2/β_ours` fails once `τ·log A > 8 + 5.63 τ`. This is the *inherited* `Ent2`
slack (`entL`'s `5 log A` vs Mei Eq. (469) `3(1 + log A)`, plus the optimal `8 log A`
fixed-point slack in `DWH_lipschitz`) — reported, not adjusted, per the brief.
`hηβ : η ≤ 1 / softBeta A τ M.γ` is exactly the missing side condition.

**(B) `|r| ≤ 1` is weaker than Mei's `r ∈ [0,1]`, and the frozen prefactor does
not cover the `t = 1` gap for small `γ`.** Mei's Eq. (552) uses `r(s,a₀) ≥ 0` to
get `Q̃ ≥ 0` and hence `Ṽ ≥ 0`; the frozen statement only assumes `|r| ≤ 1`, so
`Ṽ^{π_{θ_1}}(μ) ≥ −1/(1−γ)` is the best available and the `t = 1` gap is at most
`(2 + τ log A)/(1−γ)`. The frozen right-hand side at `t = 1` is
`‖1/μ‖_∞·(1 + τ log A)/(1−γ)²`, and `(2 + x)(1−γ) ≤ 1 + x` holds **iff**
`γ ≥ (1 + x)/(2 + x)` — in particular for all `x ≥ 0` when `γ ≥ 1/2`, and for no
`x` when `γ < 1/2`. Hence `hγhalf : 1/2 ≤ M.γ`.

(B) is not merely a proof artefact: the frozen statement is **false** at small
`γ`. Take `|S| = 1`, `|A| = 2`, `γ = 0`, `τ = 1`, `r = (1, −1)`, `μ = ρ` the
Dirac (so `‖1/μ‖_∞ = 1`), and `θ_0 = (−N, 0)` for large `N`. Then
`Ṽ*_τ = log(e + e^{−1}) ≈ 1.127`, the gradient at `θ_0` is `O(e^{−N})` so
`π_{θ_1} ≈ (0,1)` and `Ṽ^{π_{θ_1}} ≈ −1`, giving a `t = 1` left-hand side
`≈ 2.127` against a right-hand side `1 + log 2 ≈ 1.693`. A machine-checked
refutation would need `VsoftDisc`/`VsoftStarDisc` evaluated on that MDP plus the
gradient at `θ_0`; it is **not** carried out here — the claim is stated as an
analysis, not as a theorem.

**UPDATE (see `Proofs/Ent7.lean`).** `Goal.mei_theorem6` has since been
repaired to carry Mei's Assumption 1 verbatim (`0 ≤ r`, `r ≤ 1`), and
`Ent7.mei_theorem6_of_step'` **discharges `hγhalf`** using `Ṽ ≥ 0`
(`Ent7.VsoftDisc_nonneg`, Mei Eq. 552). The `(B)` analysis below is retained as
the record of why the *old* binder made the statement false. `hηβ` remains —
and `Ent7` §3 shows the residual gap is structural, not arithmetic slack.

**Consequence for `Goal.mei_theorem6`: it is NOT closed by this file.**
`mei_theorem6_of_step` is argument-for-argument the frozen statement plus
`hγhalf` and (`η`, `hη`, `hηβ`) in place of the pinned step size. Removing
`hηβ` needs Lemma 14 tightened to Mei's `8 log A`; removing `hγhalf` needs the
frozen statement to assume `0 ≤ r ≤ 1`, or a weaker prefactor.
-/

open Finset

namespace PolicyGradient
namespace Proofs

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-! ## 1. A softmax over a bounded range has an explicit positive floor -/

omit [DecidableEq A] in
/-- **A softmax over logits of bounded range has every coordinate `≥ e^{-R}/|A|`.**

If `w a - w a' ≤ R` for all `a, a'`, then `softmax w a ≥ exp (-R) / |A|`. -/
theorem softmax_ge_of_range (w : A → ℝ) (R : ℝ) (hR : ∀ a a', w a - w a' ≤ R)
    (a : A) : Real.exp (-R) / (Fintype.card A : ℝ) ≤ (softmax w) a := by
  classical
  have hden : (0:ℝ) < ∑ a', Real.exp (w a') := softmax_denom_pos w
  have hcard : (0:ℝ) < (Fintype.card A : ℝ) := by
    exact_mod_cast Fintype.card_pos
  -- the denominator is at most `|A| * exp (w a + R)`
  have hsum : ∑ a', Real.exp (w a') ≤ (Fintype.card A : ℝ) * Real.exp (w a + R) := by
    calc ∑ a', Real.exp (w a') ≤ ∑ _a' : A, Real.exp (w a + R) := by
          refine Finset.sum_le_sum fun a' _ => ?_
          exact Real.exp_le_exp.mpr (by linarith [hR a' a])
      _ = (Fintype.card A : ℝ) * Real.exp (w a + R) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [softmax_apply, div_le_div_iff₀ hcard hden]
  calc Real.exp (-R) * ∑ a', Real.exp (w a')
      ≤ Real.exp (-R) * ((Fintype.card A : ℝ) * Real.exp (w a + R)) := by
        exact mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = Real.exp (w a) * (Fintype.card A : ℝ) := by
        rw [Real.exp_add]; rw [show Real.exp (-R) * ((Fintype.card A : ℝ)
          * (Real.exp (w a) * Real.exp R))
          = (Real.exp (-R) * Real.exp R) * ((Fintype.card A : ℝ) * Real.exp (w a)) by ring,
          ← Real.exp_add]
        simp [mul_comm]


/-! ## 2. `π*_τ` has an explicit positive floor

`Q̃*_τ(s,a) = r(s,a) + γ ∑ P(s'|s,a) Ṽ*_τ(s')` with `|r| ≤ 1` and
`|Ṽ*_τ| ≤ (1 + τ(|A|-1))/(1-γ)` (`abs_VsoftDisc_le` at `π*_τ`), so the logits
`Q̃*_τ(s,·)/τ` lie in a band of width `2(1 + γB)/τ`, and §1 applies. -/

/-- The uniform bound on `Ṽ*_τ`: `(1 + τ(|A|-1))/(1-γ)`. -/
noncomputable def softValBound (A : Type*) [Fintype A] (τ γ : ℝ) : ℝ :=
  (1 + τ * ((Fintype.card A : ℝ) - 1)) / (1 - γ)

omit [DecidableEq S] [DecidableEq A] in
theorem softValBound_nonneg (τ γ : ℝ) (hτ : 0 ≤ τ) (hγ₁ : γ < 1) :
    0 ≤ softValBound A τ γ := by
  have h1 : (0:ℝ) ≤ (Fintype.card A : ℝ) - 1 := by
    have : (1:ℕ) ≤ Fintype.card A := Fintype.card_pos
    have : (1:ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast this
    linarith
  unfold softValBound
  apply div_nonneg (by nlinarith) (by linarith)

/-- `|Ṽ*_τ(s)| ≤ softValBound`. -/
theorem abs_VsoftOpt_le (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) :
    |VsoftOpt M τ hτ hγ₀ hγ₁ s| ≤ softValBound A τ M.γ := by
  rw [← VsoftDisc_softOptimalPolicy M τ hτ hr hγ₀ hγ₁ s]
  exact abs_VsoftDisc_le M _ τ hτ.le hr hγ₀ hγ₁ s
/-- `|Q̃*_τ(s,a)| ≤ 1 + γ · softValBound`. -/
theorem abs_QsoftOpt_le [DecidableEq S] (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) (a : A) :
    |QsoftOpt M τ hτ hγ₀ hγ₁ s a| ≤ 1 + M.γ * softValBound A τ M.γ := by
  have hexp : |∑ s', (M.P s a) s' * VsoftOpt M τ hτ hγ₀ hγ₁ s'|
      ≤ softValBound A τ M.γ := by
    calc |∑ s', (M.P s a) s' * VsoftOpt M τ hτ hγ₀ hγ₁ s'|
        ≤ ∑ s', |(M.P s a) s' * VsoftOpt M τ hτ hγ₀ hγ₁ s'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s', (M.P s a) s' * softValBound A τ M.γ := by
          refine Finset.sum_le_sum fun s' _ => ?_
          rw [abs_mul, abs_of_nonneg ((M.P s a).nonneg s')]
          exact mul_le_mul_of_nonneg_left
            (abs_VsoftOpt_le M τ hτ hr hγ₀ hγ₁ s') ((M.P s a).nonneg s')
      _ = softValBound A τ M.γ := by
          rw [← Finset.sum_mul, (M.P s a).sum_eq_one, one_mul]
  unfold QsoftOpt
  calc |M.r s a + M.γ * ∑ s', (M.P s a) s' * VsoftOpt M τ hτ hγ₀ hγ₁ s'|
      ≤ |M.r s a| + |M.γ * ∑ s', (M.P s a) s' * VsoftOpt M τ hτ hγ₀ hγ₁ s'| :=
        abs_add_le _ _
    _ ≤ 1 + M.γ * softValBound A τ M.γ := by
        rw [abs_mul, abs_of_nonneg hγ₀]
        exact add_le_add (hr s a) (mul_le_mul_of_nonneg_left hexp hγ₀)

omit [DecidableEq S] in
/-- **TARGET 1 — an explicit positive floor for the soft-optimal policy.**

`π*_τ(a|s) ≥ exp(−2(1 + γ·B)/τ)/|A|` where `B = (1 + τ(|A|−1))/(1−γ)`.

Self-contained: it needs only `|r| ≤ 1` and `0 ≤ γ < 1`. -/
theorem softOptimalPolicy_ge [DecidableEq S] (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) (a : A) :
    Real.exp (-(2 * (1 + M.γ * softValBound A τ M.γ) / τ)) / (Fintype.card A : ℝ)
      ≤ (softOptimalPolicy M τ hτ hγ₀ hγ₁ s) a := by
  rw [softOptimalPolicy]
  refine softmax_ge_of_range _ _ (fun a₁ a₂ => ?_) a
  have h1 := abs_le.mp (abs_QsoftOpt_le M τ hτ hr hγ₀ hγ₁ s a₁)
  have h2 := abs_le.mp (abs_QsoftOpt_le M τ hτ hr hγ₀ hγ₁ s a₂)
  rw [div_sub_div_same, div_le_div_iff₀ hτ hτ]
  nlinarith [h1.1, h1.2, h2.1, h2.2, hτ]

omit [DecidableEq S] [DecidableEq A] [Nonempty S] in
/-- The floor is strictly positive. -/
theorem softOptimalPolicy_floor_pos (M : FiniteMDP S A) (τ : ℝ) :
    0 < Real.exp (-(2 * (1 + M.γ * softValBound A τ M.γ) / τ))
          / (Fintype.card A : ℝ) := by
  have : (0:ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  positivity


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
  have := softValBound_nonneg (A := A) τ γ hτ hγ₁
  unfold softQBound; nlinarith

theorem softAdvBound_nonneg (τ γ : ℝ) (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    0 ≤ softAdvBound A τ γ := by
  have h1 := softValBound_nonneg (A := A) τ γ hτ hγ₁
  have h2 := softQBound_nonneg (A := A) τ γ hτ hγ₀ hγ₁
  unfold softAdvBound softQBound; nlinarith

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
  rw [show (1 + τ * ((Fintype.card A : ℝ) - 1)) / (1 - M.γ) = softValBound A τ M.γ from rfl] at h2
  have hAB : softAdvBound A τ M.γ = softQBound A τ M.γ + softValBound A τ M.γ := rfl
  unfold advSoft
  rw [hAB]
  linarith [h1.1, h2.2]

/-- **The uniform step bound.** `π(a|s)·|Ã^π(s,a)| ≤ K₂`, using
`−x log x ≤ 1/e` to absorb the `τ log π` term even as `π(a|s) → 0`. -/
theorem abs_pi_advSoft_le (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (hτ : 0 ≤ τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (s : S) (a : A) (hpos : 0 < (π s) a) :
    |(π s) a * advSoft M π τ s a| ≤ softStepBound A τ M.γ := by
  have hle1 : (π s) a ≤ 1 := by
    have := Finset.single_le_sum (f := fun b => (π s) b)
      (fun b _ => (π s).nonneg b) (mem_univ a)
    rw [(π s).sum_eq_one] at this; exact this
  have h1 := abs_le.mp (abs_QsoftDisc_le' M π τ hτ hr hγ₀ hγ₁ s a)
  have h2 := abs_le.mp (abs_VsoftDisc_le M π τ hτ hr hγ₀ hγ₁ s)
  rw [show (1 + τ * ((Fintype.card A : ℝ) - 1)) / (1 - M.γ) = softValBound A τ M.γ from rfl] at h2
  have hxlog : -((π s) a * Real.log ((π s) a)) ≤ (Real.exp 1)⁻¹ :=
    neg_mul_log_le_inv_e hpos
  have hxlog2 : (π s) a * Real.log ((π s) a) ≤ 0 := by
    have := Real.log_nonpos hpos.le hle1
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le this
  have hKq : 0 ≤ softQBound A τ M.γ := softQBound_nonneg (A := A) τ M.γ hτ hγ₀ hγ₁
  have hB : 0 ≤ softValBound A τ M.γ := softValBound_nonneg (A := A) τ M.γ hτ hγ₁
  have hexpand : (π s) a * advSoft M π τ s a
      = (π s) a * QsoftDisc M π τ s a - τ * ((π s) a * Real.log ((π s) a))
        - (π s) a * VsoftDisc M π τ s := by unfold advSoft; ring
  rw [hexpand, abs_le]
  unfold softStepBound softAdvBound
  constructor
  · nlinarith [hpos.le, h1.1, h2.2, mul_nonneg hτ (neg_nonneg.mpr hxlog2)]
  · nlinarith [hpos.le, h1.2, h2.1, mul_le_mul_of_nonneg_left hxlog hτ]

end Lemma16

/-! ### 3a. The abstract barrier lemma

Everything about the MDP has been stripped out: what remains is a statement
about a real sequence of logit vectors whose increments sum to zero and are
non-negative on any coordinate whose softmax probability has fallen below a
threshold. This is the exact combinatorial content of Mei's Eqs. (548)–(562),
with the limit argument replaced by an induction. -/

section Barrier

variable {A : Type*} [Fintype A] [Nonempty A]

/-- The logits centred at their mean. Softmax is invariant under this shift and
`∑ a, centLogit u a = 0`. -/
noncomputable def centLogit (u : A → ℝ) (a : A) : ℝ :=
  u a - (∑ a', u a') / (Fintype.card A : ℝ)

theorem sum_centLogit (u : A → ℝ) : ∑ a, centLogit u a = 0 := by
  have hK : ((Fintype.card A : ℝ)) ≠ 0 := by
    have : (0:ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
    exact ne_of_gt this
  unfold centLogit
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ hK, sub_self]

theorem softmax_centLogit (u : A → ℝ) (a : A) :
    (softmax (centLogit u)) a = (softmax u) a := by
  set c : ℝ := (∑ a', u a') / (Fintype.card A : ℝ) with hc
  have hce : ∀ b, centLogit u b = u b + (-c) := by intro b; unfold centLogit; ring
  simp only [softmax_apply, hce, Real.exp_add]
  rw [← Finset.sum_mul, mul_comm (Real.exp (u a)) (Real.exp (-c)),
    mul_comm (∑ a', Real.exp (u a')) (Real.exp (-c)),
    mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos (-c)))]
/-- A centred coordinate dominates its own softmax probability: since the
centred logits sum to zero their maximum is `≥ 0`, so the softmax denominator
is `≥ 1`. -/
theorem softmax_le_exp_centLogit (u : A → ℝ) (a : A) :
    (softmax u) a ≤ Real.exp (centLogit u a) := by
  classical
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image (univ : Finset A)
    (fun a => centLogit u a) univ_nonempty
  have hK : (0:ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  -- the max of a zero-sum family is nonnegative
  have hb0 : (0:ℝ) ≤ centLogit u b := by
    by_contra hneg
    push_neg at hneg
    have : ∑ a, centLogit u a < 0 := by
      calc ∑ a, centLogit u a ≤ ∑ _a : A, centLogit u b :=
            Finset.sum_le_sum fun a _ => hb a (mem_univ a)
        _ = (Fintype.card A : ℝ) * centLogit u b := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ < 0 := mul_neg_of_pos_of_neg hK hneg
    rw [sum_centLogit] at this; exact absurd this (lt_irrefl 0)
  have hden : (1:ℝ) ≤ ∑ a', Real.exp (centLogit u a') := by
    calc (1:ℝ) = Real.exp 0 := (Real.exp_zero).symm
      _ ≤ Real.exp (centLogit u b) := Real.exp_le_exp.mpr hb0
      _ ≤ ∑ a', Real.exp (centLogit u a') :=
          Finset.single_le_sum (f := fun a' => Real.exp (centLogit u a'))
            (fun a' _ => (Real.exp_pos _).le) (mem_univ b)
  rw [← softmax_centLogit u a, softmax_apply]
  rw [div_le_iff₀ (softmax_denom_pos _)]
  nlinarith [Real.exp_pos (centLogit u a), hden]

/-- **The abstract barrier lemma.** A logit sequence whose increments sum to
zero at each step, are bounded by `δ` in absolute value, and are non-negative on
any coordinate whose softmax probability has dropped to `≤ exp lε`, keeps every
softmax probability at or above `exp (|A| · L) / |A|`, where
`L = min (min_a centLogit (u 0) a) lε − δ`. -/
theorem centLogit_ge_of_barrier
    (u : ℕ → A → ℝ) (g : ℕ → A → ℝ) (δ lε L : ℝ)
    (hu : ∀ t a, u (t + 1) a = u t a + g t a)
    (hg0 : ∀ t, ∑ a, g t a = 0)
    (hgδ : ∀ t a, |g t a| ≤ δ)
    (hbar : ∀ t a, (softmax (u t)) a ≤ Real.exp lε → 0 ≤ g t a)
    (hL1 : ∀ a, L ≤ centLogit (u 0) a) (hL2 : L ≤ lε - δ) :
    ∀ t a, L ≤ centLogit (u t) a := by
  intro t
  induction t with
  | zero => exact hL1
  | succ n ih =>
      intro a
      have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hgδ 0 a)
      have hstep : centLogit (u (n + 1)) a = centLogit (u n) a + g n a := by
        unfold centLogit
        have hs : ∑ a', u (n + 1) a' = ∑ a', u n a' := by
          have : ∑ a', u (n + 1) a' = (∑ a', u n a') + ∑ a', g n a' := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun a' _ => hu n a'
          rw [this, hg0 n, add_zero]
        rw [hu n a, hs]; ring
      by_cases hc : centLogit (u n) a ≤ lε
      · -- the barrier is active: the coordinate cannot decrease
        have hprob : (softmax (u n)) a ≤ Real.exp lε :=
          le_trans (softmax_le_exp_centLogit (u n) a) (Real.exp_le_exp.mpr hc)
        have := hbar n a hprob
        rw [hstep]; linarith [ih a]
      · push_neg at hc
        have hgb := abs_le.mp (hgδ n a)
        rw [hstep]; linarith [hgb.1]

/-- **The probability floor.** Given a uniform lower bound `L` on every centred
logit, every softmax probability is at least `exp (|A| · L) / |A|`. -/
theorem softmax_ge_of_centLogit_ge (u : A → ℝ) (L : ℝ)
    (hL : ∀ a, L ≤ centLogit u a) (a : A) :
    Real.exp ((Fintype.card A : ℝ) * L) / (Fintype.card A : ℝ) ≤ (softmax u) a := by
  classical
  have hK : (0:ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  -- every centred logit is at most `-(|A|-1)·L`, since the family sums to zero
  have hub : ∀ b, centLogit u b ≤ -((Fintype.card A : ℝ) - 1) * L := by
    intro b
    have hsplit : ∑ a', centLogit u a'
        = centLogit u b + ∑ a' ∈ univ.erase b, centLogit u a' := by
      rw [← Finset.sum_erase_add _ _ (mem_univ b)]; ring
    have hrest : ((Fintype.card A : ℝ) - 1) * L
        ≤ ∑ a' ∈ univ.erase b, centLogit u a' := by
      calc ((Fintype.card A : ℝ) - 1) * L
          = ((univ.erase b).card : ℝ) * L := by
            rw [Finset.card_erase_of_mem (mem_univ b), Finset.card_univ]
            have h1 : (1:ℕ) ≤ Fintype.card A := Fintype.card_pos
            rw [Nat.cast_sub h1]; norm_num
        _ ≤ ∑ _a' ∈ univ.erase b, L := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a' ∈ univ.erase b, centLogit u a' :=
            Finset.sum_le_sum fun a' _ => hL a'
    have hz := sum_centLogit u
    rw [hsplit] at hz
    linarith
  rw [← softmax_centLogit u a, softmax_apply, div_le_div_iff₀ hK (softmax_denom_pos _)]
  have hden : ∑ a', Real.exp (centLogit u a')
      ≤ (Fintype.card A : ℝ) * Real.exp (-((Fintype.card A : ℝ) - 1) * L) := by
    calc ∑ a', Real.exp (centLogit u a')
        ≤ ∑ _a' : A, Real.exp (-((Fintype.card A : ℝ) - 1) * L) :=
          Finset.sum_le_sum fun a' _ => Real.exp_le_exp.mpr (hub a')
      _ = (Fintype.card A : ℝ) * Real.exp (-((Fintype.card A : ℝ) - 1) * L) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hkey : Real.exp ((Fintype.card A : ℝ) * L)
      * ((Fintype.card A : ℝ) * Real.exp (-((Fintype.card A : ℝ) - 1) * L))
      = Real.exp L * (Fintype.card A : ℝ) := by
    rw [show Real.exp ((Fintype.card A : ℝ) * L)
        * ((Fintype.card A : ℝ) * Real.exp (-((Fintype.card A : ℝ) - 1) * L))
      = (Real.exp ((Fintype.card A : ℝ) * L)
          * Real.exp (-((Fintype.card A : ℝ) - 1) * L)) * (Fintype.card A : ℝ) by ring,
      ← Real.exp_add]
    congr 2
    ring
  calc Real.exp ((Fintype.card A : ℝ) * L) * ∑ a', Real.exp (centLogit u a')
      ≤ Real.exp ((Fintype.card A : ℝ) * L)
          * ((Fintype.card A : ℝ) * Real.exp (-((Fintype.card A : ℝ) - 1) * L)) :=
        mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le
    _ = Real.exp L * (Fintype.card A : ℝ) := hkey
    _ ≤ Real.exp (centLogit u a) * (Fintype.card A : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hL a)) hK.le

end Barrier

/-! ### 3b. Instantiating the barrier at entropy-regularized softmax ascent -/

section Lemma16Main

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

omit [Nonempty S] [Nonempty A] in
/-- A gradient's coordinate is the derivative applied to the coordinate vector.
(Local copy of `G9b.gradient_coord`, which is not in this file's import chain.) -/
theorem grad_coord (f : E S A → ℝ) (θ : E S A) (p : S × A) :
    (gradient f θ) p = fderiv ℝ f θ (EuclideanSpace.single p (1:ℝ)) := by
  have h := inner_gradient_left (𝕜 := ℝ) (f := f) (x := θ)
      (y := (EuclideanSpace.single p (1:ℝ) : E S A))
  rw [← h, EuclideanSpace.inner_single_right]
  simp

/-- **Lemma 10 in coordinates, on the gradient (not the `fderiv`).**

`∂Ṽ^{π_θ}(μ)/∂θ(s,a) = d^{π_θ}_μ(s)·π_θ(a|s)·Ã^{π_θ}(s,a)`. -/
theorem gradient_VsoftDist_coord (M : FiniteMDP S A) (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 ≤ τ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (θ : E S A) (s : S) (a : A) :
    (gradient (fun w => VsoftDist M (F.toPolicy w) τ μ) θ) (s, a)
      = dinfDist M (F.toPolicy θ) μ s
        * ((F.toPolicy θ s) a * advSoft M (F.toPolicy θ) τ s a) := by
  rw [grad_coord]
  rw [(hasFDerivAt_VsoftDist M F hF τ hτ hr hγ₀ hγ₁ μ θ).fderiv]
  exact dVsoftDist_single M F hF τ hτ hr hγ₀ hγ₁ μ θ s a

/-- `d^π_μ(s) ≤ 1/(1−γ)`. -/
theorem dinfDist_le_one_div_ent6 (M : FiniteMDP S A) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (μ : Dist S) (s : S) : dinfDist M π μ s ≤ 1 / (1 - M.γ) := by
  unfold dinfDist
  calc ∑ s₀, μ s₀ * dinf M π s₀ s ≤ ∑ s₀, μ s₀ * (1 / (1 - M.γ)) :=
        Finset.sum_le_sum fun s₀ _ =>
          mul_le_mul_of_nonneg_left (dinf_le_one_div M hγ₀ hγ₁ π s₀ s) (μ.nonneg s₀)
    _ = 1 / (1 - M.γ) := by rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]

end Lemma16Main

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
    dinfDist_le_one_div_ent6 M hγ₀ hγ₁ _ μ s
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
      try ring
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
    show 0 ≤ η * (gradient f (θ t)) (s, a)
    rw [hgrad t a]
    exact mul_nonneg hη (mul_nonneg (hdnn t) (mul_nonneg (hpolpos t a).le hadv))
  -- assemble
  have hcent := centLogit_ge_of_barrier u g δ lε L hurec hgsum hgδ hbar hL1 (by
    simpa [hδ, hlε] using hL2)
  intro t a
  rw [hpol t a]
  exact softmax_ge_of_centLogit_ge (u t) L (hcent t) a


/-- **MEI'S LEMMA 16 — `c := inf_{t≥1} min_{s,a} π_{θ_t}(a|s) > 0`.**

VERBATIM:

> **Lemma 16.** Using Algorithm 1 with the entropy regularized objective, we
> have `c := inf_{t≥1} min_{s,a} π_{θ_t}(a|s) > 0`.

Stated as `∃ c, 0 < c ∧ ∀ t s a, c ≤ π_{θ_t}(a|s)` — an existential positive
uniform floor, which is the form `Ent5.soft_lojasiewicz` consumes. The bound
holds for **all** `t ≥ 0`, not just `t ≥ 1`.

The step size `η` is an arbitrary non-negative real: nothing about Mei's
specific `η = (1−γ)³/(8 + τ(4 + 8 log A))` is used, only that the step is a
non-negative multiple of the gradient. -/
theorem soft_c_positive (M : FiniteMDP S A) (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 < τ) (hr : ∀ s a, |M.r s a| ≤ 1)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (η : ℝ) (hη : 0 ≤ η)
    (θ : ℕ → E S A)
    (hstep : ∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => VsoftDist M (F.toPolicy w) τ μ) (θ t)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t s a, c ≤ (F.toPolicy (θ t) s) a := by
  classical
  -- the smallest initial centred logit
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image (univ : Finset (S × A))
    (fun p => centLogit (fun a' => θ 0 (p.1, a')) p.2) univ_nonempty
  set L0 : ℝ := centLogit (fun a' => θ 0 (p.1, a')) p.2 with hL0
  set Lb : ℝ := -softAdvBound A τ M.γ / τ
                  - η * (softStepBound A τ M.γ / (1 - M.γ)) with hLb
  set L : ℝ := min L0 Lb with hLdef
  refine ⟨Real.exp ((Fintype.card A : ℝ) * L) / (Fintype.card A : ℝ), ?_, ?_⟩
  · have : (0:ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
    positivity
  · intro t s a
    refine lemma16_state M F hF τ hτ hr hγ₀ hγ₁ μ η hη θ hstep s L ?_ ?_ t a
    · intro a'
      exact le_trans (min_le_left _ _) (hp (s, a') (mem_univ _))
    · exact min_le_right _ _
end Lemma16Final

/-! ## 4. Smoothness of the entropy-regularized objective `Ṽ^{π_θ}(μ)`

`Ṽ = V + τ·ℍ` (`Ent5.VsoftDisc_split`), so the derivative of `θ ↦ Ṽ^{π_θ}(μ)` is
`GJ + τ·(∑_s μ(s)·Hinf)` and its Lipschitz constant is the sum of the two
constants: `8/(1−γ)³` from `Mei4C.GJ_lipschitz` (AKM Lemma E.4) and `τ·entBeta`
from `Ent3.Hinf_lipschitz` (Lemma 14).

**THE CONSTANT DISCREPANCY, AND WHY IT BLOCKS THEOREM 6.**

The constant obtained is

  `softBeta A τ γ = (8 + τ·(2 + 1/e + 13 log A))/(1−γ)³`,

whereas Mei's Theorem 6 pins the step size at `η = (1−γ)³/(8 + τ(4 + 8 log A))`
— that is, at `1/β_paper` with `β_paper = (8 + τ(4 + 8 log A))/(1−γ)³`. The
ascent lemma (`VecRate.vec_ascent_step_gain`, Mei's Lemma 18) needs
`η ≤ 1/β`, and here

  `1/β_ours ≤ η = 1/β_paper  ⟺  β_paper ≤ β_ours  ⟺  4 + 8 log A ≤ 2 + 1/e + 13 log A`

which is **false in the direction we need**: `β_paper < β_ours` whenever
`9 log A > 2 − 1/e ≈ 1.632`, i.e. whenever `|A| ≥ 2`. So the frozen `η` is
*larger* than `1/β_ours`, and the ascent lemma does not apply. Even the weaker
"any improvement at all" range `η < 2/β_ours` fails once `τ · log A > 8 + 5.63 τ`.

This is the inherited `Ent2` slack (`entL`'s `5 log A` vs Mei's Eq. (469)
`3(1 + log A)`, plus the optimal `8 log A` fixed-point slack in `DWH_lipschitz`), not a
defect of anything in this file. It is reported, not adjusted. -/

section SoftSmooth

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-- `β` for the entropy-regularized objective: `(8 + τ·entBetaNum)/(1−γ)³`,
where `entBetaNum = 2 + 1/e + 13 log A` is this repo's Lemma 14 numerator. -/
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
    have hstep : ∀ s ∈ (univ : Finset S), HasFDerivAt
        (fun w : E S A => μ s * discEntropy M (F.toPolicy w) s)
        (μ s • Hinf M θ s) θ := by
      intro s _
      have h0 := (hasFDeriv_discEntropy M F hF hγ₀ hγ₁ θ s).const_mul (μ s)
      exact h0
    have hsum := HasFDerivAt.sum hstep
    have hfn : (∑ s ∈ (univ : Finset S), fun w : E S A => μ s * discEntropy M (F.toPolicy w) s)
        = fun w : E S A => ∑ s, μ s * discEntropy M (F.toPolicy w) s := by
      funext w; simp [Finset.sum_apply]
    rw [hfn] at hsum
    exact hsum
  have hkey := hV.add (HasFDerivAt.const_smul (c := τ) hH)
  have heq : (fun w : E S A => VsoftDist M (F.toPolicy w) τ μ)
      = fun w : E S A => VinfDist M (F.toPolicy w) μ
          + τ • ∑ s, μ s * discEntropy M (F.toPolicy w) s := by
    funext w
    rw [VsoftDist_split M _ τ hr hγ₀ hγ₁ μ]
    simp
  rw [heq]
  exact hkey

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

/-! ## 5. The geometric rate spine

`VecRate` supplies the `O(1/T)` spine, which pairs with a Łojasiewicz bound
`c·δ ≤ ‖∇‖`. Lemma 15 is *stronger*: `c·√δ ≤ ‖∇‖`, so `‖∇‖² ≥ c²·δ` and the
per-step decrease is **linear** in `δ`, giving a geometric rate. That spine does
not exist in the repo, so it is built here — abstractly, exactly as `VecRate`
does.

`vec_ascent_step_gain'` also generalizes `VecRate.vec_ascent_step_gain` from the
single step size `1/β` to any `η ∈ (0, 1/β]`, which is what a *pinned* step size
(as in Theorem 6) needs. -/

section GeoRate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Ascent at any step size `η ≤ 1/β`** (Mei's Lemma 18, with the step size
freed). The gain is `(η/2)·‖∇f x‖²`. -/
theorem vec_ascent_step_gain' {f : E → ℝ} {β η : ℝ} (hβ : 0 < β)
    (hη : 0 < η) (hηβ : η ≤ 1 / β)
    (hgrad : ∀ x, HasGradientAt f (gradient f x) x)
    (hsmooth : ∀ x y, ‖gradient f x - gradient f y‖ ≤ β * ‖x - y‖) (x : E) :
    f x + η / 2 * ‖gradient f x‖ ^ 2 ≤ f (x + η • gradient f x) := by
  classical
  set G : E → (E →L[ℝ] ℝ) := fun y => (InnerProductSpace.toDual ℝ E) (gradient f y) with hG
  have hd : ∀ y : E, HasFDerivAt f (G y) y := fun y => (hgrad y).hasFDerivAt
  have hlip : ∀ y z : E, ‖G y - G z‖ ≤ β * ‖y - z‖ := by
    intro y z
    have hmap : G y - G z
        = (InnerProductSpace.toDual ℝ E) (gradient f y - gradient f z) := by
      simp [hG, map_sub]
    rw [hmap, LinearIsometryEquiv.norm_map]
    exact hsmooth y z
  set g : E := gradient f x with hgdef
  set d : E := η • g with hddef
  have hdesc := sharp_descent (f := f) (G := G) (L := β) hβ.le hd hlip x d
  have hGg : (G x) g = ‖g‖ ^ 2 := by
    show ((InnerProductSpace.toDual ℝ E) g) g = ‖g‖ ^ 2
    rw [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
  have hGd : (G x) d = η * ‖g‖ ^ 2 := by rw [hddef, map_smul, smul_eq_mul, hGg]
  have hdn : ‖d‖ ^ 2 = η ^ 2 * ‖g‖ ^ 2 := by
    rw [hddef, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη.le]; ring
  rw [hGd, hdn] at hdesc
  have hβη : β * η ≤ 1 := by
    rw [le_div_iff₀ hβ] at hηβ; linarith
  have hgain : η / 2 * ‖g‖ ^ 2 ≤ η * ‖g‖ ^ 2 - β / 2 * (η ^ 2 * ‖g‖ ^ 2) := by
    nlinarith [sq_nonneg ‖g‖, hη.le, hβη]
  linarith [hdesc, hgain]

/-- **The geometric decrease step.** With a *square-root* Łojasiewicz bound
`c·√δ ≤ ‖∇f x‖`, one ascent step at size `η ≤ 1/β` contracts `δ` by the factor
`(1 − η c²/2)`. -/
theorem vec_geo_step {f : E → ℝ} {c fstar β η : ℝ} (hβ : 0 < β) (hη : 0 < η)
    (hηβ : η ≤ 1 / β) (hc : 0 ≤ c)
    (hgrad : ∀ x, HasGradientAt f (gradient f x) x)
    (hsmooth : ∀ x y, ‖gradient f x - gradient f y‖ ≤ β * ‖x - y‖) (x : E)
    (hle : f x ≤ fstar)
    (hdom : c * Real.sqrt (fstar - f x) ≤ ‖gradient f x‖) :
    fstar - f (x + η • gradient f x) ≤ (1 - η * c ^ 2 / 2) * (fstar - f x) := by
  have hasc := vec_ascent_step_gain' hβ hη hηβ hgrad hsmooth x
  have hδ : 0 ≤ fstar - f x := by linarith
  have hsq : c ^ 2 * (fstar - f x) ≤ ‖gradient f x‖ ^ 2 := by
    have h2 : 0 ≤ c * Real.sqrt (fstar - f x) :=
      mul_nonneg hc (Real.sqrt_nonneg _)
    have h3 : (c * Real.sqrt (fstar - f x)) ^ 2 ≤ ‖gradient f x‖ ^ 2 := by
      nlinarith [hdom, h2]
    have h4 : (c * Real.sqrt (fstar - f x)) ^ 2 = c ^ 2 * (fstar - f x) := by
      rw [mul_pow, Real.sq_sqrt hδ]
    linarith [h3, h4.le, h4.ge]
  nlinarith [hasc, hsq, hη.le]

/-- **Geometric decay to an exponential bound.** If `δ (t+1) ≤ q · δ t` with
`0 ≤ q ≤ 1` and `δ` non-negative, then `δ t ≤ exp(−(1−q)·(t−1)) · δ 1` for
`t ≥ 1`. -/
theorem geo_decay_exp (δ : ℕ → ℝ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hδ : ∀ t, 0 ≤ δ t) (hstep : ∀ t, δ (t + 1) ≤ q * δ t)
    (t : ℕ) (ht : 1 ≤ t) :
    δ t ≤ Real.exp (-(1 - q) * ((t : ℝ) - 1)) * δ 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  have hpow : ∀ n : ℕ, δ (n + 1) ≤ q ^ n * δ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
        calc δ (k + 1 + 1) ≤ q * δ (k + 1) := hstep (k + 1)
          _ ≤ q * (q ^ k * δ 1) := mul_le_mul_of_nonneg_left ih hq0
          _ = q ^ (k + 1) * δ 1 := by ring
  have hqe : q ≤ Real.exp (-(1 - q)) := by
    have := Real.add_one_le_exp (-(1 - q))
    linarith
  have hqpow : q ^ n ≤ Real.exp (-(1 - q) * (n : ℝ)) := by
    calc q ^ n ≤ (Real.exp (-(1 - q))) ^ n := pow_le_pow_left₀ hq0 hqe n
      _ = Real.exp (-(1 - q) * (n : ℝ)) := by
          rw [← Real.exp_nat_mul]; ring_nf
  have hcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
  rw [hcast]
  calc δ (n + 1) ≤ q ^ n * δ 1 := hpow n
    _ ≤ Real.exp (-(1 - q) * (n : ℝ)) * δ 1 :=
        mul_le_mul_of_nonneg_right hqpow (hδ 1)

end GeoRate

/-! ## 6. Mei Theorem 6, conditional on the step size being admissible

Everything Theorem 6 needs is now available *except* the compatibility of its
**pinned** step size with this repo's Lemma 14 constant — see §4. The theorem is
therefore proved with `η` free and one extra hypothesis `hηβ : η ≤ 1/β`, which
is precisely the ascent-lemma side condition Mei discharges with
`η = 1/β_paper`. Substituting Mei's `η` requires `β_ours ≤ β_paper`, which is
false here (§4). -/

section Theorem6

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-- **The soft `ρ ← μ` transfer.** `Ṽ*(ρ) − Ṽ^π(ρ) ≤ ‖1/μ‖_∞·(Ṽ*(μ) − Ṽ^π(μ))`.
Same argument as `Mei4C.VstarDist_sub_le_invMu`, over `VsoftStarDisc`. -/
theorem VsoftStar_sub_le_invMu (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (μ ρ : Dist S) (hμ : ∀ s, 0 < μ s) :
    (∑ s, ρ s * VsoftStarDisc M τ s) - (∑ s, ρ s * VsoftDisc M π τ s)
      ≤ invMuSup μ
          * ((∑ s, μ s * VsoftStarDisc M τ s) - ∑ s, μ s * VsoftDisc M π τ s) := by
  classical
  have hΔ : ∀ s, 0 ≤ VsoftStarDisc M τ s - VsoftDisc M π τ s := fun s => by
    have := VsoftDisc_le_VsoftStarDisc M τ hτ.le hr hγ₀ hγ₁ π s; linarith
  have hL : (∑ s, ρ s * VsoftStarDisc M τ s) - (∑ s, ρ s * VsoftDisc M π τ s)
      = ∑ s, ρ s * (VsoftStarDisc M τ s - VsoftDisc M π τ s) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hR : invMuSup μ
        * ((∑ s, μ s * VsoftStarDisc M τ s) - ∑ s, μ s * VsoftDisc M π τ s)
      = ∑ s, (invMuSup μ * μ s) * (VsoftStarDisc M τ s - VsoftDisc M π τ s) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hL, hR]
  refine Finset.sum_le_sum fun s _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (hΔ s)
  refine le_trans ?_ (one_le_invMuSup_mul μ hμ s)
  have h1 : ρ s ≤ ∑ x, ρ x := Finset.single_le_sum (fun x _ => ρ.nonneg x) (mem_univ s)
  rw [ρ.sum_eq_one] at h1
  exact h1

/-- The mismatch constant available at `ρ = μ` with full support:
`d^{π*_τ}_μ(s) ≤ m · d^{π_θ}_μ(s)` with `m = 1/((1−γ)·min_s μ(s))`, because
`d^π_μ ≤ 1/(1−γ)` and `μ(s) ≤ d^{π_θ}_μ(s)`. -/
theorem dinfDist_le_mul_dinfDist (M : FiniteMDP S A) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π π' : Policy S A) (μ : Dist S) (hμ : ∀ s, 0 < μ s) (s : S) :
    dinfDist M π' μ s ≤ (invMuSup μ / (1 - M.γ)) * dinfDist M π μ s := by
  have hpos : (0:ℝ) < 1 - M.γ := by linarith
  have h1 : dinfDist M π' μ s ≤ 1 / (1 - M.γ) := dinfDist_le_one_div_ent6 M hγ₀ hγ₁ π' μ s
  have h2 : μ s ≤ dinfDist M π μ s := mu_le_dinfDist M hγ₀ hγ₁ π μ s
  have h3 : (1:ℝ) ≤ invMuSup μ * μ s := one_le_invMuSup_mul μ hμ s
  have hiv : (0:ℝ) < invMuSup μ := invMuSup_pos μ hμ
  have h4 : (1:ℝ) ≤ invMuSup μ * dinfDist M π μ s := by nlinarith [h2, h3, hiv]
  have : 1 / (1 - M.γ) ≤ (invMuSup μ / (1 - M.γ)) * dinfDist M π μ s := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpos]
    linarith
  linarith


/-- `Ṽ^π(s) ≤ (1 + τ·log A)/(1−γ)` — Mei's Eqs. (541)–(544). Sharper in `A` than
`Entropy.VsoftDisc_le_bound`, which carries `τ(|A|−1)`; the `log A` form is the
one Theorem 6's constant is calibrated against. -/
theorem VsoftDisc_le_logA (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (hτ : 0 ≤ τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) :
    VsoftDisc M π τ s ≤ (1 + τ * Real.log (Fintype.card A)) / (1 - M.γ) := by
  have hpos : (0:ℝ) < 1 - M.γ := by linarith
  have hV : Vinf M π s ≤ 1 / (1 - M.γ) :=
    (le_abs_self _).trans (abs_Vinf_le M π 1 zero_le_one hr hγ₀ hγ₁ s)
  have hH := (discEntropy_bounds M π hγ₀ hγ₁ s).2
  rw [VsoftDisc_split M π τ hr hγ₀ hγ₁ s]
  have : τ * discEntropy M π s ≤ τ * (Real.log (Fintype.card A) / (1 - M.γ)) :=
    mul_le_mul_of_nonneg_left hH hτ
  have hrw : (1 + τ * Real.log (Fintype.card A)) / (1 - M.γ)
      = 1 / (1 - M.γ) + τ * (Real.log (Fintype.card A) / (1 - M.γ)) := by
    field_simp
  rw [hrw]; linarith

/-- `Ṽ*_τ(s) ≤ (1 + τ·log A)/(1−γ)` — the same bound at the supremum. -/
theorem VsoftStarDisc_le_logA (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 ≤ τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) :
    VsoftStarDisc M τ s ≤ (1 + τ * Real.log (Fintype.card A)) / (1 - M.γ) :=
  ciSup_le fun π => VsoftDisc_le_logA M π τ hτ hr hγ₀ hγ₁ s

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
  -- the raw contraction factor, clipped to `[0,1]`
  set q0 : ℝ := 1 - η * K ^ 2 / 2 with hq0def
  set q : ℝ := max q0 0 with hqdef
  have hδnn : ∀ t, 0 ≤ fstar - f (θ t) := fun t => by linarith [hfle t]
  have hcontr0 : ∀ t, fstar - f (θ (t + 1)) ≤ q0 * (fstar - f (θ t)) := by
    intro t
    rw [hstep' t]
    exact vec_geo_step hβpos hη hηβ hKpos.le hgradf hsmooth (θ t) (hfle t) (hloja t)
  have hcontr : ∀ t, fstar - f (θ (t + 1)) ≤ q * (fstar - f (θ t)) := by
    intro t
    refine le_trans (hcontr0 t) ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hδnn t)
  have hq0 : 0 ≤ q := le_max_right _ _
  have hηK : 0 < η * K ^ 2 / 2 := by positivity
  have hq1 : q ≤ 1 := by
    rw [hqdef]
    refine max_le ?_ zero_le_one
    rw [hq0def]; linarith
  have hqlt : q < 1 := by
    rw [hqdef]
    refine max_lt ?_ zero_lt_one
    rw [hq0def]; linarith
  refine ⟨1 - q, by linarith, ?_⟩
  intro t ht
  exact geo_decay_exp (fun n => fstar - f (θ n)) q hq0 hq1 hδnn hcontr t ht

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
      set x : ℝ := τ * Real.log (Fintype.card A) with hx
      have hxn : 0 ≤ x := by rw [hx]; exact mul_nonneg hτ.le hLA
      have hstep1 : (2 + x) * (1 - M.γ) ≤ 1 + x := by nlinarith [hxn, hh, hγpos]
      nlinarith [hstep1, hγpos, hxn]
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
end Theorem6

/-! ## 7. Type match

Each main result is restated here **with its own binders, written out fresh**,
and inhabited by the proof term above. A statement that had been reshaped,
weakened, or had a binder quietly dropped would fail to elaborate. -/

section TypeMatch

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-- A softmax over logits of range `≤ R` has every coordinate `≥ e^{−R}/|A|`. -/
example : ∀ (w : A → ℝ) (R : ℝ), (∀ a a', w a - w a' ≤ R) → ∀ a : A,
    Real.exp (-R) / (Fintype.card A : ℝ) ≤ (softmax w) a :=
  fun w R hR a => softmax_ge_of_range w R hR a

/-- **TARGET 1.** The soft-optimal policy has an explicit positive floor. -/
example : ∀ (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ),
    (∀ s a, |M.r s a| ≤ 1) → ∀ (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) (a : A),
    Real.exp (-(2 * (1 + M.γ * softValBound A τ M.γ) / τ)) / (Fintype.card A : ℝ)
      ≤ (softOptimalPolicy M τ hτ hγ₀ hγ₁ s) a :=
  fun M τ hτ hr hγ₀ hγ₁ s a => softOptimalPolicy_ge M τ hτ hr hγ₀ hγ₁ s a

/-- …and that floor is strictly positive. -/
example : ∀ (M : FiniteMDP S A) (τ : ℝ),
    0 < Real.exp (-(2 * (1 + M.γ * softValBound A τ M.γ) / τ))
          / (Fintype.card A : ℝ) :=
  fun M τ => softOptimalPolicy_floor_pos (S := S) M τ

/-- The abstract barrier lemma: centred logits stay above `L`. -/
example : ∀ (u : ℕ → A → ℝ) (g : ℕ → A → ℝ) (δ lε L : ℝ),
    (∀ t a, u (t + 1) a = u t a + g t a) →
    (∀ t, ∑ a, g t a = 0) →
    (∀ t a, |g t a| ≤ δ) →
    (∀ t a, (softmax (u t)) a ≤ Real.exp lε → 0 ≤ g t a) →
    (∀ a, L ≤ centLogit (u 0) a) → L ≤ lε - δ →
    ∀ t a, L ≤ centLogit (u t) a :=
  fun u g δ lε L hu hg0 hgδ hbar hL1 hL2 => centLogit_ge_of_barrier u g δ lε L
    hu hg0 hgδ hbar hL1 hL2

/-- **TARGET 2 — Mei's Lemma 16.** `c := inf_{t} min_{s,a} π_{θ_t}(a|s) > 0`. -/
example : ∀ (M : FiniteMDP S A) (F : VecPolicy S A (E S A)),
    (∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a) →
    ∀ (τ : ℝ), 0 < τ → (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (μ : Dist S) (η : ℝ), 0 ≤ η → ∀ (θ : ℕ → E S A),
    (∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => VsoftDist M (F.toPolicy w) τ μ) (θ t)) →
    ∃ c : ℝ, 0 < c ∧ ∀ t s a, c ≤ (F.toPolicy (θ t) s) a :=
  fun M F hF τ hτ hr hγ₀ hγ₁ μ η hη θ hstep =>
    soft_c_positive M F hF τ hτ hr hγ₀ hγ₁ μ η hη θ hstep

/-- The entropy-regularized objective is `softBeta`-smooth. -/
example : ∀ (M : FiniteMDP S A) (τ : ℝ), 0 ≤ τ →
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (μ : Dist S) (θ₁ θ₂ : E S A),
    ‖GJsoft M τ μ θ₁ - GJsoft M τ μ θ₂‖ ≤ softBeta A τ M.γ * ‖θ₁ - θ₂‖ :=
  fun M τ hτ hr hγ₀ hγ₁ μ θ₁ θ₂ => GJsoft_lipschitz M τ hτ hr hγ₀ hγ₁ μ θ₁ θ₂

/-- **TARGET 3a — the geometric rate at `μ`**, conditional on `η ≤ 1/β`. -/
example : ∀ (M : FiniteMDP S A) (F : VecPolicy S A (E S A)),
    (∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a) →
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (τ : ℝ), 0 < τ → ∀ (μ : Dist S), (∀ s, 0 < μ s) →
    ∀ (η : ℝ), 0 < η → η ≤ 1 / softBeta A τ M.γ →
    ∀ (θ : ℕ → E S A),
    (∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => ∑ s, μ s * VsoftDisc M (F.toPolicy w) τ s) (θ t)) →
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t →
      (∑ s, μ s * VsoftStarDisc M τ s)
          - (∑ s, μ s * VsoftDisc M (F.toPolicy (θ t)) τ s)
        ≤ Real.exp (-C * ((t : ℝ) - 1))
            * ((∑ s, μ s * VsoftStarDisc M τ s)
                - ∑ s, μ s * VsoftDisc M (F.toPolicy (θ 1)) τ s) :=
  fun M F hF hr hγ₀ hγ₁ τ hτ μ hμ η hη hηβ θ hstep =>
    soft_geometric_rate_mu M F hF hr hγ₀ hγ₁ τ hτ μ hμ η hη hηβ θ hstep

/-- **TARGET 3b — `Goal.mei_theorem6`'s conclusion**, under `hγhalf` and `hηβ`.

Compare `Goal.mei_theorem6`: identical except that `η` is free here with
`0 < η` and `η ≤ 1/softBeta` in place of the pinned
`(1−γ)³/(8 + τ(4 + 8 log A))`, and `1/2 ≤ M.γ` is assumed. See the module
docstring for why neither can be dropped from this repo's inputs. -/
example : ∀ (M : FiniteMDP S A) (F : VecPolicy S A (E S A)),
    (∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a) →
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 → (1:ℝ)/2 ≤ M.γ →
    ∀ (τ : ℝ), 0 < τ →
    ∀ (μ : Dist S), (∀ s, 0 < μ s) → ∀ (ρ : Dist S),
    ∀ (η : ℝ), 0 < η → η ≤ 1 / softBeta A τ M.γ →
    ∀ (θ : ℕ → E S A),
    (∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => ∑ s, μ s * VsoftDisc M (F.toPolicy w) τ s) (θ t)) →
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t →
      (∑ s, ρ s * VsoftStarDisc M τ s)
          - (∑ s, ρ s * VsoftDisc M (F.toPolicy (θ t)) τ s)
        ≤ invMuSup μ * ((1 + τ * Real.log (Fintype.card A)) / (1 - M.γ) ^ 2)
            * Real.exp (-C * (t - 1)) :=
  fun M F hF hr hγ₀ hγ₁ hγhalf τ hτ μ hμ ρ η hη hηβ θ hstep =>
    mei_theorem6_of_step M F hF hr hγ₀ hγ₁ hγhalf τ hτ μ hμ ρ η hη hηβ θ hstep

end TypeMatch

#print axioms softmax_ge_of_range
#print axioms softOptimalPolicy_ge
#print axioms softOptimalPolicy_floor_pos
#print axioms abs_QsoftOpt_le
#print axioms advSoft_ge
#print axioms abs_pi_advSoft_le
#print axioms sum_centLogit
#print axioms softmax_centLogit
#print axioms softmax_le_exp_centLogit
#print axioms centLogit_ge_of_barrier
#print axioms softmax_ge_of_centLogit_ge
#print axioms grad_coord
#print axioms gradient_VsoftDist_coord
#print axioms dinfDist_le_one_div_ent6
#print axioms lemma16_state
#print axioms soft_c_positive
#print axioms VsoftDist_split
#print axioms hasFDerivAt_VsoftDist_split
#print axioms GJsoft_lipschitz
#print axioms vec_ascent_step_gain'
#print axioms vec_geo_step
#print axioms geo_decay_exp
#print axioms VsoftStar_sub_le_invMu
#print axioms dinfDist_le_mul_dinfDist
#print axioms VsoftDisc_le_logA
#print axioms VsoftStarDisc_le_logA
#print axioms soft_geometric_rate_mu
#print axioms mei_theorem6_of_step
end Proofs
end PolicyGradient
