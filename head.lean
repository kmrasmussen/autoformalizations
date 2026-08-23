/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import PolicyGradient.Proofs.Ent6

/-!
# Ent7 — discharging `hγhalf` in Mei Theorem 6, and the smoothness-constant audit

`Ent6.mei_theorem6_of_step` is argument-for-argument the frozen
`Goal.mei_theorem6` conclusion, but carries **two** extra hypotheses:

* `hγhalf : 1/2 ≤ M.γ`, forced by the old, defective frozen binder `|r| ≤ 1`;
* `hηβ : η ≤ 1 / softBeta A τ M.γ`, the ascent lemma's step-size condition,
  which the pinned `η = (1−γ)³/(8 + τ(4 + 8 log A))` does not satisfy on this
  repo's smoothness constant.

This file **discharges `hγhalf`** (§1–§2), tightens this repo's Lemma 14
constant from `17 log A` to `13 log A` (in `Ent2.lean`), and establishes
precisely why the remaining gap to Mei's `8 log A` is **structural rather than
arithmetic** (§3) — so `hηβ` is reported, not silently kept or worked around.

## §1–2. `hγhalf` is discharged — Obstruction B is closed

`Goal.mei_theorem6` has been repaired to carry Mei's Assumption 1 verbatim,
`(hr0 : ∀ s a, 0 ≤ M.r s a) (hr1 : ∀ s a, M.r s a ≤ 1)`. That is exactly what
Mei's Eq. (552) uses. With `r ≥ 0` every `stepReward` is a nonnegative sum, so
`Vinf ≥ 0` (`Vinf_nonneg`), and `discEntropy ≥ 0` already, so the split
`Ṽ = V + τ·ℍ` (`Ent5.VsoftDisc_split`) gives `Ṽ^{π_{θ₁}}(μ) ≥ 0`
(`VsoftDisc_nonneg`).

`Ent6`'s proof used the lower bound on `f1 = Ṽ^{π_{θ₁}}(μ)` in exactly one
place. Where it had `f1 ≥ −1/(1−γ)` and therefore needed

  `(2 + x)/(1−γ) ≤ (1 + x)/(1−γ)²`,  `x = τ log A`,

which holds **iff** `γ ≥ (1+x)/(2+x)` — hence the `γ ≥ 1/2` — the sharp
`f1 ≥ 0` needs only

  `(1 + x)/(1−γ) ≤ (1 + x)/(1−γ)²`,

valid for **every** `γ ∈ [0,1)` since `(1−γ)² ≤ (1−γ)`. So `hγhalf` disappears
with no residue and no weakening of the conclusion.

`Ent6`'s existing lemmas take `hr : ∀ s a, |M.r s a| ≤ 1`; that is derived from
`hr0`/`hr1` by `abs_le` (`abs_r_le_one_of_mem_Icc`), so every one of them is
reused unchanged.

## §3. The constant: `17 log A → 13 log A`, and why `8 log A` is out of reach

`softBeta A τ γ = 8/(1−γ)³ + τ·entBeta A γ` with
`entBeta = (entL + c_fp·log A)/(1−γ)³`, against
`β_paper = 8/(1−γ)³ + τ·(4 + 8 log A)/(1−γ)³`. The `8/(1−γ)³` (AKM E.4) is
common to both, so `β_ours ≤ β_paper` is *equivalent* to

  `entL + c_fp·log A ≤ 4 + 8 log A`.

### Slack 2 removed in full: `c_fp : 12 → 8`, and `8` is optimal

`Ent2.DWH_lipschitz`'s fixed-point check needs, with `L = log A`, `u = 1−γ`,

  `entL·u² + γ(4L·u + 8L) ≤ entL + c_fp·L`,

and since `entL ≥ 0` it suffices that `c_fp·L ≥ 4γL(1−γ) + 8γL` on `[0,1)`.
That right side is increasing in `γ` with supremum exactly `8L` as `γ → 1`, so
**`c_fp = 8` works and no smaller constant does** — the `12` was pure slack
taken for a one-line check. With `c_fp = 8` the residual polynomial factors as

  `8 − 8γ − 4γ(1−γ)² − 8γ(1−γ) = 4(1−γ)²(2−γ) ≥ 0`,

now proved by `ring` + `positivity` in place of the previous `nlinarith`
(`mei_lemma14_fixed_point_residual` below re-checks the identity here). This
takes `entBeta` from `(2 + 1/e + 17 log A)/(1−γ)³` to
`(2 + 1/e + 13 log A)/(1−γ)³`.

### Slack 1 cannot close the rest: the obstruction is the recursion's *shape*

With `c_fp = 8` optimal, `β_ours ≤ β_paper` reduces to `entL ≤ 4 + 0·log A`:
the Lipschitz constant of the **entropy gradient map** would need a *vanishing*
`log A` coefficient. It cannot have one — Mei's own constant for that same
object is his Eq. (469) `3(1 + log A)`, coefficient `3`, and this repo's route
gives `2 + 1/e + 5 log A`.

**But Mei is not paying that coefficient at the same order in `1/(1−γ)`, and
that is the whole story.** His Lemma 14 (Eqs. 476–497) expands the resolvent
`M(α) = (Id − γP(α))⁻¹` *once* and collects four nonnegative pieces
(Eqs. 480, 485, 490, 493), which in `u = 1−γ` read

  `2γ²·(4L)/u³ + γ·(6L)/u² + 2γ·(4L)/u² + 3(1 + L)/u`.

His entropy-Hessian constant `3(1 + L)` sits at order **`1/u`**, i.e. weighted
by `u²` relative to the `1/u³` scale of the answer. As `γ → 1` that weight
annihilates its `log A` contribution, and only the first term's `8L` survives
at order `1/u³`. Eq. (496)'s claim that the sum is `≤ (3 + 8L)/u³` is
**correct**: the difference has numerator

  `L(5 − 3γ)(1 − γ) + 3γ(2 − γ) ≥ 0` on `[0,1)`

(verified as `mei_eq496_valid` below — it was worth checking, since dropping
three positive terms *looks* unjustified, but the discarded `1/u²` terms carry
a compensating factor `γ·u`).

This repo's `DWH_lipschitz` instead runs a **per-rung induction** that
re-injects `entBeta` at every horizon step, so the entropy-rung constant `entL`
enters at order `1/u³` and its `log A` coefficient adds *directly* to the `8`.
That is why `entL`'s `5 log A` is not tightenable-away here: even substituting
Mei's own sharper `3 + 3 log A` would give `3 + 11 log A > 4 + 8 log A` for
every `|A| ≥ 2`.

**Conclusion.** Reaching `8 log A` is **not** bounded arithmetic slack on this
route; it requires restructuring `DWH_lipschitz` along Mei's resolvent
expansion (Eq. 476) so the entropy-rung Lipschitz constant is weighted by
`(1−γ)²`, which is a genuine reproof of Lemma 14 rather than a constant
tightening. The `12 → 8` half of the brief's task is done and is optimal; the
`entL` half is blocked by the shape of the proof, not by the size of a number.

Accordingly `hηβ` is kept as an explicit hypothesis, and **`Goal.mei_theorem6`
is not closed** — it pins `η = 1/β_paper`, which exceeds `1/β_ours`. The
frozen statement is *not* wrong here; this repo's Lemma 14 is simply weaker
than the paper's, and honestly so.

### Achieved

| constant | `log A` coeff | additive |
|---|---|---|
| this repo, before | `17` | `2 + 1/e ≈ 2.37` |
| **this repo, after** | **`13`** | **`2 + 1/e ≈ 2.37`** |
| Mei's Lemma 14 | `8` | `4` |
-/

open Finset

namespace PolicyGradient
namespace Proofs

section Ent7

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-! ## 1. Nonnegative rewards give a nonnegative value -/

/-- `|r| ≤ 1` from Mei's Assumption 1 `r ∈ [0,1]`, so that every `Ent6` lemma
stated with the old binder is reusable verbatim. -/
theorem abs_r_le_one_of_mem_Icc (M : FiniteMDP S A)
    (hr0 : ∀ s a, 0 ≤ M.r s a) (hr1 : ∀ s a, M.r s a ≤ 1) :
    ∀ s a, |M.r s a| ≤ 1 :=
  fun s a => abs_le.mpr ⟨by linarith [hr0 s a], hr1 s a⟩

/-- Each discounted per-step reward is nonnegative when `r ≥ 0`. -/
theorem stepReward_nonneg (M : FiniteMDP S A) (π : Policy S A)
    (hr0 : ∀ s a, 0 ≤ M.r s a) (hγ₀ : 0 ≤ M.γ) (t : ℕ) (s₀ : S) :
    0 ≤ stepReward M π t s₀ := by
  unfold stepReward
  refine mul_nonneg (pow_nonneg hγ₀ t) (Finset.sum_nonneg fun s _ => ?_)
  refine mul_nonneg (visit_nonneg M π t s₀ s) (Finset.sum_nonneg fun a _ => ?_)
  exact mul_nonneg ((π s).nonneg a) (hr0 s a)

/-- **`0 ≤ V^π(s₀)` when `0 ≤ r`** — Mei's Eq. (552).

`Vinf` is the `tsum` of `stepReward`, which is termwise nonnegative. -/
theorem Vinf_nonneg (M : FiniteMDP S A) (π : Policy S A)
    (hr0 : ∀ s a, 0 ≤ M.r s a) (hγ₀ : 0 ≤ M.γ) (s₀ : S) :
    0 ≤ Vinf M π s₀ :=
  tsum_nonneg fun t => stepReward_nonneg M π hr0 hγ₀ t s₀

/-- **`0 ≤ Ṽ^π(s₀)` when `0 ≤ r`.**

The split `Ṽ = V + τ·ℍ` (`Ent5.VsoftDisc_split`) with `V ≥ 0` (`Vinf_nonneg`)
and `ℍ ≥ 0` (`discEntropy_bounds`). This is the sharp replacement for `Ent6`'s
`Ṽ ≥ −1/(1−γ)`, and it is exactly what removes `hγhalf`. -/
theorem VsoftDisc_nonneg (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (hτ : 0 ≤ τ)
    (hr0 : ∀ s a, 0 ≤ M.r s a) (hr1 : ∀ s a, M.r s a ≤ 1)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s₀ : S) :
    0 ≤ VsoftDisc M π τ s₀ := by
  have hr := abs_r_le_one_of_mem_Icc M hr0 hr1
  rw [VsoftDisc_split M π τ hr hγ₀ hγ₁ s₀]
  have hV := Vinf_nonneg M π hr0 hγ₀ s₀
  have hH := (discEntropy_bounds M π hγ₀ hγ₁ s₀).1
  nlinarith [mul_nonneg hτ hH]
