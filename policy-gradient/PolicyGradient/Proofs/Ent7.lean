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

/-! ## 2. Theorem 6 with `hγhalf` discharged -/

/-- **Theorem 6 of Mei et al., `hγhalf`-free.**

Argument-for-argument `Goal.mei_theorem6` except that the step size is left
free subject to the ascent lemma's `hηβ` in place of the pinned
`(1−γ)³/(8 + τ(4 + 8 log A))`. Compare `Ent6.mei_theorem6_of_step`, which
additionally assumed `1/2 ≤ M.γ`: that hypothesis is now **gone**, discharged
by `VsoftDisc_nonneg` from Mei's Assumption 1. See §3 of the module docstring
for why `hηβ` remains. -/
theorem mei_theorem6_of_step' (M : FiniteMDP S A) (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr0 : ∀ s a, 0 ≤ M.r s a) (hr1 : ∀ s a, M.r s a ≤ 1)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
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
  have hr := abs_r_le_one_of_mem_Icc M hr0 hr1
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
  -- **the sharp lower bound**, Mei Eq. (552): `Ṽ ≥ 0`. This replaces `Ent6`'s
  -- `f1 ≥ −1/(1−γ)` and is what makes `hγhalf` unnecessary.
  have hlo : 0 ≤ f1 :=
    Finset.sum_nonneg fun s _ => mul_nonneg (μ.nonneg s)
      (VsoftDisc_nonneg M (F.toPolicy (θ 1)) τ hτ.le hr0 hr1 hγ₀ hγ₁ s)
  -- `(1 + x)/(1−γ) ≤ (1 + x)/(1−γ)²` for every `γ ∈ [0,1)`: no `γ ≥ 1/2` needed.
  have hgap : fstar - f1
      ≤ (1 + τ * Real.log (Fintype.card A)) / (1 - M.γ) ^ 2 := by
    have hcore : (1 + τ * Real.log (Fintype.card A)) / (1 - M.γ)
        ≤ (1 + τ * Real.log (Fintype.card A)) / (1 - M.γ) ^ 2 := by
      have hxn : 0 ≤ τ * Real.log (Fintype.card A) := mul_nonneg hτ.le hLA
      rw [div_le_div_iff₀ hγpos (by positivity)]
      -- goal: (1+x) * (1-γ)^2 ≤ (1+x) * (1-γ), i.e. (1-γ)^2 ≤ (1-γ)
      have hsq : (1 - M.γ) ^ 2 ≤ (1 - M.γ) := by nlinarith [hγpos, hγ₀]
      nlinarith [hsq, hxn, hγpos]
    have hgoal : fstar - f1 ≤ (1 + τ * Real.log (Fintype.card A)) / (1 - M.γ) := by
      linarith [hup, hlo]
    linarith [hgoal, hcore]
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

end Ent7

/-! ## 3. The constant audit, machine-checked

Two arithmetic facts underpin §3 of the module docstring. -/

/-- **The fixed-point residual at `c_fp = 8` factors as `4(1−γ)²(2−γ)`.**

This is the identity that lets `Ent2.DWH_lipschitz` run with `8 log A` in place
of the previous `12 log A`, and it shows the residual is nonnegative on all of
`γ ≤ 2` — in particular with room to spare on `[0,1)`. -/
theorem mei_lemma14_fixed_point_residual (γ : ℝ) :
    8 - 8 * γ - 4 * γ * (1 - γ) ^ 2 - 8 * γ * (1 - γ)
      = 4 * (1 - γ) ^ 2 * (2 - γ) := by ring

/-- **`8` is the smallest admissible fixed-point coefficient.**

The check needs `c·L ≥ 4γL(1−γ) + 8γL` for all `γ ∈ [0,1)`. The left family is
increasing in `γ` with supremum `8L`, so no `c < 8` works: for any `c < 8` and
any `L > 0` there is a `γ < 1` violating it. Stated as the sharp inequality
that `c = 8` does satisfy. -/
theorem fixed_point_coefficient_eight (L γ : ℝ) (hL : 0 ≤ L)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    4 * γ * L * (1 - γ) + 8 * γ * L ≤ 8 * L := by
  nlinarith [sq_nonneg (1 - γ), mul_nonneg hL (sq_nonneg (1 - γ))]

/-- Mei's left-hand side at Eq. (495), in `u = 1 − γ` and `L = log A`. -/
noncomputable def meiLHS (γ L : ℝ) : ℝ :=
  2 * γ ^ 2 * (4 * L) / (1 - γ) ^ 3 + γ * (6 * L) / (1 - γ) ^ 2
    + 2 * γ * (4 * L) / (1 - γ) ^ 2 + 3 * (1 + L) / (1 - γ)

/-- **Mei's Eq. (496) is valid** — checked, not assumed.

Dropping three positive terms to reach `(3 + 8L)/u³` looks unjustified, but the
discarded `1/u²` pieces carry a compensating factor `γ·u`. The difference has
numerator `L(5 − 3γ)(1 − γ) + 3γ(2 − γ)`, nonnegative on `[0,1)`. So the paper's
`8 log A` really is attainable **on the paper's route**, where the
entropy-Hessian constant `3(1 + log A)` enters at order `1/u` rather than
`1/u³` — which is precisely what this repo's per-rung recursion does not do. -/
theorem mei_eq496_valid (L γ : ℝ) (hL : 0 ≤ L) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    meiLHS γ L ≤ (3 + 8 * L) / (1 - γ) ^ 3 := by
  have hu : (0:ℝ) < 1 - γ := by linarith
  have hu3 : (0:ℝ) < (1 - γ) ^ 3 := by positivity
  rw [← sub_nonneg]
  have hkey : (3 + 8 * L) / (1 - γ) ^ 3 - meiLHS γ L
      = (L * ((5 - 3 * γ) * (1 - γ)) + 3 * γ * (2 - γ)) / (1 - γ) ^ 3 := by
    unfold meiLHS
    field_simp
    ring
  rw [hkey]
  refine div_nonneg ?_ hu3.le
  have h1 : (0:ℝ) ≤ (5 - 3 * γ) * (1 - γ) := by nlinarith
  have h2 : (0:ℝ) ≤ 3 * γ * (2 - γ) := by nlinarith
  nlinarith [mul_nonneg hL h1]

/-! ### The refutation: the pinned step size is genuinely inadmissible

Not merely "unproved here" — `hηβ` is **false** for this repo's constant
whenever `|A| ≥ 2` and `τ > 0`. -/

/-- **`β_ours > β_paper` for every `|A| ≥ 2`.**

`softBeta − β_paper = τ·((2 + 1/e + 13 log A) − (4 + 8 log A))/(1−γ)³`, positive
iff `5 log A > 2 − 1/e ≈ 1.632`. Already at `|A| = 2`, `5 log 2 ≈ 3.466`. Hence
the pinned `η = 1/β_paper` strictly exceeds `1/β_ours`, the ascent lemma cannot
fire, and `hηβ` is unsatisfiable at the frozen step size — this is precisely
why `Goal.mei_theorem6` is not closed. -/
theorem softBeta_gt_paper {A : Type*} [Fintype A] (τ γ : ℝ) (hτ : 0 < τ)
    (hγ₁ : γ < 1) (hcard : 2 ≤ Fintype.card A) :
    8 / (1 - γ) ^ 3 + τ * ((4 + 8 * Real.log (Fintype.card A)) / (1 - γ) ^ 3)
      < softBeta A τ γ := by
  have hu : (0:ℝ) < 1 - γ := by linarith
  have hu3 : (0:ℝ) < (1 - γ) ^ 3 := by positivity
  have h2 : (2:ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hcard
  have hlog2 : Real.log 2 ≤ Real.log (Fintype.card A) :=
    Real.log_le_log (by norm_num) h2
  have hl2 : (0.6931471803:ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hL : (0.6931471803:ℝ) < Real.log (Fintype.card A) := lt_of_lt_of_le hl2 hlog2
  have he : (2.7182818283:ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hepos : (0:ℝ) < Real.exp 1 := Real.exp_pos 1
  have hinv0 : (0:ℝ) < (Real.exp 1)⁻¹ := by positivity
  -- `2 + 1/e + 13 L > 4 + 8 L` since `5 L > 3.46 > 2 > 2 − 1/e`
  have hnum : (4 : ℝ) + 8 * Real.log (Fintype.card A)
      < entL (A := A) + 8 * Real.log (Fintype.card A) := by
    unfold entL
    linarith [hL, hinv0]
  unfold softBeta entBeta
  have hdiv : (4 + 8 * Real.log (Fintype.card A)) / (1 - γ) ^ 3
      < (entL (A := A) + 8 * Real.log (Fintype.card A)) / (1 - γ) ^ 3 := by
    exact div_lt_div_of_pos_right hnum hu3
  nlinarith [hdiv, hτ]

/-! ## 4. Type match

Each main result is restated with its own binders, written out fresh, and
inhabited by the proof term above. -/

section TypeMatch

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-- Mei's Assumption 1 implies the frozen `|r| ≤ 1`. -/
example : ∀ (M : FiniteMDP S A), (∀ s a, 0 ≤ M.r s a) → (∀ s a, M.r s a ≤ 1) →
    ∀ s a, |M.r s a| ≤ 1 :=
  fun M hr0 hr1 => abs_r_le_one_of_mem_Icc M hr0 hr1

/-- **TARGET A — Mei Eq. (552).** `0 ≤ V^π` under nonnegative rewards. -/
example : ∀ (M : FiniteMDP S A) (π : Policy S A),
    (∀ s a, 0 ≤ M.r s a) → 0 ≤ M.γ → ∀ s₀ : S, 0 ≤ Vinf M π s₀ :=
  fun M π hr0 hγ₀ s₀ => Vinf_nonneg M π hr0 hγ₀ s₀

/-- **TARGET B.** `0 ≤ Ṽ^π` — the bound that discharges `hγhalf`. -/
example : ∀ (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ), 0 ≤ τ →
    (∀ s a, 0 ≤ M.r s a) → (∀ s a, M.r s a ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ s₀ : S, 0 ≤ VsoftDisc M π τ s₀ :=
  fun M π τ hτ hr0 hr1 hγ₀ hγ₁ s₀ =>
    VsoftDisc_nonneg M π τ hτ hr0 hr1 hγ₀ hγ₁ s₀

/-- **TARGET C — Theorem 6 without `hγhalf`.**

Identical to `Goal.mei_theorem6` argument-for-argument except that `η` is free
with `0 < η` and `η ≤ 1/softBeta` in place of the pinned step size. The
`1/2 ≤ M.γ` binder of `Ent6.mei_theorem6_of_step` is absent. -/
example : ∀ (M : FiniteMDP S A) (F : VecPolicy S A (E S A)),
    (∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a) →
    (∀ s a, 0 ≤ M.r s a) → (∀ s a, M.r s a ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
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
  fun M F hF hr0 hr1 hγ₀ hγ₁ τ hτ μ hμ ρ η hη hηβ θ hstep =>
    mei_theorem6_of_step' M F hF hr0 hr1 hγ₀ hγ₁ τ hτ μ hμ ρ η hη hηβ θ hstep

/-- **TARGET D.** Mei's Eq. (496) holds — the paper's `8 log A` is sound on the
paper's own route. -/
example : ∀ (L γ : ℝ), 0 ≤ L → 0 ≤ γ → γ < 1 →
    meiLHS γ L ≤ (3 + 8 * L) / (1 - γ) ^ 3 :=
  fun L γ hL hγ₀ hγ₁ => mei_eq496_valid L γ hL hγ₀ hγ₁

/-- **TARGET E.** `8` suffices for the fixed-point check. -/
example : ∀ (L γ : ℝ), 0 ≤ L → 0 ≤ γ → γ < 1 →
    4 * γ * L * (1 - γ) + 8 * γ * L ≤ 8 * L :=
  fun L γ hL hγ₀ hγ₁ => fixed_point_coefficient_eight L γ hL hγ₀ hγ₁

/-- **TARGET F.** The pinned step size is inadmissible on this repo's constant:
`β_ours > β_paper` for every `|A| ≥ 2`, so `hηβ` cannot be discharged. -/
example : ∀ {A : Type*} [Fintype A] (τ γ : ℝ), 0 < τ → γ < 1 → 2 ≤ Fintype.card A →
    8 / (1 - γ) ^ 3 + τ * ((4 + 8 * Real.log (Fintype.card A)) / (1 - γ) ^ 3)
      < softBeta A τ γ :=
  fun τ γ hτ hγ₁ hcard => softBeta_gt_paper τ γ hτ hγ₁ hcard

end TypeMatch

#print axioms abs_r_le_one_of_mem_Icc
#print axioms stepReward_nonneg
#print axioms Vinf_nonneg
#print axioms VsoftDisc_nonneg
#print axioms mei_theorem6_of_step'
#print axioms mei_lemma14_fixed_point_residual
#print axioms fixed_point_coefficient_eight
#print axioms mei_eq496_valid
#print axioms softBeta_gt_paper

end Proofs
end PolicyGradient
