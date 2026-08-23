/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import PolicyGradient.Proofs.Ent4

/-!
# Ent5 — Mei's Lemma 10: the soft (entropy-regularized) policy gradient

**THE TARGET, VERBATIM** (Mei et al., *On the Global Convergence Rates of
Softmax Policy Gradient Methods*, arXiv:2005.06392, Lemma 10, Eqs. (17)–(19);
restated at Eqs. (352)–(356)):

> **Lemma 10.** It holds that for all `(s, a)`,
> ```
> ∂Ṽ^{π_θ}(μ)/∂θ(s,a) = (1/(1−γ)) · d^{π_θ}_μ(s) · π_θ(a|s) · Ã^{π_θ}(s,a)   (17)
> ```
> where `Ã^{π_θ}(s,a)` is the "soft" advantage function defined as
> ```
> Ã^{π_θ}(s,a) := Q̃^{π_θ}(s,a) − τ log π_θ(a|s) − Ṽ^{π_θ}(s),               (18)
> Q̃^{π_θ}(s,a) := r(s,a) + γ ∑_{s'} P(s'|s,a) Ṽ^{π_θ}(s').                  (19)
> ```

## Where the paper's `1/(1−γ)` went

Mei's `d^{π_θ}_μ` is **normalized** (his Eqs. (335)–(338) carry the leading
`(1−γ)`), so his statement needs the compensating `1/(1−γ)` prefactor. This
repo's `dinf`/`dinfDist` are **unnormalized** — they sum to `1/(1−γ)`, as
`Proofs.dinf_le_one_div` witnesses and as `Infinite.lean`'s docstring on `dinf`
states. The two conventions differ by exactly that factor:

```
dinfDist M π μ s  (repo)  =  (1/(1−γ)) · d^{π_θ}_μ(s)  (Mei)
```

so `(1/(1−γ)) · d^{Mei}_μ(s) = dinfDist(repo) s`, and the prefactor is **absorbed
into `dinfDist`**. The repo statement is therefore

```
∂Ṽ^{π_θ}(μ)/∂θ(s,a) = dinfDist M π_θ μ s · π_θ(a|s) · advSoft M π_θ τ s a
```

with **no** `1/(1−γ)`. This is the same convention `Proofs.dVinfDist_single`
already uses for the unregularized Lemma 1, so Lemma 10 and Lemma 1 stay
term-for-term comparable inside this repo. Nothing is weakened or strengthened:
the identity is an equation, and the two sides are rescaled consistently.

## The route, and why it is not `perfDiffSoft`

The obvious attack — replay `Proofs.hasFDerivAt_Vinf`'s little-o decomposition
against `Proofs.perfDiffSoft` — **does not work**, and the reason is recorded in
`Entropy.lean`: `perfDiffSoft` carries an extra `τ · entGap` term, and `entGap`
is a **cross-entropy** `∑_a π'(a|s) log π(a|s)`, not a linear functional of the
soft advantage. G1's `g`/`dg` decomposition is driven by `advGapInf_eq_g_sub`,
which turns the `π'`-averaged advantage into a *difference of `g`'s at the same
`q`*. The cross-entropy term has no such form: its integrand `log π(a|s)` moves
with `θ` too, so it is not `g s q θ' − g s q θ` for any fixed `q`.

This file takes a different and considerably cleaner route: the soft value
**splits linearly**,

```
Ṽ^π(s₀)  =  V^π(s₀)  +  τ · ℍ(s₀, π)                    (`VsoftDisc_split`)
```

(both sides are the same `tsum` of `γ^t ∑_s visit(t,s₀,s) · (r̄(s) or H(π(·|s)))`,
regrouped termwise). Differentiability is then the *sum* of two derivatives that
this repo already has, each proved by its own argument:

* `Proofs.hasFDerivAt_Vinf` (G1) — the unregularized policy gradient, via the
  performance-difference little-o decomposition;
* `Proofs.hasFDeriv_discEntropy` (Ent3) — the discounted entropy, via uniform
  convergence of the finite-horizon derivatives `DWH n → Hinf`.

So the cross-entropy obstruction is dissolved rather than fought: it only ever
appeared because `perfDiffSoft` compares *two policies*, whereas differentiation
needs only *one*. The `τ · entGap` term is second-order at `θ' = θ` and never
has to be handled, because this route never forms it.

## Contents

* §1 `VsoftDisc_split` — the linear splitting of the soft value.
* §2 `dVsoftDist`, `hasFDerivAt_VsoftDisc`, `hasFDerivAt_VsoftDist` — Fréchet
  differentiability of the soft value in `θ`.
* §3 the coordinate formula — **Lemma 10** itself.
* §4 `section TypeMatch` — the results restated with their own binders.
-/

open Finset

namespace PolicyGradient
namespace Proofs

section Ent5

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-! ## 1. The soft value splits linearly

`Ṽ^π = V^π + τ·ℍ(·,π)`. Both sides are `∑_t γ^t ∑_s visit(t,s₀,s) · (…)`, and
`softRbar M π τ s = r̄(s) + τ·H(π(·|s))` splits the summand. -/

omit [DecidableEq A] [Nonempty S] [Nonempty A] in
/-- `visit` depends on the MDP only through `P`, which `zeroM` leaves alone. -/
theorem visit_zeroM (M : FiniteMDP S A) (π : Policy S A) (t : ℕ) (x s : S) :
    visit (zeroM M) π t x s = visit M π t x s := by
  induction t generalizing x s with
  | zero => rfl
  | succ k ih =>
    simp only [visit_succ, step]
    exact Finset.sum_congr rfl fun s' _ => by rw [ih x s']; rfl

/-- The discounted-entropy series is summable: it is the soft return of the
zero-reward MDP at `τ = 1`. -/
theorem summable_discEntropy_terms (M : FiniteMDP S A) (π : Policy S A)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s₀ : S) :
    Summable (fun t => M.γ ^ t * ∑ s, visit M π t s₀ s * entropy (π s)) := by
  have hzr : ∀ s a, |(zeroM M).r s a| ≤ 1 := by intro s a; simp
  have h := summable_softStepReward (zeroM M) π 1 zero_le_one hzr
    (by simpa using hγ₀) (by simpa using hγ₁) s₀
  refine h.congr (fun t => ?_)
  unfold softStepReward softRbar
  simp only [zeroM_γ]
  refine congrArg (fun z => M.γ ^ t * z) (Finset.sum_congr rfl fun s _ => ?_)
  rw [visit_zeroM]
  simp

/-- **The soft value splits: `Ṽ^π(s₀) = V^π(s₀) + τ·ℍ(s₀,π)`.**

This is the structural fact that makes Lemma 10 reachable without touching
`perfDiffSoft`'s cross-entropy term. See the file docstring. -/
theorem VsoftDisc_split (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s₀ : S) :
    VsoftDisc M π τ s₀ = Vinf M π s₀ + τ * discEntropy M π s₀ := by
  unfold VsoftDisc Vinf discEntropy
  rw [← tsum_mul_left,
    ← Summable.tsum_add (summable_stepReward M π 1 zero_le_one hr hγ₀ hγ₁ s₀)
      ((summable_discEntropy_terms M π hγ₀ hγ₁ s₀).mul_left τ)]
  refine tsum_congr fun t => ?_
  unfold softStepReward stepReward softRbar
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring


/-! ## 2. The cross-entropy cancellation, and Fréchet differentiability

This section dissolves the obstruction described in the file docstring. The
`τ · entGap` term of `perfDiffSoft` is a cross-entropy `∑_a π'(a|s) log π(a|s)`,
which is not a linear functional of the soft advantage. But **added to
`advGapSoft` it cancels the `−τ log π(a|s)` sitting inside `advSoft`**, leaving
`π'`'s *own* entropy:

```
advGapSoft(π,π',s) + τ·entGap(π,π',s)
  = ∑_a π'(a|s)·Q̃^π(s,a) − Ṽ^π(s) + τ·H(π'(·|s))          (`advGapSoft_add_entGap_eq`)
```

Every `θ'`-dependence on the right is now smooth: the first summand is `g` at the
**fixed** vector `q = Q̃^π(s,·)`, and the last is `τ·hEnt`, whose derivative
`dhEnt` Ent2 already supplies. Packaging the two as `Gsoft` puts the soft
performance difference into exactly the shape G1's little-o argument consumes. -/
omit [DecidableEq A] [Nonempty S] [Nonempty A] in
theorem advGapSoft_add_entGap_eq (M : FiniteMDP S A) (π π' : Policy S A) (τ : ℝ)
    (s : S) :
    advGapSoft M π π' τ s + τ * entGap π π' s
      = (∑ a, (π' s) a * QsoftDisc M π τ s a) - VsoftDisc M π τ s
        + τ * entropy (π' s) := by
  unfold advGapSoft entGap advSoft entropy
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun a _ => by ring :
    ∀ a ∈ (univ : Finset A),
      (π' s) a * (QsoftDisc M π τ s a - τ * Real.log ((π s) a) - VsoftDisc M π τ s)
        + τ * ((π' s) a * (Real.log ((π s) a) - Real.log ((π' s) a)))
      = (π' s) a * QsoftDisc M π τ s a - (π' s) a * VsoftDisc M π τ s
        + τ * (-((π' s) a * Real.log ((π' s) a))))]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    (π' s).sum_eq_one, one_mul, ← Finset.mul_sum]

/-- The `θ'`-dependent scalar at state `s`: `G_s(θ') = g s Q̃^π θ' + τ·hEnt(s,θ')`. -/
noncomputable def Gsoft (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (s : S)
    (t : E S A) : ℝ :=
  g (S:=S) (A:=A) s (fun a => QsoftDisc M π τ s a) t + τ * hEnt (S := S) (A := A) s t

/-- Its derivative. -/
noncomputable def dGsoft (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (s : S)
    (t : E S A) : E S A →L[ℝ] ℝ :=
  dg (S:=S) (A:=A) s (fun a => QsoftDisc M π τ s a) t + τ • dhEnt (S := S) (A := A) s t

theorem hasFDeriv_Gsoft (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (s : S)
    (t : E S A) :
    HasFDerivAt (Gsoft M π τ s) (dGsoft M π τ s t) t := by
  unfold Gsoft dGsoft
  exact (hasFDeriv_g (S:=S) (A:=A) s _ t).add
    (((hasFDeriv_hEnt (S := S) (A := A) s t)).const_mul τ)

/-- The bridge: `advGapSoft + τ entGap = Gsoft θ' - Ṽ^π(s)`. -/
theorem advGapSoft_bridge (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (θ θ' : E S A) (s : S) :
    advGapSoft M (F.toPolicy θ) (F.toPolicy θ') τ s
        + τ * entGap (F.toPolicy θ) (F.toPolicy θ') s
      = Gsoft M (F.toPolicy θ) τ s θ' - VsoftDisc M (F.toPolicy θ) τ s := by
  rw [advGapSoft_add_entGap_eq]
  unfold Gsoft g hEnt entropy
  have h1 : ∑ a, (F.toPolicy θ' s) a * QsoftDisc M (F.toPolicy θ) τ s a
      = ∑ a, (softmax (fun a' => θ' (s, a'))) a * QsoftDisc M (F.toPolicy θ) τ s a :=
    Finset.sum_congr rfl fun a _ => by rw [hF θ' s a]
  have h2 : entropy (F.toPolicy θ' s) = entropy (softmax (fun a' => θ' (s, a'))) := by
    unfold entropy
    exact congrArg Neg.neg (Finset.sum_congr rfl fun a _ => by rw [hF θ' s a])
  rw [h1]
  unfold entropy at h2
  rw [h2]
  simp only []
  ring

/-- Self-consistency: `Gsoft M π τ s θ = Ṽ^π(s)` when `π = π_θ`. -/
theorem Gsoft_self (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 ≤ τ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (θ : E S A) (s : S) :
    Gsoft M (F.toPolicy θ) τ s θ = VsoftDisc M (F.toPolicy θ) τ s := by
  have hbridge := advGapSoft_bridge M F hF τ θ θ s
  have hz1 : advGapSoft M (F.toPolicy θ) (F.toPolicy θ) τ s = 0 := by
    unfold advGapSoft
    exact sum_advSoft_self M (F.toPolicy θ) τ hτ hr hγ₀ hγ₁ s
  have hz2 : entGap (F.toPolicy θ) (F.toPolicy θ) s = 0 := by
    unfold entGap; simp
  rw [hz1, hz2] at hbridge
  linarith [hbridge]

/-- Candidate derivative of `VsoftDisc` at a start state. -/
noncomputable def dVsoft (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (θ : E S A)
    (s₀ : S) : E S A →L[ℝ] ℝ :=
  ∑ s : S, dinf M π s₀ s • dGsoft M π τ s θ

/-- The exact error decomposition, from `perfDiffSoft`. -/
theorem VsoftDisc_error_eq (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 ≤ τ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (θ θ' : E S A) (s₀ : S) :
    VsoftDisc M (F.toPolicy θ') τ s₀ - VsoftDisc M (F.toPolicy θ) τ s₀
        - dVsoft M (F.toPolicy θ) τ θ s₀ (θ' - θ)
      = (∑ s, (dinf M (F.toPolicy θ') s₀ s - dinf M (F.toPolicy θ) s₀ s)
            * (Gsoft M (F.toPolicy θ) τ s θ' - Gsoft M (F.toPolicy θ) τ s θ))
        + ∑ s, dinf M (F.toPolicy θ) s₀ s
            * ((Gsoft M (F.toPolicy θ) τ s θ' - Gsoft M (F.toPolicy θ) τ s θ)
              - dGsoft M (F.toPolicy θ) τ s θ (θ' - θ)) := by
  have hpd := perfDiffSoft M (F.toPolicy θ) (F.toPolicy θ') τ hτ hr hγ₀ hγ₁ s₀
  have hL : dVsoft M (F.toPolicy θ) τ θ s₀ (θ' - θ)
      = ∑ s, dinf M (F.toPolicy θ) s₀ s * dGsoft M (F.toPolicy θ) τ s θ (θ' - θ) := by
    unfold dVsoft
    rw [ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun s _ => by
      rw [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [hpd]
  unfold pdSoft
  rw [Finset.sum_congr rfl (fun s _ => by
    rw [advGapSoft_bridge M F hF τ θ θ' s, Gsoft_self M F hF τ hτ hr hγ₀ hγ₁ θ s] :
    ∀ s ∈ (univ : Finset S), dinf M (F.toPolicy θ') s₀ s
        * (advGapSoft M (F.toPolicy θ) (F.toPolicy θ') τ s
            + τ * entGap (F.toPolicy θ) (F.toPolicy θ') s)
      = dinf M (F.toPolicy θ') s₀ s
        * (Gsoft M (F.toPolicy θ) τ s θ' - Gsoft M (F.toPolicy θ) τ s θ))]
  rw [hL, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Gsoft_self M F hF τ hτ hr hγ₀ hγ₁ θ s]
  ring

/-! ## 3. Fréchet differentiability of the soft value

With `Gsoft` in hand the argument is `Proofs.hasFDerivAt_Vinf`'s, verbatim in
shape: the exact error splits into a term that is `O(‖t−θ‖²)` (the occupancy
moves Lipschitz-ly, and so does `Gsoft`) and a finite sum of little-o's (each
`Gsoft` is differentiable). Only the two Lipschitz constants change — `Gsoft`
carries the entropy rung, so `2B` becomes `2B_Q + 2τ log A`. -/
/-- `|Q̃^π(s,a)| ≤ 1 + γ·(1+τ(|A|-1))/(1-γ)`. -/
theorem abs_QsoftDisc_le (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (hτ : 0 ≤ τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) (a : A) :
    |QsoftDisc M π τ s a| ≤ 1 + M.γ * ((1 + τ * ((Fintype.card A : ℝ) - 1)) / (1 - M.γ)) := by
  set B : ℝ := (1 + τ * ((Fintype.card A : ℝ) - 1)) / (1 - M.γ) with hB
  have hV : ∀ s', |VsoftDisc M π τ s'| ≤ B := fun s' =>
    abs_VsoftDisc_le M π τ hτ hr hγ₀ hγ₁ s'
  have hexp : |∑ s', (M.P s a) s' * VsoftDisc M π τ s'| ≤ B :=
    Dist.expect_le (M.P s a) _ B (le_trans (abs_nonneg _) (hV (Classical.arbitrary S))) hV
  unfold QsoftDisc
  calc |M.r s a + M.γ * ∑ s', (M.P s a) s' * VsoftDisc M π τ s'|
      ≤ |M.r s a| + |M.γ * ∑ s', (M.P s a) s' * VsoftDisc M π τ s'| := abs_add_le _ _
    _ ≤ 1 + M.γ * B := by
        rw [abs_mul, abs_of_nonneg hγ₀]
        exact add_le_add (hr s a) (mul_le_mul_of_nonneg_left hexp hγ₀)

/-- `Gsoft` is Lipschitz. -/
theorem Gsoft_lipschitz (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (hτ : 0 ≤ τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S)
    (θ₁ θ₂ : E S A) :
    |Gsoft M π τ s θ₁ - Gsoft M π τ s θ₂|
      ≤ (2 * (1 + M.γ * ((1 + τ * ((Fintype.card A : ℝ) - 1)) / (1 - M.γ)))
          + τ * (2 * Real.log (Fintype.card A))) * ‖θ₁ - θ₂‖ := by
  set BQ : ℝ := 1 + M.γ * ((1 + τ * ((Fintype.card A : ℝ) - 1)) / (1 - M.γ)) with hBQ
  have hg := g_lipschitz (S:=S) (A:=A) s (fun a => QsoftDisc M π τ s a) BQ
    (fun a => abs_QsoftDisc_le M π τ hτ hr hγ₀ hγ₁ s a) θ₁ θ₂
  have hh := hEnt_lipschitz (S := S) (A := A) s θ₁ θ₂
  have hh' : |τ * hEnt (S := S) (A := A) s θ₁ - τ * hEnt (S := S) (A := A) s θ₂|
      ≤ τ * (2 * Real.log (Fintype.card A)) * ‖θ₁ - θ₂‖ := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hτ]
    calc τ * |hEnt (S := S) (A := A) s θ₁ - hEnt (S := S) (A := A) s θ₂|
        ≤ τ * (2 * Real.log (Fintype.card A) * ‖θ₁ - θ₂‖) :=
          mul_le_mul_of_nonneg_left hh hτ
      _ = τ * (2 * Real.log (Fintype.card A)) * ‖θ₁ - θ₂‖ := by ring
  unfold Gsoft
  calc |(g (S:=S) (A:=A) s (fun a => QsoftDisc M π τ s a) θ₁ + τ * hEnt (S := S) (A := A) s θ₁)
        - (g (S:=S) (A:=A) s (fun a => QsoftDisc M π τ s a) θ₂ + τ * hEnt (S := S) (A := A) s θ₂)|
      ≤ |g (S:=S) (A:=A) s (fun a => QsoftDisc M π τ s a) θ₁
          - g (S:=S) (A:=A) s (fun a => QsoftDisc M π τ s a) θ₂|
        + |τ * hEnt (S := S) (A := A) s θ₁ - τ * hEnt (S := S) (A := A) s θ₂| := by
        have : (g (S:=S) (A:=A) s (fun a => QsoftDisc M π τ s a) θ₁ + τ * hEnt (S := S) (A := A) s θ₁)
              - (g (S:=S) (A:=A) s (fun a => QsoftDisc M π τ s a) θ₂ + τ * hEnt (S := S) (A := A) s θ₂)
            = (g (S:=S) (A:=A) s (fun a => QsoftDisc M π τ s a) θ₁
                - g (S:=S) (A:=A) s (fun a => QsoftDisc M π τ s a) θ₂)
              + (τ * hEnt (S := S) (A := A) s θ₁ - τ * hEnt (S := S) (A := A) s θ₂) := by ring
        rw [this]; exact abs_add_le _ _
    _ ≤ 2 * BQ * ‖θ₁ - θ₂‖ + τ * (2 * Real.log (Fintype.card A)) * ‖θ₁ - θ₂‖ :=
        add_le_add hg hh'
    _ = (2 * BQ + τ * (2 * Real.log (Fintype.card A))) * ‖θ₁ - θ₂‖ := by ring

/-- **`VsoftDisc` is Fréchet differentiable in `θ`, with derivative `dVsoft`.** -/
theorem hasFDerivAt_VsoftDisc (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 ≤ τ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (θ : E S A) (s₀ : S) :
    HasFDerivAt (fun t => VsoftDisc M (F.toPolicy t) τ s₀)
      (dVsoft M (F.toPolicy θ) τ θ s₀) θ := by
  have hpos : 0 < 1 - M.γ := by linarith
  classical
  set π : Policy S A := F.toPolicy θ with hπ
  -- Term 2: little-o, a finite sum of little-o's.
  have hT2 : (fun t : E S A => ∑ s, dinf M π s₀ s
      * ((Gsoft M π τ s t - Gsoft M π τ s θ) - dGsoft M π τ s θ (t - θ)))
      =o[nhds θ] (fun t => t - θ) := by
    have hone : ∀ s : S, (fun t : E S A =>
        (Gsoft M π τ s t - Gsoft M π τ s θ) - dGsoft M π τ s θ (t - θ))
        =o[nhds θ] (fun t => t - θ) := by
      intro s
      have := (hasFDeriv_Gsoft M π τ s θ).isLittleO
      simpa using this
    have hsum := Asymptotics.IsLittleO.sum (s := (univ : Finset S))
      (fun s (_ : s ∈ (univ : Finset S)) => (hone s).const_mul_left (dinf M π s₀ s))
    refine hsum.congr_left (fun t => ?_)
    simp [Finset.sum_apply]
  -- Term 1: O(‖t-θ‖²).
  have hT1 : (fun t : E S A => ∑ s, (dinf M (F.toPolicy t) s₀ s - dinf M π s₀ s)
      * (Gsoft M π τ s t - Gsoft M π τ s θ))
      =o[nhds θ] (fun t => t - θ) := by
    set K : ℝ := 2 * (Fintype.card A) with hK
    set c1 : ℝ := M.γ * K / (1 - M.γ) / (1 - M.γ) with hc1
    set c2 : ℝ := 2 * (1 + M.γ * ((1 + τ * ((Fintype.card A : ℝ) - 1)) / (1 - M.γ)))
      + τ * (2 * Real.log (Fintype.card A)) with hc2
    have hKnn : 0 ≤ K := by positivity
    have hc2nn : 0 ≤ c2 := by
      have h1 : (0:ℝ) ≤ (1 + τ * ((Fintype.card A : ℝ) - 1)) / (1 - M.γ) := by
        have hcard : (1:ℝ) ≤ (Fintype.card A : ℝ) := by
          exact_mod_cast Fintype.card_pos
        have : (0:ℝ) ≤ τ * ((Fintype.card A : ℝ) - 1) := by nlinarith
        positivity
      have hL := log_card_nonneg (A := A)
      rw [hc2]; positivity
    have hbound : ∀ t : E S A,
        ‖∑ s, (dinf M (F.toPolicy t) s₀ s - dinf M π s₀ s)
          * (Gsoft M π τ s t - Gsoft M π τ s θ)‖
        ≤ ((Fintype.card S) * (c1 * c2)) * ‖t - θ‖ * ‖t - θ‖ := by
      intro t
      have hstep : ∀ x, ∑ s', |step M (F.toPolicy t) x s' - step M π x s'|
          ≤ K * ‖t - θ‖ := by
        intro x
        have := step_diff_le M F hF θ t x
        rw [hK, hπ]; linarith [this]
      have hd : ∀ s, |dinf M (F.toPolicy t) s₀ s - dinf M π s₀ s| ≤ c1 * ‖t - θ‖ := by
        intro s
        have h := dinf_diff_le M π (F.toPolicy t) hγ₀ hγ₁
          (K * ‖t - θ‖) (by positivity) hstep s₀ s
        rw [hc1]
        calc |dinf M (F.toPolicy t) s₀ s - dinf M π s₀ s|
            ≤ M.γ * (K * ‖t - θ‖) / (1 - M.γ) / (1 - M.γ) := h
          _ = M.γ * K / (1 - M.γ) / (1 - M.γ) * ‖t - θ‖ := by ring
      have hgd : ∀ s, |Gsoft M π τ s t - Gsoft M π τ s θ| ≤ c2 * ‖t - θ‖ := by
        intro s
        rw [hc2]
        exact Gsoft_lipschitz M π τ hτ hr hγ₀ hγ₁ s t θ
      rw [Real.norm_eq_abs]
      calc |∑ s, (dinf M (F.toPolicy t) s₀ s - dinf M π s₀ s)
              * (Gsoft M π τ s t - Gsoft M π τ s θ)|
          ≤ ∑ s, |(dinf M (F.toPolicy t) s₀ s - dinf M π s₀ s)
              * (Gsoft M π τ s t - Gsoft M π τ s θ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s : S, (c1 * ‖t - θ‖) * (c2 * ‖t - θ‖) := by
            refine Finset.sum_le_sum fun s _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hd s) (hgd s) (abs_nonneg _) (by positivity)
        _ = ((Fintype.card S) * (c1 * c2)) * ‖t - θ‖ * ‖t - θ‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hbig : (fun t : E S A => ∑ s, (dinf M (F.toPolicy t) s₀ s - dinf M π s₀ s)
        * (Gsoft M π τ s t - Gsoft M π τ s θ))
        =O[nhds θ] (fun t => ‖t - θ‖ * ‖t - θ‖) := by
      refine Asymptotics.isBigO_of_le' (c := (Fintype.card S) * (c1 * c2)) _ (fun t => ?_)
      have hn : ‖‖t - θ‖ * ‖t - θ‖‖ = ‖t - θ‖ * ‖t - θ‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hn]
      have := hbound t
      calc ‖∑ s, (dinf M (F.toPolicy t) s₀ s - dinf M π s₀ s)
              * (Gsoft M π τ s t - Gsoft M π τ s θ)‖
          ≤ ((Fintype.card S) * (c1 * c2)) * ‖t - θ‖ * ‖t - θ‖ := this
        _ = ((Fintype.card S) * (c1 * c2)) * (‖t - θ‖ * ‖t - θ‖) := by ring
    refine hbig.trans_isLittleO ?_
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hball : ∀ᶠ t : E S A in nhds θ, ‖t - θ‖ < ε := by
      have hc : Continuous (fun t : E S A => t - θ) := continuous_id.sub continuous_const
      have htend : Filter.Tendsto (fun t : E S A => ‖t - θ‖) (nhds θ) (nhds 0) := by
        have := (hc.tendsto θ).norm
        simpa using this
      exact htend.eventually (eventually_lt_nhds hε) |>.mono (fun t ht => by simpa using ht)
    refine hball.mono (fun t ht => ?_)
    have hnn : (0:ℝ) ≤ ‖t - θ‖ := norm_nonneg _
    have hn : ‖‖t - θ‖ * ‖t - θ‖‖ = ‖t - θ‖ * ‖t - θ‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hn]
    exact mul_le_mul_of_nonneg_right ht.le hnn
  rw [hasFDerivAt_iff_isLittleO]
  refine (hT1.add hT2).congr_left (fun t => ?_)
  exact (VsoftDisc_error_eq M F hF τ hτ hr hγ₀ hγ₁ θ t s₀).symm

/-! ## 4. The coordinate readoff — Mei's Lemma 10

Testing the Fréchet derivative against `EuclideanSpace.single (s,a) 1` extracts
the partial derivative `∂/∂θ(s,a)`. The entropy rung is exactly what upgrades
`dg`'s centered `Q̃` to the **soft** advantage. -/
/-- `dhEnt` applied to a coordinate vector extracts one `entCoef`. -/
theorem dhEnt_single (x s : S) (a : A) (t : E S A) :
    dhEnt (S := S) (A := A) x t (EuclideanSpace.single (s, a) (1:ℝ))
      = if x = s then entCoef (S := S) (A := A) x t a else 0 := by
  classical
  unfold dhEnt
  rw [ContinuousLinearMap.sum_apply]
  have hterm : ∀ b : A,
      ((entCoef (S := S) (A := A) x t b) • (pr (S:=S) (A:=A) (x,b)))
        (EuclideanSpace.single (s, a) (1:ℝ))
      = if (x, b) = (s, a) then entCoef (S := S) (A := A) x t b else 0 := by
    intro b
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul]
    have hp : (pr (S:=S) (A:=A) (x,b)) (EuclideanSpace.single (s, a) (1:ℝ))
        = if (x,b) = (s,a) then (1:ℝ) else 0 := by simp [pr]
    rw [hp]
    by_cases h : (x, b) = (s, a) <;> simp [h]
  rw [Finset.sum_congr rfl (fun b _ => hterm b)]
  by_cases hx : x = s
  · subst hx
    rw [Finset.sum_congr rfl (fun b _ => by simp : ∀ b ∈ (univ : Finset A),
      (if (x, b) = (x, a) then entCoef (S := S) (A := A) x t b else 0)
      = (if b = a then entCoef (S := S) (A := A) x t b else 0))]
    rw [Finset.sum_ite_eq' univ a (fun b => entCoef (S := S) (A := A) x t b)]
    simp
  · have hall : ∀ b : A, ¬ ((x, b) = (s, a)) := by
      intro b hb; exact hx (congrArg Prod.fst hb)
    simp [hall, hx]

/-- **`dGsoft` at a coordinate is `π(a|s)·Ã^π(s,a)`.**

The entropy rung is exactly what upgrades `dg`'s `Q̃_a − ∑_b π_b Q̃_b` to the
soft advantage: `entCoef = π_a·(−log π_a − H)`, and
`∑_b π_b Q̃_b + τ·H = Ṽ^π(s)` is the soft Bellman equation
(`VsoftDisc_eq_sum_QsoftDisc`). Adding,

`π_a(Q̃_a − ∑π Q̃) + τ·π_a(−log π_a − H) = π_a·(Q̃_a − τ log π_a − Ṽ) = π_a·Ã_a`. -/
theorem dGsoft_single (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 ≤ τ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (θ : E S A) (x s : S) (a : A) :
    dGsoft M (F.toPolicy θ) τ x θ (EuclideanSpace.single (s, a) (1:ℝ))
      = if x = s then
          (F.toPolicy θ s) a * advSoft M (F.toPolicy θ) τ s a
        else 0 := by
  classical
  unfold dGsoft
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    dg_single s x a (fun a' => QsoftDisc M (F.toPolicy θ) τ x a') θ,
    dhEnt_single x s a θ]
  by_cases hx : x = s
  · subst hx
    rw [if_pos rfl, if_pos rfl, if_pos rfl]
    -- unfold the entropy coefficient and the soft advantage
    have hp : ∀ b : A, (softmax (fun a' => θ (x, a'))) b = (F.toPolicy θ x) b :=
      fun b => (hF θ x b).symm
    have hV : VsoftDisc M (F.toPolicy θ) τ x
        = (∑ b, (F.toPolicy θ x) b * QsoftDisc M (F.toPolicy θ) τ x b)
          + τ * entropy (F.toPolicy θ x) :=
      VsoftDisc_eq_sum_QsoftDisc M (F.toPolicy θ) τ hτ hr hγ₀ hγ₁ x
    have hbar : ∑ a', (softmax (fun a'' => θ (x, a''))) a' * QsoftDisc M (F.toPolicy θ) τ x a'
        = ∑ b, (F.toPolicy θ x) b * QsoftDisc M (F.toPolicy θ) τ x b :=
      Finset.sum_congr rfl fun b _ => by rw [hp b]
    have hEnt' : hEnt (S := S) (A := A) x θ = entropy (F.toPolicy θ x) := by
      unfold hEnt entropy
      exact congrArg Neg.neg (Finset.sum_congr rfl fun b _ => by rw [hp b])
    unfold entCoef advSoft p
    rw [hp a, hbar, hEnt']
    rw [hV]
    unfold entropy
    ring
  · simp [hx]

/-! ### Averaging over the start distribution -/

/-- The candidate derivative of the soft value against a start distribution. -/
noncomputable def dVsoftDist (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ)
    (μ : Dist S) (θ : E S A) : E S A →L[ℝ] ℝ :=
  ∑ s : S, dinfDist M π μ s • dGsoft M π τ s θ

/-- The soft value against a start distribution, `Ṽ^π(μ) = ∑_s μ(s)·Ṽ^π(s)`. -/
noncomputable def VsoftDist (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ)
    (μ : Dist S) : ℝ :=
  ∑ s, μ s * VsoftDisc M π τ s

/-- **`VsoftDist` is Fréchet differentiable, with derivative `dVsoftDist`.** -/
theorem hasFDerivAt_VsoftDist (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 ≤ τ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (θ : E S A) :
    HasFDerivAt (fun t => VsoftDist M (F.toPolicy t) τ μ)
      (dVsoftDist M (F.toPolicy θ) τ μ θ) θ := by
  have hsum : HasFDerivAt (fun t : E S A => ∑ s₀, μ s₀ * VsoftDisc M (F.toPolicy t) τ s₀)
      (∑ s₀ : S, μ s₀ • dVsoft M (F.toPolicy θ) τ θ s₀) θ := by
    have key : (fun t : E S A => ∑ s₀, μ s₀ * VsoftDisc M (F.toPolicy t) τ s₀)
        = ∑ s₀ : S, (fun t : E S A => μ s₀ * VsoftDisc M (F.toPolicy t) τ s₀) := by
      funext t; simp [Finset.sum_apply]
    rw [key]
    refine HasFDerivAt.sum (fun s₀ _ => ?_)
    have h := (hasFDerivAt_VsoftDisc M F hF τ hτ hr hγ₀ hγ₁ θ s₀).const_mul (μ s₀)
    exact h
  have hfun : (fun t : E S A => VsoftDist M (F.toPolicy t) τ μ)
      = fun t : E S A => ∑ s₀, μ s₀ * VsoftDisc M (F.toPolicy t) τ s₀ := rfl
  rw [hfun]
  refine hsum.congr_fderiv ?_
  ext v
  rw [_root_.sum_apply]
  unfold dVsoftDist dVsoft dinfDist
  rw [_root_.sum_apply]
  have hL : ∀ i : S, (μ i • ∑ s, dinf M (F.toPolicy θ) i s • dGsoft M (F.toPolicy θ) τ s θ) v
      = ∑ s, μ i * dinf M (F.toPolicy θ) i s * dGsoft M (F.toPolicy θ) τ s θ v := by
    intro i
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.sum_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by
      rw [ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
  have hR : ∀ i : S,
      ((∑ s₀, μ s₀ * dinf M (F.toPolicy θ) s₀ i) • dGsoft M (F.toPolicy θ) τ i θ) v
      = ∑ s₀, μ s₀ * dinf M (F.toPolicy θ) s₀ i * dGsoft M (F.toPolicy θ) τ i θ v := by
    intro i
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun i _ => hL i), Finset.sum_congr rfl (fun i _ => hR i),
    Finset.sum_comm]

/-! ## 4. Mei's Lemma 10 -/

/-- **Mei et al., Lemma 10 (Eq. (17) / Eq. (352)) — the soft policy gradient in
the tabular softmax parameterization.**

**VERBATIM:**

> **Lemma 10.** It holds that for all `(s, a)`,
> ```
> ∂Ṽ^{π_θ}(μ)/∂θ(s,a) = (1/(1−γ)) · d^{π_θ}_μ(s) · π_θ(a|s) · Ã^{π_θ}(s,a)
> ```
> where `Ã^{π_θ}(s,a) := Q̃^{π_θ}(s,a) − τ log π_θ(a|s) − Ṽ^{π_θ}(s)` and
> `Q̃^{π_θ}(s,a) := r(s,a) + γ ∑_{s'} P(s'|s,a) Ṽ^{π_θ}(s')`.

**Mei's `1/(1−γ)` is absorbed into `dinfDist`**, which is this repo's
*unnormalized* occupancy: `dinfDist(repo) = (1/(1−γ))·d^{Mei}`. See the file
docstring. `advSoft` is Mei's `Ã` on the nose (`Entropy.lean`, transcribing his
Eq. (18)), and `QsoftDisc` is his `Q̃` (Eq. (19)).

The partial derivative is read off the Fréchet derivative by testing it against
the coordinate vector `EuclideanSpace.single (s,a) 1` — the same device
`Proofs.dVinfDist_single` uses for the unregularized Lemma 1, so the two read
identically apart from `advInf` ↦ `advSoft`. -/
theorem dVsoftDist_single (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 ≤ τ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (θ : E S A) (s : S) (a : A) :
    dVsoftDist M (F.toPolicy θ) τ μ θ (EuclideanSpace.single (s, a) (1:ℝ))
      = dinfDist M (F.toPolicy θ) μ s
        * ((F.toPolicy θ s) a * advSoft M (F.toPolicy θ) τ s a) := by
  classical
  unfold dVsoftDist
  rw [ContinuousLinearMap.sum_apply]
  have hterm : ∀ x : S,
      (dinfDist M (F.toPolicy θ) μ x • dGsoft M (F.toPolicy θ) τ x θ)
          (EuclideanSpace.single (s, a) (1:ℝ))
      = if x = s then
          dinfDist M (F.toPolicy θ) μ s
            * ((F.toPolicy θ s) a * advSoft M (F.toPolicy θ) τ s a)
        else 0 := by
    intro x
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul,
      dGsoft_single M F hF τ hτ hr hγ₀ hγ₁ θ x s a]
    by_cases hx : x = s
    · subst hx; simp
    · simp [hx]
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]
  rw [Finset.sum_ite_eq' univ s (fun _ => dinfDist M (F.toPolicy θ) μ s
    * ((F.toPolicy θ s) a * advSoft M (F.toPolicy θ) τ s a))]
  simp

/-! ## 5. Towards Mei's Eq. (536) — `advSoft` versus `zetaSoft`

`soft_lojasiewicz_of_grad` (Ent4) takes Mei's Eq. (536) as its `hgrad`
hypothesis, phrased through `zetaSoft`, his `ζ_θ(s)`. Lemma 10 is phrased through
`advSoft`, his `Ã`. The two are the **same vector under two different
centerings**: `zetaSoft` subtracts the *uniform* mean over actions, while
`advSoft` subtracts `Ṽ^π(s)` and shifts by `τ log ∑ exp`. Their difference is
therefore constant in `a`, which is the fact Eq. (534) uses (via his Lemma 22,
`H(π)1 = 0`: the softmax Jacobian annihilates constants). -/

/-- **`advSoft` and `zetaSoft` differ by a quantity constant in `a`.**

`log π_θ(a|s) = θ(s,a) − log ∑_{a'} exp θ(s,a')` under the tabular softmax, so
the `a`-dependence of `Ã^π(s,a)` and of `ζ_θ(s,a)` is the same function
`Q̃^π(s,a) − τ·θ(s,a)`; everything else is an `a`-independent shift. -/
theorem advSoft_sub_zetaSoft (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ)
    (w : S → A → ℝ) (hw : ∀ s a, (π s) a = softmax (fun a' => w s a') a)
    (s : S) (a : A) :
    advSoft M π τ s a - zetaSoft M π τ w s a
      = (∑ a', (QsoftDisc M π τ s a' - τ * w s a')) / (Fintype.card A : ℝ)
        + τ * Real.log (∑ a', Real.exp (w s a')) - VsoftDisc M π τ s := by
  unfold advSoft zetaSoft
  have hlog : Real.log ((π s) a) = w s a - Real.log (∑ a', Real.exp (w s a')) := by
    rw [hw s a, softmax_apply]
    rw [Real.log_div (ne_of_gt (Real.exp_pos _))
      (ne_of_gt (softmax_denom_pos (fun a' => w s a'))), Real.log_exp]
  rw [hlog]
  ring

end Ent5

/-! ## 6. Mei's Lemma 23 — the softmax Jacobian is bounded below

Mei's Eq. (535) needs `‖H(π)x‖₂ ≥ min_a π(a)·‖x‖₂` for uniform-centered `x`.
His own proof of this (Lemma 23, Eqs. (702)–(706)) diagonalizes `H(π)` via his
Lemma 22 (the spectrum of `H`), constructing an orthonormal eigenbasis. That is
not necessary: the bound follows from two applications of Cauchy–Schwarz, and
that elementary route is what is formalized here. See `norm_hMul_ge`. -/

section Lemma23
variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

/-- **The `H(π)` quadratic form on uniform-centered vectors.** -/
theorem quadForm_ge (π : Dist A) (x : A → ℝ) (hx : ∑ a, x a = 0)
    (m : ℝ) (hm : ∀ a, m ≤ π a) (hm0 : 0 ≤ m) :
    m * ∑ a, x a ^ 2 ≤ (∑ a, π a * x a ^ 2) - (∑ a, π a * x a) ^ 2 := by
  set q : A → ℝ := fun a => π a - m with hq
  have hqnn : ∀ a, 0 ≤ q a := fun a => by rw [hq]; simp; linarith [hm a]
  have hqsum : ∑ a, q a = 1 - (Fintype.card A : ℝ) * m := by
    rw [hq]
    rw [Finset.sum_sub_distrib, π.sum_eq_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have hqsum_le : ∑ a, q a ≤ 1 := by
    rw [hqsum]
    have : (0:ℝ) ≤ (Fintype.card A : ℝ) * m := by positivity
    linarith
  -- the linear term: ∑ π x = ∑ q x  (since ∑ x = 0)
  have hlin : ∑ a, π a * x a = ∑ a, q a * x a := by
    rw [hq]
    rw [Finset.sum_congr rfl (fun a _ => by ring :
      ∀ a ∈ (univ : Finset A), (π a - m) * x a = π a * x a - m * x a)]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hx]
    ring
  -- the quadratic term: ∑ π x² = m ∑ x² + ∑ q x²
  have hquad : ∑ a, π a * x a ^ 2 = m * (∑ a, x a ^ 2) + ∑ a, q a * x a ^ 2 := by
    rw [hq, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  -- Cauchy-Schwarz with weights q
  have hcs : (∑ a, q a * x a) ^ 2 ≤ (∑ a, q a) * ∑ a, q a * x a ^ 2 := by
    have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset A)
      (fun a => Real.sqrt (q a)) (fun a => Real.sqrt (q a) * x a)
    have e1 : ∀ a : A, Real.sqrt (q a) * (Real.sqrt (q a) * x a) = q a * x a := by
      intro a
      rw [← mul_assoc, Real.mul_self_sqrt (hqnn a)]
    have e2 : ∀ a : A, Real.sqrt (q a) ^ 2 = q a := fun a => Real.sq_sqrt (hqnn a)
    have e3 : ∀ a : A, (Real.sqrt (q a) * x a) ^ 2 = q a * x a ^ 2 := by
      intro a; rw [mul_pow, e2 a]
    rw [Finset.sum_congr rfl (fun a _ => e1 a)] at hcs0
    rw [Finset.sum_congr rfl (fun a _ => e2 a), Finset.sum_congr rfl (fun a _ => e3 a)] at hcs0
    exact hcs0
  rw [hquad, hlin]
  have hqx2nn : 0 ≤ ∑ a, q a * x a ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hqnn a) (sq_nonneg _)
  nlinarith [hcs, hqsum_le, hqx2nn]

/-- The `H(π)` image coordinates: `(H(π)x)_b = π_b·(x_b − ⟨π,x⟩)`. -/
noncomputable def hMul (π : Dist A) (x : A → ℝ) (b : A) : ℝ :=
  π b * (x b - ∑ a, π a * x a)

/-- `⟨x, H(π)x⟩ = ∑ π x² − (∑ π x)²`. -/
theorem inner_hMul (π : Dist A) (x : A → ℝ) :
    ∑ b, x b * hMul π x b = (∑ a, π a * x a ^ 2) - (∑ a, π a * x a) ^ 2 := by
  unfold hMul
  rw [Finset.sum_congr rfl (fun b _ => by ring :
    ∀ b ∈ (univ : Finset A), x b * (π b * (x b - ∑ a, π a * x a))
      = π b * x b ^ 2 - (π b * x b) * (∑ a, π a * x a))]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- **Mei et al., Lemma 23 (Eq. (701)), the `≥` direction** — proved
*elementarily*, without the spectral decomposition of `H(π)` that Mei's own
proof (his Eqs. (702)–(706), via Lemma 22) goes through.

**VERBATIM, Mei et al., Lemma 23:**

> **Lemma 23.** Let `π ∈ Δ(A)`. Denote `H(π) = diag(π) − ππ^⊤`. For any vector
> `x ∈ ℝ^K`,
> ```
> ‖H(π)(x − (x^⊤1/K)·1)‖₂ ≥ min_a π(a) · ‖x − (x^⊤1/K)·1‖₂            (701)
> ```

Stated here for an already-centered `x` (`∑_a x a = 0`), which is the form the
application needs — `H(π)` annihilates constants, so `H(π)x = H(π)(x − c·1)` and
centering is free.

**The elementary proof.** Cauchy–Schwarz gives `‖Hx‖₂·‖x‖₂ ≥ ⟨x, Hx⟩`, so it
suffices that `⟨x,Hx⟩ = ∑_b π_b x_b² − (∑_b π_b x_b)² ≥ m·‖x‖₂²` with
`m = min_a π(a)`. Substituting `q_b := π_b − m ≥ 0`, the centering `∑_b x_b = 0`
kills the `m·∑ x` term outright, so `∑_b π_b x_b = ∑_b q_b x_b`, and

```
∑π x² − (∑π x)² = m·∑x² + ∑q x² − (∑q x)²  ≥  m·∑x²
```

because plain Cauchy–Schwarz gives `(∑q x)² ≤ (∑q)(∑q x²) ≤ ∑q x²`, the last
step using `∑_b q_b = 1 − K·m ≤ 1`. No eigenvector basis is constructed. -/
theorem norm_hMul_ge (π : Dist A) (x : A → ℝ) (hx : ∑ a, x a = 0)
    (m : ℝ) (hm : ∀ a, m ≤ π a) (hm0 : 0 ≤ m) :
    m * Real.sqrt (∑ a, x a ^ 2) ≤ Real.sqrt (∑ b, hMul π x b ^ 2) := by
  set X : ℝ := Real.sqrt (∑ a, x a ^ 2) with hX
  set Y : ℝ := Real.sqrt (∑ b, hMul π x b ^ 2) with hY
  have hXnn : 0 ≤ X := Real.sqrt_nonneg _
  have hYnn : 0 ≤ Y := Real.sqrt_nonneg _
  have hX2 : X ^ 2 = ∑ a, x a ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)
  have hY2 : Y ^ 2 = ∑ b, hMul π x b ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun b _ => sq_nonneg _)
  -- Cauchy–Schwarz: ⟨x, Hx⟩ ≤ X · Y
  have hcs : ∑ b, x b * hMul π x b ≤ X * Y := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset A) x (fun b => hMul π x b)
    have hle : (∑ b, x b * hMul π x b) ^ 2 ≤ (X * Y) ^ 2 := by
      rw [mul_pow, hX2, hY2]; exact h
    nlinarith [hle, abs_nonneg (∑ b, x b * hMul π x b),
      le_abs_self (∑ b, x b * hMul π x b), mul_nonneg hXnn hYnn]
  -- the quadratic form bound
  have hq := quadForm_ge π x hx m hm hm0
  rw [← inner_hMul π x] at hq
  -- combine
  rw [← hX2] at hq
  nlinarith [hq, hcs, hXnn, hYnn, hm0, sq_nonneg X]
end Lemma23

/-! ## 7. Wiring Lemma 10 to Lemma 23 — Mei's Eq. (534)

Mei's Eq. (534) rewrites the Lemma 10 gradient block as `H(π(·|s))·ζ_θ(s)`. That
step is `pi_advSoft_eq_hMul` below, and it is an **identity**, not an estimate:
`π_θ(a|s)·Ã^{π_θ}(s,a)` and `(H(π(·|s))ζ_θ(s))_a` are the same number.

The reason is the pair of centerings from §5. `Ã` and `ζ` differ by a constant
`K(s)` in `a`; `∑_a π(a|s)·Ã(s,a) = 0` (`sum_advSoft_self`) pins that constant to
`K(s) = −⟨π(·|s), ζ_θ(s)⟩`; and `H(π)` subtracts exactly that inner product. -/

section Eq534

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

theorem pi_advSoft_eq_hMul (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (hτ : 0 ≤ τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (w : S → A → ℝ) (hw : ∀ s a, (π s) a = softmax (fun a' => w s a') a)
    (s : S) (a : A) :
    (π s) a * advSoft M π τ s a = hMul (π s) (fun a' => zetaSoft M π τ w s a') a := by
  unfold hMul
  have hK : ∀ b : A, advSoft M π τ s b - zetaSoft M π τ w s b
      = advSoft M π τ s a - zetaSoft M π τ w s a := by
    intro b
    rw [advSoft_sub_zetaSoft M π τ w hw s b, advSoft_sub_zetaSoft M π τ w hw s a]
  set K : ℝ := advSoft M π τ s a - zetaSoft M π τ w s a with hKdef
  have hz : ∑ b, (π s) b * advSoft M π τ s b = 0 :=
    sum_advSoft_self M π τ hτ hr hγ₀ hγ₁ s
  have hexp : ∑ b, (π s) b * zetaSoft M π τ w s b = -K := by
    have : ∀ b : A, (π s) b * zetaSoft M π τ w s b
        = (π s) b * advSoft M π τ s b - (π s) b * K := by
      intro b
      have h := hK b
      have hzb : zetaSoft M π τ w s b = advSoft M π τ s b - K := by linarith [h]
      rw [hzb]; ring
    rw [Finset.sum_congr rfl (fun b _ => this b), Finset.sum_sub_distrib, hz,
      ← Finset.sum_mul, (π s).sum_eq_one]
    ring
  rw [hexp]
  have : advSoft M π τ s a = zetaSoft M π τ w s a + K := by rw [hKdef]; ring
  rw [this]; ring

/-- `ζ_θ(s,·)` is uniform-centered: `∑_a ζ(s,a) = 0`. -/
theorem sum_zetaSoft (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ)
    (w : S → A → ℝ) (s : S) :
    ∑ a, zetaSoft M π τ w s a = 0 := by
  unfold zetaSoft
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hK : (0:ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  field_simp
  ring

/-- `‖x‖_∞ ≤ ‖x‖₂` for a finite vector, in the form needed: any single
coordinate's absolute value is at most the ℓ² norm. -/
theorem abs_le_sqrt_sum_sq (x : A → ℝ) (b : A) :
    |x b| ≤ Real.sqrt (∑ a, x a ^ 2) := by
  have hle : x b ^ 2 ≤ ∑ a, x a ^ 2 :=
    Finset.single_le_sum (f := fun a => x a ^ 2) (fun a _ => sq_nonneg _) (mem_univ b)
  have := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_sq_eq_abs] at this

/-! ### The test vector for Eq. (536)

Mei's Eqs. (530)–(532) split `‖∇‖₂` into per-state blocks and apply
Cauchy–Schwarz across states. The equivalent here — and the device the repo
already uses in `Proofs.sum_abs_adv_le_norm` — is to test the derivative against
a single explicit vector. To reach `∑_s d(s)·c·‖ζ(s)‖_∞` we take, at each state
`s`, the coordinate `b(s)` attaining `‖ζ_θ(s)‖_∞`, with a sign that aligns the
term. -/

/-- The signed one-coordinate-per-state test vector. -/
noncomputable def blockVec (b : S → A) (σ : S → ℝ) : E S A :=
  ∑ s : S, σ s • EuclideanSpace.single (s, b s) (1:ℝ)

/-- **The soft gradient tested against `blockVec`.** -/
theorem dVsoftDist_blockVec (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 ≤ τ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (θ : E S A) (b : S → A) (σ : S → ℝ) :
    dVsoftDist M (F.toPolicy θ) τ μ θ (blockVec b σ)
      = ∑ s : S, σ s * (dinfDist M (F.toPolicy θ) μ s
          * ((F.toPolicy θ s) (b s) * advSoft M (F.toPolicy θ) τ s (b s))) := by
  unfold blockVec
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, smul_eq_mul, dVsoftDist_single M F hF τ hτ hr hγ₀ hγ₁ μ θ s (b s)]

/-- **`‖blockVec‖ = √|S|`** when every sign has modulus one. -/
theorem norm_blockVec (b : S → A) (σ : S → ℝ) (hσ : ∀ s, |σ s| = 1) :
    ‖blockVec b σ‖ = Real.sqrt (Fintype.card S) := by
  unfold blockVec
  exact norm_testVec b σ hσ
end Eq534

/-! ## 8. Mei's Eq. (532) — the per-state block decomposition

Mei's Eqs. (530)–(532) split `‖∇Ṽ‖₂` into per-state blocks and apply
Cauchy–Schwarz across states to get `‖∇‖₂ ≥ (1/√S)·∑_s ‖∂Ṽ/∂θ(s,·)‖₂`. The
formalization does the same thing by exhibiting the vector that attains it:
`alignVec = (1/√S)·∑_s block(s)/‖block(s)‖₂` has norm at most `1` (the blocks
live on disjoint coordinate sets, so the normalized directions are orthonormal),
and testing the derivative against it returns exactly `(1/√S)·∑_s ‖block(s)‖₂`.

This avoids any appeal to the Riesz representation of the derivative. -/

section Eq532

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-- The per-state gradient block coefficient vector. -/
noncomputable def gradBlock (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (μ : Dist S)
    (s : S) (a : A) : ℝ :=
  dinfDist M π μ s * ((π s) a * advSoft M π τ s a)

/-- ℓ² norm of a per-state block. -/
noncomputable def blockNorm (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (μ : Dist S)
    (s : S) : ℝ :=
  Real.sqrt (∑ a, gradBlock M π τ μ s a ^ 2)

/-- The coordinate expansion of a one-state coefficient vector. -/
theorem stateVec_apply (c : A → ℝ) (s x : S) (b : A) :
    ((∑ a : A, c a • EuclideanSpace.single (s, a) (1:ℝ) : E S A)) (x, b)
      = if x = s then c b else 0 := by
  classical
  have hgen : ∀ u : Finset A,
      ((∑ a ∈ u, c a • EuclideanSpace.single (s, a) (1:ℝ) : E S A)) (x, b)
        = ∑ a ∈ u, (if ((x,b) : S × A) = ((s, a) : S × A) then c a else 0) := by
    intro u
    induction u using Finset.induction with
    | empty => simp
    | insert d t hd ih =>
        rw [Finset.sum_insert hd, Finset.sum_insert hd, ← ih]
        by_cases h : ((x, b) : S × A) = (s, d) <;>
          simp [PiLp.add_apply, PiLp.smul_apply, h]
  rw [hgen univ]
  by_cases hx : x = s
  · subst hx
    rw [Finset.sum_congr rfl (fun a _ => by
      by_cases h : b = a
      · subst h; simp
      · have : ¬(((x, b) : S × A) = ((x, a) : S × A)) := by
          intro hh; exact h (congrArg Prod.snd hh)
        simp [this, Ne.symm h] :
      ∀ a ∈ (univ : Finset A),
        (if ((x,b) : S × A) = ((x, a) : S × A) then c a else 0)
          = (if a = b then c a else 0))]
    rw [Finset.sum_ite_eq' univ b c]; simp
  · have hall : ∀ a : A, ¬(((x,b) : S × A) = ((s, a) : S × A)) := by
      intro a h; exact hx (congrArg Prod.fst h)
    simp [hall, hx]

/-- The normalized per-state direction vector. -/
noncomputable def dirVec (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (μ : Dist S)
    (s : S) : E S A :=
  (blockNorm M π τ μ s)⁻¹ •
    (∑ a : A, gradBlock M π τ μ s a • EuclideanSpace.single (s, a) (1:ℝ) : E S A)

/-- Coordinates of `dirVec`. -/
theorem dirVec_apply (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (μ : Dist S)
    (s x : S) (b : A) :
    (dirVec M π τ μ s) (x, b)
      = if x = s then (blockNorm M π τ μ s)⁻¹ * gradBlock M π τ μ s b else 0 := by
  unfold dirVec
  rw [PiLp.smul_apply, smul_eq_mul, stateVec_apply]
  by_cases hx : x = s <;> simp [hx]

/-- **`‖dirVec s‖ ≤ 1`**, with equality unless the block vanishes. -/
theorem norm_dirVec_le (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (μ : Dist S)
    (s : S) : ‖dirVec M π τ μ s‖ ≤ 1 := by
  classical
  have hNnn : 0 ≤ (blockNorm M π τ μ s) := Real.sqrt_nonneg _
  have hN2 : (blockNorm M π τ μ s) ^ 2 = ∑ a, gradBlock M π τ μ s a ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)
  rw [EuclideanSpace.norm_eq]
  have hcoord : ∀ p : S × A, ‖(dirVec M π τ μ s) p‖ ^ 2
      = if p.1 = s then ((blockNorm M π τ μ s)⁻¹ * gradBlock M π τ μ s p.2) ^ 2 else 0 := by
    rintro ⟨x, b⟩
    rw [dirVec_apply]
    by_cases hx : x = s
    · rw [if_pos hx]
      simp only [Real.norm_eq_abs]
      rw [sq_abs, if_pos hx]
    · simp [hx]
  rw [Finset.sum_congr rfl (fun p _ => hcoord p), Fintype.sum_prod_type]
  have hinner : ∑ x : S, ∑ b : A,
      (if x = s then ((blockNorm M π τ μ s)⁻¹ * gradBlock M π τ μ s b) ^ 2 else 0)
      = ∑ b : A, ((blockNorm M π τ μ s)⁻¹ * gradBlock M π τ μ s b) ^ 2 := by
    rw [Finset.sum_congr rfl (fun x _ => by
      by_cases hx : x = s <;> simp [hx] :
      ∀ x ∈ (univ : Finset S),
        (∑ b : A, (if x = s then ((blockNorm M π τ μ s)⁻¹ * gradBlock M π τ μ s b) ^ 2 else 0))
        = if x = s then ∑ b : A, ((blockNorm M π τ μ s)⁻¹ * gradBlock M π τ μ s b) ^ 2 else 0)]
    rw [Finset.sum_ite_eq' univ s (fun _ => ∑ b : A, ((blockNorm M π τ μ s)⁻¹ * gradBlock M π τ μ s b) ^ 2)]
    simp
  rw [hinner]
  have hfact : ∑ b : A, ((blockNorm M π τ μ s)⁻¹ * gradBlock M π τ μ s b) ^ 2
      = (blockNorm M π τ μ s)⁻¹ ^ 2 * ∑ b : A, gradBlock M π τ μ s b ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hfact, ← hN2]
  by_cases hz : (blockNorm M π τ μ s) = 0
  · simp [hz]
  · have hNpos : 0 < (blockNorm M π τ μ s) := lt_of_le_of_ne hNnn (Ne.symm hz)
    rw [show (blockNorm M π τ μ s)⁻¹ ^ 2 * (blockNorm M π τ μ s) ^ 2 = 1 by field_simp]
    simp
/-- Testing the soft gradient against `dirVec s` returns `blockNorm s`. -/
theorem dVsoftDist_dirVec (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 ≤ τ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (θ : E S A) (s : S) :
    dVsoftDist M (F.toPolicy θ) τ μ θ (dirVec M (F.toPolicy θ) τ μ s)
      = blockNorm M (F.toPolicy θ) τ μ s := by
  classical
  set π : Policy S A := F.toPolicy θ with hπ
  set N : ℝ := blockNorm M π τ μ s with hN
  have hNnn : 0 ≤ N := Real.sqrt_nonneg _
  have hN2 : N ^ 2 = ∑ a, gradBlock M π τ μ s a ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)
  unfold dirVec
  rw [map_smul, smul_eq_mul, map_sum]
  have hcoef : ∀ a : A,
      dVsoftDist M π τ μ θ (gradBlock M π τ μ s a • EuclideanSpace.single (s, a) (1:ℝ))
      = gradBlock M π τ μ s a * gradBlock M π τ μ s a := by
    intro a
    rw [map_smul, smul_eq_mul, dVsoftDist_single M F hF τ hτ hr hγ₀ hγ₁ μ θ s a]
    rfl
  rw [Finset.sum_congr rfl (fun a _ => hcoef a)]
  have hsq : ∑ a, gradBlock M π τ μ s a * gradBlock M π τ μ s a
      = ∑ a, gradBlock M π τ μ s a ^ 2 :=
    Finset.sum_congr rfl fun a _ => by ring
  rw [hsq, ← hN2]
  by_cases hz : N = 0
  · rw [hz]; simp
  · have hNpos : 0 < N := lt_of_le_of_ne hNnn (Ne.symm hz)
    rw [pow_two]
    field_simp
    rw [hN]
    exact div_self hz

/-- The aligned test vector of Eq. (532). -/
noncomputable def alignVec (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (μ : Dist S) :
    E S A :=
  (1 / Real.sqrt (Fintype.card S)) • ∑ s : S, dirVec M π τ μ s

/-- **`‖alignVec‖ ≤ 1`.** The per-state directions live on disjoint coordinate
blocks, so their squared norms simply add; each is at most `1`, giving
`‖∑_s dirVec s‖ ≤ √S`, and the `1/√S` normalizes. -/
theorem norm_alignVec_le (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (μ : Dist S) :
    ‖alignVec M π τ μ‖ ≤ 1 := by
  classical
  have hScard : (0:ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsq : (0:ℝ) < Real.sqrt (Fintype.card S) := Real.sqrt_pos.mpr hScard
  -- coordinates of the sum
  have hcoord : ∀ (x : S) (b : A),
      (∑ s : S, dirVec M π τ μ s) (x, b)
        = (blockNorm M π τ μ x)⁻¹ * gradBlock M π τ μ x b := by
    intro x b
    have hgen : ∀ u : Finset S,
        ((∑ s ∈ u, dirVec M π τ μ s : E S A)) (x, b)
          = ∑ s ∈ u, (if x = s then
              (blockNorm M π τ μ s)⁻¹ * gradBlock M π τ μ s b else 0) := by
      intro u
      induction u using Finset.induction with
      | empty => simp
      | insert d t hd ih =>
          rw [Finset.sum_insert hd, Finset.sum_insert hd, ← ih, PiLp.add_apply,
            dirVec_apply]
    rw [hgen univ, Finset.sum_ite_eq univ x
      (fun s => (blockNorm M π τ μ s)⁻¹ * gradBlock M π τ μ s b)]
    simp
  -- norm of the sum
  have hnormsum : ‖(∑ s : S, dirVec M π τ μ s : E S A)‖ ≤ Real.sqrt (Fintype.card S) := by
    rw [EuclideanSpace.norm_eq]
    have hterm : ∀ p : S × A, ‖(∑ s : S, dirVec M π τ μ s) p‖ ^ 2
        = ((blockNorm M π τ μ p.1)⁻¹ * gradBlock M π τ μ p.1 p.2) ^ 2 := by
      rintro ⟨x, b⟩
      rw [hcoord x b]
      simp only [Real.norm_eq_abs]
      rw [sq_abs]
    rw [Finset.sum_congr rfl (fun p _ => hterm p), Fintype.sum_prod_type]
    refine Real.sqrt_le_sqrt ?_
    have hrow : ∀ x : S,
        ∑ b : A, ((blockNorm M π τ μ x)⁻¹ * gradBlock M π τ μ x b) ^ 2 ≤ 1 := by
      intro x
      have hNnn : 0 ≤ blockNorm M π τ μ x := Real.sqrt_nonneg _
      have hN2 : blockNorm M π τ μ x ^ 2 = ∑ a, gradBlock M π τ μ x a ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)
      have hfact : ∑ b : A, ((blockNorm M π τ μ x)⁻¹ * gradBlock M π τ μ x b) ^ 2
          = (blockNorm M π τ μ x)⁻¹ ^ 2 * ∑ b : A, gradBlock M π τ μ x b ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [hfact, ← hN2]
      by_cases hz : blockNorm M π τ μ x = 0
      · rw [hz]; simp
      · rw [show (blockNorm M π τ μ x)⁻¹ ^ 2 * blockNorm M π τ μ x ^ 2 = 1 by
          field_simp]
    calc ∑ x : S, ∑ b : A, ((blockNorm M π τ μ x)⁻¹ * gradBlock M π τ μ x b) ^ 2
        ≤ ∑ _x : S, (1:ℝ) := Finset.sum_le_sum fun x _ => hrow x
      _ = (Fintype.card S : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  unfold alignVec
  rw [norm_smul, Real.norm_eq_abs]
  have habs : |1 / Real.sqrt (Fintype.card S)| = 1 / Real.sqrt (Fintype.card S) :=
    abs_of_nonneg (by positivity)
  rw [habs]
  rw [div_mul_eq_mul_div, one_mul, div_le_one hsq]
  exact hnormsum

/-- **Mei's Eq. (532).** `(1/√S)·∑_s ‖∂Ṽ/∂θ(s,·)‖₂ ≤ ‖∇Ṽ‖₂`. -/
theorem sum_blockNorm_le_norm (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 ≤ τ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (θ : E S A) :
    (1 / Real.sqrt (Fintype.card S)) * ∑ s, blockNorm M (F.toPolicy θ) τ μ s
      ≤ ‖fderiv ℝ (fun t => VsoftDist M (F.toPolicy t) τ μ) θ‖ := by
  classical
  set π : Policy S A := F.toPolicy θ with hπ
  have hfd := hasFDerivAt_VsoftDist M F hF τ hτ hr hγ₀ hγ₁ μ θ
  rw [hfd.fderiv]
  set L := dVsoftDist M π τ μ θ with hL
  set v : E S A := alignVec M π τ μ with hv
  have hLv : L v = (1 / Real.sqrt (Fintype.card S)) * ∑ s, blockNorm M π τ μ s := by
    rw [hL, hv]
    unfold alignVec
    rw [map_smul, smul_eq_mul, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun s _ =>
      dVsoftDist_dirVec M F hF τ hτ hr hγ₀ hγ₁ μ θ s)
  calc (1 / Real.sqrt (Fintype.card S)) * ∑ s, blockNorm M π τ μ s
      = L v := hLv.symm
    _ ≤ |L v| := le_abs_self _
    _ = ‖L v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
    _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left (norm_alignVec_le M π τ μ) (norm_nonneg _)
    _ = ‖L‖ := mul_one _

/-! ### Mei's Eqs. (534)–(536) — the per-state lower bound -/
/-- **Mei's Eqs. (534)–(536), per state.** `‖block(s)‖₂ ≥ d(s)·c·|ζ(s,b)|`
for every action `b`. -/
theorem blockNorm_ge (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (hτ : 0 ≤ τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (w : S → A → ℝ) (hw : ∀ s a, (π s) a = softmax (fun a' => w s a') a)
    (μ : Dist S) (c : ℝ) (hc : ∀ s a, c ≤ (π s) a) (hc0 : 0 ≤ c)
    (s : S) (b : A) :
    dinfDist M π μ s * (c * |zetaSoft M π τ w s b|)
      ≤ blockNorm M π τ μ s := by
  classical
  set ζ : A → ℝ := fun a => zetaSoft M π τ w s a with hζ
  set d : ℝ := dinfDist M π μ s with hd
  have hdnn : 0 ≤ d := by
    rw [hd]; unfold dinfDist
    exact Finset.sum_nonneg fun s₀ _ => mul_nonneg (μ.nonneg s₀) (dinf_nonneg M hγ₀ π s₀ s)
  -- gradBlock s a = d * hMul (π s) ζ a
  have hgb : ∀ a : A, gradBlock M π τ μ s a = d * hMul (π s) ζ a := by
    intro a
    unfold gradBlock
    rw [hd, pi_advSoft_eq_hMul M π τ hτ hr hγ₀ hγ₁ w hw s a]
  -- blockNorm = d * ‖H(π)ζ‖₂
  have hbn : blockNorm M π τ μ s = d * Real.sqrt (∑ a, hMul (π s) ζ a ^ 2) := by
    unfold blockNorm
    rw [Finset.sum_congr rfl (fun a _ => by rw [hgb a] : ∀ a ∈ (univ : Finset A),
      gradBlock M π τ μ s a ^ 2 = (d * hMul (π s) ζ a) ^ 2)]
    rw [Finset.sum_congr rfl (fun a _ => by ring : ∀ a ∈ (univ : Finset A),
      (d * hMul (π s) ζ a) ^ 2 = d ^ 2 * hMul (π s) ζ a ^ 2)]
    rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hdnn]
  -- Lemma 23
  have hcent : ∑ a, ζ a = 0 := sum_zetaSoft M π τ w s
  have hL23 : c * Real.sqrt (∑ a, ζ a ^ 2) ≤ Real.sqrt (∑ a, hMul (π s) ζ a ^ 2) :=
    norm_hMul_ge (π s) ζ hcent c (fun a => hc s a) hc0
  -- ℓ∞ ≤ ℓ2
  have hinf : |ζ b| ≤ Real.sqrt (∑ a, ζ a ^ 2) := abs_le_sqrt_sum_sq ζ b
  rw [hbn]
  refine mul_le_mul_of_nonneg_left ?_ hdnn
  calc c * |ζ b| ≤ c * Real.sqrt (∑ a, ζ a ^ 2) :=
        mul_le_mul_of_nonneg_left hinf hc0
    _ ≤ Real.sqrt (∑ a, hMul (π s) ζ a ^ 2) := hL23

/-- **Mei et al., Eq. (536)** — the per-state gradient lower bound, which is
exactly `soft_lojasiewicz_of_grad`'s `hgrad` hypothesis, now discharged.

`Z` here must be an attained value, not a free upper bound: taking
`Z s := |ζ_θ(s, b s)|` for any selector `b` gives the statement Mei uses with
`b s` chosen to attain `‖ζ_θ(s)‖_∞`. -/
theorem soft_grad_lower (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 ≤ τ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (θ : E S A)
    (w : S → A → ℝ) (hw : ∀ s a, (F.toPolicy θ s) a = softmax (fun a' => w s a') a)
    (μ : Dist S) (c : ℝ) (hc : ∀ s a, c ≤ (F.toPolicy θ s) a) (hc0 : 0 ≤ c)
    (b : S → A) :
    (1 / Real.sqrt (Fintype.card S))
        * ∑ s, dinfDist M (F.toPolicy θ) μ s
            * (c * |zetaSoft M (F.toPolicy θ) τ w s (b s)|)
      ≤ ‖fderiv ℝ (fun t => VsoftDist M (F.toPolicy t) τ μ) θ‖ := by
  classical
  have hSnn : (0:ℝ) ≤ 1 / Real.sqrt (Fintype.card S) := by positivity
  refine le_trans ?_ (sum_blockNorm_le_norm M F hF τ hτ hr hγ₀ hγ₁ μ θ)
  refine mul_le_mul_of_nonneg_left ?_ hSnn
  refine Finset.sum_le_sum fun s _ => ?_
  exact blockNorm_ge M (F.toPolicy θ) τ hτ hr hγ₀ hγ₁ w hw μ c hc hc0 s (b s)

/-! ## 9. Mei's Lemma 15, unconditionally

`Ent4.soft_lojasiewicz_of_grad` left one hypothesis open: Mei's Eq. (536), which
it could not prove because Lemma 10 did not exist. It exists now, so the
hypothesis is discharged and Lemma 15 becomes an unconditional theorem.

One detail matters for the discharge. Ent4's `hgrad` quantifies `Z` as a *free
upper bound* (`∀ s a, |ζ_θ(s,a)| ≤ Z s`), and in that generality the hypothesis
is **false** — a large enough `Z` makes the left-hand side exceed any gradient.
What Mei's Eq. (536) actually asserts is the bound at `Z s = ‖ζ_θ(s)‖_∞`, the
*attained* sup. `soft_lojasiewicz` below therefore instantiates `Z` at the
argmax (`zetaArgmax`), which satisfies Ent4's hypothesis and is simultaneously
what `soft_grad_lower` delivers. Ent4's statement is not weakened: it is used
exactly as stated, at the instance that makes it true. -/
-- Need: a selector b attaining the sup of |ζ(s,·)|, so that
--   Z s := |ζ(s, b s)|  satisfies BOTH  (∀ a, |ζ(s,a)| ≤ Z s)  and  soft_grad_lower.
noncomputable def zetaArgmax (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ)
    (w : S → A → ℝ) (s : S) : A :=
  (Finset.exists_max_image (univ : Finset A) (fun a => |zetaSoft M π τ w s a|)
    univ_nonempty).choose

theorem zetaArgmax_spec (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ)
    (w : S → A → ℝ) (s : S) (a : A) :
    |zetaSoft M π τ w s a| ≤ |zetaSoft M π τ w s (zetaArgmax M π τ w s)| := by
  have h := (Finset.exists_max_image (univ : Finset A)
    (fun a => |zetaSoft M π τ w s a|) univ_nonempty).choose_spec
  exact h.2 a (mem_univ a)

/-- **Mei et al. (arXiv:2005.06392), Lemma 15 — the soft non-uniform
Łojasiewicz inequality, UNCONDITIONALLY.**

**VERBATIM:**

> **Lemma 15 (Non-uniform Łojasiewicz).** Suppose `μ(s) > 0` for all states
> `s ∈ S` and `π_θ(·|s) = softmax(θ(s,·))`. Then,
> ```
> ‖∂Ṽ^{π_θ}(μ)/∂θ‖₂ ≥ (√(2τ)/√S) · min_s √(μ(s)) · min_{s,a} π_θ(a|s)
>                        · ‖d^{π*_τ}_ρ/d^{π_θ}_μ‖_∞^{-1/2}
>                        · [Ṽ^{π*_τ}(ρ) − Ṽ^{π_θ}(ρ)]^{1/2}
> ```

This is `Ent4.soft_lojasiewicz_of_grad` with its `hgrad` hypothesis — Mei's
Eq. (536) — **discharged**, by `soft_grad_lower`. The gradient `G` is no longer
a free real bounded below by an assumption: it is the actual operator norm
`‖fderiv ℝ (fun t => Ṽ^{π_t}(μ)) θ‖`, and `Z s` is the actual attained
`‖ζ_θ(s)‖_∞` rather than an arbitrary upper bound. -/
theorem soft_lojasiewicz (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 < τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (θ : E S A)
    (w : S → A → ℝ) (hw : ∀ s a, (F.toPolicy θ s) a = softmax (fun a' => w s a') a)
    (μ : Dist S) (hμ : ∀ s, 0 < μ s) (ρ : Dist S)
    (c : ℝ) (hc : ∀ s a, c ≤ (F.toPolicy θ s) a) (hc0 : 0 ≤ c)
    (sqm : ℝ) (hsqm : ∀ s, sqm ≤ Real.sqrt (μ s)) (hsqm0 : 0 ≤ sqm)
    (m : ℝ) (hm0 : 0 ≤ m)
    (hmle : ∀ s, dinfDist M (softOptimalPolicy M τ hτ hγ₀ hγ₁) ρ s
                  ≤ m * dinfDist M (F.toPolicy θ) μ s) :
    Real.sqrt (2 * τ)
        * (sqm * (c * Real.sqrt
            ((∑ s, ρ s * VsoftStarDisc M τ s)
              - ∑ s, ρ s * VsoftDisc M (F.toPolicy θ) τ s)))
      ≤ ‖fderiv ℝ (fun t => VsoftDist M (F.toPolicy t) τ μ) θ‖
          * (Real.sqrt (Fintype.card S) * Real.sqrt m) := by
  classical
  set π : Policy S A := F.toPolicy θ with hπ
  set b : S → A := fun s => zetaArgmax M π τ w s with hb
  set Z : S → ℝ := fun s => |zetaSoft M π τ w s (b s)| with hZdef
  refine soft_lojasiewicz_of_grad M τ hτ hr hγ₀ hγ₁ π w hw μ hμ ρ
    Z (fun s a => zetaArgmax_spec M π τ w s a) (fun s => abs_nonneg _)
    c hc hc0 sqm hsqm hsqm0 m hm0 hmle
    (‖fderiv ℝ (fun t => VsoftDist M (F.toPolicy t) τ μ) θ‖) ?_
  exact soft_grad_lower M F hF τ hτ.le hr hγ₀ hγ₁ θ w hw μ c hc hc0 b
end Eq532


/-! ## 10. Type match

Each main result is restated here **with its own binders, written out fresh**,
and inhabited by the proof term above. A statement that had been reshaped,
weakened, or had a binder quietly dropped would fail to elaborate. -/

section TypeMatch

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-- The soft value splits as `V + τ·ℍ`. -/
example : ∀ (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ),
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 → ∀ (s₀ : S),
    VsoftDisc M π τ s₀ = Vinf M π s₀ + τ * discEntropy M π s₀ :=
  fun M π τ hr hγ₀ hγ₁ s₀ => VsoftDisc_split M π τ hr hγ₀ hγ₁ s₀

/-- `Ṽ^{π_θ}(s₀)` is Fréchet differentiable in `θ`. -/
example : ∀ (M : FiniteMDP S A) (F : VecPolicy S A (E S A)),
    (∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a) →
    ∀ (τ : ℝ), 0 ≤ τ → (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (θ : E S A) (s₀ : S),
    HasFDerivAt (fun t => VsoftDisc M (F.toPolicy t) τ s₀)
      (dVsoft M (F.toPolicy θ) τ θ s₀) θ :=
  fun M F hF τ hτ hr hγ₀ hγ₁ θ s₀ =>
    hasFDerivAt_VsoftDisc M F hF τ hτ hr hγ₀ hγ₁ θ s₀

/-- `Ṽ^{π_θ}(μ)` is Fréchet differentiable in `θ`. -/
example : ∀ (M : FiniteMDP S A) (F : VecPolicy S A (E S A)),
    (∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a) →
    ∀ (τ : ℝ), 0 ≤ τ → (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (μ : Dist S) (θ : E S A),
    HasFDerivAt (fun t => VsoftDist M (F.toPolicy t) τ μ)
      (dVsoftDist M (F.toPolicy θ) τ μ θ) θ :=
  fun M F hF τ hτ hr hγ₀ hγ₁ μ θ =>
    hasFDerivAt_VsoftDist M F hF τ hτ hr hγ₀ hγ₁ μ θ

/-- **Mei's Lemma 10**, Eq. (17): the soft policy gradient coordinate formula.

`∂Ṽ^{π_θ}(μ)/∂θ(s,a) = d^{π_θ}_μ(s) · π_θ(a|s) · Ã^{π_θ}(s,a)`, with the
paper's `1/(1−γ)` absorbed into this repo's unnormalized `dinfDist`. -/
example : ∀ (M : FiniteMDP S A) (F : VecPolicy S A (E S A)),
    (∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a) →
    ∀ (τ : ℝ), 0 ≤ τ → (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (μ : Dist S) (θ : E S A) (s : S) (a : A),
    dVsoftDist M (F.toPolicy θ) τ μ θ (EuclideanSpace.single (s, a) (1:ℝ))
      = dinfDist M (F.toPolicy θ) μ s
        * ((F.toPolicy θ s) a * advSoft M (F.toPolicy θ) τ s a) :=
  fun M F hF τ hτ hr hγ₀ hγ₁ μ θ s a =>
    dVsoftDist_single M F hF τ hτ hr hγ₀ hγ₁ μ θ s a

/-- **Mei's Lemma 23**, Eq. (701), on uniform-centered vectors. -/
example : ∀ (π : Dist A) (x : A → ℝ), (∑ a, x a = 0) →
    ∀ (m : ℝ), (∀ a, m ≤ π a) → 0 ≤ m →
    m * Real.sqrt (∑ a, x a ^ 2) ≤ Real.sqrt (∑ b, hMul π x b ^ 2) :=
  fun π x hx m hm hm0 => norm_hMul_ge π x hx m hm hm0

/-- **Mei's Eq. (534)**: the Lemma 10 gradient block is `H(π(·|s))·ζ_θ(s)`. -/
example : ∀ (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ), 0 ≤ τ →
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (w : S → A → ℝ), (∀ s a, (π s) a = softmax (fun a' => w s a') a) →
    ∀ (s : S) (a : A),
    (π s) a * advSoft M π τ s a = hMul (π s) (fun a' => zetaSoft M π τ w s a') a :=
  fun M π τ hτ hr hγ₀ hγ₁ w hw s a =>
    pi_advSoft_eq_hMul M π τ hτ hr hγ₀ hγ₁ w hw s a

/-- **Mei's Eq. (532)**: the per-state block decomposition of `‖∇Ṽ‖₂`. -/
example : ∀ (M : FiniteMDP S A) (F : VecPolicy S A (E S A)),
    (∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a) →
    ∀ (τ : ℝ), 0 ≤ τ → (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (μ : Dist S) (θ : E S A),
    (1 / Real.sqrt (Fintype.card S)) * ∑ s, blockNorm M (F.toPolicy θ) τ μ s
      ≤ ‖fderiv ℝ (fun t => VsoftDist M (F.toPolicy t) τ μ) θ‖ :=
  fun M F hF τ hτ hr hγ₀ hγ₁ μ θ =>
    sum_blockNorm_le_norm M F hF τ hτ hr hγ₀ hγ₁ μ θ

/-- **Mei's Eq. (536)** — the hypothesis `Ent4.soft_lojasiewicz_of_grad` had to
assume, now proved. -/
example : ∀ (M : FiniteMDP S A) (F : VecPolicy S A (E S A)),
    (∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a) →
    ∀ (τ : ℝ), 0 ≤ τ → (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (θ : E S A) (w : S → A → ℝ),
    (∀ s a, (F.toPolicy θ s) a = softmax (fun a' => w s a') a) →
    ∀ (μ : Dist S) (c : ℝ), (∀ s a, c ≤ (F.toPolicy θ s) a) → 0 ≤ c →
    ∀ (b : S → A),
    (1 / Real.sqrt (Fintype.card S))
        * ∑ s, dinfDist M (F.toPolicy θ) μ s
            * (c * |zetaSoft M (F.toPolicy θ) τ w s (b s)|)
      ≤ ‖fderiv ℝ (fun t => VsoftDist M (F.toPolicy t) τ μ) θ‖ :=
  fun M F hF τ hτ hr hγ₀ hγ₁ θ w hw μ c hc hc0 b =>
    soft_grad_lower M F hF τ hτ hr hγ₀ hγ₁ θ w hw μ c hc hc0 b

/-- **Mei's Lemma 15, unconditional.** -/
example : ∀ (M : FiniteMDP S A) (F : VecPolicy S A (E S A)),
    (∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a) →
    ∀ (τ : ℝ) (hτ : 0 < τ),
    (∀ s a, |M.r s a| ≤ 1) → ∀ (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1),
    ∀ (θ : E S A) (w : S → A → ℝ),
    (∀ s a, (F.toPolicy θ s) a = softmax (fun a' => w s a') a) →
    ∀ (μ : Dist S), (∀ s, 0 < μ s) → ∀ (ρ : Dist S),
    ∀ (c : ℝ), (∀ s a, c ≤ (F.toPolicy θ s) a) → 0 ≤ c →
    ∀ (sqm : ℝ), (∀ s, sqm ≤ Real.sqrt (μ s)) → 0 ≤ sqm →
    ∀ (m : ℝ), 0 ≤ m →
    (∀ s, dinfDist M (softOptimalPolicy M τ hτ hγ₀ hγ₁) ρ s
            ≤ m * dinfDist M (F.toPolicy θ) μ s) →
    Real.sqrt (2 * τ)
        * (sqm * (c * Real.sqrt
            ((∑ s, ρ s * VsoftStarDisc M τ s)
              - ∑ s, ρ s * VsoftDisc M (F.toPolicy θ) τ s)))
      ≤ ‖fderiv ℝ (fun t => VsoftDist M (F.toPolicy t) τ μ) θ‖
          * (Real.sqrt (Fintype.card S) * Real.sqrt m) :=
  fun M F hF τ hτ hr hγ₀ hγ₁ θ w hw μ hμ ρ c hc hc0 sqm hsqm hsqm0 m hm0 hmle =>
    soft_lojasiewicz M F hF τ hτ hr hγ₀ hγ₁ θ w hw μ hμ ρ c hc hc0
      sqm hsqm hsqm0 m hm0 hmle

end TypeMatch

#print axioms VsoftDisc_split
#print axioms advGapSoft_add_entGap_eq
#print axioms Gsoft_self
#print axioms VsoftDisc_error_eq
#print axioms hasFDerivAt_VsoftDisc
#print axioms hasFDerivAt_VsoftDist
#print axioms dGsoft_single
#print axioms dVsoftDist_single
#print axioms advSoft_sub_zetaSoft
#print axioms quadForm_ge
#print axioms norm_hMul_ge
#print axioms pi_advSoft_eq_hMul
#print axioms sum_zetaSoft
#print axioms norm_dirVec_le
#print axioms norm_alignVec_le
#print axioms dVsoftDist_dirVec
#print axioms sum_blockNorm_le_norm
#print axioms blockNorm_ge
#print axioms soft_grad_lower
#print axioms soft_lojasiewicz

end Proofs
end PolicyGradient
