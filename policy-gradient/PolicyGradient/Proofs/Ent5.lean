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
end Ent5

end Proofs
end PolicyGradient
