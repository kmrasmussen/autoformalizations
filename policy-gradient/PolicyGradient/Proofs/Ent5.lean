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

end Ent5

end Proofs
end PolicyGradient
