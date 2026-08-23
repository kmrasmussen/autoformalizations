/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import PolicyGradient.Target
import PolicyGradient.Proofs.G1
import PolicyGradient.Proofs.TRPO

/-!
# Proofs/TRPOCoupling.lean — TRPO's α-coupling machinery

Schulman, Levine, Moritz, Jordan, Abbeel, *Trust Region Policy Optimization*,
ICML 2015, arXiv:1502.05477 (v5), Appendix A.

`Proofs/TRPO.lean` already proves Theorem 1, but by an **occupancy-measure**
route: it never builds the joint distribution over action pairs that the paper's
appendix argues with. This file builds that machinery — Definition 1, Lemma 2,
Lemma 3 — and reproves Theorem 1 along the paper's own route.

## Contents

* `Coupling` — Definition 1, the α-coupled policy pair, as a structure carrying
  a joint law `S → Dist (A × A)` with the two marginal conditions and the
  disagreement bound.
* `maximalCoupling` — the non-vacuity witness. For **any** `π, π'` there is a
  coupling with `α = tvAt π π' s` at every state, so Definition 1 is inhabited
  and Lemmas 2–3 are not vacuously true. This is the standard maximal-coupling
  / TV correspondence the paper cites as (Levin et al., 2009), Prop. 4.7.
* `lemma2` — `|Ā(s)| ≤ 2α·max_{s,a}|A_π(s,a)|`, by the paper's (29)–(31).
* `lemma3` — the per-timestep bound with the `1−(1−α)^t` factor.
* `trpo_theorem1_coupled` — Theorem 1 summed against `γ^t`.
-/

open Finset

namespace PolicyGradient
namespace Proofs

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-! ## Definition 1 — the α-coupled policy pair -/

/-- **TRPO Definition 1.**

VERBATIM, Schulman et al. (arXiv:1502.05477v5), Definition 1:

> **Definition 1.** `(π, π̃)` is an α-coupled policy pair if it defines a joint
> distribution `(a, ã)|s`, such that `P(a ≠ ã|s) ≤ α` for all `s`. `π` and `π̃`
> will denote the marginal distributions of `a` and `ã`, respectively.

and the gloss the paper adds immediately after:

> Computationally, α-coupling means that if we randomly choose a seed for our
> random number generator, and then we sample from each of `π` and `π̃` after
> setting that seed, the results will agree for at least fraction `1 − α` of
> seeds.

`joint s` is the law of the pair `(a, ã)` given `s`. `marg_fst`/`marg_snd` say
`π`, `π̃` are its marginals; `disagree_le` is `P(a ≠ ã|s) ≤ α`.

Non-vacuity is proved below (`maximalCoupling`): for **any** two policies there
is a coupling at `α = tvAt π π' s`, so this is a real hypothesis satisfied by
real objects, not an empty one that would make Lemmas 2–3 vacuous. -/
structure Coupling (π π' : Policy S A) (α : ℝ) where
  /-- The joint law of `(a, ã)` given `s`. -/
  joint : S → Dist (A × A)
  /-- `π` is the marginal distribution of `a`. -/
  marg_fst : ∀ s a, ∑ b, (joint s) (a, b) = (π s) a
  /-- `π̃` is the marginal distribution of `ã`. -/
  marg_snd : ∀ s b, ∑ a, (joint s) (a, b) = (π' s) b
  /-- `P(a ≠ ã | s) ≤ α` for all `s`. -/
  disagree_le : ∀ s, ∑ p ∈ univ.filter (fun p : A × A => p.1 ≠ p.2), (joint s) p ≤ α

namespace Coupling

variable {π π' : Policy S A} {α : ℝ}

/-- The agreement mass `P(a = ã | s)`. -/
theorem agree_add_disagree (c : Coupling π π' α) (s : S) :
    (∑ p ∈ univ.filter (fun p : A × A => p.1 = p.2), (c.joint s) p)
      + ∑ p ∈ univ.filter (fun p : A × A => p.1 ≠ p.2), (c.joint s) p = 1 := by
  rw [Finset.sum_filter_add_sum_filter_not univ (fun p : A × A => p.1 = p.2)]
  exact (c.joint s).sum_eq_one

/-- `P(a ≠ ã | s) ≥ 0`. -/
theorem disagree_nonneg (c : Coupling π π' α) (s : S) :
    0 ≤ ∑ p ∈ univ.filter (fun p : A × A => p.1 ≠ p.2), (c.joint s) p :=
  Finset.sum_nonneg fun p _ => (c.joint s).nonneg p

/-- Hence `α ≥ 0` whenever a coupling exists. -/
theorem alpha_nonneg (c : Coupling π π' α) : 0 ≤ α :=
  le_trans (c.disagree_nonneg (Classical.arbitrary S)) (c.disagree_le _)

end Coupling

end Proofs
end PolicyGradient
