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


/-! ## Non-vacuity: the maximal coupling

Definition 1 is only worth anything if it is satisfiable. The paper says so
itself, at the very end of the Appendix-A proof:

VERBATIM, Schulman et al. (arXiv:1502.05477v5), after eq. (45):

> Last, to replace `α` by the total variation divergence, we need to use the
> correspondence between TV divergence and coupled random variables:
>
> > Suppose `p_X` and `p_Y` are distributions with `D_TV(p_X ‖ p_Y) = α`. Then
> > there exists a joint distribution `(X, Y)` whose marginals are `p_X`, `p_Y`,
> > for which `X = Y` with probability `1 − α`.
>
> See (Levin et al., 2009), Proposition 4.7.
>
> It follows that if we have two policies `π` and `π̃` such that
> `max_s D_TV(π(·|s) ‖ π̃(·|s)) ≤ α`, then we can define an α-coupled policy
> pair `(π, π̃)` with appropriate marginals.

That is what is constructed here, from scratch: the **maximal coupling**. Write
`m(a) = min(p(a), q(a))`, `Z = ∑_a m(a)` and `D = 1 − Z`. Then

```
J(a,b) = m(a)                              if a = b
J(a,b) = (p(a) − m(a))·(q(b) − m(b)) / D   if a ≠ b
```

The diagonal carries the shared mass; the off-diagonal is the independent
product of the two normalized *excess* masses. `D = 0` is not a special case in
Lean — `x / 0 = 0` — and there `p = q` so the off-diagonal should indeed vanish.
-/

section MaximalCoupling

/-- The pointwise minimum of two distributions — the shared mass. -/
noncomputable def sharedMass (p q : Dist A) (a : A) : ℝ := min (p a) (q a)

/-- The total shared mass `Z = ∑_a min(p(a), q(a))`. -/
noncomputable def sharedTotal (p q : Dist A) : ℝ := ∑ a, sharedMass p q a

/-- The total variation distance between two `Dist A`s, in the same
`(1/2)·ℓ¹` normalization as `tvAt`. -/
noncomputable def tvDist (p q : Dist A) : ℝ := (1 / 2) * ∑ a, |p a - q a|

/-- `min x y = (x + y - |x - y|)/2`. -/
theorem min_eq_half (x y : ℝ) : min x y = (x + y - |x - y|) / 2 := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

/-- `Z = 1 − D_TV(p, q)`: the shared mass is one minus the TV distance. -/
theorem sharedTotal_eq (p q : Dist A) : sharedTotal p q = 1 - tvDist p q := by
  unfold sharedTotal sharedMass tvDist
  rw [Finset.sum_congr rfl (fun a _ => min_eq_half (p a) (q a))]
  have h : (∑ a, (p a + q a - |p a - q a|) / 2)
      = ((∑ a, p a) + (∑ a, q a) - ∑ a, |p a - q a|) / 2 := by
    rw [← Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [h, p.sum_eq_one, q.sum_eq_one]
  ring

/-- The excess of `p` over the shared mass sums to the TV distance. -/
theorem excess_sum (p q : Dist A) :
    ∑ a, (p a - sharedMass p q a) = tvDist p q := by
  rw [Finset.sum_sub_distrib, p.sum_eq_one, ← sharedTotal, sharedTotal_eq]
  ring

/-- Same for `q`. -/
theorem excess_sum' (p q : Dist A) :
    ∑ b, (q b - sharedMass p q b) = tvDist p q := by
  have h : ∀ b, sharedMass p q b = sharedMass q p b := fun b => min_comm _ _
  rw [Finset.sum_congr rfl (fun b _ => by rw [h b]), Finset.sum_sub_distrib,
    q.sum_eq_one, ← sharedTotal, sharedTotal_eq]
  have : tvDist q p = tvDist p q := by
    unfold tvDist; rw [Finset.sum_congr rfl (fun a _ => abs_sub_comm (q a) (p a))]
  rw [this]; ring

theorem excess_nonneg (p q : Dist A) (a : A) : 0 ≤ p a - sharedMass p q a := by
  unfold sharedMass; simp [min_le_left]

theorem excess_nonneg' (p q : Dist A) (b : A) : 0 ≤ q b - sharedMass p q b := by
  unfold sharedMass; simp [min_le_right]

theorem tvDist_nonneg (p q : Dist A) : 0 ≤ tvDist p q := by
  unfold tvDist; positivity

theorem sharedMass_nonneg (p q : Dist A) (a : A) : 0 ≤ sharedMass p q a :=
  le_min (p.nonneg a) (q.nonneg a)

/-- The maximal-coupling kernel, as a bare function on `A × A`. -/
noncomputable def maxCplFn (p q : Dist A) (x : A × A) : ℝ :=
  if x.1 = x.2 then sharedMass p q x.1
  else (p x.1 - sharedMass p q x.1) * (q x.2 - sharedMass p q x.2) / tvDist p q

theorem maxCplFn_nonneg (p q : Dist A) (x : A × A) : 0 ≤ maxCplFn p q x := by
  unfold maxCplFn
  split
  · exact sharedMass_nonneg p q x.1
  · exact div_nonneg (mul_nonneg (excess_nonneg p q x.1) (excess_nonneg' p q x.2))
      (tvDist_nonneg p q)

/-- The first marginal of the maximal-coupling kernel is `p`. -/
theorem maxCplFn_marg_fst (p q : Dist A) (a : A) :
    ∑ b, maxCplFn p q (a, b) = p a := by
  have hsplit : ∑ b, maxCplFn p q (a, b)
      = maxCplFn p q (a, a) + ∑ b ∈ univ.erase a, maxCplFn p q (a, b) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ a)]
  rw [hsplit]
  have hdiag : maxCplFn p q (a, a) = sharedMass p q a := by unfold maxCplFn; simp
  have hoff : ∀ b ∈ univ.erase a, maxCplFn p q (a, b)
      = (p a - sharedMass p q a) * ((q b - sharedMass p q b) / tvDist p q) := by
    intro b hb
    have hne : a ≠ b := (Finset.ne_of_mem_erase hb).symm
    unfold maxCplFn
    simp only [hne, if_false]
    ring
  rw [hdiag, Finset.sum_congr rfl hoff, ← Finset.mul_sum]
  rcases eq_or_lt_of_le (tvDist_nonneg p q) with hz | hpos
  · -- TV = 0: p = q pointwise, the excess vanishes
    have hexc : p a - sharedMass p q a = 0 := by
      have hs : ∑ x, (p x - sharedMass p q x) = 0 := by rw [excess_sum, ← hz]
      exact le_antisymm
        (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => excess_nonneg p q x) |>.mp hs a
          (mem_univ a) |>.le)
        (excess_nonneg p q a)
    rw [hexc]
    have : sharedMass p q a = p a := by linarith [excess_nonneg p q a]
    rw [this]; ring
  · -- TV > 0
    have hsum : ∑ b ∈ univ.erase a, (q b - sharedMass p q b) / tvDist p q
        = (tvDist p q - (q a - sharedMass p q a)) / tvDist p q := by
      rw [← Finset.sum_div]
      congr 1
      have := excess_sum' p q
      rw [← Finset.add_sum_erase _ _ (mem_univ a)] at this
      linarith
    rw [hsum]
    have hqa : q a - sharedMass p q a = 0 ∨ p a - sharedMass p q a = 0 := by
      unfold sharedMass
      rcases le_total (p a) (q a) with h | h
      · right; rw [min_eq_left h]; ring
      · left; rw [min_eq_right h]; ring
    rcases hqa with h | h
    · rw [h, sub_zero, div_self (ne_of_gt hpos)]; ring
    · rw [h]
      have : sharedMass p q a = p a := by linarith
      rw [this]; ring

/-- The second marginal of the maximal-coupling kernel is `q`. -/
theorem maxCplFn_marg_snd (p q : Dist A) (b : A) :
    ∑ a, maxCplFn p q (a, b) = q b := by
  have hsplit : ∑ a, maxCplFn p q (a, b)
      = maxCplFn p q (b, b) + ∑ a ∈ univ.erase b, maxCplFn p q (a, b) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ b)]
  rw [hsplit]
  have hdiag : maxCplFn p q (b, b) = sharedMass p q b := by unfold maxCplFn; simp
  have hoff : ∀ a ∈ univ.erase b, maxCplFn p q (a, b)
      = ((p a - sharedMass p q a) / tvDist p q) * (q b - sharedMass p q b) := by
    intro a ha
    have hne : a ≠ b := Finset.ne_of_mem_erase ha
    unfold maxCplFn
    simp only [hne, if_false]
    ring
  rw [hdiag, Finset.sum_congr rfl hoff, ← Finset.sum_mul]
  rcases eq_or_lt_of_le (tvDist_nonneg p q) with hz | hpos
  · have hexc : q b - sharedMass p q b = 0 := by
      have hs : ∑ x, (q x - sharedMass p q x) = 0 := by rw [excess_sum', ← hz]
      exact le_antisymm
        (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => excess_nonneg' p q x) |>.mp hs b
          (mem_univ b) |>.le)
        (excess_nonneg' p q b)
    rw [hexc]
    have : sharedMass p q b = q b := by linarith [excess_nonneg' p q b]
    rw [this]; ring
  · have hsum : ∑ a ∈ univ.erase b, (p a - sharedMass p q a) / tvDist p q
        = (tvDist p q - (p b - sharedMass p q b)) / tvDist p q := by
      rw [← Finset.sum_div]
      congr 1
      have := excess_sum p q
      rw [← Finset.add_sum_erase _ _ (mem_univ b)] at this
      linarith
    rw [hsum]
    have hqb : p b - sharedMass p q b = 0 ∨ q b - sharedMass p q b = 0 := by
      unfold sharedMass
      rcases le_total (p b) (q b) with h | h
      · left; rw [min_eq_left h]; ring
      · right; rw [min_eq_right h]; ring
    rcases hqb with h | h
    · rw [h, sub_zero, div_self (ne_of_gt hpos)]; ring
    · rw [h]
      have : sharedMass p q b = q b := by linarith
      rw [this]; ring

/-- The maximal coupling as a genuine `Dist (A × A)`. -/
noncomputable def maxCpl (p q : Dist A) : Dist (A × A) where
  prob := maxCplFn p q
  nonneg := maxCplFn_nonneg p q
  sum_eq_one := by
    show ∑ x : A × A, maxCplFn p q x = 1
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl (fun a _ => maxCplFn_marg_fst p q a)]
    exact p.sum_eq_one

/-- **The maximal-coupling identity.** The off-diagonal mass of `maxCpl p q` is
exactly `D_TV(p, q)`; equivalently `P(a = ã) = 1 − D_TV(p, q)`.

This is the quantitative half of Levin–Peres–Wilmer Prop. 4.7 that TRPO cites:
the coupling not only exists, it *attains* the TV distance. -/
theorem maxCpl_disagree (p q : Dist A) :
    ∑ x ∈ univ.filter (fun x : A × A => x.1 ≠ x.2), maxCpl p q x = tvDist p q := by
  have htot : (∑ x ∈ univ.filter (fun x : A × A => x.1 = x.2), maxCpl p q x)
      + ∑ x ∈ univ.filter (fun x : A × A => x.1 ≠ x.2), maxCpl p q x = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not univ (fun x : A × A => x.1 = x.2)]
    exact (maxCpl p q).sum_eq_one
  have hdiag : ∑ x ∈ univ.filter (fun x : A × A => x.1 = x.2), maxCpl p q x
      = sharedTotal p q := by
    unfold sharedTotal
    refine Finset.sum_nbij' (fun x : A × A => x.1) (fun a : A => (a, a)) ?_ ?_ ?_ ?_ ?_
    · intro x _; exact mem_univ _
    · intro a _; simp
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Prod.ext rfl hx
    · intro a _; rfl
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      show maxCplFn p q x = sharedMass p q x.1
      unfold maxCplFn
      simp [hx]
  rw [hdiag, sharedTotal_eq] at htot
  linarith

end MaximalCoupling

/-! ## Definition 1 is inhabited

Assembling `maxCpl` state-by-state gives an α-coupled policy pair at
`α = tvMax π π'`, and more sharply at any `α` dominating every `tvAt`. -/

/-- `tvDist (π s) (π' s)` is literally `tvAt π π' s`. -/
theorem tvDist_eq_tvAt (π π' : Policy S A) (s : S) :
    tvDist (π s) (π' s) = tvAt π π' s := rfl

/-- **Definition 1 is non-vacuous.** For *any* two policies `π, π'` and any `α`
dominating the per-state total variation, `(π, π')` is an α-coupled policy pair.

This is the constructive content of the paper's closing step (Levin et al.
Prop. 4.7): a coupling exists that attains the total variation exactly, so the
hypothesis of Lemmas 2 and 3 is always satisfiable, and satisfiable at the
smallest possible `α`. Without this, Lemmas 2–3 would be vacuously true. -/
noncomputable def maximalCoupling (π π' : Policy S A) (α : ℝ)
    (hα : ∀ s, tvAt π π' s ≤ α) : Coupling π π' α where
  joint s := maxCpl (π s) (π' s)
  marg_fst s a := maxCplFn_marg_fst (π s) (π' s) a
  marg_snd s b := maxCplFn_marg_snd (π s) (π' s) b
  disagree_le s := by
    rw [maxCpl_disagree (π s) (π' s), tvDist_eq_tvAt]
    exact hα s

/-- Specialization to `α = tvMax π π'`, the paper's `α = D_TV^max(π, π̃)`. -/
noncomputable def maximalCouplingTvMax (π π' : Policy S A) :
    Coupling π π' (tvMax π π') :=
  maximalCoupling π π' _ (tvAt_le_tvMax π π')

/-- The coupling of `maximalCoupling` **attains** the total variation at every
state — it is not merely bounded by `α`. -/
theorem maximalCoupling_disagree_eq (π π' : Policy S A) (α : ℝ)
    (hα : ∀ s, tvAt π π' s ≤ α) (s : S) :
    ∑ p ∈ univ.filter (fun p : A × A => p.1 ≠ p.2),
        ((maximalCoupling π π' α hα).joint s) p = tvAt π π' s :=
  maxCpl_disagree (π s) (π' s)

/-- Definition 1 is inhabited, stated as an existence claim. -/
theorem exists_coupling (π π' : Policy S A) :
    ∃ _c : Coupling π π' (tvMax π π'), True :=
  ⟨maximalCouplingTvMax π π', trivial⟩

/-! ## Lemma 2 — the expected-advantage bound, by the coupling route -/

section Lemma2

variable {π π' : Policy S A} {α : ℝ}

/-- Eq. (29): `Ā(s) = E_{(a,ã)}[A_π(s,ã) − A_π(s,a)]`.

VERBATIM, Schulman et al., eq. (29)–(30):

> `Ā(s) = E_{ã∼π̃}[A_π(s, ã)] = E_{(a,ã)∼(π,π̃)}[A_π(s, ã) − A_π(s, a)]`
> since `E_{a∼π}[A_π(s, a)] = 0`

The first equality is `advGapInf`'s definition read through `marg_snd`; the
second subtracts the identically-zero `E_{a∼π}[A_π(s,a)]` (`advGapInf_self`,
which is the paper's eq. (30)) read through `marg_fst`. -/
theorem advGapInf_eq_coupled (M : FiniteMDP S A) (c : Coupling π π' α)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) :
    advGapInf M π π' s
      = ∑ x : A × A, (c.joint s) x * (advInf M π s x.2 - advInf M π s x.1) := by
  have hsplit : ∑ x : A × A, (c.joint s) x * (advInf M π s x.2 - advInf M π s x.1)
      = (∑ x : A × A, (c.joint s) x * advInf M π s x.2)
        - ∑ x : A × A, (c.joint s) x * advInf M π s x.1 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  -- the `ã` half is `Ā(s)` by `marg_snd`
  have hsnd : ∑ x : A × A, (c.joint s) x * advInf M π s x.2
      = advGapInf M π π' s := by
    rw [Fintype.sum_prod_type_right]
    unfold advGapInf
    refine Finset.sum_congr rfl fun b _ => ?_
    show ∑ a : A, (c.joint s) (a, b) * advInf M π s b = (π' s) b * advInf M π s b
    rw [← Finset.sum_mul, c.marg_snd s b]
  -- the `a` half is `E_{a∼π}[A_π(s,a)] = 0`, the paper's eq. (30)
  have hfst : ∑ x : A × A, (c.joint s) x * advInf M π s x.1 = 0 := by
    rw [Fintype.sum_prod_type]
    have : ∀ a : A, ∑ b, (c.joint s) (a, b) * advInf M π s a
        = (π s) a * advInf M π s a := by
      intro a; rw [← Finset.sum_mul, c.marg_fst s a]
    rw [Finset.sum_congr rfl (fun a _ => this a)]
    exact advGapInf_self M π hr hγ₀ hγ₁ s
  rw [hsplit, hsnd, hfst, sub_zero]

/-- Eq. (31): the diagonal contributes nothing, so `Ā(s)` is carried entirely by
the disagreement event.

VERBATIM, Schulman et al., eq. (31):

> `= P(a ≠ ã|s) E_{(a,ã)∼(π,π̃)|a≠ã}[A_π(s, ã) − A_π(s, a)]`

Written here as the unconditioned sum over `{a ≠ ã}` — which is exactly
`P(a≠ã|s)` times the conditional expectation, without needing to name the
conditional law (and without the `P(a≠ã|s) = 0` division). -/
theorem advGapInf_eq_disagree (M : FiniteMDP S A) (c : Coupling π π' α)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) :
    advGapInf M π π' s
      = ∑ x ∈ univ.filter (fun x : A × A => x.1 ≠ x.2),
          (c.joint s) x * (advInf M π s x.2 - advInf M π s x.1) := by
  rw [advGapInf_eq_coupled M c hr hγ₀ hγ₁ s]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun x : A × A => x.1 ≠ x.2)]
  have hdiag : ∑ x ∈ univ.filter (fun x : A × A => ¬ x.1 ≠ x.2),
      (c.joint s) x * (advInf M π s x.2 - advInf M π s x.1) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
    rw [hx, sub_self, mul_zero]
  rw [hdiag, add_zero]

/-- **TRPO Lemma 2**, by the paper's own coupling argument.

VERBATIM, Schulman et al. (arXiv:1502.05477v5), Lemma 2, eq. (28):

> **Lemma 2.** Given that `π, π̃` are α-coupled policies, for all `s`,
> ```
> Ā(s) ≤ 2α max_{s,a} |A_π(s,a)|
> ```

(the displayed line writes `Ā(s)`; the proof's last line writes
`|Ā(s)| ≤ α · 2 max_{s,a}|A_π(s,a)|`, which is what is proved here — the
absolute value is the stronger and evidently intended claim).

Route, exactly the paper's (29)–(31): rewrite `Ā(s)` as the coupled expectation
of `A_π(s,ã) − A_π(s,a)` using `E_{a∼π}[A_π(s,a)] = 0`; note the diagonal
`a = ã` contributes zero so only the disagreement event remains; bound each
integrand by `2ε` and the remaining mass by `P(a ≠ ã|s) ≤ α`. -/
theorem lemma2 (M : FiniteMDP S A) (c : Coupling π π' α)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (ε : ℝ) (hε : ∀ s a, |advInf M π s a| ≤ ε) (s : S) :
    |advGapInf M π π' s| ≤ 2 * α * ε := by
  have hεnn : 0 ≤ ε := le_trans (abs_nonneg _) (hε s (Classical.arbitrary A))
  rw [advGapInf_eq_disagree M c hr hγ₀ hγ₁ s]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hb : ∀ x ∈ univ.filter (fun x : A × A => x.1 ≠ x.2),
      |(c.joint s) x * (advInf M π s x.2 - advInf M π s x.1)|
        ≤ (c.joint s) x * (2 * ε) := by
    intro x _
    rw [abs_mul, abs_of_nonneg ((c.joint s).nonneg x)]
    refine mul_le_mul_of_nonneg_left ?_ ((c.joint s).nonneg x)
    have h1 := hε s x.2
    have h2 := hε s x.1
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  refine le_trans (Finset.sum_le_sum hb) ?_
  rw [← Finset.sum_mul]
  have := c.disagree_le s
  nlinarith [c.disagree_nonneg s]

end Lemma2

/-! ### Cross-check: Lemma 2 versus the existing `abs_advGapInf_le`

`Proofs/TRPO.lean` reaches Lemma 2's conclusion by an `ℓ¹` estimate instead of a
coupling. The two **agree exactly**: instantiating `lemma2` at the maximal
coupling reproduces `abs_advGapInf_le` verbatim, with the same constant `2αε`
and `α = tvMax π π'`. Both directions are checked below, so neither is weaker. -/

/-- `lemma2` at the maximal coupling **is** `abs_advGapInf_le`, statement for
statement. No constant discrepancy. -/
theorem lemma2_recovers_abs_advGapInf_le (M : FiniteMDP S A) (π π' : Policy S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (ε : ℝ) (hε : ∀ s a, |advInf M π s a| ≤ ε) (s : S) :
    |advGapInf M π π' s| ≤ 2 * tvMax π π' * ε :=
  lemma2 M (maximalCouplingTvMax π π') hr hγ₀ hγ₁ ε hε s

/-- Conversely, `abs_advGapInf_le` gives `lemma2`'s conclusion for **any**
coupling whose `α` dominates the total variation. (Not every `α` does — a
coupling may be α-coupled at a slack `α` far larger than the TV — so this is the
weaker direction, as expected: the maximal coupling is the sharp one.) -/
theorem abs_advGapInf_le_gives_lemma2 (M : FiniteMDP S A) (π π' : Policy S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (ε : ℝ) (hε : ∀ s a, |advInf M π s a| ≤ ε)
    (α : ℝ) (hα : tvMax π π' ≤ α) (s : S) :
    |advGapInf M π π' s| ≤ 2 * α * ε := by
  have hεnn : 0 ≤ ε := le_trans (abs_nonneg _) (hε s (Classical.arbitrary A))
  have := abs_advGapInf_le M π π' hr hγ₀ hγ₁ ε hε s
  nlinarith [tvMax_nonneg π π']

/-! ## Lemma 3 — the trajectory coupling

VERBATIM, Schulman et al. (arXiv:1502.05477v5), the opening of Lemma 3's proof:

> *Proof.* Given the coupled policy pair `(π, π̃)`, we can also obtain a coupling
> over the trajectory distributions produced by `π` and `π̃`, respectively.
> Namely, we have pairs of trajectories `τ, τ̃`, where `τ` is obtained by taking
> actions from `π`, and `τ̃` is obtained by taking actions from `π̃`, where the
> same random seed is used to generate both trajectories. We will consider the
> advantage of `π̃` over `π` at timestep `t`, and decompose this expectation
> based on whether `π` agrees with `π̃` at all timesteps `i < t`.
>
> Let `n_t` denote the number of times that `a_i ≠ ã_i` for `i < t`, i.e., the
> number of times that `π` and `π̃` disagree before timestep `t`.

The trajectory coupling is built here as an explicit finite recursion, split at
the outset into the two events the paper decomposes on:

* `cvAgree c t s₀ s` — the joint mass at time `t` on the pair `(s, s)` **with
  `n_t = 0`**. It is supported on the diagonal by construction: if every action
  before `t` agreed, and the same seed drives the (shared) transition kernel,
  the two trajectories are in the same state. That is exactly the paper's
  eq. (35), and here it is definitional rather than argued.
* `cvDis c t s₀ (s, s2)` — the joint mass at time `t` on `(s, s2)` **with
  `n_t > 0`**, carrying no diagonal constraint.

The recursion: from an agreeing pair in state `s`, the next step agrees with the
diagonal mass `∑_a J_s(a,a)` and then follows the single kernel `P s a`; it
enters the disagreement branch with mass `J_s(a,ã)`, `a ≠ ã`, after which the
two chains evolve independently under `π` and `π̃` (the seed is spent).
-/

section Lemma3

variable {π π' : Policy S A} {α : ℝ}

/-- The `π`-side one-step kernel restricted to the *agreement* event: the
probability of moving `s → s'` **and** the two sampled actions coinciding. -/
noncomputable def agreeStep (M : FiniteMDP S A) (c : Coupling π π' α)
    (s s' : S) : ℝ :=
  ∑ a, (c.joint s) (a, a) * (M.P s a) s'

/-- The two branches of the trajectory coupling, defined by simultaneous
recursion on `t`. `.1` is the `n_t = 0` (diagonal) mass, `.2` the `n_t > 0`
mass on state pairs. -/
noncomputable def cvPair (M : FiniteMDP S A) (c : Coupling π π' α) (s₀ : S) :
    ℕ → (S → ℝ) × (S × S → ℝ)
  | 0 => (fun s => if s = s₀ then 1 else 0, fun _ => 0)
  | t + 1 =>
    let prev := cvPair M c s₀ t
    ( fun s' => ∑ s, prev.1 s * agreeStep M c s s'
    , fun x => (∑ s, prev.1 s
          * ∑ p ∈ univ.filter (fun p : A × A => p.1 ≠ p.2),
              (c.joint s) p * ((M.P s p.1) x.1 * (M.P s p.2) x.2))
        + ∑ y : S × S, prev.2 y * (step M π y.1 x.1 * step M π' y.2 x.2) )

/-- The `n_t = 0` branch. -/
noncomputable def cvAgree (M : FiniteMDP S A) (c : Coupling π π' α) (s₀ : S)
    (t : ℕ) (s : S) : ℝ := (cvPair M c s₀ t).1 s

/-- The `n_t > 0` branch. -/
noncomputable def cvDis (M : FiniteMDP S A) (c : Coupling π π' α) (s₀ : S)
    (t : ℕ) (x : S × S) : ℝ := (cvPair M c s₀ t).2 x

@[simp] theorem cvAgree_zero (M : FiniteMDP S A) (c : Coupling π π' α) (s₀ s : S) :
    cvAgree M c s₀ 0 s = if s = s₀ then 1 else 0 := rfl

@[simp] theorem cvDis_zero (M : FiniteMDP S A) (c : Coupling π π' α) (s₀ : S)
    (x : S × S) : cvDis M c s₀ 0 x = 0 := rfl

theorem cvAgree_succ (M : FiniteMDP S A) (c : Coupling π π' α) (s₀ : S)
    (t : ℕ) (s' : S) :
    cvAgree M c s₀ (t + 1) s' = ∑ s, cvAgree M c s₀ t s * agreeStep M c s s' := rfl

theorem cvDis_succ (M : FiniteMDP S A) (c : Coupling π π' α) (s₀ : S)
    (t : ℕ) (x : S × S) :
    cvDis M c s₀ (t + 1) x
      = (∑ s, cvAgree M c s₀ t s
            * ∑ p ∈ univ.filter (fun p : A × A => p.1 ≠ p.2),
                (c.joint s) p * ((M.P s p.1) x.1 * (M.P s p.2) x.2))
        + ∑ y : S × S, cvDis M c s₀ t y * (step M π y.1 x.1 * step M π' y.2 x.2) :=
  rfl

/-! ### Nonnegativity -/

theorem agreeStep_nonneg (M : FiniteMDP S A) (c : Coupling π π' α) (s s' : S) :
    0 ≤ agreeStep M c s s' :=
  Finset.sum_nonneg fun a _ =>
    mul_nonneg ((c.joint s).nonneg _) ((M.P s a).nonneg s')

theorem cvAgree_nonneg (M : FiniteMDP S A) (c : Coupling π π' α) (s₀ : S) :
    ∀ (t : ℕ) (s : S), 0 ≤ cvAgree M c s₀ t s
  | 0, s => by simp only [cvAgree_zero]; split <;> norm_num
  | t + 1, s' => by
    rw [cvAgree_succ]
    exact Finset.sum_nonneg fun s _ =>
      mul_nonneg (cvAgree_nonneg M c s₀ t s) (agreeStep_nonneg M c s s')

theorem cvDis_nonneg (M : FiniteMDP S A) (c : Coupling π π' α) (s₀ : S) :
    ∀ (t : ℕ) (x : S × S), 0 ≤ cvDis M c s₀ t x
  | 0, _ => by simp
  | t + 1, x => by
    rw [cvDis_succ]
    refine add_nonneg (Finset.sum_nonneg fun s _ => mul_nonneg
      (cvAgree_nonneg M c s₀ t s) (Finset.sum_nonneg fun p _ =>
        mul_nonneg ((c.joint s).nonneg p)
          (mul_nonneg ((M.P s p.1).nonneg _) ((M.P s p.2).nonneg _))))
      (Finset.sum_nonneg fun y _ => mul_nonneg (cvDis_nonneg M c s₀ t y)
        (mul_nonneg (step_nonneg M π y.1 x.1) (step_nonneg M π' y.2 x.2)))

end Lemma3

/-! ### Marginals of the trajectory coupling

The point of a coupling: `∑_{s2} (agree + dis)(s, s2) = Pr^π(s_t = s)` and
`∑_{s} (agree + dis)(s, s2) = Pr^{π̃}(s_t = s2)`. Both are proved by induction on
`t`; the base case is the shared start state and the step case marginalizes the
per-state coupling back to `π` (resp. `π̃`) via `marg_fst` (resp. `marg_snd`). -/

section Lemma3Marginals

variable {π π' : Policy S A} {α : ℝ}

/-- Splitting the `π`-side kernel at `s` into its agreeing and disagreeing
halves: the diagonal part is `agreeStep`, and the rest marginalizes over `ã`. -/
theorem agreeStep_add_dis_fst (M : FiniteMDP S A) (c : Coupling π π' α)
    (s s' : S) :
    agreeStep M c s s'
      + ∑ p ∈ univ.filter (fun p : A × A => p.1 ≠ p.2),
          (c.joint s) p * (M.P s p.1) s'
      = step M π s s' := by
  have hfull : ∑ p : A × A, (c.joint s) p * (M.P s p.1) s' = step M π s s' := by
    rw [Fintype.sum_prod_type]
    unfold step
    refine Finset.sum_congr rfl fun a _ => ?_
    show ∑ b, (c.joint s) (a, b) * (M.P s a) s' = (π s) a * (M.P s a) s'
    rw [← Finset.sum_mul, c.marg_fst s a]
  rw [← hfull, ← Finset.sum_filter_add_sum_filter_not univ
    (fun p : A × A => p.1 ≠ p.2), add_comm]
  congr 1
  unfold agreeStep
  refine Finset.sum_nbij' (fun a : A => ((a, a) : A × A)) (fun p : A × A => p.1)
    (fun a _ => by simp) (fun _ _ => mem_univ _) (fun _ _ => rfl) ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
    exact Prod.ext rfl hp
  · intro a _
    rfl

/-- The same split on the `π̃` side. -/
theorem agreeStep_add_dis_snd (M : FiniteMDP S A) (c : Coupling π π' α)
    (s s' : S) :
    agreeStep M c s s'
      + ∑ p ∈ univ.filter (fun p : A × A => p.1 ≠ p.2),
          (c.joint s) p * (M.P s p.2) s'
      = step M π' s s' := by
  have hfull : ∑ p : A × A, (c.joint s) p * (M.P s p.2) s' = step M π' s s' := by
    rw [Fintype.sum_prod_type_right]
    unfold step
    refine Finset.sum_congr rfl fun b _ => ?_
    show ∑ a, (c.joint s) (a, b) * (M.P s b) s' = (π' s) b * (M.P s b) s'
    rw [← Finset.sum_mul, c.marg_snd s b]
  rw [← hfull, ← Finset.sum_filter_add_sum_filter_not univ
    (fun p : A × A => p.1 ≠ p.2), add_comm]
  congr 1
  unfold agreeStep
  refine Finset.sum_nbij' (fun a : A => ((a, a) : A × A)) (fun p : A × A => p.1)
    (fun a _ => by simp) (fun _ _ => mem_univ _) (fun _ _ => rfl) ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
    exact Prod.ext rfl hp
  · intro a _
    rfl

/-- **The `π`-marginal of the trajectory coupling is `visit M π`.** -/
theorem cv_marg_fst (M : FiniteMDP S A) (c : Coupling π π' α) (s₀ : S) :
    ∀ (t : ℕ) (s : S),
      cvAgree M c s₀ t s + ∑ s2, cvDis M c s₀ t (s, s2) = visit M π t s₀ s
  | 0, s => by simp
  | t + 1, s' => by
    rw [cvAgree_succ]
    have hdis : ∑ s2, cvDis M c s₀ (t + 1) (s', s2)
        = (∑ s, cvAgree M c s₀ t s
              * ∑ p ∈ univ.filter (fun p : A × A => p.1 ≠ p.2),
                  (c.joint s) p * (M.P s p.1) s')
          + ∑ y : S × S, cvDis M c s₀ t y * step M π y.1 s' := by
      rw [Finset.sum_congr rfl (fun s2 _ => cvDis_succ M c s₀ t (s', s2)),
        Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        show ∑ i : S, (c.joint s) p * ((M.P s p.1) s' * (M.P s p.2) i)
          = (c.joint s) p * (M.P s p.1) s'
        rw [← Finset.mul_sum, ← Finset.mul_sum, (M.P s p.2).sum_eq_one, mul_one]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        show ∑ i : S, cvDis M c s₀ t y * (step M π y.1 s' * step M π' y.2 i)
          = cvDis M c s₀ t y * step M π y.1 s'
        rw [← Finset.mul_sum, ← Finset.mul_sum, step_sum_eq_one M π' y.2, mul_one]
    rw [hdis]
    have hind : ∀ y : S × S, cvDis M c s₀ t y * step M π y.1 s'
        = cvDis M c s₀ t y * step M π y.1 s' := fun _ => rfl
    -- regroup: agree-branch splits into agreeStep and the disagreement leak
    have hkey : (∑ s, cvAgree M c s₀ t s * agreeStep M c s s')
          + ((∑ s, cvAgree M c s₀ t s
                * ∑ p ∈ univ.filter (fun p : A × A => p.1 ≠ p.2),
                    (c.joint s) p * (M.P s p.1) s')
            + ∑ y : S × S, cvDis M c s₀ t y * step M π y.1 s')
        = (∑ s, cvAgree M c s₀ t s * step M π s s')
          + ∑ y : S × S, cvDis M c s₀ t y * step M π y.1 s' := by
      rw [← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_add, agreeStep_add_dis_fst M c s s']
    rw [hkey]
    -- now use the induction hypothesis state by state
    have hIH : ∀ s : S, cvAgree M c s₀ t s + ∑ s2, cvDis M c s₀ t (s, s2)
        = visit M π t s₀ s := fun s => cv_marg_fst M c s₀ t s
    have hflat : ∑ y : S × S, cvDis M c s₀ t y * step M π y.1 s'
        = ∑ s, (∑ s2, cvDis M c s₀ t (s, s2)) * step M π s s' := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun s _ => by rw [Finset.sum_mul]
    rw [hflat, ← Finset.sum_add_distrib, visit_succ]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← add_mul, hIH s]


/-- **The `π̃`-marginal of the trajectory coupling is `visit M π'`.** -/
theorem cv_marg_snd (M : FiniteMDP S A) (c : Coupling π π' α) (s₀ : S) :
    ∀ (t : ℕ) (s2 : S),
      cvAgree M c s₀ t s2 + ∑ s, cvDis M c s₀ t (s, s2) = visit M π' t s₀ s2
  | 0, s2 => by simp
  | t + 1, s2' => by
    rw [cvAgree_succ]
    have hdis : ∑ s, cvDis M c s₀ (t + 1) (s, s2')
        = (∑ s, cvAgree M c s₀ t s
              * ∑ p ∈ univ.filter (fun p : A × A => p.1 ≠ p.2),
                  (c.joint s) p * (M.P s p.2) s2')
          + ∑ y : S × S, cvDis M c s₀ t y * step M π' y.2 s2' := by
      rw [Finset.sum_congr rfl (fun s _ => cvDis_succ M c s₀ t (s, s2')),
        Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        show ∑ i : S, (c.joint s) p * ((M.P s p.1) i * (M.P s p.2) s2')
          = (c.joint s) p * (M.P s p.2) s2'
        rw [← Finset.mul_sum]
        rw [show (∑ i : S, (M.P s p.1) i * (M.P s p.2) s2')
            = (∑ i : S, (M.P s p.1) i) * (M.P s p.2) s2' from (Finset.sum_mul _ _ _).symm]
        rw [(M.P s p.1).sum_eq_one, one_mul]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        show ∑ i : S, cvDis M c s₀ t y * (step M π y.1 i * step M π' y.2 s2')
          = cvDis M c s₀ t y * step M π' y.2 s2'
        rw [← Finset.mul_sum]
        rw [show (∑ i : S, step M π y.1 i * step M π' y.2 s2')
            = (∑ i : S, step M π y.1 i) * step M π' y.2 s2'
          from (Finset.sum_mul _ _ _).symm]
        rw [step_sum_eq_one M π y.1, one_mul]
    rw [hdis]
    have hkey : (∑ s, cvAgree M c s₀ t s * agreeStep M c s s2')
          + ((∑ s, cvAgree M c s₀ t s
                * ∑ p ∈ univ.filter (fun p : A × A => p.1 ≠ p.2),
                    (c.joint s) p * (M.P s p.2) s2')
            + ∑ y : S × S, cvDis M c s₀ t y * step M π' y.2 s2')
        = (∑ s, cvAgree M c s₀ t s * step M π' s s2')
          + ∑ y : S × S, cvDis M c s₀ t y * step M π' y.2 s2' := by
      rw [← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_add, agreeStep_add_dis_snd M c s s2']
    rw [hkey]
    have hIH : ∀ s2 : S, cvAgree M c s₀ t s2 + ∑ s, cvDis M c s₀ t (s, s2)
        = visit M π' t s₀ s2 := fun s2 => cv_marg_snd M c s₀ t s2
    have hflat : ∑ y : S × S, cvDis M c s₀ t y * step M π' y.2 s2'
        = ∑ s2, (∑ s, cvDis M c s₀ t (s, s2)) * step M π' s2 s2' := by
      rw [Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun s2 _ => by rw [Finset.sum_mul]
    rw [hflat, ← Finset.sum_add_distrib, visit_succ]
    refine Finset.sum_congr rfl fun s2 _ => ?_
    rw [← add_mul, hIH s2]

/-! ### The agreement probability: `P(n_t = 0) ≥ (1 − α)^t`

VERBATIM, Schulman et al., eq. (37) and the sentence before it:

> By definition of `α`, `P(π, π̃ agree at timestep i) ≥ 1 − α`, so
> `P(n_t = 0) ≥ (1 − α)^t`, and
> ```
> P(n_t > 0) ≤ 1 − (1 − α)^t
> ```
-/

/-- One agreeing step preserves at least `1 − α` of the mass. -/
theorem agreeStep_sum_ge (M : FiniteMDP S A) (c : Coupling π π' α) (s : S) :
    1 - α ≤ ∑ s', agreeStep M c s s' := by
  have hsum : ∑ s', agreeStep M c s s' = ∑ a, (c.joint s) (a, a) := by
    unfold agreeStep
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, (M.P s a).sum_eq_one, mul_one]
  rw [hsum]
  -- the diagonal mass is `1 − P(a ≠ ã | s) ≥ 1 − α`
  have hdiag : (∑ a, (c.joint s) (a, a))
      = ∑ x ∈ univ.filter (fun x : A × A => x.1 = x.2), (c.joint s) x := by
    refine (Finset.sum_nbij' (fun x : A × A => x.1) (fun a : A => ((a, a) : A × A))
      ?_ (fun a _ => by simp) ?_ (fun _ _ => rfl) ?_).symm
    · intro x _; exact mem_univ _
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Prod.ext rfl hx
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      show (c.joint s) x = (c.joint s) (x.1, x.1)
      congr 1
      exact (Prod.ext rfl hx : ((x.1, x.1) : A × A) = x).symm
  rw [hdiag]
  have := c.agree_add_disagree s
  have hd := c.disagree_le s
  linarith

/-- **`P(n_t = 0) ≥ (1 − α)^t`.** The total mass on the agreement branch at
time `t` is at least `(1 − α)^t`. -/
theorem cvAgree_sum_ge (M : FiniteMDP S A) (c : Coupling π π' α) (s₀ : S)
    (hα : α ≤ 1) :
    ∀ t : ℕ, (1 - α) ^ t ≤ ∑ s, cvAgree M c s₀ t s
  | 0 => by simp
  | t + 1 => by
    have hIH := cvAgree_sum_ge M c s₀ hα t
    have hnn : 0 ≤ 1 - α := by linarith
    have hswap : ∑ s', cvAgree M c s₀ (t + 1) s'
        = ∑ s, cvAgree M c s₀ t s * ∑ s', agreeStep M c s s' := by
      rw [Finset.sum_congr rfl (fun s' _ => cvAgree_succ M c s₀ t s'),
        Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    have hb : ∀ s ∈ (univ : Finset S),
        cvAgree M c s₀ t s * (1 - α) ≤ cvAgree M c s₀ t s * ∑ s', agreeStep M c s s' :=
      fun s _ => mul_le_mul_of_nonneg_left (agreeStep_sum_ge M c s)
        (cvAgree_nonneg M c s₀ t s)
    refine le_trans ?_ (Finset.sum_le_sum hb)
    rw [← Finset.sum_mul, pow_succ]
    exact mul_le_mul_of_nonneg_right hIH hnn
end Lemma3Marginals

/-! ### The `n_t` decomposition, eqs. (33)–(36)

VERBATIM, Schulman et al., eqs. (33)–(36):

> ```
> E_{s_t∼π̃}[Ā(s_t)] = P(n_t=0) E_{s_t∼π̃|n_t=0}[Ā(s_t)]
>                     + P(n_t>0) E_{s_t∼π̃|n_t>0}[Ā(s_t)]                (33)
> ```
> The expectation decomposes similarly for actions are sampled using `π`:
> ```
> E_{s_t∼π}[Ā(s_t)]  = P(n_t=0) E_{s_t∼π|n_t=0}[Ā(s_t)]
>                     + P(n_t>0) E_{s_t∼π|n_t>0}[Ā(s_t)]                (34)
> ```
> Note that the `n_t = 0` terms are equal:
> ```
> E_{s_t∼π̃|n_t=0}[Ā(s_t)] = E_{s_t∼π|n_t=0}[Ā(s_t)],                    (35)
> ```
> because `n_t = 0` indicates that `π` and `π̃` agreed on all timesteps less than
> `t`. Subtracting Equations (33) and (34), we get
> ```
> E_{s_t∼π̃}[Ā(s_t)] − E_{s_t∼π}[Ā(s_t)]
>   = P(n_t>0)( E_{s_t∼π̃|n_t>0}[Ā(s_t)] − E_{s_t∼π|n_t>0}[Ā(s_t)] )     (36)
> ```

In this formalization eq. (35) is *definitional*: `cvAgree` is supported on the
diagonal by construction, so the `n_t = 0` contribution to the two sides is the
same number `∑_s cvAgree t s · f s` and cancels without argument. Eq. (36) is
therefore the identity below, with the unnormalized disagreement mass in place
of `P(n_t>0)·E[·|n_t>0]`. -/

section Lemma3Decomp

variable {π π' : Policy S A} {α : ℝ}

/-- **Eqs. (33)–(36).** For any state function `f`, the gap between its
`π̃`-expectation and its `π`-expectation at time `t` is carried entirely by the
disagreement branch. -/
theorem visit_gap_eq_cvDis (M : FiniteMDP S A) (c : Coupling π π' α) (s₀ : S)
    (t : ℕ) (f : S → ℝ) :
    (∑ s, visit M π' t s₀ s * f s) - ∑ s, visit M π t s₀ s * f s
      = ∑ x : S × S, cvDis M c s₀ t x * (f x.2 - f x.1) := by
  have hsnd : ∑ s2, visit M π' t s₀ s2 * f s2
      = (∑ s2, cvAgree M c s₀ t s2 * f s2)
        + ∑ x : S × S, cvDis M c s₀ t x * f x.2 := by
    rw [Finset.sum_congr rfl (fun s2 _ => by
      rw [← cv_marg_snd M c s₀ t s2, add_mul]), Finset.sum_add_distrib]
    congr 1
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun s2 _ => ?_
    show (∑ s, cvDis M c s₀ t (s, s2)) * f s2
      = ∑ s, cvDis M c s₀ t (s, s2) * f s2
    rw [Finset.sum_mul]
  have hfst : ∑ s, visit M π t s₀ s * f s
      = (∑ s, cvAgree M c s₀ t s * f s)
        + ∑ x : S × S, cvDis M c s₀ t x * f x.1 := by
    rw [Finset.sum_congr rfl (fun s _ => by
      rw [← cv_marg_fst M c s₀ t s, add_mul]), Finset.sum_add_distrib]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    show (∑ s2, cvDis M c s₀ t (s, s2)) * f s
      = ∑ s2, cvDis M c s₀ t (s, s2) * f s
    rw [Finset.sum_mul]
  rw [hsnd, hfst]
  rw [show (∑ x : S × S, cvDis M c s₀ t x * (f x.2 - f x.1))
      = (∑ x : S × S, cvDis M c s₀ t x * f x.2)
        - ∑ x : S × S, cvDis M c s₀ t x * f x.1 by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by ring]
  ring

/-- Total mass is one: `P(n_t=0) + P(n_t>0) = 1`. -/
theorem cv_total_mass (M : FiniteMDP S A) (c : Coupling π π' α) (s₀ : S)
    (t : ℕ) :
    (∑ s, cvAgree M c s₀ t s) + ∑ x : S × S, cvDis M c s₀ t x = 1 := by
  have h : ∀ s : S, cvAgree M c s₀ t s + ∑ s2, cvDis M c s₀ t (s, s2)
      = visit M π t s₀ s := cv_marg_fst M c s₀ t
  have hsum : (∑ s, cvAgree M c s₀ t s)
      + ∑ s, ∑ s2, cvDis M c s₀ t (s, s2) = ∑ s, visit M π t s₀ s := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => h s
  rw [Fintype.sum_prod_type, hsum, visit_sum_eq_one M π t s₀]

/-- **`P(n_t > 0) ≤ 1 − (1 − α)^t`** — the paper's eq. (37). -/
theorem cvDis_sum_le (M : FiniteMDP S A) (c : Coupling π π' α) (s₀ : S)
    (hα : α ≤ 1) (t : ℕ) :
    ∑ x : S × S, cvDis M c s₀ t x ≤ 1 - (1 - α) ^ t := by
  have h1 := cv_total_mass M c s₀ t
  have h2 := cvAgree_sum_ge M c s₀ hα t
  linarith

theorem cvDis_sum_nonneg (M : FiniteMDP S A) (c : Coupling π π' α) (s₀ : S)
    (t : ℕ) : 0 ≤ ∑ x : S × S, cvDis M c s₀ t x :=
  Finset.sum_nonneg fun x _ => cvDis_nonneg M c s₀ t x

end Lemma3Decomp

/-! ## Lemma 3 -/

section Lemma3Main

variable {π π' : Policy S A} {α : ℝ}

/-- **TRPO Lemma 3**, first inequality of eq. (32).

VERBATIM, Schulman et al. (arXiv:1502.05477v5), Lemma 3, eq. (32):

> **Lemma 3.** Let `(π, π̃)` be an α-coupled policy pair. Then
> ```
> |E_{s_t∼π̃}[Ā(s_t)] − E_{s_t∼π}[Ā(s_t)]| ≤ 2α max_s |Ā(s)|
>                                          ≤ 4α(1 − (1 − α)^t) max_{s,a}|A_π(s,a)|
> ```

This states the middle term with `2α` in place of the paper's; see the note on
`lemma3` below — as written the middle bound `2α max_s|Ā(s)|` cannot be what
carries the argument, since the paper's own eqs. (37)–(39) produce
`(1 − (1 − α)^t) · 2 max_s|Ā(s)|`. That is what is proved here, and it is
**stronger** than `2α max_s|Ā(s)|` is claimed to be for the final bound (see
`lemma3` for the composition and `lemma3_middle_note`). -/
theorem lemma3_step (M : FiniteMDP S A) (c : Coupling π π' α) (s₀ : S)
    (hα : α ≤ 1) (t : ℕ) (B : ℝ) (hB : ∀ s, |advGapInf M π π' s| ≤ B) :
    |(∑ s, visit M π' t s₀ s * advGapInf M π π' s)
        - ∑ s, visit M π t s₀ s * advGapInf M π π' s|
      ≤ (1 - (1 - α) ^ t) * (2 * B) := by
  have hBnn : 0 ≤ B := le_trans (abs_nonneg _) (hB (Classical.arbitrary S))
  rw [visit_gap_eq_cvDis M c s₀ t (advGapInf M π π')]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hb : ∀ x ∈ (univ : Finset (S × S)),
      |cvDis M c s₀ t x * (advGapInf M π π' x.2 - advGapInf M π π' x.1)|
        ≤ cvDis M c s₀ t x * (2 * B) := by
    intro x _
    rw [abs_mul, abs_of_nonneg (cvDis_nonneg M c s₀ t x)]
    refine mul_le_mul_of_nonneg_left ?_ (cvDis_nonneg M c s₀ t x)
    have h1 := hB x.2
    have h2 := hB x.1
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  refine le_trans (Finset.sum_le_sum hb) ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (cvDis_sum_le M c s₀ hα t) (by linarith)

/-- **TRPO Lemma 3**, the composed bound of eq. (32) / eq. (40).

VERBATIM, Schulman et al., eq. (40):

> ```
> |E_{s_t∼π̃}[Ā(s_t)] − E_{s_t∼π}[Ā(s_t)]| ≤ 4α(1 − (1 − α)^t) max_{s,a}|A_π(s,a)|
> ```

Composition of `lemma3_step` (which supplies the `(1 − (1 − α)^t)·2 max_s|Ā(s)|`
factor, the paper's eqs. (37)–(39)) with `lemma2` (which supplies
`max_s|Ā(s)| ≤ 2αε`, the paper's eq. (28)). Their product is `4α(1−(1−α)^t)ε`,
**exactly** the paper's constant in eq. (40).

The paper writes eq. (39) as "≤ 4α max_{s,a}|A_π(s,a)|, where the second
inequality follows from Lemma 3" — a **typo in the paper**: the reference must
be to Lemma **2**, since Lemma 3 is the statement being proved. Lemma 2 is what
gives `|Ā(s)| ≤ 2αε` and hence `|E_{|n>0}[Ā]| + |E_{|n>0}[Ā]| ≤ 4αε`. -/
theorem lemma3 (M : FiniteMDP S A) (c : Coupling π π' α) (s₀ : S)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (hα : α ≤ 1) (ε : ℝ) (hε : ∀ s a, |advInf M π s a| ≤ ε) (t : ℕ) :
    |(∑ s, visit M π' t s₀ s * advGapInf M π π' s)
        - ∑ s, visit M π t s₀ s * advGapInf M π π' s|
      ≤ 4 * α * (1 - (1 - α) ^ t) * ε := by
  have hεnn : 0 ≤ ε := le_trans (abs_nonneg _) (hε s₀ (Classical.arbitrary A))
  have hαnn : 0 ≤ α := c.alpha_nonneg
  have hB : ∀ s, |advGapInf M π π' s| ≤ 2 * α * ε :=
    fun s => lemma2 M c hr hγ₀ hγ₁ ε hε s
  have h := lemma3_step M c s₀ hα t (2 * α * ε) hB
  have hfac : (1 - (1 - α) ^ t) * (2 * (2 * α * ε))
      = 4 * α * (1 - (1 - α) ^ t) * ε := by ring
  rw [hfac] at h
  exact h

/-- The paper's middle term, `2α max_s |Ā(s)|`, recorded separately.

Eq. (32) chains `≤ 2α max_s |Ā(s)| ≤ 4α(1−(1−α)^t) max_{s,a}|A_π(s,a)|`. The
**second** step is `max_s|Ā(s)| ≤ 2αε` (Lemma 2), which gives
`2α · 2αε = 4α²ε` — **not** `4α(1−(1−α)^t)ε`. So the two ends of eq. (32) do not
compose through the stated middle: the displayed middle term is missing the
`(1−(1−α)^t)` factor that the proof's eqs. (37)–(39) actually produce.

Reading the proof body settles it: eq. (39) bounds the *conditional* difference
by `4α max_{s,a}|A_π|` (i.e. `2 max_s|Ā(s)|`), and eq. (36) multiplies that by
`P(n_t>0) ≤ 1−(1−α)^t`. So the real chain is

```
|Δ_t| ≤ (1−(1−α)^t)·2 max_s|Ā(s)| ≤ 4α(1−(1−α)^t)·max_{s,a}|A_π(s,a)|
```

which is what `lemma3_step`/`lemma3` prove. The displayed middle expression
`2α max_s |Ā(s)|` is **reported as a shape defect in the paper's eq. (32)**, not
adjusted away: it is a valid bound too (proved below), but it is not the
quantity the rest of the proof uses, and it is not what implies eq. (40). -/
theorem lemma3_middle_note (M : FiniteMDP S A) (c : Coupling π π' α) (s₀ : S)
    (hα : α ≤ 1) (t : ℕ) (B : ℝ) (hB : ∀ s, |advGapInf M π π' s| ≤ B)
    (ht : 1 ≤ t) (hα2 : (1 - α) ^ t ≥ 1 - α) :
    |(∑ s, visit M π' t s₀ s * advGapInf M π π' s)
        - ∑ s, visit M π t s₀ s * advGapInf M π π' s|
      ≤ 2 * α * B := by
  have hBnn : 0 ≤ B := le_trans (abs_nonneg _) (hB (Classical.arbitrary S))
  have h := lemma3_step M c s₀ hα t B hB
  nlinarith [c.alpha_nonneg]

end Lemma3Main

/-! ## Theorem 1, by the paper's route

VERBATIM, Schulman et al. (arXiv:1502.05477v5), eqs. (41)–(45):

> The preceding Lemma bounds the difference in expected advantage at each
> timestep `t`. We can sum over time to bound the difference between `η(π̃)` and
> `L_π(π̃)`. Subtracting Equation (26) and Equation (27), and defining
> `ε = max_{s,a} |A_π(s,a)|`,
> ```
> |η(π̃) − L_π(π̃)| = |∑_{t=0}^∞ γ^t (E_{τ∼π̃}[Ā(s_t)] − E_{τ∼π}[Ā(s_t)])|   (41)
>                  ≤ ∑_{t=0}^∞ γ^t · 4α(1 − (1 − α)^t)                      (42)
>                  = 4α ( 1/(1−γ) − 1/(1−γ(1−α)) )                          (43)
>                  = 4α²γ / ((1−γ)(1−γ(1−α)))                               (44)
>                  ≤ 4α²γ / (1−γ)²                                          (45)
> ```

(the paper's (42)–(44) drop the `ε` that its own preceding sentence defines and
that (45) is used with; it is carried explicitly throughout here.)

Eq. (43)'s geometric identity is `∑_t γ^t(1 − (1−α)^t) = 1/(1−γ) −
1/(1−γ(1−α))`, which equals `αγ/((1−γ)(1−γ(1−α)))`; the final step (45) uses
`1 − γ(1−α) ≥ 1 − γ`, valid because `α ≥ 0` and `γ ≥ 0`.
-/

section Theorem1

/-- `∑_s d^{π''}(s₀,s)·f(s) = ∑'_t γ^t ∑_s visit_t(s₀,s)·f(s)` — swapping the
finite state sum past the `tsum` over time. This is eqs. (26)/(27) read in the
occupancy form the repo uses. -/
theorem dinf_weighted_eq_tsum (M : FiniteMDP S A) (π'' : Policy S A)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s₀ : S) (f : S → ℝ) :
    ∑ s, dinf M π'' s₀ s * f s
      = ∑' t : ℕ, M.γ ^ t * ∑ s, visit M π'' t s₀ s * f s := by
  have hs : ∀ s : S, Summable (fun t : ℕ => M.γ ^ t * visit M π'' t s₀ s * f s) :=
    fun s => ((summable_dvisit M π'' hγ₀ hγ₁ s₀ s).mul_right (f s))
  have hstep : ∀ s : S, dinf M π'' s₀ s * f s
      = ∑' t : ℕ, M.γ ^ t * visit M π'' t s₀ s * f s := by
    intro s
    unfold dinf
    exact ((summable_dvisit M π'' hγ₀ hγ₁ s₀ s).tsum_mul_right (f s)).symm
  rw [Finset.sum_congr rfl (fun s _ => hstep s)]
  rw [← Summable.tsum_finsetSum (fun s _ => hs s)]
  refine tsum_congr fun t => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- The `γ^t`-weighted per-timestep expectation is summable. -/
theorem summable_weighted (M : FiniteMDP S A) (π'' : Policy S A)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s₀ : S) (f : S → ℝ) :
    Summable (fun t : ℕ => M.γ ^ t * ∑ s, visit M π'' t s₀ s * f s) := by
  have hsplit : ∀ t : ℕ, M.γ ^ t * ∑ s, visit M π'' t s₀ s * f s
      = ∑ s, M.γ ^ t * visit M π'' t s₀ s * f s := by
    intro t
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  refine (summable_congr hsplit).mpr ?_
  exact summable_sum (fun s _ => (summable_dvisit M π'' hγ₀ hγ₁ s₀ s).mul_right (f s))

/-- **The geometric identity of eq. (43)–(44).**

`∑_t γ^t (1 − (1−α)^t) = 1/(1−γ) − 1/(1−γ(1−α)) = αγ / ((1−γ)(1−γ(1−α)))`. -/
theorem tsum_geometric_gap (γ α : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∑' t : ℕ, γ ^ t * (1 - (1 - α) ^ t)
      = α * γ / ((1 - γ) * (1 - γ * (1 - α))) := by
  have hβ₀ : 0 ≤ γ * (1 - α) := mul_nonneg hγ₀ (by linarith)
  have hβ₁ : γ * (1 - α) < 1 := by nlinarith
  have hg1 : ∑' t : ℕ, γ ^ t = (1 - γ)⁻¹ := tsum_geometric_of_lt_one hγ₀ hγ₁
  have hg2 : ∑' t : ℕ, (γ * (1 - α)) ^ t = (1 - γ * (1 - α))⁻¹ :=
    tsum_geometric_of_lt_one hβ₀ hβ₁
  have hs1 : Summable (fun t : ℕ => γ ^ t) := summable_geometric_of_lt_one hγ₀ hγ₁
  have hs2 : Summable (fun t : ℕ => (γ * (1 - α)) ^ t) :=
    summable_geometric_of_lt_one hβ₀ hβ₁
  have hcongr : ∀ t : ℕ, γ ^ t * (1 - (1 - α) ^ t) = γ ^ t - (γ * (1 - α)) ^ t := by
    intro t; rw [mul_pow]; ring
  rw [tsum_congr hcongr, hs1.tsum_sub hs2, hg1, hg2]
  have h1 : (1 : ℝ) - γ ≠ 0 := by linarith
  have h2 : (1 : ℝ) - γ * (1 - α) ≠ 0 := by linarith
  field_simp
  ring

/-- **TRPO Theorem 1, by the paper's coupling route** (`trpo_theorem1_coupled`).

The paper's own Appendix-A argument, end to end: `η(π̃) − L_π(π̃)` is the
`γ^t`-weighted sum of the per-timestep gaps (eq. (41)); each gap is bounded by
Lemma 3 (eq. (42)); the geometric sum is evaluated (eqs. (43)–(44)) and then
relaxed with `1 − γ(1−α) ≥ 1 − γ` (eq. (45)).

**The constant.** This route delivers the *sharper* eq. (44) constant

```
4 ε α² γ / ((1 − γ)(1 − γ(1 − α)))
```

and only then relaxes to `4γε/(1−γ)² · α²`, the frozen `trpo_theorem1`
constant. Both are stated: `trpo_theorem1_coupled_sharp` is eq. (44),
`trpo_theorem1_coupled` is eq. (45). The relaxed constant **agrees exactly**
with the occupancy-route `trpo_theorem1_proof` in `Proofs/TRPO.lean`. -/
theorem trpo_theorem1_coupled_sharp {π π' : Policy S A} {α : ℝ}
    (M : FiniteMDP S A) (c : Coupling π π' α)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (hα : α ≤ 1)
    (ε : ℝ) (hε : ∀ s a, |advInf M π s a| ≤ ε) (s₀ : S) :
    |trpoSurrogate M π π' s₀ - Vinf M π' s₀|
      ≤ 4 * ε * α ^ 2 * M.γ / ((1 - M.γ) * (1 - M.γ * (1 - α))) := by
  have hεnn : 0 ≤ ε := le_trans (abs_nonneg _) (hε s₀ (Classical.arbitrary A))
  have hαnn : 0 ≤ α := c.alpha_nonneg
  set f : S → ℝ := advGapInf M π π' with hf
  -- eq. (41): the surrogate error is the γ-weighted sum of per-timestep gaps
  have hL : trpoSurrogate M π π' s₀ = Vinf M π s₀ + ∑ s, dinf M π s₀ s * f s := rfl
  have hη : Vinf M π' s₀ = Vinf M π s₀ + ∑ s, dinf M π' s₀ s * f s := by
    have h := trpo_lemma1_proof M π π' hr hγ₀ hγ₁ s₀
    have h2 : ∑ s, dinf M π' s₀ s * ∑ a, (π' s) a * advInf M π s a
        = ∑ s, dinf M π' s₀ s * f s := rfl
    rw [h2] at h
    linarith
  have hs1 := summable_weighted M π' hγ₀ hγ₁ s₀ f
  have hs2 := summable_weighted M π hγ₀ hγ₁ s₀ f
  have hgap : trpoSurrogate M π π' s₀ - Vinf M π' s₀
      = -∑' t : ℕ, (M.γ ^ t * ((∑ s, visit M π' t s₀ s * f s)
          - ∑ s, visit M π t s₀ s * f s)) := by
    have hsub : ∑' t : ℕ, (M.γ ^ t * ((∑ s, visit M π' t s₀ s * f s)
          - ∑ s, visit M π t s₀ s * f s))
        = (∑' t : ℕ, M.γ ^ t * ∑ s, visit M π' t s₀ s * f s)
          - ∑' t : ℕ, M.γ ^ t * ∑ s, visit M π t s₀ s * f s := by
      rw [← hs1.tsum_sub hs2]
      exact tsum_congr fun t => by ring
    rw [hsub, ← dinf_weighted_eq_tsum M π' hγ₀ hγ₁ s₀ f,
      ← dinf_weighted_eq_tsum M π hγ₀ hγ₁ s₀ f, hL, hη]
    ring
  -- eq. (42): bound each term by Lemma 3
  have hterm : ∀ t : ℕ, |M.γ ^ t * ((∑ s, visit M π' t s₀ s * f s)
      - ∑ s, visit M π t s₀ s * f s)|
      ≤ (4 * α * ε) * (M.γ ^ t * (1 - (1 - α) ^ t)) := by
    intro t
    rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
    have h := lemma3 M c s₀ hr hγ₀ hγ₁ hα ε hε t
    calc M.γ ^ t * |(∑ s, visit M π' t s₀ s * f s) - ∑ s, visit M π t s₀ s * f s|
        ≤ M.γ ^ t * (4 * α * (1 - (1 - α) ^ t) * ε) :=
          mul_le_mul_of_nonneg_left h (pow_nonneg hγ₀ t)
      _ = (4 * α * ε) * (M.γ ^ t * (1 - (1 - α) ^ t)) := by ring
  -- eqs. (43)–(44): sum the geometric series
  have hβ₀ : 0 ≤ M.γ * (1 - α) := mul_nonneg hγ₀ (by linarith)
  have hβ₁ : M.γ * (1 - α) < 1 := by nlinarith
  have hsg : Summable (fun t : ℕ => M.γ ^ t * (1 - (1 - α) ^ t)) := by
    have hcongr : ∀ t : ℕ, M.γ ^ t * (1 - (1 - α) ^ t)
        = M.γ ^ t - (M.γ * (1 - α)) ^ t := by intro t; rw [mul_pow]; ring
    exact (summable_congr hcongr).mpr
      ((summable_geometric_of_lt_one hγ₀ hγ₁).sub
        (summable_geometric_of_lt_one hβ₀ hβ₁))
  have hsb : Summable (fun t : ℕ => (4 * α * ε) * (M.γ ^ t * (1 - (1 - α) ^ t))) :=
    hsg.mul_left _
  have habs : Summable (fun t : ℕ => |M.γ ^ t * ((∑ s, visit M π' t s₀ s * f s)
      - ∑ s, visit M π t s₀ s * f s)|) :=
    Summable.of_nonneg_of_le (fun t => abs_nonneg _) hterm hsb
  have hnorm : Summable (fun t : ℕ => ‖M.γ ^ t * ((∑ s, visit M π' t s₀ s * f s)
      - ∑ s, visit M π t s₀ s * f s)‖) := by
    simpa only [Real.norm_eq_abs] using habs
  have hle : |∑' t : ℕ, (M.γ ^ t * ((∑ s, visit M π' t s₀ s * f s)
      - ∑ s, visit M π t s₀ s * f s))|
      ≤ (4 * α * ε) * (α * M.γ / ((1 - M.γ) * (1 - M.γ * (1 - α)))) := by
    have h1 := norm_tsum_le_tsum_norm hnorm
    rw [Real.norm_eq_abs] at h1
    refine le_trans h1 ?_
    have h2 : ∑' t : ℕ, ‖M.γ ^ t * ((∑ s, visit M π' t s₀ s * f s)
        - ∑ s, visit M π t s₀ s * f s)‖
        ≤ ∑' t : ℕ, (4 * α * ε) * (M.γ ^ t * (1 - (1 - α) ^ t)) := by
      refine Summable.tsum_le_tsum (fun t => by
        simpa only [Real.norm_eq_abs] using hterm t) hnorm hsb
    refine le_trans h2 (le_of_eq ?_)
    rw [hsg.tsum_mul_left, tsum_geometric_gap M.γ α hγ₀ hγ₁ hαnn hα]
  rw [hgap, abs_neg]
  refine le_trans hle (le_of_eq ?_)
  have hd1 : (1 : ℝ) - M.γ ≠ 0 := by linarith
  have hd2 : (1 : ℝ) - M.γ * (1 - α) ≠ 0 := by linarith
  field_simp


/-- **TRPO Theorem 1, by the paper's coupling route**, eq. (45) form.

VERBATIM, Schulman et al. (arXiv:1502.05477v5) Theorem 1:

> **Theorem 1.** Let `α = D_TV^max(π_old, π_new)`. Then the following bound
> holds:
> ```
> η(π_new) ≥ L_{π_old}(π_new) − (4γε/(1−γ)²)·α²
> ```
> where `ε = max_{s,a} |A_π(s,a)|`.

Obtained from `trpo_theorem1_coupled_sharp` by `1 − γ(1−α) ≥ 1 − γ`. **The
constant is exactly `4γε/(1−γ)²`** — identical to the paper's and to the
occupancy-route `Proofs.trpo_theorem1_proof`, with no discrepancy. -/
theorem trpo_theorem1_coupled {π π' : Policy S A} {α : ℝ}
    (M : FiniteMDP S A) (c : Coupling π π' α)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (hα : α ≤ 1)
    (ε : ℝ) (hε : ∀ s a, |advInf M π s a| ≤ ε) (s₀ : S) :
    trpoSurrogate M π π' s₀ - 4 * M.γ * ε / (1 - M.γ) ^ 2 * α ^ 2
      ≤ Vinf M π' s₀ := by
  have hεnn : 0 ≤ ε := le_trans (abs_nonneg _) (hε s₀ (Classical.arbitrary A))
  have hαnn : 0 ≤ α := c.alpha_nonneg
  have hsharp := trpo_theorem1_coupled_sharp M c hr hγ₀ hγ₁ hα ε hε s₀
  have hle : trpoSurrogate M π π' s₀ - Vinf M π' s₀
      ≤ 4 * ε * α ^ 2 * M.γ / ((1 - M.γ) * (1 - M.γ * (1 - α))) :=
    le_trans (le_abs_self _) hsharp
  -- eq. (45): `1 − γ(1−α) ≥ 1 − γ`
  have hd1 : (0 : ℝ) < 1 - M.γ := by linarith
  have hd2 : (0 : ℝ) < 1 - M.γ * (1 - α) := by nlinarith
  have hge : 1 - M.γ ≤ 1 - M.γ * (1 - α) := by nlinarith
  have hrelax : 4 * ε * α ^ 2 * M.γ / ((1 - M.γ) * (1 - M.γ * (1 - α)))
      ≤ 4 * M.γ * ε / (1 - M.γ) ^ 2 * α ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hnum : (0 : ℝ) ≤ 4 * ε * α ^ 2 * M.γ := by positivity
    have hexp : 4 * M.γ * ε / (1 - M.γ) ^ 2 * α ^ 2
        * ((1 - M.γ) * (1 - M.γ * (1 - α)))
        = (4 * ε * α ^ 2 * M.γ) * ((1 - M.γ * (1 - α)) / (1 - M.γ)) := by
      field_simp
    rw [hexp]
    have hfrac : 1 ≤ (1 - M.γ * (1 - α)) / (1 - M.γ) :=
      (one_le_div hd1).mpr hge
    nlinarith
  linarith

end Theorem1

/-! ## Type-match controls

Every main result of this file is restated **verbatim** with its own binders and
inhabited by the corresponding proof term. If a proof had a weaker or
differently-shaped type, these would fail to elaborate. Pattern copied from the
end of `Proofs/TRPO.lean`. -/

section TypeMatch

-- Definition 1 is inhabited: a coupling exists for *any* pair of policies, at
-- `α = tvMax`, and its disagreement mass is exactly the per-state TV distance.
noncomputable example : ∀ (π π' : Policy S A), Coupling π π' (tvMax π π') :=
  fun π π' => maximalCouplingTvMax π π'

example : ∀ (π π' : Policy S A) (α : ℝ) (hα : ∀ s, tvAt π π' s ≤ α) (s : S),
    ∑ p ∈ univ.filter (fun p : A × A => p.1 ≠ p.2),
        ((maximalCoupling π π' α hα).joint s) p = tvAt π π' s :=
  fun π π' α hα s => maximalCoupling_disagree_eq π π' α hα s

-- Lemma 2, eq. (28).
example : ∀ (M : FiniteMDP S A) (π π' : Policy S A) (α : ℝ) (c : Coupling π π' α),
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (ε : ℝ), (∀ s a, |advInf M π s a| ≤ ε) → ∀ (s : S),
    |advGapInf M π π' s| ≤ 2 * α * ε :=
  fun M π π' α c hr hγ₀ hγ₁ ε hε s => lemma2 M c hr hγ₀ hγ₁ ε hε s

-- Lemma 2 agrees with the existing `Proofs.abs_advGapInf_le`, verbatim.
example : ∀ (M : FiniteMDP S A) (π π' : Policy S A),
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (ε : ℝ), (∀ s a, |advInf M π s a| ≤ ε) → ∀ (s : S),
    |advGapInf M π π' s| ≤ 2 * tvMax π π' * ε :=
  fun M π π' hr hγ₀ hγ₁ ε hε s =>
    lemma2_recovers_abs_advGapInf_le M π π' hr hγ₀ hγ₁ ε hε s

-- Lemma 3, eqs. (32)/(40).
example : ∀ (M : FiniteMDP S A) (π π' : Policy S A) (α : ℝ) (c : Coupling π π' α)
    (s₀ : S), (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 → α ≤ 1 →
    ∀ (ε : ℝ), (∀ s a, |advInf M π s a| ≤ ε) → ∀ (t : ℕ),
    |(∑ s, visit M π' t s₀ s * advGapInf M π π' s)
        - ∑ s, visit M π t s₀ s * advGapInf M π π' s|
      ≤ 4 * α * (1 - (1 - α) ^ t) * ε :=
  fun M π π' α c s₀ hr hγ₀ hγ₁ hα ε hε t => lemma3 M c s₀ hr hγ₀ hγ₁ hα ε hε t

-- eq. (37): `P(n_t > 0) ≤ 1 − (1 − α)^t`.
example : ∀ (M : FiniteMDP S A) (π π' : Policy S A) (α : ℝ) (c : Coupling π π' α)
    (s₀ : S), α ≤ 1 → ∀ (t : ℕ),
    ∑ x : S × S, cvDis M c s₀ t x ≤ 1 - (1 - α) ^ t :=
  fun M π π' α c s₀ hα t => cvDis_sum_le M c s₀ hα t

-- The trajectory coupling really is a coupling: both marginals.
example : ∀ (M : FiniteMDP S A) (π π' : Policy S A) (α : ℝ) (c : Coupling π π' α)
    (s₀ : S) (t : ℕ) (s : S),
    cvAgree M c s₀ t s + ∑ s2, cvDis M c s₀ t (s, s2) = visit M π t s₀ s :=
  fun M π π' α c s₀ t s => cv_marg_fst M c s₀ t s

example : ∀ (M : FiniteMDP S A) (π π' : Policy S A) (α : ℝ) (c : Coupling π π' α)
    (s₀ : S) (t : ℕ) (s2 : S),
    cvAgree M c s₀ t s2 + ∑ s, cvDis M c s₀ t (s, s2) = visit M π' t s₀ s2 :=
  fun M π π' α c s₀ t s2 => cv_marg_snd M c s₀ t s2

-- Theorem 1 by the coupling route, eq. (44) (sharp) and eq. (45).
example : ∀ (M : FiniteMDP S A) (π π' : Policy S A) (α : ℝ) (c : Coupling π π' α),
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 → α ≤ 1 →
    ∀ (ε : ℝ), (∀ s a, |advInf M π s a| ≤ ε) → ∀ (s₀ : S),
    |trpoSurrogate M π π' s₀ - Vinf M π' s₀|
      ≤ 4 * ε * α ^ 2 * M.γ / ((1 - M.γ) * (1 - M.γ * (1 - α))) :=
  fun M π π' α c hr hγ₀ hγ₁ hα ε hε s₀ =>
    trpo_theorem1_coupled_sharp M c hr hγ₀ hγ₁ hα ε hε s₀

example : ∀ (M : FiniteMDP S A) (π π' : Policy S A) (α : ℝ) (c : Coupling π π' α),
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 → α ≤ 1 →
    ∀ (ε : ℝ), (∀ s a, |advInf M π s a| ≤ ε) → ∀ (s₀ : S),
    trpoSurrogate M π π' s₀ - 4 * M.γ * ε / (1 - M.γ) ^ 2 * α ^ 2
      ≤ Vinf M π' s₀ :=
  fun M π π' α c hr hγ₀ hγ₁ hα ε hε s₀ =>
    trpo_theorem1_coupled M c hr hγ₀ hγ₁ hα ε hε s₀

/-- **The coupling route recovers the frozen `trpo_theorem1` verbatim.**

Instantiating `trpo_theorem1_coupled` at the maximal coupling with
`α = tvMax π π'` gives exactly the frozen statement in `TRPO.lean` — same
constant `4γε/(1−γ)²`, same `α²`. So the paper's route and the occupancy route
land on the identical result, and the frozen goal is now discharged twice by two
genuinely different arguments. -/
theorem trpo_theorem1_via_coupling (M : FiniteMDP S A) (π π' : Policy S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (htv : tvMax π π' ≤ 1)
    (ε : ℝ) (hε : ∀ s a, |advInf M π s a| ≤ ε) (s₀ : S) :
    trpoSurrogate M π π' s₀ - 4 * M.γ * ε / (1 - M.γ) ^ 2 * tvMax π π' ^ 2
      ≤ Vinf M π' s₀ :=
  trpo_theorem1_coupled M (maximalCouplingTvMax π π') hr hγ₀ hγ₁ htv ε hε s₀

end TypeMatch

#print axioms Coupling
#print axioms maxCpl
#print axioms maxCpl_disagree
#print axioms maxCplFn_marg_fst
#print axioms maxCplFn_marg_snd
#print axioms maximalCoupling
#print axioms maximalCouplingTvMax
#print axioms maximalCoupling_disagree_eq
#print axioms exists_coupling
#print axioms sharedTotal_eq
#print axioms excess_sum
#print axioms excess_sum'
#print axioms advGapInf_eq_coupled
#print axioms advGapInf_eq_disagree
#print axioms lemma2
#print axioms lemma2_recovers_abs_advGapInf_le
#print axioms abs_advGapInf_le_gives_lemma2
#print axioms agreeStep_add_dis_fst
#print axioms agreeStep_add_dis_snd
#print axioms cv_marg_fst
#print axioms cv_marg_snd
#print axioms cvAgree_sum_ge
#print axioms cv_total_mass
#print axioms cvDis_sum_le
#print axioms visit_gap_eq_cvDis
#print axioms lemma3_step
#print axioms lemma3
#print axioms lemma3_middle_note
#print axioms dinf_weighted_eq_tsum
#print axioms summable_weighted
#print axioms tsum_geometric_gap
#print axioms trpo_theorem1_coupled_sharp
#print axioms trpo_theorem1_coupled
#print axioms trpo_theorem1_via_coupling
end Proofs
end PolicyGradient
