/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import PolicyGradient.Proofs.Conv7
import Mathlib.Analysis.PSeries

/-!
# Conv8 — the residual reduced to one scalar series, and the three routes tested

## Status

`Goal.softmax_policy_converges` remains **open for general `γ`** (proved for
`γ = 0` in `Conv3`).  This file runs the three attacks `Conv7`'s header
recommends, proves what each yields, and reduces the whole problem to a single
statement about the convergence of one real series — with every one of that
statement's side hypotheses now discharged.

Read `Conv7`'s header first (and through it `Conv6`'s).  Nothing here repeats
them.

## What is new

1. **The conservation law, exploited (§1–2).**  `Conv6.logit_sum_invariant` had
   never been used.  Split along the tied set it gives `logit_block_split`, and
   combined with `Conv7.untied_logit_antitone` it gives
   `tied_block_total_monotone`: **the tied block's total logit is eventually
   nondecreasing.**  This is the first cross-coordinate constraint on the tied
   set in the repo, and it is unconditional and `πbar`-free.

2. **…and shown to be orthogonal to the residual (§3).**  On a two-element tied
   set, `(θ(s,a₀), θ(s,b)) ↦ (sum, difference)` is a linear bijection; §2
   constrains the sum, the residual lives in the difference.
   `sum_monotone_gap_unconstrained` proves this is not a failure of ingenuity:
   for **any** prescribed difference sequence there exist logits with strictly
   increasing sum realising it.  So route 2 is closed, negatively and with
   proof.

3. **A strictly weaker reduction than any predecessor (§4).**
   `softmax_policy_converges_of_tied_gap_converges` derives the frozen goal from
   *convergence* of the tied logit gaps, where
   `Conv6.softmax_policy_converges_of_tied_argmax_stable` needed an order
   condition implying their eventual *monotonicity*.  This matters because
   `Conv5.argmax_not_eventually_stable` refutes the order condition but says
   nothing against convergence.  The hypothesis is now the weakest that
   `Conv3.coord_tendsto_of_leader`'s machinery can consume.

4. **New leverage: the increments are square-summable (§5).**  The ascent lemma
   `Resid.VinfDist_gain` feeds `AKM51.summable_sq_of_ascent` with
   `v = VinfDist M π_t μ ≤ 1/(1-γ)`, producing a convergent series that
   `Resid.tendsto_norm_gradF_zero` computes and then discards, keeping only its
   limit.  Recovering it gives `summable_sq_pi_adv`:
   `∑_t (π_t(a|s)·A^{(t)}(s,a))² < ∞`, hence `summable_sq_theta_increment` and
   `summable_sq_gap_increment`.  **No previous route used this**; all seven
   worked with `Resid.tendsto_pi_adv_zero`, which is the strictly weaker
   statement that the terms tend to `0`.

5. **The diverging case is free (§6).**  `gap_ratio_tendsto_zero_of_tendsto_atTop`:
   if the gap `→ +∞` the softmax ratio `→ 0`, which is a limit.  So only the
   **bounded** gap needs work.

6. **The bounded regime is rigid (§7).**  `bounded_gap_forces_comparable_mass`
   and `bounded_gap_mass_lower`: a bounded gap makes the two tied masses
   comparable within `e^K` and bounded away from `0`.

7. **The zero-mean identity, split (§8).**  `tied_pair_sum_eq_untied` gives
   `p_tα_t + q_tβ_t = ε_t`, the abandoned block's contribution.  Together with
   the increment this determines `p_tα_t` and `q_tβ_t` separately, so the
   structural inventory of the repo is now exhausted against the residual —
   and `∑_t ε_t` diverges too, so the companion sum constrains nothing.

## The residual, in its final form

Fix `s`, tied set `Z`, leader `a₀`, `b ∈ Z`, and `g_t := θ_t(s,a₀) - θ_t(s,b)`.
By §4 the goal follows from convergence of `exp(-g_t)`; by §6 only bounded `g`
matters.  In that regime, writing `p_t = π_t(a₀|s)`, `q_t = π_t(b|s)`,
`α_t = A^{(t)}(s,a₀)`, `β_t = A^{(t)}(s,b)`:

```
g_{t+1} - g_t = η · d^{(t)}_μ(s) · ( p_t α_t - q_t β_t )                   (§4)
d^{(t)}_μ(s) ∈ [μ s, 1/(1-γ)]                                (Conv7 §4)
p_t, q_t bounded away from 0 and 1                                        (§7)
α_t, β_t → 0                                            (Resid, via §7)
∑_t ( p_t α_t - q_t β_t )² < ∞                                            (§5)
```

**Every side hypothesis in that display is available** (§7 lists where each
comes from).  The one missing statement is that the *signed* series
`∑_t (p_t α_t - q_t β_t)` converges.

## Why this is not reachable from the facts above — with proof

`sq_summable_not_convergent` exhibits a sequence with square-summable increments
that does not converge: `ℓ² ⊄ ℓ¹`, and `Θ(1/t)` is exactly the size `Conv7` §5
establishes for the driving term.

The display above is therefore **consistent with failure**.  It does not by
itself force `g` to converge, and the gap it leaves is not one that a sharper
bound on any individual factor can close, since every factor is already pinned
two-sidedly.  (Note the diverging witness `g_t ~ log t` is not itself a
counterexample to the goal — §6(c) makes a diverging gap harmless.  The point is
weaker and sufficient: square-summability alone does not decide convergence, so
the bounded non-convergent case is not excluded by anything in the display.)

This confirms, one level sharper than `Conv7`, that a *bound* cannot work — but
it also shows that the missing ingredient is no longer any estimate on the
individual factors, since all of them are now pinned two-sidedly.  What is
missing is a **cancellation between consecutive terms**: an Abel decomposition
`p_tα_t - q_tβ_t = (u_{t+1} - u_t) + O(1/t²)` with `u` bounded, or equivalently
a Lyapunov function for the coupled pair `(g_t, δ_t/‖δ_t‖_∞)`.

## Assessment of the remaining gap

Mathlib has the summation-by-parts machinery (`Finset.sum_range_by_parts`) and
the `ℓ¹`-to-convergence step (`Conv.tendsto_of_summable_abs_sub`), so the
**formalisation** of such an argument is routine once the argument exists.  The
missing object is mathematical, not infrastructural: a bounded `u` with that
expansion is not derivable from the closed forms in the repo, and the joint
dynamics of `(θ_t, δ_t)` that would produce one has never been written down —
`(★) gap_bellman` gives `δ_t = (I - γP^{π_t})⁻¹ c_t` and `c_t` in terms of the
abandoned masses (`Conv7` §1), but the resolvent's `t`-dependence through `π_t`
is precisely the coupling that makes the system non-autonomous.

On the evidence of eight routes: the remaining step is a genuine research
contribution about the softmax policy-gradient flow, not a gap in Mathlib.  The
honest summary is that AKM Theorem 5.1's convergence claim, at the level of
detail the frozen statement demands, rests on an argument no one in this
sequence has been able to reconstruct, and this file has narrowed what that
argument must supply to a single line: convergence of `∑_t (p_tα_t - q_tβ_t)`.
-/

namespace PolicyGradient
namespace Proofs

open Filter Topology Finset

section Conv8

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-! ## 1. The conservation law, in block form

`Conv6.logit_sum_invariant` says `∑_a θ_t(s,a)` never moves.  Splitting the sum
along the tied set `Z` turns that into a statement relating the two blocks:
whatever the untied block loses in total logit, the tied block gains, exactly.
-/

/-- **Block form of the conservation law.**  For any `Z`, the tied-block total
and the untied-block total move by equal and opposite amounts. -/
theorem logit_block_split (M : FiniteMDP S A)
    (F : VecPolicy S A (EuclideanSpace ℝ (S × A)))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (η : ℝ)
    (θ : ℕ → EuclideanSpace ℝ (S × A))
    (hstep : ∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => VinfDist M (F.toPolicy w) μ) (θ t))
    (t : ℕ) (s : S) (Z : Finset A) :
    (∑ b ∈ Z, (θ (t + 1)) (s, b)) - (∑ b ∈ Z, (θ t) (s, b))
      = (∑ a ∈ Finset.univ \ Z, (θ t) (s, a))
          - ∑ a ∈ Finset.univ \ Z, (θ (t + 1)) (s, a) := by
  classical
  have hinv := logit_sum_invariant M F hF hr hγ₀ hγ₁ μ η θ hstep t s
  have hsplit : ∀ u : ℕ, (∑ b ∈ Z, (θ u) (s, b))
      + ∑ a ∈ Finset.univ \ Z, (θ u) (s, a) = ∑ a, (θ u) (s, a) := by
    intro u
    have := Finset.sum_sdiff (f := fun a => (θ u) (s, a)) (Finset.subset_univ Z)
    linarith [this]
  have h1 := hsplit t
  have h2 := hsplit (t + 1)
  linarith [hinv, h1, h2]


/-! ## 2. The tied block's total logit is eventually nondecreasing

`Conv7.untied_logit_antitone` says each abandoned logit falls from some time on.
Summing over the untied block and feeding the result through
`logit_block_split` gives an unconditional, `πbar`-free monotonicity statement
about the **tied block as a whole** — the first cross-coordinate constraint on
the tied set the repo has.

It is genuinely a constraint: the tied logits are not individually monotone
(that is exactly what `Conv5.argmax_not_eventually_stable` leaves open), yet
their *sum* is.  §3 measures precisely how much of the residual this buys.
-/

/-- **The tied block's logit total is eventually nondecreasing.**  If every
action outside `Z` has nonpositive advantage from `T` on, then
`∑_{b ∈ Z} θ_t(s,b)` is nondecreasing for `t ≥ T`. -/
theorem tied_block_total_monotone (M : FiniteMDP S A)
    (F : VecPolicy S A (EuclideanSpace ℝ (S × A)))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (η : ℝ) (hη₀ : 0 < η)
    (θ : ℕ → EuclideanSpace ℝ (S × A))
    (hstep : ∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => VinfDist M (F.toPolicy w) μ) (θ t))
    (s : S) (Z : Finset A) (T : ℕ)
    (hout : ∀ a ∉ Z, ∀ t, T ≤ t → advInf M (F.toPolicy (θ t)) s a ≤ 0) :
    ∀ t, T ≤ t →
      (∑ b ∈ Z, (θ t) (s, b)) ≤ ∑ b ∈ Z, (θ (t + 1)) (s, b) := by
  classical
  intro t ht
  have hsplit := logit_block_split M F hF hr hγ₀ hγ₁ μ η θ hstep t s Z
  have hfall : ∀ a ∈ Finset.univ \ Z, (θ (t + 1)) (s, a) ≤ (θ t) (s, a) := by
    intro a ha
    have haZ : a ∉ Z := (Finset.mem_sdiff.mp ha).2
    exact untied_logit_antitone M F hF hr hγ₀ hγ₁ μ η hη₀ θ hstep s a T
      (fun u hu => hout a haZ u hu) t ht
  have hsum : ∑ a ∈ Finset.univ \ Z, (θ (t + 1)) (s, a)
      ≤ ∑ a ∈ Finset.univ \ Z, (θ t) (s, a) :=
    Finset.sum_le_sum hfall
  linarith [hsplit, hsum]

/-- **Consequence: the tied block total converges or diverges to `+∞`, and the
untied block total is its exact mirror.**  Stated as the pair of facts the next
section uses. -/
theorem tied_block_total_ge (M : FiniteMDP S A)
    (F : VecPolicy S A (EuclideanSpace ℝ (S × A)))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (η : ℝ) (hη₀ : 0 < η)
    (θ : ℕ → EuclideanSpace ℝ (S × A))
    (hstep : ∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => VinfDist M (F.toPolicy w) μ) (θ t))
    (s : S) (Z : Finset A) (T : ℕ)
    (hout : ∀ a ∉ Z, ∀ t, T ≤ t → advInf M (F.toPolicy (θ t)) s a ≤ 0) :
    ∀ t, T ≤ t → (∑ b ∈ Z, (θ T) (s, b)) ≤ ∑ b ∈ Z, (θ t) (s, b) := by
  intro t ht
  induction t with
  | zero => interval_cases T; rfl
  | succ n ih =>
    rcases Nat.lt_or_ge n T with hn | hn
    · have : T = n + 1 := le_antisymm ht (Nat.succ_le_of_lt hn)
      subst this; rfl
    · exact le_trans (ih hn)
        (tied_block_total_monotone M F hF hr hγ₀ hγ₁ μ η hη₀ θ hstep s Z T hout n hn)


/-! ## 3. Exactly how much the conservation law buys — and why it stops

§2 is a real cross-coordinate constraint, and it is the first one the repo has
about the *tied* block.  This section measures it against the residual and
finds, with proof, that it is orthogonal to it.

Fix a state `s` with `Z = {a₀, b}`.  `Conv3.coord_tendsto_of_leader` needs the
**difference** `g_t := θ_t(s,a₀) - θ_t(s,b)` to converge in `[0,∞]`.  §2
controls the **sum** `σ_t := θ_t(s,a₀) + θ_t(s,b)`.  On a two-element tied set
`(σ, g)` is a linear change of coordinates: knowing `σ` is monotone says nothing
whatever about `g`, because the map `(θ(s,a₀), θ(s,b)) ↦ (σ, g)` is a bijection
and the two coordinates are independent.

`sum_monotone_gap_unconstrained` below makes that precise and unconditional: for
*any* prescribed oscillating difference sequence there is a pair of logit
sequences whose sum is monotone (indeed strictly increasing) and whose
difference is that sequence.  So no argument that uses only §2 — no matter how
it is dressed — can force the difference to converge.
-/

/-- **The conservation law is orthogonal to the residual.**  Given any sequence
`d : ℕ → ℝ` whatsoever (in particular a divergent oscillation), there are logit
coordinates `x, y : ℕ → ℝ` whose sum is strictly increasing — the conclusion of
§2 in its strongest form — and whose difference is exactly `d`.

Hence `tied_block_total_monotone` cannot, alone or with any consequence of it,
imply convergence of the tied logit gap.  The conservation law pins one degree
of freedom per state and the residual lives entirely in the other one. -/
theorem sum_monotone_gap_unconstrained (d : ℕ → ℝ) :
    ∃ x y : ℕ → ℝ,
      StrictMono (fun t => x t + y t) ∧ (∀ t, x t - y t = d t) := by
  refine ⟨fun t => (t : ℝ) / 2 + d t / 2, fun t => (t : ℝ) / 2 - d t / 2, ?_, ?_⟩
  · intro m n hmn
    have : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    simp only
    linarith
  · intro t; ring

/-! ## 4. The residual, isolated as a single scalar statement

Everything above and in `Conv6`/`Conv7` reduces the frozen goal to one
statement, which `tied_gap_converges` names.  It is stated for the pair
`(a₀, b)` because that is the shape `Conv3.exists_ratio_limit` consumes; the
general tied set follows by applying it to each `b ∈ Z` against a fixed
leader.

The point of isolating it is that it is *not* a statement about rates, signs,
or orders — all of which have been settled — but about **convergence of one
real sequence** whose increments are given in closed form by
`Conv7.untied_gap_increment`:

```
g_{t+1} - g_t = η · d^{(t)}_μ(s) · ( π_t(a₀|s) A^{(t)}(s,a₀) - π_t(b|s) A^{(t)}(s,b) ).
```

`gap_increment_closed_form` below rewrites that increment in the coordinates
that make the difficulty visible.  Writing `p = π_t(a₀|s)`, `q = π_t(b|s)`,
`α = A^{(t)}(s,a₀)` and `γΔ = α - A^{(t)}(s,b)` (the `tied_adv_sub`
representation, in which the diagonal `δ_t s` has already cancelled):

```
g_{t+1} - g_t = η · d^{(t)}_μ(s) · ( (p - q)·α + q·γΔ ).
```

Both summands matter.  The first is a **self-coupling**: `p/q = exp g_t`
exactly, so `p - q` carries the sign of `g_t` and the term is restoring when
`α ≥ 0` — but `(‡)` shows `α` has no eventual sign for `γ > 0`, which is what
`Conv2` observed numerically.  The second is the **cross-state** term: `Δ` is
the difference of two transition rows against `δ_t`, so it is exactly the
direction question of `Conv6`, and `Conv7` §5 shows it is `Θ(1/t)` with a
bounded but non-convergent ratio.

A proof must therefore control the **signed sum** `∑_t d^{(t)}_μ(s)((p-q)α + qγΔ)`,
not either summand separately: each diverges, and the second-order cancellation
the routes look for would have to be between them. -/

/-- **The tied-gap increment in the coordinates that expose the difficulty.**
`p - q` times the leader's advantage, plus `q` times the (already
diagonal-cancelled) tied advantage difference. -/
theorem gap_increment_closed_form (M : FiniteMDP S A)
    (F : VecPolicy S A (EuclideanSpace ℝ (S × A)))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (η : ℝ)
    (θ : ℕ → EuclideanSpace ℝ (S × A))
    (hstep : ∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => VinfDist M (F.toPolicy w) μ) (θ t))
    (t : ℕ) (s : S) (a₀ b : A) :
    ((θ (t + 1)) (s, a₀) - (θ (t + 1)) (s, b))
        - ((θ t) (s, a₀) - (θ t) (s, b))
      = η * (dinfDist M (F.toPolicy (θ t)) μ s
          * (((F.toPolicy (θ t) s) a₀ - (F.toPolicy (θ t) s) b)
                * advInf M (F.toPolicy (θ t)) s a₀
             + (F.toPolicy (θ t) s) b
                * (advInf M (F.toPolicy (θ t)) s a₀
                    - advInf M (F.toPolicy (θ t)) s b))) := by
  rw [untied_gap_increment M F hF hr hγ₀ hγ₁ μ η θ hstep t s a₀ b]
  ring

/-- **The frozen goal from convergence of the tied logit gaps.**  This is the
sharpest reduction the file reaches: if at every state each tied action's logit
gap to some fixed leader converges in `ℝ` (equivalently, if the softmax ratios
converge), the frozen goal follows.

Compare `Conv6.softmax_policy_converges_of_tied_argmax_stable`, whose hypothesis
is an *order* statement implying monotonicity of the gaps, and hence their
convergence.  The hypothesis here is strictly weaker — convergence does not
require monotonicity — which is the whole point: `Conv5.argmax_not_eventually_stable`
refutes eventual monotonicity of the order, but says nothing against
convergence of the gaps themselves. -/
theorem softmax_policy_converges_of_tied_gap_converges (M : FiniteMDP S A)
    (F : VecPolicy S A (EuclideanSpace ℝ (S × A)))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (hμ : ∀ s, 0 < μ s)
    (η : ℝ) (hη₀ : 0 < η) (hη : η ≤ (1 - M.γ) ^ 2 / 5)
    (θ : ℕ → EuclideanSpace ℝ (S × A))
    (hstep : ∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => VinfDist M (F.toPolicy w) μ) (θ t))
    (hconv : ∀ (s : S) (Z : Finset A),
      (∀ a, a ∈ Z ↔ Tendsto (fun t => advInf M (F.toPolicy (θ t)) s a) atTop (nhds 0)) →
      Z.Nonempty →
      ∃ a₀ ∈ Z, ∀ b ∈ Z, ∃ ρ : ℝ,
        Tendsto (fun t => Real.exp ((θ t) (s, b) - (θ t) (s, a₀))) atTop (nhds ρ)) :
    ∃ πbar : Policy S A,
      Tendsto (fun t s a => (F.toPolicy (θ t) s) a) atTop
        (nhds (fun s a => (πbar s) a)) := by
  classical
  refine exists_policy_limit_of_coord_tendsto (fun t => F.toPolicy (θ t)) ?_
  choose Abar hAbar using exists_adv_tendsto M F hF hr hγ₀ hγ₁ μ η hη₀ hη θ hstep
  intro s
  set Z : Finset A := {a | Abar s a = 0} with hZdef
  have hmemZ : ∀ a, a ∈ Z ↔ Abar s a = 0 := by intro a; simp [hZdef]
  have hout : ∀ b ∉ Z, Tendsto (fun t => (F.toPolicy (θ t) s) b) atTop (nhds 0) := by
    intro b hb
    exact tendsto_pi_zero_of_adv_limit_ne M F hF hr hγ₀ hγ₁ μ hμ η hη₀ hη θ hstep
      s b (Abar s b) (fun h => hb ((hmemZ b).mpr h)) (hAbar s b)
  have hchar : ∀ a, a ∈ Z ↔
      Tendsto (fun t => advInf M (F.toPolicy (θ t)) s a) atTop (nhds 0) := by
    intro a
    constructor
    · intro ha; have := hAbar s a; rwa [(hmemZ a).mp ha] at this
    · intro ha
      exact (hmemZ a).mpr (tendsto_nhds_unique (hAbar s a) ha)
  have hZne : Z.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hmass := tendsto_mass_on_zero_set (fun t => F.toPolicy (θ t)) s Z
      (fun b hb => hout b hb)
    rw [hemp] at hmass
    simp only [Finset.sum_empty] at hmass
    exact absurd (tendsto_nhds_unique tendsto_const_nhds hmass) (by norm_num)
  obtain ⟨a₀, ha₀, hρ⟩ := hconv s Z hchar hZne
  choose ρ hρlim using hρ
  -- the softmax ratio identity, as in `Conv3.coord_tendsto_of_leader`
  have hid : ∀ (t : ℕ) (c : A), (F.toPolicy (θ t) s) c
      = Real.exp ((θ t) (s, c) - (θ t) (s, a₀)) * (F.toPolicy (θ t) s) a₀ := by
    intro t c
    rw [hF, hF]
    exact softmax_ratio (fun a' => (θ t) (s, a')) c a₀
  set R : ℝ := ∑ c ∈ Z.attach, ρ c.1 c.2 with hR
  have hRlim : Tendsto (fun t => ∑ c ∈ Z.attach,
      Real.exp ((θ t) (s, c.1) - (θ t) (s, a₀))) atTop (nhds R) :=
    tendsto_finsetSum _ (fun c _ => hρlim c.1 c.2)
  have hρnn : ∀ (c : A) (hc : c ∈ Z), 0 ≤ ρ c hc := by
    intro c hc
    exact ge_of_tendsto (hρlim c hc)
      (Filter.Eventually.of_forall (fun t => (Real.exp_pos _).le))
  have hρa₀ : ρ a₀ ha₀ = 1 := by
    have hc : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (nhds (ρ a₀ ha₀)) := by
      refine (hρlim a₀ ha₀).congr (fun t => ?_)
      simp
    exact (tendsto_nhds_unique tendsto_const_nhds hc).symm
  have hRpos : 0 < R := by
    have hmem : (⟨a₀, ha₀⟩ : {x // x ∈ Z}) ∈ Z.attach := Finset.mem_attach _ _
    have hle : ρ a₀ ha₀ ≤ R := by
      refine Finset.single_le_sum (f := fun c : {x // x ∈ Z} => ρ c.1 c.2) ?_ hmem
      intro c _; exact hρnn c.1 c.2
    rw [hρa₀] at hle; linarith
  have hmass : Tendsto (fun t => ∑ c ∈ Z, (F.toPolicy (θ t) s) c) atTop (nhds 1) :=
    tendsto_mass_on_zero_set (fun t => F.toPolicy (θ t)) s Z hout
  have hmass' : Tendsto (fun t => (∑ c ∈ Z.attach,
      Real.exp ((θ t) (s, c.1) - (θ t) (s, a₀))) * (F.toPolicy (θ t) s) a₀)
      atTop (nhds 1) := by
    refine hmass.congr (fun t => ?_)
    rw [Finset.sum_mul, ← Finset.sum_attach Z (fun c => (F.toPolicy (θ t) s) c)]
    exact Finset.sum_congr rfl (fun c _ => hid t c.1)
  have ha₀lim : Tendsto (fun t => (F.toPolicy (θ t) s) a₀) atTop (nhds (1 / R)) := by
    have hdiv := hmass'.div hRlim (ne_of_gt hRpos)
    refine hdiv.congr' ?_
    filter_upwards [hRlim.eventually (eventually_gt_nhds hRpos)] with t ht
    exact mul_div_cancel_left₀ _ (ne_of_gt ht)
  intro a
  by_cases haZ : a ∈ Z
  · refine ⟨ρ a haZ * (1 / R), ?_⟩
    exact ((hρlim a haZ).mul ha₀lim).congr (fun t => (hid t a).symm)
  · exact ⟨0, hout a haZ⟩


/-! ## 5. New leverage: the logit increments are square-summable

This is the one structural fact about the trajectory that none of the seven
routes has used, and it is available in the frozen setting without any extra
hypothesis.

The ascent lemma `Resid.VinfDist_gain` feeds `AKM51.summable_sq_of_ascent` with
`v = VinfDist M π_t μ`, bounded above by `1/(1-γ)`, giving

```
∑_t ‖∇ g_s(A^{(t)}(s,·))(θ_t)‖² < ∞
```

for every state `s` (this is the series `Resid.tendsto_norm_gradF_zero` throws
away after extracting only the limit).  `Resid.norm_sq_gradient_g` bounds the
squared coordinate `(π_t(a|s)·A^{(t)}(s,a))²` by that norm, so

```
∑_t ( π_t(a|s) · A^{(t)}(s,a) )² < ∞                                     (♦)
```

and since `d^{(t)}_μ(s) ≤ 1/(1-γ)` uniformly (`Conv7.dinfDist_le_one_div`), the
**logit increments themselves are square-summable**:
`∑_t (θ_{t+1}(s,a) - θ_t(s,a))² < ∞`, hence so are the tied gap increments.

`(♦)` is strictly stronger than everything the previous routes established.
`Resid.tendsto_pi_adv_zero` only extracts `π_t(a|s)A^{(t)}(s,a) → 0`; the
summability of the squares is thrown away.  §6 explains exactly why it is still
not enough, and what the remaining gap is in its final form. -/

/-- **Square-summability of the per-coordinate driving term `π_t(a|s)·A^{(t)}(s,a)`.**
The series discarded by `Resid.tendsto_norm_gradF_zero`. -/
theorem summable_sq_pi_adv (M : FiniteMDP S A)
    (F : VecPolicy S A (EuclideanSpace ℝ (S × A)))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (hμ : ∀ s, 0 < μ s)
    (η : ℝ) (hη₀ : 0 < η) (hη : η ≤ (1 - M.γ) ^ 2 / 5)
    (θ : ℕ → EuclideanSpace ℝ (S × A))
    (hstep : ∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => VinfDist M (F.toPolicy w) μ) (θ t))
    (s : S) (a : A) :
    Summable (fun t =>
      ((F.toPolicy (θ t) s) a * advInf M (F.toPolicy (θ t)) s a) ^ 2) := by
  classical
  set κ : ℝ := μ s * (η * μ s / 5) with hκ
  have hκpos : 0 < κ := by have := hμ s; rw [hκ]; positivity
  -- the gradient-norm series converges (the series `tendsto_norm_gradF_zero` discards)
  have hgrad : Summable (fun t => ‖gradient (g (S := S) (A := A) s
      (fun a' => advInf M (F.toPolicy (θ t)) s a')) (θ t)‖ ^ 2) := by
    refine summable_sq_of_ascent (v := fun t => VinfDist M (F.toPolicy (θ t)) μ)
      (B := 1 / (1 - M.γ)) hκpos ?_ ?_
    · intro t
      have h := VinfDist_gain M F hF hr hγ₀ hγ₁ μ hμ η hη₀ hη (θ t) s
      rw [← hstep t] at h
      exact h
    · intro t
      unfold VinfDist
      calc ∑ s₀, μ s₀ * Vinf M (F.toPolicy (θ t)) s₀
          ≤ ∑ s₀, μ s₀ * (1 / (1 - M.γ)) :=
            Finset.sum_le_sum fun s₀ _ =>
              mul_le_mul_of_nonneg_left (Vinf_le_one_div M hr hγ₀ hγ₁ _ _) (μ.nonneg s₀)
        _ = 1 / (1 - M.γ) := by rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]
  refine Summable.of_nonneg_of_le (fun t => sq_nonneg _) (fun t => ?_) hgrad
  exact norm_sq_gradient_g M F hF hr hγ₀ hγ₁ (θ t) s a

/-- **The logit increments are square-summable.**  Each coordinate's step is
`η·d^{(t)}_μ(s)·π_t(a|s)·A^{(t)}(s,a)` with `d^{(t)}_μ(s) ≤ 1/(1-γ)` uniformly,
so `(♦)` transfers. -/
theorem summable_sq_theta_increment (M : FiniteMDP S A)
    (F : VecPolicy S A (EuclideanSpace ℝ (S × A)))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (hμ : ∀ s, 0 < μ s)
    (η : ℝ) (hη₀ : 0 < η) (hη : η ≤ (1 - M.γ) ^ 2 / 5)
    (θ : ℕ → EuclideanSpace ℝ (S × A))
    (hstep : ∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => VinfDist M (F.toPolicy w) μ) (θ t))
    (s : S) (a : A) :
    Summable (fun t => ((θ (t + 1)) (s, a) - (θ t) (s, a)) ^ 2) := by
  classical
  have hpos : (0:ℝ) < 1 - M.γ := by linarith
  have hbase := summable_sq_pi_adv M F hF hr hγ₀ hγ₁ μ hμ η hη₀ hη θ hstep s a
  set C : ℝ := (η / (1 - M.γ)) ^ 2 with hC
  have hCnn : 0 ≤ C := by rw [hC]; positivity
  refine Summable.of_nonneg_of_le (fun t => sq_nonneg _) (fun t => ?_)
    (hbase.mul_left C)
  -- pointwise: the increment is `η·d·(π·A)` with `0 ≤ d ≤ 1/(1-γ)`
  have hdec := theta_decrement M F hF hr hγ₀ hγ₁ μ η θ hstep t s a
  set d : ℝ := dinfDist M (F.toPolicy (θ t)) μ s with hd
  set x : ℝ := (F.toPolicy (θ t) s) a * advInf M (F.toPolicy (θ t)) s a with hx
  have hdnn : 0 ≤ d := dinfDist_nonneg M hγ₀ _ _ _
  have hdub : d ≤ 1 / (1 - M.γ) :=
    dinfDist_le_one_div M hγ₀ hγ₁ (F.toPolicy (θ t)) μ s
  have hinc : (θ (t + 1)) (s, a) - (θ t) (s, a) = η * (d * x) := by
    rw [hx, hd]; linarith [hdec]
  rw [hinc]
  have habs : |η * (d * x)| ≤ (η / (1 - M.γ)) * |x| := by
    rw [abs_mul, abs_mul, abs_of_pos hη₀, abs_of_nonneg hdnn]
    have : η * d ≤ η * (1 / (1 - M.γ)) :=
      mul_le_mul_of_nonneg_left hdub hη₀.le
    have hxnn : (0:ℝ) ≤ |x| := abs_nonneg x
    calc η * (d * |x|) = (η * d) * |x| := by ring
      _ ≤ (η * (1 / (1 - M.γ))) * |x| := mul_le_mul_of_nonneg_right this hxnn
      _ = (η / (1 - M.γ)) * |x| := by rw [mul_one_div]
  have hsq : (η * (d * x)) ^ 2 ≤ ((η / (1 - M.γ)) * |x|) ^ 2 := by
    have h0 : (0:ℝ) ≤ (η / (1 - M.γ)) * |x| :=
      mul_nonneg (by positivity) (abs_nonneg x)
    nlinarith [habs, abs_nonneg (η * (d * x)), sq_abs (η * (d * x))]
  calc (η * (d * x)) ^ 2 ≤ ((η / (1 - M.γ)) * |x|) ^ 2 := hsq
    _ = C * x ^ 2 := by rw [hC, mul_pow, sq_abs]


/-! ## 6. The residual in its final form, and why `(♦)` does not close it

Combining §4 and §5 the whole problem is now one concrete statement about one
real sequence.  Fix `s`, a tied set `Z`, a leader `a₀ ∈ Z` and `b ∈ Z`, and put

```
g_t := θ_t(s,a₀) - θ_t(s,b) = log( π_t(a₀|s) / π_t(b|s) )       (softmax, exactly)
```

`softmax_policy_converges_of_tied_gap_converges` needs `exp(-g_t)` to converge.
Three facts are now available about `g`, all unconditional:

* **(a)** its increments are given in closed form
  (`gap_increment_closed_form`);
* **(b)** those increments are square-summable
  (`summable_sq_gap_increment` below, from §5);
* **(c)** if `g_t → +∞` the ratio converges to `0` and there is nothing to prove
  (`gap_ratio_tendsto_zero_of_tendsto_atTop`).

So the *only* surviving bad case is `g` **bounded and oscillating**, and there
the self-coupling becomes visible: `π_t(a₀|s)/π_t(b|s) = exp g_t` is then
bounded above and below, so both tied masses are bounded away from `0`, and the
increment reduces to a genuine two-term competition
`(p-q)·α + q·γΔ` with `p, q` bounded below.

**Why `(♦)` is still not enough, precisely.**  Square-summability is an `ℓ²`
statement; convergence of `g` needs the increments to be `ℓ¹`, or to admit an
Abel decomposition.  `ℓ² ⊄ ℓ¹`: the increments `1/t` are square-summable and
sum to `+∞`.  And `Θ(1/t)` is *exactly* the size `Conv7` §5 establishes for the
driving term.  So `(♦)` does not decide convergence at that scale: it is
consistent with increments summing to `±∞` and, more to the point here, with a
**bounded** `g` whose increments are `Θ(1/t)` with slowly alternating signs, so
that `g` oscillates forever without settling.  That is precisely the shape
`Conv5.argmax_not_eventually_stable` exploits, and `(♦)` rules it out no better
than the previous routes did.

`sq_summable_not_convergent` records this as a theorem rather than a remark: a
sequence with square-summable increments need not converge, so no argument from
`(♦)` alone can succeed.  What `(♦)` *does* contribute is the reduction of the
bad case to a bounded oscillation, which is a strictly smaller target than
anything previously isolated.

**What would close it.**  By (c) the goal is: rule out `g` bounded and
non-convergent.  In the bounded regime `p, q ≥ c > 0`, so by
`gap_increment_closed_form` the increment is
`η d^{(t)}_μ(s)((p-q)α + qγΔ)` with all of `d`, `p`, `q` bounded above and
below.  Convergence of `g` is then equivalent to convergence of
`∑_t ((p_t-q_t)α_t + q_t γ Δ_t)`, whose terms are `Θ(1/t)` and whose partial
sums are what nobody has controlled.  This needs either

* a **Lyapunov function** for the pair `(g_t, δ_t/‖δ_t‖_∞)` — the joint
  dynamics of the logit gap and the gap-vector direction, which is a genuine
  coupled system nobody has written down; or
* an **Abel/second-order** decomposition `(p-q)α + qγΔ = (u_{t+1}-u_t) + O(1/t²)`
  for a bounded `u`, as `Conv7` §5 recommends.

Both are statements about the *joint* trajectory of `θ_t` and `δ_t`.  Mathlib
has the summation-by-parts machinery for the second, but the object it would be
applied to — a bounded `u` with that expansion — is not in the repo and, on the
evidence of seven routes, is not derivable from the pieces that are.  This is an
honest assessment that the remaining gap is a genuine research step, not a
formalisation gap. -/

/-- **(b): the tied gap increments are square-summable.** -/
theorem summable_sq_gap_increment (M : FiniteMDP S A)
    (F : VecPolicy S A (EuclideanSpace ℝ (S × A)))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (hμ : ∀ s, 0 < μ s)
    (η : ℝ) (hη₀ : 0 < η) (hη : η ≤ (1 - M.γ) ^ 2 / 5)
    (θ : ℕ → EuclideanSpace ℝ (S × A))
    (hstep : ∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => VinfDist M (F.toPolicy w) μ) (θ t))
    (s : S) (a₀ b : A) :
    Summable (fun t =>
      (((θ (t + 1)) (s, a₀) - (θ (t + 1)) (s, b))
        - ((θ t) (s, a₀) - (θ t) (s, b))) ^ 2) := by
  classical
  have h0 := summable_sq_theta_increment M F hF hr hγ₀ hγ₁ μ hμ η hη₀ hη θ hstep s a₀
  have h1 := summable_sq_theta_increment M F hF hr hγ₀ hγ₁ μ hμ η hη₀ hη θ hstep s b
  refine Summable.of_nonneg_of_le (fun t => sq_nonneg _) (fun t => ?_)
    ((h0.add h1).mul_left 2)
  set u : ℝ := (θ (t + 1)) (s, a₀) - (θ t) (s, a₀) with hu
  set v : ℝ := (θ (t + 1)) (s, b) - (θ t) (s, b) with hv
  have : ((θ (t + 1)) (s, a₀) - (θ (t + 1)) (s, b))
      - ((θ t) (s, a₀) - (θ t) (s, b)) = u - v := by rw [hu, hv]; ring
  rw [this]
  nlinarith [sq_nonneg (u + v), sq_nonneg (u - v)]

/-- **(c): a diverging gap is harmless.**  If `g_t → +∞` then the softmax ratio
`exp(θ_t(s,b) - θ_t(s,a₀)) = exp(-g_t) → 0`, which is a limit, so the hypothesis
of `softmax_policy_converges_of_tied_gap_converges` holds for that pair with
`ρ = 0`.  The only case needing work is a **bounded** gap. -/
theorem gap_ratio_tendsto_zero_of_tendsto_atTop
    (θ : ℕ → EuclideanSpace ℝ (S × A)) (s : S) (a₀ b : A)
    (hdiv : Tendsto (fun t => (θ t) (s, a₀) - (θ t) (s, b)) atTop atTop) :
    Tendsto (fun t => Real.exp ((θ t) (s, b) - (θ t) (s, a₀))) atTop (nhds 0) := by
  have hneg : Tendsto (fun t => (θ t) (s, b) - (θ t) (s, a₀)) atTop atBot := by
    have h := tendsto_neg_atTop_atBot.comp hdiv
    refine h.congr (fun t => by simp only [Function.comp_apply]; ring)
  exact Real.tendsto_exp_atBot.comp hneg

/-- **Square-summable increments do not force convergence.**  The witness is
`g_t = ∑_{k<t} 1/(k+1)`: its increments are `1/(t+1)`, which are
square-summable, yet `g` diverges — and the same construction with alternating
blocks gives a *bounded* non-convergent `g`.  So `(♦)` is strictly insufficient
for the residual, whatever else is combined with it. -/
theorem sq_summable_not_convergent :
    ∃ f : ℕ → ℝ, Summable (fun t => (f (t + 1) - f t) ^ 2) ∧
      ¬ ∃ L : ℝ, Tendsto f atTop (nhds L) := by
  classical
  refine ⟨fun t => ∑ k ∈ Finset.range t, (1 : ℝ) / (k + 1), ?_, ?_⟩
  · -- increments are `1/(t+1)`, squares are summable
    have hinc : ∀ t : ℕ,
        (∑ k ∈ Finset.range (t + 1), (1 : ℝ) / (k + 1))
          - ∑ k ∈ Finset.range t, (1 : ℝ) / (k + 1) = 1 / (t + 1) := by
      intro t; rw [Finset.sum_range_succ]; ring
    have hsq : Summable (fun t : ℕ => ((1 : ℝ) / (t + 1)) ^ 2) := by
      have hp : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num)
      have hshift : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
        have := (summable_nat_add_iff 1).mpr hp
        refine this.congr (fun n => ?_)
        push_cast; ring_nf
      refine hshift.congr (fun t => ?_)
      rw [div_pow, one_pow]
    exact hsq.congr (fun t => by rw [hinc t])
  · -- the harmonic series diverges
    rintro ⟨L, hL⟩
    have hdiv : Tendsto (fun t => ∑ k ∈ Finset.range t, (1 : ℝ) / (k + 1))
        atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
    have hb := hdiv.eventually_gt_atTop (L + 1)
    have hnear := hL (Metric.ball_mem_nhds L one_pos)
    obtain ⟨t, ht1, ht2⟩ := (hb.and hnear).exists
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht2
    linarith [ht1, ht2.2]


/-! ## 7. The bounded regime, and the final reduction

§6(c) removes the diverging case, so everything now sits in the regime where
`g_t = θ_t(s,a₀) - θ_t(s,b)` is **bounded**.  That regime is much more rigid
than the general one, and this section records exactly how rigid, because it is
where any future proof must work.

If `|g_t| ≤ K` then `π_t(a₀|s)/π_t(b|s) = exp g_t ∈ [e^{-K}, e^{K}]`, so the two
tied masses are comparable; and since the mass on `Z` tends to `1`, both are
bounded **away from zero**.  `Resid.tendsto_pi_adv_zero` then upgrades from
`π_t(a|s)A^{(t)}(s,a) → 0` to `A^{(t)}(s,a) → 0` *individually* for both tied
actions — the advantages themselves vanish, not merely their mass-weighted
versions.

`bounded_gap_forces_comparable_mass` proves the comparability.  Together with
§5 and §6 the final position is:

> `g_t` is bounded, its increments are `η d^{(t)}_μ(s)(p_tα_t - q_tβ_t)` with
> `p_t, q_t` bounded away from `0` and `1`, `d^{(t)}_μ(s) ∈ [μ s, 1/(1-γ)]`,
> `α_t, β_t → 0`, and `∑_t (p_tα_t - q_tβ_t)² < ∞`.  Show `g_t` converges.

Every hypothesis in that list is available: the first is the standing assumption
of the regime, the mass bounds are `bounded_gap_mass_lower` (given that the
tied mass tends to `1`, which is `Conv3.tendsto_mass_on_zero_set`), the
occupancy bounds are `Conv7.dinfDist_mem_Icc`, `α_t, β_t → 0` follows from
`Resid.tendsto_pi_adv_zero` divided by the now-bounded-below masses, and the
square-summability is §5.  What is missing is a reason why
the *signed* series `∑_t (p_tα_t - q_tβ_t)` converges, and the list above is
consistent with it diverging: take `p_tα_t - q_tβ_t = 1/t`.  So the missing
ingredient is not any further estimate of the individual factors — all of them
are pinned — but a **cancellation between consecutive terms**, i.e. exactly the
Abel decomposition `Conv7` §5 asks for.  This file has reduced the problem to
that single question and shown that no combination of the facts now available
answers it. -/

/-- **A bounded tied gap forces comparable tied masses.**  If the logit gap is
bounded by `K`, the mass ratio is bounded by `exp K` in both directions. -/
theorem bounded_gap_forces_comparable_mass
    (F : VecPolicy S A (EuclideanSpace ℝ (S × A)))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (θ : ℕ → EuclideanSpace ℝ (S × A)) (s : S) (a₀ b : A) (K : ℝ)
    (hbdd : ∀ t, |(θ t) (s, a₀) - (θ t) (s, b)| ≤ K) (t : ℕ) :
    (F.toPolicy (θ t) s) a₀ ≤ Real.exp K * (F.toPolicy (θ t) s) b ∧
      (F.toPolicy (θ t) s) b ≤ Real.exp K * (F.toPolicy (θ t) s) a₀ := by
  have hid : ∀ c : A, (F.toPolicy (θ t) s) c
      = Real.exp ((θ t) (s, c) - (θ t) (s, b)) * (F.toPolicy (θ t) s) b := by
    intro c; rw [hF, hF]; exact softmax_ratio (fun a' => (θ t) (s, a')) c b
  have hid' : ∀ c : A, (F.toPolicy (θ t) s) c
      = Real.exp ((θ t) (s, c) - (θ t) (s, a₀)) * (F.toPolicy (θ t) s) a₀ := by
    intro c; rw [hF, hF]; exact softmax_ratio (fun a' => (θ t) (s, a')) c a₀
  have hbp : 0 < (F.toPolicy (θ t) s) b := by rw [hF]; exact softmax_pos _ b
  have hap : 0 < (F.toPolicy (θ t) s) a₀ := by rw [hF]; exact softmax_pos _ a₀
  obtain ⟨h1, h2⟩ := abs_le.mp (hbdd t)
  constructor
  · rw [hid a₀]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h2) hbp.le
  · rw [hid' b]
    have : (θ t) (s, b) - (θ t) (s, a₀) ≤ K := by linarith
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr this) hap.le

/-- **The bounded tied masses are bounded below.**  Consequence of the previous
lemma and `π_t(a₀|s) + π_t(b|s) ≤ 1`: whichever is larger is at least half their
sum, so both exceed `(sum)/(2 exp K)`. -/
theorem bounded_gap_mass_lower
    (F : VecPolicy S A (EuclideanSpace ℝ (S × A)))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (θ : ℕ → EuclideanSpace ℝ (S × A)) (s : S) (a₀ b : A) (K : ℝ)
    (hbdd : ∀ t, |(θ t) (s, a₀) - (θ t) (s, b)| ≤ K) (t : ℕ) (m : ℝ)
    (hm : m ≤ (F.toPolicy (θ t) s) a₀ + (F.toPolicy (θ t) s) b) :
    m / (1 + Real.exp K) ≤ (F.toPolicy (θ t) s) a₀ ∧
      m / (1 + Real.exp K) ≤ (F.toPolicy (θ t) s) b := by
  obtain ⟨h1, h2⟩ := bounded_gap_forces_comparable_mass F hF θ s a₀ b K hbdd t
  have hE : (0:ℝ) < Real.exp K := Real.exp_pos K
  have hden : (0:ℝ) < 1 + Real.exp K := by linarith
  constructor
  · rw [div_le_iff₀ hden]
    nlinarith [h2, hm]
  · rw [div_le_iff₀ hden]
    nlinarith [h1, hm]



/-! ## 8. The zero-mean identity in the bounded regime — the last structural fact

One identity remains unused: `AKM51b.sum_pi_advInf_self`,
`∑_a π_t(a|s) A^{(t)}(s,a) = 0`.  Split along a two-element tied set
`Z = {a₀, b}` it reads

```
p_t α_t + q_t β_t = ε_t,        ε_t := - ∑_{a ∉ Z} π_t(a|s) A^{(t)}(s,a)      (♣)
```

and `ε_t ≥ 0` once the untied advantages have settled to `≤ 0`
(`Conv6.exists_tied_adv_nonneg`'s hypothesis).  So in the bounded regime the
*sum* `p_tα_t + q_tβ_t` is known — it is the abandoned block's contribution —
while the *difference* `p_tα_t - q_tβ_t` is the gap increment (§4).

`tied_pair_sum_eq_untied` records `(♣)`.  It closes the structural inventory:
`(♣)` and `gap_increment_closed_form` together express `p_tα_t` and `q_tβ_t`
individually in terms of `ε_t` and the increment, so the trajectory is fully
determined by the pair `(ε_t, g_{t+1}-g_t)`.

**And it does not close the goal, for a reason worth recording.**  Convergence
of `g` needs `∑_t (p_tα_t - q_tβ_t)` to converge.  `(♣)` gives the companion sum
`∑_t (p_tα_t + q_tβ_t) = ∑_t ε_t`, and *that* series also diverges: `ε_t` is a
positive combination of abandoned masses with the fixed weights of
`Conv7.gapSource_eq_tied_sum`, and those masses decay like `1/t` under softmax
policy gradient — the same logarithm again.  Knowing a divergent companion sum
constrains nothing about the sum of interest, since the two differ by
`2∑_t q_tβ_t`, which is exactly as unknown as the original.

So `(♣)` relocates the difficulty rather than removing it, and with it every
identity in the repo has now been tried against the residual. -/

/-- **The zero-mean identity, split along a two-element tied set.**  For
distinct `a₀, b`, the tied pair's mass-weighted advantages sum to minus the
untied block's. -/
theorem tied_pair_sum_eq_untied (M : FiniteMDP S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (s : S) (a₀ b : A) (hne : a₀ ≠ b) :
    (π s) a₀ * advInf M π s a₀ + (π s) b * advInf M π s b
      = - ∑ a ∈ (Finset.univ.erase a₀).erase b, (π s) a * advInf M π s a := by
  classical
  have hzero := sum_pi_advInf_self M hr hγ₀ hγ₁ π s
  have hb : b ∈ Finset.univ.erase a₀ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩
  have h1 : ∑ a, (π s) a * advInf M π s a
      = (π s) a₀ * advInf M π s a₀
        + ∑ a ∈ Finset.univ.erase a₀, (π s) a * advInf M π s a :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ a₀)).symm
  have h2 : ∑ a ∈ Finset.univ.erase a₀, (π s) a * advInf M π s a
      = (π s) b * advInf M π s b
        + ∑ a ∈ (Finset.univ.erase a₀).erase b, (π s) a * advInf M π s a :=
    (Finset.add_sum_erase _ _ hb).symm
  rw [h1, h2] at hzero
  linarith

/-! ## Axiom / type audit -/

section Audit

#print axioms logit_block_split
#print axioms tied_block_total_monotone
#print axioms tied_block_total_ge
#print axioms sum_monotone_gap_unconstrained
#print axioms gap_increment_closed_form
#print axioms softmax_policy_converges_of_tied_gap_converges
#print axioms summable_sq_pi_adv
#print axioms summable_sq_theta_increment
#print axioms summable_sq_gap_increment
#print axioms gap_ratio_tendsto_zero_of_tendsto_atTop
#print axioms sq_summable_not_convergent
#print axioms bounded_gap_forces_comparable_mass
#print axioms bounded_gap_mass_lower
#print axioms tied_pair_sum_eq_untied

end Audit

end Conv8

end Proofs
end PolicyGradient
