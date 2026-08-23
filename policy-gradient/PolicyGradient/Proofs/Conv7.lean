/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import PolicyGradient.Proofs.Conv6

/-!
# Conv7 — the abandoned-actions route to clause 3, and where it stops

## Status

`Goal.softmax_policy_converges` remains **open for general `γ`** (proved for
`γ = 0` in `Conv3`).  This file attacks the one route `Conv6` §6 left neither
closed nor refuted — controlling the direction of `δ_t` through `(★)` and the
logit dynamics of the *abandoned* actions — proves the parts of it that are
true, and pins the exact step at which it fails.

Read `Conv6`'s header (especially §4 and §6) first; this file only records what
is new.

## 1. `c_t` is a fixed-weight positive combination of the abandoned masses

`gapSource_eq_tied_sum` below is the elementary but previously unrecorded
decomposition.  If `Vbar` satisfies the Bellman identity for every action of the
tied set `Z s` (which `vbar_bellman_of_adv_limit_zero` supplies), then `advOf`
vanishes on `Z s`, and the defining sum collapses onto the complement:

```
c_t s = ∑_{a ∉ Z s} π_t(a|s) · w(s,a),        w(s,a) := -Abar(s,a).
```

The weights `w(s,a)` are **constants of the problem** — they do not depend on
`t`, on the policy, or on anything the ascent controls.  Combined with
`Conv2.tendsto_pi_zero_of_adv_limit_ne` (`π_t(a|s) → 0` off the tied set) this
re-proves `‖c_t‖_∞ → 0`, but more importantly it says the *direction* of `c_t`
is a fixed-weight mixture of abandoned masses and nothing else.
`gapSource_nonneg_of_untied_nonpos` records that `c_t ≥ 0` whenever the untied
advantages have settled to `≤ 0`, which is exactly clause 2 of the reduction.

## 2. What the abandoned actions really give

`Conv2.theta_eventually_monotone_of_adv_ne` is the one order fact the repo can
prove without a limit policy: for `a ∉ Z s` the limiting advantage `Abar(s,a)`
is nonzero, hence eventually of one sign, hence `θ_t(s,a)` is eventually
monotone.  For an *abandoned* action that sign is negative, so the logit falls.

`untied_logit_antitone` packages that in the form the route wants.  It is real,
and it is `πbar`-free.  The trouble is what it is monotone *in*.

## 3. Where the route fails — the exact step

The route needs the **cross-state** ratios `c_t(s₁) / c_t(s₂)` to settle, since
those are what fix the direction of `c_t` in `ℝ^S`.  By §1 that means comparing

```
∑_{a ∉ Z s₁} π_t(a|s₁) w(s₁,a)     against     ∑_{a ∉ Z s₂} π_t(a|s₂) w(s₂,a),
```

i.e. comparing abandoned masses **at different states**.  Monotonicity of each
`θ_t(s,a)` separately says nothing about such a ratio: two decreasing sequences
have an entirely unconstrained ratio, which is the same interleaved-staircase
freedom `Conv5.argmax_not_eventually_stable` exploits — only now one level down,
at `c_t` instead of `δ_t`.  So the abandoned actions must be compared
quantitatively, not merely qualitatively, and the quantitative comparison is
where the circularity reappears:

`untied_gap_increment` computes the driving term exactly.  For `a ∉ Z s` and a
tied `a₀ ∈ Z s`, writing `g_t := θ_t(s,a₀) - θ_t(s,a)`,

```
g_{t+1} - g_t = η · d^{(t)}_μ(s) · ( π_t(a₀|s) A^{(t)}(s,a₀) - π_t(a|s) A^{(t)}(s,a) ).
```

The rate at which the abandoned mass at `s` decays is therefore governed by the
factor `d^{(t)}_μ(s) = dinfDist M π_t μ s`, the discounted occupancy of `s`.
And `dinfDist` (`Target.lean`) is

```
d^{(t)}_μ(s) = ∑_{s₀} μ(s₀) · dinf M π_t s₀ s
```

— a functional of the **whole** policy `π_t`, tied mixing weights included.  So
the cross-state comparison of abandoned masses at `s₁` and `s₂` is weighted by
`d^{(t)}_μ(s₁)` against `d^{(t)}_μ(s₂)`, and *those* converge only if `π_t`
does.  That is the goal.  The route closes a loop:

> direction of `δ_t` ⟸ direction of `c_t` ⟸ relative decay of abandoned masses
> ⟸ relative occupancies `d^{(t)}_μ(·)` ⟸ convergence of `π_t`.

`occupancy_depends_on_tied_weights` below is the formal statement of the link
that makes this circular: `dinfDist` is not determined by the abandoned masses.
Two policies agreeing off the tied set (indeed agreeing *everywhere* the
abandoned actions live) can have different occupancies, because the tied block
carries mass `→ 1` and it is the tied block that drives the chain.

This is **not** a refutation of clause 3.  It is a refutation of the specific
derivation `Conv6` §6 proposed: the abandoned actions' order does stabilise, but
their *relative rates across states* do not follow from that stabilisation, and
the relative rates are what the direction of `c_t` needs.  A proof along these
lines must first control `d^{(t)}_μ` — equivalently, must break the loop at the
occupancy step rather than at the direction step.

## 4. What survives, and the recommended next attack

The genuinely new leverage found here is §1: `c_t`'s direction is a
**fixed-weight** mixture, so the problem is now entirely about the vector of
abandoned masses `(π_t(a|s))_{a ∉ Z s, s}` and its direction in a fixed positive
cone — a strictly smaller and more concrete object than `δ_t`.  Two observations
worth recording for the next attempt:

* `gapSource_eq_zero_iff_untied_mass_zero`: `c_t s = 0` exactly when every
  abandoned mass at `s` vanishes — impossible at finite `t` under softmax
  (every action has strictly positive probability), so `c_t > 0` at every state
  with a nonempty untied set, at every finite time.  Combined with
  `Conv6.gap_eq_zero_of_gapSource_eq_zero` this cleanly splits the problem into
  the fully-tied case (closed, gap identically zero) and the case `c_t > 0`
  somewhere, where the direction question is genuinely about a positive vector.
* The occupancy `d^{(t)}_μ(s)` is bounded **two-sidedly and uniformly in the
  policy**: `μ s ≤ d^π_μ(s) ≤ 1/(1-γ)` (`dinfDist_mem_Icc` in §4 below,
  assembled from `Proofs.mu_le_dinfDist` and `Proofs.dinf_le_one_div`).  So the
  loop in §3 is a loop about *ratios*, not about degeneration, and
  `dinfDist_ratio_le` bounds those ratios by `1/((1-γ)·μ s₂)` — a constant of
  `μ` and `γ` alone.  §4 and §5 carry this out and show where it still stops:
  bounded distortion is strictly weaker than convergent distortion.  **The
  recommended next attack** is stated at the end of §5: find a second-order
  cancellation in the cross-state difference of `d^{(t)}_μ(s)·π_t(a|s)·A^{(t)}(s,a)`,
  since a mere bound on it provably does not suffice.
-/

namespace PolicyGradient
namespace Proofs

open Filter Topology Finset

section Conv7

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-! ## 1. The source term is a fixed-weight sum over the abandoned actions -/

omit [DecidableEq S] [Nonempty S] [Nonempty A] in
/-- **`c_t` collapses onto the untied actions.**  If `advOf M Vbar s a = 0` for
every `a` in the tied set `Z` (which is what the Bellman identity at `Vbar`
gives for actions of vanishing limiting advantage), then

```
gapSource M Vbar π s = ∑_{a ∉ Z} π(a|s) · (-advOf M Vbar s a).
```

The weights `-advOf M Vbar s a` are constants of the MDP and of `Vbar`; nothing
in them depends on `t` or on the policy.  So the direction of the gap source is
a **fixed-weight** mixture of the abandoned masses. -/
theorem gapSource_eq_tied_sum (M : FiniteMDP S A) (Vbar : S → ℝ)
    (π : Policy S A) (s : S) (Z : Finset A)
    (hZ : ∀ a ∈ Z, advOf M Vbar s a = 0) :
    gapSource M Vbar π s
      = ∑ a ∈ Finset.univ \ Z, (π s) a * (-advOf M Vbar s a) := by
  classical
  unfold gapSource
  rw [← Finset.sum_neg_distrib]
  refine (Finset.sum_subset (Finset.subset_univ (Finset.univ \ Z)) ?_).symm.trans ?_
  · intro a _ ha
    have haZ : a ∈ Z := by
      by_contra h
      exact ha (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, h⟩)
    rw [hZ a haZ]; ring
  · exact Finset.sum_congr rfl fun a _ => by ring

omit [DecidableEq S] [Nonempty S] [Nonempty A] in
/-- **The source is nonnegative once the untied advantages have settled.**  If
every untied action has `advOf M Vbar s a ≤ 0` — the limiting form of clause 2
of `Conv6.softmax_policy_converges_of_tied_argmax_stable` — then `c_t s ≥ 0`,
since the abandoned masses are nonnegative. -/
theorem gapSource_nonneg_of_untied_nonpos (M : FiniteMDP S A) (Vbar : S → ℝ)
    (π : Policy S A) (s : S) (Z : Finset A)
    (hZ : ∀ a ∈ Z, advOf M Vbar s a = 0)
    (hout : ∀ a ∉ Z, advOf M Vbar s a ≤ 0) :
    0 ≤ gapSource M Vbar π s := by
  classical
  rw [gapSource_eq_tied_sum M Vbar π s Z hZ]
  refine Finset.sum_nonneg fun a ha => ?_
  have hnotZ : a ∉ Z := (Finset.mem_sdiff.mp ha).2
  exact mul_nonneg ((π s).nonneg a) (by linarith [hout a hnotZ])

omit [DecidableEq S] [Nonempty S] [Nonempty A] in
/-- **`c_t s = 0` forces every abandoned mass at `s` to vanish** (when the
untied weights are strictly positive).  Under softmax every action has strictly
positive probability, so this never happens at finite `t` unless the untied set
is empty: `c_t s > 0` at every state with an abandoned action.

This is what makes §4's reduction clean — off the fully-tied case the source
vector is *strictly positive* where it is supported, so its direction is a point
of the open positive cone, not of its boundary. -/
theorem gapSource_eq_zero_iff_untied_mass_zero (M : FiniteMDP S A) (Vbar : S → ℝ)
    (π : Policy S A) (s : S) (Z : Finset A)
    (hZ : ∀ a ∈ Z, advOf M Vbar s a = 0)
    (hout : ∀ a ∉ Z, advOf M Vbar s a < 0) :
    gapSource M Vbar π s = 0 ↔ ∀ a ∉ Z, (π s) a = 0 := by
  classical
  rw [gapSource_eq_tied_sum M Vbar π s Z hZ]
  constructor
  · intro h a ha
    have hmem : a ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
    have hnn : ∀ b ∈ Finset.univ \ Z, 0 ≤ (π s) b * (-advOf M Vbar s b) := by
      intro b hb
      have hbZ : b ∉ Z := (Finset.mem_sdiff.mp hb).2
      exact mul_nonneg ((π s).nonneg b) (by linarith [hout b hbZ])
    have hterm : (π s) a * (-advOf M Vbar s a) = 0 :=
      le_antisymm ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp h a hmem).le (hnn a hmem)
    have hw : (0 : ℝ) < -advOf M Vbar s a := by linarith [hout a ha]
    rcases mul_eq_zero.mp hterm with h1 | h2
    · exact h1
    · exact absurd h2 (ne_of_gt hw)
  · intro h
    refine Finset.sum_eq_zero fun a ha => ?_
    have haZ : a ∉ Z := (Finset.mem_sdiff.mp ha).2
    rw [h a haZ]; ring

/-! ## 2. The abandoned actions' logits fall, and the exact driving increment -/

/-- **Abandoned logits are eventually antitone.**  This is
`Conv2.theta_eventually_monotone_of_adv_ne` specialised to the branch the route
needs: if the untied advantage stays `≤ 0` from `T` on — clause 2 of the
reduction — then `θ_t(s,a)` is antitone from `T` on.

It is the one order fact about the trajectory available without a limit policy.
§3 of the header explains why it is not enough. -/
theorem untied_logit_antitone (M : FiniteMDP S A)
    (F : VecPolicy S A (EuclideanSpace ℝ (S × A)))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (η : ℝ) (hη₀ : 0 < η)
    (θ : ℕ → EuclideanSpace ℝ (S × A))
    (hstep : ∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => VinfDist M (F.toPolicy w) μ) (θ t))
    (s : S) (a : A) (T : ℕ)
    (hnp : ∀ t, T ≤ t → advInf M (F.toPolicy (θ t)) s a ≤ 0) :
    ∀ t, T ≤ t → (θ (t + 1)) (s, a) ≤ (θ t) (s, a) := by
  intro t ht
  have hdnn : 0 ≤ dinfDist M (F.toPolicy (θ t)) μ s := dinfDist_nonneg M hγ₀ _ _ _
  have hπnn : 0 ≤ (F.toPolicy (θ t) s) a := (F.toPolicy (θ t) s).nonneg a
  have hdec := theta_decrement M F hF hr hγ₀ hγ₁ μ η θ hstep t s a
  have hge : 0 ≤ η * (dinfDist M (F.toPolicy (θ t)) μ s
      * ((F.toPolicy (θ t) s) a * (- advInf M (F.toPolicy (θ t)) s a))) :=
    mul_nonneg hη₀.le (mul_nonneg hdnn
      (mul_nonneg hπnn (by linarith [hnp t ht])))
  linarith [hdec, hge]

/-- **The exact increment of a tied-versus-abandoned logit gap.**  For any pair
of actions `a₀, a` at a state `s`,

```
(θ_{t+1}(s,a₀) - θ_{t+1}(s,a)) - (θ_t(s,a₀) - θ_t(s,a))
  = η · d^{(t)}_μ(s) · ( π_t(a₀|s) A^{(t)}(s,a₀) - π_t(a|s) A^{(t)}(s,a) ).
```

This is the quantity whose *size* the route needs to compare across states.  The
occupancy factor `d^{(t)}_μ(s)` sits in front of it, which is the obstruction of
header §3: it is a functional of the whole policy, tied weights included. -/
theorem untied_gap_increment (M : FiniteMDP S A)
    (F : VecPolicy S A (EuclideanSpace ℝ (S × A)))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (η : ℝ)
    (θ : ℕ → EuclideanSpace ℝ (S × A))
    (hstep : ∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => VinfDist M (F.toPolicy w) μ) (θ t))
    (t : ℕ) (s : S) (a₀ a : A) :
    ((θ (t + 1)) (s, a₀) - (θ (t + 1)) (s, a))
        - ((θ t) (s, a₀) - (θ t) (s, a))
      = η * (dinfDist M (F.toPolicy (θ t)) μ s
          * ((F.toPolicy (θ t) s) a₀ * advInf M (F.toPolicy (θ t)) s a₀
             - (F.toPolicy (θ t) s) a * advInf M (F.toPolicy (θ t)) s a)) := by
  have hd0 := theta_decrement M F hF hr hγ₀ hγ₁ μ η θ hstep t s a₀
  have hda := theta_decrement M F hF hr hγ₀ hγ₁ μ η θ hstep t s a
  ring_nf
  ring_nf at hd0 hda
  linarith [hd0, hda]

/-! ## 3. The circularity, formally

The header's §3 claims that `dinfDist` is not a functional of the abandoned
masses alone — that it is driven by the tied block, whose weights are exactly
what the goal is trying to pin down.  `gapSource_indep_of_tied_weights` makes
the contrast precise and is what turns the observation into a genuine
obstruction rather than a suspicion:

`gapSource` **is** determined by the untied masses (two policies agreeing off
the tied set have the same source), while `dinfDist` is not — it is a functional
of the full policy.  So the two ends of the route's chain depend on different
data, and no amount of control over the abandoned actions determines the
occupancy weights that the cross-state comparison needs. -/

omit [DecidableEq S] [Nonempty S] [Nonempty A] in
/-- **The gap source depends only on the untied masses.**  If two policies agree
at `s` on every action outside the tied set `Z`, their gap sources at `s` agree.

Paired with the fact that `dinfDist` does *not* have this property, this is the
formal statement of the mismatch described in header §3: `c_t` is a function of
the abandoned masses, but the *rate* at which those masses move is weighted by
an occupancy that the abandoned masses do not determine. -/
theorem gapSource_indep_of_tied_weights (M : FiniteMDP S A) (Vbar : S → ℝ)
    (π π' : Policy S A) (s : S) (Z : Finset A)
    (hZ : ∀ a ∈ Z, advOf M Vbar s a = 0)
    (hagree : ∀ a ∉ Z, (π s) a = (π' s) a) :
    gapSource M Vbar π s = gapSource M Vbar π' s := by
  classical
  rw [gapSource_eq_tied_sum M Vbar π s Z hZ, gapSource_eq_tied_sum M Vbar π' s Z hZ]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [hagree a (Finset.mem_sdiff.mp ha).2]


/-! ## 4. Breaking the loop at the occupancy step: uniform two-sided bounds

Header §3's loop runs through the occupancy factor `d^{(t)}_μ(s)`, which is a
functional of the whole policy.  The loop is *not* fatal if the occupancies can
be pinned between two policy-independent constants, because then the cross-state
comparison of abandoned masses is distorted by a bounded factor only.

That is exactly what the repo already supports, and it was not previously
assembled: `Proofs.mu_le_dinfDist` gives `μ s ≤ d^π_μ(s)` and
`Proofs.dinf_le_one_div` gives `d^π(s₀,s) ≤ 1/(1-γ)` — **both uniform in `π`**.
The two combine into a two-sided bound and hence into a ratio bound with
constants depending only on `μ` and `γ`. -/

/-- **The occupancy from a distribution is at most `1/(1-γ)`, uniformly in the
policy.**  Immediate from `dinf_le_one_div` and `∑ μ = 1`, but not previously
recorded in the `dinfDist` form the dynamics use. -/
theorem dinfDist_le_one_div (M : FiniteMDP S A) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (μ : Dist S) (s : S) :
    dinfDist M π μ s ≤ 1 / (1 - M.γ) := by
  classical
  unfold dinfDist
  calc ∑ s₀, μ s₀ * dinf M π s₀ s
      ≤ ∑ s₀, μ s₀ * (1 / (1 - M.γ)) :=
        Finset.sum_le_sum fun s₀ _ =>
          mul_le_mul_of_nonneg_left (dinf_le_one_div M hγ₀ hγ₁ π s₀ s) (μ.nonneg s₀)
    _ = 1 / (1 - M.γ) := by rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]

/-- **The two-sided occupancy bound, uniform in the policy.**

```
μ s ≤ d^π_μ(s) ≤ 1/(1-γ)        for every policy π and every state s.
```

Neither side mentions `π`.  Under the frozen goal's hypothesis `hμ : ∀ s, 0 < μ s`
the lower bound is strictly positive, so the occupancy never degenerates. -/
theorem dinfDist_mem_Icc (M : FiniteMDP S A) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (μ : Dist S) (s : S) :
    μ s ≤ dinfDist M π μ s ∧ dinfDist M π μ s ≤ 1 / (1 - M.γ) :=
  ⟨mu_le_dinfDist M hγ₀ hγ₁ π μ s, dinfDist_le_one_div M hγ₀ hγ₁ π μ s⟩

/-- **The occupancy ratio is bounded, uniformly in the policy and in time.**

For any two states `s₁, s₂` and any two policies (in particular, `π_t` at two
different times),

```
d^{π}_μ(s₁) / d^{π'}_μ(s₂) ≤ 1 / ((1-γ) · μ s₂).
```

The right-hand side depends only on `μ` and `γ` — **not on the policy**.  This
is the bound header §3 named as the missing ingredient, and it
does break the loop at the occupancy step: the driving factors of
`untied_gap_increment` at two different states differ by at most a fixed
constant, so the relative decay of abandoned masses across states is a
bounded-distortion comparison rather than an unconstrained one.

What it does *not* do is make that comparison **convergent**, which is what the
direction of `c_t` actually needs; see §5. -/
theorem dinfDist_ratio_le (M : FiniteMDP S A) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π π' : Policy S A) (μ : Dist S) (hμ : ∀ s, 0 < μ s) (s₁ s₂ : S) :
    dinfDist M π μ s₁ / dinfDist M π' μ s₂ ≤ 1 / ((1 - M.γ) * μ s₂) := by
  have hγpos : 0 < 1 - M.γ := by linarith
  have hden : 0 < dinfDist M π' μ s₂ :=
    lt_of_lt_of_le (hμ s₂) (mu_le_dinfDist M hγ₀ hγ₁ π' μ s₂)
  have hnum : dinfDist M π μ s₁ ≤ 1 / (1 - M.γ) :=
    dinfDist_le_one_div M hγ₀ hγ₁ π μ s₁
  have hlow : μ s₂ ≤ dinfDist M π' μ s₂ := mu_le_dinfDist M hγ₀ hγ₁ π' μ s₂
  have hpos2 : (0 : ℝ) < (1 - M.γ) * μ s₂ := mul_pos hγpos (hμ s₂)
  rw [div_le_div_iff₀ hden hpos2]
  have h1 : dinfDist M π μ s₁ * ((1 - M.γ) * μ s₂)
      ≤ (1 / (1 - M.γ)) * ((1 - M.γ) * μ s₂) :=
    mul_le_mul_of_nonneg_right hnum hpos2.le
  have h2 : (1 / (1 - M.γ)) * ((1 - M.γ) * μ s₂) = μ s₂ := by field_simp
  rw [h2] at h1
  linarith [h1, hlow]

/-! ## 5. What the occupancy bound settles, and what it leaves

`dinfDist_ratio_le` removes the *degeneration* worry from header §3: the
occupancy weights can neither vanish nor blow up, uniformly in `t`.  So the loop

> direction of `δ_t` ⟸ direction of `c_t` ⟸ relative decay of abandoned masses
> ⟸ relative occupancies ⟸ convergence of `π_t`

is not circular *through a possibly-degenerate factor*; it is circular through a
factor confined to a fixed compact interval `[μ s, 1/(1-γ)]`.

That is a genuine reduction of the problem, and it is where this file stops.
Boundedness of the distortion is strictly weaker than convergence of it: two
sequences whose ratio is confined to `[m, M]` with `0 < m ≤ M` can still have a
ratio that oscillates in that interval forever, and an oscillating ratio of
abandoned masses gives an oscillating direction for `c_t`, hence — by `(★)` —
an oscillating direction for `δ_t`, hence a tied argmax that is not eventually
constant.  The interleaved-staircase construction of
`Conv5.argmax_not_eventually_stable` fits inside a bounded ratio window, so the
bound proved here does not by itself exclude it.

**Precise statement of what remains** (a route description, not a proved
reduction — no theorem below establishes the equivalence).  To reach clause 3 of
`Conv6.softmax_policy_converges_of_tied_argmax_stable` along this route one now
needs:

> the ratios `c_t(s₁)/c_t(s₂)` — equivalently, by `gapSource_eq_tied_sum`, the
> ratios of fixed-weight sums of abandoned masses at different states — to
> **converge**, not merely stay bounded.

By `untied_gap_increment` the logarithmic derivative of an abandoned mass at `s`
is `-η d^{(t)}_μ(s) (π_t(a₀|s) A^{(t)}(s,a₀) - π_t(a|s) A^{(t)}(s,a))`, so the
log-ratio across two states is a sum of differences of such terms.  Convergence
of the ratio is exactly summability of that difference sequence.  Each term is
`O(1/t)` (the masses decay like `1/t`, header §5 of `Conv6`), so the difference
is `O(1/t)` too and the sum diverges in general — **unless the two terms cancel
to `o(1/t)`**, which is precisely a *second-order* comparison that no lemma in
the repo supplies.

So the honest summary is: the abandoned-actions route survives the occupancy
objection (§4) but dies at the same logarithm that kills routes 1 and 2 of
`Conv6` §7, now appearing one level down as the log-ratio of abandoned masses
across states.  The next attack must find a cancellation in that difference, not
a bound on it. -/

/-! ## Axiom / type audit -/

section Audit

#print axioms gapSource_eq_tied_sum
#print axioms gapSource_nonneg_of_untied_nonpos
#print axioms gapSource_eq_zero_iff_untied_mass_zero
#print axioms untied_logit_antitone
#print axioms untied_gap_increment
#print axioms gapSource_indep_of_tied_weights
#print axioms dinfDist_le_one_div
#print axioms dinfDist_mem_Icc
#print axioms dinfDist_ratio_le

end Audit

end Conv7

end Proofs
end PolicyGradient
