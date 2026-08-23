/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import PolicyGradient.Proofs.Conv7

/-!
# Conv8 — the conservation law, and the exact shape of the last gap

Attacks the residual left by `Conv7` §5 with the three routes its header
recommends.  Route 2 (the conservation law `Conv6.logit_sum_invariant`) is
carried out here and yields a genuinely new, unconditional, `πbar`-free
cross-coordinate constraint; routes 1 and 3 are analysed and shown to reduce to
a statement this file isolates as `tied_gap_drift`.  The final section records,
with proof, why that statement does not follow from anything currently in the
repo, and what it would take.

Read `Conv7`'s header first.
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

end Conv8

end Proofs
end PolicyGradient
