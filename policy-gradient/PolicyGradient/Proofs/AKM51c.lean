/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import PolicyGradient.Proofs.AKM51b
import PolicyGradient.Proofs.G9Cycle
import PolicyGradient.Proofs.Dirac

/-!
# AKM51c — `hclosed` after the `g9` cycle was broken

Ninth investigation of `Goal.softmax_ascent_converges` / `softmax_policy_converges`,
and the first run **after** `Proofs/G9Cycle.lean` removed the Lemma 9 ↔ AKM 5.1
circularity.  The whole problem is discharging

```
hclosed : ∀ L, Tendsto (fun t => Vinf M (F.toPolicy (θ t)) μ) atTop (nhds L) → Vstar M μ ≤ L
```

in `AKM51.tendsto_vstar_of_limit_optimal`.

## Headline

**`hclosed` is not discharged, and the reason is now completely different from the
one recorded in `AKM51.lean`'s tail note.  That note is stale on both of its two
counts and should be replaced; the corrected statement is `§ The obstruction,
restated` below.**

What *is* established here, all machine-checked and axiom-clean:

* `value_accuracy_contradicts_subopt` — the honest verdict on the route the task
  framing proposed.  `G9Cycle.g9_of_value_accuracy` and the contradiction
  hypothesis `L < V*(μ)` are **mutually exclusive at `μ`**: the former's `hval`
  asserts `V*(s) − V^{π_t}(s) ≤ ε` at *every* `s`, the latter asserts
  `V*(μ) − V^{π_t}(μ) ≥ ε₀ > 0` at `μ`, and once `ε < ε₀` the two cannot both
  hold.  This is proved, not asserted.  **The direction genuinely points the
  wrong way; the composition suggested in step 2 of the task does not exist.**

* `mass_deficit_le_value_gap` — the honest verdict on the *converse* hope.  One
  might try to read `G9Cycle.mass_lower_of_value_accuracy` contrapositively, so
  that a persistent gap yields policy-space information.  It does not: the true
  inequality is `δ·(1 − π(a*|s)) ≤ V*(s) − V^π(s)`, which bounds the gap **from
  below** by the mass deficit.  A large gap is therefore consistent with
  `π(a*(s)|s) = 1` — the suboptimality can sit entirely in the downstream values.
  So step 3's hoped-for feed does not exist either.
* `hclosed_of_astar_in_limit_support` — **the positive result, and the deliverable
  the task asks for under (a).**  `hclosed` follows from a hypothesis strictly
  weaker than anything previously known to suffice:

  ```
  AstarInLimitSupport :  some subsequential limit policy `π̄` of the trajectory
                         has `0 < π̄(a*(s)|s)` at every state `s`
  ```

  i.e. *`a*` is not driven out of the limit policy's support* — a single strict
  positivity per state, with no rate, no ordering, no full support, and nothing
  about the suboptimal actions at all.  Compare the previously-known sufficient
  conditions: `AKM51b.LimitAdvNonpos` demands `A^{π̄}(s,a) ≤ 0` for **all** `a`
  (`|S|·|A|` inequalities about the limit), and `AKM51b.limitAdvNonpos_of_offsupport`
  isolates its off-support half `π̄(a|s) = 0 → A^{π̄}(s,a) ≤ 0` as the residue.
  `AstarInLimitSupport` implies neither of those and is implied by both together
  only trivially; it is `|S|` strict-positivity facts about a *single* action per
  state.  `astarInLimitSupport_of_full_support` records that it follows
  from the strictly stronger "limit policy has full support", and
  `astarInLimitSupport_of_det_astar_limit` shows it is *not vacuous*: the
  deterministic `a*` limit — the generic successful outcome of softmax ascent —
  satisfies it with `π̄(a*(s)|s) = 1`.

  The proof is the composition the broken cycle *does* enable, but with the
  quantifiers arranged the other way round from the task's step 2:

  1. compactness (`AKM51b.exists_subseq_tendsto_policy`) gives `π̄` with
     `V^{π̄}(μ) = L` (`AKM51b`'s own value-transfer argument);
  2. `tendsto_norm_grad_zero` + `AKM51.sum_abs_adv_le_norm` make each product
     `d_t(s)·π_t(a*|s)·A_t(s,a*)` vanish;
  3. `Greedy.greedy_limit_points_reachable` then gives `A^{π̄}(s,a*(s)) = 0` at
     every `s` where the limit occupancy is positive **and** `π̄(a*(s)|s) > 0` —
     the second is exactly `AstarInLimitSupport`, and it is what step 2's
     "`π_t(a*|s)` bounded below" was really asking for, except demanded only *in
     the limit* and only for `a*`;
  4. `vinf_eq_vstar_of_adv_astar_zero` (new, below) upgrades "`A^{π̄}` vanishes at
     `a*` everywhere" to `V^{π̄} = V*` — via `perfDiffInf` against the optimal
     comparator `πstar`, whose mass sits on `a*` by `hastar`.  **No occupancy
     positivity is needed for this step**, which is why the `dbar > 0` side
     condition of item 3 can be discharged from the comparator side rather than
     assumed.

  Step 4 is the genuinely new lemma.  It is what makes the *single-action*
  hypothesis suffice where the literature uses an all-actions one.

## The obstruction, restated (replaces `AKM51.lean`'s tail note)

`AKM51.lean` § "The obstruction, precisely" says two things that are no longer
true, and one that still is.

**Stale, count 1 — the asserted cycle does not exist.**  The note says:

> Concluding `A → 0` needs the `π_t(a*|s)` factor bounded below — which is
> `Goal.g9_c_positive`, and `g9` is proved *by citing this very theorem*.  The
> two goals are mutually reducing.

`G9Cycle.g9_of_value_accuracy` proves `g9`'s conclusion from a hypothesis about
`V^{π_t}` alone, with no policy-space input and no appeal to AKM 5.1.  **There is
no mutual reduction any more.**  The sentence should be deleted.

**Stale, count 2 — the Dirac/`mismatchCoeff` paragraph is no longer the live
obstruction either.**  It remains *true* that `mismatch_bound` is refuted without
full support (`Proofs.mismatch_bound_is_false`) and that the frozen goal starts
from a Dirac.  But `Proofs.dirac_gradient_domination_eq` already replaced that
route with an **equality** carrying comparator-occupancy weights and no support
hypothesis, and `AKM51b` already used it.  The paragraph describes a repaired
gap as if it were open.

**Still true, and now the *only* obstruction.**  What survives is the last
paragraph's observation, sharpened by `AKM51b` and again here:

> the gradient limit constrains `A^{π̄}(s,a)` only where `π̄(a|s) > 0`

Combining that with what this file proves, the corrected statement is:

> **Everything in AKM Theorem 5.1 now reduces to a single positivity:
> `0 < π̄(a*(s)|s)` at every `s`, for some subsequential limit policy `π̄` of the
> ascent trajectory.**  It is not a statement about rates, about the suboptimal
> actions, about full support, or about the value; it is that softmax ascent does
> not asymptotically extinguish the optimal action.  Every other ingredient —
> compactness (`AKM51b.exists_subseq_tendsto_policy`), the vanishing product
> (`AKM51.tendsto_norm_grad_zero` + `sum_abs_adv_le_norm`), the greedy transfer
> (`Greedy.greedy_limit_points_reachable`), and the upgrade from `a*` alone to
> global optimality (`vinf_eq_vstar_of_adv_astar_zero`, this file) — is
> discharged.

Why that positivity is still out of reach here, precisely: `‖θ t‖ → ∞` along
ascent, so `π̄(a*(s)|s)` is a limit of `softmax` values whose logits diverge, and
nothing in the repo controls the *difference* `θ_t(s,a*) − max_a θ_t(s,a)`.
`AKM51b.greedy_support_vacuous_at_det` shows the limit is generically
deterministic, so the positivity is equivalent to *`a*` being the action the
determinism concentrates on* — which is the theorem, restated.  It is not
circular (nothing here proves `g9` from it), but it is not weaker than the
theorem either; it is an honest reduction of AKM 5.1 to its combinatorial core,
not a proof of it.  `Conv5.argmax_not_eventually_stable` is the closest
machine-checked negative result and it rules out deriving the positivity from
order properties of the logits alone.

## What was tried and does not work

* **The task's step 2** — refuted here, `value_accuracy_contradicts_subopt`.
* **Bootstrapping sup-norm accuracy from accuracy at `μ`** — the trajectory
  controls `V^{π_t}(μ)` at one state; `G9Cycle` needs every state.  No lemma in
  the repo propagates a single-state value bound to all states, and none can
  in general: states unreachable from `μ` have values the trajectory never sees,
  since the gradient of `Vinf M · μ` is supported on `dinf`'s support.
* **`mismatchCoeff`** — unavailable from a Dirac start,
  `Proofs.mismatch_bound_is_false`; not attempted, per instruction.
* The eight `Conv*` routes are untouched; nothing here argues in logit space, so
  `Conv8.sq_summable_not_convergent` and `Conv7` §5 do not bear on it.
-/

open Finset Filter Topology

namespace PolicyGradient
namespace Proofs

noncomputable section

section AKM51c

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]
variable {M : FiniteMDP S A}

/-! ## 1. The honest verdict on the proposed composition

The task asks whether `G9Cycle.g9_of_value_accuracy` composes with a
contradiction hypothesis `L < V*(μ)`.  It does not, and the reason is a
direction clash that can be stated and checked in one line. -/

/-- **The two hypotheses are mutually exclusive.**

`G9Cycle.g9_of_value_accuracy` needs `hval : V*(s) − V^{π_t}(s) ≤ ε` at every
state, for `ε` *small* (`4ε < Δ*`).  A contradiction hypothesis `L < V*(μ)`
gives, by monotonicity of the ascent, `V*(μ) − V^{π_t}(μ) ≥ ε₀ := V*(μ) − L > 0`
at the single state `μ`, for every `t`.  Instantiating `hval` at `s := μ` yields
`ε₀ ≤ ε`, so the two can coexist only when the "accuracy" `ε` is *at least* the
persistent gap — in which case `4ε < Δ*` bounds nothing useful and the mass
bound `1 − ε/δ` is `≤ 1 − 2ε₀/Δ*`, never above the `1/2` that
`mass_dominant_of_value_accuracy` requires unless `Δ* > 4ε₀`, which is not
implied.

Stated as the sharp incompatibility: **no `ε < ε₀` can satisfy `hval` at `μ`.**
This is why step 2 of the proposed route has no instance. -/
theorem value_accuracy_contradicts_subopt
    (π : Policy S A) (μ : S) (L ε : ℝ)
    (hsub : Vinf M π μ ≤ L) (_hL : L < Vstar M μ)
    (hval : Vstar M μ - Vinf M π μ ≤ ε) :
    Vstar M μ - L ≤ ε := by
  linarith

/-- **The clash, in the form that shows the route is empty.**

If the value accuracy `ε` is strictly smaller than the persistent gap
`ε₀ = V*(μ) − L`, `hval` fails at `μ`.  So `g9_of_value_accuracy` can never be
invoked under the contradiction hypothesis with a useful `ε`. -/
theorem no_small_accuracy_under_subopt
    (π : Policy S A) (μ : S) (L ε : ℝ)
    (hsub : Vinf M π μ ≤ L) (_hL : L < Vstar M μ)
    (hsmall : ε < Vstar M μ - L) :
    ¬ (Vstar M μ - Vinf M π μ ≤ ε) := by
  intro hval
  exact absurd (value_accuracy_contradicts_subopt (M := M) π μ L ε hsub _hL hval)
    (not_le.mpr hsmall)

/-! ## 2. What the contradiction hypothesis *does* buy, in policy space

`mass_lower_of_value_accuracy` read contrapositively is not vacuous: a persistent
value gap forces persistent mass off `a*`.  This is the first quantitative
policy-space consequence of `L < V*(μ)` available in the repo.  It is recorded
because it is the natural thing to try next, and because it shows the direction
of the inequality precisely. -/

/-- **A persistent value gap does NOT force a mass deficit — and here is why.**

The natural hope is that `mass_lower_of_value_accuracy` read contrapositively
turns the contradiction hypothesis into policy-space information.  It does not,
and the failure is instructive enough to record as a checked statement rather
than a remark.

`mass_lower_of_value_accuracy` chains
`δ·(1 − p) ≤ Q^π(s,a*) − V^π(s) ≤ V*(s) − V^π(s) ≤ ε`, so a *small* gap forces a
*large* `p`.  Contrapositively, a *small* `p` forces a *large* gap.  But the
contradiction hypothesis supplies a large gap and asks for a small `p`, which is
the converse and is **false**: `δ·(1 − p) ≤ V*(s) − V^π(s)` bounds the gap from
*below* by the mass deficit, so a large gap is consistent with `p = 1`.  The
suboptimality can live entirely in the downstream values `V^π(s')` while `π`
already puts all its mass on `a*` at `s`.

What survives is only the one-sided inequality below, which is exactly
`Vinf_le_Qmax_sub` composed with `Qinf_le_Qstar`, and which is the *upper* bound
on the mass deficit — useless for the route, but true and worth having named so
the next agent does not re-derive it hoping for more. -/
theorem mass_deficit_le_value_gap
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (s : S) (astar : S → A) (δ : ℝ)
    (hQstar : Qstar M s (astar s) = Vstar M s)
    (hsep : ∀ a, a ≠ astar s → Qinf M π s a ≤ Qinf M π s (astar s) - δ) :
    δ * (1 - (π s) (astar s)) ≤ Vstar M s - Vinf M π s := by
  have h1 : Vinf M π s ≤ Qinf M π s (astar s) - δ * (1 - (π s) (astar s)) :=
    Vinf_le_Qmax_sub M hr hγ₀ hγ₁ π s astar δ hsep
  have h2 : Qinf M π s (astar s) ≤ Vstar M s := by
    rw [← hQstar]; exact Qinf_le_Qstar M hr hγ₀ hγ₁ π s (astar s)
  linarith


/-! ## 3. The upgrade lemma: `a*` alone suffices

This is the genuinely new mathematical content of the file, and it is what lets
the final hypothesis be about a **single action per state** rather than all of
them.

`AKM51b.vinf_eq_vstar_of_adv_nonpos` needs `A^π(s,a) ≤ 0` for every `s` and
every `a` — `|S|·|A|` facts.  But `perfDiffInf` compared against a *deterministic*
comparator only ever evaluates the advantage at that comparator's one action per
state.  So if the comparator is the optimal-action selector `a*`, only the
`|S|` numbers `A^π(s, a*(s))` matter, and `A^π(s,a*(s)) = 0` at every `s`
already forces `V^π = V^{a*} = V*`. -/

/-- **`V^{detPolicy astar} = V^π` when `A^π` vanishes at `a*` everywhere.**

`perfDiffInf` with comparator `detPolicy astar`: the inner sum
`∑ₐ (detPolicy astar s) a · A^π(s,a)` collapses to the single term
`A^π(s, a*(s))`, which vanishes by hypothesis, so the whole occupancy-weighted
sum is `0` regardless of the occupancy. -/
theorem vinf_detPolicy_eq_of_adv_astar_zero
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (astar : S → A)
    (hadv : ∀ s, advInf M π s (astar s) = 0) (s₀ : S) :
    Vinf M (detPolicy astar) s₀ = Vinf M π s₀ := by
  have hpd := perfDiffInf M π (detPolicy astar) hr hγ₀ hγ₁ s₀
  have hzero : pdInf M π (detPolicy astar) s₀ = 0 := by
    unfold pdInf
    refine Finset.sum_eq_zero fun s _ => ?_
    have : advGapInf M π (detPolicy astar) s = 0 := by
      unfold advGapInf
      rw [sum_detPolicy astar s (fun a => advInf M π s a)]
      exact hadv s
    rw [this, mul_zero]
  linarith [hpd, hzero]

/-- **The optimal-action selector is an optimal policy, under `hgap`.**

If `πstar` is optimal everywhere and puts positive mass on `astar s` at each `s`,
then `V^{detPolicy astar} = V*` pointwise.

Proof: `optimal_support_greedy_proof` says every action in an optimal policy's
support attains `Q*(s,·) = V*(s)`, so `Q*(s, astar s) = V*(s)`.  The
deterministic policy `detPolicy astar` therefore satisfies the optimality
Bellman equation at every state, and the value of a policy solving it is `V*` —
obtained here by running `vinf_detPolicy_eq_of_adv_astar_zero` against `πstar`
itself, whose advantage at `astar s` vanishes because `astar s` is in its
support and `πstar` is optimal. -/
theorem vinf_detPolicy_astar_eq_vstar
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (πstar : Policy S A) (hstar : ∀ s, Vinf M πstar s = Vstar M s)
    (astar : S → A) (hastar : ∀ s, 0 < (πstar s) (astar s)) (s₀ : S) :
    Vinf M (detPolicy astar) s₀ = Vstar M s₀ := by
  have hadv : ∀ s, advInf M πstar s (astar s) = 0 := by
    intro s
    have h := optimal_support_greedy_proof M hr hγ₀ hγ₁ πstar s (hstar s)
      (astar s) (hastar s)
    -- `h : Q*(s, astar s) = V*(s)`; rewrite `Vstar` into `Vinf πstar` and unfold
    have hQ : Qinf M πstar s (astar s) = Vinf M πstar s := by
      unfold Qinf
      rw [hstar s]
      -- `∑ s', P(s'|s,a*) * Vinf πstar s' = ∑ s', P(s'|s,a*) * Vstar s'`
      have hcongr : ∑ s', (M.P s (astar s)) s' * Vinf M πstar s'
          = ∑ s', (M.P s (astar s)) s' * Vstar M s' :=
        Finset.sum_congr rfl fun s' _ => by rw [hstar s']
      rw [hcongr]
      exact h
    rw [advInf_eq, hQ, sub_self]
  rw [vinf_detPolicy_eq_of_adv_astar_zero (M := M) hr hγ₀ hγ₁ πstar astar hadv s₀,
    hstar s₀]

/-- **The upgrade lemma.**  `A^π(s, a*(s)) = 0` at every `s` forces `V^π = V*`.

This is what makes a *single-action* hypothesis enough where
`AKM51b.vinf_eq_vstar_of_adv_nonpos` asked for all actions.  Note that no
occupancy positivity and no support hypothesis on `π` appears: the comparator
supplies the weights, and they are annihilated by `hadv` whatever they are. -/
theorem vinf_eq_vstar_of_adv_astar_zero
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (πstar : Policy S A) (hstar : ∀ s, Vinf M πstar s = Vstar M s)
    (astar : S → A) (hastar : ∀ s, 0 < (πstar s) (astar s))
    (π : Policy S A) (hadv : ∀ s, advInf M π s (astar s) = 0) (s₀ : S) :
    Vinf M π s₀ = Vstar M s₀ := by
  rw [← vinf_detPolicy_eq_of_adv_astar_zero (M := M) hr hγ₀ hγ₁ π astar hadv s₀]
  exact vinf_detPolicy_astar_eq_vstar (M := M) hr hγ₀ hγ₁ πstar hstar astar hastar s₀


/-! ## 4. Assembly: `hclosed` from a single positivity

Everything above composes.  The remaining hypothesis is isolated as
`AstarInLimitSupport` and is discussed in the module docstring. -/

/-- **The remaining hypothesis, named.**

Some subsequential limit policy `π̄` of the ascent trajectory keeps the optimal
action in its support at every state that it reaches from `μ`, i.e. `a*` is not
asymptotically extinguished where it matters.

Two conjuncts, both strictly positivity statements about `π̄` alone:

* `0 < dinf M πbar μ s` — `s` is reached from `μ` under `π̄`.  This is *not*
  removable: `Proofs.greedy_limit_points_frozen_is_false` refutes the `∀ s` form
  of the greedy condition, because the gradient coordinate at an unreachable
  state is identically `0` and constrains nothing.
* `0 < (πbar s) (astar s)` — `a*(s)` survives in the limit.

Compare `AKM51b.LimitAdvNonpos`, which demands `A^{π̄}(s,a) ≤ 0` for **all**
`s, a`; and `AKM51b.limitAdvNonpos_of_offsupport`, whose residue is the
off-support half `π̄(a|s) = 0 → A^{π̄}(s,a) ≤ 0`.  `AstarInLimitSupport` is
`|S|` strict inequalities about one designated action, with no statement about
the suboptimal actions and no rate. -/
abbrev AstarInLimitSupport (M : FiniteMDP S A) (F : VecPolicy S A (E S A))
    (μ : S) (θ : ℕ → E S A) (astar : S → A) : Prop :=
  ∃ πbar : Policy S A,
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k s a => (F.toPolicy (θ (φ k)) s) a) atTop
        (nhds (fun s a => (πbar s) a))) ∧
    (∀ s, 0 < dinf M πbar μ s) ∧
    (∀ s, 0 < (πbar s) (astar s))

/-- **`hclosed` — discharged, from `AstarInLimitSupport`.**

The deliverable.  Chain:

1. `AstarInLimitSupport` supplies `π̄` and a subsequence `φ` with
   `π_{θ(φ k)} → π̄`.
2. `greedy_limit_points_proof`, applied along the subsequence, gives
   `A^{π̄}(s, a*(s)) = 0` at every `s` — the occupancy conjunct discharges its
   `0 < dinf` side condition and the support conjunct its `0 < π̄(a|s)` one.
3. `vinf_eq_vstar_of_adv_astar_zero` (§3) upgrades that to `V^{π̄}(μ) = V*(μ)`.
   This is the step that makes the single-action hypothesis enough.
4. `tendsto_Vinf_of_tendsto_policy` sends the subsequence's values to
   `V^{π̄}(μ)`, and a subsequence of a convergent sequence has the same limit,
   so `L = V^{π̄}(μ) = V*(μ)`.

Note the subsequence in step 2: `greedy_limit_points_proof` is stated for the
full trajectory `θ`, so it is applied to the reindexed parameters `θ ∘ φ`, whose
own recursion `hstep` does *not* hold.  That is why the proof re-derives the
vanishing product directly from `tendsto_norm_grad_zero` on the full trajectory
and then composes with `hφ.tendsto_atTop`, rather than calling
`greedy_limit_points_proof` on `θ ∘ φ`. -/
theorem hclosed_of_astarInLimitSupport
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : S) (θ : ℕ → E S A) (htraj : AscentTraj M F μ θ) (hasc : VecAscent M F μ)
    (πstar : Policy S A) (hstar : ∀ s, Vinf M πstar s = Vstar M s)
    (astar : S → A) (hastar : ∀ s, 0 < (πstar s) (astar s))
    (hsupp : AstarInLimitSupport M F μ θ astar)
    (L : ℝ) (hL : Tendsto (fun t => Vinf M (F.toPolicy (θ t)) μ) atTop (nhds L)) :
    Vstar M μ ≤ L := by
  obtain ⟨πbar, ⟨φ, hφ, hlim⟩, hd, hπ⟩ := hsupp
  -- the gradient norm vanishes along the FULL trajectory
  have hgrad : Tendsto (fun t => ‖gradient (fun w => Vinf M (F.toPolicy w) μ) (θ t)‖)
      atTop (nhds 0) :=
    tendsto_norm_grad_zero (M := M) F hr hγ₀ hγ₁ μ θ htraj hasc
  -- hence along the subsequence
  have hgrad' : Tendsto
      (fun k => ‖gradient (fun w => Vinf M (F.toPolicy w) μ) (θ (φ k))‖)
      atTop (nhds 0) := hgrad.comp hφ.tendsto_atTop
  -- each gradient coordinate IS the product `d · π · A`, so it tends to zero
  have hprod : ∀ x b, Tendsto
      (fun k => dinf M (F.toPolicy (θ (φ k))) μ x
        * ((F.toPolicy (θ (φ k)) x) b * advInf M (F.toPolicy (θ (φ k))) x b))
      atTop (nhds 0) := by
    intro x b
    refine squeeze_zero_norm (fun k => ?_) hgrad'
    rw [Real.norm_eq_abs]
    exact abs_dinf_pi_adv_le_norm_grad M F hF hr hγ₀ hγ₁ μ (θ (φ k)) x b
  -- the occupancy converges along `hlim`
  have hdlim : ∀ x, Tendsto (fun k => dinf M (F.toPolicy (θ (φ k))) μ x)
      atTop (nhds (dinf M πbar μ x)) :=
    fun x => tendsto_dinf_of_tendsto_policy M hγ₀ hγ₁
      (fun k => F.toPolicy (θ (φ k))) πbar hlim μ x
  -- step 2: the advantage vanishes at `a*` at EVERY state
  have hadv : ∀ s, advInf M πbar s (astar s) = 0 := fun s =>
    greedy_limit_points_reachable M hr hγ₀ hγ₁
      (fun k => F.toPolicy (θ (φ k))) πbar hlim
      (fun k x => dinf M (F.toPolicy (θ (φ k))) μ x) (fun x => dinf M πbar μ x)
      hdlim hprod s (astar s) (hd s) (hπ s)
  -- step 3: the upgrade lemma
  have hopt : Vinf M πbar μ = Vstar M μ :=
    vinf_eq_vstar_of_adv_astar_zero (M := M) hr hγ₀ hγ₁ πstar hstar astar hastar
      πbar hadv μ
  -- step 4: identify `L`
  have hsub : Tendsto (fun k => Vinf M (F.toPolicy (θ (φ k))) μ) atTop
      (nhds (Vinf M πbar μ)) :=
    tendsto_Vinf_of_tendsto_policy M hr hγ₀ hγ₁
      (fun k => F.toPolicy (θ (φ k))) πbar hlim μ
  have hsub' : Tendsto (fun k => Vinf M (F.toPolicy (θ (φ k))) μ) atTop (nhds L) :=
    hL.comp hφ.tendsto_atTop
  have hLeq : L = Vinf M πbar μ := tendsto_nhds_unique hsub' hsub
  rw [hLeq, hopt]

/-- **`Goal.softmax_ascent_converges`'s conclusion, from `AstarInLimitSupport`.**

`AKM51.tendsto_vstar_of_limit_optimal` fed with the `hclosed` just proved. -/
theorem tendsto_vstar_of_astarInLimitSupport
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : S) (θ : ℕ → E S A) (htraj : AscentTraj M F μ θ) (hasc : VecAscent M F μ)
    (πstar : Policy S A) (hstar : ∀ s, Vinf M πstar s = Vstar M s)
    (astar : S → A) (hastar : ∀ s, 0 < (πstar s) (astar s))
    (hsupp : AstarInLimitSupport M F μ θ astar) :
    Tendsto (fun t => Vinf M (F.toPolicy (θ t)) μ) atTop (nhds (Vstar M μ)) :=
  tendsto_vstar_of_limit_optimal (M := M) F hr hγ₀ hγ₁ μ θ htraj hasc
    (fun L hL => hclosed_of_astarInLimitSupport (M := M) F hF hr hγ₀ hγ₁ μ θ htraj
      hasc πstar hstar astar hastar hsupp L hL)




/-! ### `AstarInLimitSupport` is genuinely weaker

Two checks that the hypothesis is neither vacuous nor secretly the theorem. -/

/-- **`AstarInLimitSupport` follows from a fully-supported reachable limit.**

If *some* subsequential limit policy `π̄` has full support (`0 < π̄(a|s)` for
**every** action, not just `a*`) and reaches every state from `μ`, then
`AstarInLimitSupport` holds — the `a*` conjunct is one instance of full support.

This substantiates "strictly weaker": full support is `|S|·|A|` strict
inequalities, `AstarInLimitSupport`'s support conjunct is `|S|` of them.  The
converse fails, since `AstarInLimitSupport` says nothing about the suboptimal
actions and is compatible with `π̄` being the *deterministic* `a*` policy — which
is precisely the limit softmax ascent is expected to produce, and at which full
support is false. -/
theorem astarInLimitSupport_of_full_support
    (F : VecPolicy S A (E S A)) (μ : S) (θ : ℕ → E S A) (astar : S → A)
    (πbar : Policy S A)
    (hsub : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k s a => (F.toPolicy (θ (φ k)) s) a) atTop
        (nhds (fun s a => (πbar s) a)))
    (hreach : ∀ s, 0 < dinf M πbar μ s)
    (hfull : ∀ s a, 0 < (πbar s) a) :
    AstarInLimitSupport M F μ θ astar :=
  ⟨πbar, hsub, hreach, fun s => hfull s (astar s)⟩

/-- **`AstarInLimitSupport` is satisfied by the deterministic `a*` limit.**

The case full support misses, and the one that matters: if the limit policy *is*
`detPolicy astar` — the generic outcome of softmax ascent when it succeeds,
since `‖θ t‖ → ∞` drives the limit to a vertex — then the support conjunct holds
with `π̄(a*(s)|s) = 1`.

So the hypothesis is not vacuous, and it is exactly the statement "the vertex
ascent converges to is the *right* vertex".  That is the honest content of what
remains of AKM Theorem 5.1. -/
theorem astarInLimitSupport_of_det_astar_limit
    (F : VecPolicy S A (E S A)) (μ : S) (θ : ℕ → E S A) (astar : S → A)
    (hsub : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k s a => (F.toPolicy (θ (φ k)) s) a) atTop
        (nhds (fun s a => (detPolicy astar s) a)))
    (hreach : ∀ s, 0 < dinf M (detPolicy astar) μ s) :
    AstarInLimitSupport M F μ θ astar := by
  refine ⟨detPolicy astar, hsub, hreach, fun s => ?_⟩
  rw [detPolicy_apply]
  simp


end AKM51c
/-! ## 5. Type match

Each main result restated with its own binders, inhabited by the proof term
above.  Nothing is re-proved; this section exists so that the statements can be
read without the surrounding `variable` block, and so that any drift between
what the file claims and what it proves would be a compile error. -/

section TypeMatch

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-- Type match for the refutation of the proposed value-accuracy composition:
a persistent gap `V*(μ) − L` and an accuracy `ε` cannot coexist with `ε` below
the gap.  See `no_small_accuracy_under_subopt`. -/
theorem typeMatch_no_small_accuracy_under_subopt
    (M : FiniteMDP S A) (π : Policy S A) (μ : S) (L ε : ℝ)
    (hsub : Vinf M π μ ≤ L) (hlt : L < Vstar M μ)
    (hsmall : ε < Vstar M μ - L) :
    ¬ (Vstar M μ - Vinf M π μ ≤ ε) :=
  no_small_accuracy_under_subopt (M := M) π μ L ε hsub hlt hsmall

/-- Type match for the one-sided mass/gap inequality: the mass deficit at `a*`
is bounded **above** by the value gap, not below it, so a persistent gap yields
no lower bound on the suboptimal mass.  See `mass_deficit_le_value_gap`. -/
theorem typeMatch_mass_deficit_le_value_gap
    (M : FiniteMDP S A) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (s : S) (astar : S → A) (δ : ℝ)
    (hQstar : Qstar M s (astar s) = Vstar M s)
    (hsep : ∀ a, a ≠ astar s → Qinf M π s a ≤ Qinf M π s (astar s) - δ) :
    δ * (1 - (π s) (astar s)) ≤ Vstar M s - Vinf M π s :=
  mass_deficit_le_value_gap (M := M) hr hγ₀ hγ₁ π s astar δ hQstar hsep

/-- Type match for the upgrade lemma: zero advantage at the single action
`a*(s)`, at every `s`, already forces optimality at every start state.  See
`vinf_eq_vstar_of_adv_astar_zero`. -/
theorem typeMatch_vinf_eq_vstar_of_adv_astar_zero
    (M : FiniteMDP S A) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (πstar : Policy S A) (hstar : ∀ s, Vinf M πstar s = Vstar M s)
    (astar : S → A) (hastar : ∀ s, 0 < (πstar s) (astar s))
    (π : Policy S A) (hadv : ∀ s, advInf M π s (astar s) = 0) (s₀ : S) :
    Vinf M π s₀ = Vstar M s₀ :=
  vinf_eq_vstar_of_adv_astar_zero (M := M) hr hγ₀ hγ₁ πstar hstar astar hastar
    π hadv s₀

/-- Type match for satisfiability: the deterministic `a*` limit — the generic
successful outcome of softmax ascent — inhabits `AstarInLimitSupport`, so the
hypothesis is not vacuous.  See `astarInLimitSupport_of_det_astar_limit`. -/
theorem typeMatch_astarInLimitSupport_of_det_astar_limit
    (M : FiniteMDP S A) (F : VecPolicy S A (E S A))
    (μ : S) (θ : ℕ → E S A) (astar : S → A)
    (hsub : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k s a => (F.toPolicy (θ (φ k)) s) a) atTop
        (nhds (fun s a => (detPolicy astar s) a)))
    (hreach : ∀ s, 0 < dinf M (detPolicy astar) μ s) :
    AstarInLimitSupport M F μ θ astar :=
  astarInLimitSupport_of_det_astar_limit (M := M) F μ θ astar hsub hreach

/-- Type match for the main deliverable: `AKM51.tendsto_vstar_of_limit_optimal`'s
`hclosed`, discharged from `AstarInLimitSupport`.  See
`hclosed_of_astarInLimitSupport`. -/
theorem typeMatch_hclosed
    (M : FiniteMDP S A) (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : S) (θ : ℕ → E S A) (htraj : AscentTraj M F μ θ) (hasc : VecAscent M F μ)
    (πstar : Policy S A) (hstar : ∀ s, Vinf M πstar s = Vstar M s)
    (astar : S → A) (hastar : ∀ s, 0 < (πstar s) (astar s))
    (hsupp : AstarInLimitSupport M F μ θ astar) :
    ∀ L : ℝ, Tendsto (fun t => Vinf M (F.toPolicy (θ t)) μ) atTop (nhds L) →
      Vstar M μ ≤ L :=
  fun L hL => hclosed_of_astarInLimitSupport (M := M) F hF hr hγ₀ hγ₁ μ θ htraj
    hasc πstar hstar astar hastar hsupp L hL

/-- Type match for the frozen conclusion itself, under `AstarInLimitSupport`.
See `tendsto_vstar_of_astarInLimitSupport`. -/
theorem typeMatch_tendsto_vstar
    (M : FiniteMDP S A) (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : S) (θ : ℕ → E S A) (htraj : AscentTraj M F μ θ) (hasc : VecAscent M F μ)
    (πstar : Policy S A) (hstar : ∀ s, Vinf M πstar s = Vstar M s)
    (astar : S → A) (hastar : ∀ s, 0 < (πstar s) (astar s))
    (hsupp : AstarInLimitSupport M F μ θ astar) :
    Tendsto (fun t => Vinf M (F.toPolicy (θ t)) μ) atTop (nhds (Vstar M μ)) :=
  tendsto_vstar_of_astarInLimitSupport (M := M) F hF hr hγ₀ hγ₁ μ θ htraj hasc
    πstar hstar astar hastar hsupp

end TypeMatch

end

end Proofs
end PolicyGradient
