/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import PolicyGradient.Proofs.G9c
import PolicyGradient.Proofs.Resid

/-!
# G9Cycle — the Lemma 9 ↔ AKM 5.1 cycle, broken at Claim III

**Result: the circular dependency is removed.** `g9_of_value_accuracy` proves
Mei's Lemma 9 (`Goal.g9_c_positive`'s conclusion, under `hgap`) from a
hypothesis that mentions only the **value** `V^{π_t}`, with no policy-space
input, no appeal to `Goal.softmax_ascent_converges`, and no appeal to
`Goal.softmax_policy_converges`.

## What Mei's Claim III actually says

Verbatim, Mei et al. (arXiv:2005.06392), proof of Lemma 9:

> **Claim III.** (1) According to the asymptotic convergence results of Agarwal
> et al. (2019, Theorem 5.1), which we can use thanks to Assumption 2,
> `π_{θ_t}(a*(s)|s) → 1`. Hence, there exists `t₁(s) ≥ 1`, such that
> `π_{θ_{t₁(s)}}(a*(s)|s) ≥ c(s)/(c(s)+1)`. (2) `Q^{π_{θ_t}}(s,a*(s)) →
> Q*(s,a*(s))`, as `t → ∞`. There exists `t₂(s) ≥ 1`, such that
> `Q^{π_{θ_{t₂(s)}}}(s,a*(s)) ≥ Q*(s,a*(s)) − Δ*(s)/2`. (3)
> `Q^{π_{θ_t}}(s,a*(s)) → V*(s)`, and `V^{π_{θ_t}}(s) → V*(s)`, as `t → ∞`.
> There exists `t₃(s) ≥ 1`, such that `∀ t ≥ t₃(s)`,
> `Q^{π_{θ_t}}(s,a*(s)) − V^{π_{θ_t}}(s) ≤ Δ*(s)/2`.

with, from the same proof,

> `N_c(s) = {θ : π_θ(a*(s)|s) ≥ c(s)/(c(s)+1)}`, where
> `c(s) = A/((1−γ)·Δ*(s)) − 1`.

**Claim III is strictly weaker than AKM Theorem 5.1, in two independent ways.**

1. **It needs a threshold, not a limit.** AKM 5.1 is invoked only to reach
   `π_t(a*(s)|s) ≥ c(s)/(c(s)+1)` **once**. That threshold is a number strictly
   below `1`; Mei's own Claim II, Case (b), shows it is `≥ 1/2`
   (`G9c.half_le_c_div`). So a *quantitative* mass bound at a *single* time
   suffices where the paper uses an asymptotic statement about the whole policy
   sequence. Items (2) and (3) are about `Q^{π_t}` and `V^{π_t}` — the **value**
   — and need no policy convergence at all.
2. **The entry is single-time, and invariance does the rest.** Claim III places
   `θ_{t₀(s)}` in the nice region at one time; Claim I(i) propagates it.
   `g9_of_eventually_nice` (in `G9c`) asks instead for the region at **every**
   `t ≥ t₀(s)`, which is more than Claim III delivers.
   `g9_of_single_entry` repairs that: `mass_dominant_forever` shows
   mass-dominance is self-propagating under `Q`-dominance, so one instant is
   enough.

## The three steps that remove the citation

* **`Q_sep_of_R2`** — Mei's Eq. (304)–(309), extracted as a *static*
  implication. Mei derive it mid-induction inside Claim I, but it uses nothing
  about the trajectory: `R₂(s)` together with `hgap` and `Q^π ≤ Q*`
  (`G1b.Qinf_le_Qstar`) already forces
  `Q^π(s,a*) − Q^π(s,a) ≥ Δ*(s)/2` for every `a ≠ a*(s)`.

* **`Qstar_sub_Qinf_le`** — `Q*(s,a) − Q^π(s,a) = γ·∑_{s'} P(s'|s,a)·(V*(s') −
  V^π(s'))`, so a uniform pointwise value bound `ε` gives `R₂(s)` directly. The
  transition row sums to `1`, so no dimension factor appears.

* **`mass_lower_of_value_accuracy`** — the decisive one, and the step that
  replaces AKM 5.1. Because every `a ≠ a*(s)` is at least `δ = Δ*(s)/2` below
  `a*(s)` in `Q^π`, off-`a*` mass is paid for at rate `δ` in the value:

  ```
  V^π(s) = ∑_a π(a|s)·Q^π(s,a) ≤ Q^π(s,a*) − δ·(1 − π(a*(s)|s))     (Vinf_le_Qmax_sub)
  Q^π(s,a*) ≤ Q*(s,a*) = V*(s)                                      (Qinf_le_Qstar, gap_Qstar_astar)
  ⟹  δ·(1 − π(a*(s)|s)) ≤ V*(s) − V^π(s) ≤ ε
  ⟹  π(a*(s)|s) ≥ 1 − ε/δ.
  ```

  The bound is **exactly tight** (equality when all suboptimal mass sits on the
  best competitor and `Q^π(s,a*) = V*(s)`), and it uses only the value gap **at
  `s`** — not a sup over states. `2ε < δ` then gives `π(a*(s)|s) > 1/2`, hence
  mass-dominance (`mass_dominant_of_value_accuracy`), *derived* rather than
  assumed.

No step mentions how the off-`a*` mass is distributed, so there is no hidden
circularity: `mass_lower_of_value_accuracy` never uses the mass ordering it
concludes. It bounds the suboptimal mass only in aggregate.

## Where the burden now sits

`g9_of_value_accuracy` needs `V*(s') − V^{π_t}(s') ≤ ε` for every `s'` and every
`t ≥ T`, with `4ε < Δ*(s)` at every `s`. That is **sup-norm value convergence
over states**, and it is *not* what `AKM51.exists_limit_le_vstar` supplies —
that gives only `∃ L ≤ V*(μ)` with `V^{π_t}(μ) → L`, at the single start state
`μ`, with no identification `L = V*(μ)`.

So the cycle is genuinely broken — Lemma 9 no longer needs anything about the
policy — but the remaining open goal is relocated, not discharged:

* **Before:** Lemma 9 needed `π_t(a*(s)|s) → 1` (AKM 5.1), which needed Lemma 9.
* **After:** Lemma 9 needs sup-norm value accuracy, which needs no Lemma 9.

`AKM51.tendsto_vstar_of_limit_optimal`'s `hclosed` is now consumable *without*
re-entering Lemma 9, because `g9_of_value_accuracy` no longer feeds back into
it. The obstruction recorded in `AKM51`'s tail note — "concluding `A → 0` needs
the `π_t(a*|s)` factor bounded below, which is `g9_c_positive`, and `g9` is
proved by citing this very theorem" — is dissolved on the `g9` side.

## Statement defect found

`g9_of_eventually_nice` (`G9c`) is over-strong relative to the Claim III it
names: its `hnice` quantifies the *mass*-dominance conjunct over all `t ≥ t₀ s`,
whereas Mei's Claim III produces it at the single time `t₀(s)` and appeals to
Claim I(i) for the rest. This is not an error in the frozen `Goal` statement —
`g9_of_eventually_nice` is a proof-file reduction, not a goal — but it made the
reduction look strictly stronger than the paper's, which is why the single-entry
form was worth isolating. `g9_of_single_entry` supersedes it; `G9c` needs no
edit, since `g9_of_single_entry` is proved *through* `g9_of_eventually_nice`.

No defect was found in `Goal.g9_c_positive` itself. Under `hgap` it survives
everything tried here, and `g9_of_value_accuracy` is a genuine sufficient
condition for it.

## Prior routes not revisited

The eight `Conv*` routes attacked `Goal.softmax_policy_converges` head-on and
are untouched. In particular `Conv8.sq_summable_not_convergent` (ℓ² increments
do not force convergence) still closes the direct route, and nothing here
depends on it: this file never argues in logit space.
-/
-/

open Finset Filter Topology

namespace PolicyGradient
namespace Proofs

noncomputable section

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

section StaticGap

/-- **Mei's Eq. (304)–(309), as a purely static implication.**

Mei derive it inside Claim I, mid-induction, but it uses *nothing* about the
trajectory: membership in `R₂(s)` plus the optimal value gap `hgap` already
forces a `Δ*(s)/2` separation in `Q^π` itself.

```
Q^π(s,a*) − Q^π(s,a)
  = [Q^π(s,a*) − Q*(s,a*)] + [Q*(s,a*) − Q*(s,a)] + [Q*(s,a) − Q^π(s,a)]
  ≥ −Δ/2                   + Δ                    + 0
```
the last bracket by `Qinf_le_Qstar`. -/
theorem Q_sep_of_R2 (M : FiniteMDP S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (s : S) (astar : S → A) (Δ : ℝ)
    (hΔ : ∀ a, a ≠ astar s → Qstar M s (astar s) - Qstar M s a ≥ Δ)
    (hR2 : Qstar M s (astar s) - Δ / 2 ≤ Qinf M π s (astar s))
    (a : A) (ha : a ≠ astar s) :
    Δ / 2 ≤ Qinf M π s (astar s) - Qinf M π s a := by
  have h1 := hΔ a ha
  have h2 : Qinf M π s a ≤ Qstar M s a := Qinf_le_Qstar M hr hγ₀ hγ₁ π s a
  linarith

/-- The same, stated with `Δ` taken as the pointwise gap witness of `hgap`. -/
theorem Q_dominant_of_R2 (M : FiniteMDP S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (s : S) (astar : S → A) (Δ : ℝ) (hΔ0 : 0 ≤ Δ)
    (hΔ : ∀ a, a ≠ astar s → Qstar M s (astar s) - Qstar M s a ≥ Δ)
    (hR2 : Qstar M s (astar s) - Δ / 2 ≤ Qinf M π s (astar s)) :
    ∀ a, Qinf M π s a ≤ Qinf M π s (astar s) := by
  intro a
  by_cases ha : a = astar s
  · exact le_of_eq (by rw [ha])
  · have := Q_sep_of_R2 M hr hγ₀ hγ₁ π s astar Δ hΔ hR2 a ha
    linarith

end StaticGap


section MassPropagation

/-- **Softmax mass order reflects logit order.**

The converse of `softmax_mono`: the two coordinates share the denominator, so
`π(b) ≤ π(a)` forces `w b ≤ w a`. -/
theorem le_of_softmax_le (w : A → ℝ) (a b : A)
    (h : (softmax w) b ≤ (softmax w) a) : w b ≤ w a := by
  rw [softmax_apply, softmax_apply] at h
  have hden : (0:ℝ) < ∑ a', Real.exp (w a') := softmax_denom_pos w
  have hexp : Real.exp (w b) ≤ Real.exp (w a) := by
    rw [div_le_div_iff_of_pos_right hden] at h
    exact h
  exact Real.exp_le_exp.mp hexp

omit [Nonempty S] in
/-- **Mei's Claim I(i), Case (a), Eq. (313)–(314).**

Mass-dominance at `a*(s)` is *self-propagating* under a dominant gradient
coordinate: `π_t(a*|s) ≥ π_t(a|s)` gives `θ_t(s,a*) ≥ θ_t(s,a)`, the update adds
a larger number at `a*`, and softmax monotonicity carries the order to `t+1`.

This is the step that lets Claim III be weakened from "the nice region holds at
every later time" to "the nice region is *entered once*". -/
theorem mass_dominant_step (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (μ : S) (θ : ℕ → E S A)
    (hstep : ∀ t, θ (t + 1)
      = θ t + ((1 - M.γ) ^ 3 / 8) • gradient (fun w => Vinf M (F.toPolicy w) μ) (θ t))
    (hγ₁ : M.γ < 1) (astar : S → A) (t : ℕ) (s : S)
    (hmass : ∀ a, (F.toPolicy (θ t) s) a ≤ (F.toPolicy (θ t) s) (astar s))
    (hdom : ∀ a, (gradient (fun w => Vinf M (F.toPolicy w) μ) (θ t)) (s, a)
      ≤ (gradient (fun w => Vinf M (F.toPolicy w) μ) (θ t)) (s, astar s)) :
    ∀ a, (F.toPolicy (θ (t+1)) s) a ≤ (F.toPolicy (θ (t+1)) s) (astar s) := by
  have hη : (0:ℝ) ≤ (1 - M.γ) ^ 3 / 8 := by
    have : (0:ℝ) ≤ 1 - M.γ := by linarith
    positivity
  have hlogit : ∀ a, θ (t+1) (s, a)
      = θ t (s, a) + ((1 - M.γ) ^ 3 / 8)
        * (gradient (fun w => Vinf M (F.toPolicy w) μ) (θ t)) (s, a) := by
    intro a
    have h := congrArg (fun v : E S A => v (s, a)) (hstep t)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
    exact h
  intro a
  -- logit order at time `t`, from the mass order
  have hwt : θ t (s, a) ≤ θ t (s, astar s) := by
    have := hmass a
    rw [hF (θ t) s a, hF (θ t) s (astar s)] at this
    exact le_of_softmax_le (fun a' => θ t (s, a')) (astar s) a this
  -- logit order at time `t+1`
  have hwt1 : θ (t+1) (s, a) ≤ θ (t+1) (s, astar s) := by
    rw [hlogit a, hlogit (astar s)]
    have := mul_le_mul_of_nonneg_left (hdom a) hη
    linarith
  rw [hF (θ (t+1)) s a, hF (θ (t+1)) s (astar s)]
  exact softmax_mono (fun a' => θ (t+1) (s, a')) (astar s) a hwt1

end MassPropagation

section SingleEntry

/-- **Mass-dominance, once established, never lapses.**

Given `Q^{π_t}`-dominance of `astar s` at every time from `T` on, mass-dominance
at the single time `T` propagates to all later times: `grad_dominant_of_Qmax`
turns (Q-dominance + mass-dominance) into gradient dominance, and
`mass_dominant_step` carries mass-dominance one step forward. -/
theorem mass_dominant_forever (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : S) (θ : ℕ → E S A)
    (hstep : ∀ t, θ (t + 1)
      = θ t + ((1 - M.γ) ^ 3 / 8) • gradient (fun w => Vinf M (F.toPolicy w) μ) (θ t))
    (astar : S → A) (s : S) (T : ℕ)
    (hQ : ∀ t, T ≤ t → ∀ a, Qinf M (F.toPolicy (θ t)) s a
      ≤ Qinf M (F.toPolicy (θ t)) s (astar s))
    (hmassT : ∀ a, (F.toPolicy (θ T) s) a ≤ (F.toPolicy (θ T) s) (astar s)) :
    ∀ t, T ≤ t → ∀ a, (F.toPolicy (θ t) s) a ≤ (F.toPolicy (θ t) s) (astar s) := by
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero => simpa using hmassT
  | succ k ih =>
      have hmass := ih
      have hdom : ∀ a,
          (gradient (fun w => Vinf M (F.toPolicy w) μ) (θ (T + k))) (s, a)
            ≤ (gradient (fun w => Vinf M (F.toPolicy w) μ) (θ (T + k))) (s, astar s) :=
        fun a => grad_dominant_of_Qmax M F hF hr hγ₀ hγ₁ μ (θ (T + k)) s (astar s)
          (hQ (T + k) (Nat.le_add_right _ _)) hmass a
      have hres := mass_dominant_step M F hF μ θ hstep hγ₁ astar (T + k) s hmass hdom
      intro a
      have := hres a
      rwa [show T + (k + 1) = T + k + 1 from rfl]

/-- **Mei's Lemma 9 from a SINGLE entry into the nice region.**

The improvement over `g9_of_eventually_nice`: mass-dominance is required at the
**one** time `T s`, not at every `t ≥ T s`. `mass_dominant_forever` supplies the
rest, so this is faithful to what Mei's Claim III actually produces — his Claim
III enters `N_c(s) ∩ R₂(s) ∩ R₃(s)` at the single time `t₀(s)` and then appeals
to Claim I(i) for invariance. -/
theorem g9_of_single_entry (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : S) (θ : ℕ → E S A)
    (hstep : ∀ t, θ (t + 1)
      = θ t + ((1 - M.γ) ^ 3 / 8) • gradient (fun w => Vinf M (F.toPolicy w) μ) (θ t))
    (astar : S → A) (T : S → ℕ)
    (hQ : ∀ s, ∀ t, T s ≤ t → ∀ a, Qinf M (F.toPolicy (θ t)) s a
      ≤ Qinf M (F.toPolicy (θ t)) s (astar s))
    (hmass : ∀ s, ∀ a, (F.toPolicy (θ (T s)) s) a ≤ (F.toPolicy (θ (T s)) s) (astar s)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, c ≤ ⨅ s : S, (F.toPolicy (θ t) s) (astar s) := by
  refine g9_of_eventually_nice M F hF hr hγ₀ hγ₁ μ θ hstep astar T ?_
  intro s t ht
  refine ⟨hQ s t ht, ?_⟩
  exact mass_dominant_forever M F hF hr hγ₀ hγ₁ μ θ hstep astar s (T s)
    (hQ s) (hmass s) t ht

end SingleEntry

section ValueToR2

omit [Nonempty S] [Nonempty A] [DecidableEq A] in
/-- `Q*(s,a) − Q^π(s,a) = γ · ∑_{s'} P(s'|s,a) · (V*(s') − V^π(s'))`.

Both `Qstar` and `Qinf` are "reward now, discounted value next", with the same
reward, so the difference is one discounted step of the value gap. -/
theorem Qstar_sub_Qinf_eq (M : FiniteMDP S A) (π : Policy S A) (s : S) (a : A) :
    Qstar M s a - Qinf M π s a
      = M.γ * ∑ s', (M.P s a) s' * (Vstar M s' - Vinf M π s') := by
  show (M.r s a + M.γ * ∑ s', (M.P s a) s' * Vstar M s')
      - (M.r s a + M.γ * ∑ s', (M.P s a) s' * Vinf M π s')
    = M.γ * ∑ s', (M.P s a) s' * (Vstar M s' - Vinf M π s')
  have : ∑ s', (M.P s a) s' * (Vstar M s' - Vinf M π s')
      = (∑ s', (M.P s a) s' * Vstar M s') - ∑ s', (M.P s a) s' * Vinf M π s' := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s' _ => by ring
  rw [this]; ring

omit [Nonempty S] [Nonempty A] [DecidableEq A] in
/-- **A uniform pointwise value gap bounds the `Q`-gap by the same amount.**

If `V*(s') − V^π(s') ≤ ε` at every state, then `Q*(s,a) − Q^π(s,a) ≤ γ·ε ≤ ε`.
The transition row sums to `1`, so no dimension factor appears. -/
theorem Qstar_sub_Qinf_le (M : FiniteMDP S A) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (ε : ℝ) (hε : 0 ≤ ε)
    (hV : ∀ s', Vstar M s' - Vinf M π s' ≤ ε) (s : S) (a : A) :
    Qstar M s a - Qinf M π s a ≤ ε := by
  rw [Qstar_sub_Qinf_eq]
  have hrow : ∑ s', (M.P s a) s' * (Vstar M s' - Vinf M π s')
      ≤ ∑ s', (M.P s a) s' * ε :=
    Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hV s') ((M.P s a).nonneg s')
  have hsum : ∑ s', (M.P s a) s' * ε = ε := by
    rw [← Finset.sum_mul, (M.P s a).sum_eq_one, one_mul]
  have h1 : ∑ s', (M.P s a) s' * (Vstar M s' - Vinf M π s') ≤ ε := by
    rw [← hsum]; exact hrow
  calc M.γ * ∑ s', (M.P s a) s' * (Vstar M s' - Vinf M π s')
      ≤ M.γ * ε := by exact mul_le_mul_of_nonneg_left h1 hγ₀
    _ ≤ 1 * ε := by exact mul_le_mul_of_nonneg_right (le_of_lt hγ₁) hε
    _ = ε := one_mul ε

end ValueToR2

section ClaimIIIWeakened

/-- **Mei's `Δ*(s)`, the optimal value gap at a state**, as an explicit number:
the least strict `Q*`-margin `a*(s)` enjoys over its competitors. -/
def optGap (M : FiniteMDP S A) (astar : S → A) (s : S) : ℝ :=
  ⨅ a : {a : A // a ≠ astar s}, (Qstar M s (astar s) - Qstar M s a.1)

omit [Nonempty S] [Nonempty A] in
/-- `hgap` makes `optGap` positive — provided some action differs from `a*(s)`.

The subtype `{a // a ≠ astar s}` is finite; if it is empty the `iInf` is
Mathlib's junk value, which is why `hne` is required rather than assumed away. -/
theorem optGap_pos (M : FiniteMDP S A) (astar : S → A) (s : S)
    (hgap : ∀ s a, a ≠ astar s → Qstar M s a < Qstar M s (astar s))
    [Nonempty {a : A // a ≠ astar s}] :
    0 < optGap M astar s := by
  classical
  have hpos : ∀ a : {a : A // a ≠ astar s},
      0 < Qstar M s (astar s) - Qstar M s a.1 := fun a => by
    have := hgap s a.1 a.2
    linarith
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : {a : A // a ≠ astar s}, ∀ a : {a : A // a ≠ astar s},
      (Qstar M s (astar s) - Qstar M s a₀.1) ≤ (Qstar M s (astar s) - Qstar M s a.1) := by
    obtain ⟨a₀, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset {a : A // a ≠ astar s})
      (fun a => Qstar M s (astar s) - Qstar M s a.1) ⟨Classical.arbitrary _, Finset.mem_univ _⟩
    exact ⟨a₀, fun a => hmin a (Finset.mem_univ a)⟩
  have heq : optGap M astar s = Qstar M s (astar s) - Qstar M s a₀.1 :=
    le_antisymm (ciInf_le (Finite.bddBelow_range _) a₀) (le_ciInf ha₀)
  rw [heq]; exact hpos a₀

omit [DecidableEq A] [Nonempty S] [Nonempty A] in
/-- **`optGap` is nonnegative under `hgap`, with no nonemptiness side condition.**

If some action differs from `a*(s)`, every term of the `iInf` is positive.  If
none does, the index type is empty and `optGap` is Mathlib's `iInf` junk value
`0` for the empty type over `ℝ`, which is also `≥ 0`.  Either way the bound
holds, so the caller never has to case on `|A|`. -/
theorem optGap_nonneg (M : FiniteMDP S A) (astar : S → A) (s : S)
    (hgap : ∀ s a, a ≠ astar s → Qstar M s a < Qstar M s (astar s)) :
    0 ≤ optGap M astar s := by
  classical
  by_cases hne : Nonempty {a : A // a ≠ astar s}
  · have inst := hne
    refine le_ciInf fun a => ?_
    have := hgap s a.1 a.2
    linarith
  · rw [not_nonempty_iff] at hne
    rw [optGap, Real.iInf_of_isEmpty]

omit [DecidableEq A] [Nonempty S] [Nonempty A] in
/-- `optGap` really is a lower bound on every competitor's margin. -/
theorem optGap_le (M : FiniteMDP S A) (astar : S → A) (s : S)
    (a : A) (ha : a ≠ astar s) :
    optGap M astar s ≤ Qstar M s (astar s) - Qstar M s a :=
  ciInf_le (Finite.bddBelow_range _) (⟨a, ha⟩ : {a : A // a ≠ astar s})

/-- **Lemma 9 from value accuracy plus a single mass-dominance time.**

This is Mei's Claim III with its convergence input *split*, and only the weaker
half kept in policy space.

* `hval` is item (2)+(3) of Claim III: from `t₂ s` on, the value is within
  `Δ*(s)/2` of optimal **at every state**.  It is a statement about `V^{π_t}`
  only — no policy convergence.
* `hmass` is item (1), and it is required at the **single** time `T s`, not in
  the limit: `a*(s)` merely has to carry the largest mass once.

Together they give Mei's nice region, and `g9_of_single_entry` finishes.  Note
`hmass` is *strictly weaker* than `π_t(a*(s)|s) → 1`: it does not ask for a
limit, only for one instant of dominance. -/
theorem g9_of_value_accuracy_and_single_mass (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : S) (θ : ℕ → E S A)
    (hstep : ∀ t, θ (t + 1)
      = θ t + ((1 - M.γ) ^ 3 / 8) • gradient (fun w => Vinf M (F.toPolicy w) μ) (θ t))
    (astar : S → A)
    (hgap : ∀ s a, a ≠ astar s → Qstar M s a < Qstar M s (astar s))
    (T : S → ℕ)
    (hval : ∀ s, ∀ t, T s ≤ t → ∀ s',
      Vstar M s' - Vinf M (F.toPolicy (θ t)) s' ≤ optGap M astar s / 2)
    (hmass : ∀ s, ∀ a, (F.toPolicy (θ (T s)) s) a ≤ (F.toPolicy (θ (T s)) s) (astar s)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, c ≤ ⨅ s : S, (F.toPolicy (θ t) s) (astar s) := by
  have hΔ0 : ∀ s, 0 ≤ optGap M astar s := fun s => optGap_nonneg M astar s hgap
  refine g9_of_single_entry M F hF hr hγ₀ hγ₁ μ θ hstep astar T ?_ hmass
  intro s t ht
  -- `R₂(s)` at time `t`, from the uniform value accuracy
  have hR2 : Qstar M s (astar s) - optGap M astar s / 2
      ≤ Qinf M (F.toPolicy (θ t)) s (astar s) := by
    have := Qstar_sub_Qinf_le M hγ₀ hγ₁ (F.toPolicy (θ t)) (optGap M astar s / 2)
      (by linarith [hΔ0 s]) (hval s t ht) s (astar s)
    linarith
  exact Q_dominant_of_R2 M hr hγ₀ hγ₁ (F.toPolicy (θ t)) s astar
    (optGap M astar s) (hΔ0 s)
    (fun a ha => optGap_le M astar s a ha) hR2

end ClaimIIIWeakened

section AccuracyForcesMass

omit [Nonempty S] [Nonempty A] in
/-- **The `Q`-separation turns a value bound into a mass bound.**

`V^π(s) = ∑_a π(a|s) Q^π(s,a)`, and every `a ≠ a*(s)` is at least `δ` below
`a*(s)`, so the mass sitting off `a*(s)` is paid for at rate `δ`:

```
V^π(s) ≤ Q^π(s,a*) − δ · (1 − π(a*(s)|s)).
```
-/
theorem Vinf_le_Qmax_sub (M : FiniteMDP S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (s : S) (astar : S → A) (δ : ℝ)
    (hsep : ∀ a, a ≠ astar s → Qinf M π s a ≤ Qinf M π s (astar s) - δ) :
    Vinf M π s ≤ Qinf M π s (astar s) - δ * (1 - (π s) (astar s)) := by
  classical
  rw [Vinf_eq_rbar_add M π 1 zero_le_one hr hγ₀ hγ₁ s]
  -- bound every summand by `π a * (Q(a*) - δ)` except the `a*` one
  have hbound : ∀ a ∈ (univ : Finset A), (π s) a * Qinf M π s a
      ≤ (π s) a * Qinf M π s (astar s)
        - (if a = astar s then 0 else (π s) a * δ) := by
    intro a _
    by_cases ha : a = astar s
    · simp [ha]
    · simp only [ha, if_false]
      have := hsep a ha
      nlinarith [(π s).nonneg a]
  refine le_trans (Finset.sum_le_sum hbound) ?_
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (π s).sum_eq_one, one_mul]
  -- the subtracted part is `δ * (1 - π(a*))`
  have hsplit : ∑ a, (if a = astar s then (0:ℝ) else (π s) a * δ)
      = δ * (1 - (π s) (astar s)) := by
    have hpt : ∀ a ∈ (univ : Finset A),
        (if a = astar s then (0:ℝ) else (π s) a * δ)
          = (π s) a * δ - (if a = astar s then (π s) (astar s) * δ else 0) := by
      intro a _
      by_cases ha : a = astar s <;> simp [ha]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_mul,
      (π s).sum_eq_one, Finset.sum_ite_eq' (univ : Finset A) (astar s)]
    simp
    ring
  rw [hsplit]

/-- **Value accuracy at `s` forces mass onto `a*(s)`.**

The decisive step, and the one that removes the policy-space input from Mei's
Claim III entirely.

If the value at `s` is within `ε` of optimal and the `Q`-separation at `s` is
`δ > 0`, then `1 − π(a*(s)|s) ≤ ε/δ`.  Combining `V^π(s) ≤ Q^π(s,a*) − δ·(1−p)`
with `Q^π(s,a*) ≤ Q*(s,a*) = V*(s)` gives `V*(s) − V^π(s) ≥ δ·(1−p)`. -/
theorem mass_lower_of_value_accuracy (M : FiniteMDP S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (s : S) (astar : S → A) (δ ε : ℝ) (hδ : 0 < δ)
    (hQstar : Qstar M s (astar s) = Vstar M s)
    (hsep : ∀ a, a ≠ astar s → Qinf M π s a ≤ Qinf M π s (astar s) - δ)
    (hacc : Vstar M s - Vinf M π s ≤ ε) :
    1 - ε / δ ≤ (π s) (astar s) := by
  have h1 : Vinf M π s ≤ Qinf M π s (astar s) - δ * (1 - (π s) (astar s)) :=
    Vinf_le_Qmax_sub M hr hγ₀ hγ₁ π s astar δ hsep
  have h2 : Qinf M π s (astar s) ≤ Vstar M s := by
    rw [← hQstar]; exact Qinf_le_Qstar M hr hγ₀ hγ₁ π s (astar s)
  -- `δ * (1 - p) ≤ V* - V^π ≤ ε`
  have h3 : δ * (1 - (π s) (astar s)) ≤ ε := by linarith
  have h4 : (1 - (π s) (astar s)) ≤ ε / δ := by
    rw [le_div_iff₀ hδ]
    linarith [h3]
  linarith

end AccuracyForcesMass

section CycleBroken

/-- **Mei's Lemma 9 from VALUE accuracy alone — the cycle is broken.**

The main result of this file.  Mei's Claim III cites AKM Theorem 5.1 for
`π_t(a*(s)|s) → 1`, a statement about the **policy**; AKM Theorem 5.1's route in
this repo reduces back to Lemma 9, which is the circular dependency.

This theorem needs no policy-space input at all.  Its only hypothesis about the
trajectory is

  `hval` :  eventually `V*(s') − V^{π_t}(s') ≤ ε` at every state,

for a single `ε` strictly below `Δ*/4`, where `Δ*` is the MDP's optimal value
gap.  The chain:

1. `Qstar_sub_Qinf_le` turns `hval` into `R₂(s)` at every state.
2. `Q_dominant_of_R2` (Mei's Eq. (304)–(309), static) turns `R₂(s)` into the
   `Q`-separation `Q^{π_t}(s,a*) − Q^{π_t}(s,a) ≥ Δ*(s)/2`.
3. `mass_lower_of_value_accuracy` turns the separation plus `hval` into
   `π_t(a*(s)|s) ≥ 1 − ε/(Δ*(s)/2) > 1/2`, hence mass-dominance — **derived,
   not assumed**.
4. `g9_of_single_entry` closes.

Step 3 is what removes the citation.  Mei need `π_t(a*|s) → 1`; the region
`N_c(s)` only ever asks for `π_t(a*|s) ≥ c(s)/(c(s)+1)`, and `c(s)/(c(s)+1)` is
a threshold below `1`, so a *quantitative* mass bound suffices where they used a
limit.  The bound is available from the value side because off-`a*` mass is paid
for at rate `Δ*(s)/2` in the value. -/
theorem g9_of_value_accuracy (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : S) (θ : ℕ → E S A)
    (hstep : ∀ t, θ (t + 1)
      = θ t + ((1 - M.γ) ^ 3 / 8) • gradient (fun w => Vinf M (F.toPolicy w) μ) (θ t))
    (πstar : Policy S A) (hstar : ∀ s, Vinf M πstar s = Vstar M s)
    (astar : S → A) (hastar : ∀ s, 0 < (πstar s) (astar s))
    (hgap : ∀ s a, a ≠ astar s → Qstar M s a < Qstar M s (astar s))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hsmall : ∀ s, 4 * ε < optGap M astar s)
    (T : ℕ)
    (hval : ∀ t, T ≤ t → ∀ s', Vstar M s' - Vinf M (F.toPolicy (θ t)) s' ≤ ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, c ≤ ⨅ s : S, (F.toPolicy (θ t) s) (astar s) := by
  classical
  have hΔ0 : ∀ s, 0 ≤ optGap M astar s := fun s => optGap_nonneg M astar s hgap
  have hΔpos : ∀ s, 0 < optGap M astar s := fun s => by
    have := hsmall s; linarith [hε0]
  -- Step 1+2: the `Q`-separation at every state, from time `T` on
  have hsep : ∀ t, T ≤ t → ∀ s, ∀ a, a ≠ astar s →
      Qinf M (F.toPolicy (θ t)) s a
        ≤ Qinf M (F.toPolicy (θ t)) s (astar s) - optGap M astar s / 2 := by
    intro t ht s a ha
    have hR2 : Qstar M s (astar s) - optGap M astar s / 2
        ≤ Qinf M (F.toPolicy (θ t)) s (astar s) := by
      have := Qstar_sub_Qinf_le M hγ₀ hγ₁ (F.toPolicy (θ t)) ε hε0 (hval t ht) s (astar s)
      have := hsmall s
      linarith
    have := Q_sep_of_R2 M hr hγ₀ hγ₁ (F.toPolicy (θ t)) s astar (optGap M astar s)
      (fun a ha => optGap_le M astar s a ha) hR2 a ha
    linarith
  -- Step 3: mass-dominance at time `T`, DERIVED from the value bound
  have hmassT : ∀ s, ∀ a, (F.toPolicy (θ T) s) a ≤ (F.toPolicy (θ T) s) (astar s) := by
    intro s
    have hQstar : Qstar M s (astar s) = Vstar M s :=
      gap_Qstar_astar M hr hγ₀ hγ₁ πstar hstar astar hastar s
    have hlow : 1 - ε / (optGap M astar s / 2) ≤ (F.toPolicy (θ T) s) (astar s) :=
      mass_lower_of_value_accuracy M hr hγ₀ hγ₁ (F.toPolicy (θ T)) s astar
        (optGap M astar s / 2) ε (by linarith [hΔpos s]) hQstar
        (hsep T le_rfl s) (hval T le_rfl s)
    -- `4ε < Δ` gives `ε / (Δ/2) < 1/2`, so the mass exceeds `1/2`
    have hhalf : (1:ℝ)/2 ≤ (F.toPolicy (θ T) s) (astar s) := by
      have hd : (0:ℝ) < optGap M astar s / 2 := by linarith [hΔpos s]
      have : ε / (optGap M astar s / 2) ≤ 1/2 := by
        rw [div_le_iff₀ hd]
        have := hsmall s; linarith
      linarith
    exact fun a => by
      by_cases ha : a = astar s
      · exact le_of_eq (by rw [ha])
      · exact le_of_half_le (F.toPolicy (θ T) s) (astar s) a ha hhalf
  -- Step 4
  refine g9_of_single_entry M F hF hr hγ₀ hγ₁ μ θ hstep astar (fun _ => T) ?_ hmassT
  intro s t ht a
  by_cases ha : a = astar s
  · exact le_of_eq (by rw [ha])
  · have := hsep t ht s a ha
    linarith [hΔpos s]

end CycleBroken

section Sharpened

/-- **The mass bound needs only the value gap AT `s`.**

`mass_lower_of_value_accuracy` already takes `hacc` at the single state `s`;
this restates the consequence in the form the sharpened reduction uses, and
records the threshold at which mass-dominance follows.

`2 * ε < δ` gives `π(a*(s)|s) > 1/2`, and a mass above `1/2` beats every
competitor because the rest share less than `1/2` (`le_of_half_le`). -/
theorem mass_dominant_of_value_accuracy (M : FiniteMDP S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (s : S) (astar : S → A) (δ ε : ℝ) (hδ : 0 < δ)
    (hsmall : 2 * ε < δ)
    (hQstar : Qstar M s (astar s) = Vstar M s)
    (hsep : ∀ a, a ≠ astar s → Qinf M π s a ≤ Qinf M π s (astar s) - δ)
    (hacc : Vstar M s - Vinf M π s ≤ ε) :
    ∀ a, (π s) a ≤ (π s) (astar s) := by
  have hlow : 1 - ε / δ ≤ (π s) (astar s) :=
    mass_lower_of_value_accuracy M hr hγ₀ hγ₁ π s astar δ ε hδ hQstar hsep hacc
  have hhalf : (1:ℝ)/2 ≤ (π s) (astar s) := by
    have : ε / δ ≤ 1/2 := by rw [div_le_iff₀ hδ]; linarith
    linarith
  intro a
  by_cases ha : a = astar s
  · exact le_of_eq (by rw [ha])
  · exact le_of_half_le (π s) (astar s) a ha hhalf

end Sharpened

section TypeMatch

/-! Restatements of the file's main results with their own binders, inhabited by
the proof terms above (the pattern at the end of `Proofs/TRPO.lean`). -/

/-- Mei's Eq. (304)–(309): `R₂` plus the optimal value gap force `Q`-dominance,
statically. -/
example : ∀ (M : FiniteMDP S A),
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (π : Policy S A) (s : S) (astar : S → A) (Δ : ℝ), 0 ≤ Δ →
    (∀ a, a ≠ astar s → Qstar M s (astar s) - Qstar M s a ≥ Δ) →
    Qstar M s (astar s) - Δ / 2 ≤ Qinf M π s (astar s) →
    ∀ a, Qinf M π s a ≤ Qinf M π s (astar s) :=
  fun M hr hγ₀ hγ₁ π s astar Δ hΔ0 hΔ hR2 =>
    Q_dominant_of_R2 M hr hγ₀ hγ₁ π s astar Δ hΔ0 hΔ hR2

/-- Value accuracy at `s` forces mass onto `a*(s)`: `1 − π(a*|s) ≤ ε/δ`. -/
example : ∀ (M : FiniteMDP S A),
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (π : Policy S A) (s : S) (astar : S → A) (δ ε : ℝ), 0 < δ →
    Qstar M s (astar s) = Vstar M s →
    (∀ a, a ≠ astar s → Qinf M π s a ≤ Qinf M π s (astar s) - δ) →
    Vstar M s - Vinf M π s ≤ ε →
    1 - ε / δ ≤ (π s) (astar s) :=
  fun M hr hγ₀ hγ₁ π s astar δ ε hδ hQ hsep hacc =>
    mass_lower_of_value_accuracy M hr hγ₀ hγ₁ π s astar δ ε hδ hQ hsep hacc

/-- Lemma 9 from a single entry into the nice region. -/
example : ∀ (M : FiniteMDP S A) (F : VecPolicy S A (E S A)),
    (∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a) →
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (μ : S) (θ : ℕ → E S A),
    (∀ t, θ (t + 1)
      = θ t + ((1 - M.γ) ^ 3 / 8) • gradient (fun w => Vinf M (F.toPolicy w) μ) (θ t)) →
    ∀ (astar : S → A) (T : S → ℕ),
    (∀ s, ∀ t, T s ≤ t → ∀ a, Qinf M (F.toPolicy (θ t)) s a
      ≤ Qinf M (F.toPolicy (θ t)) s (astar s)) →
    (∀ s, ∀ a, (F.toPolicy (θ (T s)) s) a ≤ (F.toPolicy (θ (T s)) s) (astar s)) →
    ∃ c : ℝ, 0 < c ∧ ∀ t, c ≤ ⨅ s : S, (F.toPolicy (θ t) s) (astar s) :=
  fun M F hF hr hγ₀ hγ₁ μ θ hstep astar T hQ hmass =>
    g9_of_single_entry M F hF hr hγ₀ hγ₁ μ θ hstep astar T hQ hmass

/-- **The cycle-breaking reduction**: Mei's Lemma 9 from value accuracy alone. -/
example : ∀ (M : FiniteMDP S A) (F : VecPolicy S A (E S A)),
    (∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a) →
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (μ : S) (θ : ℕ → E S A),
    (∀ t, θ (t + 1)
      = θ t + ((1 - M.γ) ^ 3 / 8) • gradient (fun w => Vinf M (F.toPolicy w) μ) (θ t)) →
    ∀ (πstar : Policy S A), (∀ s, Vinf M πstar s = Vstar M s) →
    ∀ (astar : S → A), (∀ s, 0 < (πstar s) (astar s)) →
    (∀ s a, a ≠ astar s → Qstar M s a < Qstar M s (astar s)) →
    ∀ (ε : ℝ), 0 ≤ ε → (∀ s, 4 * ε < optGap M astar s) →
    ∀ (T : ℕ),
    (∀ t, T ≤ t → ∀ s', Vstar M s' - Vinf M (F.toPolicy (θ t)) s' ≤ ε) →
    ∃ c : ℝ, 0 < c ∧ ∀ t, c ≤ ⨅ s : S, (F.toPolicy (θ t) s) (astar s) :=
  fun M F hF hr hγ₀ hγ₁ μ θ hstep πstar hstar astar hastar hgap ε hε0 hsmall T hval =>
    g9_of_value_accuracy M F hF hr hγ₀ hγ₁ μ θ hstep πstar hstar astar hastar
      hgap ε hε0 hsmall T hval

end TypeMatch

/-! ## Axiom / type audit -/
section Audit

#print axioms Q_sep_of_R2
#print axioms Q_dominant_of_R2
#print axioms le_of_softmax_le
#print axioms mass_dominant_step
#print axioms mass_dominant_forever
#print axioms g9_of_single_entry
#print axioms Qstar_sub_Qinf_eq
#print axioms Qstar_sub_Qinf_le
#print axioms optGap_pos
#print axioms optGap_nonneg
#print axioms optGap_le
#print axioms g9_of_value_accuracy_and_single_mass
#print axioms Vinf_le_Qmax_sub
#print axioms mass_lower_of_value_accuracy
#print axioms g9_of_value_accuracy
#print axioms mass_dominant_of_value_accuracy

end Audit
end

end Proofs
end PolicyGradient
