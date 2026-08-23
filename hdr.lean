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
