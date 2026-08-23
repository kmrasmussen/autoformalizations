/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import PolicyGradient.Meta.Paper
import PolicyGradient.Target
import PolicyGradient.Proofs

/-!
# TRPO.lean — frozen goals for Trust Region Policy Optimization

Schulman, Levine, Moritz, Jordan, Abbeel, *Trust Region Policy Optimization*,
ICML 2015, arXiv:1502.05477.

Same discipline as `Goal.lean`: statements frozen, transcribed verbatim from the
source before proving, discharged by a reference to a lemma in `Proofs/`.

## Why this paper

Chosen because its proof obligations are **algebraic and finite-horizon**, which
is what this development has been able to close quickly. The asymptotic results
(AKM Theorem 5.1) have resisted seven attempts; every algebraic one — Bellman
optimality, performance difference, smoothness, Łojasiewicz, the `O(1/T)` rate —
went through.

It also composes with what exists rather than needing a new foundation: TRPO's
Lemma 1 **is** `Proofs.perfDiffInf`, already proved, and the surrogate is built
from `dinf` and `advInf`, both in `Target.lean`.

## Honest scope note

TRPO's Theorem 1 is a *monotonic improvement* bound, not a convergence rate. And
PPO's clipping heuristic — the thing practitioners actually run — has **no**
such guarantee; that gap between PPO and TRPO is known and is not something this
file can close.
-/

open Finset

namespace PolicyGradient

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-! ### The surrogate objective -/

/-- TRPO's surrogate `L_π(π̃)`, VERBATIM from eq. (3):

> `L_π(π̃) = η(π) + ∑_s ρ_π(s) ∑_a π̃(a|s) A_π(s,a)`

It replaces the *new* policy's occupancy `ρ_{π̃}` with the *old* policy's `ρ_π`,
which is exactly the approximation Theorem 1 bounds the error of. Note `ρ_π` is
this repo's `dinf` (unnormalized — see the warning on `mismatchCoeff`). -/
noncomputable def trpoSurrogate (M : FiniteMDP S A) (π π' : Policy S A) (s₀ : S) : ℝ :=
  Vinf M π s₀ + ∑ s, dinf M π s₀ s * ∑ a, (π' s) a * advInf M π s a

/-- Total variation distance between the two policies at a state. -/
noncomputable def tvAt (π π' : Policy S A) (s : S) : ℝ :=
  (1 / 2) * ∑ a, |(π s) a - (π' s) a|

/-- `α = D_TV^max(π_old, π_new)` — the maximum over states. -/
noncomputable def tvMax (π π' : Policy S A) : ℝ := ⨆ s : S, tvAt π π' s

/-! ### Lemma 1 — the performance difference identity -/

/-- **TRPO Lemma 1.**

VERBATIM, Schulman et al. (arXiv:1502.05477) Lemma 1, eq. (19):

> **Lemma 1.** Given two policies `π, π̃`,
> ```
> η(π̃) = η(π) + E_{τ ∼ π̃}[ ∑_{t=0}^∞ γ^t A_π(s_t, a_t) ]
> ```

This is Kakade & Langford's performance difference lemma, which this repo
already proves as `Proofs.perfDiffInf`. Stated here so the TRPO development is
self-contained and the citation is explicit. -/
@[paper "TRPO2015" "Lemma 1"]
theorem trpo_lemma1 (M : FiniteMDP S A) (π π' : Policy S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s₀ : S) :
    Vinf M π' s₀ - Vinf M π s₀
      = ∑ s, dinf M π' s₀ s * ∑ a, (π' s) a * advInf M π s a := sorry

/-! ### Theorem 1 — the monotonic improvement bound -/

/-- **TRPO Theorem 1 — the policy improvement bound.**

VERBATIM, Schulman et al. (arXiv:1502.05477) Theorem 1:

> **Theorem 1.** Let `α = D_TV^max(π_old, π_new)`. Then the following bound
> holds:
> ```
> η(π_new) ≥ L_{π_old}(π_new) − (4γε/(1−γ)²)·α²
> ```
> where `ε = max_{s,a} |A_π(s,a)|`.

This is the result that makes TRPO's monotonic improvement guarantee work: the
surrogate `L` uses the *old* occupancy, and Theorem 1 bounds how much that
approximation can cost.

The paper gives two proofs — one coupling argument extending Kakade & Langford,
one via perturbation theory. The coupling route is the one to follow here, since
`Proofs.perfDiffInf` already supplies its starting point. -/
@[paper "TRPO2015" "Theorem 1"]
theorem trpo_theorem1 (M : FiniteMDP S A) (π π' : Policy S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (ε : ℝ) (hε : ∀ s a, |advInf M π s a| ≤ ε) (s₀ : S) :
    trpoSurrogate M π π' s₀ - 4 * M.γ * ε / (1 - M.γ) ^ 2 * tvMax π π' ^ 2
      ≤ Vinf M π' s₀ := sorry

/-! ### The KL corollary

The paper then converts total variation to KL via Pinsker. -/

/-- **TRPO eq. (9) — the KL form of the improvement bound.**

VERBATIM, Schulman et al.:

> Next, we note the following relationship between the total variation
> divergence and the KL divergence (Pollard (2000), Ch. 3):
> `D_TV(p ‖ q)² ≤ D_KL(p ‖ q)`. Let
> `D_KL^max(π, π̃) = max_s D_KL(π(·|s) ‖ π̃(·|s))`. The following bound then
> follows directly from Theorem 1:
> ```
> η(π̃) ≥ L_π(π̃) − C·D_KL^max(π, π̃),   where C = 4γε/(1−γ)²
> ```

Pinsker's inequality is in Mathlib, so this should follow from
`trpo_theorem1` by substitution. -/
@[paper "TRPO2015" "eq. (9)"]
theorem trpo_kl_bound (M : FiniteMDP S A) (π π' : Policy S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (ε : ℝ) (hε : ∀ s a, |advInf M π s a| ≤ ε)
    (klMax : ℝ) (hkl : ∀ s, tvAt π π' s ^ 2 ≤ klMax) (s₀ : S) :
    trpoSurrogate M π π' s₀ - 4 * M.γ * ε / (1 - M.γ) ^ 2 * klMax
      ≤ Vinf M π' s₀ := sorry

end PolicyGradient
