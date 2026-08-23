/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import PolicyGradient.Meta.Paper
import PolicyGradient.Target
import PolicyGradient.Proofs.GAE

/-!
# GAE.lean — frozen goals from Generalized Advantage Estimation

Schulman, Moritz, Levine, Jordan, Abbeel, *High-Dimensional Continuous Control
Using Generalized Advantage Estimation*, ICLR 2016, arXiv:1506.02438.

**Why this paper.** It is the estimator half of the TRPO story: TRPO estimates
`A_π` by plain Monte-Carlo returns with no bias-variance knob, and this paper
is exactly what replaces that. In practice the two are used together.

**Scope, stated honestly.** The paper's headline claims — that `GAE(γ,λ)` is
`γ`-just at `λ = 1`, and trades bias for variance at `λ < 1` — are claims about
an *estimator's bias and variance*, which need expectations over trajectory
distributions. This repo has no such apparatus, so the goals below are the
paper's **deterministic algebraic core**: the identities that hold pointwise
along any realized trajectory, before any expectation is taken.

That is a real restriction and it is not hidden: `gae_gamma_just` (Definition 1
/ Proposition 1) is *not* stated here, because stating it honestly requires the
probabilistic machinery. What is here are the identities that any proof of
those claims must go through first. When trajectory-level expectation exists in
this repo — the TRPO coupling work is the first step toward it — the bias
statements become sayable, and this file is where they will be added.
-/

namespace PolicyGradient

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-! ### The exponentially-weighted average collapses to eq. (16)

VERBATIM, eq. (16) and the display above it:

> The generalized advantage estimator GAE(γ, λ) is defined as the
> exponentially-weighted average of these k-step estimators:
> ```
> Â_t^{GAE(γ,λ)} := (1−λ)( Â_t^{(1)} + λÂ_t^{(2)} + λ²Â_t^{(3)} + ... )
> ```
> ... we see that the advantage estimator has a remarkably simple formula
> involving a discounted sum of Bellman residual terms.

The paper asserts the collapse from the weighted average of `k`-step estimators
to `∑_l (γλ)^l δ_{t+l}` as an algebraic step. This is that step. -/
@[paper "GAE2016" "eq. (16)"]
theorem gae_weighted_average_eq_residual_sum
    (M : FiniteMDP S A) (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (δ : ℕ → ℝ) (R : ℝ) (hδ : ∀ l, |δ l| ≤ R) :
    (1 - lam) * ∑' k : ℕ, lam ^ k * kStepEst M δ (k + 1)
      = ∑' l : ℕ, (M.γ * lam) ^ l * δ l :=
  Proofs.gae_weighted_average_eq_residual_sum_proof M lam hlam₀ hlam₁ hγ₀ hγ₁ δ R hδ

/-! ### The two special cases -/

/-- **GAE(γ, 0)**, VERBATIM from eq. (17):

> `GAE(γ, 0) :  Â_t := δ_t = r_t + γV(s_{t+1}) − V(s_t)` -/
@[paper "GAE2016" "eq. (17)"]
theorem gae_lambda_zero (M : FiniteMDP S A) (V : S → ℝ) (s : S) (a : A)
    (δ : ℕ → ℝ) (hδ : δ 0 = tdResidual M V s a) :
    ∑' l : ℕ, (M.γ * 0) ^ l * δ l = tdResidual M V s a :=
  Proofs.gae_lambda_zero_proof M V s a δ hδ

/-- **GAE(γ, 1)**, VERBATIM from eq. (18):

> `GAE(γ, 1) :  Â_t := ∑_{l=0}^∞ γ^l δ_{t+l} = ∑_{l=0}^∞ γ^l r_{t+l} − V(s_t)`

The second equality is the telescoping identity: the `V` terms cancel in pairs,
leaving only the discounted reward sum minus the value at the starting state.
This is what makes `GAE(γ,1)` "γ-just regardless of the accuracy of `V`" — the
estimator stops depending on `V` except through a single additive constant. -/
@[paper "GAE2016" "eq. (18)"]
theorem gae_lambda_one_telescopes
    (M : FiniteMDP S A) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (V : ℕ → ℝ) (r : ℕ → ℝ) (Rb : ℝ) (hV : ∀ t, |V t| ≤ Rb) (hr : ∀ t, |r t| ≤ Rb)
    (δ : ℕ → ℝ) (hδ : ∀ l, δ l = r l + M.γ * V (l + 1) - V l) :
    ∑' l : ℕ, M.γ ^ l * δ l = (∑' l : ℕ, M.γ ^ l * r l) - V 0 :=
  Proofs.gae_lambda_one_telescopes_proof M hγ₀ hγ₁ V r Rb hV hr δ hδ

/-! ### The TD residual is the advantage when `V = V^π`

VERBATIM, eq. (10):

> if we have the correct value function `V = V^{π,γ}`, then it is a γ-just
> advantage estimator, and in fact, an unbiased estimator of `A^{π,γ}`:
> ```
> E_{s_{t+1}}[δ_t^{V^{π,γ}}] = E_{s_{t+1}}[r_t + γV^{π,γ}(s_{t+1}) − V^{π,γ}(s_t)]
>                            = E_{s_{t+1}}[Q^{π,γ}(s_t,a_t) − V^{π,γ}(s_t)]
>                            = A^{π,γ}(s_t, a_t).
> ```

> However, this estimator is only γ-just for `V = V^{π,γ}`, otherwise it will
> yield biased policy gradient estimates.

The `E_{s_{t+1}}` is already discharged inside `tdResidual` (it averages the
successor), so this is an identity, and it is the one place the paper's chain
is fully deterministic. -/
@[paper "GAE2016" "eq. (10)"]
theorem tdResidual_eq_adv (M : FiniteMDP S A) (π : Policy S A) (s : S) (a : A) :
    tdResidual M (Vinf M π) s a = advInf M π s a :=
  Proofs.tdResidual_eq_adv_proof M π s a

end PolicyGradient
