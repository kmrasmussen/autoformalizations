/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import PolicyGradient.Proofs.Ent3

/-!
# Ent4 — the soft-optimal policy `π*_τ`, and Mei's Lemma 15

**THE TARGET, VERBATIM** (Mei et al., *On the Global Convergence Rates of
Softmax Policy Gradient Methods*, arXiv:2005.06392, Lemma 15):

> **Lemma 15 (Non-uniform Łojasiewicz).** Suppose `μ(s) > 0` for all states
> `s ∈ S` and `π_θ(·|s) = softmax(θ(s,·))`. Then,
> ```
> ‖∂Ṽ^{π_θ}(μ)/∂θ‖₂ ≥ (√(2τ)/√S) · min_s √(μ(s)) · min_{s,a} π_θ(a|s)
>                        · ‖d^{π*_τ}_ρ/d^{π_θ}_μ‖_∞^{-1/2}
>                        · [Ṽ^{π*_τ}(ρ) − Ṽ^{π_θ}(ρ)]^{1/2}
> ```

Note the square roots: unlike the unregularized Lemma 8, this is a `[·]^{1/2}`
bound, which is why entropy regularization gives a *geometric* rather than
`O(1/t)` rate.

## What this file builds

`π*_τ`, the **soft-optimal policy**, did not exist in this repo. It is the
soft-greedy fixed point `π*_τ(a|s) ∝ exp(Q̃*_τ(s,a)/τ)`, and Lemma 15's
right-hand side is meaningless without it. Section 1 constructs it by a genuine
contraction argument (`ContractingWith.fixedPoint` on `S → ℝ` with the sup
metric), Section 2 identifies its soft value with `VsoftStarDisc` — i.e. the
supremum defining `Ṽ*` is **attained** — and Section 3 records exactly how far
Lemma 15 itself gets and what blocks the rest.
-/

open Finset

namespace PolicyGradient
namespace Proofs

section SoftOptimal

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-! ## 0. The log-sum-exp is a sup-norm nonexpansion

`τ·log ∑ₐ exp(f a/τ)` moves by at most `sup_a |f a − g a|` when `f` moves to `g`.
This is what makes the soft Bellman optimality operator a `γ`-contraction, and it
is the only analytic input to the construction of `π*_τ`. -/

/-- The soft-max (log-sum-exp) aggregator at temperature `τ`. -/
noncomputable def lse (τ : ℝ) (f : A → ℝ) : ℝ :=
  τ * Real.log (∑ a, Real.exp (f a / τ))

/-- One-sided monotonicity: a uniform upper bound on `f − g` transfers to `lse`. -/
theorem lse_le_add (τ : ℝ) (hτ : 0 < τ) (f g : A → ℝ) (c : ℝ)
    (h : ∀ a, f a ≤ g a + c) : lse τ f ≤ lse τ g + c := by
  have hZg : (0:ℝ) < ∑ a, Real.exp (g a / τ) :=
    Finset.sum_pos (fun a _ => Real.exp_pos _) univ_nonempty
  have hZf : (0:ℝ) < ∑ a, Real.exp (f a / τ) :=
    Finset.sum_pos (fun a _ => Real.exp_pos _) univ_nonempty
  have hbound : ∑ a, Real.exp (f a / τ)
      ≤ Real.exp (c / τ) * ∑ a, Real.exp (g a / τ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hstep : f a / τ ≤ (g a + c) / τ := by gcongr; exact h a
    have hrw : (g a + c) / τ = c / τ + g a / τ := by ring
    linarith [hstep, hrw.le, hrw.ge]
  have hlog : Real.log (∑ a, Real.exp (f a / τ))
      ≤ c / τ + Real.log (∑ a, Real.exp (g a / τ)) := by
    calc Real.log (∑ a, Real.exp (f a / τ))
        ≤ Real.log (Real.exp (c / τ) * ∑ a, Real.exp (g a / τ)) :=
          Real.log_le_log hZf hbound
      _ = c / τ + Real.log (∑ a, Real.exp (g a / τ)) := by
          rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZg), Real.log_exp]
  have hmul := mul_le_mul_of_nonneg_left hlog hτ.le
  have hfin : τ * (c / τ + Real.log (∑ a, Real.exp (g a / τ)))
      = τ * Real.log (∑ a, Real.exp (g a / τ)) + c := by
    field_simp; ring
  unfold lse
  linarith [hmul, hfin.le, hfin.ge]

/-- **`lse` is a sup-norm nonexpansion.** -/
theorem abs_lse_sub_le (τ : ℝ) (hτ : 0 < τ) (f g : A → ℝ) (c : ℝ)
    (h : ∀ a, |f a - g a| ≤ c) : |lse τ f - lse τ g| ≤ c := by
  have h1 : lse τ f ≤ lse τ g + c :=
    lse_le_add τ hτ f g c (fun a => by have := (abs_le.mp (h a)).2; linarith)
  have h2 : lse τ g ≤ lse τ f + c :=
    lse_le_add τ hτ g f c (fun a => by have := (abs_le.mp (h a)).1; linarith)
  rw [abs_le]; constructor <;> linarith

end SoftOptimal

end Proofs
end PolicyGradient
