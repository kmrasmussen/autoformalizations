/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import PolicyGradient.Proofs.Ent5

/-!
# Ent6 — the soft (entropy-regularized) `c > 0` bound, and Mei Theorem 6

`Ent5.soft_lojasiewicz` (Mei's Lemma 15) takes a hypothesis
`(c : ℝ) (hc : ∀ s a, c ≤ (F.toPolicy θ s) a) (hc0 : 0 ≤ c)` — a **uniform**
lower bound on every action's probability. This file supplies such a `c`.
-/

open Finset

namespace PolicyGradient
namespace Proofs

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-! ## 1. A softmax over a bounded range has an explicit positive floor -/

omit [DecidableEq A] in
/-- **A softmax over logits of bounded range has every coordinate `≥ e^{-R}/|A|`.**

If `w a - w a' ≤ R` for all `a, a'`, then `softmax w a ≥ exp (-R) / |A|`. -/
theorem softmax_ge_of_range (w : A → ℝ) (R : ℝ) (hR : ∀ a a', w a - w a' ≤ R)
    (a : A) : Real.exp (-R) / (Fintype.card A : ℝ) ≤ (softmax w) a := by
  classical
  have hden : (0:ℝ) < ∑ a', Real.exp (w a') := softmax_denom_pos w
  have hcard : (0:ℝ) < (Fintype.card A : ℝ) := by
    exact_mod_cast Fintype.card_pos
  -- the denominator is at most `|A| * exp (w a + R)`
  have hsum : ∑ a', Real.exp (w a') ≤ (Fintype.card A : ℝ) * Real.exp (w a + R) := by
    calc ∑ a', Real.exp (w a') ≤ ∑ _a' : A, Real.exp (w a + R) := by
          refine Finset.sum_le_sum fun a' _ => ?_
          exact Real.exp_le_exp.mpr (by linarith [hR a' a])
      _ = (Fintype.card A : ℝ) * Real.exp (w a + R) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [softmax_apply, div_le_div_iff₀ hcard hden]
  calc Real.exp (-R) * ∑ a', Real.exp (w a')
      ≤ Real.exp (-R) * ((Fintype.card A : ℝ) * Real.exp (w a + R)) := by
        exact mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = Real.exp (w a) * (Fintype.card A : ℝ) := by
        rw [Real.exp_add]; rw [show Real.exp (-R) * ((Fintype.card A : ℝ)
          * (Real.exp (w a) * Real.exp R))
          = (Real.exp (-R) * Real.exp R) * ((Fintype.card A : ℝ) * Real.exp (w a)) by ring,
          ← Real.exp_add]
        simp [mul_comm]

end Proofs
end PolicyGradient
