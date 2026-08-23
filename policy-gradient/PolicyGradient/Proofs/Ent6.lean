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


/-! ## 2. `π*_τ` has an explicit positive floor

`Q̃*_τ(s,a) = r(s,a) + γ ∑ P(s'|s,a) Ṽ*_τ(s')` with `|r| ≤ 1` and
`|Ṽ*_τ| ≤ (1 + τ(|A|-1))/(1-γ)` (`abs_VsoftDisc_le` at `π*_τ`), so the logits
`Q̃*_τ(s,·)/τ` lie in a band of width `2(1 + γB)/τ`, and §1 applies. -/

/-- The uniform bound on `Ṽ*_τ`: `(1 + τ(|A|-1))/(1-γ)`. -/
noncomputable def softValBound (A : Type*) [Fintype A] (τ γ : ℝ) : ℝ :=
  (1 + τ * ((Fintype.card A : ℝ) - 1)) / (1 - γ)

omit [DecidableEq S] [DecidableEq A] in
theorem softValBound_nonneg (τ γ : ℝ) (hτ : 0 ≤ τ) (hγ₁ : γ < 1) :
    0 ≤ softValBound A τ γ := by
  have h1 : (0:ℝ) ≤ (Fintype.card A : ℝ) - 1 := by
    have : (1:ℕ) ≤ Fintype.card A := Fintype.card_pos
    have : (1:ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast this
    linarith
  unfold softValBound
  apply div_nonneg (by nlinarith) (by linarith)

/-- `|Ṽ*_τ(s)| ≤ softValBound`. -/
theorem abs_VsoftOpt_le (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) :
    |VsoftOpt M τ hτ hγ₀ hγ₁ s| ≤ softValBound A τ M.γ := by
  rw [← VsoftDisc_softOptimalPolicy M τ hτ hr hγ₀ hγ₁ s]
  exact abs_VsoftDisc_le M _ τ hτ.le hr hγ₀ hγ₁ s
/-- `|Q̃*_τ(s,a)| ≤ 1 + γ · softValBound`. -/
theorem abs_QsoftOpt_le [DecidableEq S] (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) (a : A) :
    |QsoftOpt M τ hτ hγ₀ hγ₁ s a| ≤ 1 + M.γ * softValBound A τ M.γ := by
  have hexp : |∑ s', (M.P s a) s' * VsoftOpt M τ hτ hγ₀ hγ₁ s'|
      ≤ softValBound A τ M.γ := by
    calc |∑ s', (M.P s a) s' * VsoftOpt M τ hτ hγ₀ hγ₁ s'|
        ≤ ∑ s', |(M.P s a) s' * VsoftOpt M τ hτ hγ₀ hγ₁ s'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s', (M.P s a) s' * softValBound A τ M.γ := by
          refine Finset.sum_le_sum fun s' _ => ?_
          rw [abs_mul, abs_of_nonneg ((M.P s a).nonneg s')]
          exact mul_le_mul_of_nonneg_left
            (abs_VsoftOpt_le M τ hτ hr hγ₀ hγ₁ s') ((M.P s a).nonneg s')
      _ = softValBound A τ M.γ := by
          rw [← Finset.sum_mul, (M.P s a).sum_eq_one, one_mul]
  unfold QsoftOpt
  calc |M.r s a + M.γ * ∑ s', (M.P s a) s' * VsoftOpt M τ hτ hγ₀ hγ₁ s'|
      ≤ |M.r s a| + |M.γ * ∑ s', (M.P s a) s' * VsoftOpt M τ hτ hγ₀ hγ₁ s'| :=
        abs_add_le _ _
    _ ≤ 1 + M.γ * softValBound A τ M.γ := by
        rw [abs_mul, abs_of_nonneg hγ₀]
        exact add_le_add (hr s a) (mul_le_mul_of_nonneg_left hexp hγ₀)

omit [DecidableEq S] in
/-- **TARGET 1 — an explicit positive floor for the soft-optimal policy.**

`π*_τ(a|s) ≥ exp(−2(1 + γ·B)/τ)/|A|` where `B = (1 + τ(|A|−1))/(1−γ)`.

Self-contained: it needs only `|r| ≤ 1` and `0 ≤ γ < 1`. -/
theorem softOptimalPolicy_ge [DecidableEq S] (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) (a : A) :
    Real.exp (-(2 * (1 + M.γ * softValBound A τ M.γ) / τ)) / (Fintype.card A : ℝ)
      ≤ (softOptimalPolicy M τ hτ hγ₀ hγ₁ s) a := by
  rw [softOptimalPolicy]
  refine softmax_ge_of_range _ _ (fun a₁ a₂ => ?_) a
  have h1 := abs_le.mp (abs_QsoftOpt_le M τ hτ hr hγ₀ hγ₁ s a₁)
  have h2 := abs_le.mp (abs_QsoftOpt_le M τ hτ hr hγ₀ hγ₁ s a₂)
  rw [div_sub_div_same, div_le_div_iff₀ hτ hτ]
  nlinarith [h1.1, h1.2, h2.1, h2.2, hτ]

omit [DecidableEq S] [DecidableEq A] [Nonempty S] in
/-- The floor is strictly positive. -/
theorem softOptimalPolicy_floor_pos (M : FiniteMDP S A) (τ : ℝ) :
    0 < Real.exp (-(2 * (1 + M.γ * softValBound A τ M.γ) / τ))
          / (Fintype.card A : ℝ) := by
  have : (0:ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  positivity

end Proofs
end PolicyGradient
