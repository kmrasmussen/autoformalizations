/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import PolicyGradient.Target

/-!
# Proofs of the four frozen GAE goals

Schulman, Moritz, Levine, Jordan, Abbeel, *High-Dimensional Continuous Control
Using Generalized Advantage Estimation*, ICLR 2016, arXiv:1506.02438v6.

The four goals in `PolicyGradient/GAE.lean` are the paper's deterministic
algebraic core. This file proves all four.
-/

namespace PolicyGradient.Proofs

open scoped BigOperators

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-! ## eq. (10) — the TD residual of the true value function is the advantage -/

/-- **eq. (10).** `tdResidual M (Vinf M π) s a = advInf M π s a`. -/
theorem tdResidual_eq_adv_proof (M : FiniteMDP S A) (π : Policy S A) (s : S) (a : A) :
    tdResidual M (Vinf M π) s a = advInf M π s a := rfl

/-! ## eq. (17) — GAE(γ, 0) is the bare TD residual -/

/-- **eq. (17).** With `lam = 0` the weight `(γ*0)^l` vanishes for `l ≥ 1`. -/
theorem gae_lambda_zero_proof (M : FiniteMDP S A) (V : S → ℝ) (s : S) (a : A)
    (δ : ℕ → ℝ) (hδ : δ 0 = tdResidual M V s a) :
    ∑' l : ℕ, (M.γ * 0) ^ l * δ l = tdResidual M V s a := by
  rw [tsum_eq_single 0]
  · simpa using hδ
  · intro l hl
    rw [mul_zero, zero_pow hl, zero_mul]

/-! ## eq. (18) — GAE(γ, 1) telescopes -/

/-- The partial-sum form of the telescoping identity, by induction on `n`. -/
theorem gae_partial_telescope (M : FiniteMDP S A)
    (V : ℕ → ℝ) (r : ℕ → ℝ) (δ : ℕ → ℝ)
    (hδ : ∀ l, δ l = r l + M.γ * V (l + 1) - V l) (n : ℕ) :
    ∑ l ∈ Finset.range n, M.γ ^ l * δ l
      = (∑ l ∈ Finset.range n, M.γ ^ l * r l) + M.γ ^ n * V n - V 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hδ n]
    ring

/-- `γ^n * V n → 0` when `|V| ≤ Rb` and `0 ≤ γ < 1`. -/
theorem tendsto_pow_mul_bounded (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (V : ℕ → ℝ) (Rb : ℝ) (hV : ∀ t, |V t| ≤ Rb) :
    Filter.Tendsto (fun n => γ ^ n * V n) Filter.atTop (nhds 0) := by
  have hRb : 0 ≤ Rb := le_trans (abs_nonneg (V 0)) (hV 0)
  have hgeo : Filter.Tendsto (fun n : ℕ => γ ^ n * Rb) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const Rb
    simpa using this
  refine squeeze_zero_norm' ?_ hgeo
  filter_upwards with n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ n)]
  exact mul_le_mul_of_nonneg_left (hV n) (pow_nonneg hγ₀ n)

/-- Geometrically-dominated series are summable. -/
theorem summable_pow_mul_bounded (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (f : ℕ → ℝ) (R : ℝ) (hf : ∀ t, |f t| ≤ R) :
    Summable (fun l => γ ^ l * f l) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right R) ?_
  intro l
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ l)]
  exact mul_le_mul_of_nonneg_left (hf l) (pow_nonneg hγ₀ l)

/-- **eq. (18).** -/
theorem gae_lambda_one_telescopes_proof
    (M : FiniteMDP S A) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (V : ℕ → ℝ) (r : ℕ → ℝ) (Rb : ℝ) (hV : ∀ t, |V t| ≤ Rb) (hr : ∀ t, |r t| ≤ Rb)
    (δ : ℕ → ℝ) (hδ : ∀ l, δ l = r l + M.γ * V (l + 1) - V l) :
    ∑' l : ℕ, M.γ ^ l * δ l = (∑' l : ℕ, M.γ ^ l * r l) - V 0 := by
  have hδb : ∀ l, |δ l| ≤ Rb + M.γ * Rb + Rb := by
    intro l
    rw [hδ l]
    have h1 : |r l + M.γ * V (l + 1) - V l| ≤ |r l + M.γ * V (l + 1)| + |V l| :=
      abs_sub _ _
    have h2 : |r l + M.γ * V (l + 1)| ≤ |r l| + |M.γ * V (l + 1)| := abs_add_le _ _
    have h3 : |M.γ * V (l + 1)| ≤ M.γ * Rb := by
      rw [abs_mul, abs_of_nonneg hγ₀]
      exact mul_le_mul_of_nonneg_left (hV (l + 1)) hγ₀
    have h4 := hr l
    have h5 := hV l
    linarith
  have hsδ : Summable (fun l => M.γ ^ l * δ l) :=
    summable_pow_mul_bounded M.γ hγ₀ hγ₁ δ _ hδb
  have hsr : Summable (fun l => M.γ ^ l * r l) :=
    summable_pow_mul_bounded M.γ hγ₀ hγ₁ r Rb hr
  have hLtend : Filter.Tendsto
      (fun n => ∑ l ∈ Finset.range n, M.γ ^ l * δ l) Filter.atTop
      (nhds (∑' l : ℕ, M.γ ^ l * δ l)) := hsδ.hasSum.tendsto_sum_nat
  have hRtend : Filter.Tendsto
      (fun n => ∑ l ∈ Finset.range n, M.γ ^ l * r l) Filter.atTop
      (nhds (∑' l : ℕ, M.γ ^ l * r l)) := hsr.hasSum.tendsto_sum_nat
  have hTend : Filter.Tendsto
      (fun n => (∑ l ∈ Finset.range n, M.γ ^ l * r l) + M.γ ^ n * V n - V 0)
      Filter.atTop (nhds ((∑' l : ℕ, M.γ ^ l * r l) + 0 - V 0)) :=
    (hRtend.add (tendsto_pow_mul_bounded M.γ hγ₀ hγ₁ V Rb hV)).sub_const (V 0)
  have hEq : (fun n => ∑ l ∈ Finset.range n, M.γ ^ l * δ l)
      = (fun n => (∑ l ∈ Finset.range n, M.γ ^ l * r l) + M.γ ^ n * V n - V 0) := by
    funext n; exact gae_partial_telescope M V r δ hδ n
  have := tendsto_nhds_unique hLtend (hEq ▸ hTend)
  simpa using this

end PolicyGradient.Proofs
