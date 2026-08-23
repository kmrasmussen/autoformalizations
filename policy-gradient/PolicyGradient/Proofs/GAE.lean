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
/-! ## eq. (16) — the exponentially-weighted average collapses

`kStepEst M δ (k+1) = ∑_{l ≤ k} γ^l δ l`, so

    (1−lam) ∑_k lam^k ∑_{l ≤ k} γ^l δ l
      = ∑_l γ^l δ l · (1−lam) ∑_{k ≥ l} lam^k
      = ∑_l γ^l δ l · lam^l
      = ∑_l (γ·lam)^l δ l.

The exchange is a `Summable.tsum_comm` over `ℕ × ℕ`, with absolute convergence
from the product domination `|lam^k · γ^l · δ l| ≤ lam^k · γ^l · R`. -/

/-- The double-indexed summand of eq. (16): the contribution of residual `δ l`
to the `k`-th weighted term. It is `0` unless `l ≤ k`, since `δ l` only occurs
in `Â^{(k+1)}` for `k ≥ l`. -/
private noncomputable def gaeTerm (γ lam : ℝ) (δ : ℕ → ℝ) (k l : ℕ) : ℝ :=
  if l ≤ k then lam ^ k * (γ ^ l * δ l) else 0

/-- `(1−lam)·∑_{k ≥ l} lam^k = lam^l`, in the form `∑_{k ≥ l} lam^k = lam^l/(1−lam)`.
The first `l` terms of the indicator series vanish, and the shifted tail is
`lam^l` times a plain geometric series. -/
theorem tsum_geometric_tail (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) (l : ℕ) :
    ∑' k : ℕ, (if l ≤ k then lam ^ k else 0) = lam ^ l * (1 - lam)⁻¹ := by
  have hs : Summable (fun k : ℕ => if l ≤ k then lam ^ k else 0) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one h0 h1) ?_
    intro k
    by_cases h : l ≤ k <;>
      simp [h, Real.norm_eq_abs, abs_of_nonneg h0, pow_nonneg h0 k]
  rw [(hs.sum_add_tsum_nat_add l).symm]
  have hz : ∑ i ∈ Finset.range l, (if l ≤ i then lam ^ i else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp [Nat.not_le.mpr hi]
  rw [hz, zero_add]
  have he : ∀ i : ℕ, (if l ≤ i + l then lam ^ (i + l) else 0) = lam ^ l * lam ^ i := by
    intro i; simp [pow_add, mul_comm]
  rw [tsum_congr he, tsum_mul_left, tsum_geometric_of_lt_one h0 h1]

/-- The `ℕ × ℕ` family is absolutely summable, dominated by the product
geometric series `lam^k · γ^l · R`. This is the hypothesis `tsum_comm` needs. -/
private theorem gaeTerm_summable (γ lam : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (h0 : 0 ≤ lam) (h1 : lam < 1)
    (δ : ℕ → ℝ) (R : ℝ) (hδ : ∀ l, |δ l| ≤ R) :
    Summable (Function.uncurry (gaeTerm γ lam δ)) := by
  have hR : 0 ≤ R := le_trans (abs_nonneg (δ 0)) (hδ 0)
  have hdom : Summable (fun p : ℕ × ℕ => lam ^ p.1 * (γ ^ p.2 * R)) :=
    Summable.mul_of_nonneg (summable_geometric_of_lt_one h0 h1)
      ((summable_geometric_of_lt_one hγ0 hγ1).mul_right R)
      (fun _ => pow_nonneg h0 _)
      (fun _ => mul_nonneg (pow_nonneg hγ0 _) hR)
  refine Summable.of_norm_bounded hdom (fun p => ?_)
  show ‖gaeTerm γ lam δ p.1 p.2‖ ≤ _
  unfold gaeTerm
  split
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 _), abs_mul,
        abs_of_nonneg (pow_nonneg hγ0 _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hδ _) (pow_nonneg hγ0 _)) (pow_nonneg h0 _)
  · simp only [norm_zero]
    exact mul_nonneg (pow_nonneg h0 _) (mul_nonneg (pow_nonneg hγ0 _) hR)

/-- **eq. (16).** The exponentially-weighted average of the `k`-step estimators
equals the discounted sum of TD residuals with discount `γ·lam`. -/
theorem gae_weighted_average_eq_residual_sum_proof
    (M : FiniteMDP S A) (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (δ : ℕ → ℝ) (R : ℝ) (hδ : ∀ l, |δ l| ≤ R) :
    (1 - lam) * ∑' k : ℕ, lam ^ k * kStepEst M δ (k + 1)
      = ∑' l : ℕ, (M.γ * lam) ^ l * δ l := by
  have hsum := gaeTerm_summable M.γ lam hγ₀ hγ₁ hlam₀ hlam₁ δ R hδ
  -- The `k`-th weighted term, as a `tsum` over `l` supported on `l ≤ k`.
  have hstep1 : ∀ k : ℕ, lam ^ k * kStepEst M δ (k + 1)
      = ∑' l : ℕ, gaeTerm M.γ lam δ k l := by
    intro k
    rw [tsum_eq_sum (s := Finset.range (k + 1)) (fun l hl => by
      rw [Finset.mem_range, Nat.lt_succ_iff, not_le] at hl
      simp [gaeTerm, Nat.not_le.mpr hl])]
    unfold kStepEst gaeTerm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hl
    simp [hl]
  rw [tsum_congr hstep1, ← hsum.tsum_comm]
  -- For a fixed `l`, sum the geometric tail over `k ≥ l`.
  have hstep2 : ∀ l : ℕ, ∑' k : ℕ, gaeTerm M.γ lam δ k l
      = (M.γ ^ l * δ l) * (lam ^ l * (1 - lam)⁻¹) := by
    intro l
    have he : ∀ k : ℕ, gaeTerm M.γ lam δ k l
        = (M.γ ^ l * δ l) * (if l ≤ k then lam ^ k else 0) := by
      intro k; unfold gaeTerm; split <;> ring
    rw [tsum_congr he, tsum_mul_left, tsum_geometric_tail lam hlam₀ hlam₁ l]
  rw [tsum_congr hstep2, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have hne : (1 : ℝ) - lam ≠ 0 := by linarith
  field_simp
  ring

/-! ## Type match

Each frozen statement restated verbatim with its own binders, inhabited by the
proof term above. A reshaped or weakened type fails to elaborate here. -/

section TypeMatch

example : ∀ (M : FiniteMDP S A) (π : Policy S A) (s : S) (a : A),
    tdResidual M (Vinf M π) s a = advInf M π s a :=
  fun M π s a => tdResidual_eq_adv_proof M π s a

example : ∀ (M : FiniteMDP S A) (V : S → ℝ) (s : S) (a : A) (δ : ℕ → ℝ),
    δ 0 = tdResidual M V s a →
    ∑' l : ℕ, (M.γ * 0) ^ l * δ l = tdResidual M V s a :=
  fun M V s a δ hδ => gae_lambda_zero_proof M V s a δ hδ

example : ∀ (M : FiniteMDP S A), 0 ≤ M.γ → M.γ < 1 →
    ∀ (V : ℕ → ℝ) (r : ℕ → ℝ) (Rb : ℝ),
    (∀ t, |V t| ≤ Rb) → (∀ t, |r t| ≤ Rb) →
    ∀ (δ : ℕ → ℝ), (∀ l, δ l = r l + M.γ * V (l + 1) - V l) →
    ∑' l : ℕ, M.γ ^ l * δ l = (∑' l : ℕ, M.γ ^ l * r l) - V 0 :=
  fun M hγ₀ hγ₁ V r Rb hV hr δ hδ =>
    gae_lambda_one_telescopes_proof M hγ₀ hγ₁ V r Rb hV hr δ hδ

example : ∀ (M : FiniteMDP S A) (lam : ℝ), 0 ≤ lam → lam < 1 →
    0 ≤ M.γ → M.γ < 1 →
    ∀ (δ : ℕ → ℝ) (R : ℝ), (∀ l, |δ l| ≤ R) →
    (1 - lam) * ∑' k : ℕ, lam ^ k * kStepEst M δ (k + 1)
      = ∑' l : ℕ, (M.γ * lam) ^ l * δ l :=
  fun M lam hlam₀ hlam₁ hγ₀ hγ₁ δ R hδ =>
    gae_weighted_average_eq_residual_sum_proof M lam hlam₀ hlam₁ hγ₀ hγ₁ δ R hδ

end TypeMatch

#print axioms tdResidual_eq_adv_proof
#print axioms gae_lambda_zero_proof
#print axioms gae_lambda_one_telescopes_proof
#print axioms gae_weighted_average_eq_residual_sum_proof
#print axioms gae_partial_telescope
#print axioms tendsto_pow_mul_bounded
#print axioms gaeTerm_summable
#print axioms summable_pow_mul_bounded
#print axioms tsum_geometric_tail

end PolicyGradient.Proofs
