import PolicyGradient.Proofs.Ent4
open Finset
namespace PolicyGradient.Proofs
section P
variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

-- the split
example (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (hτ : 0 ≤ τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s₀ : S) :
    VsoftDisc M π τ s₀ = Vinf M π s₀ + τ * discEntropy M π s₀ := by
  unfold VsoftDisc Vinf discEntropy
  rw [← tsum_mul_left]
  rw [← Summable.tsum_add (summable_stepReward M π 1 zero_le_one hr hγ₀ hγ₁ s₀) sorry]
  refine tsum_congr fun t => ?_
  unfold softStepReward stepReward softRbar
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  sorry
end P
end PolicyGradient.Proofs
