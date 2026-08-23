import PolicyGradient.Proofs.Ent7
open Finset
namespace PolicyGradient.Proofs
section Probe
variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]
-- What the pinned step size would need:
example (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) :
    (1 - M.γ) ^ 3 / (8 + τ * (4 + 8 * Real.log (Fintype.card A)))
      ≤ 1 / softBeta A τ M.γ := by
  sorry
end Probe
end PolicyGradient.Proofs
