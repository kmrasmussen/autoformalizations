/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import PolicyGradient.TRPO
import PolicyGradient.Proofs.G1
import PolicyGradient.Proofs.G1b
import PolicyGradient.Proofs.Conv7

/-!
# Proofs/TRPO.lean — discharging the frozen TRPO goals

Schulman et al., *Trust Region Policy Optimization*, arXiv:1502.05477.
-/

open Finset

namespace PolicyGradient
namespace Proofs

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-! ### Lemma 1 -/

/-- **TRPO Lemma 1** (`trpo_lemma1`). This is literally `Proofs.perfDiffInf`
unfolded through `pdInf` and `advGapInf`, both of which are definitional. -/
theorem trpo_lemma1_proof (M : FiniteMDP S A) (π π' : Policy S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s₀ : S) :
    Vinf M π' s₀ - Vinf M π s₀
      = ∑ s, dinf M π' s₀ s * ∑ a, (π' s) a * advInf M π s a :=
  perfDiffInf M π π' hr hγ₀ hγ₁ s₀

end Proofs
end PolicyGradient
