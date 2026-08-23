/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import PolicyGradient.Proofs.G9c

/-!
# G9Cycle — breaking the Lemma 9 ↔ AKM 5.1 circular dependency

Work in progress; see the final docstring for the state of the argument.
-/

open Finset Filter Topology

namespace PolicyGradient
namespace Proofs

noncomputable section

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

section StaticGap

/-- **Mei's Eq. (304)–(309), as a purely static implication.**

Mei derive it inside Claim I, mid-induction, but it uses *nothing* about the
trajectory: membership in `R₂(s)` plus the optimal value gap `hgap` already
forces a `Δ*(s)/2` separation in `Q^π` itself.

```
Q^π(s,a*) − Q^π(s,a)
  = [Q^π(s,a*) − Q*(s,a*)] + [Q*(s,a*) − Q*(s,a)] + [Q*(s,a) − Q^π(s,a)]
  ≥ −Δ/2                   + Δ                    + 0
```
the last bracket by `Qinf_le_Qstar`. -/
theorem Q_sep_of_R2 (M : FiniteMDP S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (s : S) (astar : S → A) (Δ : ℝ)
    (hΔ : ∀ a, a ≠ astar s → Qstar M s (astar s) - Qstar M s a ≥ Δ)
    (hR2 : Qstar M s (astar s) - Δ / 2 ≤ Qinf M π s (astar s))
    (a : A) (ha : a ≠ astar s) :
    Δ / 2 ≤ Qinf M π s (astar s) - Qinf M π s a := by
  have h1 := hΔ a ha
  have h2 : Qinf M π s a ≤ Qstar M s a := Qinf_le_Qstar M hr hγ₀ hγ₁ π s a
  linarith

/-- The same, stated with `Δ` taken as the pointwise gap witness of `hgap`. -/
theorem Q_dominant_of_R2 (M : FiniteMDP S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (s : S) (astar : S → A) (Δ : ℝ) (hΔ0 : 0 ≤ Δ)
    (hΔ : ∀ a, a ≠ astar s → Qstar M s (astar s) - Qstar M s a ≥ Δ)
    (hR2 : Qstar M s (astar s) - Δ / 2 ≤ Qinf M π s (astar s)) :
    ∀ a, Qinf M π s a ≤ Qinf M π s (astar s) := by
  intro a
  by_cases ha : a = astar s
  · exact le_of_eq (by rw [ha])
  · have := Q_sep_of_R2 M hr hγ₀ hγ₁ π s astar Δ hΔ hR2 a ha
    linarith

end StaticGap

end

end Proofs
end PolicyGradient
