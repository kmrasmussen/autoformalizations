/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import PolicyGradient.Proofs.Entropy
import PolicyGradient.Proofs.DgLip
import PolicyGradient.Proofs.G7b

/-!
# Ent2 — Mei et al. Lemma 14 (smoothness of the discounted entropy)

Companion to `Proofs/Entropy.lean`, which built `discEntropy` (Mei's `ℍ`, Eq. 16)
and the soft variational identity but explicitly left Lemma 14 unproved.

The route is the `G7b` ladder — finite-horizon value `W`, explicit derivative
`DW`, uniform Lipschitz bound on `DW`, uniform convergence, then
`norm_fderiv_le_of_lip'` — transplanted to the entropy rung. The one genuine
difference from `G7b` is flagged in `Proofs/Entropy.lean`: the per-rung reward
is **parameter-dependent** here (it is `H(π_θ(·|s))`), where `G7b`'s was the
constant `r`. §1 below is exactly the extra layer that difference forces.
-/

open Finset

namespace PolicyGradient
namespace Proofs

section Ent2

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-! ## 1. The parameter-dependent rung: the entropy of the tabular softmax

Everything in this section is the layer that `G7b` did not need. -/

/-- The entropy rung: the Shannon entropy of the tabular softmax policy at
state `s` and parameter `θ`. This is `G7b`'s `M.r s a`, except that it depends
on `θ`. -/
noncomputable def hEnt (s : S) (θ : E S A) : ℝ :=
  entropy (softmax (fun a' => θ (s, a')))

/-- `hEnt` in terms of the probability vector `p`: `H = ∑_b p_b · (-log p_b)`. -/
theorem hEnt_eq_sum (s : S) (θ : E S A) :
    hEnt (S := S) (A := A) s θ
      = ∑ b, p (S := S) (A := A) s b θ * (-Real.log (p (S := S) (A := A) s b θ)) := by
  unfold hEnt entropy p
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- **`0 ≤ hEnt ≤ log |A|`** — the sharp bound, from `Proofs.entropy_le_log_card`. -/
theorem hEnt_bounds (s : S) (θ : E S A) :
    0 ≤ hEnt (S := S) (A := A) s θ
      ∧ hEnt (S := S) (A := A) s θ ≤ Real.log (Fintype.card A) :=
  ⟨entropy_nonneg _ (fun a => Dist.le_one _ a), entropy_le_log_card _⟩

theorem hEnt_nonneg (s : S) (θ : E S A) : 0 ≤ hEnt (S := S) (A := A) s θ :=
  (hEnt_bounds (S := S) (A := A) s θ).1

theorem hEnt_le_log (s : S) (θ : E S A) :
    hEnt (S := S) (A := A) s θ ≤ Real.log (Fintype.card A) :=
  (hEnt_bounds (S := S) (A := A) s θ).2

theorem log_card_nonneg : (0:ℝ) ≤ Real.log (Fintype.card A) :=
  Real.log_nonneg (by exact_mod_cast Fintype.card_pos)

/-- The **entropy score**: the coefficient of `∂H/∂θ(s,b)`, namely
`-p_b · (-log p_b - H)`. Mei's `-(H(π)(−log π))` of Eq. (462). -/
noncomputable def entCoef (s : S) (θ : E S A) (b : A) : ℝ :=
  -(p (S := S) (A := A) s b θ
      * ((-Real.log (p (S := S) (A := A) s b θ)) - hEnt (S := S) (A := A) s θ))

/-- The derivative of `hEnt`. -/
noncomputable def dhEnt (s : S) (θ : E S A) : E S A →L[ℝ] ℝ :=
  ∑ b : A, (entCoef (S := S) (A := A) s θ b) • (pr (S := S) (A := A) (s, b))

end Ent2

end Proofs
end PolicyGradient
