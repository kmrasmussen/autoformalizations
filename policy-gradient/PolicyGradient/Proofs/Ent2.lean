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
`p_b · (-log p_b - H)`. This is Mei's `H(π_θ(·|s))(−log π_θ(·|s))` of Eqs. (435)
and (462), whose `ℓ^∞` norm he bounds by `1/e + log A`. -/
noncomputable def entCoef (s : S) (θ : E S A) (b : A) : ℝ :=
  p (S := S) (A := A) s b θ
    * ((-Real.log (p (S := S) (A := A) s b θ)) - hEnt (S := S) (A := A) s θ)

/-- The derivative of `hEnt`. -/
noncomputable def dhEnt (s : S) (θ : E S A) : E S A →L[ℝ] ℝ :=
  ∑ b : A, (entCoef (S := S) (A := A) s θ b) • (pr (S := S) (A := A) (s, b))


/-! ### The derivative of the entropy rung

`H = log(∑_b e^{θ_b}) − ∑_b p_b θ_b`. The first term differentiates to `∑_b p_b`,
the second, by the product rule, to `∑_b p_b + ∑_b p_b(θ_b − θ̄)`; the `∑ p_b`
cancel, leaving `−∑_b p_b(θ_b − θ̄)`. Since `θ_b − θ̄ = (−log p_b − H)` up to the
shift `log(den)` which cancels against `θ̄`, that coefficient is `entCoef`. -/

/-- The log-partition function `log ∑_b e^{θ(s,b)}`. -/
noncomputable def logDen (s : S) (θ : E S A) : ℝ := Real.log (den (S := S) (A := A) s θ)

/-- `∂ logDen / ∂θ(s,b) = p_b`. -/
theorem hasFDeriv_logDen (s : S) (θ : E S A) :
    HasFDerivAt (logDen (S := S) (A := A) s)
      (∑ b : A, (p (S := S) (A := A) s b θ) • (pr (S := S) (A := A) (s, b))) θ := by
  have hden := hasFDeriv_den (S := S) (A := A) s θ
  have hne : (∑ b, Real.exp (θ (s, b))) ≠ 0 := ne_of_gt (den_pos (S := S) (A := A) s θ)
  have hlog : HasFDerivAt (fun t : E S A => Real.log (∑ b, Real.exp (t (s, b))))
      ((∑ b, Real.exp (θ (s, b)))⁻¹ • (∑ b : A, Real.exp (θ (s, b)) • (pr (S := S) (A := A) (s, b)))) θ :=
    HasDerivAt.comp_hasFDerivAt (f := fun t : E S A => ∑ b, Real.exp (t (s, b)))
      θ (Real.hasDerivAt_log hne) hden
  have hfun : (logDen (S := S) (A := A) s)
      = fun t : E S A => Real.log (∑ b, Real.exp (t (s, b))) := rfl
  rw [hfun]
  refine hlog.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.smul_apply, _root_.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [p, softmax_apply]
  field_simp

/-- `-log p_b = logDen − θ(s,b)`: the softmax log is affine in the logits. -/
theorem neg_log_p (s : S) (b : A) (θ : E S A) :
    -Real.log (p (S := S) (A := A) s b θ) = logDen (S := S) (A := A) s θ - θ (s, b) := by
  have hd : (∑ a' : A, Real.exp (θ (s, a'))) ≠ 0 := ne_of_gt (den_pos (S := S) (A := A) s θ)
  rw [p, softmax_apply, logDen, den, Real.log_div (Real.exp_ne_zero _) hd, Real.log_exp]
  ring

/-- `hEnt = logDen − ∑_b p_b θ(s,b)` — the standard log-partition form. -/
theorem hEnt_eq_logDen_sub (s : S) (θ : E S A) :
    hEnt (S := S) (A := A) s θ
      = logDen (S := S) (A := A) s θ - ∑ b, p (S := S) (A := A) s b θ * θ (s, b) := by
  rw [hEnt_eq_sum]
  have : ∀ b : A, p (S := S) (A := A) s b θ * (-Real.log (p (S := S) (A := A) s b θ))
      = p (S := S) (A := A) s b θ * logDen (S := S) (A := A) s θ
        - p (S := S) (A := A) s b θ * θ (s, b) := by
    intro b; rw [neg_log_p]; ring
  rw [Finset.sum_congr rfl (fun b _ => this b), Finset.sum_sub_distrib, ← Finset.sum_mul,
    p_sum_eq_one, one_mul]

/-- `entCoef s θ b = -(p_b · (θ(s,b) − ∑_a p_a θ(s,a)))` — the `entCoef` shift
`logDen` cancels between `-log p_b` and `hEnt`. -/
theorem entCoef_eq (s : S) (θ : E S A) (b : A) :
    entCoef (S := S) (A := A) s θ b
      = -(p (S := S) (A := A) s b θ
          * (θ (s, b) - ∑ a, p (S := S) (A := A) s a θ * θ (s, a))) := by
  rw [entCoef, neg_log_p, hEnt_eq_logDen_sub]
  ring

/-- **`dhEnt` is the derivative of `hEnt`.** -/
theorem hasFDeriv_hEnt (s : S) (θ : E S A) :
    HasFDerivAt (hEnt (S := S) (A := A) s) (dhEnt (S := S) (A := A) s θ) θ := by
  -- The `θ`-weighted mean `∑_b p_b θ(s,b)`. Product rule: `p` varies (giving
  -- `dp`, contracted to `dg` by `sum_smul_dp_eq_dg`) and the logit varies
  -- (giving the projection `pr`).
  have hG : HasFDerivAt (fun t : E S A => ∑ b, p (S := S) (A := A) s b t * t (s, b))
      ((∑ b : A, (p (S := S) (A := A) s b θ) • (pr (S := S) (A := A) (s, b)))
        + dg (S := S) (A := A) s (fun a => θ (s, a)) θ) θ := by
    have key : (fun t : E S A => ∑ b, p (S := S) (A := A) s b t * t (s, b))
        = ∑ b : A, (fun t : E S A => p (S := S) (A := A) s b t * t (s, b)) := by
      funext t; simp [Finset.sum_apply]
    rw [key]
    have hpart : HasFDerivAt (∑ b : A, (fun t : E S A => p (S := S) (A := A) s b t * t (s, b)))
        (∑ b : A, ((p (S := S) (A := A) s b θ) • (pr (S := S) (A := A) (s, b))
          + (θ (s, b)) • dp (S := S) (A := A) s b θ)) θ := by
      rw [← key]
      have hs : HasFDerivAt (fun t : E S A => ∑ b, p (S := S) (A := A) s b t * t (s, b))
          (∑ b : A, ((p (S := S) (A := A) s b θ) • (pr (S := S) (A := A) (s, b))
            + (θ (s, b)) • dp (S := S) (A := A) s b θ)) θ := by
        rw [key]
        refine HasFDerivAt.sum (fun b _ => ?_)
        have h := (hasFDeriv_p (S := S) (A := A) s b θ).mul
          ((pr (S := S) (A := A) (s, b)).hasFDerivAt (x := θ))
        refine h.congr_fderiv ?_
        ext v
        simp only [add_apply, smul_apply, smul_eq_mul]
        show p (S := S) (A := A) s b θ * (pr (S := S) (A := A) (s, b)) v
            + (pr (S := S) (A := A) (s, b)) θ * (dp (S := S) (A := A) s b θ) v = _
        show _ = p (S := S) (A := A) s b θ * (pr (S := S) (A := A) (s, b)) v
            + θ (s, b) * (dp (S := S) (A := A) s b θ) v
        rfl
      exact hs
    refine hpart.congr_fderiv ?_
    rw [Finset.sum_add_distrib]
    congr 1
    have := sum_smul_dp_eq_dg (S := S) (A := A) s (fun a => θ (s, a)) θ
    simpa using this
  have hsub := (hasFDeriv_logDen (S := S) (A := A) s θ).sub hG
  have hfun : (hEnt (S := S) (A := A) s)
      = fun t : E S A => logDen (S := S) (A := A) s t
          - ∑ b, p (S := S) (A := A) s b t * t (s, b) :=
    funext fun t => hEnt_eq_logDen_sub (S := S) (A := A) s t
  rw [hfun]
  refine hsub.congr_fderiv ?_
  have hcancel : (∑ b : A, (p (S := S) (A := A) s b θ) • (pr (S := S) (A := A) (s, b)))
      - ((∑ b : A, (p (S := S) (A := A) s b θ) • (pr (S := S) (A := A) (s, b)))
        + dg (S := S) (A := A) s (fun a => θ (s, a)) θ)
      = -dg (S := S) (A := A) s (fun a => θ (s, a)) θ := by abel
  rw [hcancel, dhEnt, dg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [entCoef_eq]
  show -((p (S := S) (A := A) s b θ
      * (θ (s, b) - ∑ a, p (S := S) (A := A) s a θ * θ (s, a)))
      • (pr (S := S) (A := A) (s, b))) = _
  exact (neg_smul _ _).symm

end Ent2

end Proofs
end PolicyGradient
