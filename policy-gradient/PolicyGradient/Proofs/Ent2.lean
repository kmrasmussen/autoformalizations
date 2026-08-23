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


/-! ### Bounds on the entropy score

**VERBATIM, Mei et al., Eqs. (437)–(439)** (the `ℓ¹` bound):

> $\|H(\pi_{\theta_\alpha}(\cdot|s))\log\pi_{\theta_\alpha}(\cdot|s)\|_1
>  = \sum_a\big|\pi_{\theta_\alpha}(a|s)\cdot\log\pi_{\theta_\alpha}(a|s)
>    -\pi_{\theta_\alpha}(\cdot|s)^\top\log\pi_{\theta_\alpha}(\cdot|s)\big|$
> $\le\sum_a\big(\pi_{\theta_\alpha}(a|s)\cdot|\log\pi_{\theta_\alpha}(a|s)|
>    +\pi_{\theta_\alpha}(\cdot|s)^\top\log\pi_{\theta_\alpha}(\cdot|s)\big)$
> $=-2\cdot\sum_a\pi_{\theta_\alpha}(a|s)\cdot\log\pi_{\theta_\alpha}(a|s)
>    \le 2\cdot\log A.$

**VERBATIM, Eqs. (462)–(464)** (the `ℓ^∞` bound):

> $\|H(\pi_{\theta_\alpha}(\cdot|s))(-\log\pi_{\theta_\alpha}(\cdot|s))\|_\infty
>  =\max_a\big|\pi_{\theta_\alpha}(a|s)\cdot\big(-\log\pi_{\theta_\alpha}(a|s)
>    +\pi_{\theta_\alpha}(\cdot|s)^\top\log\pi_{\theta_\alpha}(\cdot|s)\big)\big|$
> $\le\max_a\big(-\pi_{\theta_\alpha}(a|s)\cdot\log\pi_{\theta_\alpha}(a|s)
>    -\pi_{\theta_\alpha}(\cdot|s)^\top\log\pi_{\theta_\alpha}(\cdot|s)\big)$
> $\le\frac1e+\log A$
> $\quad\big(\text{since }-x\cdot\log x\le\frac1e\text{ for all }x\in[0,1]\big).$

Both are proved below for `entCoef`, which is exactly Mei's
`H(π_θ(·|s))(−log π_θ(·|s))`. -/

/-- **`-x log x ≤ 1/e` on `(0,1]`** — Mei's parenthetical in Eq. (464).

From `log t ≤ t - 1` at `t = 1/(e·x)`: `-log x - 1 ≤ 1/(e x) - 1`. -/
theorem neg_mul_log_le_inv_e {x : ℝ} (hx : 0 < x) :
    -(x * Real.log x) ≤ (Real.exp 1)⁻¹ := by
  have hex : (0:ℝ) < Real.exp 1 := Real.exp_pos 1
  have ht : (0:ℝ) < 1 / (Real.exp 1 * x) := by positivity
  have h := Real.log_le_sub_one_of_pos ht
  rw [one_div, Real.log_inv, Real.log_mul (ne_of_gt hex) (ne_of_gt hx), Real.log_exp] at h
  -- `-(1 + log x) ≤ 1/(e x) - 1`, i.e. `-log x ≤ 1/(e x)`
  have hlog : -Real.log x ≤ 1 / (Real.exp 1 * x) := by rw [one_div]; linarith
  have := mul_le_mul_of_nonneg_left hlog (le_of_lt hx)
  calc -(x * Real.log x) = x * (-Real.log x) := by ring
    _ ≤ x * (1 / (Real.exp 1 * x)) := this
    _ = (Real.exp 1)⁻¹ := by field_simp

/-- `0 ≤ p_b · (-log p_b) ≤ 1/e` — each entropy summand is small. -/
theorem p_neg_log_bounds (s : S) (b : A) (θ : E S A) :
    0 ≤ p (S := S) (A := A) s b θ * (-Real.log (p (S := S) (A := A) s b θ))
      ∧ p (S := S) (A := A) s b θ * (-Real.log (p (S := S) (A := A) s b θ))
        ≤ (Real.exp 1)⁻¹ := by
  have hpos : 0 < p (S := S) (A := A) s b θ := softmax_pos _ b
  have hle : p (S := S) (A := A) s b θ ≤ 1 := p_le_one (S := S) (A := A) s b θ
  refine ⟨mul_nonneg (le_of_lt hpos) ?_, ?_⟩
  · have : Real.log (p (S := S) (A := A) s b θ) ≤ 0 := Real.log_nonpos (le_of_lt hpos) hle
    linarith
  · have := neg_mul_log_le_inv_e (x := p (S := S) (A := A) s b θ) hpos
    linarith

/-- **The `ℓ^∞` bound, Mei Eq. (464): `|entCoef| ≤ 1/e + log A`.** -/
theorem abs_entCoef_le (s : S) (θ : E S A) (b : A) :
    |entCoef (S := S) (A := A) s θ b| ≤ (Real.exp 1)⁻¹ + Real.log (Fintype.card A) := by
  rw [entCoef]
  have hpos : 0 < p (S := S) (A := A) s b θ := softmax_pos _ b
  have hb := p_neg_log_bounds (S := S) (A := A) s b θ
  have hHn := hEnt_nonneg (S := S) (A := A) s θ
  have hHl := hEnt_le_log (S := S) (A := A) s θ
  have hple := p_le_one (S := S) (A := A) s b θ
  rw [mul_sub]
  have hlo : -((Real.exp 1)⁻¹ + Real.log (Fintype.card A))
      ≤ p (S := S) (A := A) s b θ * (-Real.log (p (S := S) (A := A) s b θ))
        - p (S := S) (A := A) s b θ * hEnt (S := S) (A := A) s θ := by
    have h1 : p (S := S) (A := A) s b θ * hEnt (S := S) (A := A) s θ
        ≤ 1 * Real.log (Fintype.card A) :=
      mul_le_mul hple hHl hHn zero_le_one
    have he : (0:ℝ) ≤ (Real.exp 1)⁻¹ := by positivity
    linarith [hb.1]
  have hhi : p (S := S) (A := A) s b θ * (-Real.log (p (S := S) (A := A) s b θ))
        - p (S := S) (A := A) s b θ * hEnt (S := S) (A := A) s θ
      ≤ (Real.exp 1)⁻¹ + Real.log (Fintype.card A) := by
    have h2 : 0 ≤ p (S := S) (A := A) s b θ * hEnt (S := S) (A := A) s θ :=
      mul_nonneg (le_of_lt hpos) hHn
    have hL : (0:ℝ) ≤ Real.log (Fintype.card A) := log_card_nonneg (A := A)
    linarith [hb.2]
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- **The `ℓ¹` bound, Mei Eq. (439): `∑_b |entCoef| ≤ 2 log A`.**

Exactly Mei's chain: the triangle inequality splits `|p_b(-log p_b) - p_b·H|`
into `p_b(-log p_b) + p_b·H` (both summands are already nonnegative, so the
absolute values are free), and both sums are `H ≤ log A`. -/
theorem sum_abs_entCoef_le (s : S) (θ : E S A) :
    ∑ b, |entCoef (S := S) (A := A) s θ b| ≤ 2 * Real.log (Fintype.card A) := by
  have hHn := hEnt_nonneg (S := S) (A := A) s θ
  have hHl := hEnt_le_log (S := S) (A := A) s θ
  have hterm : ∀ b : A, |entCoef (S := S) (A := A) s θ b|
      ≤ p (S := S) (A := A) s b θ * (-Real.log (p (S := S) (A := A) s b θ))
        + p (S := S) (A := A) s b θ * hEnt (S := S) (A := A) s θ := by
    intro b
    have hb := p_neg_log_bounds (S := S) (A := A) s b θ
    have hpn : 0 ≤ p (S := S) (A := A) s b θ := p_nonneg (S := S) (A := A) s b θ
    rw [entCoef, mul_sub]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg hb.1]
    · rw [abs_of_nonneg (mul_nonneg hpn hHn)]
  calc ∑ b, |entCoef (S := S) (A := A) s θ b|
      ≤ ∑ b, (p (S := S) (A := A) s b θ * (-Real.log (p (S := S) (A := A) s b θ))
          + p (S := S) (A := A) s b θ * hEnt (S := S) (A := A) s θ) :=
        Finset.sum_le_sum fun b _ => hterm b
    _ = hEnt (S := S) (A := A) s θ + hEnt (S := S) (A := A) s θ := by
        rw [Finset.sum_add_distrib, ← hEnt_eq_sum, ← Finset.sum_mul, p_sum_eq_one, one_mul]
    _ ≤ 2 * Real.log (Fintype.card A) := by linarith

/-- **`‖dhEnt‖ ≤ 2 log A`** — Mei's Eq. (442), the first-derivative bound. -/
theorem norm_dhEnt_le (s : S) (θ : E S A) :
    ‖dhEnt (S := S) (A := A) s θ‖ ≤ 2 * Real.log (Fintype.card A) :=
  (norm_comb_le s (entCoef (S := S) (A := A) s θ)).trans
    (sum_abs_entCoef_le (S := S) (A := A) s θ)

/-! ### The Lipschitz bound on `dhEnt` (Mei Eqs. (446)–(469))

**VERBATIM, Mei et al., Eq. (469)**, the conclusion of his Hessian estimate:

> $y^{\top}T(s,\theta_{\alpha})y\le 3\cdot(1+\log A)\cdot\|y\|_{2}^{2}.$

where `T(s,θ_α) = ∂²h_{θ_α}(s)/∂θ_α(s,·)²` (his Eq. (446)).

The route here differs from Mei's and is flagged as such: rather than
constructing the Hessian `T` and bounding its quadratic form, the gradient map
`θ ↦ dhEnt s θ` is shown to be globally Lipschitz *directly*, exactly as `G7b`
does for the unregularized value. The coefficient is

  `entCoef s θ b = p_b · (−log p_b − H) = −p_b · (θ_b − θ̄)`

(`entCoef_eq`), and the difference of two such coefficient vectors splits, in
`ℓ²`, as

  `Δc_b = −(p¹_b − p²_b)·(−log p¹_b − H¹) − p²_b·Δ(−log p_b − H)`

where the second factor of the *second* term telescopes to
`Δθ_b − Δθ̄` because `−log p_b − H = θ̄ − θ_b`. Both pieces are then bounded by
the `ℓ^∞` bound `abs_entCoef_le` and `l2_p_sub_le` / `l2_p_le_one`. -/

/-- The pointwise factor `−log p_b − H = θ̄ − θ_b`, isolated because it is the
part whose *difference* is controlled without any bound on the logits. -/
noncomputable def entFac (s : S) (θ : E S A) (b : A) : ℝ :=
  (-Real.log (p (S := S) (A := A) s b θ)) - hEnt (S := S) (A := A) s θ

theorem entCoef_eq_mul (s : S) (θ : E S A) (b : A) :
    entCoef (S := S) (A := A) s θ b
      = p (S := S) (A := A) s b θ * entFac (S := S) (A := A) s θ b := rfl

/-- `entFac s θ b = θ̄ − θ(s,b)`: the log-partition shift cancels. -/
theorem entFac_eq (s : S) (θ : E S A) (b : A) :
    entFac (S := S) (A := A) s θ b
      = (∑ a, p (S := S) (A := A) s a θ * θ (s, a)) - θ (s, b) := by
  rw [entFac, neg_log_p, hEnt_eq_logDen_sub]; ring

/-- **The difference of two `entFac`s is controlled by `‖Δθ‖`** — the point at
which the unboundedness of the logits cancels. `Δ entFac_b = Δθ̄ − Δθ_b`, and
`Δθ̄` is the difference of two `g`s, but with *different weights*; splitting it
as `g(q₁,θ₁) − g(q₁,θ₂)` plus `g(q₁,θ₂) − g(q₂,θ₂)` reintroduces the unbounded
`q₁`. Instead `θ̄(θ) = logDen(θ) − hEnt(θ)`, and both of those are Lipschitz
with explicit constants (`1` and `2 log A` respectively), which is the estimate
proved here. -/
theorem entFac_sub_bound (s : S) (θ₁ θ₂ : E S A) (b : A) :
    |entFac (S := S) (A := A) s θ₁ b - entFac (S := S) (A := A) s θ₂ b|
      ≤ |logDen (S := S) (A := A) s θ₁ - logDen (S := S) (A := A) s θ₂|
        + |hEnt (S := S) (A := A) s θ₁ - hEnt (S := S) (A := A) s θ₂|
        + |θ₁ (s, b) - θ₂ (s, b)| := by
  have hrw : ∀ θ : E S A, entFac (S := S) (A := A) s θ b
      = (logDen (S := S) (A := A) s θ - hEnt (S := S) (A := A) s θ) - θ (s, b) := by
    intro θ
    rw [entFac_eq]
    have := hEnt_eq_logDen_sub (S := S) (A := A) s θ
    linarith
  rw [hrw θ₁, hrw θ₂]
  have hsp : ((logDen (S := S) (A := A) s θ₁ - hEnt (S := S) (A := A) s θ₁) - θ₁ (s, b))
      - ((logDen (S := S) (A := A) s θ₂ - hEnt (S := S) (A := A) s θ₂) - θ₂ (s, b))
      = (logDen (S := S) (A := A) s θ₁ - logDen (S := S) (A := A) s θ₂)
        - (hEnt (S := S) (A := A) s θ₁ - hEnt (S := S) (A := A) s θ₂)
        - (θ₁ (s, b) - θ₂ (s, b)) := by ring
  rw [hsp]
  calc |(logDen (S := S) (A := A) s θ₁ - logDen (S := S) (A := A) s θ₂)
          - (hEnt (S := S) (A := A) s θ₁ - hEnt (S := S) (A := A) s θ₂)
          - (θ₁ (s, b) - θ₂ (s, b))|
      ≤ |(logDen (S := S) (A := A) s θ₁ - logDen (S := S) (A := A) s θ₂)
          - (hEnt (S := S) (A := A) s θ₁ - hEnt (S := S) (A := A) s θ₂)|
        + |θ₁ (s, b) - θ₂ (s, b)| := abs_sub _ _
    _ ≤ (|logDen (S := S) (A := A) s θ₁ - logDen (S := S) (A := A) s θ₂|
          + |hEnt (S := S) (A := A) s θ₁ - hEnt (S := S) (A := A) s θ₂|)
        + |θ₁ (s, b) - θ₂ (s, b)| := by
        have h := abs_sub (logDen (S := S) (A := A) s θ₁ - logDen (S := S) (A := A) s θ₂)
          (hEnt (S := S) (A := A) s θ₁ - hEnt (S := S) (A := A) s θ₂)
        linarith [abs_nonneg (θ₁ (s, b) - θ₂ (s, b))]

/-- **`logDen` is `1`-Lipschitz** — its gradient is the probability vector,
whose `ℓ²` norm is at most `1` (`l2_p_le_one`). -/
theorem logDen_lipschitz (s : S) (θ₁ θ₂ : E S A) :
    |logDen (S := S) (A := A) s θ₁ - logDen (S := S) (A := A) s θ₂| ≤ ‖θ₁ - θ₂‖ := by
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := logDen (S := S) (A := A) s) (s := (Set.univ : Set (E S A))) (C := 1)
    (fun x _ => (hasFDeriv_logDen (S := S) (A := A) s x).differentiableAt)
    (fun x _ => by
      rw [(hasFDeriv_logDen (S := S) (A := A) s x).fderiv]
      exact (norm_comb_le_l2 s (fun b => p (S := S) (A := A) s b x)).trans
        (l2_p_le_one (S := S) (A := A) s x))
    convex_univ (Set.mem_univ θ₂) (Set.mem_univ θ₁)
  simpa [Real.norm_eq_abs] using hmvt

/-- **`hEnt` is `2 log A`-Lipschitz** — Mei's Eq. (442). -/
theorem hEnt_lipschitz (s : S) (θ₁ θ₂ : E S A) :
    |hEnt (S := S) (A := A) s θ₁ - hEnt (S := S) (A := A) s θ₂|
      ≤ 2 * Real.log (Fintype.card A) * ‖θ₁ - θ₂‖ := by
  have hL : (0:ℝ) ≤ 2 * Real.log (Fintype.card A) := by
    have := log_card_nonneg (A := A); linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := hEnt (S := S) (A := A) s) (s := (Set.univ : Set (E S A)))
    (C := 2 * Real.log (Fintype.card A))
    (fun x _ => (hasFDeriv_hEnt (S := S) (A := A) s x).differentiableAt)
    (fun x _ => by
      rw [(hasFDeriv_hEnt (S := S) (A := A) s x).fderiv]
      exact norm_dhEnt_le (S := S) (A := A) s x)
    convex_univ (Set.mem_univ θ₂) (Set.mem_univ θ₁)
  simpa [Real.norm_eq_abs] using hmvt

/-! ### The Hessian of the entropy rung

**VERBATIM, Mei et al., Eqs. (449)–(454)** (the entries of `T(s,θ_α)`):

> $T_{i,j}=\dfrac{d\{\pi_{\theta_\alpha}(i|s)\cdot(-\log\pi_{\theta_\alpha}(i|s)
>   -h_{\theta_\alpha}(s))\}}{d\theta_\alpha(s,j)}$
> $=\big(\delta_{ij}\pi_{\theta_\alpha}(j|s)-\pi_{\theta_\alpha}(i|s)
>   \pi_{\theta_\alpha}(j|s)\big)\cdot\big(-\log\pi_{\theta_\alpha}(i|s)
>   -h_{\theta_\alpha}(s)\big)$
> $\quad+\pi_{\theta_\alpha}(i|s)\cdot\Big(-\frac{1}{\pi_{\theta_\alpha}(i|s)}
>   \cdot\big(\delta_{ij}\pi_{\theta_\alpha}(j|s)-\pi_{\theta_\alpha}(i|s)
>   \pi_{\theta_\alpha}(j|s)\big)-\pi_{\theta_\alpha}(j|s)\cdot
>   \big(-\log\pi_{\theta_\alpha}(j|s)-h_{\theta_\alpha}(s)\big)\Big)$
> $=\delta_{ij}\pi_{\theta_\alpha}(j|s)\cdot\big(-\log\pi_{\theta_\alpha}(i|s)
>   -h_{\theta_\alpha}(s)-1\big)-\pi_{\theta_\alpha}(i|s)\pi_{\theta_\alpha}(j|s)
>   \cdot\big(-\log\pi_{\theta_\alpha}(i|s)-h_{\theta_\alpha}(s)-1\big)$
> $\quad-\pi_{\theta_\alpha}(i|s)\pi_{\theta_\alpha}(j|s)\cdot
>   \big(-\log\pi_{\theta_\alpha}(j|s)-h_{\theta_\alpha}(s)\big).$

In the notation here (`entFac b = −log p_b − h`, `entCoef b = p_b · entFac b`)
this reads

  `T i j = δ_ij p_j (f_i − 1) − p_i p_j (f_i − 1) − p_i p_j f_j`,

which is `entHess` below.

**Departure from the paper, and why.** Mei bounds the quadratic form
`y^⊤ T y ≤ 3(1+log A)‖y‖²` (Eq. 469) and feeds it through a resolvent identity
(his Eqs. 430, 476). This file instead keeps `G7b`'s architecture: `entHess` is
used only to prove the *gradient map* `θ ↦ dhEnt s θ` globally Lipschitz, which
is what the finite-horizon ladder of §3 consumes. The constant obtained here is
`2 + 1/e + 5 log A`, weaker than Mei's `3(1+log A)` but proved rather than
asserted; §3 records exactly where the two differ. -/

/-- **Mei's Hessian `T(s,θ)` of the entropy rung**, Eq. (454), in the
`entFac`/`entCoef` notation. -/
noncomputable def entHess (s : S) (θ : E S A) (i j : A) : ℝ :=
  (if i = j then (1:ℝ) else 0) * p (S := S) (A := A) s j θ
      * (entFac (S := S) (A := A) s θ i - 1)
    - p (S := S) (A := A) s i θ * p (S := S) (A := A) s j θ
      * (entFac (S := S) (A := A) s θ i - 1)
    - p (S := S) (A := A) s i θ * p (S := S) (A := A) s j θ
      * entFac (S := S) (A := A) s θ j

/-- The `i`-th row of the Hessian, as a linear functional on the parameter. -/
noncomputable def dEntCoef (s : S) (θ : E S A) (i : A) : E S A →L[ℝ] ℝ :=
  ∑ j : A, (entHess (S := S) (A := A) s θ i j) • (pr (S := S) (A := A) (s, j))

/-- **`dEntCoef` is the derivative of `entCoef`.**

`entCoef i = p_i · (θ̄ − θ_i)`, so the product rule gives
`dp_i · (θ̄ − θ_i) + p_i · (dθ̄ − pr_i)`, with
`dθ̄ = ∑_j p_j pr_j + dg` and `dg`'s `j`-th coefficient `p_j(θ_j − θ̄) = −entCoef j`.
Collecting the coefficient of `pr (s,j)` and using `δ_ij p_i = δ_ij p_j`
reproduces `entHess` entry for entry. -/
theorem hasFDeriv_entCoef (s : S) (θ : E S A) (i : A) :
    HasFDerivAt (fun t : E S A => entCoef (S := S) (A := A) s t i)
      (dEntCoef (S := S) (A := A) s θ i) θ := by
  have hfun : (fun t : E S A => entCoef (S := S) (A := A) s t i)
      = fun t : E S A => p (S := S) (A := A) s i t
          * ((∑ a, p (S := S) (A := A) s a t * t (s, a)) - t (s, i)) := by
    funext t
    rw [entCoef_eq_mul, entFac_eq]
  rw [hfun]
  have hbar : HasFDerivAt (fun t : E S A => ∑ b, p (S := S) (A := A) s b t * t (s, b))
      ((∑ b : A, (p (S := S) (A := A) s b θ) • (pr (S := S) (A := A) (s, b)))
        + dg (S := S) (A := A) s (fun a => θ (s, a)) θ) θ := by
    have key : (fun t : E S A => ∑ b, p (S := S) (A := A) s b t * t (s, b))
        = ∑ b : A, (fun t : E S A => p (S := S) (A := A) s b t * t (s, b)) := by
      funext t; simp [Finset.sum_apply]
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
    refine hs.congr_fderiv ?_
    rw [Finset.sum_add_distrib]
    congr 1
    have := sum_smul_dp_eq_dg (S := S) (A := A) s (fun a => θ (s, a)) θ
    simpa using this
  have hinner := hbar.sub ((pr (S := S) (A := A) (s, i)).hasFDerivAt (x := θ))
  have hprod := (hasFDeriv_p (S := S) (A := A) s i θ).mul hinner
  refine hprod.congr_fderiv ?_
  ext v
  set P : A → ℝ := fun b => p (S := S) (A := A) s b θ with hPdef
  set w : A → ℝ := fun j => (pr (S := S) (A := A) (s, j)) v with hwdef
  set Fbar : ℝ := ∑ a, P a * θ (s, a) with hFbar
  -- The right-hand side of the product rule, evaluated at `v`.
  have hRHS : P i * (((∑ b : A, (P b) • (pr (S := S) (A := A) (s, b))) v
            + (dg (S := S) (A := A) s (fun a => θ (s, a)) θ) v)
            - (pr (S := S) (A := A) (s, i)) v)
        + ((∑ x, P x * θ (s, x)) - (pr (S := S) (A := A) (s, i)) θ)
          * (dp (S := S) (A := A) s i θ) v
      = ∑ j : A, (((if i = j then (1:ℝ) else 0) * P j - P i * P j) * (Fbar - θ (s, i))
          + P i * P j + P i * (P j * (θ (s, j) - Fbar))
          - P i * (if i = j then (1:ℝ) else 0)) * w j := by
    have hdp : (dp (S := S) (A := A) s i θ) v
        = ∑ j : A, (P i * ((if i = j then (1:ℝ) else 0) - P j)) * w j := by
      simp only [dp, softmaxScore, _root_.sum_apply, smul_apply, smul_eq_mul]
      rfl
    have hdg : (dg (S := S) (A := A) s (fun a => θ (s, a)) θ) v
        = ∑ j : A, (P j * (θ (s, j) - Fbar)) * w j := by
      simp only [dg, _root_.sum_apply, smul_apply, smul_eq_mul]
      rfl
    have hproj : ((∑ b : A, (P b) • (pr (S := S) (A := A) (s, b))) v) = ∑ j : A, P j * w j := by
      simp only [_root_.sum_apply, smul_apply, smul_eq_mul]
      rfl
    have hwi : w i = ∑ j : A, ((if i = j then (1:ℝ) else 0)) * w j := by
      rw [Finset.sum_congr rfl (fun j _ => by
        by_cases h : i = j <;> simp [h] :
        ∀ j ∈ (univ : Finset A), ((if i = j then (1:ℝ) else 0)) * w j
          = if i = j then w j else 0)]
      simp
    have hprθ : (pr (S := S) (A := A) (s, i)) θ = θ (s, i) := rfl
    have hFb : (∑ x, P x * θ (s, x)) = Fbar := hFbar.symm
    rw [hdp, hdg, hproj, hprθ, hFb]
    rw [show (pr (S := S) (A := A) (s, i)) v = ∑ j : A, ((if i = j then (1:ℝ) else 0)) * w j
      from hwi]
    -- everything is now a single sum over `j`; combine with `Finset.sum` lemmas
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst h; simp only [if_pos rfl]; ring
    · simp only [if_neg h]; ring
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.coe_sub',
    Pi.sub_apply]
  rw [hRHS]
  simp only [dEntCoef, entHess, _root_.sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hFi : entFac (S := S) (A := A) s θ i = Fbar - θ (s, i) := entFac_eq (S := S) (A := A) s θ i
  have hFj : entFac (S := S) (A := A) s θ j = Fbar - θ (s, j) := entFac_eq (S := S) (A := A) s θ j
  rw [hFi, hFj]
  rw [hPdef, hwdef]
  by_cases h : i = j
  · subst h
    simp only [if_pos rfl]
    ring
  · simp only [if_neg h]
    ring

/-! ### The Lipschitz constant of the entropy gradient map

**VERBATIM, Mei et al., Eq. (469)** (his bound on the Hessian quadratic form):

> $y^{\top}T(s,\theta_{\alpha})y\le 3\cdot(1+\log A)\cdot\|y\|_{2}^{2}.$

**Departure.** Mei bounds the quadratic form `y^⊤Ty` and would need `T`'s
symmetry plus spectral theory to convert that into an operator-norm bound. The
route here bounds `‖T v‖₂` directly, which needs no spectral theory: the row
identity

  `(T v)_i = (c_i − p_i)·v_i − (c_i − p_i)·Y_v − p_i·Z_v`,
  `Y_v := ∑_j p_j v_j`,  `Z_v := ∑_j c_j v_j`

follows from `entHess` by `∑_j`-ing, and the three pieces are bounded in `ℓ²`
by `(K+1)‖v‖₂`, `(‖c‖₂+‖p‖₂)|Y_v| ≤ (2 log A + 1)‖v‖₂` and `‖p‖₂|Z_v| ≤
2 log A‖v‖₂`, where `K = 1/e + log A` (`abs_entCoef_le`) and
`‖c‖₁ ≤ 2 log A` (`sum_abs_entCoef_le`). The resulting constant
`2 + 1/e + 5 log A` (`entL`) is weaker than Mei's `3(1+log A)`; the difference
is carried honestly through the rest of the file. -/

/-- `K := 1/e + log A`, the `ℓ^∞` bound on `entCoef` (`abs_entCoef_le`). -/
noncomputable def entK (A : Type*) [Fintype A] : ℝ :=
  (Real.exp 1)⁻¹ + Real.log (Fintype.card A)

theorem entK_nonneg : (0:ℝ) ≤ entK (A := A) := by
  have h := log_card_nonneg (A := A)
  unfold entK
  positivity

/-- The Lipschitz constant proved here, `2 + 1/e + 5 log A`. -/
noncomputable def entL (A : Type*) [Fintype A] : ℝ :=
  2 + (Real.exp 1)⁻¹ + 5 * Real.log (Fintype.card A)

theorem entL_nonneg : (0:ℝ) ≤ entL (A := A) := by
  have h := log_card_nonneg (A := A)
  unfold entL
  positivity

/-- **The row identity for the Hessian**: `∑_j T_ij w_j` in the `Y`/`Z` form. -/
theorem sum_entHess_mul (s : S) (θ : E S A) (i : A) (w : A → ℝ) :
    ∑ j, entHess (S := S) (A := A) s θ i j * w j
      = (entCoef (S := S) (A := A) s θ i - p (S := S) (A := A) s i θ) * w i
        - (entCoef (S := S) (A := A) s θ i - p (S := S) (A := A) s i θ)
          * (∑ j, p (S := S) (A := A) s j θ * w j)
        - p (S := S) (A := A) s i θ
          * (∑ j, entCoef (S := S) (A := A) s θ j * w j) := by
  have hexp : ∀ j : A, entHess (S := S) (A := A) s θ i j * w j
      = (if i = j then (1:ℝ) else 0)
          * ((entCoef (S := S) (A := A) s θ i - p (S := S) (A := A) s i θ) * w j)
        - (entCoef (S := S) (A := A) s θ i - p (S := S) (A := A) s i θ)
            * (p (S := S) (A := A) s j θ * w j)
        - p (S := S) (A := A) s i θ * (entCoef (S := S) (A := A) s θ j * w j) := by
    intro j
    have hci : entCoef (S := S) (A := A) s θ i
        = p (S := S) (A := A) s i θ * entFac (S := S) (A := A) s θ i := rfl
    have hcj : entCoef (S := S) (A := A) s θ j
        = p (S := S) (A := A) s j θ * entFac (S := S) (A := A) s θ j := rfl
    have hpi : p (S := S) (A := A) s i θ ≠ 0 := ne_of_gt (softmax_pos _ i)
    rw [entHess, hci, hcj]
    by_cases h : i = j
    · subst h; simp; ring
    · simp only [if_neg h]; ring
  rw [Finset.sum_congr rfl (fun j _ => hexp j)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ j, (if i = j then (1:ℝ) else 0)
        * ((entCoef (S := S) (A := A) s θ i - p (S := S) (A := A) s i θ) * w j)
      = (entCoef (S := S) (A := A) s θ i - p (S := S) (A := A) s i θ) * w i := by
    rw [Finset.sum_congr rfl (fun j _ => by
      by_cases h : i = j <;> simp [h] :
      ∀ j ∈ (univ : Finset A), (if i = j then (1:ℝ) else 0)
          * ((entCoef (S := S) (A := A) s θ i - p (S := S) (A := A) s i θ) * w j)
        = if i = j then (entCoef (S := S) (A := A) s θ i
            - p (S := S) (A := A) s i θ) * w j else 0)]
    simp
  have h2 : ∑ j, (entCoef (S := S) (A := A) s θ i - p (S := S) (A := A) s i θ)
          * (p (S := S) (A := A) s j θ * w j)
      = (entCoef (S := S) (A := A) s θ i - p (S := S) (A := A) s i θ)
        * (∑ j, p (S := S) (A := A) s j θ * w j) := by
    rw [Finset.mul_sum]
  have h3 : ∑ j, p (S := S) (A := A) s i θ * (entCoef (S := S) (A := A) s θ j * w j)
      = p (S := S) (A := A) s i θ * (∑ j, entCoef (S := S) (A := A) s θ j * w j) := by
    rw [Finset.mul_sum]
  rw [h1, h2, h3]

/-- Minkowski for three `ℓ²` vectors indexed by `A`. -/
theorem sqrt_sum_sq_add3 (u v w : A → ℝ) :
    Real.sqrt (∑ b, (u b + v b + w b) ^ 2)
      ≤ Real.sqrt (∑ b, (u b) ^ 2) + Real.sqrt (∑ b, (v b) ^ 2)
        + Real.sqrt (∑ b, (w b) ^ 2) := by
  have h2 : ∀ x y : A → ℝ, Real.sqrt (∑ b, (x b + y b) ^ 2)
      ≤ Real.sqrt (∑ b, (x b) ^ 2) + Real.sqrt (∑ b, (y b) ^ 2) := by
    intro x y
    have := norm_add_le ((EuclideanSpace.equiv A ℝ).symm x) ((EuclideanSpace.equiv A ℝ).symm y)
    simpa [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] using this
  calc Real.sqrt (∑ b, (u b + v b + w b) ^ 2)
      ≤ Real.sqrt (∑ b, (u b + v b) ^ 2) + Real.sqrt (∑ b, (w b) ^ 2) := h2 _ _
    _ ≤ (Real.sqrt (∑ b, (u b) ^ 2) + Real.sqrt (∑ b, (v b) ^ 2))
          + Real.sqrt (∑ b, (w b) ^ 2) := by linarith [h2 u v]

/-- `‖c‖₂ ≤ ‖c‖₁ ≤ 2 log A` for the entropy coefficient vector. -/
theorem l2_entCoef_le (s : S) (θ : E S A) :
    Real.sqrt (∑ b, (entCoef (S := S) (A := A) s θ b) ^ 2)
      ≤ 2 * Real.log (Fintype.card A) := by
  have hl1 := sum_abs_entCoef_le (S := S) (A := A) s θ
  have hsq : ∑ b, (entCoef (S := S) (A := A) s θ b) ^ 2
      ≤ (∑ b, |entCoef (S := S) (A := A) s θ b|) ^ 2 := by
    have hnn : ∀ b : A, (0:ℝ) ≤ |entCoef (S := S) (A := A) s θ b| := fun b => abs_nonneg _
    calc ∑ b, (entCoef (S := S) (A := A) s θ b) ^ 2
        = ∑ b, |entCoef (S := S) (A := A) s θ b| ^ 2 :=
          Finset.sum_congr rfl fun b _ => (sq_abs _).symm
      _ ≤ (∑ b, |entCoef (S := S) (A := A) s θ b|) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg (fun b _ => hnn b)
  have hL : (0:ℝ) ≤ 2 * Real.log (Fintype.card A) := by
    have := log_card_nonneg (A := A); linarith
  calc Real.sqrt (∑ b, (entCoef (S := S) (A := A) s θ b) ^ 2)
      ≤ Real.sqrt ((∑ b, |entCoef (S := S) (A := A) s θ b|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ∑ b, |entCoef (S := S) (A := A) s θ b| :=
        Real.sqrt_sq (Finset.sum_nonneg fun b _ => abs_nonneg _)
    _ ≤ 2 * Real.log (Fintype.card A) := hl1

/-- **The `ℓ²` operator bound on the entropy Hessian**: `‖T w‖₂ ≤ entL · ‖w‖₂`.

Row identity `sum_entHess_mul` splits `T w` into the three pieces
`(c−p)⊙w`, `−(c−p)·Y_w` and `−p·Z_w`, bounded by `(K+1)‖w‖₂`,
`(2 log A + 1)‖w‖₂` and `2 log A ‖w‖₂` respectively. -/
theorem l2_entHess_mul_le (s : S) (θ : E S A) (w : A → ℝ) :
    Real.sqrt (∑ i, (∑ j, entHess (S := S) (A := A) s θ i j * w j) ^ 2)
      ≤ entL (A := A) * Real.sqrt (∑ j, (w j) ^ 2) := by
  set P : A → ℝ := fun b => p (S := S) (A := A) s b θ with hP
  set C : A → ℝ := fun b => entCoef (S := S) (A := A) s θ b with hC
  set N : ℝ := Real.sqrt (∑ j, (w j) ^ 2) with hN
  have hNn : 0 ≤ N := Real.sqrt_nonneg _
  set Y : ℝ := ∑ j, P j * w j with hY
  set Z : ℝ := ∑ j, C j * w j with hZ
  set L : ℝ := Real.log (Fintype.card A) with hL
  have hL0 : (0:ℝ) ≤ L := log_card_nonneg (A := A)
  -- the three vectors
  set u : A → ℝ := fun i => (C i - P i) * w i with hu
  set v : A → ℝ := fun i => -((C i - P i) * Y) with hv
  set z : A → ℝ := fun i => -(P i * Z) with hz
  have hrow : ∀ i : A, (∑ j, entHess (S := S) (A := A) s θ i j * w j) = u i + v i + z i := by
    intro i
    rw [sum_entHess_mul (S := S) (A := A) s θ i w, hu, hv, hz]
    ring
  rw [Finset.sum_congr rfl (fun i _ => by rw [hrow i] :
    ∀ i ∈ (univ : Finset A), (∑ j, entHess (S := S) (A := A) s θ i j * w j) ^ 2
      = (u i + v i + z i) ^ 2)]
  refine (sqrt_sum_sq_add3 u v z).trans ?_
  -- Cauchy–Schwarz style bounds
  have hKb : ∀ i : A, |C i - P i| ≤ entK (A := A) + 1 := by
    intro i
    have h1 : |C i| ≤ entK (A := A) := abs_entCoef_le (S := S) (A := A) s θ i
    have h2 : |P i| ≤ 1 := by
      rw [abs_of_nonneg (p_nonneg (S := S) (A := A) s i θ)]
      exact p_le_one (S := S) (A := A) s i θ
    calc |C i - P i| ≤ |C i| + |P i| := abs_sub _ _
      _ ≤ entK (A := A) + 1 := add_le_add h1 h2
  have hu2 : Real.sqrt (∑ i, (u i) ^ 2) ≤ (entK (A := A) + 1) * N := by
    have hK0 : (0:ℝ) ≤ entK (A := A) + 1 := by have := entK_nonneg (A := A); linarith
    have hptw : ∑ i, (u i) ^ 2 ≤ (entK (A := A) + 1) ^ 2 * ∑ j, (w j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hu]
      have hsq : ((C i - P i) * w i) ^ 2 = (C i - P i) ^ 2 * (w i) ^ 2 := by ring
      rw [hsq]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have : (C i - P i) ^ 2 = |C i - P i| ^ 2 := (sq_abs _).symm
      rw [this]
      nlinarith [abs_nonneg (C i - P i), hKb i, hK0]
    calc Real.sqrt (∑ i, (u i) ^ 2)
        ≤ Real.sqrt ((entK (A := A) + 1) ^ 2 * ∑ j, (w j) ^ 2) := Real.sqrt_le_sqrt hptw
      _ = (entK (A := A) + 1) * N := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hK0, hN]
  -- |Y| ≤ ‖P‖₂ N ≤ N,  |Z| ≤ ‖C‖₂ N ≤ 2L N
  have hCS : ∀ q : A → ℝ, |∑ j, q j * w j| ≤ Real.sqrt (∑ j, (q j) ^ 2) * N := by
    intro q
    have h1 : ∑ j, q j * w j ≤ Real.sqrt (∑ j, (q j) ^ 2) * Real.sqrt (∑ j, (w j) ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    have h2 : ∑ j, (-(q j)) * w j
        ≤ Real.sqrt (∑ j, (-(q j)) ^ 2) * Real.sqrt (∑ j, (w j) ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    have h3 : ∑ j, (-(q j)) * w j = -(∑ j, q j * w j) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    have h4 : ∑ j, (-(q j)) ^ 2 = ∑ j, (q j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [h3, h4] at h2
    rw [hN]
    exact abs_le.2 ⟨by linarith, h1⟩
  have hYb : |Y| ≤ N := by
    have := hCS P
    have hp1 := l2_p_le_one (S := S) (A := A) s θ
    have : |Y| ≤ Real.sqrt (∑ j, (P j) ^ 2) * N := hCS P
    nlinarith [Real.sqrt_nonneg (∑ j, (P j) ^ 2)]
  have hZb : |Z| ≤ 2 * L * N := by
    have h := hCS C
    have hc2 := l2_entCoef_le (S := S) (A := A) s θ
    have hc2' : Real.sqrt (∑ j, (C j) ^ 2) ≤ 2 * L := hc2
    nlinarith [Real.sqrt_nonneg (∑ j, (C j) ^ 2)]
  have hv2 : Real.sqrt (∑ i, (v i) ^ 2) ≤ (2 * L + 1) * N := by
    have hfac : ∑ i, (v i) ^ 2 = Y ^ 2 * ∑ i, (C i - P i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hv]; ring
    have hcp : Real.sqrt (∑ i, (C i - P i) ^ 2) ≤ 2 * L + 1 := by
      have h2 : ∀ x y : A → ℝ, Real.sqrt (∑ b, (x b + y b) ^ 2)
          ≤ Real.sqrt (∑ b, (x b) ^ 2) + Real.sqrt (∑ b, (y b) ^ 2) := by
        intro x y
        have := norm_add_le ((EuclideanSpace.equiv A ℝ).symm x) ((EuclideanSpace.equiv A ℝ).symm y)
        simpa [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] using this
      have hsp : ∑ i, (C i - P i) ^ 2 = ∑ i, (C i + (-(P i))) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [hsp]
      refine (h2 C (fun i => -(P i))).trans ?_
      have hneg : ∑ i, (-(P i)) ^ 2 = ∑ i, (P i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [hneg]
      have := l2_entCoef_le (S := S) (A := A) s θ
      have hp := l2_p_le_one (S := S) (A := A) s θ
      linarith
    calc Real.sqrt (∑ i, (v i) ^ 2)
        = |Y| * Real.sqrt (∑ i, (C i - P i) ^ 2) := by
          rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
      _ ≤ N * (2 * L + 1) := by
          have hsn : (0:ℝ) ≤ Real.sqrt (∑ i, (C i - P i) ^ 2) := Real.sqrt_nonneg _
          have : (0:ℝ) ≤ 2 * L + 1 := by linarith
          nlinarith [abs_nonneg Y]
      _ = (2 * L + 1) * N := by ring
  have hz2 : Real.sqrt (∑ i, (z i) ^ 2) ≤ 2 * L * N := by
    have hfac : ∑ i, (z i) ^ 2 = Z ^ 2 * ∑ i, (P i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hz]; ring
    calc Real.sqrt (∑ i, (z i) ^ 2)
        = |Z| * Real.sqrt (∑ i, (P i) ^ 2) := by
          rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
      _ ≤ |Z| * 1 :=
          mul_le_mul_of_nonneg_left (l2_p_le_one (S := S) (A := A) s θ) (abs_nonneg _)
      _ = |Z| := by ring
      _ ≤ 2 * L * N := hZb
  have hKdef : entK (A := A) = (Real.exp 1)⁻¹ + L := rfl
  have hLdef : entL (A := A) = 2 + (Real.exp 1)⁻¹ + 5 * L := rfl
  rw [hLdef]
  have := hu2
  rw [hKdef] at this
  linarith [hv2, hz2, this]

/-! ### From the Hessian bound to the Lipschitz gradient map -/

/-- The `ε`-contraction of the entropy coefficient vector. -/
noncomputable def entPair (s : S) (ε : A → ℝ) (θ : E S A) : ℝ :=
  ∑ b, ε b * entCoef (S := S) (A := A) s θ b

theorem hasFDeriv_entPair (s : S) (ε : A → ℝ) (θ : E S A) :
    HasFDerivAt (entPair (S := S) (A := A) s ε)
      (∑ b : A, (ε b) • dEntCoef (S := S) (A := A) s θ b) θ := by
  have key : (entPair (S := S) (A := A) s ε)
      = ∑ b : A, (fun t : E S A => ε b * entCoef (S := S) (A := A) s t b) := by
    funext t; simp [entPair, Finset.sum_apply]
  rw [key]
  exact HasFDerivAt.sum
    (fun b _ => (hasFDeriv_entCoef (S := S) (A := A) s θ b).const_mul (ε b))

/-- `‖∑_b ε_b • dEntCoef b‖ ≤ entL · ‖ε‖₂`: the transpose of `l2_entHess_mul_le`.

Applied to `v`, the functional is `∑_b ε_b (T v)_b`, which Cauchy–Schwarz
bounds by `‖ε‖₂ · ‖T v‖₂ ≤ ‖ε‖₂ · entL · ‖v‖₂ ≤ ‖ε‖₂ · entL · ‖v‖`. -/
theorem norm_sum_smul_dEntCoef_le (s : S) (ε : A → ℝ) (θ : E S A) :
    ‖∑ b : A, (ε b) • dEntCoef (S := S) (A := A) s θ b‖
      ≤ entL (A := A) * Real.sqrt (∑ b, (ε b) ^ 2) := by
  have hE : (0:ℝ) ≤ Real.sqrt (∑ b, (ε b) ^ 2) := Real.sqrt_nonneg _
  have hLn := entL_nonneg (A := A)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  set w : A → ℝ := fun j => v (s, j) with hw
  have happ : (∑ b : A, (ε b) • dEntCoef (S := S) (A := A) s θ b) v
      = ∑ b, ε b * (∑ j, entHess (S := S) (A := A) s θ b j * w j) := by
    simp only [_root_.sum_apply, smul_apply, smul_eq_mul, dEntCoef]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
  rw [happ, Real.norm_eq_abs]
  -- Cauchy–Schwarz against the row vector
  set r : A → ℝ := fun b => ∑ j, entHess (S := S) (A := A) s θ b j * w j with hr
  have hCS : |∑ b, ε b * r b|
      ≤ Real.sqrt (∑ b, (ε b) ^ 2) * Real.sqrt (∑ b, (r b) ^ 2) := by
    have h1 : ∑ b, ε b * r b
        ≤ Real.sqrt (∑ b, (ε b) ^ 2) * Real.sqrt (∑ b, (r b) ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    have h2 : ∑ b, (-(ε b)) * r b
        ≤ Real.sqrt (∑ b, (-(ε b)) ^ 2) * Real.sqrt (∑ b, (r b) ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    have h3 : ∑ b, (-(ε b)) * r b = -(∑ b, ε b * r b) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
    have h4 : ∑ b, (-(ε b)) ^ 2 = ∑ b, (ε b) ^ 2 := Finset.sum_congr rfl fun b _ => by ring
    rw [h3, h4] at h2
    exact abs_le.2 ⟨by linarith, h1⟩
  have hrb : Real.sqrt (∑ b, (r b) ^ 2) ≤ entL (A := A) * Real.sqrt (∑ j, (w j) ^ 2) :=
    l2_entHess_mul_le (S := S) (A := A) s θ w
  have hwv : Real.sqrt (∑ j, (w j) ^ 2) ≤ ‖v‖ := by
    rw [show ‖v‖ = Real.sqrt (∑ i : S × A, ‖v i‖ ^ 2) from EuclideanSpace.norm_eq v]
    refine Real.sqrt_le_sqrt ?_
    rw [Fintype.sum_prod_type]
    refine (Finset.single_le_sum (f := fun x : S => ∑ b : A, ‖v (x, b)‖ ^ 2)
      (fun x _ => Finset.sum_nonneg fun b _ => by positivity) (mem_univ s)).trans_eq' ?_
    exact Finset.sum_congr rfl fun b _ => by rw [Real.norm_eq_abs, sq_abs]
  have hrn : (0:ℝ) ≤ Real.sqrt (∑ b, (r b) ^ 2) := Real.sqrt_nonneg _
  have hwn : (0:ℝ) ≤ Real.sqrt (∑ j, (w j) ^ 2) := Real.sqrt_nonneg _
  calc |∑ b, ε b * r b|
      ≤ Real.sqrt (∑ b, (ε b) ^ 2) * Real.sqrt (∑ b, (r b) ^ 2) := hCS
    _ ≤ Real.sqrt (∑ b, (ε b) ^ 2) * (entL (A := A) * Real.sqrt (∑ j, (w j) ^ 2)) :=
        mul_le_mul_of_nonneg_left hrb hE
    _ ≤ Real.sqrt (∑ b, (ε b) ^ 2) * (entL (A := A) * ‖v‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hE
        exact mul_le_mul_of_nonneg_left hwv hLn
    _ = entL (A := A) * Real.sqrt (∑ b, (ε b) ^ 2) * ‖v‖ := by ring

/-- **The entropy coefficient vector is `entL`-Lipschitz in `ℓ²`.**

Duality, as in `l2_p_sub_le`: test the difference against its own normalized
copy, on which `entPair` is a scalar function whose derivative is bounded by
`norm_sum_smul_dEntCoef_le`. -/
theorem l2_entCoef_sub_le (s : S) (θ₁ θ₂ : E S A) :
    Real.sqrt (∑ b, (entCoef (S := S) (A := A) s θ₁ b
        - entCoef (S := S) (A := A) s θ₂ b) ^ 2)
      ≤ entL (A := A) * ‖θ₁ - θ₂‖ := by
  classical
  set d : A → ℝ := fun b => entCoef (S := S) (A := A) s θ₁ b
    - entCoef (S := S) (A := A) s θ₂ b with hd
  set N : ℝ := Real.sqrt (∑ b, (d b) ^ 2) with hN
  have hNn : 0 ≤ N := Real.sqrt_nonneg _
  have hLn := entL_nonneg (A := A)
  rcases eq_or_lt_of_le hNn with hz | hpos
  · rw [← hz]; positivity
  have hNne : N ≠ 0 := ne_of_gt hpos
  set ε : A → ℝ := fun b => d b / N with hε
  have hεsq : ∑ b, (ε b) ^ 2 = 1 := by
    have hNsq : N ^ 2 = ∑ b, (d b) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun b _ => sq_nonneg _)
    have hsplit : ∑ b, (ε b) ^ 2 = (∑ b, (d b) ^ 2) / N ^ 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun b _ => by rw [hε]; field_simp
    rw [hsplit, hNsq]
    exact div_self (by rw [← hNsq]; exact pow_ne_zero 2 hNne)
  have hNeq : ∑ b, ε b * d b = N := by
    have hsplit : ∑ b, ε b * d b = (∑ b, (d b) ^ 2) / N := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun b _ => by rw [hε]; ring
    rw [hsplit, ← Real.sq_sqrt (Finset.sum_nonneg fun b _ => sq_nonneg (d b)), ← hN]
    field_simp
  -- `entPair s ε` is `entL`-Lipschitz
  have hlip : |entPair (S := S) (A := A) s ε θ₁ - entPair (S := S) (A := A) s ε θ₂|
      ≤ entL (A := A) * ‖θ₁ - θ₂‖ := by
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := entPair (S := S) (A := A) s ε) (s := (Set.univ : Set (E S A)))
      (C := entL (A := A))
      (fun x _ => (hasFDeriv_entPair (S := S) (A := A) s ε x).differentiableAt)
      (fun x _ => by
        rw [(hasFDeriv_entPair (S := S) (A := A) s ε x).fderiv]
        have h := norm_sum_smul_dEntCoef_le (S := S) (A := A) s ε x
        rwa [hεsq, Real.sqrt_one, mul_one] at h)
      convex_univ (Set.mem_univ θ₂) (Set.mem_univ θ₁)
    simpa [Real.norm_eq_abs] using hmvt
  have hpairdiff : entPair (S := S) (A := A) s ε θ₁ - entPair (S := S) (A := A) s ε θ₂
      = ∑ b, ε b * d b := by
    rw [entPair, entPair, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [hd]; ring
  rw [hpairdiff, hNeq] at hlip
  calc N ≤ |N| := le_abs_self _
    _ ≤ entL (A := A) * ‖θ₁ - θ₂‖ := hlip

/-- **The entropy gradient map is `entL`-Lipschitz** — the entropy analogue of
`Proofs.dg_lipschitz4`, and the input the finite-horizon ladder needs.

`Mei's own constant for this step is `3(1 + log A)` (Eq. 469); `entL` here is
`2 + 1/e + 5 log A`, which is larger. Everything downstream carries `entL`. -/
theorem dhEnt_lipschitz (s : S) (θ₁ θ₂ : E S A) :
    ‖dhEnt (S := S) (A := A) s θ₁ - dhEnt (S := S) (A := A) s θ₂‖
      ≤ entL (A := A) * ‖θ₁ - θ₂‖ := by
  have hsub : dhEnt (S := S) (A := A) s θ₁ - dhEnt (S := S) (A := A) s θ₂
      = ∑ b : A, (entCoef (S := S) (A := A) s θ₁ b
          - entCoef (S := S) (A := A) s θ₂ b) • (pr (S := S) (A := A) (s, b)) := by
    rw [dhEnt, dhEnt, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => (sub_smul _ _ _).symm
  rw [hsub]
  refine (norm_comb_le_l2 s (fun b => entCoef (S := S) (A := A) s θ₁ b
    - entCoef (S := S) (A := A) s θ₂ b)).trans ?_
  exact l2_entCoef_sub_le (S := S) (A := A) s θ₁ θ₂

/-! ## 2. The finite-horizon entropy ladder

**VERBATIM, Mei et al., Eq. (429)** (the recursion the ladder implements):

> $H^{\pi_{\theta_\alpha}}(s)=-\sum_{a}\pi_{\theta_\alpha}(a|s)\cdot
>   \log\pi_{\theta_\alpha}(a|s)+\gamma\sum_{a}\pi_{\theta_\alpha}(a|s)
>   \sum_{s'}P(s'|s,a)\cdot H^{\pi_{\theta_\alpha}}(s').$

`WH` below is exactly this recursion truncated at horizon `n`; the first
summand is `hEnt s θ`, the parameter-dependent rung. -/

variable (M : FiniteMDP S A)

/-- The finite-horizon discounted entropy of the tabular softmax policy. -/
noncomputable def WH : ℕ → E S A → S → ℝ
  | 0, _, _ => 0
  | n + 1, θ, s => hEnt (S := S) (A := A) s θ
      + M.γ * ∑ a, p (S := S) (A := A) s a θ * ∑ s', (M.P s a) s' * WH n θ s'

@[simp] theorem WH_zero (θ : E S A) (s : S) : WH M 0 θ s = 0 := rfl

theorem WH_succ (n : ℕ) (θ : E S A) (s : S) :
    WH M (n + 1) θ s = hEnt (S := S) (A := A) s θ
      + M.γ * ∑ a, p (S := S) (A := A) s a θ
        * ∑ s', (M.P s a) s' * WH M n θ s' := rfl

/-- The `θ`-derivative of `WH`: the rung derivative `dhEnt` plus the
`G7b`-shaped transport of the tail. -/
noncomputable def DWH : ℕ → E S A → S → (E S A →L[ℝ] ℝ)
  | 0, _, _ => 0
  | n + 1, θ, s => dhEnt (S := S) (A := A) s θ
      + M.γ • (dg (S := S) (A := A) s
            (fun a => ∑ s', (M.P s a) s' * WH M n θ s') θ
          + ∑ a, (p (S := S) (A := A) s a θ)
              • ∑ s', ((M.P s a) s' • DWH n θ s'))

@[simp] theorem DWH_zero (θ : E S A) (s : S) : DWH M 0 θ s = 0 := rfl

theorem DWH_succ (n : ℕ) (θ : E S A) (s : S) :
    DWH M (n + 1) θ s = dhEnt (S := S) (A := A) s θ
      + M.γ • (dg (S := S) (A := A) s
            (fun a => ∑ s', (M.P s a) s' * WH M n θ s') θ
          + ∑ a, (p (S := S) (A := A) s a θ)
              • ∑ s', ((M.P s a) s' • DWH M n θ s')) := rfl

/-- **`DWH` is the derivative of `WH`.** -/
theorem hasFDeriv_WH (n : ℕ) (θ : E S A) (s : S) :
    HasFDerivAt (fun t : E S A => WH M n t s) (DWH M n θ s) θ := by
  induction n generalizing s θ with
  | zero => simpa [WH] using (hasFDerivAt_const (0 : ℝ) θ)
  | succ n ih =>
    rw [DWH_succ]
    have hfun : (fun t : E S A => WH M (n + 1) t s)
        = fun t : E S A => hEnt (S := S) (A := A) s t
            + M.γ * ∑ a, p (S := S) (A := A) s a t
              * ∑ s', (M.P s a) s' * WH M n t s' := rfl
    rw [hfun]
    refine HasFDerivAt.add (hasFDeriv_hEnt (S := S) (A := A) s θ) ?_
    -- the tail: `∑_a p_a Q_a(θ)` where `Q_a(θ) = ∑_{s'} P WH n θ s'`
    have hinner : HasFDerivAt
        (fun t : E S A => ∑ a, p (S := S) (A := A) s a t
          * ∑ s', (M.P s a) s' * WH M n t s')
        (dg (S := S) (A := A) s (fun a => ∑ s', (M.P s a) s' * WH M n θ s') θ
          + ∑ a, (p (S := S) (A := A) s a θ)
              • ∑ s', ((M.P s a) s' • DWH M n θ s')) θ := by
      have key : (fun t : E S A => ∑ a, p (S := S) (A := A) s a t
            * ∑ s', (M.P s a) s' * WH M n t s')
          = ∑ a : A, (fun t : E S A => p (S := S) (A := A) s a t
              * ∑ s', (M.P s a) s' * WH M n t s') := by
        funext t; simp [Finset.sum_apply]
      have hs : HasFDerivAt
          (fun t : E S A => ∑ a, p (S := S) (A := A) s a t
            * ∑ s', (M.P s a) s' * WH M n t s')
          (∑ a : A, ((∑ s', (M.P s a) s' * WH M n θ s')
              • dp (S := S) (A := A) s a θ
            + (p (S := S) (A := A) s a θ)
              • ∑ s', ((M.P s a) s' • DWH M n θ s'))) θ := by
        rw [key]
        refine HasFDerivAt.sum (fun a _ => ?_)
        have htail : HasFDerivAt (fun t : E S A => ∑ s', (M.P s a) s' * WH M n t s')
            (∑ s' : S, ((M.P s a) s' • DWH M n θ s')) θ := by
          have k2 : (fun t : E S A => ∑ s', (M.P s a) s' * WH M n t s')
              = ∑ s' : S, (fun t : E S A => (M.P s a) s' * WH M n t s') := by
            funext t; simp [Finset.sum_apply]
          rw [k2]
          exact HasFDerivAt.sum (fun s' _ => (ih θ s').const_mul ((M.P s a) s'))
        have hprod := (hasFDeriv_p (S := S) (A := A) s a θ).mul htail
        refine hprod.congr_fderiv ?_
        ext v
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      refine hs.congr_fderiv ?_
      rw [Finset.sum_add_distrib]
      congr 1
      exact sum_smul_dp_eq_dg (S := S) (A := A) s
        (fun a => ∑ s', (M.P s a) s' * WH M n θ s') θ
    exact hinner.const_mul M.γ

/-! ### Uniform bounds on the ladder -/

/-- `0 ≤ WH n θ s ≤ log A/(1-γ)` — the finite-horizon form of
`Proofs.discEntropy_bounds`. -/
theorem WH_bounds (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (n : ℕ) (θ : E S A) (s : S) :
    0 ≤ WH M n θ s ∧ WH M n θ s ≤ Real.log (Fintype.card A) / (1 - M.γ) := by
  have hpos : 0 < 1 - M.γ := by linarith
  have hL := log_card_nonneg (A := A)
  induction n generalizing s with
  | zero => exact ⟨le_refl 0, by positivity⟩
  | succ n ih =>
    rw [WH_succ]
    have hin : ∀ a : A, 0 ≤ ∑ s', (M.P s a) s' * WH M n θ s'
        ∧ (∑ s', (M.P s a) s' * WH M n θ s')
          ≤ Real.log (Fintype.card A) / (1 - M.γ) := by
      intro a
      refine ⟨Finset.sum_nonneg fun s' _ => mul_nonneg ((M.P s a).nonneg s') (ih s').1, ?_⟩
      calc ∑ s', (M.P s a) s' * WH M n θ s'
          ≤ ∑ s', (M.P s a) s' * (Real.log (Fintype.card A) / (1 - M.γ)) :=
            Finset.sum_le_sum fun s' _ =>
              mul_le_mul_of_nonneg_left (ih s').2 ((M.P s a).nonneg s')
        _ = Real.log (Fintype.card A) / (1 - M.γ) := by
            rw [← Finset.sum_mul, (M.P s a).sum_eq_one, one_mul]
    have hmid : 0 ≤ ∑ a, p (S := S) (A := A) s a θ * ∑ s', (M.P s a) s' * WH M n θ s'
        ∧ (∑ a, p (S := S) (A := A) s a θ * ∑ s', (M.P s a) s' * WH M n θ s')
          ≤ Real.log (Fintype.card A) / (1 - M.γ) := by
      refine ⟨Finset.sum_nonneg fun a _ =>
        mul_nonneg (p_nonneg (S := S) (A := A) s a θ) (hin a).1, ?_⟩
      calc ∑ a, p (S := S) (A := A) s a θ * ∑ s', (M.P s a) s' * WH M n θ s'
          ≤ ∑ a, p (S := S) (A := A) s a θ * (Real.log (Fintype.card A) / (1 - M.γ)) :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (hin a).2 (p_nonneg (S := S) (A := A) s a θ)
        _ = Real.log (Fintype.card A) / (1 - M.γ) := by
            rw [← Finset.sum_mul, p_sum_eq_one, one_mul]
    refine ⟨by
      have := hEnt_nonneg (S := S) (A := A) s θ
      have := mul_nonneg hγ₀ hmid.1
      linarith, ?_⟩
    have hH := hEnt_le_log (S := S) (A := A) s θ
    have hg : M.γ * (∑ a, p (S := S) (A := A) s a θ * ∑ s', (M.P s a) s' * WH M n θ s')
        ≤ M.γ * (Real.log (Fintype.card A) / (1 - M.γ)) :=
      mul_le_mul_of_nonneg_left hmid.2 hγ₀
    have hfin : Real.log (Fintype.card A)
          + M.γ * (Real.log (Fintype.card A) / (1 - M.γ))
        = Real.log (Fintype.card A) / (1 - M.γ) := by
      field_simp; ring
    linarith

theorem abs_WH_le (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (n : ℕ) (θ : E S A) (s : S) :
    |WH M n θ s| ≤ Real.log (Fintype.card A) / (1 - M.γ) := by
  have h := WH_bounds M hγ₀ hγ₁ n θ s
  rw [abs_of_nonneg h.1]
  exact h.2

/-- `‖DWH n θ s‖ ≤ 2 log A/(1-γ)²`, uniform in the horizon.

The rung contributes `2 log A` (`norm_dhEnt_le`), the `dg` term
`2·(log A/(1-γ))` (`norm_dg_le` with `B = log A/(1-γ)` from `abs_WH_le`), and
the tail is contracted by `γ`. `2 log A/(1-γ)²` is the fixed point. -/
theorem norm_DWH_le (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (n : ℕ) (θ : E S A) (s : S) :
    ‖DWH M n θ s‖ ≤ 2 * Real.log (Fintype.card A) / (1 - M.γ) ^ 2 := by
  have hpos : 0 < 1 - M.γ := by linarith
  have hL := log_card_nonneg (A := A)
  induction n generalizing s with
  | zero =>
    simp only [DWH_zero, norm_zero]
    positivity
  | succ n ih =>
    rw [DWH_succ]
    have hQb : ∀ a : A, |∑ s', (M.P s a) s' * WH M n θ s'|
        ≤ Real.log (Fintype.card A) / (1 - M.γ) := by
      intro a
      calc |∑ s', (M.P s a) s' * WH M n θ s'|
          ≤ ∑ s', |(M.P s a) s' * WH M n θ s'| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ s', (M.P s a) s' * |WH M n θ s'| := by
            refine Finset.sum_congr rfl fun s' _ => ?_
            rw [abs_mul, abs_of_nonneg ((M.P s a).nonneg s')]
        _ ≤ ∑ s', (M.P s a) s' * (Real.log (Fintype.card A) / (1 - M.γ)) :=
            Finset.sum_le_sum fun s' _ =>
              mul_le_mul_of_nonneg_left (abs_WH_le M hγ₀ hγ₁ n θ s') ((M.P s a).nonneg s')
        _ = Real.log (Fintype.card A) / (1 - M.γ) := by
            rw [← Finset.sum_mul, (M.P s a).sum_eq_one, one_mul]
    have hdgb : ‖dg (S := S) (A := A) s
          (fun a => ∑ s', (M.P s a) s' * WH M n θ s') θ‖
        ≤ 2 * (Real.log (Fintype.card A) / (1 - M.γ)) :=
      norm_dg_le s (fun a => ∑ s', (M.P s a) s' * WH M n θ s')
        (Real.log (Fintype.card A) / (1 - M.γ)) hQb θ
    have htailb : ‖∑ a, (p (S := S) (A := A) s a θ)
          • ∑ s', ((M.P s a) s' • DWH M n θ s')‖
        ≤ 2 * Real.log (Fintype.card A) / (1 - M.γ) ^ 2 := by
      have hinner : ∀ a : A, ‖∑ s' : S, ((M.P s a) s' • DWH M n θ s')‖
          ≤ 2 * Real.log (Fintype.card A) / (1 - M.γ) ^ 2 := by
        intro a
        calc ‖∑ s' : S, ((M.P s a) s' • DWH M n θ s')‖
            ≤ ∑ s', ‖(M.P s a) s' • DWH M n θ s'‖ := norm_sum_le _ _
          _ = ∑ s', (M.P s a) s' * ‖DWH M n θ s'‖ := by
              refine Finset.sum_congr rfl fun s' _ => ?_
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((M.P s a).nonneg s')]
          _ ≤ ∑ s', (M.P s a) s' * (2 * Real.log (Fintype.card A) / (1 - M.γ) ^ 2) :=
              Finset.sum_le_sum fun s' _ =>
                mul_le_mul_of_nonneg_left (ih s') ((M.P s a).nonneg s')
          _ = 2 * Real.log (Fintype.card A) / (1 - M.γ) ^ 2 := by
              rw [← Finset.sum_mul, (M.P s a).sum_eq_one, one_mul]
      calc ‖∑ a, (p (S := S) (A := A) s a θ) • ∑ s', ((M.P s a) s' • DWH M n θ s')‖
          ≤ ∑ a, ‖(p (S := S) (A := A) s a θ) • ∑ s', ((M.P s a) s' • DWH M n θ s')‖ :=
            norm_sum_le _ _
        _ = ∑ a, p (S := S) (A := A) s a θ * ‖∑ s', ((M.P s a) s' • DWH M n θ s')‖ := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (p_nonneg (S := S) (A := A) s a θ)]
        _ ≤ ∑ a, p (S := S) (A := A) s a θ
              * (2 * Real.log (Fintype.card A) / (1 - M.γ) ^ 2) :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (hinner a) (p_nonneg (S := S) (A := A) s a θ)
        _ = 2 * Real.log (Fintype.card A) / (1 - M.γ) ^ 2 := by
            rw [← Finset.sum_mul, p_sum_eq_one, one_mul]
    have hrung := norm_dhEnt_le (S := S) (A := A) s θ
    refine le_trans (norm_add_le _ _) ?_
    have hsm : ‖M.γ • (dg (S := S) (A := A) s
          (fun a => ∑ s', (M.P s a) s' * WH M n θ s') θ
        + ∑ a, (p (S := S) (A := A) s a θ) • ∑ s', ((M.P s a) s' • DWH M n θ s'))‖
        ≤ M.γ * (2 * (Real.log (Fintype.card A) / (1 - M.γ))
          + 2 * Real.log (Fintype.card A) / (1 - M.γ) ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ₀]
      refine mul_le_mul_of_nonneg_left ?_ hγ₀
      exact le_trans (norm_add_le _ _) (add_le_add hdgb htailb)
    have harith : 2 * Real.log (Fintype.card A)
          + M.γ * (2 * (Real.log (Fintype.card A) / (1 - M.γ))
            + 2 * Real.log (Fintype.card A) / (1 - M.γ) ^ 2)
        = 2 * Real.log (Fintype.card A) / (1 - M.γ) ^ 2 := by
      field_simp; ring
    linarith

/-! ### The ladder's Lipschitz recursion

The final constant. Mei's Lemma 14 asserts `(4 + 8 log A)/(1−γ)³`. The constant
proved here is

  `entBeta := (entL + 8 log A)/(1−γ)³ = (2 + 1/e + 13 log A)/(1−γ)³`,

which is **weaker** than Mei's in the `log A` coefficient (17 vs 8) and in the
constant term (`2 + 1/e ≈ 2.37` vs 4 — so the constant term is *sharper*).
The loss is entirely attributable to `entL`'s `5 log A` (Mei's Eq. 469 gives
`3(1 + log A)`) and to the fixed-point term's `8 log A`, which is optimal (Ent7)
in exchange for a one-line fixed-point check. No step here is an
approximation of the paper: every inequality is proved. -/

/-- The smoothness constant proved in this file. -/
noncomputable def entBeta (A : Type*) [Fintype A] (γ : ℝ) : ℝ :=
  (entL (A := A) + 8 * Real.log (Fintype.card A)) / (1 - γ) ^ 3

/-- `WH` is Lipschitz, uniformly in the horizon, with the gradient bound. -/
theorem WH_lipschitz (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (n : ℕ) (θ₁ θ₂ : E S A) (s : S) :
    |WH M n θ₁ s - WH M n θ₂ s|
      ≤ 2 * Real.log (Fintype.card A) / (1 - M.γ) ^ 2 * ‖θ₁ - θ₂‖ := by
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := fun t : E S A => WH M n t s) (s := (Set.univ : Set (E S A)))
    (C := 2 * Real.log (Fintype.card A) / (1 - M.γ) ^ 2)
    (fun x _ => (hasFDeriv_WH M n x s).differentiableAt)
    (fun x _ => by rw [(hasFDeriv_WH M n x s).fderiv]; exact norm_DWH_le M hγ₀ hγ₁ n x s)
    convex_univ (Set.mem_univ θ₂) (Set.mem_univ θ₁)
  simpa [Real.norm_eq_abs] using hmvt

/-- **The key induction, Mei Lemma 14 at finite horizon.**

`‖DWH (n+1) θ₁ s − DWH (n+1) θ₂ s‖` is bounded by
`entL·‖Δθ‖` (the rung, `dhEnt_lipschitz`) plus `γ` times
`[4 log A/(1−γ) + 4 log A/(1−γ)²]·‖Δθ‖` (the `dg` term, via `dg_lipschitz4`
and `dg_sub`) plus `γ` times `[4 log A/(1−γ)² + Λ]·‖Δθ‖` (the tail, exactly
`G7b`'s `hB` shape). `entBeta` is a fixed point of that recursion. -/
theorem DWH_lipschitz (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (n : ℕ) (θ₁ θ₂ : E S A) (s : S) :
    ‖DWH M n θ₁ s - DWH M n θ₂ s‖ ≤ entBeta (A := A) M.γ * ‖θ₁ - θ₂‖ := by
  have hpos : 0 < 1 - M.γ := by linarith
  have hL := log_card_nonneg (A := A)
  have hLn := entL_nonneg (A := A)
  have hdn : (0:ℝ) ≤ ‖θ₁ - θ₂‖ := norm_nonneg _
  have hβ : (0:ℝ) ≤ entBeta (A := A) M.γ := by
    unfold entBeta; positivity
  induction n generalizing s with
  | zero =>
    simp only [DWH_zero, sub_zero, norm_zero]
    positivity
  | succ n ih =>
    rw [DWH_succ, DWH_succ]
    set Q : E S A → A → ℝ := fun θ a => ∑ s', (M.P s a) s' * WH M n θ s' with hQ
    set T : E S A → A → (E S A →L[ℝ] ℝ) :=
      fun θ a => ∑ s', ((M.P s a) s' • DWH M n θ s') with hT
    set D : ℝ := 2 * Real.log (Fintype.card A) / (1 - M.γ) ^ 2 with hD
    have hD0 : (0:ℝ) ≤ D := by rw [hD]; positivity
    have hQb : ∀ θ a, |Q θ a| ≤ Real.log (Fintype.card A) / (1 - M.γ) := by
      intro θ a
      calc |Q θ a| ≤ ∑ s', |(M.P s a) s' * WH M n θ s'| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ s', (M.P s a) s' * |WH M n θ s'| := by
            refine Finset.sum_congr rfl fun s' _ => ?_
            rw [abs_mul, abs_of_nonneg ((M.P s a).nonneg s')]
        _ ≤ ∑ s', (M.P s a) s' * (Real.log (Fintype.card A) / (1 - M.γ)) :=
            Finset.sum_le_sum fun s' _ =>
              mul_le_mul_of_nonneg_left (abs_WH_le M hγ₀ hγ₁ n θ s') ((M.P s a).nonneg s')
        _ = Real.log (Fintype.card A) / (1 - M.γ) := by
            rw [← Finset.sum_mul, (M.P s a).sum_eq_one, one_mul]
    have hQd : ∀ a, |Q θ₁ a - Q θ₂ a| ≤ D * ‖θ₁ - θ₂‖ := by
      intro a
      have hexp : Q θ₁ a - Q θ₂ a = ∑ s', (M.P s a) s' * (WH M n θ₁ s' - WH M n θ₂ s') := by
        rw [hQ, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s' _ => by ring
      rw [hexp]
      calc |∑ s', (M.P s a) s' * (WH M n θ₁ s' - WH M n θ₂ s')|
          ≤ ∑ s', |(M.P s a) s' * (WH M n θ₁ s' - WH M n θ₂ s')| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ s', (M.P s a) s' * |WH M n θ₁ s' - WH M n θ₂ s'| := by
            refine Finset.sum_congr rfl fun s' _ => ?_
            rw [abs_mul, abs_of_nonneg ((M.P s a).nonneg s')]
        _ ≤ ∑ s', (M.P s a) s' * (D * ‖θ₁ - θ₂‖) :=
            Finset.sum_le_sum fun s' _ =>
              mul_le_mul_of_nonneg_left (WH_lipschitz M hγ₀ hγ₁ n θ₁ θ₂ s')
                ((M.P s a).nonneg s')
        _ = D * ‖θ₁ - θ₂‖ := by rw [← Finset.sum_mul, (M.P s a).sum_eq_one, one_mul]
    have hTb : ∀ θ a, ‖T θ a‖ ≤ D := by
      intro θ a
      calc ‖T θ a‖ ≤ ∑ s', ‖(M.P s a) s' • DWH M n θ s'‖ := norm_sum_le _ _
        _ = ∑ s', (M.P s a) s' * ‖DWH M n θ s'‖ := by
            refine Finset.sum_congr rfl fun s' _ => ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((M.P s a).nonneg s')]
        _ ≤ ∑ s', (M.P s a) s' * D :=
            Finset.sum_le_sum fun s' _ =>
              mul_le_mul_of_nonneg_left (norm_DWH_le M hγ₀ hγ₁ n θ s') ((M.P s a).nonneg s')
        _ = D := by rw [← Finset.sum_mul, (M.P s a).sum_eq_one, one_mul]
    have hTd : ∀ a, ‖T θ₁ a - T θ₂ a‖ ≤ entBeta (A := A) M.γ * ‖θ₁ - θ₂‖ := by
      intro a
      have hexp : T θ₁ a - T θ₂ a
          = ∑ s', ((M.P s a) s' • (DWH M n θ₁ s' - DWH M n θ₂ s')) := by
        rw [hT, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s' _ => by rw [smul_sub]
      rw [hexp]
      calc ‖∑ s', ((M.P s a) s' • (DWH M n θ₁ s' - DWH M n θ₂ s'))‖
          ≤ ∑ s', ‖(M.P s a) s' • (DWH M n θ₁ s' - DWH M n θ₂ s')‖ := norm_sum_le _ _
        _ = ∑ s', (M.P s a) s' * ‖DWH M n θ₁ s' - DWH M n θ₂ s'‖ := by
            refine Finset.sum_congr rfl fun s' _ => ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((M.P s a).nonneg s')]
        _ ≤ ∑ s', (M.P s a) s' * (entBeta (A := A) M.γ * ‖θ₁ - θ₂‖) :=
            Finset.sum_le_sum fun s' _ =>
              mul_le_mul_of_nonneg_left (ih s') ((M.P s a).nonneg s')
        _ = entBeta (A := A) M.γ * ‖θ₁ - θ₂‖ := by
            rw [← Finset.sum_mul, (M.P s a).sum_eq_one, one_mul]
    -- the `dg` piece
    have hA : ‖dg (S := S) (A := A) s (Q θ₁) θ₁ - dg (S := S) (A := A) s (Q θ₂) θ₂‖
        ≤ (4 * (Real.log (Fintype.card A) / (1 - M.γ)) + 2 * D) * ‖θ₁ - θ₂‖ := by
      have hsp : dg (S := S) (A := A) s (Q θ₁) θ₁ - dg (S := S) (A := A) s (Q θ₂) θ₂
          = (dg (S := S) (A := A) s (Q θ₁) θ₁ - dg (S := S) (A := A) s (Q θ₁) θ₂)
            + (dg (S := S) (A := A) s (Q θ₁) θ₂ - dg (S := S) (A := A) s (Q θ₂) θ₂) := by
        abel
      rw [hsp]
      refine le_trans (norm_add_le _ _) ?_
      have h1 : ‖dg (S := S) (A := A) s (Q θ₁) θ₁ - dg (S := S) (A := A) s (Q θ₁) θ₂‖
          ≤ 4 * (Real.log (Fintype.card A) / (1 - M.γ)) * ‖θ₁ - θ₂‖ :=
        dg_lipschitz4 s (Q θ₁) (Real.log (Fintype.card A) / (1 - M.γ)) (hQb θ₁) θ₁ θ₂
      have h2 : ‖dg (S := S) (A := A) s (Q θ₁) θ₂ - dg (S := S) (A := A) s (Q θ₂) θ₂‖
          ≤ 2 * (D * ‖θ₁ - θ₂‖) := by
        rw [dg_sub]
        exact norm_dg_le s (fun a => Q θ₁ a - Q θ₂ a) _ hQd θ₂
      have := add_le_add h1 h2
      nlinarith
    -- the tail piece, exactly `G7b`'s `hB`
    have hB : ‖(∑ a, (p (S := S) (A := A) s a θ₁) • T θ₁ a)
          - ∑ a, (p (S := S) (A := A) s a θ₂) • T θ₂ a‖
        ≤ (2 * D + entBeta (A := A) M.γ) * ‖θ₁ - θ₂‖ := by
      have hsp : (∑ a, (p (S := S) (A := A) s a θ₁) • T θ₁ a)
            - ∑ a, (p (S := S) (A := A) s a θ₂) • T θ₂ a
          = ∑ a, ((p (S := S) (A := A) s a θ₁ - p (S := S) (A := A) s a θ₂) • T θ₁ a
              + (p (S := S) (A := A) s a θ₂) • (T θ₁ a - T θ₂ a)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by module
      rw [hsp]
      refine le_trans (norm_sum_le _ _) ?_
      have hterm : ∀ a : A,
          ‖(p (S := S) (A := A) s a θ₁ - p (S := S) (A := A) s a θ₂) • T θ₁ a
            + (p (S := S) (A := A) s a θ₂) • (T θ₁ a - T θ₂ a)‖
          ≤ |p (S := S) (A := A) s a θ₁ - p (S := S) (A := A) s a θ₂| * D
            + p (S := S) (A := A) s a θ₂ * (entBeta (A := A) M.γ * ‖θ₁ - θ₂‖) := by
        intro a
        refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hTb θ₁ a) (abs_nonneg _)
        · rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (p_nonneg (S := S) (A := A) s a θ₂)]
          exact mul_le_mul_of_nonneg_left (hTd a) (p_nonneg (S := S) (A := A) s a θ₂)
      calc ∑ a, ‖(p (S := S) (A := A) s a θ₁ - p (S := S) (A := A) s a θ₂) • T θ₁ a
              + (p (S := S) (A := A) s a θ₂) • (T θ₁ a - T θ₂ a)‖
          ≤ ∑ a, (|p (S := S) (A := A) s a θ₁ - p (S := S) (A := A) s a θ₂| * D
              + p (S := S) (A := A) s a θ₂ * (entBeta (A := A) M.γ * ‖θ₁ - θ₂‖)) :=
            Finset.sum_le_sum fun a _ => hterm a
        _ = (∑ a, |p (S := S) (A := A) s a θ₁ - p (S := S) (A := A) s a θ₂|) * D
              + entBeta (A := A) M.γ * ‖θ₁ - θ₂‖ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
              p_sum_eq_one, one_mul]
        _ ≤ (2 * ‖θ₁ - θ₂‖) * D + entBeta (A := A) M.γ * ‖θ₁ - θ₂‖ := by
            have hp := sum_abs_p_sub_le (S := S) (A := A) s θ₁ θ₂
            nlinarith
        _ = (2 * D + entBeta (A := A) M.γ) * ‖θ₁ - θ₂‖ := by ring
    -- combine
    have hcomb : ‖(dhEnt (S := S) (A := A) s θ₁
          + M.γ • (dg (S := S) (A := A) s (Q θ₁) θ₁
            + ∑ a, (p (S := S) (A := A) s a θ₁) • T θ₁ a))
        - (dhEnt (S := S) (A := A) s θ₂
          + M.γ • (dg (S := S) (A := A) s (Q θ₂) θ₂
            + ∑ a, (p (S := S) (A := A) s a θ₂) • T θ₂ a))‖
        ≤ entL (A := A) * ‖θ₁ - θ₂‖
          + M.γ * (((4 * (Real.log (Fintype.card A) / (1 - M.γ)) + 2 * D)
              + (2 * D + entBeta (A := A) M.γ)) * ‖θ₁ - θ₂‖) := by
      have hre : (dhEnt (S := S) (A := A) s θ₁
            + M.γ • (dg (S := S) (A := A) s (Q θ₁) θ₁
              + ∑ a, (p (S := S) (A := A) s a θ₁) • T θ₁ a))
          - (dhEnt (S := S) (A := A) s θ₂
            + M.γ • (dg (S := S) (A := A) s (Q θ₂) θ₂
              + ∑ a, (p (S := S) (A := A) s a θ₂) • T θ₂ a))
          = (dhEnt (S := S) (A := A) s θ₁ - dhEnt (S := S) (A := A) s θ₂)
            + M.γ • ((dg (S := S) (A := A) s (Q θ₁) θ₁
                - dg (S := S) (A := A) s (Q θ₂) θ₂)
              + ((∑ a, (p (S := S) (A := A) s a θ₁) • T θ₁ a)
                - ∑ a, (p (S := S) (A := A) s a θ₂) • T θ₂ a)) := by
        module
      rw [hre]
      refine le_trans (norm_add_le _ _)
        (add_le_add (dhEnt_lipschitz (S := S) (A := A) s θ₁ θ₂) ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ₀]
      refine mul_le_mul_of_nonneg_left ?_ hγ₀
      refine le_trans (norm_add_le _ _) ?_
      have := add_le_add hA hB
      linarith
    refine le_trans hcomb ?_
    -- the fixed-point check
    have hkey : entL (A := A)
        + M.γ * ((4 * (Real.log (Fintype.card A) / (1 - M.γ)) + 2 * D)
          + (2 * D + entBeta (A := A) M.γ))
        ≤ entBeta (A := A) M.γ := by
      have hDexp : D = 2 * Real.log (Fintype.card A) / (1 - M.γ) ^ 2 := hD
      have hβexp : entBeta (A := A) M.γ
          = (entL (A := A) + 8 * Real.log (Fintype.card A)) / (1 - M.γ) ^ 3 := rfl
      rw [hDexp, hβexp, ← sub_nonneg]
      have hexpand : (entL (A := A) + 8 * Real.log (Fintype.card A)) / (1 - M.γ) ^ 3
          - (entL (A := A)
            + M.γ * ((4 * (Real.log (Fintype.card A) / (1 - M.γ))
                + 2 * (2 * Real.log (Fintype.card A) / (1 - M.γ) ^ 2))
              + (2 * (2 * Real.log (Fintype.card A) / (1 - M.γ) ^ 2)
                + (entL (A := A) + 8 * Real.log (Fintype.card A)) / (1 - M.γ) ^ 3)))
          = (entL (A := A) * (1 - (1 - M.γ) ^ 3 - M.γ)
              + Real.log (Fintype.card A)
                * (8 - 8 * M.γ - 4 * M.γ * (1 - M.γ) ^ 2 - 8 * M.γ * (1 - M.γ)))
            / (1 - M.γ) ^ 3 := by
        field_simp; ring
      rw [hexpand]
      refine div_nonneg ?_ (by positivity)
      have hγ1 : M.γ ≤ 1 := le_of_lt hγ₁
      have hg0 : (0:ℝ) ≤ M.γ := hγ₀
      have h1 : (0:ℝ) ≤ entL (A := A) * (1 - (1 - M.γ) ^ 3 - M.γ) := by
        have : (0:ℝ) ≤ 1 - (1 - M.γ) ^ 3 - M.γ := by nlinarith
        exact mul_nonneg hLn this
      have h2 : (0:ℝ) ≤ Real.log (Fintype.card A)
          * (8 - 8 * M.γ - 4 * M.γ * (1 - M.γ) ^ 2 - 8 * M.γ * (1 - M.γ)) := by
        have : (0:ℝ) ≤ 8 - 8 * M.γ - 4 * M.γ * (1 - M.γ) ^ 2 - 8 * M.γ * (1 - M.γ) := by
          have hfac : 8 - 8 * M.γ - 4 * M.γ * (1 - M.γ) ^ 2 - 8 * M.γ * (1 - M.γ)
              = 4 * (1 - M.γ) ^ 2 * (2 - M.γ) := by ring
          rw [hfac]
          have h2g : (0:ℝ) ≤ 2 - M.γ := by linarith
          positivity
        exact mul_nonneg hL this
      linarith
    nlinarith [hdn]

/-! ## 3. The infinite-horizon limit

Exactly `G7b`'s telescoping argument: the horizon increments of the gradient are
dominated by a summable sequence *uniformly in `θ` and `s`*, so the series
converges uniformly and `hasFDerivAt_of_tendstoUniformly` transfers the
derivative to the limit. -/

/-- The value increments decay geometrically: each extra rung of horizon adds
one discounted copy of an entropy, bounded by `log A`. -/
theorem abs_WH_succ_sub (hγ₀ : 0 ≤ M.γ) (n : ℕ) (θ : E S A) (s : S) :
    |WH M (n + 1) θ s - WH M n θ s| ≤ Real.log (Fintype.card A) * M.γ ^ n := by
  have hL := log_card_nonneg (A := A)
  induction n generalizing s with
  | zero =>
    simp only [WH_zero, sub_zero, pow_zero, mul_one, WH_succ]
    have hz : ∀ a : A, ∑ s', (M.P s a) s' * (0:ℝ) = 0 := by intro a; simp
    have : M.γ * ∑ a, p (S := S) (A := A) s a θ * ∑ s', (M.P s a) s' * (0:ℝ) = 0 := by
      rw [Finset.sum_congr rfl (fun a _ => by rw [hz a]; ring :
        ∀ a ∈ (univ : Finset A), p (S := S) (A := A) s a θ
          * ∑ s', (M.P s a) s' * (0:ℝ) = 0)]
      simp
    rw [this, add_zero]
    rw [abs_of_nonneg (hEnt_nonneg (S := S) (A := A) s θ)]
    exact hEnt_le_log (S := S) (A := A) s θ
  | succ n ih =>
    rw [WH_succ, WH_succ]
    have hexp : (hEnt (S := S) (A := A) s θ
          + M.γ * ∑ a, p (S := S) (A := A) s a θ
            * ∑ s', (M.P s a) s' * WH M (n + 1) θ s')
        - (hEnt (S := S) (A := A) s θ
          + M.γ * ∑ a, p (S := S) (A := A) s a θ
            * ∑ s', (M.P s a) s' * WH M n θ s')
        = M.γ * ∑ a, p (S := S) (A := A) s a θ
            * ∑ s', (M.P s a) s' * (WH M (n + 1) θ s' - WH M n θ s') := by
      have hd : ∀ a : A, ∑ s', (M.P s a) s' * (WH M (n + 1) θ s' - WH M n θ s')
          = (∑ s', (M.P s a) s' * WH M (n + 1) θ s')
            - ∑ s', (M.P s a) s' * WH M n θ s' := by
        intro a
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s' _ => by ring
      rw [Finset.sum_congr rfl (fun a _ => by rw [hd a] :
        ∀ a ∈ (univ : Finset A), p (S := S) (A := A) s a θ
          * ∑ s', (M.P s a) s' * (WH M (n + 1) θ s' - WH M n θ s')
          = p (S := S) (A := A) s a θ
            * ((∑ s', (M.P s a) s' * WH M (n + 1) θ s')
              - ∑ s', (M.P s a) s' * WH M n θ s'))]
      rw [Finset.sum_congr rfl (fun a _ => by ring :
        ∀ a ∈ (univ : Finset A), p (S := S) (A := A) s a θ
          * ((∑ s', (M.P s a) s' * WH M (n + 1) θ s')
            - ∑ s', (M.P s a) s' * WH M n θ s')
          = p (S := S) (A := A) s a θ * ∑ s', (M.P s a) s' * WH M (n + 1) θ s'
            - p (S := S) (A := A) s a θ * ∑ s', (M.P s a) s' * WH M n θ s')]
      rw [Finset.sum_sub_distrib]; ring
    rw [hexp, abs_mul, abs_of_nonneg hγ₀]
    have hin : |∑ a, p (S := S) (A := A) s a θ
        * ∑ s', (M.P s a) s' * (WH M (n + 1) θ s' - WH M n θ s')|
        ≤ Real.log (Fintype.card A) * M.γ ^ n := by
      calc |∑ a, p (S := S) (A := A) s a θ
              * ∑ s', (M.P s a) s' * (WH M (n + 1) θ s' - WH M n θ s')|
          ≤ ∑ a, |p (S := S) (A := A) s a θ
              * ∑ s', (M.P s a) s' * (WH M (n + 1) θ s' - WH M n θ s')| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a, p (S := S) (A := A) s a θ
              * |∑ s', (M.P s a) s' * (WH M (n + 1) θ s' - WH M n θ s')| := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [abs_mul, abs_of_nonneg (p_nonneg (S := S) (A := A) s a θ)]
        _ ≤ ∑ a, p (S := S) (A := A) s a θ * (Real.log (Fintype.card A) * M.γ ^ n) := by
            refine Finset.sum_le_sum fun a _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (p_nonneg (S := S) (A := A) s a θ)
            calc |∑ s', (M.P s a) s' * (WH M (n + 1) θ s' - WH M n θ s')|
                ≤ ∑ s', |(M.P s a) s' * (WH M (n + 1) θ s' - WH M n θ s')| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = ∑ s', (M.P s a) s' * |WH M (n + 1) θ s' - WH M n θ s'| := by
                  refine Finset.sum_congr rfl fun s' _ => ?_
                  rw [abs_mul, abs_of_nonneg ((M.P s a).nonneg s')]
              _ ≤ ∑ s', (M.P s a) s' * (Real.log (Fintype.card A) * M.γ ^ n) :=
                  Finset.sum_le_sum fun s' _ =>
                    mul_le_mul_of_nonneg_left (ih s') ((M.P s a).nonneg s')
              _ = Real.log (Fintype.card A) * M.γ ^ n := by
                  rw [← Finset.sum_mul, (M.P s a).sum_eq_one, one_mul]
        _ = Real.log (Fintype.card A) * M.γ ^ n := by
            rw [← Finset.sum_mul, p_sum_eq_one, one_mul]
    calc M.γ * |∑ a, p (S := S) (A := A) s a θ
            * ∑ s', (M.P s a) s' * (WH M (n + 1) θ s' - WH M n θ s')|
        ≤ M.γ * (Real.log (Fintype.card A) * M.γ ^ n) :=
          mul_le_mul_of_nonneg_left hin hγ₀
      _ = Real.log (Fintype.card A) * M.γ ^ (n + 1) := by rw [pow_succ]; ring

/-- The dominating summable sequence for the gradient increments. -/
noncomputable def domSeqH (A : Type*) [Fintype A] (γ : ℝ) (k : ℕ) : ℝ :=
  (2 + 4 * Real.log (Fintype.card A)) * (k + 1) * γ ^ k

theorem summable_domSeqH (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) :
    Summable (domSeqH A M.γ) := by
  have hnorm : ‖M.γ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hγ₀]; exact hγ₁
  have h1 : Summable (fun k : ℕ => (k : ℝ) * M.γ ^ k) := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm)
  have h2 : Summable (fun k : ℕ => M.γ ^ k) := summable_geometric_of_lt_one hγ₀ hγ₁
  set c : ℝ := 2 + 4 * Real.log (Fintype.card A) with hc
  have : Summable (fun k : ℕ => c * ((k : ℝ) * M.γ ^ k) + c * M.γ ^ k) :=
    ((h1.mul_left c).add (h2.mul_left c))
  refine this.congr (fun k => ?_)
  unfold domSeqH; rw [← hc]; ring

/-- The gradient increments decay like `(k+1)γᵏ`, which is summable: the rung
`dhEnt` cancels between consecutive horizons, leaving one discounted `dg` of the
value increment (bounded by `2 log A γᵏ`) plus the transported previous gradient
increment. -/
theorem norm_DWH_succ_sub (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (n : ℕ) (θ : E S A) (s : S) :
    ‖DWH M (n + 1) θ s - DWH M n θ s‖ ≤ domSeqH A M.γ n := by
  have hL := log_card_nonneg (A := A)
  have hgn : ∀ k : ℕ, (0:ℝ) ≤ M.γ ^ k := fun k => pow_nonneg hγ₀ k
  induction n generalizing s with
  | zero =>
    rw [DWH_succ, DWH_zero, sub_zero, domSeqH]
    simp only [WH_zero, DWH_zero, Nat.cast_zero, pow_zero]
    have hQz : (fun a : A => ∑ s', (M.P s a) s' * (0:ℝ)) = fun _ : A => (0:ℝ) := by
      funext a; simp
    have htz : (∑ a : A, (p (S := S) (A := A) s a θ)
        • ∑ s' : S, ((M.P s a) s' • (0 : E S A →L[ℝ] ℝ))) = 0 := by simp
    rw [hQz, htz, add_zero]
    have hdg0 : dg (S := S) (A := A) s (fun _ : A => (0:ℝ)) θ = 0 := by
      unfold dg; simp
    rw [hdg0, smul_zero, add_zero]
    have hr := norm_dhEnt_le (S := S) (A := A) s θ
    nlinarith
  | succ n ih =>
    rw [DWH_succ, DWH_succ]
    set Q : ℕ → A → ℝ := fun m a => ∑ s', (M.P s a) s' * WH M m θ s' with hQ
    set T : ℕ → A → (E S A →L[ℝ] ℝ) :=
      fun m a => ∑ s', ((M.P s a) s' • DWH M m θ s') with hT
    have hre : (dhEnt (S := S) (A := A) s θ
          + M.γ • (dg (S := S) (A := A) s (Q (n + 1)) θ
            + ∑ a, (p (S := S) (A := A) s a θ) • T (n + 1) a))
        - (dhEnt (S := S) (A := A) s θ
          + M.γ • (dg (S := S) (A := A) s (Q n) θ
            + ∑ a, (p (S := S) (A := A) s a θ) • T n a))
        = M.γ • ((dg (S := S) (A := A) s (Q (n + 1)) θ - dg (S := S) (A := A) s (Q n) θ)
          + ((∑ a, (p (S := S) (A := A) s a θ) • T (n + 1) a)
            - ∑ a, (p (S := S) (A := A) s a θ) • T n a)) := by
      module
    rw [hre, norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ₀]
    -- the `dg` increment
    have hQd : ∀ a : A, |Q (n + 1) a - Q n a| ≤ Real.log (Fintype.card A) * M.γ ^ n := by
      intro a
      have hexp : Q (n + 1) a - Q n a
          = ∑ s', (M.P s a) s' * (WH M (n + 1) θ s' - WH M n θ s') := by
        rw [hQ, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s' _ => by ring
      rw [hexp]
      calc |∑ s', (M.P s a) s' * (WH M (n + 1) θ s' - WH M n θ s')|
          ≤ ∑ s', |(M.P s a) s' * (WH M (n + 1) θ s' - WH M n θ s')| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ s', (M.P s a) s' * |WH M (n + 1) θ s' - WH M n θ s'| := by
            refine Finset.sum_congr rfl fun s' _ => ?_
            rw [abs_mul, abs_of_nonneg ((M.P s a).nonneg s')]
        _ ≤ ∑ s', (M.P s a) s' * (Real.log (Fintype.card A) * M.γ ^ n) :=
            Finset.sum_le_sum fun s' _ =>
              mul_le_mul_of_nonneg_left (abs_WH_succ_sub M hγ₀ n θ s') ((M.P s a).nonneg s')
        _ = Real.log (Fintype.card A) * M.γ ^ n := by
            rw [← Finset.sum_mul, (M.P s a).sum_eq_one, one_mul]
    have hdgd : ‖dg (S := S) (A := A) s (Q (n + 1)) θ - dg (S := S) (A := A) s (Q n) θ‖
        ≤ 2 * (Real.log (Fintype.card A) * M.γ ^ n) := by
      rw [dg_sub]
      exact norm_dg_le s (fun a => Q (n + 1) a - Q n a) _ hQd θ
    -- the tail increment
    have hTd : ‖(∑ a, (p (S := S) (A := A) s a θ) • T (n + 1) a)
          - ∑ a, (p (S := S) (A := A) s a θ) • T n a‖ ≤ domSeqH A M.γ n := by
      have hexp : (∑ a, (p (S := S) (A := A) s a θ) • T (n + 1) a)
            - ∑ a, (p (S := S) (A := A) s a θ) • T n a
          = ∑ a, (p (S := S) (A := A) s a θ) • (T (n + 1) a - T n a) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by rw [smul_sub]
      rw [hexp]
      have hinner : ∀ a : A, ‖T (n + 1) a - T n a‖ ≤ domSeqH A M.γ n := by
        intro a
        have he : T (n + 1) a - T n a
            = ∑ s', ((M.P s a) s' • (DWH M (n + 1) θ s' - DWH M n θ s')) := by
          rw [hT, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s' _ => by rw [smul_sub]
        rw [he]
        calc ‖∑ s', ((M.P s a) s' • (DWH M (n + 1) θ s' - DWH M n θ s'))‖
            ≤ ∑ s', ‖(M.P s a) s' • (DWH M (n + 1) θ s' - DWH M n θ s')‖ := norm_sum_le _ _
          _ = ∑ s', (M.P s a) s' * ‖DWH M (n + 1) θ s' - DWH M n θ s'‖ := by
              refine Finset.sum_congr rfl fun s' _ => ?_
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((M.P s a).nonneg s')]
          _ ≤ ∑ s', (M.P s a) s' * domSeqH A M.γ n :=
              Finset.sum_le_sum fun s' _ =>
                mul_le_mul_of_nonneg_left (ih s') ((M.P s a).nonneg s')
          _ = domSeqH A M.γ n := by
              rw [← Finset.sum_mul, (M.P s a).sum_eq_one, one_mul]
      calc ‖∑ a, (p (S := S) (A := A) s a θ) • (T (n + 1) a - T n a)‖
          ≤ ∑ a, ‖(p (S := S) (A := A) s a θ) • (T (n + 1) a - T n a)‖ := norm_sum_le _ _
        _ = ∑ a, p (S := S) (A := A) s a θ * ‖T (n + 1) a - T n a‖ := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (p_nonneg (S := S) (A := A) s a θ)]
        _ ≤ ∑ a, p (S := S) (A := A) s a θ * domSeqH A M.γ n :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (hinner a) (p_nonneg (S := S) (A := A) s a θ)
        _ = domSeqH A M.γ n := by rw [← Finset.sum_mul, p_sum_eq_one, one_mul]
    have hcomb := le_trans (norm_add_le _ _) (add_le_add hdgd hTd)
    have hgoal : M.γ * (2 * (Real.log (Fintype.card A) * M.γ ^ n) + domSeqH A M.γ n)
        ≤ domSeqH A M.γ (n + 1) := by
      unfold domSeqH
      have hgs : M.γ ^ (n + 1) = M.γ * M.γ ^ n := by rw [pow_succ]; ring
      rw [hgs]
      push_cast
      have hfac : (2 + 4 * Real.log (Fintype.card A)) * ((n:ℝ) + 1 + 1) * (M.γ * M.γ ^ n)
            - M.γ * (2 * (Real.log (Fintype.card A) * M.γ ^ n)
              + (2 + 4 * Real.log (Fintype.card A)) * ((n:ℝ) + 1) * M.γ ^ n)
          = (M.γ * M.γ ^ n) * (2 + 2 * Real.log (Fintype.card A)) := by ring
      nlinarith [hgn n, hγ₀, hL, mul_nonneg hγ₀ (hgn n)]
    calc M.γ * ‖(dg (S := S) (A := A) s (Q (n + 1)) θ - dg (S := S) (A := A) s (Q n) θ)
            + ((∑ a, (p (S := S) (A := A) s a θ) • T (n + 1) a)
              - ∑ a, (p (S := S) (A := A) s a θ) • T n a)‖
        ≤ M.γ * (2 * (Real.log (Fintype.card A) * M.γ ^ n) + domSeqH A M.γ n) :=
          mul_le_mul_of_nonneg_left hcomb hγ₀
      _ ≤ domSeqH A M.γ (n + 1) := hgoal
end Ent2

end Proofs
end PolicyGradient
