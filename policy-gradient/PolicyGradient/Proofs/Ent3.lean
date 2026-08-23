/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import PolicyGradient.Proofs.Ent2

/-!
# Ent3 — Mei et al. Lemma 14: passing the entropy ladder to the limit

**VERBATIM** (Mei et al., *On the Global Convergence Rates of Softmax Policy
Gradient Methods*, arXiv:2005.06392, Lemma 14):

> **Lemma 14 (Smoothness).** `ℍ(ρ, π_θ)` is `(4 + 8 log A)/(1 − γ)³`-smooth,
> where `A = |𝒜|` is the total number of actions.

`Proofs/Ent2.lean` proved the finite-horizon half of this: the derivative map
`DWH M n · s` of the horizon-`n` discounted entropy `WH M n · s` is globally
`entBeta`-Lipschitz, **uniformly in the horizon `n`** (`DWH_lipschitz`), with

  `entBeta A γ = (entL A + 12 log A)/(1−γ)³ = (2 + 1/e + 17 log A)/(1−γ)³`.

This file does the limit-passing step, mirroring `Proofs.g7b_smoothness_proof`
(the unregularized analogue) in five moves:

1. `Hinc`/`Hinf` — telescope `DWH` into a series of increments and sum it;
   `norm_DWH_succ_sub` dominates the increments by the summable `domSeqH`.
2. `norm_Hinf_sub_DWH_le` — a tail bound **independent of `θ` and `s`**.
3. `tendstoUniformly_DWH` — hence uniform convergence of `DWH n · s`.
4. `WH_tendsto_discEntropy` — the values converge to Mei's `ℍ`, via the
   identification of `WH n` with the `n`-th partial sum of the zero-reward,
   `τ = 1` soft return (`WH_eq_sum_softStepReward`). With 1 + 3,
   `hasFDerivAt_of_tendstoUniformly` gives `HasFDerivAt (ℍ ∘ π_·) (Hinf …)`.
5. `Hinf_lipschitz` + `norm_fderiv_le_of_lip'` — the Lipschitz constant is
   inherited by `le_of_tendsto` and converted into the second-derivative bound.

## ⚠ The constant

The constant obtained is **`entBeta = (2 + 1/e + 17 log A)/(1−γ)³`**, not Mei's
`(4 + 8 log A)/(1−γ)³`. The two are incomparable: this constant is *sharper* in
the additive term (`2 + 1/e ≈ 2.368` vs `4`) and *weaker* in the `log A`
coefficient (`17` vs `8`). The gap is entirely inherited from `Ent2`, and is
documented there: `entL`'s `5 log A` where Mei's Eq. (469) claims `3(1+log A)`,
plus the crude `12 log A` slack taken in the `DWH_lipschitz` fixed-point check.
Every inequality on the route is proved; nothing is approximated. Following the
brief, the statement below reports the constant that was actually obtained
rather than asserting Mei's.
-/

open Finset

namespace PolicyGradient
namespace Proofs

section Ent3

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

variable (M : FiniteMDP S A)

/-! ### 1. The telescoped limit of the entropy gradients -/

/-- The `k`-th horizon increment of the entropy gradient. -/
noncomputable def Hinc (k : ℕ) (θ : E S A) (s : S) : E S A →L[ℝ] ℝ :=
  DWH M (k + 1) θ s - DWH M k θ s

theorem domSeqH_nonneg (hγ₀ : 0 ≤ M.γ) (k : ℕ) : 0 ≤ domSeqH A M.γ k := by
  have hL := log_card_nonneg (A := A)
  have : (0:ℝ) ≤ M.γ ^ k := pow_nonneg hγ₀ k
  unfold domSeqH
  positivity

theorem norm_Hinc_le (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (k : ℕ) (θ : E S A) (s : S) :
    ‖Hinc M k θ s‖ ≤ domSeqH A M.γ k :=
  norm_DWH_succ_sub M hγ₀ hγ₁ k θ s

theorem summable_Hinc (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (θ : E S A) (s : S) :
    Summable (fun k => Hinc M k θ s) :=
  Summable.of_norm_bounded (summable_domSeqH M hγ₀ hγ₁)
    (fun k => norm_Hinc_le M hγ₀ hγ₁ k θ s)

/-- The gradient of the infinite-horizon discounted entropy: the telescoped
limit of the finite-horizon gradients. -/
noncomputable def Hinf (θ : E S A) (s : S) : E S A →L[ℝ] ℝ :=
  ∑' k, Hinc M k θ s

omit [DecidableEq A] in
theorem DWH_eq_partial (n : ℕ) (θ : E S A) (s : S) :
    DWH M n θ s = ∑ k ∈ Finset.range n, Hinc M k θ s := by
  induction n with
  | zero => simp [DWH_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold Hinc
    abel

/-! ### 2. The uniform tail bound -/

/-- **Uniform tail bound.** `‖Hinf − DWH n‖` is bounded by a number depending
only on `n` — not on `θ` and not on `s`. -/
theorem norm_Hinf_sub_DWH_le (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (n : ℕ) (θ : E S A) (s : S) :
    ‖Hinf M θ s - DWH M n θ s‖ ≤ ∑' k, domSeqH A M.γ (k + n) := by
  have hsum := summable_Hinc M hγ₀ hγ₁ θ s
  have hsplit : (∑ k ∈ Finset.range n, Hinc M k θ s) + ∑' k, Hinc M (k + n) θ s
      = ∑' k, Hinc M k θ s := hsum.sum_add_tsum_nat_add n
  have hdom : Summable (domSeqH A M.γ) := summable_domSeqH M hγ₀ hγ₁
  have hdomshift : Summable (fun k => domSeqH A M.γ (k + n)) :=
    hdom.comp_injective (add_left_injective n)
  have heq : Hinf M θ s - DWH M n θ s = ∑' k, Hinc M (k + n) θ s := by
    rw [Hinf, DWH_eq_partial, ← hsplit]; abel
  rw [heq]
  have hnb : Summable (fun k => ‖Hinc M (k + n) θ s‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _)
      (fun k => norm_Hinc_le M hγ₀ hγ₁ (k + n) θ s) hdomshift
  calc ‖∑' k, Hinc M (k + n) θ s‖ ≤ ∑' k, ‖Hinc M (k + n) θ s‖ := norm_tsum_le_tsum_norm hnb
    _ ≤ ∑' k, domSeqH A M.γ (k + n) :=
        hnb.tsum_le_tsum (fun k => norm_Hinc_le M hγ₀ hγ₁ (k + n) θ s) hdomshift

omit [DecidableEq S] [DecidableEq A] [Nonempty S] [Nonempty A] in
theorem tendsto_domTailH (_hγ₀ : 0 ≤ M.γ) (_hγ₁ : M.γ < 1) :
    Filter.Tendsto (fun n => ∑' k, domSeqH A M.γ (k + n)) Filter.atTop (nhds 0) :=
  tendsto_sum_nat_add (domSeqH A M.γ)

/-! ### 3. Uniform convergence of the finite-horizon gradients -/

/-- **The finite-horizon entropy gradients converge uniformly in `θ`.** -/
theorem tendstoUniformly_DWH (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) :
    TendstoUniformly (fun n (θ : E S A) => DWH M n θ s) (fun θ => Hinf M θ s)
      Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_domTailH M hγ₀ hγ₁)) ε hε
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn θ => ?_⟩
  have h1 : |∑' k, domSeqH A M.γ (k + n)| < ε := by
    simpa [Real.dist_eq] using hN n hn
  have h2 : dist (Hinf M θ s) (DWH M n θ s) ≤ ∑' k, domSeqH A M.γ (k + n) := by
    rw [dist_eq_norm]
    exact norm_Hinf_sub_DWH_le M hγ₀ hγ₁ n θ s
  calc dist (Hinf M θ s) (DWH M n θ s) ≤ ∑' k, domSeqH A M.γ (k + n) := h2
    _ ≤ |∑' k, domSeqH A M.γ (k + n)| := le_abs_self _
    _ < ε := h1


/-! ### 4. The values converge to Mei's `ℍ`

`WH M n · s` is the `n`-th partial sum of the zero-reward, `τ = 1` soft return,
whose total is `discEntropy` by `discEntropy_eq_VsoftDisc`. -/

/-- The zero-reward MDP whose `τ = 1` soft value is Mei's `ℍ`
(`discEntropy_eq_VsoftDisc`). -/
noncomputable def zeroM (M : FiniteMDP S A) : FiniteMDP S A :=
  { P := M.P, r := fun _ _ => 0, γ := M.γ }

@[simp] theorem zeroM_γ : (zeroM M).γ = M.γ := rfl
@[simp] theorem zeroM_P (s : S) (a : A) : (zeroM M).P s a = M.P s a := rfl
@[simp] theorem zeroM_r (s : S) (a : A) : (zeroM M).r s a = 0 := rfl

omit [DecidableEq A] [Nonempty S] [Nonempty A] in
theorem softRbar_zeroM (π : Policy S A) (s : S) :
    softRbar (zeroM M) π 1 s = entropy (π s) := by
  unfold softRbar zeroM
  simp

/-- The entropy rung is the soft per-state reward of the induced policy. -/
theorem hEnt_eq_softRbar (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (θ : E S A) (s : S) :
    hEnt (S := S) (A := A) s θ = softRbar (zeroM M) (F.toPolicy θ) 1 s := by
  rw [softRbar_zeroM]
  unfold hEnt entropy
  refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)
  rw [hF θ s a]

/-- **`WH n` is the `n`-th partial sum of the discounted-entropy series.**

The `V_eq_sum_stepReward` argument, transplanted to the soft return. -/
theorem WH_eq_sum_softStepReward (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (n : ℕ) (θ : E S A) (s₀ : S) :
    WH M n θ s₀
      = ∑ t ∈ Finset.range n, softStepReward (zeroM M) (F.toPolicy θ) 1 t s₀ := by
  set π : Policy S A := F.toPolicy θ with hπ
  induction n generalizing s₀ with
  | zero => simp
  | succ n ih =>
    rw [WH_succ, Finset.sum_range_succ', add_comm]
    congr 1
    · -- the tail
      have hp : ∀ (a : A) (s : S), p (S := S) (A := A) s a θ = (π s) a := by
        intro a s; rw [hπ, hF θ s a]; rfl
      have hstep : ∀ (f : S → ℝ),
          ∑ a, p (S := S) (A := A) s₀ a θ * ∑ s', (M.P s₀ a) s' * f s'
            = ∑ s', step (zeroM M) π s₀ s' * f s' := by
        intro f
        rw [step_expect_eq (zeroM M) π f s₀]
        exact Finset.sum_congr rfl fun a _ => by rw [hp a s₀]; rfl
      calc M.γ * ∑ a, p (S := S) (A := A) s₀ a θ * ∑ s', (M.P s₀ a) s' * WH M n θ s'
          = M.γ * ∑ s', step (zeroM M) π s₀ s' * WH M n θ s' := by rw [hstep]
        _ = M.γ * ∑ s', step (zeroM M) π s₀ s'
              * ∑ t ∈ Finset.range n, softStepReward (zeroM M) π 1 t s' := by
            exact congrArg _ (Finset.sum_congr rfl fun s' _ => by rw [ih s'])
        _ = M.γ * ∑ t ∈ Finset.range n,
              ∑ s', step (zeroM M) π s₀ s' * softStepReward (zeroM M) π 1 t s' := by
            refine congrArg _ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s' _ => Finset.mul_sum _ _ _
        _ = ∑ t ∈ Finset.range n, (zeroM M).γ
              * ∑ s', step (zeroM M) π s₀ s' * softStepReward (zeroM M) π 1 t s' := by
            rw [Finset.mul_sum]; rfl
        _ = ∑ t ∈ Finset.range n, softStepReward (zeroM M) π 1 (t + 1) s₀ :=
            Finset.sum_congr rfl fun t _ => (softStepReward_succ (zeroM M) π 1 t s₀).symm
    · -- the `t = 0` term
      rw [hEnt_eq_softRbar M F hF θ s₀, ← hπ]
      unfold softStepReward
      simp [visit]

/-- **`WH n θ s → ℍ(s, π_θ)`.** -/
theorem WH_tendsto_discEntropy (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (θ : E S A) (s₀ : S) :
    Filter.Tendsto (fun n => WH M n θ s₀) Filter.atTop
      (nhds (discEntropy M (F.toPolicy θ) s₀)) := by
  have hr : ∀ s a, |(zeroM M).r s a| ≤ 1 := by intro s a; simp
  have hsum := summable_softStepReward (zeroM M) (F.toPolicy θ) 1 zero_le_one hr
    (by simpa using hγ₀) (by simpa using hγ₁) s₀
  have h := hsum.hasSum.tendsto_sum_nat
  rw [discEntropy_eq_VsoftDisc M (F.toPolicy θ) s₀]
  have hV : VsoftDisc { P := M.P, r := fun _ _ => 0, γ := M.γ } (F.toPolicy θ) 1 s₀
      = ∑' t, softStepReward (zeroM M) (F.toPolicy θ) 1 t s₀ := rfl
  rw [hV]
  refine h.congr (fun n => ?_)
  exact (WH_eq_sum_softStepReward M F hF n θ s₀).symm

/-! ### 5. The infinite-horizon derivative and its Lipschitz constant -/

/-- **`Hinf` is the derivative of Mei's `ℍ`.**

`hasFDerivAt_of_tendstoUniformly`: the finite-horizon derivatives `DWH n`
converge uniformly (step 3) and the values converge pointwise (step 4). -/
theorem hasFDeriv_discEntropy (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (θ : E S A) (s₀ : S) :
    HasFDerivAt (fun t : E S A => discEntropy M (F.toPolicy t) s₀) (Hinf M θ s₀) θ :=
  hasFDerivAt_of_tendstoUniformly
    (f := fun n (t : E S A) => WH M n t s₀)
    (f' := fun n (t : E S A) => DWH M n t s₀)
    (g := fun t : E S A => discEntropy M (F.toPolicy t) s₀)
    (g' := fun t : E S A => Hinf M t s₀)
    (tendstoUniformly_DWH M hγ₀ hγ₁ s₀)
    (fun n x => hasFDeriv_WH M n x s₀)
    (fun x => WH_tendsto_discEntropy M F hF hγ₀ hγ₁ x s₀) θ

/-- **The gradient map of `ℍ` is `entBeta`-Lipschitz**, inherited from the
uniform-in-`n` finite-horizon bound `DWH_lipschitz` by `le_of_tendsto`. -/
theorem Hinf_lipschitz (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (θ₁ θ₂ : E S A) (s : S) :
    ‖Hinf M θ₁ s - Hinf M θ₂ s‖ ≤ entBeta (A := A) M.γ * ‖θ₁ - θ₂‖ := by
  have hlim₁ : Filter.Tendsto (fun n => DWH M n θ₁ s) Filter.atTop (nhds (Hinf M θ₁ s)) := by
    simpa using (tendstoUniformly_DWH M hγ₀ hγ₁ s).tendsto_at (x := θ₁)
  have hlim₂ : Filter.Tendsto (fun n => DWH M n θ₂ s) Filter.atTop (nhds (Hinf M θ₂ s)) := by
    simpa using (tendstoUniformly_DWH M hγ₀ hγ₁ s).tendsto_at (x := θ₂)
  have hcont : Filter.Tendsto (fun n => ‖DWH M n θ₁ s - DWH M n θ₂ s‖) Filter.atTop
      (nhds ‖Hinf M θ₁ s - Hinf M θ₂ s‖) := (hlim₁.sub hlim₂).norm
  exact le_of_tendsto hcont
    (Filter.Eventually.of_forall (fun n => DWH_lipschitz M hγ₀ hγ₁ n θ₁ θ₂ s))

/-! ### Mei Lemma 14 -/

/-- **Mei et al. (arXiv:2005.06392), Lemma 14 — smoothness of the discounted
entropy.**

**VERBATIM:**

> **Lemma 14 (Smoothness).** `ℍ(ρ, π_θ)` is `(4 + 8 log A)/(1 − γ)³`-smooth,
> where `A = |𝒜|` is the total number of actions.

Stated in `g7b_smoothness_proof`'s shape: no second derivative is constructed.
`hasFDeriv_discEntropy` identifies the gradient map of
`θ ↦ ℍ(s₀, π_θ)` as `Hinf`, `Hinf_lipschitz` shows that map is globally
`entBeta`-Lipschitz, and `norm_fderiv_le_of_lip'` turns the global Lipschitz
estimate into the bound on `fderiv (fderiv ℍ)` — vacuously true wherever the
second derivative fails to exist, since Mathlib's `fderiv` is then `0`.

**Constant.** The bound obtained is

  `entBeta A γ = (2 + 1/e + 17 log A)/(1−γ)³`,

**not** Mei's `(4 + 8 log A)/(1−γ)³`. The two are incomparable: sharper in the
additive term (`2 + 1/e ≈ 2.368 < 4`), weaker in the `log A` coefficient
(`17 > 8`). Both `(1−γ)⁻³` powers agree. The gap is inherited entirely from
`Ent2` and documented there — `entL`'s `5 log A` versus Mei's Eq. (469)
`3(1 + log A)`, plus the `12 log A` slack taken in the `DWH_lipschitz`
fixed-point check in exchange for a one-line verification. No inequality on
the route is an approximation. Per the brief, the discrepancy is reported
rather than papered over. -/
theorem discEntropy_smooth (M : FiniteMDP S A)
    (F : VecPolicy S A (EuclideanSpace ℝ (S × A)))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (θ : EuclideanSpace ℝ (S × A)) (s₀ : S) :
    ‖fderiv ℝ (fun t => fderiv ℝ (fun u => discEntropy M (F.toPolicy u) s₀) t) θ‖
      ≤ entBeta (A := A) M.γ := by
  have hpos : 0 < 1 - M.γ := by linarith
  have hβ : (0:ℝ) ≤ entBeta (A := A) M.γ := by
    have hLn := entL_nonneg (A := A)
    have hL := log_card_nonneg (A := A)
    unfold entBeta
    positivity
  have hfun : (fun t : E S A => fderiv ℝ (fun u : E S A => discEntropy M (F.toPolicy u) s₀) t)
      = fun t : E S A => Hinf M t s₀ :=
    funext fun t => (hasFDeriv_discEntropy M F hF hγ₀ hγ₁ t s₀).fderiv
  rw [hfun]
  exact norm_fderiv_le_of_lip' ℝ hβ
    (Filter.Eventually.of_forall (fun x => Hinf_lipschitz M hγ₀ hγ₁ x θ s₀))
end Ent3

end Proofs
end PolicyGradient
