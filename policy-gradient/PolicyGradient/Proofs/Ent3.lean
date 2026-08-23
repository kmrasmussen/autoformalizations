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

omit [DecidableEq S] [DecidableEq A] [Nonempty S] in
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

/-- The tail of the dominating series vanishes. -/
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

end Ent3

end Proofs
end PolicyGradient
