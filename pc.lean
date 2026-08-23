import PolicyGradient.Proofs.Ent5
open Finset
namespace PolicyGradient.Proofs
section P
variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-- **Mei's Eqs. (534)–(536), per state.** `‖block(s)‖₂ ≥ d(s)·c·|ζ(s,b)|`
for every action `b`. -/
theorem blockNorm_ge (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (hτ : 0 ≤ τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (w : S → A → ℝ) (hw : ∀ s a, (π s) a = softmax (fun a' => w s a') a)
    (μ : Dist S) (c : ℝ) (hc : ∀ s a, c ≤ (π s) a) (hc0 : 0 ≤ c)
    (s : S) (b : A) :
    dinfDist M π μ s * (c * |zetaSoft M π τ w s b|)
      ≤ blockNorm M π τ μ s := by
  classical
  set ζ : A → ℝ := fun a => zetaSoft M π τ w s a with hζ
  set d : ℝ := dinfDist M π μ s with hd
  have hdnn : 0 ≤ d := by
    rw [hd]; unfold dinfDist
    exact Finset.sum_nonneg fun s₀ _ => mul_nonneg (μ.nonneg s₀) (dinf_nonneg M hγ₀ π s₀ s)
  -- gradBlock s a = d * hMul (π s) ζ a
  have hgb : ∀ a : A, gradBlock M π τ μ s a = d * hMul (π s) ζ a := by
    intro a
    unfold gradBlock
    rw [hd, pi_advSoft_eq_hMul M π τ hτ hr hγ₀ hγ₁ w hw s a]
  -- blockNorm = d * ‖H(π)ζ‖₂
  have hbn : blockNorm M π τ μ s = d * Real.sqrt (∑ a, hMul (π s) ζ a ^ 2) := by
    unfold blockNorm
    rw [Finset.sum_congr rfl (fun a _ => by rw [hgb a] : ∀ a ∈ (univ : Finset A),
      gradBlock M π τ μ s a ^ 2 = (d * hMul (π s) ζ a) ^ 2)]
    rw [Finset.sum_congr rfl (fun a _ => by ring : ∀ a ∈ (univ : Finset A),
      (d * hMul (π s) ζ a) ^ 2 = d ^ 2 * hMul (π s) ζ a ^ 2)]
    rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hdnn]
  -- Lemma 23
  have hcent : ∑ a, ζ a = 0 := sum_zetaSoft M π τ w s
  have hL23 : c * Real.sqrt (∑ a, ζ a ^ 2) ≤ Real.sqrt (∑ a, hMul (π s) ζ a ^ 2) :=
    norm_hMul_ge (π s) ζ hcent c (fun a => hc s a) hc0
  -- ℓ∞ ≤ ℓ2
  have hinf : |ζ b| ≤ Real.sqrt (∑ a, ζ a ^ 2) := abs_le_sqrt_sum_sq ζ b
  rw [hbn]
  refine mul_le_mul_of_nonneg_left ?_ hdnn
  calc c * |ζ b| ≤ c * Real.sqrt (∑ a, ζ a ^ 2) :=
        mul_le_mul_of_nonneg_left hinf hc0
    _ ≤ Real.sqrt (∑ a, hMul (π s) ζ a ^ 2) := hL23

/-- **Mei et al., Eq. (536)** — the per-state gradient lower bound, which is
exactly `soft_lojasiewicz_of_grad`'s `hgrad` hypothesis, now discharged.

`Z` here must be an attained value, not a free upper bound: taking
`Z s := |ζ_θ(s, b s)|` for any selector `b` gives the statement Mei uses with
`b s` chosen to attain `‖ζ_θ(s)‖_∞`. -/
theorem soft_grad_lower (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 ≤ τ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (w : S → A → ℝ) (hw : ∀ s a, (F.toPolicy θ s) a = softmax (fun a' => w s a') a)
    (μ : Dist S) (θ : E S A) (c : ℝ) (hc : ∀ s a, c ≤ (F.toPolicy θ s) a) (hc0 : 0 ≤ c)
    (b : S → A) :
    (1 / Real.sqrt (Fintype.card S))
        * ∑ s, dinfDist M (F.toPolicy θ) μ s
            * (c * |zetaSoft M (F.toPolicy θ) τ w s (b s)|)
      ≤ ‖fderiv ℝ (fun t => VsoftDist M (F.toPolicy t) τ μ) θ‖ := by
  classical
  have hSnn : (0:ℝ) ≤ 1 / Real.sqrt (Fintype.card S) := by positivity
  refine le_trans ?_ (sum_blockNorm_le_norm M F hF τ hτ hr hγ₀ hγ₁ μ θ)
  refine mul_le_mul_of_nonneg_left ?_ hSnn
  refine Finset.sum_le_sum fun s _ => ?_
  exact blockNorm_ge M (F.toPolicy θ) τ hτ hr hγ₀ hγ₁ w hw μ c hc hc0 s (b s)
end P
end PolicyGradient.Proofs
