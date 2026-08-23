
/-! ### 3b. Instantiating the barrier at entropy-regularized softmax ascent -/

section Lemma16Main

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

omit [Nonempty S] [Nonempty A] in
/-- A gradient's coordinate is the derivative applied to the coordinate vector.
(Local copy of `G9b.gradient_coord`, which is not in this file's import chain.) -/
theorem grad_coord (f : E S A → ℝ) (θ : E S A) (p : S × A) :
    (gradient f θ) p = fderiv ℝ f θ (EuclideanSpace.single p (1:ℝ)) := by
  have h := inner_gradient_left (𝕜 := ℝ) (f := f) (x := θ)
      (y := (EuclideanSpace.single p (1:ℝ) : E S A))
  rw [← h, EuclideanSpace.inner_single_right]
  simp

/-- **Lemma 10 in coordinates, on the gradient (not the `fderiv`).**

`∂Ṽ^{π_θ}(μ)/∂θ(s,a) = d^{π_θ}_μ(s)·π_θ(a|s)·Ã^{π_θ}(s,a)`. -/
theorem gradient_VsoftDist_coord (M : FiniteMDP S A) (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 ≤ τ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (θ : E S A) (s : S) (a : A) :
    (gradient (fun w => VsoftDist M (F.toPolicy w) τ μ) θ) (s, a)
      = dinfDist M (F.toPolicy θ) μ s
        * ((F.toPolicy θ s) a * advSoft M (F.toPolicy θ) τ s a) := by
  rw [grad_coord]
  rw [(hasFDerivAt_VsoftDist M F hF τ hτ hr hγ₀ hγ₁ μ θ).fderiv]
  exact dVsoftDist_single M F hF τ hτ hr hγ₀ hγ₁ μ θ s a

/-- `d^π_μ(s) ≤ 1/(1−γ)`. -/
theorem dinfDist_le_one_div (M : FiniteMDP S A) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (μ : Dist S) (s : S) : dinfDist M π μ s ≤ 1 / (1 - M.γ) := by
  unfold dinfDist
  calc ∑ s₀, μ s₀ * dinf M π s₀ s ≤ ∑ s₀, μ s₀ * (1 / (1 - M.γ)) :=
        Finset.sum_le_sum fun s₀ _ =>
          mul_le_mul_of_nonneg_left (dinf_le_one_div M hγ₀ hγ₁ π s₀ s) (μ.nonneg s₀)
    _ = 1 / (1 - M.γ) := by rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]

end Lemma16Main
