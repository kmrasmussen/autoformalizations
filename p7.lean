import PolicyGradient.Proofs.Ent5
open Finset
namespace PolicyGradient.Proofs
section P
variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

-- Plan for Eq 536:
--  ‖∇‖₂ ≥ (1/√S) ∑_s ‖block(s)‖₂        [Cauchy-Schwarz across states, Eq 532]
--  ‖block(s)‖₂ = d(s)·‖H(π)ζ(s)‖₂       [Lemma 10]
--  ‖H(π)ζ(s)‖₂ ≥ c·‖ζ(s)‖₂ ≥ c·‖ζ(s)‖_∞ [Lemma 23 + ℓ∞ ≤ ℓ2]
-- Step 1: identify block coords.  ∂Ṽ/∂θ(s,a) = d(s)·π(a|s)·Ã(s,a)
-- and π(a|s)·Ã(s,a) = hMul (π s) (ζ(s,·)) a?  Check: hMul π x a = π_a(x_a - ⟨π,x⟩).
-- With x = ζ(s,·): ⟨π,ζ⟩ = ∑π ζ. And π_a Ã_a = π_a(ζ_a + K(s)) where K const.
-- ∑_a π_a Ã_a = 0  ⟹  ⟨π,ζ⟩ + K = 0 ⟹ K = -⟨π,ζ⟩.
-- So π_a Ã_a = π_a(ζ_a - ⟨π,ζ⟩) = hMul (π s) ζ a.   EXACTLY.
theorem pi_advSoft_eq_hMul (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (hτ : 0 ≤ τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (w : S → A → ℝ) (hw : ∀ s a, (π s) a = softmax (fun a' => w s a') a)
    (s : S) (a : A) :
    (π s) a * advSoft M π τ s a = hMul (π s) (fun a' => zetaSoft M π τ w s a') a := by
  unfold hMul
  have hK : ∀ b : A, advSoft M π τ s b - zetaSoft M π τ w s b
      = advSoft M π τ s a - zetaSoft M π τ w s a := by
    intro b
    rw [advSoft_sub_zetaSoft M π τ w hw s b, advSoft_sub_zetaSoft M π τ w hw s a]
  set K : ℝ := advSoft M π τ s a - zetaSoft M π τ w s a with hKdef
  have hz : ∑ b, (π s) b * advSoft M π τ s b = 0 :=
    sum_advSoft_self M π τ hτ hr hγ₀ hγ₁ s
  have hexp : ∑ b, (π s) b * zetaSoft M π τ w s b = -K := by
    have : ∀ b : A, (π s) b * zetaSoft M π τ w s b
        = (π s) b * advSoft M π τ s b - (π s) b * K := by
      intro b
      have h := hK b
      have hzb : zetaSoft M π τ w s b = advSoft M π τ s b - K := by linarith [h]
      rw [hzb]; ring
    rw [Finset.sum_congr rfl (fun b _ => this b), Finset.sum_sub_distrib, hz,
      ← Finset.sum_mul, (π s).sum_eq_one]
    ring
  rw [hexp]
  have : advSoft M π τ s a = zetaSoft M π τ w s a + K := by rw [hKdef]; ring
  rw [this]; ring

/-- `ζ_θ(s,·)` is uniform-centered: `∑_a ζ(s,a) = 0`. -/
theorem sum_zetaSoft (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ)
    (w : S → A → ℝ) (s : S) :
    ∑ a, zetaSoft M π τ w s a = 0 := by
  unfold zetaSoft
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hK : (0:ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  field_simp

/-- `‖x‖_∞ ≤ ‖x‖₂` for a finite vector, in the form needed: any single
coordinate's absolute value is at most the ℓ² norm. -/
theorem abs_le_sqrt_sum_sq (x : A → ℝ) (b : A) :
    |x b| ≤ Real.sqrt (∑ a, x a ^ 2) := by
  have hle : x b ^ 2 ≤ ∑ a, x a ^ 2 :=
    Finset.single_le_sum (f := fun a => x a ^ 2) (fun a _ => sq_nonneg _) (mem_univ b)
  have := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_sq_eq_abs] at this
end P
end PolicyGradient.Proofs
