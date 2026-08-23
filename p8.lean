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
  ring

/-- `‖x‖_∞ ≤ ‖x‖₂` for a finite vector, in the form needed: any single
coordinate's absolute value is at most the ℓ² norm. -/
theorem abs_le_sqrt_sum_sq (x : A → ℝ) (b : A) :
    |x b| ≤ Real.sqrt (∑ a, x a ^ 2) := by
  have hle : x b ^ 2 ≤ ∑ a, x a ^ 2 :=
    Finset.single_le_sum (f := fun a => x a ^ 2) (fun a _ => sq_nonneg _) (mem_univ b)
  have := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_sq_eq_abs] at this

/-! ### The test vector for Eq. (536)

Mei's Eqs. (530)–(532) split `‖∇‖₂` into per-state blocks and apply
Cauchy–Schwarz across states. The equivalent here — and the device the repo
already uses in `Proofs.sum_abs_adv_le_norm` — is to test the derivative against
a single explicit vector. To reach `∑_s d(s)·c·‖ζ(s)‖_∞` we take, at each state
`s`, the coordinate `b(s)` attaining `‖ζ_θ(s)‖_∞`, with a sign that aligns the
term. -/

/-- The signed one-coordinate-per-state test vector. -/
noncomputable def blockVec (b : S → A) (σ : S → ℝ) : E S A :=
  ∑ s : S, σ s • EuclideanSpace.single (s, b s) (1:ℝ)

/-- **The soft gradient tested against `blockVec`.** -/
theorem dVsoftDist_blockVec (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 ≤ τ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (θ : E S A) (b : S → A) (σ : S → ℝ) :
    dVsoftDist M (F.toPolicy θ) τ μ θ (blockVec b σ)
      = ∑ s : S, σ s * (dinfDist M (F.toPolicy θ) μ s
          * ((F.toPolicy θ s) (b s) * advSoft M (F.toPolicy θ) τ s (b s))) := by
  unfold blockVec
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, smul_eq_mul, dVsoftDist_single M F hF τ hτ hr hγ₀ hγ₁ μ θ s (b s)]

/-- **`‖blockVec‖ = √|S|`** when every sign has modulus one. -/
theorem norm_blockVec (b : S → A) (σ : S → ℝ) (hσ : ∀ s, |σ s| = 1) :
    ‖blockVec b σ‖ = Real.sqrt (Fintype.card S) := by
  unfold blockVec
  exact norm_testVec b σ hσ
end P
end PolicyGradient.Proofs
