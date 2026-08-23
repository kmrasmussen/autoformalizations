import PolicyGradient.Proofs.Ent5
open Finset
namespace PolicyGradient.Proofs
section P
variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-- Testing the soft gradient against `dirVec s` returns `blockNorm s`. -/
theorem dVsoftDist_dirVec (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 ≤ τ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (θ : E S A) (s : S) :
    dVsoftDist M (F.toPolicy θ) τ μ θ (dirVec M (F.toPolicy θ) τ μ s)
      = blockNorm M (F.toPolicy θ) τ μ s := by
  classical
  set π : Policy S A := F.toPolicy θ with hπ
  set N : ℝ := blockNorm M π τ μ s with hN
  have hNnn : 0 ≤ N := Real.sqrt_nonneg _
  have hN2 : N ^ 2 = ∑ a, gradBlock M π τ μ s a ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)
  unfold dirVec
  rw [map_smul, smul_eq_mul, map_sum]
  have hcoef : ∀ a : A,
      dVsoftDist M π τ μ θ (gradBlock M π τ μ s a • EuclideanSpace.single (s, a) (1:ℝ))
      = gradBlock M π τ μ s a * gradBlock M π τ μ s a := by
    intro a
    rw [map_smul, smul_eq_mul, dVsoftDist_single M F hF τ hτ hr hγ₀ hγ₁ μ θ s a]
    rfl
  rw [Finset.sum_congr rfl (fun a _ => hcoef a)]
  have hsq : ∑ a, gradBlock M π τ μ s a * gradBlock M π τ μ s a
      = ∑ a, gradBlock M π τ μ s a ^ 2 :=
    Finset.sum_congr rfl fun a _ => by ring
  rw [hsq, ← hN2]
  by_cases hz : N = 0
  · rw [hz]; simp
  · have hNpos : 0 < N := lt_of_le_of_ne hNnn (Ne.symm hz)
    rw [pow_two]
    field_simp
    rw [hN]
    exact div_self hz

/-- The aligned test vector of Eq. (532). -/
noncomputable def alignVec (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (μ : Dist S) :
    E S A :=
  (1 / Real.sqrt (Fintype.card S)) • ∑ s : S, dirVec M π τ μ s

/-- **`‖alignVec‖ ≤ 1`.** The per-state directions live on disjoint coordinate
blocks, so their squared norms simply add; each is at most `1`, giving
`‖∑_s dirVec s‖ ≤ √S`, and the `1/√S` normalizes. -/
theorem norm_alignVec_le (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (μ : Dist S) :
    ‖alignVec M π τ μ‖ ≤ 1 := by
  classical
  have hScard : (0:ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsq : (0:ℝ) < Real.sqrt (Fintype.card S) := Real.sqrt_pos.mpr hScard
  -- coordinates of the sum
  have hcoord : ∀ (x : S) (b : A),
      (∑ s : S, dirVec M π τ μ s) (x, b)
        = (blockNorm M π τ μ x)⁻¹ * gradBlock M π τ μ x b := by
    intro x b
    have hgen : ∀ u : Finset S,
        ((∑ s ∈ u, dirVec M π τ μ s : E S A)) (x, b)
          = ∑ s ∈ u, (if x = s then
              (blockNorm M π τ μ s)⁻¹ * gradBlock M π τ μ s b else 0) := by
      intro u
      induction u using Finset.induction with
      | empty => simp
      | insert d t hd ih =>
          rw [Finset.sum_insert hd, Finset.sum_insert hd, ← ih, PiLp.add_apply,
            dirVec_apply]
    rw [hgen univ, Finset.sum_ite_eq univ x
      (fun s => (blockNorm M π τ μ s)⁻¹ * gradBlock M π τ μ s b)]
    simp
  -- norm of the sum
  have hnormsum : ‖(∑ s : S, dirVec M π τ μ s : E S A)‖ ≤ Real.sqrt (Fintype.card S) := by
    rw [EuclideanSpace.norm_eq]
    have hterm : ∀ p : S × A, ‖(∑ s : S, dirVec M π τ μ s) p‖ ^ 2
        = ((blockNorm M π τ μ p.1)⁻¹ * gradBlock M π τ μ p.1 p.2) ^ 2 := by
      rintro ⟨x, b⟩
      rw [hcoord x b]
      simp only [Real.norm_eq_abs]
      rw [sq_abs]
    rw [Finset.sum_congr rfl (fun p _ => hterm p), Fintype.sum_prod_type]
    refine Real.sqrt_le_sqrt ?_
    have hrow : ∀ x : S,
        ∑ b : A, ((blockNorm M π τ μ x)⁻¹ * gradBlock M π τ μ x b) ^ 2 ≤ 1 := by
      intro x
      have hNnn : 0 ≤ blockNorm M π τ μ x := Real.sqrt_nonneg _
      have hN2 : blockNorm M π τ μ x ^ 2 = ∑ a, gradBlock M π τ μ x a ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)
      have hfact : ∑ b : A, ((blockNorm M π τ μ x)⁻¹ * gradBlock M π τ μ x b) ^ 2
          = (blockNorm M π τ μ x)⁻¹ ^ 2 * ∑ b : A, gradBlock M π τ μ x b ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [hfact, ← hN2]
      by_cases hz : blockNorm M π τ μ x = 0
      · rw [hz]; simp
      · rw [show (blockNorm M π τ μ x)⁻¹ ^ 2 * blockNorm M π τ μ x ^ 2 = 1 by
          field_simp]
    calc ∑ x : S, ∑ b : A, ((blockNorm M π τ μ x)⁻¹ * gradBlock M π τ μ x b) ^ 2
        ≤ ∑ _x : S, (1:ℝ) := Finset.sum_le_sum fun x _ => hrow x
      _ = (Fintype.card S : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  unfold alignVec
  rw [norm_smul, Real.norm_eq_abs]
  have habs : |1 / Real.sqrt (Fintype.card S)| = 1 / Real.sqrt (Fintype.card S) :=
    abs_of_nonneg (by positivity)
  rw [habs]
  rw [div_mul_eq_mul_div, one_mul, div_le_one hsq]
  exact hnormsum

/-- **Mei's Eq. (532).** `(1/√S)·∑_s ‖∂Ṽ/∂θ(s,·)‖₂ ≤ ‖∇Ṽ‖₂`. -/
theorem sum_blockNorm_le_norm (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 ≤ τ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (θ : E S A) :
    (1 / Real.sqrt (Fintype.card S)) * ∑ s, blockNorm M (F.toPolicy θ) τ μ s
      ≤ ‖fderiv ℝ (fun t => VsoftDist M (F.toPolicy t) τ μ) θ‖ := by
  classical
  set π : Policy S A := F.toPolicy θ with hπ
  have hfd := hasFDerivAt_VsoftDist M F hF τ hτ hr hγ₀ hγ₁ μ θ
  rw [hfd.fderiv]
  set L := dVsoftDist M π τ μ θ with hL
  set v : E S A := alignVec M π τ μ with hv
  have hLv : L v = (1 / Real.sqrt (Fintype.card S)) * ∑ s, blockNorm M π τ μ s := by
    rw [hL, hv]
    unfold alignVec
    rw [map_smul, smul_eq_mul, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun s _ =>
      dVsoftDist_dirVec M F hF τ hτ hr hγ₀ hγ₁ μ θ s)
  calc (1 / Real.sqrt (Fintype.card S)) * ∑ s, blockNorm M π τ μ s
      = L v := hLv.symm
    _ ≤ |L v| := le_abs_self _
    _ = ‖L v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
    _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left (norm_alignVec_le M π τ μ) (norm_nonneg _)
    _ = ‖L‖ := mul_one _
end P
end PolicyGradient.Proofs
