import PolicyGradient.Proofs.Ent5
open Finset
namespace PolicyGradient.Proofs
section P
variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-- The per-state gradient block coefficient vector. -/
noncomputable def gradBlock (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (μ : Dist S)
    (s : S) (a : A) : ℝ :=
  dinfDist M π μ s * ((π s) a * advSoft M π τ s a)

/-- ℓ² norm of a per-state block. -/
noncomputable def blockNorm (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (μ : Dist S)
    (s : S) : ℝ :=
  Real.sqrt (∑ a, gradBlock M π τ μ s a ^ 2)

/-- The coordinate expansion of a one-state coefficient vector. -/
theorem stateVec_apply (c : A → ℝ) (s x : S) (b : A) :
    ((∑ a : A, c a • EuclideanSpace.single (s, a) (1:ℝ) : E S A)) (x, b)
      = if x = s then c b else 0 := by
  classical
  have hgen : ∀ u : Finset A,
      ((∑ a ∈ u, c a • EuclideanSpace.single (s, a) (1:ℝ) : E S A)) (x, b)
        = ∑ a ∈ u, (if ((x,b) : S × A) = ((s, a) : S × A) then c a else 0) := by
    intro u
    induction u using Finset.induction with
    | empty => simp
    | insert d t hd ih =>
        rw [Finset.sum_insert hd, Finset.sum_insert hd, ← ih]
        by_cases h : ((x, b) : S × A) = (s, d) <;>
          simp [PiLp.add_apply, PiLp.smul_apply, h]
  rw [hgen univ]
  by_cases hx : x = s
  · subst hx
    rw [Finset.sum_congr rfl (fun a _ => by
      by_cases h : b = a
      · subst h; simp
      · have : ¬(((x, b) : S × A) = ((x, a) : S × A)) := by
          intro hh; exact h (congrArg Prod.snd hh)
        simp [this, Ne.symm h] :
      ∀ a ∈ (univ : Finset A),
        (if ((x,b) : S × A) = ((x, a) : S × A) then c a else 0)
          = (if a = b then c a else 0))]
    rw [Finset.sum_ite_eq' univ b c]; simp
  · have hall : ∀ a : A, ¬(((x,b) : S × A) = ((s, a) : S × A)) := by
      intro a h; exact hx (congrArg Prod.fst h)
    simp [hall, hx]

/-- The normalized per-state direction vector. -/
noncomputable def dirVec (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (μ : Dist S)
    (s : S) : E S A :=
  (blockNorm M π τ μ s)⁻¹ •
    (∑ a : A, gradBlock M π τ μ s a • EuclideanSpace.single (s, a) (1:ℝ) : E S A)

/-- Coordinates of `dirVec`. -/
theorem dirVec_apply (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (μ : Dist S)
    (s x : S) (b : A) :
    (dirVec M π τ μ s) (x, b)
      = if x = s then (blockNorm M π τ μ s)⁻¹ * gradBlock M π τ μ s b else 0 := by
  unfold dirVec
  rw [PiLp.smul_apply, smul_eq_mul, stateVec_apply]
  by_cases hx : x = s <;> simp [hx]

/-- **`‖dirVec s‖ ≤ 1`**, with equality unless the block vanishes. -/
theorem norm_dirVec_le (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (μ : Dist S)
    (s : S) : ‖dirVec M π τ μ s‖ ≤ 1 := by
  classical
  set N : ℝ := blockNorm M π τ μ s with hN
  have hNnn : 0 ≤ N := Real.sqrt_nonneg _
  have hN2 : N ^ 2 = ∑ a, gradBlock M π τ μ s a ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)
  rw [EuclideanSpace.norm_eq]
  have hcoord : ∀ p : S × A, ‖(dirVec M π τ μ s) p‖ ^ 2
      = if p.1 = s then (N⁻¹ * gradBlock M π τ μ s p.2) ^ 2 else 0 := by
    rintro ⟨x, b⟩
    rw [dirVec_apply]
    by_cases hx : x = s
    · simp [hx, Real.norm_eq_abs, sq_abs]
    · simp [hx]
  rw [Finset.sum_congr rfl (fun p _ => hcoord p), Fintype.sum_prod_type]
  have hinner : ∑ x : S, ∑ b : A,
      (if x = s then (N⁻¹ * gradBlock M π τ μ s b) ^ 2 else 0)
      = ∑ b : A, (N⁻¹ * gradBlock M π τ μ s b) ^ 2 := by
    rw [Finset.sum_congr rfl (fun x _ => by
      by_cases hx : x = s <;> simp [hx] :
      ∀ x ∈ (univ : Finset S),
        (∑ b : A, (if x = s then (N⁻¹ * gradBlock M π τ μ s b) ^ 2 else 0))
        = if x = s then ∑ b : A, (N⁻¹ * gradBlock M π τ μ s b) ^ 2 else 0)]
    rw [Finset.sum_ite_eq' univ s (fun _ => ∑ b : A, (N⁻¹ * gradBlock M π τ μ s b) ^ 2)]
    simp
  rw [hinner]
  have hfact : ∑ b : A, (N⁻¹ * gradBlock M π τ μ s b) ^ 2
      = N⁻¹ ^ 2 * ∑ b : A, gradBlock M π τ μ s b ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hfact, ← hN2]
  by_cases hz : N = 0
  · simp [hz]
  · have hNpos : 0 < N := lt_of_le_of_ne hNnn (Ne.symm hz)
    rw [show N⁻¹ ^ 2 * N ^ 2 = 1 by field_simp]
    simp
end P
end PolicyGradient.Proofs
