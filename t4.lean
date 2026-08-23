import PolicyGradient.Proofs.Ent4
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Constructions

open MeasureTheory ProbabilityTheory Finset

noncomputable def toPMF {A : Type*} [Fintype A] (p : PolicyGradient.Dist A) : PMF A :=
  PMF.ofFintype (fun a => ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => p.nonneg a), p.sum_eq_one]; simp)

variable {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem int_eq (p : PolicyGradient.Dist A) (f : A → ℝ) :
    ∫ a, f a ∂((toPMF p).toMeasure) = ∑ a, p a * f a := by
  rw [PMF.integral_eq_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [toPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (p.nonneg a), smul_eq_mul]

example (p : PolicyGradient.Dist A) (δ : A → ℝ) (a b : ℝ) (hab : ∀ x, δ x ∈ Set.Icc a b) :
    Real.log (∑ x, p x * Real.exp (δ x)) - (∑ x, p x * δ x) ≤ (b - a)^2 / 8 := by
  set μ : Measure A := (toPMF p).toMeasure with hμ
  have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have hm : AEMeasurable δ μ := (measurable_of_countable δ).aemeasurable
  have hb : ∀ᵐ x ∂μ, δ x ∈ Set.Icc a b := Filter.Eventually.of_forall hab
  have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ) hm hb
  have h1 := hsg.mgf_le 1
  rw [mgf] at h1
  simp only [one_mul] at h1
  set m : ℝ := μ[δ] with hm2
  have hEd : m = ∑ x, p x * δ x := int_eq p δ
  have hint : ∫ x, Real.exp (δ x - m) ∂μ = (∑ x, p x * Real.exp (δ x)) * Real.exp (-m) := by
    have hfe : (fun x => Real.exp (δ x - m)) = (fun x => Real.exp (δ x) * Real.exp (-m)) :=
      funext fun x => by rw [← Real.exp_add]; ring_nf
    rw [hfe, int_eq p (fun x => Real.exp (δ x) * Real.exp (-m))]
    have : ∑ x, p x * (Real.exp (δ x) * Real.exp (-m))
        = ∑ x, (p x * Real.exp (δ x)) * Real.exp (-m) :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [this, ← Finset.sum_mul]
  rw [hint] at h1
  -- the constant
  have hc : ((((‖b - a‖₊ / 2) ^ 2 : NNReal)) : ℝ) * 1 ^ 2 / 2 = (b - a)^2 / 8 := by
    have hba : (0:ℝ) ≤ b - a := by
      obtain ⟨h1', h2'⟩ := hab (Classical.arbitrary A); linarith
    push_cast
    rw [Real.norm_eq_abs, abs_of_nonneg hba]
    ring
  rw [hc] at h1
  -- Now take logs.
  set Z : ℝ := ∑ x, p x * Real.exp (δ x) with hZ
  have hZpos : 0 < Z := by
    refine Finset.sum_pos' (fun x _ => mul_nonneg (p.nonneg x) (Real.exp_pos _).le) ?_
    obtain ⟨x, hx⟩ : ∃ x, 0 < p x := by
      by_contra hcon
      push_neg at hcon
      have : ∑ x, p x = 0 :=
        Finset.sum_eq_zero fun x _ => le_antisymm (hcon x) (p.nonneg x)
      rw [p.sum_eq_one] at this; norm_num at this
    exact ⟨x, mem_univ x, mul_pos hx (Real.exp_pos _)⟩
  have hlog : Real.log (Z * Real.exp (-m)) ≤ (b-a)^2/8 := by
    calc Real.log (Z * Real.exp (-m))
        ≤ Real.log (Real.exp ((b-a)^2/8)) :=
          Real.log_le_log (by positivity) h1
      _ = (b-a)^2/8 := Real.log_exp _
  rw [Real.log_mul (ne_of_gt hZpos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog
  rw [← hEd]
  linarith
