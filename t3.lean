import PolicyGradient.Proofs.Ent4
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Constructions

open MeasureTheory ProbabilityTheory Finset

noncomputable def toPMF {A : Type*} [Fintype A] (p : PolicyGradient.Dist A) : PMF A :=
  PMF.ofFintype (fun a => ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => p.nonneg a), p.sum_eq_one]; simp)

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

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
  -- h1 : ∫ exp (δ x - μ[δ]) ≤ exp (c * 1^2/2)
  have hEd : μ[δ] = ∑ x, p x * δ x := int_eq p δ
  have hint : ∫ x, Real.exp (δ x - μ[δ]) ∂μ
      = (∑ x, p x * Real.exp (δ x)) * Real.exp (-(μ[δ])) := by
    rw [show (fun x => Real.exp (δ x - μ[δ])) = (fun x => Real.exp (δ x) * Real.exp (-(μ[δ])))
      from funext fun x => by rw [← Real.exp_add]; ring_nf]
    rw [int_eq p (fun x => Real.exp (δ x) * Real.exp (-(μ[δ])))]
    rw [← Finset.sum_mul]
    exact congrArg (· * _) (Finset.sum_congr rfl fun x _ => by ring)
  sorry
