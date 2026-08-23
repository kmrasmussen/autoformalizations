import PolicyGradient.Proofs.Ent4
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Constructions

open MeasureTheory ProbabilityTheory Finset

noncomputable def toPMF {A : Type*} [Fintype A] (p : PolicyGradient.Dist A) : PMF A :=
  PMF.ofFintype (fun a => ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => p.nonneg a), p.sum_eq_one]; simp)

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem int_eq {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : PolicyGradient.Dist A) (f : A → ℝ) :
    ∫ a, f a ∂((toPMF p).toMeasure) = ∑ a, p a * f a := by
  rw [PMF.integral_eq_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [toPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (p.nonneg a), smul_eq_mul]

-- Hoeffding at t=1
example (p : PolicyGradient.Dist A) (δ : A → ℝ) (a b : ℝ) (hab : ∀ x, δ x ∈ Set.Icc a b) :
    Real.log (∑ x, p x * Real.exp (δ x)) - (∑ x, p x * δ x) ≤ (b - a)^2 / 8 := by
  set μ : Measure A := (toPMF p).toMeasure with hμ
  haveI : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have hm : AEMeasurable δ μ := (measurable_of_countable δ).aemeasurable
  have hb : ∀ᵐ x ∂μ, δ x ∈ Set.Icc a b := Filter.Eventually.of_forall hab
  have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ) hm hb
  have h1 := hsg.mgf_le 1
  sorry
