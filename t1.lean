import PolicyGradient.Proofs.Ent4
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Constructions

open MeasureTheory ProbabilityTheory Finset

noncomputable def toPMF {A : Type*} [Fintype A] (p : PolicyGradient.Dist A) : PMF A :=
  PMF.ofFintype (fun a => ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => p.nonneg a), p.sum_eq_one]
    simp)

example {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : PolicyGradient.Dist A) (f : A → ℝ) :
    ∫ a, f a ∂((toPMF p).toMeasure) = ∑ a, p a * f a := by
  rw [PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [toPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (p.nonneg a), smul_eq_mul]
