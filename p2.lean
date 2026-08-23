import PolicyGradient.Proofs.Ent5
open Finset
namespace PolicyGradient.Proofs
section P
variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

omit [DecidableEq A] [Nonempty S] [Nonempty A] in
theorem advGapSoft_add_entGap_eq (M : FiniteMDP S A) (π π' : Policy S A) (τ : ℝ)
    (s : S) :
    advGapSoft M π π' τ s + τ * entGap π π' s
      = (∑ a, (π' s) a * QsoftDisc M π τ s a) - VsoftDisc M π τ s
        + τ * entropy (π' s) := by
  unfold advGapSoft entGap advSoft entropy
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun a _ => by ring :
    ∀ a ∈ (univ : Finset A),
      (π' s) a * (QsoftDisc M π τ s a - τ * Real.log ((π s) a) - VsoftDisc M π τ s)
        + τ * ((π' s) a * (Real.log ((π s) a) - Real.log ((π' s) a)))
      = (π' s) a * QsoftDisc M π τ s a - (π' s) a * VsoftDisc M π τ s
        + τ * (-((π' s) a * Real.log ((π' s) a))))]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    (π' s).sum_eq_one, one_mul, ← Finset.mul_sum]

/-- The `θ'`-dependent scalar at state `s`: `G_s(θ') = g s Q̃^π θ' + τ·hEnt(s,θ')`. -/
noncomputable def Gsoft (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (s : S)
    (t : E S A) : ℝ :=
  g (S:=S) (A:=A) s (fun a => QsoftDisc M π τ s a) t + τ * hEnt (S := S) (A := A) s t

/-- Its derivative. -/
noncomputable def dGsoft (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (s : S)
    (t : E S A) : E S A →L[ℝ] ℝ :=
  dg (S:=S) (A:=A) s (fun a => QsoftDisc M π τ s a) t + τ • dhEnt (S := S) (A := A) s t

theorem hasFDeriv_Gsoft (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (s : S)
    (t : E S A) :
    HasFDerivAt (Gsoft M π τ s) (dGsoft M π τ s t) t := by
  unfold Gsoft dGsoft
  exact (hasFDeriv_g (S:=S) (A:=A) s _ t).add
    (((hasFDeriv_hEnt (S := S) (A := A) s t)).const_mul τ)

/-- The bridge: `advGapSoft + τ entGap = Gsoft θ' - Ṽ^π(s)`. -/
theorem advGapSoft_bridge (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (θ θ' : E S A) (s : S) :
    advGapSoft M (F.toPolicy θ) (F.toPolicy θ') τ s
        + τ * entGap (F.toPolicy θ) (F.toPolicy θ') s
      = Gsoft M (F.toPolicy θ) τ s θ' - VsoftDisc M (F.toPolicy θ) τ s := by
  rw [advGapSoft_add_entGap_eq]
  unfold Gsoft g hEnt entropy
  have h1 : ∑ a, (F.toPolicy θ' s) a * QsoftDisc M (F.toPolicy θ) τ s a
      = ∑ a, (softmax (fun a' => θ' (s, a'))) a * QsoftDisc M (F.toPolicy θ) τ s a :=
    Finset.sum_congr rfl fun a _ => by rw [hF θ' s a]
  have h2 : entropy (F.toPolicy θ' s) = entropy (softmax (fun a' => θ' (s, a'))) := by
    unfold entropy
    exact congrArg Neg.neg (Finset.sum_congr rfl fun a _ => by rw [hF θ' s a])
  rw [h1]
  unfold entropy at h2
  rw [h2]

/-- Self-consistency: `Gsoft M π τ s θ = Ṽ^π(s)` when `π = π_θ`. -/
theorem Gsoft_self (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 ≤ τ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (θ : E S A) (s : S) :
    Gsoft M (F.toPolicy θ) τ s θ = VsoftDisc M (F.toPolicy θ) τ s := by
  have hbridge := advGapSoft_bridge M F hF τ θ θ s
  have hz1 : advGapSoft M (F.toPolicy θ) (F.toPolicy θ) τ s = 0 := by
    unfold advGapSoft
    exact sum_advSoft_self M (F.toPolicy θ) τ hτ hr hγ₀ hγ₁ s
  have hz2 : entGap (F.toPolicy θ) (F.toPolicy θ) s = 0 := by
    unfold entGap; simp
  rw [hz1, hz2] at hbridge
  linarith [hbridge]

/-- Candidate derivative of `VsoftDisc` at a start state. -/
noncomputable def dVsoft (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (θ : E S A)
    (s₀ : S) : E S A →L[ℝ] ℝ :=
  ∑ s : S, dinf M π s₀ s • dGsoft M π τ s θ

/-- The exact error decomposition, from `perfDiffSoft`. -/
theorem VsoftDisc_error_eq (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 ≤ τ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (θ θ' : E S A) (s₀ : S) :
    VsoftDisc M (F.toPolicy θ') τ s₀ - VsoftDisc M (F.toPolicy θ) τ s₀
        - dVsoft M (F.toPolicy θ) τ θ s₀ (θ' - θ)
      = (∑ s, (dinf M (F.toPolicy θ') s₀ s - dinf M (F.toPolicy θ) s₀ s)
            * (Gsoft M (F.toPolicy θ) τ s θ' - Gsoft M (F.toPolicy θ) τ s θ))
        + ∑ s, dinf M (F.toPolicy θ) s₀ s
            * ((Gsoft M (F.toPolicy θ) τ s θ' - Gsoft M (F.toPolicy θ) τ s θ)
              - dGsoft M (F.toPolicy θ) τ s θ (θ' - θ)) := by
  have hpd := perfDiffSoft M (F.toPolicy θ) (F.toPolicy θ') τ hτ hr hγ₀ hγ₁ s₀
  have hL : dVsoft M (F.toPolicy θ) τ θ s₀ (θ' - θ)
      = ∑ s, dinf M (F.toPolicy θ) s₀ s * dGsoft M (F.toPolicy θ) τ s θ (θ' - θ) := by
    unfold dVsoft
    rw [ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun s _ => by
      rw [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [hpd]
  unfold pdSoft
  rw [Finset.sum_congr rfl (fun s _ => by
    rw [advGapSoft_bridge M F hF τ θ θ' s, Gsoft_self M F hF τ hτ hr hγ₀ hγ₁ θ s] :
    ∀ s ∈ (univ : Finset S), dinf M (F.toPolicy θ') s₀ s
        * (advGapSoft M (F.toPolicy θ) (F.toPolicy θ') τ s
            + τ * entGap (F.toPolicy θ) (F.toPolicy θ') s)
      = dinf M (F.toPolicy θ') s₀ s
        * (Gsoft M (F.toPolicy θ) τ s θ' - Gsoft M (F.toPolicy θ) τ s θ))]
  rw [hL, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Gsoft_self M F hF τ hτ hr hγ₀ hγ₁ θ s]
  ring
end P
end PolicyGradient.Proofs
