import PolicyGradient.Proofs.Ent5
open Finset
namespace PolicyGradient.Proofs
section P
variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-- `dhEnt` applied to a coordinate vector extracts one `entCoef`. -/
theorem dhEnt_single (x s : S) (a : A) (t : E S A) :
    dhEnt (S := S) (A := A) x t (EuclideanSpace.single (s, a) (1:ℝ))
      = if x = s then entCoef (S := S) (A := A) x t a else 0 := by
  classical
  unfold dhEnt
  rw [ContinuousLinearMap.sum_apply]
  have hterm : ∀ b : A,
      ((entCoef (S := S) (A := A) x t b) • (pr (S:=S) (A:=A) (x,b)))
        (EuclideanSpace.single (s, a) (1:ℝ))
      = if (x, b) = (s, a) then entCoef (S := S) (A := A) x t b else 0 := by
    intro b
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul]
    have hp : (pr (S:=S) (A:=A) (x,b)) (EuclideanSpace.single (s, a) (1:ℝ))
        = if (x,b) = (s,a) then (1:ℝ) else 0 := by simp [pr]
    rw [hp]
    by_cases h : (x, b) = (s, a) <;> simp [h]
  rw [Finset.sum_congr rfl (fun b _ => hterm b)]
  by_cases hx : x = s
  · subst hx
    rw [Finset.sum_congr rfl (fun b _ => by simp : ∀ b ∈ (univ : Finset A),
      (if (x, b) = (x, a) then entCoef (S := S) (A := A) x t b else 0)
      = (if b = a then entCoef (S := S) (A := A) x t b else 0))]
    rw [Finset.sum_ite_eq' univ a (fun b => entCoef (S := S) (A := A) x t b)]
    simp
  · have hall : ∀ b : A, ¬ ((x, b) = (s, a)) := by
      intro b hb; exact hx (congrArg Prod.fst hb)
    simp [hall, hx]

/-- **`dGsoft` at a coordinate is `π(a|s)·Ã^π(s,a)`.**

The entropy rung is exactly what upgrades `dg`'s `Q̃_a − ∑_b π_b Q̃_b` to the
soft advantage: `entCoef = π_a·(−log π_a − H)`, and
`∑_b π_b Q̃_b + τ·H = Ṽ^π(s)` is the soft Bellman equation
(`VsoftDisc_eq_sum_QsoftDisc`). Adding,

`π_a(Q̃_a − ∑π Q̃) + τ·π_a(−log π_a − H) = π_a·(Q̃_a − τ log π_a − Ṽ) = π_a·Ã_a`. -/
theorem dGsoft_single (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 ≤ τ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (θ : E S A) (x s : S) (a : A) :
    dGsoft M (F.toPolicy θ) τ x θ (EuclideanSpace.single (s, a) (1:ℝ))
      = if x = s then
          (F.toPolicy θ s) a * advSoft M (F.toPolicy θ) τ s a
        else 0 := by
  classical
  unfold dGsoft
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    dg_single s x a (fun a' => QsoftDisc M (F.toPolicy θ) τ x a') θ,
    dhEnt_single x s a θ]
  by_cases hx : x = s
  · subst hx
    rw [if_pos rfl, if_pos rfl, if_pos rfl]
    -- unfold the entropy coefficient and the soft advantage
    have hp : ∀ b : A, (softmax (fun a' => θ (x, a'))) b = (F.toPolicy θ x) b :=
      fun b => (hF θ x b).symm
    have hV : VsoftDisc M (F.toPolicy θ) τ x
        = (∑ b, (F.toPolicy θ x) b * QsoftDisc M (F.toPolicy θ) τ x b)
          + τ * entropy (F.toPolicy θ x) :=
      VsoftDisc_eq_sum_QsoftDisc M (F.toPolicy θ) τ hτ hr hγ₀ hγ₁ x
    have hbar : ∑ a', (softmax (fun a'' => θ (x, a''))) a' * QsoftDisc M (F.toPolicy θ) τ x a'
        = ∑ b, (F.toPolicy θ x) b * QsoftDisc M (F.toPolicy θ) τ x b :=
      Finset.sum_congr rfl fun b _ => by rw [hp b]
    have hEnt' : hEnt (S := S) (A := A) x θ = entropy (F.toPolicy θ x) := by
      unfold hEnt entropy
      exact congrArg Neg.neg (Finset.sum_congr rfl fun b _ => by rw [hp b])
    unfold entCoef advSoft p
    rw [hp a, hbar, hEnt']
    rw [hV]
    unfold entropy
    ring
  · simp [hx]

/-! ### Averaging over the start distribution -/

/-- The candidate derivative of the soft value against a start distribution. -/
noncomputable def dVsoftDist (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ)
    (μ : Dist S) (θ : E S A) : E S A →L[ℝ] ℝ :=
  ∑ s : S, dinfDist M π μ s • dGsoft M π τ s θ

/-- The soft value against a start distribution, `Ṽ^π(μ) = ∑_s μ(s)·Ṽ^π(s)`. -/
noncomputable def VsoftDist (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ)
    (μ : Dist S) : ℝ :=
  ∑ s, μ s * VsoftDisc M π τ s

/-- **`VsoftDist` is Fréchet differentiable, with derivative `dVsoftDist`.** -/
theorem hasFDerivAt_VsoftDist (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 ≤ τ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (θ : E S A) :
    HasFDerivAt (fun t => VsoftDist M (F.toPolicy t) τ μ)
      (dVsoftDist M (F.toPolicy θ) τ μ θ) θ := by
  have hsum : HasFDerivAt (fun t : E S A => ∑ s₀, μ s₀ * VsoftDisc M (F.toPolicy t) τ s₀)
      (∑ s₀ : S, μ s₀ • dVsoft M (F.toPolicy θ) τ θ s₀) θ := by
    have key : (fun t : E S A => ∑ s₀, μ s₀ * VsoftDisc M (F.toPolicy t) τ s₀)
        = ∑ s₀ : S, (fun t : E S A => μ s₀ * VsoftDisc M (F.toPolicy t) τ s₀) := by
      funext t; simp [Finset.sum_apply]
    rw [key]
    refine HasFDerivAt.sum (fun s₀ _ => ?_)
    have h := (hasFDerivAt_VsoftDisc M F hF τ hτ hr hγ₀ hγ₁ θ s₀).const_mul (μ s₀)
    exact h
  have hfun : (fun t : E S A => VsoftDist M (F.toPolicy t) τ μ)
      = fun t : E S A => ∑ s₀, μ s₀ * VsoftDisc M (F.toPolicy t) τ s₀ := rfl
  rw [hfun]
  refine hsum.congr_fderiv ?_
  ext v
  unfold dVsoftDist dVsoft dinfDist
  have hL : ∀ i : S, (μ i • ∑ s, dinf M (F.toPolicy θ) i s • dGsoft M (F.toPolicy θ) τ s θ) v
      = ∑ s, μ i * dinf M (F.toPolicy θ) i s * dGsoft M (F.toPolicy θ) τ s θ v := by
    intro i
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.sum_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by
      rw [ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
  have hR : ∀ i : S,
      ((∑ s₀, μ s₀ * dinf M (F.toPolicy θ) s₀ i) • dGsoft M (F.toPolicy θ) τ i θ) v
      = ∑ s₀, μ s₀ * dinf M (F.toPolicy θ) s₀ i * dGsoft M (F.toPolicy θ) τ i θ v := by
    intro i
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun i _ => hL i), Finset.sum_congr rfl (fun i _ => hR i),
    Finset.sum_comm]
the tabular softmax parameterization.**

**VERBATIM:**

> **Lemma 10.** It holds that for all `(s, a)`,
> ```
> ∂Ṽ^{π_θ}(μ)/∂θ(s,a) = (1/(1−γ)) · d^{π_θ}_μ(s) · π_θ(a|s) · Ã^{π_θ}(s,a)
> ```
> where `Ã^{π_θ}(s,a) := Q̃^{π_θ}(s,a) − τ log π_θ(a|s) − Ṽ^{π_θ}(s)` and
> `Q̃^{π_θ}(s,a) := r(s,a) + γ ∑_{s'} P(s'|s,a) Ṽ^{π_θ}(s')`.

**Mei's `1/(1−γ)` is absorbed into `dinfDist`**, which is this repo's
*unnormalized* occupancy: `dinfDist(repo) = (1/(1−γ))·d^{Mei}`. See the file
docstring. `advSoft` is Mei's `Ã` on the nose (`Entropy.lean`, transcribing his
Eq. (18)), and `QsoftDisc` is his `Q̃` (Eq. (19)).

The partial derivative is read off the Fréchet derivative by testing it against
the coordinate vector `EuclideanSpace.single (s,a) 1` — the same device
`Proofs.dVinfDist_single` uses for the unregularized Lemma 1, so the two read
identically apart from `advInf` ↦ `advSoft`. -/
theorem dVsoftDist_single (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 ≤ τ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (θ : E S A) (s : S) (a : A) :
    dVsoftDist M (F.toPolicy θ) τ μ θ (EuclideanSpace.single (s, a) (1:ℝ))
      = dinfDist M (F.toPolicy θ) μ s
        * ((F.toPolicy θ s) a * advSoft M (F.toPolicy θ) τ s a) := by
  classical
  unfold dVsoftDist
  rw [ContinuousLinearMap.sum_apply]
  have hterm : ∀ x : S,
      (dinfDist M (F.toPolicy θ) μ x • dGsoft M (F.toPolicy θ) τ x θ)
          (EuclideanSpace.single (s, a) (1:ℝ))
      = if x = s then
          dinfDist M (F.toPolicy θ) μ s
            * ((F.toPolicy θ s) a * advSoft M (F.toPolicy θ) τ s a)
        else 0 := by
    intro x
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul,
      dGsoft_single M F hF τ hτ hr hγ₀ hγ₁ θ x s a]
    by_cases hx : x = s
    · subst hx; simp
    · simp [hx]
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]
  rw [Finset.sum_ite_eq' univ s (fun _ => dinfDist M (F.toPolicy θ) μ s
    * ((F.toPolicy θ s) a * advSoft M (F.toPolicy θ) τ s a))]
  simp
end P
end PolicyGradient.Proofs
