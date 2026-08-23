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
    have hpa : (softmax (fun a' => θ (x, a'))) a = (F.toPolicy θ x) a := hp a
    rw [hpa, hV]
    ring
  · simp [hx]
end P
end PolicyGradient.Proofs
