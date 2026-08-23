import PolicyGradient.Proofs.Ent5
open Finset
namespace PolicyGradient.Proofs
section P
variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

/-- **The `H(π)` quadratic form on uniform-centered vectors.** -/
theorem quadForm_ge (π : Dist A) (x : A → ℝ) (hx : ∑ a, x a = 0)
    (m : ℝ) (hm : ∀ a, m ≤ π a) (hm0 : 0 ≤ m) :
    m * ∑ a, x a ^ 2 ≤ (∑ a, π a * x a ^ 2) - (∑ a, π a * x a) ^ 2 := by
  set q : A → ℝ := fun a => π a - m with hq
  have hqnn : ∀ a, 0 ≤ q a := fun a => by rw [hq]; simp; linarith [hm a]
  have hqsum : ∑ a, q a = 1 - (Fintype.card A : ℝ) * m := by
    rw [hq]
    rw [Finset.sum_sub_distrib, π.sum_eq_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have hqsum_le : ∑ a, q a ≤ 1 := by
    rw [hqsum]
    have : (0:ℝ) ≤ (Fintype.card A : ℝ) * m := by positivity
    linarith
  -- the linear term: ∑ π x = ∑ q x  (since ∑ x = 0)
  have hlin : ∑ a, π a * x a = ∑ a, q a * x a := by
    rw [hq]
    rw [Finset.sum_congr rfl (fun a _ => by ring :
      ∀ a ∈ (univ : Finset A), (π a - m) * x a = π a * x a - m * x a)]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hx]
    ring
  -- the quadratic term: ∑ π x² = m ∑ x² + ∑ q x²
  have hquad : ∑ a, π a * x a ^ 2 = m * (∑ a, x a ^ 2) + ∑ a, q a * x a ^ 2 := by
    rw [hq, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  -- Cauchy-Schwarz with weights q
  have hcs : (∑ a, q a * x a) ^ 2 ≤ (∑ a, q a) * ∑ a, q a * x a ^ 2 := by
    have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset A)
      (fun a => Real.sqrt (q a)) (fun a => Real.sqrt (q a) * x a)
    have e1 : ∀ a : A, Real.sqrt (q a) * (Real.sqrt (q a) * x a) = q a * x a := by
      intro a
      rw [← mul_assoc, Real.mul_self_sqrt (hqnn a)]
    have e2 : ∀ a : A, Real.sqrt (q a) ^ 2 = q a := fun a => Real.sq_sqrt (hqnn a)
    have e3 : ∀ a : A, (Real.sqrt (q a) * x a) ^ 2 = q a * x a ^ 2 := by
      intro a; rw [mul_pow, e2 a]
    rw [Finset.sum_congr rfl (fun a _ => e1 a)] at hcs0
    rw [Finset.sum_congr rfl (fun a _ => e2 a), Finset.sum_congr rfl (fun a _ => e3 a)] at hcs0
    exact hcs0
  rw [hquad, hlin]
  have hqx2nn : 0 ≤ ∑ a, q a * x a ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hqnn a) (sq_nonneg _)
  nlinarith [hcs, hqsum_le, hqx2nn]

/-- The `H(π)` image coordinates: `(H(π)x)_b = π_b·(x_b − ⟨π,x⟩)`. -/
noncomputable def hMul (π : Dist A) (x : A → ℝ) (b : A) : ℝ :=
  π b * (x b - ∑ a, π a * x a)

/-- `⟨x, H(π)x⟩ = ∑ π x² − (∑ π x)²`. -/
theorem inner_hMul (π : Dist A) (x : A → ℝ) :
    ∑ b, x b * hMul π x b = (∑ a, π a * x a ^ 2) - (∑ a, π a * x a) ^ 2 := by
  unfold hMul
  rw [Finset.sum_congr rfl (fun b _ => by ring :
    ∀ b ∈ (univ : Finset A), x b * (π b * (x b - ∑ a, π a * x a))
      = π b * x b ^ 2 - (π b * x b) * (∑ a, π a * x a))]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- **Mei et al., Lemma 23 (Eq. (701)), the `≥` direction** — proved
*elementarily*, without the spectral decomposition of `H(π)` that Mei's own
proof (his Eqs. (702)–(706), via Lemma 22) goes through.

**VERBATIM, Mei et al., Lemma 23:**

> **Lemma 23.** Let `π ∈ Δ(A)`. Denote `H(π) = diag(π) − ππ^⊤`. For any vector
> `x ∈ ℝ^K`,
> ```
> ‖H(π)(x − (x^⊤1/K)·1)‖₂ ≥ min_a π(a) · ‖x − (x^⊤1/K)·1‖₂            (701)
> ```

Stated here for an already-centered `x` (`∑_a x a = 0`), which is the form the
application needs — `H(π)` annihilates constants, so `H(π)x = H(π)(x − c·1)` and
centering is free.

**The elementary proof.** Cauchy–Schwarz gives `‖Hx‖₂·‖x‖₂ ≥ ⟨x, Hx⟩`, so it
suffices that `⟨x,Hx⟩ = ∑_b π_b x_b² − (∑_b π_b x_b)² ≥ m·‖x‖₂²` with
`m = min_a π(a)`. Substituting `q_b := π_b − m ≥ 0`, the centering `∑_b x_b = 0`
kills the `m·∑ x` term outright, so `∑_b π_b x_b = ∑_b q_b x_b`, and

```
∑π x² − (∑π x)² = m·∑x² + ∑q x² − (∑q x)²  ≥  m·∑x²
```

because plain Cauchy–Schwarz gives `(∑q x)² ≤ (∑q)(∑q x²) ≤ ∑q x²`, the last
step using `∑_b q_b = 1 − K·m ≤ 1`. No eigenvector basis is constructed. -/
theorem norm_hMul_ge (π : Dist A) (x : A → ℝ) (hx : ∑ a, x a = 0)
    (m : ℝ) (hm : ∀ a, m ≤ π a) (hm0 : 0 ≤ m) :
    m * Real.sqrt (∑ a, x a ^ 2) ≤ Real.sqrt (∑ b, hMul π x b ^ 2) := by
  set X : ℝ := Real.sqrt (∑ a, x a ^ 2) with hX
  set Y : ℝ := Real.sqrt (∑ b, hMul π x b ^ 2) with hY
  have hXnn : 0 ≤ X := Real.sqrt_nonneg _
  have hYnn : 0 ≤ Y := Real.sqrt_nonneg _
  have hX2 : X ^ 2 = ∑ a, x a ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)
  have hY2 : Y ^ 2 = ∑ b, hMul π x b ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun b _ => sq_nonneg _)
  -- Cauchy–Schwarz: ⟨x, Hx⟩ ≤ X · Y
  have hcs : ∑ b, x b * hMul π x b ≤ X * Y := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset A) x (fun b => hMul π x b)
    have hle : (∑ b, x b * hMul π x b) ^ 2 ≤ (X * Y) ^ 2 := by
      rw [mul_pow, hX2, hY2]; exact h
    nlinarith [hle, abs_nonneg (∑ b, x b * hMul π x b),
      le_abs_self (∑ b, x b * hMul π x b), mul_nonneg hXnn hYnn]
  -- the quadratic form bound
  have hq := quadForm_ge π x hx m hm hm0
  rw [← inner_hMul π x] at hq
  -- combine
  rw [← hX2] at hq
  nlinarith [hq, hcs, hXnn, hYnn, hm0, sq_nonneg X]
end P
end PolicyGradient.Proofs
