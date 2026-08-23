
/-! ## 5. The geometric rate spine

`VecRate` supplies the `O(1/T)` spine, which pairs with a Łojasiewicz bound
`c·δ ≤ ‖∇‖`. Lemma 15 is *stronger*: `c·√δ ≤ ‖∇‖`, so `‖∇‖² ≥ c²·δ` and the
per-step decrease is **linear** in `δ`, giving a geometric rate. That spine does
not exist in the repo, so it is built here — abstractly, exactly as `VecRate`
does.

`vec_ascent_step_gain'` also generalizes `VecRate.vec_ascent_step_gain` from the
single step size `1/β` to any `η ∈ (0, 1/β]`, which is what a *pinned* step size
(as in Theorem 6) needs. -/

section GeoRate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Ascent at any step size `η ≤ 1/β`** (Mei's Lemma 18, with the step size
freed). The gain is `(η/2)·‖∇f x‖²`. -/
theorem vec_ascent_step_gain' {f : E → ℝ} {β η : ℝ} (hβ : 0 < β)
    (hη : 0 < η) (hηβ : η ≤ 1 / β)
    (hgrad : ∀ x, HasGradientAt f (gradient f x) x)
    (hsmooth : ∀ x y, ‖gradient f x - gradient f y‖ ≤ β * ‖x - y‖) (x : E) :
    f x + η / 2 * ‖gradient f x‖ ^ 2 ≤ f (x + η • gradient f x) := by
  classical
  set G : E → (E →L[ℝ] ℝ) := fun y => (InnerProductSpace.toDual ℝ E) (gradient f y) with hG
  have hd : ∀ y : E, HasFDerivAt f (G y) y := fun y => (hgrad y).hasFDerivAt
  have hlip : ∀ y z : E, ‖G y - G z‖ ≤ β * ‖y - z‖ := by
    intro y z
    have hmap : G y - G z
        = (InnerProductSpace.toDual ℝ E) (gradient f y - gradient f z) := by
      simp [hG, map_sub]
    rw [hmap, LinearIsometryEquiv.norm_map]
    exact hsmooth y z
  set g : E := gradient f x with hgdef
  set d : E := η • g with hddef
  have hdesc := sharp_descent (f := f) (G := G) (L := β) hβ.le hd hlip x d
  have hGg : (G x) g = ‖g‖ ^ 2 := by
    show ((InnerProductSpace.toDual ℝ E) g) g = ‖g‖ ^ 2
    rw [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
  have hGd : (G x) d = η * ‖g‖ ^ 2 := by rw [hddef, map_smul, smul_eq_mul, hGg]
  have hdn : ‖d‖ ^ 2 = η ^ 2 * ‖g‖ ^ 2 := by
    rw [hddef, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη.le]; ring
  rw [hGd, hdn] at hdesc
  have hβη : β * η ≤ 1 := by
    rw [le_div_iff₀ hβ] at hηβ; linarith
  have hgain : η / 2 * ‖g‖ ^ 2 ≤ η * ‖g‖ ^ 2 - β / 2 * (η ^ 2 * ‖g‖ ^ 2) := by
    nlinarith [sq_nonneg ‖g‖, hη.le, hβη]
  linarith [hdesc, hgain]

/-- **The geometric decrease step.** With a *square-root* Łojasiewicz bound
`c·√δ ≤ ‖∇f x‖`, one ascent step at size `η ≤ 1/β` contracts `δ` by the factor
`(1 − η c²/2)`. -/
theorem vec_geo_step {f : E → ℝ} {c fstar β η : ℝ} (hβ : 0 < β) (hη : 0 < η)
    (hηβ : η ≤ 1 / β) (hc : 0 ≤ c)
    (hgrad : ∀ x, HasGradientAt f (gradient f x) x)
    (hsmooth : ∀ x y, ‖gradient f x - gradient f y‖ ≤ β * ‖x - y‖) (x : E)
    (hle : f x ≤ fstar)
    (hdom : c * Real.sqrt (fstar - f x) ≤ ‖gradient f x‖) :
    fstar - f (x + η • gradient f x) ≤ (1 - η * c ^ 2 / 2) * (fstar - f x) := by
  have hasc := vec_ascent_step_gain' hβ hη hηβ hgrad hsmooth x
  have hδ : 0 ≤ fstar - f x := by linarith
  have hsq : c ^ 2 * (fstar - f x) ≤ ‖gradient f x‖ ^ 2 := by
    have h2 : 0 ≤ c * Real.sqrt (fstar - f x) :=
      mul_nonneg hc (Real.sqrt_nonneg _)
    have h3 : (c * Real.sqrt (fstar - f x)) ^ 2 ≤ ‖gradient f x‖ ^ 2 := by
      nlinarith [hdom, h2]
    have h4 : (c * Real.sqrt (fstar - f x)) ^ 2 = c ^ 2 * (fstar - f x) := by
      rw [mul_pow, Real.sq_sqrt hδ]
    linarith [h3, h4.le, h4.ge]
  nlinarith [hasc, hsq, hη.le]

/-- **Geometric decay to an exponential bound.** If `δ (t+1) ≤ q · δ t` with
`0 ≤ q ≤ 1` and `δ` non-negative, then `δ t ≤ exp(−(1−q)·(t−1)) · δ 1` for
`t ≥ 1`. -/
theorem geo_decay_exp (δ : ℕ → ℝ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hδ : ∀ t, 0 ≤ δ t) (hstep : ∀ t, δ (t + 1) ≤ q * δ t)
    (t : ℕ) (ht : 1 ≤ t) :
    δ t ≤ Real.exp (-(1 - q) * ((t : ℝ) - 1)) * δ 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  have hpow : ∀ n : ℕ, δ (n + 1) ≤ q ^ n * δ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
        calc δ (k + 1 + 1) ≤ q * δ (k + 1) := hstep (k + 1)
          _ ≤ q * (q ^ k * δ 1) := mul_le_mul_of_nonneg_left ih hq0
          _ = q ^ (k + 1) * δ 1 := by ring
  have hqe : q ≤ Real.exp (-(1 - q)) := by
    have := Real.add_one_le_exp (-(1 - q))
    linarith
  have hqpow : q ^ n ≤ Real.exp (-(1 - q) * (n : ℝ)) := by
    calc q ^ n ≤ (Real.exp (-(1 - q))) ^ n := pow_le_pow_left₀ hq0 hqe n
      _ = Real.exp (-(1 - q) * (n : ℝ)) := by
          rw [← Real.exp_nat_mul]; ring_nf
  have hcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
  rw [hcast]
  calc δ (n + 1) ≤ q ^ n * δ 1 := hpow n
    _ ≤ Real.exp (-(1 - q) * (n : ℝ)) * δ 1 :=
        mul_le_mul_of_nonneg_right hqpow (hδ 1)

end GeoRate
