
/-! ## 5. New leverage: the logit increments are square-summable

This is the one structural fact about the trajectory that none of the seven
routes has used, and it is available in the frozen setting without any extra
hypothesis.

The ascent lemma `Resid.VinfDist_gain` feeds `AKM51.summable_sq_of_ascent` with
`v = VinfDist M π_t μ`, bounded above by `1/(1-γ)`, giving

```
∑_t ‖∇ g_s(A^{(t)}(s,·))(θ_t)‖² < ∞
```

for every state `s` (this is the series `Resid.tendsto_norm_gradF_zero` throws
away after extracting only the limit).  `Resid.norm_sq_gradient_g` bounds the
squared coordinate `(π_t(a|s)·A^{(t)}(s,a))²` by that norm, so

```
∑_t ( π_t(a|s) · A^{(t)}(s,a) )² < ∞                                     (♦)
```

and since `d^{(t)}_μ(s) ≤ 1/(1-γ)` uniformly (`Conv7.dinfDist_le_one_div`), the
**logit increments themselves are square-summable**:
`∑_t (θ_{t+1}(s,a) - θ_t(s,a))² < ∞`, hence so are the tied gap increments.

`(♦)` is strictly stronger than everything the previous routes established.
`Resid.tendsto_pi_adv_zero` only extracts `π_t(a|s)A^{(t)}(s,a) → 0`; the
summability of the squares is thrown away.  §6 explains exactly why it is still
not enough, and what the remaining gap is in its final form. -/

/-- **Square-summability of the per-coordinate driving term `π_t(a|s)·A^{(t)}(s,a)`.**
The series discarded by `Resid.tendsto_norm_gradF_zero`. -/
theorem summable_sq_pi_adv (M : FiniteMDP S A)
    (F : VecPolicy S A (EuclideanSpace ℝ (S × A)))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (hμ : ∀ s, 0 < μ s)
    (η : ℝ) (hη₀ : 0 < η) (hη : η ≤ (1 - M.γ) ^ 2 / 5)
    (θ : ℕ → EuclideanSpace ℝ (S × A))
    (hstep : ∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => VinfDist M (F.toPolicy w) μ) (θ t))
    (s : S) (a : A) :
    Summable (fun t =>
      ((F.toPolicy (θ t) s) a * advInf M (F.toPolicy (θ t)) s a) ^ 2) := by
  classical
  set κ : ℝ := μ s * (η * μ s / 5) with hκ
  have hκpos : 0 < κ := by have := hμ s; rw [hκ]; positivity
  -- the gradient-norm series converges (the series `tendsto_norm_gradF_zero` discards)
  have hgrad : Summable (fun t => ‖gradient (g (S := S) (A := A) s
      (fun a' => advInf M (F.toPolicy (θ t)) s a')) (θ t)‖ ^ 2) := by
    refine summable_sq_of_ascent (v := fun t => VinfDist M (F.toPolicy (θ t)) μ)
      (B := 1 / (1 - M.γ)) hκpos ?_ ?_
    · intro t
      have h := VinfDist_gain M F hF hr hγ₀ hγ₁ μ hμ η hη₀ hη (θ t) s
      rw [← hstep t] at h
      exact h
    · intro t
      unfold VinfDist
      calc ∑ s₀, μ s₀ * Vinf M (F.toPolicy (θ t)) s₀
          ≤ ∑ s₀, μ s₀ * (1 / (1 - M.γ)) :=
            Finset.sum_le_sum fun s₀ _ =>
              mul_le_mul_of_nonneg_left (Vinf_le_one_div M hr hγ₀ hγ₁ _ _) (μ.nonneg s₀)
        _ = 1 / (1 - M.γ) := by rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]
  refine Summable.of_nonneg_of_le (fun t => sq_nonneg _) (fun t => ?_) hgrad
  exact norm_sq_gradient_g M F hF hr hγ₀ hγ₁ (θ t) s a

/-- **The logit increments are square-summable.**  Each coordinate's step is
`η·d^{(t)}_μ(s)·π_t(a|s)·A^{(t)}(s,a)` with `d^{(t)}_μ(s) ≤ 1/(1-γ)` uniformly,
so `(♦)` transfers. -/
theorem summable_sq_theta_increment (M : FiniteMDP S A)
    (F : VecPolicy S A (EuclideanSpace ℝ (S × A)))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (hμ : ∀ s, 0 < μ s)
    (η : ℝ) (hη₀ : 0 < η) (hη : η ≤ (1 - M.γ) ^ 2 / 5)
    (θ : ℕ → EuclideanSpace ℝ (S × A))
    (hstep : ∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => VinfDist M (F.toPolicy w) μ) (θ t))
    (s : S) (a : A) :
    Summable (fun t => ((θ (t + 1)) (s, a) - (θ t) (s, a)) ^ 2) := by
  classical
  have hpos : (0:ℝ) < 1 - M.γ := by linarith
  have hbase := summable_sq_pi_adv M F hF hr hγ₀ hγ₁ μ hμ η hη₀ hη θ hstep s a
  set C : ℝ := (η / (1 - M.γ)) ^ 2 with hC
  have hCnn : 0 ≤ C := by rw [hC]; positivity
  refine Summable.of_nonneg_of_le (fun t => sq_nonneg _) (fun t => ?_)
    (hbase.mul_left C)
  -- pointwise: the increment is `η·d·(π·A)` with `0 ≤ d ≤ 1/(1-γ)`
  have hdec := theta_decrement M F hF hr hγ₀ hγ₁ μ η θ hstep t s a
  set d : ℝ := dinfDist M (F.toPolicy (θ t)) μ s with hd
  set x : ℝ := (F.toPolicy (θ t) s) a * advInf M (F.toPolicy (θ t)) s a with hx
  have hdnn : 0 ≤ d := dinfDist_nonneg M hγ₀ _ _ _
  have hdub : d ≤ 1 / (1 - M.γ) :=
    dinfDist_le_one_div M hγ₀ hγ₁ (F.toPolicy (θ t)) μ s
  have hinc : (θ (t + 1)) (s, a) - (θ t) (s, a) = η * (d * x) := by
    rw [hx, hd]; linarith [hdec]
  rw [hinc]
  have habs : |η * (d * x)| ≤ (η / (1 - M.γ)) * |x| := by
    rw [abs_mul, abs_mul, abs_of_pos hη₀, abs_of_nonneg hdnn]
    have : η * d ≤ η * (1 / (1 - M.γ)) :=
      mul_le_mul_of_nonneg_left hdub hη₀.le
    have hxnn : (0:ℝ) ≤ |x| := abs_nonneg x
    calc η * (d * |x|) = (η * d) * |x| := by ring
      _ ≤ (η * (1 / (1 - M.γ))) * |x| := mul_le_mul_of_nonneg_right this hxnn
      _ = (η / (1 - M.γ)) * |x| := by rw [mul_one_div]
  have hsq : (η * (d * x)) ^ 2 ≤ ((η / (1 - M.γ)) * |x|) ^ 2 := by
    have h0 : (0:ℝ) ≤ (η / (1 - M.γ)) * |x| :=
      mul_nonneg (by positivity) (abs_nonneg x)
    nlinarith [habs, abs_nonneg (η * (d * x)), sq_abs (η * (d * x))]
  calc (η * (d * x)) ^ 2 ≤ ((η / (1 - M.γ)) * |x|) ^ 2 := hsq
    _ = C * x ^ 2 := by rw [hC, mul_pow, sq_abs]
