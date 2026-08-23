
section MassPropagation

/-- **Softmax mass order reflects logit order.**

The converse of `softmax_mono`: the two coordinates share the denominator, so
`π(b) ≤ π(a)` forces `w b ≤ w a`. -/
theorem le_of_softmax_le (w : A → ℝ) (a b : A)
    (h : (softmax w) b ≤ (softmax w) a) : w b ≤ w a := by
  rw [softmax_apply, softmax_apply] at h
  have hden : (0:ℝ) < ∑ a', Real.exp (w a') := softmax_denom_pos w
  have hexp : Real.exp (w b) ≤ Real.exp (w a) := by
    rw [div_le_div_iff_of_pos_right hden] at h
    exact h
  exact Real.exp_le_exp.mp hexp

/-- **Mei's Claim I(i), Case (a), Eq. (313)–(314).**

Mass-dominance at `a*(s)` is *self-propagating* under a dominant gradient
coordinate: `π_t(a*|s) ≥ π_t(a|s)` gives `θ_t(s,a*) ≥ θ_t(s,a)`, the update adds
a larger number at `a*`, and softmax monotonicity carries the order to `t+1`.

This is the step that lets Claim III be weakened from "the nice region holds at
every later time" to "the nice region is *entered once*". -/
theorem mass_dominant_step (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (μ : S) (θ : ℕ → E S A)
    (hstep : ∀ t, θ (t + 1)
      = θ t + ((1 - M.γ) ^ 3 / 8) • gradient (fun w => Vinf M (F.toPolicy w) μ) (θ t))
    (hγ₁ : M.γ < 1) (astar : S → A) (t : ℕ) (s : S)
    (hmass : ∀ a, (F.toPolicy (θ t) s) a ≤ (F.toPolicy (θ t) s) (astar s))
    (hdom : ∀ a, (gradient (fun w => Vinf M (F.toPolicy w) μ) (θ t)) (s, a)
      ≤ (gradient (fun w => Vinf M (F.toPolicy w) μ) (θ t)) (s, astar s)) :
    ∀ a, (F.toPolicy (θ (t+1)) s) a ≤ (F.toPolicy (θ (t+1)) s) (astar s) := by
  have hη : (0:ℝ) ≤ (1 - M.γ) ^ 3 / 8 := by
    have : (0:ℝ) ≤ 1 - M.γ := by linarith
    positivity
  have hlogit : ∀ a, θ (t+1) (s, a)
      = θ t (s, a) + ((1 - M.γ) ^ 3 / 8)
        * (gradient (fun w => Vinf M (F.toPolicy w) μ) (θ t)) (s, a) := by
    intro a
    have h := congrArg (fun v : E S A => v (s, a)) (hstep t)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
    exact h
  intro a
  -- logit order at time `t`, from the mass order
  have hwt : θ t (s, a) ≤ θ t (s, astar s) := by
    have := hmass a
    rw [hF (θ t) s a, hF (θ t) s (astar s)] at this
    exact le_of_softmax_le (fun a' => θ t (s, a')) (astar s) a this
  -- logit order at time `t+1`
  have hwt1 : θ (t+1) (s, a) ≤ θ (t+1) (s, astar s) := by
    rw [hlogit a, hlogit (astar s)]
    have := mul_le_mul_of_nonneg_left (hdom a) hη
    linarith
  rw [hF (θ (t+1)) s a, hF (θ (t+1)) s (astar s)]
  exact softmax_mono (fun a' => θ (t+1) (s, a')) (astar s) a hwt1

end MassPropagation
