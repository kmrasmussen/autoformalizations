
/-- **MEI'S LEMMA 16 — `c := inf_{t≥1} min_{s,a} π_{θ_t}(a|s) > 0`.**

VERBATIM:

> **Lemma 16.** Using Algorithm 1 with the entropy regularized objective, we
> have `c := inf_{t≥1} min_{s,a} π_{θ_t}(a|s) > 0`.

Stated as `∃ c, 0 < c ∧ ∀ t s a, c ≤ π_{θ_t}(a|s)` — an existential positive
uniform floor, which is the form `Ent5.soft_lojasiewicz` consumes. The bound
holds for **all** `t ≥ 0`, not just `t ≥ 1`.

The step size `η` is an arbitrary non-negative real: nothing about Mei's
specific `η = (1−γ)³/(8 + τ(4 + 8 log A))` is used, only that the step is a
non-negative multiple of the gradient. -/
theorem soft_c_positive (M : FiniteMDP S A) (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 < τ) (hr : ∀ s a, |M.r s a| ≤ 1)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (η : ℝ) (hη : 0 ≤ η)
    (θ : ℕ → E S A)
    (hstep : ∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => VsoftDist M (F.toPolicy w) τ μ) (θ t)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t s a, c ≤ (F.toPolicy (θ t) s) a := by
  classical
  -- the smallest initial centred logit
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image (univ : Finset (S × A))
    (fun p => centLogit (fun a' => θ 0 (p.1, a')) p.2) univ_nonempty
  set L0 : ℝ := centLogit (fun a' => θ 0 (p.1, a')) p.2 with hL0
  set Lb : ℝ := -softAdvBound A τ M.γ / τ
                  - η * (softStepBound A τ M.γ / (1 - M.γ)) with hLb
  set L : ℝ := min L0 Lb with hLdef
  refine ⟨Real.exp ((Fintype.card A : ℝ) * L) / (Fintype.card A : ℝ), ?_, ?_⟩
  · have : (0:ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
    positivity
  · intro t s a
    refine lemma16_state M F hF τ hτ hr hγ₀ hγ₁ μ η hη θ hstep s L ?_ ?_ t a
    · intro a'
      exact le_trans (min_le_left _ _) (hp (s, a') (mem_univ _))
    · exact min_le_right _ _
