
section SingleEntry

/-- **Mass-dominance, once established, never lapses.**

Given `Q^{π_t}`-dominance of `astar s` at every time from `T` on, mass-dominance
at the single time `T` propagates to all later times: `grad_dominant_of_Qmax`
turns (Q-dominance + mass-dominance) into gradient dominance, and
`mass_dominant_step` carries mass-dominance one step forward. -/
theorem mass_dominant_forever (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : S) (θ : ℕ → E S A)
    (hstep : ∀ t, θ (t + 1)
      = θ t + ((1 - M.γ) ^ 3 / 8) • gradient (fun w => Vinf M (F.toPolicy w) μ) (θ t))
    (astar : S → A) (s : S) (T : ℕ)
    (hQ : ∀ t, T ≤ t → ∀ a, Qinf M (F.toPolicy (θ t)) s a
      ≤ Qinf M (F.toPolicy (θ t)) s (astar s))
    (hmassT : ∀ a, (F.toPolicy (θ T) s) a ≤ (F.toPolicy (θ T) s) (astar s)) :
    ∀ t, T ≤ t → ∀ a, (F.toPolicy (θ t) s) a ≤ (F.toPolicy (θ t) s) (astar s) := by
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero => simpa using hmassT
  | succ k ih =>
      have hmass := ih
      have hdom : ∀ a,
          (gradient (fun w => Vinf M (F.toPolicy w) μ) (θ (T + k))) (s, a)
            ≤ (gradient (fun w => Vinf M (F.toPolicy w) μ) (θ (T + k))) (s, astar s) :=
        fun a => grad_dominant_of_Qmax M F hF hr hγ₀ hγ₁ μ (θ (T + k)) s (astar s)
          (hQ (T + k) (Nat.le_add_right _ _)) hmass a
      have := mass_dominant_step M F hF μ θ hstep hγ₁ astar (T + k) s hmass hdom
      simpa [Nat.add_succ] using this

/-- **Mei's Lemma 9 from a SINGLE entry into the nice region.**

The improvement over `g9_of_eventually_nice`: mass-dominance is required at the
**one** time `T s`, not at every `t ≥ T s`. `mass_dominant_forever` supplies the
rest, so this is faithful to what Mei's Claim III actually produces — his Claim
III enters `N_c(s) ∩ R₂(s) ∩ R₃(s)` at the single time `t₀(s)` and then appeals
to Claim I(i) for invariance. -/
theorem g9_of_single_entry (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : S) (θ : ℕ → E S A)
    (hstep : ∀ t, θ (t + 1)
      = θ t + ((1 - M.γ) ^ 3 / 8) • gradient (fun w => Vinf M (F.toPolicy w) μ) (θ t))
    (astar : S → A) (T : S → ℕ)
    (hQ : ∀ s, ∀ t, T s ≤ t → ∀ a, Qinf M (F.toPolicy (θ t)) s a
      ≤ Qinf M (F.toPolicy (θ t)) s (astar s))
    (hmass : ∀ s, ∀ a, (F.toPolicy (θ (T s)) s) a ≤ (F.toPolicy (θ (T s)) s) (astar s)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, c ≤ ⨅ s : S, (F.toPolicy (θ t) s) (astar s) := by
  refine g9_of_eventually_nice M F hF hr hγ₀ hγ₁ μ θ hstep astar T ?_
  intro s t ht
  refine ⟨hQ s t ht, ?_⟩
  exact mass_dominant_forever M F hF hr hγ₀ hγ₁ μ θ hstep astar s (T s)
    (hQ s) (hmass s) t ht

end SingleEntry
