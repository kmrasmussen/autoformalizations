
section Sharpened

/-- **The mass bound needs only the value gap AT `s`.**

`mass_lower_of_value_accuracy` already takes `hacc` at the single state `s`;
this restates the consequence in the form the sharpened reduction uses, and
records the threshold at which mass-dominance follows.

`2 * ε < δ` gives `π(a*(s)|s) > 1/2`, and a mass above `1/2` beats every
competitor because the rest share less than `1/2` (`le_of_half_le`). -/
theorem mass_dominant_of_value_accuracy (M : FiniteMDP S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (s : S) (astar : S → A) (δ ε : ℝ) (hδ : 0 < δ)
    (hsmall : 2 * ε < δ)
    (hQstar : Qstar M s (astar s) = Vstar M s)
    (hsep : ∀ a, a ≠ astar s → Qinf M π s a ≤ Qinf M π s (astar s) - δ)
    (hacc : Vstar M s - Vinf M π s ≤ ε) :
    ∀ a, (π s) a ≤ (π s) (astar s) := by
  have hlow : 1 - ε / δ ≤ (π s) (astar s) :=
    mass_lower_of_value_accuracy M hr hγ₀ hγ₁ π s astar δ ε hδ hQstar hsep hacc
  have hhalf : (1:ℝ)/2 ≤ (π s) (astar s) := by
    have : ε / δ ≤ 1/2 := by rw [div_le_iff₀ hδ]; linarith
    linarith
  intro a
  by_cases ha : a = astar s
  · exact le_of_eq (by rw [ha])
  · exact le_of_half_le (π s) (astar s) a ha hhalf

end Sharpened

section TypeMatch

/-! Restatements of the file's main results with their own binders, inhabited by
the proof terms above (the pattern at the end of `Proofs/TRPO.lean`). -/

/-- Mei's Eq. (304)–(309): `R₂` plus the optimal value gap force `Q`-dominance,
statically. -/
example : ∀ (M : FiniteMDP S A),
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (π : Policy S A) (s : S) (astar : S → A) (Δ : ℝ), 0 ≤ Δ →
    (∀ a, a ≠ astar s → Qstar M s (astar s) - Qstar M s a ≥ Δ) →
    Qstar M s (astar s) - Δ / 2 ≤ Qinf M π s (astar s) →
    ∀ a, Qinf M π s a ≤ Qinf M π s (astar s) :=
  fun M hr hγ₀ hγ₁ π s astar Δ hΔ0 hΔ hR2 =>
    Q_dominant_of_R2 M hr hγ₀ hγ₁ π s astar Δ hΔ0 hΔ hR2

/-- Value accuracy at `s` forces mass onto `a*(s)`: `1 − π(a*|s) ≤ ε/δ`. -/
example : ∀ (M : FiniteMDP S A),
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (π : Policy S A) (s : S) (astar : S → A) (δ ε : ℝ), 0 < δ →
    Qstar M s (astar s) = Vstar M s →
    (∀ a, a ≠ astar s → Qinf M π s a ≤ Qinf M π s (astar s) - δ) →
    Vstar M s - Vinf M π s ≤ ε →
    1 - ε / δ ≤ (π s) (astar s) :=
  fun M hr hγ₀ hγ₁ π s astar δ ε hδ hQ hsep hacc =>
    mass_lower_of_value_accuracy M hr hγ₀ hγ₁ π s astar δ ε hδ hQ hsep hacc

/-- Lemma 9 from a single entry into the nice region. -/
example : ∀ (M : FiniteMDP S A) (F : VecPolicy S A (E S A)),
    (∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a) →
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (μ : S) (θ : ℕ → E S A),
    (∀ t, θ (t + 1)
      = θ t + ((1 - M.γ) ^ 3 / 8) • gradient (fun w => Vinf M (F.toPolicy w) μ) (θ t)) →
    ∀ (astar : S → A) (T : S → ℕ),
    (∀ s, ∀ t, T s ≤ t → ∀ a, Qinf M (F.toPolicy (θ t)) s a
      ≤ Qinf M (F.toPolicy (θ t)) s (astar s)) →
    (∀ s, ∀ a, (F.toPolicy (θ (T s)) s) a ≤ (F.toPolicy (θ (T s)) s) (astar s)) →
    ∃ c : ℝ, 0 < c ∧ ∀ t, c ≤ ⨅ s : S, (F.toPolicy (θ t) s) (astar s) :=
  fun M F hF hr hγ₀ hγ₁ μ θ hstep astar T hQ hmass =>
    g9_of_single_entry M F hF hr hγ₀ hγ₁ μ θ hstep astar T hQ hmass

/-- **The cycle-breaking reduction**: Mei's Lemma 9 from value accuracy alone. -/
example : ∀ (M : FiniteMDP S A) (F : VecPolicy S A (E S A)),
    (∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a) →
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (μ : S) (θ : ℕ → E S A),
    (∀ t, θ (t + 1)
      = θ t + ((1 - M.γ) ^ 3 / 8) • gradient (fun w => Vinf M (F.toPolicy w) μ) (θ t)) →
    ∀ (πstar : Policy S A), (∀ s, Vinf M πstar s = Vstar M s) →
    ∀ (astar : S → A), (∀ s, 0 < (πstar s) (astar s)) →
    (∀ s a, a ≠ astar s → Qstar M s a < Qstar M s (astar s)) →
    ∀ (ε : ℝ), 0 ≤ ε → (∀ s, 4 * ε < optGap M astar s) →
    ∀ (T : ℕ),
    (∀ t, T ≤ t → ∀ s', Vstar M s' - Vinf M (F.toPolicy (θ t)) s' ≤ ε) →
    ∃ c : ℝ, 0 < c ∧ ∀ t, c ≤ ⨅ s : S, (F.toPolicy (θ t) s) (astar s) :=
  fun M F hF hr hγ₀ hγ₁ μ θ hstep πstar hstar astar hastar hgap ε hε0 hsmall T hval =>
    g9_of_value_accuracy M F hF hr hγ₀ hγ₁ μ θ hstep πstar hstar astar hastar
      hgap ε hε0 hsmall T hval

end TypeMatch
