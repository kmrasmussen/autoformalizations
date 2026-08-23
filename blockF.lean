
section CycleBroken

/-- **Mei's Lemma 9 from VALUE accuracy alone — the cycle is broken.**

The main result of this file.  Mei's Claim III cites AKM Theorem 5.1 for
`π_t(a*(s)|s) → 1`, a statement about the **policy**; AKM Theorem 5.1's route in
this repo reduces back to Lemma 9, which is the circular dependency.

This theorem needs no policy-space input at all.  Its only hypothesis about the
trajectory is

  `hval` :  eventually `V*(s') − V^{π_t}(s') ≤ ε` at every state,

for a single `ε` strictly below `Δ*/4`, where `Δ*` is the MDP's optimal value
gap.  The chain:

1. `Qstar_sub_Qinf_le` turns `hval` into `R₂(s)` at every state.
2. `Q_dominant_of_R2` (Mei's Eq. (304)–(309), static) turns `R₂(s)` into the
   `Q`-separation `Q^{π_t}(s,a*) − Q^{π_t}(s,a) ≥ Δ*(s)/2`.
3. `mass_lower_of_value_accuracy` turns the separation plus `hval` into
   `π_t(a*(s)|s) ≥ 1 − ε/(Δ*(s)/2) > 1/2`, hence mass-dominance — **derived,
   not assumed**.
4. `g9_of_single_entry` closes.

Step 3 is what removes the citation.  Mei need `π_t(a*|s) → 1`; the region
`N_c(s)` only ever asks for `π_t(a*|s) ≥ c(s)/(c(s)+1)`, and `c(s)/(c(s)+1)` is
a threshold below `1`, so a *quantitative* mass bound suffices where they used a
limit.  The bound is available from the value side because off-`a*` mass is paid
for at rate `Δ*(s)/2` in the value. -/
theorem g9_of_value_accuracy (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : S) (θ : ℕ → E S A)
    (hstep : ∀ t, θ (t + 1)
      = θ t + ((1 - M.γ) ^ 3 / 8) • gradient (fun w => Vinf M (F.toPolicy w) μ) (θ t))
    (πstar : Policy S A) (hstar : ∀ s, Vinf M πstar s = Vstar M s)
    (astar : S → A) (hastar : ∀ s, 0 < (πstar s) (astar s))
    (hgap : ∀ s a, a ≠ astar s → Qstar M s a < Qstar M s (astar s))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hsmall : ∀ s, 4 * ε < optGap M astar s)
    (T : ℕ)
    (hval : ∀ t, T ≤ t → ∀ s', Vstar M s' - Vinf M (F.toPolicy (θ t)) s' ≤ ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, c ≤ ⨅ s : S, (F.toPolicy (θ t) s) (astar s) := by
  classical
  have hΔ0 : ∀ s, 0 ≤ optGap M astar s := fun s => optGap_nonneg M astar s hgap
  have hΔpos : ∀ s, 0 < optGap M astar s := fun s => by
    have := hsmall s; linarith [hε0]
  -- Step 1+2: the `Q`-separation at every state, from time `T` on
  have hsep : ∀ t, T ≤ t → ∀ s, ∀ a, a ≠ astar s →
      Qinf M (F.toPolicy (θ t)) s a
        ≤ Qinf M (F.toPolicy (θ t)) s (astar s) - optGap M astar s / 2 := by
    intro t ht s a ha
    have hR2 : Qstar M s (astar s) - optGap M astar s / 2
        ≤ Qinf M (F.toPolicy (θ t)) s (astar s) := by
      have := Qstar_sub_Qinf_le M hγ₀ hγ₁ (F.toPolicy (θ t)) ε hε0 (hval t ht) s (astar s)
      have := hsmall s
      linarith
    have := Q_sep_of_R2 M hr hγ₀ hγ₁ (F.toPolicy (θ t)) s astar (optGap M astar s)
      (fun a ha => optGap_le M astar s a ha) hR2 a ha
    linarith
  -- Step 3: mass-dominance at time `T`, DERIVED from the value bound
  have hmassT : ∀ s, ∀ a, (F.toPolicy (θ T) s) a ≤ (F.toPolicy (θ T) s) (astar s) := by
    intro s
    have hQstar : Qstar M s (astar s) = Vstar M s :=
      gap_Qstar_astar M hr hγ₀ hγ₁ πstar hstar astar hastar s
    have hlow : 1 - ε / (optGap M astar s / 2) ≤ (F.toPolicy (θ T) s) (astar s) :=
      mass_lower_of_value_accuracy M hr hγ₀ hγ₁ (F.toPolicy (θ T)) s astar
        (optGap M astar s / 2) ε (by linarith [hΔpos s]) hQstar
        (hsep T le_rfl s) (hval T le_rfl s)
    -- `4ε < Δ` gives `ε / (Δ/2) < 1/2`, so the mass exceeds `1/2`
    have hhalf : (1:ℝ)/2 ≤ (F.toPolicy (θ T) s) (astar s) := by
      have hd : (0:ℝ) < optGap M astar s / 2 := by linarith [hΔpos s]
      have : ε / (optGap M astar s / 2) ≤ 1/2 := by
        rw [div_le_iff₀ hd]
        have := hsmall s; linarith
      linarith
    exact fun a => by
      by_cases ha : a = astar s
      · exact le_of_eq (by rw [ha])
      · exact le_of_half_le (F.toPolicy (θ T) s) (astar s) a ha hhalf
  -- Step 4
  refine g9_of_single_entry M F hF hr hγ₀ hγ₁ μ θ hstep astar (fun _ => T) ?_ hmassT
  intro s t ht a
  by_cases ha : a = astar s
  · exact le_of_eq (by rw [ha])
  · have := hsep t ht s a ha
    linarith [hΔpos s]

end CycleBroken
