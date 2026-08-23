
section ClaimIIIWeakened

/-- **Mei's `Δ*(s)`, the optimal value gap at a state**, as an explicit number:
the least strict `Q*`-margin `a*(s)` enjoys over its competitors. -/
def optGap (M : FiniteMDP S A) (astar : S → A) (s : S) : ℝ :=
  ⨅ a : {a : A // a ≠ astar s}, (Qstar M s (astar s) - Qstar M s a.1)

/-- `hgap` makes `optGap` positive — provided some action differs from `a*(s)`.

The subtype `{a // a ≠ astar s}` is finite; if it is empty the `iInf` is
Mathlib's junk value, which is why `hne` is required rather than assumed away. -/
theorem optGap_pos (M : FiniteMDP S A) (astar : S → A) (s : S)
    (hgap : ∀ s a, a ≠ astar s → Qstar M s a < Qstar M s (astar s))
    [Nonempty {a : A // a ≠ astar s}] :
    0 < optGap M astar s := by
  classical
  have : ∀ a : {a : A // a ≠ astar s},
      0 < Qstar M s (astar s) - Qstar M s a.1 := fun a => by
    have := hgap s a.1 a.2
    linarith
  exact lt_ciInf_iff (Finite.bddBelow_range _) |>.mpr this

/-- `optGap` really is a lower bound on every competitor's margin. -/
theorem optGap_le (M : FiniteMDP S A) (astar : S → A) (s : S)
    (a : A) (ha : a ≠ astar s) :
    optGap M astar s ≤ Qstar M s (astar s) - Qstar M s a :=
  ciInf_le (Finite.bddBelow_range _) (⟨a, ha⟩ : {a : A // a ≠ astar s})

/-- **Lemma 9 from value accuracy plus a single mass-dominance time.**

This is Mei's Claim III with its convergence input *split*, and only the weaker
half kept in policy space.

* `hval` is item (2)+(3) of Claim III: from `t₂ s` on, the value is within
  `Δ*(s)/2` of optimal **at every state**.  It is a statement about `V^{π_t}`
  only — no policy convergence.
* `hmass` is item (1), and it is required at the **single** time `T s`, not in
  the limit: `a*(s)` merely has to carry the largest mass once.

Together they give Mei's nice region, and `g9_of_single_entry` finishes.  Note
`hmass` is *strictly weaker* than `π_t(a*(s)|s) → 1`: it does not ask for a
limit, only for one instant of dominance. -/
theorem g9_of_value_accuracy_and_single_mass (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : S) (θ : ℕ → E S A)
    (hstep : ∀ t, θ (t + 1)
      = θ t + ((1 - M.γ) ^ 3 / 8) • gradient (fun w => Vinf M (F.toPolicy w) μ) (θ t))
    (astar : S → A)
    (hgap : ∀ s a, a ≠ astar s → Qstar M s a < Qstar M s (astar s))
    (T : S → ℕ)
    (hval : ∀ s, ∀ t, T s ≤ t → ∀ s',
      Vstar M s' - Vinf M (F.toPolicy (θ t)) s' ≤ optGap M astar s / 2)
    (hmass : ∀ s, ∀ a, (F.toPolicy (θ (T s)) s) a ≤ (F.toPolicy (θ (T s)) s) (astar s))
    (hΔ0 : ∀ s, 0 ≤ optGap M astar s) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, c ≤ ⨅ s : S, (F.toPolicy (θ t) s) (astar s) := by
  refine g9_of_single_entry M F hF hr hγ₀ hγ₁ μ θ hstep astar T ?_ hmass
  intro s t ht
  -- `R₂(s)` at time `t`, from the uniform value accuracy
  have hR2 : Qstar M s (astar s) - optGap M astar s / 2
      ≤ Qinf M (F.toPolicy (θ t)) s (astar s) := by
    have := Qstar_sub_Qinf_le M hγ₀ hγ₁ (F.toPolicy (θ t)) (optGap M astar s / 2)
      (by linarith [hΔ0 s]) (hval s t ht) s (astar s)
    linarith
  exact Q_dominant_of_R2 M hr hγ₀ hγ₁ (F.toPolicy (θ t)) s astar
    (optGap M astar s) (hΔ0 s)
    (fun a ha => optGap_le M astar s a ha) hR2

end ClaimIIIWeakened
