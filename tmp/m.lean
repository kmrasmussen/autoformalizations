
/-! ### Type-match controls

Each frozen goal's statement is re-stated here **verbatim** with its own binders
and checked to be inhabited by the corresponding proof term. If a proof had a
weaker or differently-shaped type, these would fail to elaborate — this is the
`rfl` negative control the frozen-statement discipline calls for. -/

section TypeMatch

example : ∀ (M : FiniteMDP S A) (π π' : Policy S A),
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 → ∀ (s₀ : S),
    Vinf M π' s₀ - Vinf M π s₀
      = ∑ s, dinf M π' s₀ s * ∑ a, (π' s) a * advInf M π s a :=
  fun M π π' hr hγ₀ hγ₁ s₀ => trpo_lemma1_proof M π π' hr hγ₀ hγ₁ s₀

example : ∀ (M : FiniteMDP S A) (π π' : Policy S A),
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (ε : ℝ), (∀ s a, |advInf M π s a| ≤ ε) → ∀ (s₀ : S),
    trpoSurrogate M π π' s₀ - 4 * M.γ * ε / (1 - M.γ) ^ 2 * tvMax π π' ^ 2
      ≤ Vinf M π' s₀ :=
  fun M π π' hr hγ₀ hγ₁ ε hε s₀ => trpo_theorem1_proof M π π' hr hγ₀ hγ₁ ε hε s₀

example : ∀ (M : FiniteMDP S A) (π π' : Policy S A),
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (ε : ℝ), (∀ s a, |advInf M π s a| ≤ ε) →
    ∀ (klMax : ℝ), (∀ s, tvAt π π' s ^ 2 ≤ klMax) → ∀ (s₀ : S),
    trpoSurrogate M π π' s₀ - 4 * M.γ * ε / (1 - M.γ) ^ 2 * klMax
      ≤ Vinf M π' s₀ :=
  fun M π π' hr hγ₀ hγ₁ ε hε klMax hkl s₀ =>
    trpo_kl_bound_proof M π π' hr hγ₀ hγ₁ ε hε klMax hkl s₀

end TypeMatch

#print axioms trpo_lemma1_proof
#print axioms trpo_theorem1_proof
#print axioms trpo_kl_bound_proof
#print axioms abs_advGapInf_le
#print axioms dinf_l1_le
#print axioms visit_l1_le
#print axioms step_l1_le
#print axioms l1_le_two_tvMax
#print axioms tvMax_eq_tvAt
#print axioms tvMax_nonneg
#print axioms tvAt_le_tvMax
#print axioms tvAt_nonneg
