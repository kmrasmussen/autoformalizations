  -- bound the error
  have hbound : |trpoSurrogate M π π' s₀ - Vinf M π' s₀|
      ≤ (2 * tvMax π π' * (M.γ / (1 - M.γ) ^ 2)) * (2 * tvMax π π' * ε) := by
    rw [hgap]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hb : ∀ s ∈ (univ : Finset S),
        |(dinf M π s₀ s - dinf M π' s₀ s) * advGapInf M π π' s|
          ≤ |dinf M π' s₀ s - dinf M π s₀ s| * (2 * tvMax π π' * ε) := by
      intro s _
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left
        (abs_advGapInf_le M π π' hr hγ₀ hγ₁ ε hε s) (abs_nonneg _)
    refine le_trans (Finset.sum_le_sum hb) ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (dinf_l1_le M π π' hγ₀ hγ₁ s₀)
      (by positivity)
  -- unwind
  have hle : trpoSurrogate M π π' s₀ - Vinf M π' s₀
      ≤ (2 * tvMax π π' * (M.γ / (1 - M.γ) ^ 2)) * (2 * tvMax π π' * ε) :=
    le_trans (le_abs_self _) hbound
  have hconst : (2 * tvMax π π' * (M.γ / (1 - M.γ) ^ 2)) * (2 * tvMax π π' * ε)
      = 4 * M.γ * ε / (1 - M.γ) ^ 2 * tvMax π π' ^ 2 := by
    field_simp
    ring
  rw [hconst] at hle
  linarith

end Proofs
end PolicyGradient
