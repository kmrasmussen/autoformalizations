      = ∑' t : ℕ, ∑ s, M.γ ^ t * |visit M π' t s₀ s - visit M π t s₀ s| :=
    (Summable.tsum_finsetSum (fun s _ => hsumv s)).symm
  refine le_trans (Finset.sum_le_sum fun s _ => hptwise s) ?_
  rw [hswap]
  have hterm : ∀ t : ℕ, ∑ s, M.γ ^ t * |visit M π' t s₀ s - visit M π t s₀ s|
      ≤ (2 * tvMax π π') * ((t : ℝ) * M.γ ^ t) := by
    intro t
    rw [← Finset.mul_sum]
    have := visit_l1_le M π π' s₀ t
    nlinarith [pow_nonneg hγ₀ t, visit_l1_le M π π' s₀ t]
  have hsum2 : Summable (fun t : ℕ => (2 * tvMax π π') * ((t : ℝ) * M.γ ^ t)) :=
    hsum.mul_left _
  have hsum1 : Summable (fun t : ℕ => ∑ s, M.γ ^ t * |visit M π' t s₀ s - visit M π t s₀ s|) := by
    refine Summable.of_nonneg_of_le (fun t => Finset.sum_nonneg fun s _ => by positivity)
      hterm hsum2
  refine le_trans (Summable.tsum_le_tsum hterm hsum1 hsum2) (le_of_eq ?_)
  rw [Summable.tsum_mul_left, htsum]

end Proofs
end PolicyGradient
