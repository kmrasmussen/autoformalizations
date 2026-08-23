      = ∑ s, (dinf M π s₀ s - dinf M π' s₀ s) * advGapInf M π π' s := by
    have hsplit : ∑ s, (dinf M π s₀ s - dinf M π' s₀ s) * advGapInf M π π' s
        = (∑ s, dinf M π s₀ s * advGapInf M π π' s)
          - ∑ s, dinf M π' s₀ s * advGapInf M π π' s := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit, hL, hη]
    ring
