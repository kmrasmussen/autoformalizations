theorem dinf_l1_le (M : FiniteMDP S A) (π π' : Policy S A)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s₀ : S) :
    ∑ s, |dinf M π' s₀ s - dinf M π s₀ s|
      ≤ 2 * tvMax π π' * (M.γ / (1 - M.γ) ^ 2) := by
  have hnorm : ‖M.γ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hγ₀]; exact hγ₁
  have hsum : Summable (fun t : ℕ => (t : ℝ) * M.γ ^ t) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  have htsum : ∑' t : ℕ, (t : ℝ) * M.γ ^ t = M.γ / (1 - M.γ) ^ 2 :=
    tsum_coe_mul_geometric_of_norm_lt_one hnorm
  have hsumv : ∀ s : S,
      Summable (fun t : ℕ => M.γ ^ t * |visit M π' t s₀ s - visit M π t s₀ s|) := by
    intro s
    refine Summable.of_nonneg_of_le (fun t => by positivity) (fun t => ?_)
      ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right 2)
    have h1 : visit M π' t s₀ s ≤ 1 := by
      have hle : visit M π' t s₀ s ≤ ∑ s', visit M π' t s₀ s' :=
        Finset.single_le_sum (fun s' _ => visit_nonneg M π' t s₀ s') (mem_univ s)
      rw [visit_sum_eq_one M π' t s₀] at hle; exact hle
    have h2 : visit M π t s₀ s ≤ 1 := by
      have hle : visit M π t s₀ s ≤ ∑ s', visit M π t s₀ s' :=
        Finset.single_le_sum (fun s' _ => visit_nonneg M π t s₀ s') (mem_univ s)
      rw [visit_sum_eq_one M π t s₀] at hle; exact hle
    have habs : |visit M π' t s₀ s - visit M π t s₀ s| ≤ 2 := by
      rw [abs_le]
      constructor <;>
        [linarith [visit_nonneg M π' t s₀ s, h2]; linarith [visit_nonneg M π t s₀ s, h1]]
    exact mul_le_mul_of_nonneg_left habs (pow_nonneg hγ₀ t)
  have hptwise : ∀ s : S, |dinf M π' s₀ s - dinf M π s₀ s|
      ≤ ∑' t : ℕ, M.γ ^ t * |visit M π' t s₀ s - visit M π t s₀ s| := by
    intro s
    have habs : ∀ t : ℕ, ‖M.γ ^ t * visit M π' t s₀ s - M.γ ^ t * visit M π t s₀ s‖
        = M.γ ^ t * |visit M π' t s₀ s - visit M π t s₀ s| := by
      intro t
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
    have hdiff : dinf M π' s₀ s - dinf M π s₀ s
        = ∑' t : ℕ, (M.γ ^ t * visit M π' t s₀ s - M.γ ^ t * visit M π t s₀ s) := by
      unfold dinf
      exact (Summable.tsum_sub (summable_dvisit M π' hγ₀ hγ₁ s₀ s)
        (summable_dvisit M π hγ₀ hγ₁ s₀ s)).symm
    have hsA : Summable (fun t : ℕ =>
        ‖M.γ ^ t * visit M π' t s₀ s - M.γ ^ t * visit M π t s₀ s‖) := by
      simpa only [habs] using hsumv s
    have hkey := norm_tsum_le_tsum_norm hsA
    rw [Real.norm_eq_abs] at hkey
    rw [hdiff]
    exact le_trans hkey (le_of_eq (tsum_congr habs))
  have hswap : ∑ s, ∑' t : ℕ, M.γ ^ t * |visit M π' t s₀ s - visit M π t s₀ s|
      = ∑' t : ℕ, ∑ s, M.γ ^ t * |visit M π' t s₀ s - visit M π t s₀ s| :=
    (Summable.tsum_finsetSum (fun s _ => hsumv s)).symm
  refine le_trans (Finset.sum_le_sum fun s _ => hptwise s) ?_
  rw [hswap]
  have hterm : ∀ t : ℕ, ∑ s, M.γ ^ t * |visit M π' t s₀ s - visit M π t s₀ s|
      ≤ (2 * tvMax π π') * ((t : ℝ) * M.γ ^ t) := by
    intro t
    rw [← Finset.mul_sum]
    nlinarith [pow_nonneg hγ₀ t, visit_l1_le M π π' s₀ t]
  have hsum2 : Summable (fun t : ℕ => (2 * tvMax π π') * ((t : ℝ) * M.γ ^ t)) :=
    hsum.mul_left _
  have hsum1 : Summable (fun t : ℕ =>
      ∑ s, M.γ ^ t * |visit M π' t s₀ s - visit M π t s₀ s|) :=
    Summable.of_nonneg_of_le (fun t => Finset.sum_nonneg fun s _ => by positivity)
      hterm hsum2
  refine le_trans (Summable.tsum_le_tsum hterm hsum1 hsum2) (le_of_eq ?_)
  rw [Summable.tsum_mul_left, htsum]

end Proofs
end PolicyGradient
