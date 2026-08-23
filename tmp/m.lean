
/-! ### The KL corollary -/

/-- `tvMax` is attained: `S` is a nonempty finite type, so the `ciSup` defining
it is a maximum. -/
theorem tvMax_eq_tvAt (π π' : Policy S A) : ∃ s : S, tvMax π π' = tvAt π π' s := by
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image (univ : Finset S) (tvAt π π')
    ⟨Classical.arbitrary S, mem_univ _⟩
  refine ⟨s, le_antisymm ?_ (tvAt_le_tvMax π π' s)⟩
  exact ciSup_le fun s' => hs s' (mem_univ s')

/-- **TRPO eq. (9)** (`trpo_kl_bound`), the KL form of the improvement bound.

The frozen `hkl : ∀ s, tvAt π π' s ^ 2 ≤ klMax` already carries the Pinsker step
(`D_TV(p‖q)² ≤ D_KL(p‖q)`) as a hypothesis, so what is left is to move the
per-state bound to the max: `tvMax` is a supremum over a nonempty *finite*
type, hence attained (`tvMax_eq_tvAt`), so `tvMax² ≤ klMax` follows and
`trpo_theorem1_proof` applies with `klMax` substituted for `α²`. -/
theorem trpo_kl_bound_proof (M : FiniteMDP S A) (π π' : Policy S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (ε : ℝ) (hε : ∀ s a, |advInf M π s a| ≤ ε)
    (klMax : ℝ) (hkl : ∀ s, tvAt π π' s ^ 2 ≤ klMax) (s₀ : S) :
    trpoSurrogate M π π' s₀ - 4 * M.γ * ε / (1 - M.γ) ^ 2 * klMax
      ≤ Vinf M π' s₀ := by
  have hεnn : 0 ≤ ε := le_trans (abs_nonneg _) (hε s₀ (Classical.arbitrary A))
  have hpos : (0:ℝ) < (1 - M.γ) ^ 2 := by positivity
  obtain ⟨s, hs⟩ := tvMax_eq_tvAt (A := A) π π'
  have hsq : tvMax π π' ^ 2 ≤ klMax := by rw [hs]; exact hkl s
  have hC : 0 ≤ 4 * M.γ * ε / (1 - M.γ) ^ 2 := by positivity
  have hmono : 4 * M.γ * ε / (1 - M.γ) ^ 2 * tvMax π π' ^ 2
      ≤ 4 * M.γ * ε / (1 - M.γ) ^ 2 * klMax :=
    mul_le_mul_of_nonneg_left hsq hC
  have := trpo_theorem1_proof M π π' hr hγ₀ hγ₁ ε hε s₀
  linarith
