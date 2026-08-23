
/-! ## 6. Mei Theorem 6, conditional on the step size being admissible

Everything Theorem 6 needs is now available *except* the compatibility of its
**pinned** step size with this repo's Lemma 14 constant — see §4. The theorem is
therefore proved with `η` free and one extra hypothesis `hηβ : η ≤ 1/β`, which
is precisely the ascent-lemma side condition Mei discharges with
`η = 1/β_paper`. Substituting Mei's `η` requires `β_ours ≤ β_paper`, which is
false here (§4). -/

section Theorem6

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-- **The soft `ρ ← μ` transfer.** `Ṽ*(ρ) − Ṽ^π(ρ) ≤ ‖1/μ‖_∞·(Ṽ*(μ) − Ṽ^π(μ))`.
Same argument as `Mei4C.VstarDist_sub_le_invMu`, over `VsoftStarDisc`. -/
theorem VsoftStar_sub_le_invMu (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (μ ρ : Dist S) (hμ : ∀ s, 0 < μ s) :
    (∑ s, ρ s * VsoftStarDisc M τ s) - (∑ s, ρ s * VsoftDisc M π τ s)
      ≤ invMuSup μ
          * ((∑ s, μ s * VsoftStarDisc M τ s) - ∑ s, μ s * VsoftDisc M π τ s) := by
  classical
  have hΔ : ∀ s, 0 ≤ VsoftStarDisc M τ s - VsoftDisc M π τ s := fun s => by
    have := VsoftDisc_le_VsoftStarDisc M τ hτ.le hr hγ₀ hγ₁ π s; linarith
  have hL : (∑ s, ρ s * VsoftStarDisc M τ s) - (∑ s, ρ s * VsoftDisc M π τ s)
      = ∑ s, ρ s * (VsoftStarDisc M τ s - VsoftDisc M π τ s) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hR : invMuSup μ
        * ((∑ s, μ s * VsoftStarDisc M τ s) - ∑ s, μ s * VsoftDisc M π τ s)
      = ∑ s, (invMuSup μ * μ s) * (VsoftStarDisc M τ s - VsoftDisc M π τ s) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hL, hR]
  refine Finset.sum_le_sum fun s _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (hΔ s)
  refine le_trans ?_ (one_le_invMuSup_mul μ hμ s)
  have h1 : ρ s ≤ ∑ x, ρ x := Finset.single_le_sum (fun x _ => ρ.nonneg x) (mem_univ s)
  rw [ρ.sum_eq_one] at h1
  exact h1

/-- The mismatch constant available at `ρ = μ` with full support:
`d^{π*_τ}_μ(s) ≤ m · d^{π_θ}_μ(s)` with `m = 1/((1−γ)·min_s μ(s))`, because
`d^π_μ ≤ 1/(1−γ)` and `μ(s) ≤ d^{π_θ}_μ(s)`. -/
theorem dinfDist_le_mul_dinfDist (M : FiniteMDP S A) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π π' : Policy S A) (μ : Dist S) (hμ : ∀ s, 0 < μ s) (s : S) :
    dinfDist M π' μ s ≤ (invMuSup μ / (1 - M.γ)) * dinfDist M π μ s := by
  have hpos : (0:ℝ) < 1 - M.γ := by linarith
  have h1 : dinfDist M π' μ s ≤ 1 / (1 - M.γ) := dinfDist_le_one_div M hγ₀ hγ₁ π' μ s
  have h2 : μ s ≤ dinfDist M π μ s := mu_le_dinfDist M hγ₀ hγ₁ π μ s
  have h3 : (1:ℝ) ≤ invMuSup μ * μ s := one_le_invMuSup_mul μ hμ s
  have hiv : (0:ℝ) < invMuSup μ := invMuSup_pos μ hμ
  have h4 : (1:ℝ) ≤ invMuSup μ * dinfDist M π μ s := by nlinarith [h2, h3, hiv]
  have : 1 / (1 - M.γ) ≤ (invMuSup μ / (1 - M.γ)) * dinfDist M π μ s := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpos]
    linarith
  linarith

end Theorem6
