
/-! ## 5. Type match

Each main result restated with its own binders, inhabited by the proof term
above.  Nothing is re-proved; this section exists so that the statements can be
read without the surrounding `variable` block, and so that any drift between
what the file claims and what it proves would be a compile error. -/

section TypeMatch

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-- Type match for the refutation of the proposed value-accuracy composition:
a persistent gap `V*(μ) − L` and an accuracy `ε` cannot coexist with `ε` below
the gap.  See `no_small_accuracy_under_subopt`. -/
theorem typeMatch_no_small_accuracy_under_subopt
    (M : FiniteMDP S A) (π : Policy S A) (μ : S) (L ε : ℝ)
    (hsub : Vinf M π μ ≤ L) (hlt : L < Vstar M μ)
    (hsmall : ε < Vstar M μ - L) :
    ¬ (Vstar M μ - Vinf M π μ ≤ ε) :=
  no_small_accuracy_under_subopt (M := M) π μ L ε hsub hlt hsmall

/-- Type match for the one-sided mass/gap inequality: the mass deficit at `a*`
is bounded **above** by the value gap, not below it, so a persistent gap yields
no lower bound on the suboptimal mass.  See `mass_deficit_le_value_gap`. -/
theorem typeMatch_mass_deficit_le_value_gap
    (M : FiniteMDP S A) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (s : S) (astar : S → A) (δ : ℝ)
    (hQstar : Qstar M s (astar s) = Vstar M s)
    (hsep : ∀ a, a ≠ astar s → Qinf M π s a ≤ Qinf M π s (astar s) - δ) :
    δ * (1 - (π s) (astar s)) ≤ Vstar M s - Vinf M π s :=
  mass_deficit_le_value_gap (M := M) hr hγ₀ hγ₁ π s astar δ hQstar hsep

/-- Type match for the upgrade lemma: zero advantage at the single action
`a*(s)`, at every `s`, already forces optimality at every start state.  See
`vinf_eq_vstar_of_adv_astar_zero`. -/
theorem typeMatch_vinf_eq_vstar_of_adv_astar_zero
    (M : FiniteMDP S A) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (πstar : Policy S A) (hstar : ∀ s, Vinf M πstar s = Vstar M s)
    (astar : S → A) (hastar : ∀ s, 0 < (πstar s) (astar s))
    (π : Policy S A) (hadv : ∀ s, advInf M π s (astar s) = 0) (s₀ : S) :
    Vinf M π s₀ = Vstar M s₀ :=
  vinf_eq_vstar_of_adv_astar_zero (M := M) hr hγ₀ hγ₁ πstar hstar astar hastar
    π hadv s₀

/-- Type match for the main deliverable: `AKM51.tendsto_vstar_of_limit_optimal`'s
`hclosed`, discharged from `AstarInLimitSupport`.  See
`hclosed_of_astarInLimitSupport`. -/
theorem typeMatch_hclosed
    (M : FiniteMDP S A) (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : S) (θ : ℕ → E S A) (htraj : AscentTraj M F μ θ) (hasc : VecAscent M F μ)
    (πstar : Policy S A) (hstar : ∀ s, Vinf M πstar s = Vstar M s)
    (astar : S → A) (hastar : ∀ s, 0 < (πstar s) (astar s))
    (hsupp : AstarInLimitSupport M F μ θ astar) :
    ∀ L : ℝ, Tendsto (fun t => Vinf M (F.toPolicy (θ t)) μ) atTop (nhds L) →
      Vstar M μ ≤ L :=
  fun L hL => hclosed_of_astarInLimitSupport (M := M) F hF hr hγ₀ hγ₁ μ θ htraj
    hasc πstar hstar astar hastar hsupp L hL

/-- Type match for the frozen conclusion itself, under `AstarInLimitSupport`.
See `tendsto_vstar_of_astarInLimitSupport`. -/
theorem typeMatch_tendsto_vstar
    (M : FiniteMDP S A) (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : S) (θ : ℕ → E S A) (htraj : AscentTraj M F μ θ) (hasc : VecAscent M F μ)
    (πstar : Policy S A) (hstar : ∀ s, Vinf M πstar s = Vstar M s)
    (astar : S → A) (hastar : ∀ s, 0 < (πstar s) (astar s))
    (hsupp : AstarInLimitSupport M F μ θ astar) :
    Tendsto (fun t => Vinf M (F.toPolicy (θ t)) μ) atTop (nhds (Vstar M μ)) :=
  tendsto_vstar_of_astarInLimitSupport (M := M) F hF hr hγ₀ hγ₁ μ θ htraj hasc
    πstar hstar astar hastar hsupp

end TypeMatch
