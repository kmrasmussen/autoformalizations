
/-! ## 3. The upgrade lemma: `a*` alone suffices

This is the genuinely new mathematical content of the file, and it is what lets
the final hypothesis be about a **single action per state** rather than all of
them.

`AKM51b.vinf_eq_vstar_of_adv_nonpos` needs `A^π(s,a) ≤ 0` for every `s` and
every `a` — `|S|·|A|` facts.  But `perfDiffInf` compared against a *deterministic*
comparator only ever evaluates the advantage at that comparator's one action per
state.  So if the comparator is the optimal-action selector `a*`, only the
`|S|` numbers `A^π(s, a*(s))` matter, and `A^π(s,a*(s)) = 0` at every `s`
already forces `V^π = V^{a*} = V*`. -/

/-- **`V^{detPolicy astar} = V^π` when `A^π` vanishes at `a*` everywhere.**

`perfDiffInf` with comparator `detPolicy astar`: the inner sum
`∑ₐ (detPolicy astar s) a · A^π(s,a)` collapses to the single term
`A^π(s, a*(s))`, which vanishes by hypothesis, so the whole occupancy-weighted
sum is `0` regardless of the occupancy. -/
theorem vinf_detPolicy_eq_of_adv_astar_zero
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (astar : S → A)
    (hadv : ∀ s, advInf M π s (astar s) = 0) (s₀ : S) :
    Vinf M (detPolicy astar) s₀ = Vinf M π s₀ := by
  have hpd := perfDiffInf M π (detPolicy astar) hr hγ₀ hγ₁ s₀
  have hzero : pdInf M π (detPolicy astar) s₀ = 0 := by
    unfold pdInf
    refine Finset.sum_eq_zero fun s _ => ?_
    have : advGapInf M π (detPolicy astar) s = 0 := by
      unfold advGapInf
      rw [sum_detPolicy astar s (fun a => advInf M π s a)]
      exact hadv s
    rw [this, mul_zero]
  linarith [hpd, hzero]

/-- **The optimal-action selector is an optimal policy, under `hgap`.**

If `πstar` is optimal everywhere and puts positive mass on `astar s` at each `s`,
then `V^{detPolicy astar} = V*` pointwise.

Proof: `optimal_support_greedy_proof` says every action in an optimal policy's
support attains `Q*(s,·) = V*(s)`, so `Q*(s, astar s) = V*(s)`.  The
deterministic policy `detPolicy astar` therefore satisfies the optimality
Bellman equation at every state, and the value of a policy solving it is `V*` —
obtained here by running `vinf_detPolicy_eq_of_adv_astar_zero` against `πstar`
itself, whose advantage at `astar s` vanishes because `astar s` is in its
support and `πstar` is optimal. -/
theorem vinf_detPolicy_astar_eq_vstar
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (πstar : Policy S A) (hstar : ∀ s, Vinf M πstar s = Vstar M s)
    (astar : S → A) (hastar : ∀ s, 0 < (πstar s) (astar s)) (s₀ : S) :
    Vinf M (detPolicy astar) s₀ = Vstar M s₀ := by
  have hadv : ∀ s, advInf M πstar s (astar s) = 0 := by
    intro s
    have h := optimal_support_greedy_proof M hr hγ₀ hγ₁ πstar s (hstar s)
      (astar s) (hastar s)
    -- `h : Q*(s, astar s) = V*(s)`; rewrite `Vstar` into `Vinf πstar` and unfold
    have hQ : Qinf M πstar s (astar s) = Vinf M πstar s := by
      unfold Qinf
      rw [hstar s]
      -- `∑ s', P(s'|s,a*) * Vinf πstar s' = ∑ s', P(s'|s,a*) * Vstar s'`
      have hcongr : ∑ s', (M.P s (astar s)) s' * Vinf M πstar s'
          = ∑ s', (M.P s (astar s)) s' * Vstar M s' :=
        Finset.sum_congr rfl fun s' _ => by rw [hstar s']
      rw [hcongr]
      exact h
    rw [advInf_eq, hQ, sub_self]
  rw [vinf_detPolicy_eq_of_adv_astar_zero (M := M) hr hγ₀ hγ₁ πstar astar hadv s₀,
    hstar s₀]

/-- **The upgrade lemma.**  `A^π(s, a*(s)) = 0` at every `s` forces `V^π = V*`.

This is what makes a *single-action* hypothesis enough where
`AKM51b.vinf_eq_vstar_of_adv_nonpos` asked for all actions.  Note that no
occupancy positivity and no support hypothesis on `π` appears: the comparator
supplies the weights, and they are annihilated by `hadv` whatever they are. -/
theorem vinf_eq_vstar_of_adv_astar_zero
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (πstar : Policy S A) (hstar : ∀ s, Vinf M πstar s = Vstar M s)
    (astar : S → A) (hastar : ∀ s, 0 < (πstar s) (astar s))
    (π : Policy S A) (hadv : ∀ s, advInf M π s (astar s) = 0) (s₀ : S) :
    Vinf M π s₀ = Vstar M s₀ := by
  rw [← vinf_detPolicy_eq_of_adv_astar_zero (M := M) hr hγ₀ hγ₁ π astar hadv s₀]
  exact vinf_detPolicy_astar_eq_vstar (M := M) hr hγ₀ hγ₁ πstar hstar astar hastar s₀
