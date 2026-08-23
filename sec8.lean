
/-! ## 8. The zero-mean identity in the bounded regime — the last structural fact

One identity remains unused: `AKM51b.sum_pi_advInf_self`,
`∑_a π_t(a|s) A^{(t)}(s,a) = 0`.  Split along a two-element tied set
`Z = {a₀, b}` it reads

```
p_t α_t + q_t β_t = ε_t,        ε_t := - ∑_{a ∉ Z} π_t(a|s) A^{(t)}(s,a)      (♣)
```

and `ε_t ≥ 0` once the untied advantages have settled to `≤ 0`
(`Conv6.exists_tied_adv_nonneg`'s hypothesis).  So in the bounded regime the
*sum* `p_tα_t + q_tβ_t` is known — it is the abandoned block's contribution —
while the *difference* `p_tα_t - q_tβ_t` is the gap increment (§4).

`tied_pair_sum_eq_untied` records `(♣)`.  It closes the structural inventory:
`(♣)` and `gap_increment_closed_form` together express `p_tα_t` and `q_tβ_t`
individually in terms of `ε_t` and the increment, so the trajectory is fully
determined by the pair `(ε_t, g_{t+1}-g_t)`.

**And it does not close the goal, for a reason worth recording.**  Convergence
of `g` needs `∑_t (p_tα_t - q_tβ_t)` to converge.  `(♣)` gives the companion sum
`∑_t (p_tα_t + q_tβ_t) = ∑_t ε_t`, and *that* series also diverges: `ε_t` is a
positive combination of abandoned masses with the fixed weights of
`Conv7.gapSource_eq_tied_sum`, and those masses decay like `1/t` under softmax
policy gradient — the same logarithm again.  Knowing a divergent companion sum
constrains nothing about the sum of interest, since the two differ by
`2∑_t q_tβ_t`, which is exactly as unknown as the original.

So `(♣)` relocates the difficulty rather than removing it, and with it every
identity in the repo has now been tried against the residual. -/

/-- **The zero-mean identity, split along a two-element tied set.**  For
distinct `a₀, b`, the tied pair's mass-weighted advantages sum to minus the
untied block's. -/
theorem tied_pair_sum_eq_untied (M : FiniteMDP S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (s : S) (a₀ b : A) (hne : a₀ ≠ b) :
    (π s) a₀ * advInf M π s a₀ + (π s) b * advInf M π s b
      = - ∑ a ∈ (Finset.univ.erase a₀).erase b, (π s) a * advInf M π s a := by
  classical
  have hzero := sum_pi_advInf_self M hr hγ₀ hγ₁ π s
  have hb : b ∈ Finset.univ.erase a₀ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩
  have h1 : ∑ a, (π s) a * advInf M π s a
      = (π s) a₀ * advInf M π s a₀
        + ∑ a ∈ Finset.univ.erase a₀, (π s) a * advInf M π s a :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ a₀)).symm
  have h2 : ∑ a ∈ Finset.univ.erase a₀, (π s) a * advInf M π s a
      = (π s) b * advInf M π s b
        + ∑ a ∈ (Finset.univ.erase a₀).erase b, (π s) a * advInf M π s a :=
    (Finset.add_sum_erase _ _ hb).symm
  rw [h1, h2] at hzero
  linarith
