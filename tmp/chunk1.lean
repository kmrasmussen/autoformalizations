
/-! ### The occupancy-difference bound

`∑_s |d^{π'}(s₀,s) − d^{π}(s₀,s)| ≤ 2αγ/(1−γ)²`, proved through the
per-timestep bound `∑_s |visit^{π'}_t − visit^{π}_t| ≤ 2αt`. -/

/-- One transition step moves the `ℓ¹` mass by at most the policies' `ℓ¹` gap:
`∑_{s'} |P^{π'}(s'|s) − P^{π}(s'|s)| ≤ ∑_a |π'(a|s) − π(a|s)| ≤ 2α`. -/
theorem step_l1_le (M : FiniteMDP S A) (π π' : Policy S A) (s : S) :
    ∑ s', |step M π' s s' - step M π s s'| ≤ 2 * tvMax π π' := by
  refine le_trans ?_ (l1_le_two_tvMax π π' s)
  have hexp : ∀ s' : S, |step M π' s s' - step M π s s'|
      ≤ ∑ a, |(π s) a - (π' s) a| * (M.P s a) s' := by
    intro s'
    unfold step
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
    intro a _
    rw [← sub_mul, abs_mul, abs_of_nonneg ((M.P s a).nonneg s')]
    exact mul_le_mul_of_nonneg_right (le_of_eq (abs_sub_comm _ _)) ((M.P s a).nonneg s')
  refine le_trans (Finset.sum_le_sum fun s' _ => hexp s') (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, (M.P s a).sum_eq_one, mul_one]

/-- The occupancy at time `t` drifts by at most `2αt` in `ℓ¹`. -/
theorem visit_l1_le (M : FiniteMDP S A) (π π' : Policy S A) (s₀ : S) (t : ℕ) :
    ∑ s, |visit M π' t s₀ s - visit M π t s₀ s| ≤ 2 * tvMax π π' * t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit : ∀ s : S,
        visit M π' (t + 1) s₀ s - visit M π (t + 1) s₀ s
          = (∑ s', (visit M π' t s₀ s' - visit M π t s₀ s') * step M π' s' s)
            + ∑ s', visit M π t s₀ s' * (step M π' s' s - step M π s' s) := by
      intro s
      simp only [visit_succ]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun s' _ => by ring).symm
    -- bound each of the two pieces
    have hA : ∑ s, |∑ s', (visit M π' t s₀ s' - visit M π t s₀ s') * step M π' s' s|
        ≤ 2 * tvMax π π' * t := by
      refine le_trans (Finset.sum_le_sum fun s _ => Finset.abs_sum_le_sum_abs _ _) ?_
      rw [Finset.sum_comm]
      have : ∀ s' : S, ∑ s, |(visit M π' t s₀ s' - visit M π t s₀ s') * step M π' s' s|
          = |visit M π' t s₀ s' - visit M π t s₀ s'| := by
        intro s'
        have : ∀ s : S, |(visit M π' t s₀ s' - visit M π t s₀ s') * step M π' s' s|
            = |visit M π' t s₀ s' - visit M π t s₀ s'| * step M π' s' s := by
          intro s
          rw [abs_mul, abs_of_nonneg (step_nonneg M π' s' s)]
        rw [Finset.sum_congr rfl (fun s _ => this s), ← Finset.mul_sum,
          step_sum_eq_one M π' s', mul_one]
      rw [Finset.sum_congr rfl (fun s' _ => this s')]
      exact ih
    have hB : ∑ s, |∑ s', visit M π t s₀ s' * (step M π' s' s - step M π s' s)|
        ≤ 2 * tvMax π π' := by
      refine le_trans (Finset.sum_le_sum fun s _ => Finset.abs_sum_le_sum_abs _ _) ?_
      rw [Finset.sum_comm]
      have hb : ∀ s' : S, ∑ s, |visit M π t s₀ s' * (step M π' s' s - step M π s' s)|
          ≤ visit M π t s₀ s' * (2 * tvMax π π') := by
        intro s'
        have heq : ∀ s : S, |visit M π t s₀ s' * (step M π' s' s - step M π s' s)|
            = visit M π t s₀ s' * |step M π' s' s - step M π s' s| := by
          intro s
          rw [abs_mul, abs_of_nonneg (visit_nonneg M π t s₀ s')]
        rw [Finset.sum_congr rfl (fun s _ => heq s), ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (step_l1_le M π π' s')
          (visit_nonneg M π t s₀ s')
      refine le_trans (Finset.sum_le_sum fun s' _ => hb s') ?_
      rw [← Finset.sum_mul, visit_sum_eq_one M π t s₀, one_mul]
    calc ∑ s, |visit M π' (t + 1) s₀ s - visit M π (t + 1) s₀ s|
        ≤ ∑ s, (|∑ s', (visit M π' t s₀ s' - visit M π t s₀ s') * step M π' s' s|
              + |∑ s', visit M π t s₀ s' * (step M π' s' s - step M π s' s)|) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [hsplit s]
          exact abs_add _ _
      _ = (∑ s, |∑ s', (visit M π' t s₀ s' - visit M π t s₀ s') * step M π' s' s|)
            + ∑ s, |∑ s', visit M π t s₀ s' * (step M π' s' s - step M π s' s)| :=
          Finset.sum_add_distrib
      _ ≤ 2 * tvMax π π' * t + 2 * tvMax π π' := add_le_add hA hB
      _ = 2 * tvMax π π' * (t + 1 : ℕ) := by push_cast; ring
