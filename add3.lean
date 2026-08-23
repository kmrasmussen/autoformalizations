
/-! ### 3a. The abstract barrier lemma

Everything about the MDP has been stripped out: what remains is a statement
about a real sequence of logit vectors whose increments sum to zero and are
non-negative on any coordinate whose softmax probability has fallen below a
threshold. This is the exact combinatorial content of Mei's Eqs. (548)–(562),
with the limit argument replaced by an induction. -/

section Barrier

variable {A : Type*} [Fintype A] [Nonempty A]

/-- The logits centred at their mean. Softmax is invariant under this shift and
`∑ a, centLogit u a = 0`. -/
noncomputable def centLogit (u : A → ℝ) (a : A) : ℝ :=
  u a - (∑ a', u a') / (Fintype.card A : ℝ)

theorem sum_centLogit (u : A → ℝ) : ∑ a, centLogit u a = 0 := by
  have hK : (0:ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold centLogit
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem softmax_centLogit (u : A → ℝ) (a : A) :
    (softmax (centLogit u)) a = (softmax u) a := by
  set c : ℝ := (∑ a', u a') / (Fintype.card A : ℝ) with hc
  have h : centLogit u = fun a => u a + (-c) := by
    funext b; unfold centLogit; ring
  rw [h]
  exact congrFun (congrArg Dist.prob (softmax_add_const u (-c))) a

/-- A centred coordinate dominates its own softmax probability: since the
centred logits sum to zero their maximum is `≥ 0`, so the softmax denominator
is `≥ 1`. -/
theorem softmax_le_exp_centLogit (u : A → ℝ) (a : A) :
    (softmax u) a ≤ Real.exp (centLogit u a) := by
  classical
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image (univ : Finset A)
    (fun a => centLogit u a) univ_nonempty
  have hK : (0:ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  -- the max of a zero-sum family is nonnegative
  have hb0 : (0:ℝ) ≤ centLogit u b := by
    by_contra hneg
    push_neg at hneg
    have : ∑ a, centLogit u a < 0 := by
      calc ∑ a, centLogit u a ≤ ∑ _a : A, centLogit u b :=
            Finset.sum_le_sum fun a _ => hb a (mem_univ a)
        _ = (Fintype.card A : ℝ) * centLogit u b := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ < 0 := mul_neg_of_pos_of_neg hK hneg
    rw [sum_centLogit] at this; exact absurd this (lt_irrefl 0)
  have hden : (1:ℝ) ≤ ∑ a', Real.exp (centLogit u a') := by
    calc (1:ℝ) = Real.exp 0 := (Real.exp_zero).symm
      _ ≤ Real.exp (centLogit u b) := Real.exp_le_exp.mpr hb0
      _ ≤ ∑ a', Real.exp (centLogit u a') :=
          Finset.single_le_sum (f := fun a' => Real.exp (centLogit u a'))
            (fun a' _ => (Real.exp_pos _).le) (mem_univ b)
  rw [← softmax_centLogit u a, softmax_apply]
  rw [div_le_iff₀ (softmax_denom_pos _)]
  nlinarith [Real.exp_pos (centLogit u a), hden]

/-- **The abstract barrier lemma.** A logit sequence whose increments sum to
zero at each step, are bounded by `δ` in absolute value, and are non-negative on
any coordinate whose softmax probability has dropped to `≤ exp lε`, keeps every
softmax probability at or above `exp (|A| · L) / |A|`, where
`L = min (min_a centLogit (u 0) a) lε − δ`. -/
theorem centLogit_ge_of_barrier
    (u : ℕ → A → ℝ) (g : ℕ → A → ℝ) (δ lε L : ℝ)
    (hu : ∀ t a, u (t + 1) a = u t a + g t a)
    (hg0 : ∀ t, ∑ a, g t a = 0)
    (hgδ : ∀ t a, |g t a| ≤ δ)
    (hbar : ∀ t a, (softmax (u t)) a ≤ Real.exp lε → 0 ≤ g t a)
    (hL1 : ∀ a, L ≤ centLogit (u 0) a) (hL2 : L ≤ lε - δ) :
    ∀ t a, L ≤ centLogit (u t) a := by
  intro t
  induction t with
  | zero => exact hL1
  | succ n ih =>
      intro a
      have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hgδ 0 a)
      have hstep : centLogit (u (n + 1)) a = centLogit (u n) a + g n a := by
        unfold centLogit
        have hs : ∑ a', u (n + 1) a' = ∑ a', u n a' := by
          have : ∑ a', u (n + 1) a' = (∑ a', u n a') + ∑ a', g n a' := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun a' _ => hu n a'
          rw [this, hg0 n, add_zero]
        rw [hu n a, hs]; ring
      by_cases hc : centLogit (u n) a ≤ lε
      · -- the barrier is active: the coordinate cannot decrease
        have hprob : (softmax (u n)) a ≤ Real.exp lε :=
          le_trans (softmax_le_exp_centLogit (u n) a) (Real.exp_le_exp.mpr hc)
        have := hbar n a hprob
        rw [hstep]; linarith [ih a]
      · push_neg at hc
        have hgb := abs_le.mp (hgδ n a)
        rw [hstep]; linarith [hgb.1]

/-- **The probability floor.** Given a uniform lower bound `L` on every centred
logit, every softmax probability is at least `exp (|A| · L) / |A|`. -/
theorem softmax_ge_of_centLogit_ge (u : A → ℝ) (L : ℝ)
    (hL : ∀ a, L ≤ centLogit u a) (a : A) :
    Real.exp ((Fintype.card A : ℝ) * L) / (Fintype.card A : ℝ) ≤ (softmax u) a := by
  classical
  have hK : (0:ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  -- every centred logit is at most `-(|A|-1)·L`, since the family sums to zero
  have hub : ∀ b, centLogit u b ≤ -((Fintype.card A : ℝ) - 1) * L := by
    intro b
    have hsplit : ∑ a', centLogit u a'
        = centLogit u b + ∑ a' ∈ univ.erase b, centLogit u a' := by
      rw [← Finset.sum_erase_add _ _ (mem_univ b)]; ring
    have hrest : ((Fintype.card A : ℝ) - 1) * L ≤ ∑ a' ∈ univ.erase b, centLogit u a' := by
      calc ((Fintype.card A : ℝ) - 1) * L
          = ((univ.erase b).card : ℝ) * L := by
            rw [Finset.card_erase_of_mem (mem_univ b), Finset.card_univ]
            have h1 : (1:ℕ) ≤ Fintype.card A := Fintype.card_pos
            push_cast [Nat.cast_sub h1]; ring
        _ ≤ ∑ _a' ∈ univ.erase b, L := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a' ∈ univ.erase b, centLogit u a' :=
            Finset.sum_le_sum fun a' _ => hL a'
    have := sum_centLogit u
    rw [hsplit] at this
    linarith
  rw [← softmax_centLogit u a, softmax_apply, div_le_div_iff₀ hK (softmax_denom_pos _)]
  have hden : ∑ a', Real.exp (centLogit u a')
      ≤ (Fintype.card A : ℝ) * Real.exp (-((Fintype.card A : ℝ) - 1) * L) := by
    calc ∑ a', Real.exp (centLogit u a')
        ≤ ∑ _a' : A, Real.exp (-((Fintype.card A : ℝ) - 1) * L) :=
          Finset.sum_le_sum fun a' _ => Real.exp_le_exp.mpr (hub a')
      _ = (Fintype.card A : ℝ) * Real.exp (-((Fintype.card A : ℝ) - 1) * L) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnum : Real.exp ((Fintype.card A : ℝ) * L)
      * ((Fintype.card A : ℝ) * Real.exp (-((Fintype.card A : ℝ) - 1) * L))
      = Real.exp (centLogit u a + ((Fintype.card A : ℝ) * L - centLogit u a))
        * (Fintype.card A : ℝ) := by
    rw [Real.exp_add]
    rw [show Real.exp ((Fintype.card A : ℝ) * L)
        * ((Fintype.card A : ℝ) * Real.exp (-((Fintype.card A : ℝ) - 1) * L))
      = (Real.exp ((Fintype.card A : ℝ) * L)
          * Real.exp (-((Fintype.card A : ℝ) - 1) * L)) * (Fintype.card A : ℝ) by ring,
      ← Real.exp_add]
    congr 2
    ring
  calc Real.exp ((Fintype.card A : ℝ) * L) * ∑ a', Real.exp (centLogit u a')
      ≤ Real.exp ((Fintype.card A : ℝ) * L)
          * ((Fintype.card A : ℝ) * Real.exp (-((Fintype.card A : ℝ) - 1) * L)) :=
        mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le
    _ = Real.exp (centLogit u a + ((Fintype.card A : ℝ) * L - centLogit u a))
          * (Fintype.card A : ℝ) := hnum
    _ ≤ Real.exp (centLogit u a) * (Fintype.card A : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hK.le
        refine Real.exp_le_exp.mpr ?_
        nlinarith [hL a]

end Barrier
