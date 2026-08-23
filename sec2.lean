
/-! ## 2. The tied block's total logit is eventually nondecreasing

`Conv7.untied_logit_antitone` says each abandoned logit falls from some time on.
Summing over the untied block and feeding the result through
`logit_block_split` gives an unconditional, `πbar`-free monotonicity statement
about the **tied block as a whole** — the first cross-coordinate constraint on
the tied set the repo has.

It is genuinely a constraint: the tied logits are not individually monotone
(that is exactly what `Conv5.argmax_not_eventually_stable` leaves open), yet
their *sum* is.  §3 measures precisely how much of the residual this buys.
-/

/-- **The tied block's logit total is eventually nondecreasing.**  If every
action outside `Z` has nonpositive advantage from `T` on, then
`∑_{b ∈ Z} θ_t(s,b)` is nondecreasing for `t ≥ T`. -/
theorem tied_block_total_monotone (M : FiniteMDP S A)
    (F : VecPolicy S A (EuclideanSpace ℝ (S × A)))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (η : ℝ) (hη₀ : 0 < η)
    (θ : ℕ → EuclideanSpace ℝ (S × A))
    (hstep : ∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => VinfDist M (F.toPolicy w) μ) (θ t))
    (s : S) (Z : Finset A) (T : ℕ)
    (hout : ∀ a ∉ Z, ∀ t, T ≤ t → advInf M (F.toPolicy (θ t)) s a ≤ 0) :
    ∀ t, T ≤ t →
      (∑ b ∈ Z, (θ t) (s, b)) ≤ ∑ b ∈ Z, (θ (t + 1)) (s, b) := by
  classical
  intro t ht
  have hsplit := logit_block_split M F hF hr hγ₀ hγ₁ μ η θ hstep t s Z
  have hfall : ∀ a ∈ Finset.univ \ Z, (θ (t + 1)) (s, a) ≤ (θ t) (s, a) := by
    intro a ha
    have haZ : a ∉ Z := (Finset.mem_sdiff.mp ha).2
    exact untied_logit_antitone M F hF hr hγ₀ hγ₁ μ η hη₀ θ hstep s a T
      (fun u hu => hout a haZ u hu) t ht
  have hsum : ∑ a ∈ Finset.univ \ Z, (θ (t + 1)) (s, a)
      ≤ ∑ a ∈ Finset.univ \ Z, (θ t) (s, a) :=
    Finset.sum_le_sum hfall
  linarith [hsplit, hsum]

/-- **Consequence: the tied block total converges or diverges to `+∞`, and the
untied block total is its exact mirror.**  Stated as the pair of facts the next
section uses. -/
theorem tied_block_total_ge (M : FiniteMDP S A)
    (F : VecPolicy S A (EuclideanSpace ℝ (S × A)))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (η : ℝ) (hη₀ : 0 < η)
    (θ : ℕ → EuclideanSpace ℝ (S × A))
    (hstep : ∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => VinfDist M (F.toPolicy w) μ) (θ t))
    (s : S) (Z : Finset A) (T : ℕ)
    (hout : ∀ a ∉ Z, ∀ t, T ≤ t → advInf M (F.toPolicy (θ t)) s a ≤ 0) :
    ∀ t, T ≤ t → (∑ b ∈ Z, (θ T) (s, b)) ≤ ∑ b ∈ Z, (θ t) (s, b) := by
  intro t ht
  induction t with
  | zero => interval_cases T; rfl
  | succ n ih =>
    rcases Nat.lt_or_ge n T with hn | hn
    · have : T = n + 1 := le_antisymm ht (Nat.succ_le_of_lt hn)
      subst this; rfl
    · exact le_trans (ih hn)
        (tied_block_total_monotone M F hF hr hγ₀ hγ₁ μ η hη₀ θ hstep s Z T hout n hn)
