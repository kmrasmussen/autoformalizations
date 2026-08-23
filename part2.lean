
/-! ### 4. The values converge to Mei's `ℍ`

`WH M n · s` is the `n`-th partial sum of the zero-reward, `τ = 1` soft return,
whose total is `discEntropy` by `discEntropy_eq_VsoftDisc`. -/

/-- The zero-reward MDP whose `τ = 1` soft value is Mei's `ℍ`
(`discEntropy_eq_VsoftDisc`). -/
noncomputable def zeroM (M : FiniteMDP S A) : FiniteMDP S A :=
  { P := M.P, r := fun _ _ => 0, γ := M.γ }

@[simp] theorem zeroM_γ : (zeroM M).γ = M.γ := rfl
@[simp] theorem zeroM_P (s : S) (a : A) : (zeroM M).P s a = M.P s a := rfl
@[simp] theorem zeroM_r (s : S) (a : A) : (zeroM M).r s a = 0 := rfl

omit [DecidableEq A] [Nonempty S] [Nonempty A] in
theorem softRbar_zeroM (π : Policy S A) (s : S) :
    softRbar (zeroM M) π 1 s = entropy (π s) := by
  unfold softRbar zeroM
  simp

/-- The entropy rung is the soft per-state reward of the induced policy. -/
theorem hEnt_eq_softRbar (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (θ : E S A) (s : S) :
    hEnt (S := S) (A := A) s θ = softRbar (zeroM M) (F.toPolicy θ) 1 s := by
  rw [softRbar_zeroM]
  unfold hEnt entropy
  refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)
  rw [hF θ s a]

/-- **`WH n` is the `n`-th partial sum of the discounted-entropy series.**

The `V_eq_sum_stepReward` argument, transplanted to the soft return. -/
theorem WH_eq_sum_softStepReward (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (n : ℕ) (θ : E S A) (s₀ : S) :
    WH M n θ s₀
      = ∑ t ∈ Finset.range n, softStepReward (zeroM M) (F.toPolicy θ) 1 t s₀ := by
  set π : Policy S A := F.toPolicy θ with hπ
  induction n generalizing s₀ with
  | zero => simp
  | succ n ih =>
    rw [WH_succ, Finset.sum_range_succ', add_comm]
    congr 1
    · -- the tail
      have hp : ∀ (a : A) (s : S), p (S := S) (A := A) s a θ = (π s) a := by
        intro a s; rw [hπ, hF θ s a]; rfl
      have hstep : ∀ (f : S → ℝ),
          ∑ a, p (S := S) (A := A) s₀ a θ * ∑ s', (M.P s₀ a) s' * f s'
            = ∑ s', step (zeroM M) π s₀ s' * f s' := by
        intro f
        rw [step_expect_eq (zeroM M) π f s₀]
        exact Finset.sum_congr rfl fun a _ => by rw [hp a s₀]
      calc M.γ * ∑ a, p (S := S) (A := A) s₀ a θ * ∑ s', (M.P s₀ a) s' * WH M n θ s'
          = M.γ * ∑ s', step (zeroM M) π s₀ s' * WH M n θ s' := by rw [hstep]
        _ = M.γ * ∑ s', step (zeroM M) π s₀ s'
              * ∑ t ∈ Finset.range n, softStepReward (zeroM M) π 1 t s' := by
            exact congrArg _ (Finset.sum_congr rfl fun s' _ => by rw [ih s'])
        _ = M.γ * ∑ t ∈ Finset.range n,
              ∑ s', step (zeroM M) π s₀ s' * softStepReward (zeroM M) π 1 t s' := by
            refine congrArg _ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s' _ => Finset.mul_sum _ _ _
        _ = ∑ t ∈ Finset.range n, (zeroM M).γ
              * ∑ s', step (zeroM M) π s₀ s' * softStepReward (zeroM M) π 1 t s' := by
            rw [Finset.mul_sum]; rfl
        _ = ∑ t ∈ Finset.range n, softStepReward (zeroM M) π 1 (t + 1) s₀ :=
            Finset.sum_congr rfl fun t _ => (softStepReward_succ (zeroM M) π 1 t s₀).symm
    · -- the `t = 0` term
      rw [hEnt_eq_softRbar M F hF θ s₀]
      unfold softStepReward
      simp [visit]

/-- **`WH n θ s → ℍ(s, π_θ)`.** -/
theorem WH_tendsto_discEntropy (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (θ : E S A) (s₀ : S) :
    Filter.Tendsto (fun n => WH M n θ s₀) Filter.atTop
      (nhds (discEntropy M (F.toPolicy θ) s₀)) := by
  have hr : ∀ s a, |(zeroM M).r s a| ≤ 1 := by intro s a; simp
  have hsum := summable_softStepReward (zeroM M) (F.toPolicy θ) 1 zero_le_one hr
    (M := zeroM M) (by simpa using hγ₀) (by simpa using hγ₁) s₀
  have h := hsum.hasSum.tendsto_sum_nat
  rw [discEntropy_eq_VsoftDisc M (F.toPolicy θ) s₀]
  have hV : VsoftDisc { P := M.P, r := fun _ _ => 0, γ := M.γ } (F.toPolicy θ) 1 s₀
      = ∑' t, softStepReward (zeroM M) (F.toPolicy θ) 1 t s₀ := rfl
  rw [hV]
  refine h.congr (fun n => ?_)
  exact (WH_eq_sum_softStepReward M F hF n θ s₀).symm
