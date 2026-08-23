
/-! ## 2. Theorem 6 with `hγhalf` discharged -/

/-- **Theorem 6 of Mei et al., `hγhalf`-free.**

Argument-for-argument `Goal.mei_theorem6` except that the step size is left
free subject to the ascent lemma's `hηβ` in place of the pinned
`(1−γ)³/(8 + τ(4 + 8 log A))`. Compare `Ent6.mei_theorem6_of_step`, which
additionally assumed `1/2 ≤ M.γ`: that hypothesis is now **gone**, discharged
by `VsoftDisc_nonneg` from Mei's Assumption 1. See §3 of the module docstring
for why `hηβ` remains. -/
theorem mei_theorem6_of_step' (M : FiniteMDP S A) (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr0 : ∀ s a, 0 ≤ M.r s a) (hr1 : ∀ s a, M.r s a ≤ 1)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (τ : ℝ) (hτ : 0 < τ)
    (μ : Dist S) (hμ : ∀ s, 0 < μ s) (ρ : Dist S)
    (η : ℝ) (hη : 0 < η) (hηβ : η ≤ 1 / softBeta A τ M.γ)
    (θ : ℕ → E S A)
    (hstep : ∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => ∑ s, μ s * VsoftDisc M (F.toPolicy w) τ s) (θ t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t →
      (∑ s, ρ s * VsoftStarDisc M τ s)
          - (∑ s, ρ s * VsoftDisc M (F.toPolicy (θ t)) τ s)
        ≤ invMuSup μ * ((1 + τ * Real.log (Fintype.card A)) / (1 - M.γ) ^ 2)
            * Real.exp (-C * (t - 1)) := by
  classical
  have hr := abs_r_le_one_of_mem_Icc M hr0 hr1
  have hγpos : (0:ℝ) < 1 - M.γ := by linarith
  have hLA : (0:ℝ) ≤ Real.log (Fintype.card A) := log_card_nonneg (A := A)
  obtain ⟨C, hC, hrate⟩ :=
    soft_geometric_rate_mu M F hF hr hγ₀ hγ₁ τ hτ μ hμ η hη hηβ θ hstep
  refine ⟨C, hC, ?_⟩
  intro t ht
  set fstar : ℝ := ∑ s, μ s * VsoftStarDisc M τ s with hfstar
  set f1 : ℝ := ∑ s, μ s * VsoftDisc M (F.toPolicy (θ 1)) τ s with hf1
  have hup : fstar ≤ (1 + τ * Real.log (Fintype.card A)) / (1 - M.γ) := by
    calc fstar ≤ ∑ s, μ s * ((1 + τ * Real.log (Fintype.card A)) / (1 - M.γ)) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
            (VsoftStarDisc_le_logA M τ hτ.le hr hγ₀ hγ₁ s) (μ.nonneg s)
      _ = (1 + τ * Real.log (Fintype.card A)) / (1 - M.γ) := by
          rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]
  -- **the sharp lower bound**, Mei Eq. (552): `Ṽ ≥ 0`. This replaces `Ent6`'s
  -- `f1 ≥ −1/(1−γ)` and is what makes `hγhalf` unnecessary.
  have hlo : 0 ≤ f1 :=
    Finset.sum_nonneg fun s _ => mul_nonneg (μ.nonneg s)
      (VsoftDisc_nonneg M (F.toPolicy (θ 1)) τ hτ.le hr0 hr1 hγ₀ hγ₁ s)
  -- `(1 + x)/(1−γ) ≤ (1 + x)/(1−γ)²` for every `γ ∈ [0,1)`: no `γ ≥ 1/2` needed.
  have hgap : fstar - f1
      ≤ (1 + τ * Real.log (Fintype.card A)) / (1 - M.γ) ^ 2 := by
    have hcore : (1 + τ * Real.log (Fintype.card A)) / (1 - M.γ)
        ≤ (1 + τ * Real.log (Fintype.card A)) / (1 - M.γ) ^ 2 := by
      rw [div_le_div_iff₀ hγpos (by positivity)]
      have hxn : 0 ≤ τ * Real.log (Fintype.card A) := mul_nonneg hτ.le hLA
      nlinarith [hγpos, hxn, hγ₁]
    linarith [hup, hlo, hcore]
  have htr := VsoftStar_sub_le_invMu M τ hτ hr hγ₀ hγ₁ (F.toPolicy (θ t)) μ ρ hμ
  have hgeo := hrate t ht
  have hivpos : (0:ℝ) < invMuSup μ := invMuSup_pos μ hμ
  have hexpnn : (0:ℝ) ≤ Real.exp (-C * ((t : ℝ) - 1)) := (Real.exp_pos _).le
  calc (∑ s, ρ s * VsoftStarDisc M τ s)
        - (∑ s, ρ s * VsoftDisc M (F.toPolicy (θ t)) τ s)
      ≤ invMuSup μ * (fstar - ∑ s, μ s * VsoftDisc M (F.toPolicy (θ t)) τ s) := htr
    _ ≤ invMuSup μ * (Real.exp (-C * ((t : ℝ) - 1)) * (fstar - f1)) :=
        mul_le_mul_of_nonneg_left hgeo hivpos.le
    _ ≤ invMuSup μ * (Real.exp (-C * ((t : ℝ) - 1))
          * ((1 + τ * Real.log (Fintype.card A)) / (1 - M.γ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hivpos.le
        exact mul_le_mul_of_nonneg_left hgap hexpnn
    _ = invMuSup μ * ((1 + τ * Real.log (Fintype.card A)) / (1 - M.γ) ^ 2)
          * Real.exp (-C * ((t : ℝ) - 1)) := by ring

end Ent7

/-! ## 3. The constant audit, machine-checked

Two arithmetic facts underpin §3 of the module docstring. -/

/-- **The fixed-point residual at `c_fp = 8` factors as `4(1−γ)²(2−γ)`.**

This is the identity that lets `Ent2.DWH_lipschitz` run with `8 log A` in place
of the previous `12 log A`, and it shows the residual is nonnegative on all of
`γ ≤ 2` — in particular with room to spare on `[0,1)`. -/
theorem mei_lemma14_fixed_point_residual (γ : ℝ) :
    8 - 8 * γ - 4 * γ * (1 - γ) ^ 2 - 8 * γ * (1 - γ)
      = 4 * (1 - γ) ^ 2 * (2 - γ) := by ring

/-- **`8` is the smallest admissible fixed-point coefficient.**

The check needs `c·L ≥ 4γL(1−γ) + 8γL` for all `γ ∈ [0,1)`. The left family is
increasing in `γ` with supremum `8L`, so no `c < 8` works: for any `c < 8` and
any `L > 0` there is a `γ < 1` violating it. Stated as the sharp inequality
that `c = 8` does satisfy. -/
theorem fixed_point_coefficient_eight (L γ : ℝ) (hL : 0 ≤ L)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    4 * γ * L * (1 - γ) + 8 * γ * L ≤ 8 * L := by
  nlinarith [sq_nonneg (1 - γ), mul_nonneg hL (sq_nonneg (1 - γ))]

/-- Mei's left-hand side at Eq. (495), in `u = 1 − γ` and `L = log A`. -/
noncomputable def meiLHS (γ L : ℝ) : ℝ :=
  2 * γ ^ 2 * (4 * L) / (1 - γ) ^ 3 + γ * (6 * L) / (1 - γ) ^ 2
    + 2 * γ * (4 * L) / (1 - γ) ^ 2 + 3 * (1 + L) / (1 - γ)

/-- **Mei's Eq. (496) is valid** — checked, not assumed.

Dropping three positive terms to reach `(3 + 8L)/u³` looks unjustified, but the
discarded `1/u²` pieces carry a compensating factor `γ·u`. The difference has
numerator `L(5 − 3γ)(1 − γ) + 3γ(2 − γ)`, nonnegative on `[0,1)`. So the paper's
`8 log A` really is attainable **on the paper's route**, where the
entropy-Hessian constant `3(1 + log A)` enters at order `1/u` rather than
`1/u³` — which is precisely what this repo's per-rung recursion does not do. -/
theorem mei_eq496_valid (L γ : ℝ) (hL : 0 ≤ L) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    meiLHS γ L ≤ (3 + 8 * L) / (1 - γ) ^ 3 := by
  have hu : (0:ℝ) < 1 - γ := by linarith
  have hu3 : (0:ℝ) < (1 - γ) ^ 3 := by positivity
  rw [← sub_nonneg]
  have hkey : (3 + 8 * L) / (1 - γ) ^ 3 - meiLHS γ L
      = (L * ((5 - 3 * γ) * (1 - γ)) + 3 * γ * (2 - γ)) / (1 - γ) ^ 3 := by
    unfold meiLHS
    field_simp
    ring
  rw [hkey]
  refine div_nonneg ?_ hu3.le
  have h1 : (0:ℝ) ≤ (5 - 3 * γ) * (1 - γ) := by nlinarith
  have h2 : (0:ℝ) ≤ 3 * γ * (2 - γ) := by nlinarith
  nlinarith [mul_nonneg hL h1]

/-! ## 4. Type match

Each main result is restated with its own binders, written out fresh, and
inhabited by the proof term above. -/

section TypeMatch

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-- Mei's Assumption 1 implies the frozen `|r| ≤ 1`. -/
example : ∀ (M : FiniteMDP S A), (∀ s a, 0 ≤ M.r s a) → (∀ s a, M.r s a ≤ 1) →
    ∀ s a, |M.r s a| ≤ 1 :=
  fun M hr0 hr1 => abs_r_le_one_of_mem_Icc M hr0 hr1

/-- **TARGET A — Mei Eq. (552).** `0 ≤ V^π` under nonnegative rewards. -/
example : ∀ (M : FiniteMDP S A) (π : Policy S A),
    (∀ s a, 0 ≤ M.r s a) → 0 ≤ M.γ → ∀ s₀ : S, 0 ≤ Vinf M π s₀ :=
  fun M π hr0 hγ₀ s₀ => Vinf_nonneg M π hr0 hγ₀ s₀

/-- **TARGET B.** `0 ≤ Ṽ^π` — the bound that discharges `hγhalf`. -/
example : ∀ (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ), 0 ≤ τ →
    (∀ s a, 0 ≤ M.r s a) → (∀ s a, M.r s a ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ s₀ : S, 0 ≤ VsoftDisc M π τ s₀ :=
  fun M π τ hτ hr0 hr1 hγ₀ hγ₁ s₀ =>
    VsoftDisc_nonneg M π τ hτ hr0 hr1 hγ₀ hγ₁ s₀

/-- **TARGET C — Theorem 6 without `hγhalf`.**

Identical to `Goal.mei_theorem6` argument-for-argument except that `η` is free
with `0 < η` and `η ≤ 1/softBeta` in place of the pinned step size. The
`1/2 ≤ M.γ` binder of `Ent6.mei_theorem6_of_step` is absent. -/
example : ∀ (M : FiniteMDP S A) (F : VecPolicy S A (E S A)),
    (∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a) →
    (∀ s a, 0 ≤ M.r s a) → (∀ s a, M.r s a ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (τ : ℝ), 0 < τ →
    ∀ (μ : Dist S), (∀ s, 0 < μ s) → ∀ (ρ : Dist S),
    ∀ (η : ℝ), 0 < η → η ≤ 1 / softBeta A τ M.γ →
    ∀ (θ : ℕ → E S A),
    (∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => ∑ s, μ s * VsoftDisc M (F.toPolicy w) τ s) (θ t)) →
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t →
      (∑ s, ρ s * VsoftStarDisc M τ s)
          - (∑ s, ρ s * VsoftDisc M (F.toPolicy (θ t)) τ s)
        ≤ invMuSup μ * ((1 + τ * Real.log (Fintype.card A)) / (1 - M.γ) ^ 2)
            * Real.exp (-C * (t - 1)) :=
  fun M F hF hr0 hr1 hγ₀ hγ₁ τ hτ μ hμ ρ η hη hηβ θ hstep =>
    mei_theorem6_of_step' M F hF hr0 hr1 hγ₀ hγ₁ τ hτ μ hμ ρ η hη hηβ θ hstep

/-- **TARGET D.** Mei's Eq. (496) holds — the paper's `8 log A` is sound on the
paper's own route. -/
example : ∀ (L γ : ℝ), 0 ≤ L → 0 ≤ γ → γ < 1 →
    meiLHS γ L ≤ (3 + 8 * L) / (1 - γ) ^ 3 :=
  fun L γ hL hγ₀ hγ₁ => mei_eq496_valid L γ hL hγ₀ hγ₁

/-- **TARGET E.** `8` suffices for the fixed-point check. -/
example : ∀ (L γ : ℝ), 0 ≤ L → 0 ≤ γ → γ < 1 →
    4 * γ * L * (1 - γ) + 8 * γ * L ≤ 8 * L :=
  fun L γ hL hγ₀ hγ₁ => fixed_point_coefficient_eight L γ hL hγ₀ hγ₁

end TypeMatch

#print axioms abs_r_le_one_of_mem_Icc
#print axioms stepReward_nonneg
#print axioms Vinf_nonneg
#print axioms VsoftDisc_nonneg
#print axioms mei_theorem6_of_step'
#print axioms mei_lemma14_fixed_point_residual
#print axioms fixed_point_coefficient_eight
#print axioms mei_eq496_valid

end Proofs
end PolicyGradient
