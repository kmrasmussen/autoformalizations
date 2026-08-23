
/-! ## 7. Type match

Each main result is restated here **with its own binders, written out fresh**,
and inhabited by the proof term above. A statement that had been reshaped,
weakened, or had a binder quietly dropped would fail to elaborate. -/

section TypeMatch

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-- A softmax over logits of range `≤ R` has every coordinate `≥ e^{−R}/|A|`. -/
example : ∀ (w : A → ℝ) (R : ℝ), (∀ a a', w a - w a' ≤ R) → ∀ a : A,
    Real.exp (-R) / (Fintype.card A : ℝ) ≤ (softmax w) a :=
  fun w R hR a => softmax_ge_of_range w R hR a

/-- **TARGET 1.** The soft-optimal policy has an explicit positive floor. -/
example : ∀ (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ),
    (∀ s a, |M.r s a| ≤ 1) → ∀ (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) (a : A),
    Real.exp (-(2 * (1 + M.γ * softValBound A τ M.γ) / τ)) / (Fintype.card A : ℝ)
      ≤ (softOptimalPolicy M τ hτ hγ₀ hγ₁ s) a :=
  fun M τ hτ hr hγ₀ hγ₁ s a => softOptimalPolicy_ge M τ hτ hr hγ₀ hγ₁ s a

/-- …and that floor is strictly positive. -/
example : ∀ (M : FiniteMDP S A) (τ : ℝ),
    0 < Real.exp (-(2 * (1 + M.γ * softValBound A τ M.γ) / τ))
          / (Fintype.card A : ℝ) :=
  fun M τ => softOptimalPolicy_floor_pos (S := S) M τ

/-- The abstract barrier lemma: centred logits stay above `L`. -/
example : ∀ (u : ℕ → A → ℝ) (g : ℕ → A → ℝ) (δ lε L : ℝ),
    (∀ t a, u (t + 1) a = u t a + g t a) →
    (∀ t, ∑ a, g t a = 0) →
    (∀ t a, |g t a| ≤ δ) →
    (∀ t a, (softmax (u t)) a ≤ Real.exp lε → 0 ≤ g t a) →
    (∀ a, L ≤ centLogit (u 0) a) → L ≤ lε - δ →
    ∀ t a, L ≤ centLogit (u t) a :=
  fun u g δ lε L hu hg0 hgδ hbar hL1 hL2 => centLogit_ge_of_barrier u g δ lε L
    hu hg0 hgδ hbar hL1 hL2

/-- **TARGET 2 — Mei's Lemma 16.** `c := inf_{t} min_{s,a} π_{θ_t}(a|s) > 0`. -/
example : ∀ (M : FiniteMDP S A) (F : VecPolicy S A (E S A)),
    (∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a) →
    ∀ (τ : ℝ), 0 < τ → (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (μ : Dist S) (η : ℝ), 0 ≤ η → ∀ (θ : ℕ → E S A),
    (∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => VsoftDist M (F.toPolicy w) τ μ) (θ t)) →
    ∃ c : ℝ, 0 < c ∧ ∀ t s a, c ≤ (F.toPolicy (θ t) s) a :=
  fun M F hF τ hτ hr hγ₀ hγ₁ μ η hη θ hstep =>
    soft_c_positive M F hF τ hτ hr hγ₀ hγ₁ μ η hη θ hstep

/-- The entropy-regularized objective is `softBeta`-smooth. -/
example : ∀ (M : FiniteMDP S A) (τ : ℝ), 0 ≤ τ →
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (μ : Dist S) (θ₁ θ₂ : E S A),
    ‖GJsoft M τ μ θ₁ - GJsoft M τ μ θ₂‖ ≤ softBeta A τ M.γ * ‖θ₁ - θ₂‖ :=
  fun M τ hτ hr hγ₀ hγ₁ μ θ₁ θ₂ => GJsoft_lipschitz M τ hτ hr hγ₀ hγ₁ μ θ₁ θ₂

/-- **TARGET 3a — the geometric rate at `μ`**, conditional on `η ≤ 1/β`. -/
example : ∀ (M : FiniteMDP S A) (F : VecPolicy S A (E S A)),
    (∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a) →
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (τ : ℝ), 0 < τ → ∀ (μ : Dist S), (∀ s, 0 < μ s) →
    ∀ (η : ℝ), 0 < η → η ≤ 1 / softBeta A τ M.γ →
    ∀ (θ : ℕ → E S A),
    (∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => ∑ s, μ s * VsoftDisc M (F.toPolicy w) τ s) (θ t)) →
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t →
      (∑ s, μ s * VsoftStarDisc M τ s)
          - (∑ s, μ s * VsoftDisc M (F.toPolicy (θ t)) τ s)
        ≤ Real.exp (-C * ((t : ℝ) - 1))
            * ((∑ s, μ s * VsoftStarDisc M τ s)
                - ∑ s, μ s * VsoftDisc M (F.toPolicy (θ 1)) τ s) :=
  fun M F hF hr hγ₀ hγ₁ τ hτ μ hμ η hη hηβ θ hstep =>
    soft_geometric_rate_mu M F hF hr hγ₀ hγ₁ τ hτ μ hμ η hη hηβ θ hstep

/-- **TARGET 3b — `Goal.mei_theorem6`'s conclusion**, under `hγhalf` and `hηβ`.

Compare `Goal.mei_theorem6`: identical except that `η` is free here with
`0 < η` and `η ≤ 1/softBeta` in place of the pinned
`(1−γ)³/(8 + τ(4 + 8 log A))`, and `1/2 ≤ M.γ` is assumed. See the module
docstring for why neither can be dropped from this repo's inputs. -/
example : ∀ (M : FiniteMDP S A) (F : VecPolicy S A (E S A)),
    (∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a) →
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 → (1:ℝ)/2 ≤ M.γ →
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
  fun M F hF hr hγ₀ hγ₁ hγhalf τ hτ μ hμ ρ η hη hηβ θ hstep =>
    mei_theorem6_of_step M F hF hr hγ₀ hγ₁ hγhalf τ hτ μ hμ ρ η hη hηβ θ hstep

end TypeMatch

#print axioms softmax_ge_of_range
#print axioms softOptimalPolicy_ge
#print axioms softOptimalPolicy_floor_pos
#print axioms abs_QsoftOpt_le
#print axioms advSoft_ge
#print axioms abs_pi_advSoft_le
#print axioms sum_centLogit
#print axioms softmax_centLogit
#print axioms softmax_le_exp_centLogit
#print axioms centLogit_ge_of_barrier
#print axioms softmax_ge_of_centLogit_ge
#print axioms grad_coord
#print axioms gradient_VsoftDist_coord
#print axioms dinfDist_le_one_div
#print axioms lemma16_state
#print axioms soft_c_positive
#print axioms VsoftDist_split
#print axioms hasFDerivAt_VsoftDist_split
#print axioms GJsoft_lipschitz
#print axioms vec_ascent_step_gain'
#print axioms vec_geo_step
#print axioms geo_decay_exp
#print axioms VsoftStar_sub_le_invMu
#print axioms dinfDist_le_mul_dinfDist
#print axioms VsoftDisc_le_logA
#print axioms VsoftStarDisc_le_logA
#print axioms soft_geometric_rate_mu
#print axioms mei_theorem6_of_step
