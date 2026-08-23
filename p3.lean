import PolicyGradient.Proofs.Ent5
open Finset
namespace PolicyGradient.Proofs
section P
variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-- `|Q̃^π(s,a)| ≤ 1 + γ·(1+τ(|A|-1))/(1-γ)`. -/
theorem abs_QsoftDisc_le (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (hτ : 0 ≤ τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) (a : A) :
    |QsoftDisc M π τ s a| ≤ 1 + M.γ * ((1 + τ * ((Fintype.card A : ℝ) - 1)) / (1 - M.γ)) := by
  set B : ℝ := (1 + τ * ((Fintype.card A : ℝ) - 1)) / (1 - M.γ) with hB
  have hV : ∀ s', |VsoftDisc M π τ s'| ≤ B := fun s' =>
    abs_VsoftDisc_le M π τ hτ hr hγ₀ hγ₁ s'
  have hexp : |∑ s', (M.P s a) s' * VsoftDisc M π τ s'| ≤ B :=
    Dist.expect_le (M.P s a) _ B (le_trans (abs_nonneg _) (hV (Classical.arbitrary S))) hV
  unfold QsoftDisc
  calc |M.r s a + M.γ * ∑ s', (M.P s a) s' * VsoftDisc M π τ s'|
      ≤ |M.r s a| + |M.γ * ∑ s', (M.P s a) s' * VsoftDisc M π τ s'| := abs_add_le _ _
    _ ≤ 1 + M.γ * B := by
        rw [abs_mul, abs_of_nonneg hγ₀]
        exact add_le_add (hr s a) (mul_le_mul_of_nonneg_left hexp hγ₀)

/-- `Gsoft` is Lipschitz. -/
theorem Gsoft_lipschitz (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) (hτ : 0 ≤ τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S)
    (θ₁ θ₂ : E S A) :
    |Gsoft M π τ s θ₁ - Gsoft M π τ s θ₂|
      ≤ (2 * (1 + M.γ * ((1 + τ * ((Fintype.card A : ℝ) - 1)) / (1 - M.γ)))
          + τ * (2 * Real.log (Fintype.card A))) * ‖θ₁ - θ₂‖ := by
  set BQ : ℝ := 1 + M.γ * ((1 + τ * ((Fintype.card A : ℝ) - 1)) / (1 - M.γ)) with hBQ
  have hg := g_lipschitz (S:=S) (A:=A) s (fun a => QsoftDisc M π τ s a) BQ
    (fun a => abs_QsoftDisc_le M π τ hτ hr hγ₀ hγ₁ s a) θ₁ θ₂
  have hh := hEnt_lipschitz (S := S) (A := A) s θ₁ θ₂
  have hh' : |τ * hEnt (S := S) (A := A) s θ₁ - τ * hEnt (S := S) (A := A) s θ₂|
      ≤ τ * (2 * Real.log (Fintype.card A)) * ‖θ₁ - θ₂‖ := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hτ]
    calc τ * |hEnt (S := S) (A := A) s θ₁ - hEnt (S := S) (A := A) s θ₂|
        ≤ τ * (2 * Real.log (Fintype.card A) * ‖θ₁ - θ₂‖) :=
          mul_le_mul_of_nonneg_left hh hτ
      _ = τ * (2 * Real.log (Fintype.card A)) * ‖θ₁ - θ₂‖ := by ring
  unfold Gsoft
  calc |(g (S:=S) (A:=A) s (fun a => QsoftDisc M π τ s a) θ₁ + τ * hEnt (S := S) (A := A) s θ₁)
        - (g (S:=S) (A:=A) s (fun a => QsoftDisc M π τ s a) θ₂ + τ * hEnt (S := S) (A := A) s θ₂)|
      ≤ |g (S:=S) (A:=A) s (fun a => QsoftDisc M π τ s a) θ₁
          - g (S:=S) (A:=A) s (fun a => QsoftDisc M π τ s a) θ₂|
        + |τ * hEnt (S := S) (A := A) s θ₁ - τ * hEnt (S := S) (A := A) s θ₂| := by
        have : (g (S:=S) (A:=A) s (fun a => QsoftDisc M π τ s a) θ₁ + τ * hEnt (S := S) (A := A) s θ₁)
              - (g (S:=S) (A:=A) s (fun a => QsoftDisc M π τ s a) θ₂ + τ * hEnt (S := S) (A := A) s θ₂)
            = (g (S:=S) (A:=A) s (fun a => QsoftDisc M π τ s a) θ₁
                - g (S:=S) (A:=A) s (fun a => QsoftDisc M π τ s a) θ₂)
              + (τ * hEnt (S := S) (A := A) s θ₁ - τ * hEnt (S := S) (A := A) s θ₂) := by ring
        rw [this]; exact abs_add_le _ _
    _ ≤ 2 * BQ * ‖θ₁ - θ₂‖ + τ * (2 * Real.log (Fintype.card A)) * ‖θ₁ - θ₂‖ :=
        add_le_add hg hh'
    _ = (2 * BQ + τ * (2 * Real.log (Fintype.card A))) * ‖θ₁ - θ₂‖ := by ring

/-- **`VsoftDisc` is Fréchet differentiable in `θ`, with derivative `dVsoft`.** -/
theorem hasFDerivAt_VsoftDisc (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 ≤ τ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (θ : E S A) (s₀ : S) :
    HasFDerivAt (fun t => VsoftDisc M (F.toPolicy t) τ s₀)
      (dVsoft M (F.toPolicy θ) τ θ s₀) θ := by
  have hpos : 0 < 1 - M.γ := by linarith
  classical
  set π : Policy S A := F.toPolicy θ with hπ
  -- Term 2: little-o, a finite sum of little-o's.
  have hT2 : (fun t : E S A => ∑ s, dinf M π s₀ s
      * ((Gsoft M π τ s t - Gsoft M π τ s θ) - dGsoft M π τ s θ (t - θ)))
      =o[nhds θ] (fun t => t - θ) := by
    have hone : ∀ s : S, (fun t : E S A =>
        (Gsoft M π τ s t - Gsoft M π τ s θ) - dGsoft M π τ s θ (t - θ))
        =o[nhds θ] (fun t => t - θ) := by
      intro s
      have := (hasFDeriv_Gsoft M π τ s θ).isLittleO
      simpa using this
    have hsum := Asymptotics.IsLittleO.sum (s := (univ : Finset S))
      (fun s (_ : s ∈ (univ : Finset S)) => (hone s).const_mul_left (dinf M π s₀ s))
    refine hsum.congr_left (fun t => ?_)
    simp [Finset.sum_apply]
  -- Term 1: O(‖t-θ‖²).
  have hT1 : (fun t : E S A => ∑ s, (dinf M (F.toPolicy t) s₀ s - dinf M π s₀ s)
      * (Gsoft M π τ s t - Gsoft M π τ s θ))
      =o[nhds θ] (fun t => t - θ) := by
    set K : ℝ := 2 * (Fintype.card A) with hK
    set c1 : ℝ := M.γ * K / (1 - M.γ) / (1 - M.γ) with hc1
    set c2 : ℝ := 2 * (1 + M.γ * ((1 + τ * ((Fintype.card A : ℝ) - 1)) / (1 - M.γ)))
      + τ * (2 * Real.log (Fintype.card A)) with hc2
    have hKnn : 0 ≤ K := by positivity
    have hc2nn : 0 ≤ c2 := by
      have h1 : (0:ℝ) ≤ (1 + τ * ((Fintype.card A : ℝ) - 1)) / (1 - M.γ) := by
        have hcard : (1:ℝ) ≤ (Fintype.card A : ℝ) := by
          exact_mod_cast Fintype.card_pos
        have : (0:ℝ) ≤ τ * ((Fintype.card A : ℝ) - 1) := by nlinarith
        positivity
      have hL := log_card_nonneg (A := A)
      rw [hc2]; positivity
    have hbound : ∀ t : E S A,
        ‖∑ s, (dinf M (F.toPolicy t) s₀ s - dinf M π s₀ s)
          * (Gsoft M π τ s t - Gsoft M π τ s θ)‖
        ≤ ((Fintype.card S) * (c1 * c2)) * ‖t - θ‖ * ‖t - θ‖ := by
      intro t
      have hstep : ∀ x, ∑ s', |step M (F.toPolicy t) x s' - step M π x s'|
          ≤ K * ‖t - θ‖ := by
        intro x
        have := step_diff_le M F hF θ t x
        rw [hK, hπ]; linarith [this]
      have hd : ∀ s, |dinf M (F.toPolicy t) s₀ s - dinf M π s₀ s| ≤ c1 * ‖t - θ‖ := by
        intro s
        have h := dinf_diff_le M π (F.toPolicy t) hγ₀ hγ₁
          (K * ‖t - θ‖) (by positivity) hstep s₀ s
        rw [hc1]
        calc |dinf M (F.toPolicy t) s₀ s - dinf M π s₀ s|
            ≤ M.γ * (K * ‖t - θ‖) / (1 - M.γ) / (1 - M.γ) := h
          _ = M.γ * K / (1 - M.γ) / (1 - M.γ) * ‖t - θ‖ := by ring
      have hgd : ∀ s, |Gsoft M π τ s t - Gsoft M π τ s θ| ≤ c2 * ‖t - θ‖ := by
        intro s
        rw [hc2]
        exact Gsoft_lipschitz M π τ hτ hr hγ₀ hγ₁ s t θ
      rw [Real.norm_eq_abs]
      calc |∑ s, (dinf M (F.toPolicy t) s₀ s - dinf M π s₀ s)
              * (Gsoft M π τ s t - Gsoft M π τ s θ)|
          ≤ ∑ s, |(dinf M (F.toPolicy t) s₀ s - dinf M π s₀ s)
              * (Gsoft M π τ s t - Gsoft M π τ s θ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s : S, (c1 * ‖t - θ‖) * (c2 * ‖t - θ‖) := by
            refine Finset.sum_le_sum fun s _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hd s) (hgd s) (abs_nonneg _) (by positivity)
        _ = ((Fintype.card S) * (c1 * c2)) * ‖t - θ‖ * ‖t - θ‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hbig : (fun t : E S A => ∑ s, (dinf M (F.toPolicy t) s₀ s - dinf M π s₀ s)
        * (Gsoft M π τ s t - Gsoft M π τ s θ))
        =O[nhds θ] (fun t => ‖t - θ‖ * ‖t - θ‖) := by
      refine Asymptotics.isBigO_of_le' (c := (Fintype.card S) * (c1 * c2)) _ (fun t => ?_)
      have hn : ‖‖t - θ‖ * ‖t - θ‖‖ = ‖t - θ‖ * ‖t - θ‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hn]
      have := hbound t
      calc ‖∑ s, (dinf M (F.toPolicy t) s₀ s - dinf M π s₀ s)
              * (Gsoft M π τ s t - Gsoft M π τ s θ)‖
          ≤ ((Fintype.card S) * (c1 * c2)) * ‖t - θ‖ * ‖t - θ‖ := this
        _ = ((Fintype.card S) * (c1 * c2)) * (‖t - θ‖ * ‖t - θ‖) := by ring
    refine hbig.trans_isLittleO ?_
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hball : ∀ᶠ t : E S A in nhds θ, ‖t - θ‖ < ε := by
      have hc : Continuous (fun t : E S A => t - θ) := continuous_id.sub continuous_const
      have htend : Filter.Tendsto (fun t : E S A => ‖t - θ‖) (nhds θ) (nhds 0) := by
        have := (hc.tendsto θ).norm
        simpa using this
      exact htend.eventually (eventually_lt_nhds hε) |>.mono (fun t ht => by simpa using ht)
    refine hball.mono (fun t ht => ?_)
    have hnn : (0:ℝ) ≤ ‖t - θ‖ := norm_nonneg _
    have hn : ‖‖t - θ‖ * ‖t - θ‖‖ = ‖t - θ‖ * ‖t - θ‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hn]
    exact mul_le_mul_of_nonneg_right ht.le hnn
  rw [hasFDerivAt_iff_isLittleO]
  refine (hT1.add hT2).congr_left (fun t => ?_)
  exact (VsoftDisc_error_eq M F hF τ hτ hr hγ₀ hγ₁ θ t s₀).symm
end P
end PolicyGradient.Proofs
