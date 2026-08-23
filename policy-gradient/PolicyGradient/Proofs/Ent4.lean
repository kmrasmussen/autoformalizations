/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import PolicyGradient.Proofs.Ent3
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Ent4 — the soft-optimal policy `π*_τ`, and Mei's Lemma 15

**THE TARGET, VERBATIM** (Mei et al., *On the Global Convergence Rates of
Softmax Policy Gradient Methods*, arXiv:2005.06392, Lemma 15):

> **Lemma 15 (Non-uniform Łojasiewicz).** Suppose `μ(s) > 0` for all states
> `s ∈ S` and `π_θ(·|s) = softmax(θ(s,·))`. Then,
> ```
> ‖∂Ṽ^{π_θ}(μ)/∂θ‖₂ ≥ (√(2τ)/√S) · min_s √(μ(s)) · min_{s,a} π_θ(a|s)
>                        · ‖d^{π*_τ}_ρ/d^{π_θ}_μ‖_∞^{-1/2}
>                        · [Ṽ^{π*_τ}(ρ) − Ṽ^{π_θ}(ρ)]^{1/2}
> ```

Note the square roots: unlike the unregularized Lemma 8, this is a `[·]^{1/2}`
bound, which is why entropy regularization gives a *geometric* rather than
`O(1/t)` rate.

## What this file builds

`π*_τ`, the **soft-optimal policy**, did not exist in this repo. It is the
soft-greedy fixed point `π*_τ(a|s) ∝ exp(Q̃*_τ(s,a)/τ)`, and Lemma 15's
right-hand side is meaningless without it. Section 1 constructs it by a genuine
contraction argument (`ContractingWith.fixedPoint` on `S → ℝ` with the sup
metric), Section 2 identifies its soft value with `VsoftStarDisc` — i.e. the
supremum defining `Ṽ*` is **attained** — and Section 3 records exactly how far
Lemma 15 itself gets and what blocks the rest.
-/

open Finset

namespace PolicyGradient
namespace Proofs

section SoftOptimal

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-! ## 0. The log-sum-exp is a sup-norm nonexpansion

`τ·log ∑ₐ exp(f a/τ)` moves by at most `sup_a |f a − g a|` when `f` moves to `g`.
This is what makes the soft Bellman optimality operator a `γ`-contraction, and it
is the only analytic input to the construction of `π*_τ`. -/

/-- The soft-max (log-sum-exp) aggregator at temperature `τ`. -/
noncomputable def lse (τ : ℝ) (f : A → ℝ) : ℝ :=
  τ * Real.log (∑ a, Real.exp (f a / τ))

/-- One-sided monotonicity: a uniform upper bound on `f − g` transfers to `lse`. -/
theorem lse_le_add (τ : ℝ) (hτ : 0 < τ) (f g : A → ℝ) (c : ℝ)
    (h : ∀ a, f a ≤ g a + c) : lse τ f ≤ lse τ g + c := by
  have hZg : (0:ℝ) < ∑ a, Real.exp (g a / τ) :=
    Finset.sum_pos (fun a _ => Real.exp_pos _) univ_nonempty
  have hZf : (0:ℝ) < ∑ a, Real.exp (f a / τ) :=
    Finset.sum_pos (fun a _ => Real.exp_pos _) univ_nonempty
  have hbound : ∑ a, Real.exp (f a / τ)
      ≤ Real.exp (c / τ) * ∑ a, Real.exp (g a / τ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hstep : f a / τ ≤ (g a + c) / τ := by gcongr; exact h a
    have hrw : (g a + c) / τ = c / τ + g a / τ := by ring
    linarith [hstep, hrw.le, hrw.ge]
  have hlog : Real.log (∑ a, Real.exp (f a / τ))
      ≤ c / τ + Real.log (∑ a, Real.exp (g a / τ)) := by
    calc Real.log (∑ a, Real.exp (f a / τ))
        ≤ Real.log (Real.exp (c / τ) * ∑ a, Real.exp (g a / τ)) :=
          Real.log_le_log hZf hbound
      _ = c / τ + Real.log (∑ a, Real.exp (g a / τ)) := by
          rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZg), Real.log_exp]
  have hmul := mul_le_mul_of_nonneg_left hlog hτ.le
  have hfin : τ * (c / τ + Real.log (∑ a, Real.exp (g a / τ)))
      = τ * Real.log (∑ a, Real.exp (g a / τ)) + c := by
    field_simp; ring
  unfold lse
  linarith [hmul, hfin.le, hfin.ge]

/-- **`lse` is a sup-norm nonexpansion.** -/
theorem abs_lse_sub_le (τ : ℝ) (hτ : 0 < τ) (f g : A → ℝ) (c : ℝ)
    (h : ∀ a, |f a - g a| ≤ c) : |lse τ f - lse τ g| ≤ c := by
  have h1 : lse τ f ≤ lse τ g + c :=
    lse_le_add τ hτ f g c (fun a => by have := (abs_le.mp (h a)).2; linarith)
  have h2 : lse τ g ≤ lse τ f + c :=
    lse_le_add τ hτ g f c (fun a => by have := (abs_le.mp (h a)).1; linarith)
  rw [abs_le]; constructor <;> linarith


/-! ## 1. `π*_τ` — the soft-optimal policy

**Verbatim, Mei et al., Eqs. (25)–(26)** (softmax optimal consistency):

> `π_τ^*(a|s) = exp{(Q̃^{π_τ^*}(s,a) − Ṽ^{π_τ^*}(s))/τ}` and
> `Ṽ^{π_τ^*}(s) = τ log ∑_a exp{Q̃^{π_τ^*}(s,a)/τ}`.

Mei *asserts* this fixed point; nothing in this repo supplied it. The route
taken here is the contraction one:

* `softOptBackup M τ V s := τ·log ∑ₐ exp((r(s,a) + γ ∑_{s'} P(s'|s,a) V(s'))/τ)`
  is the **soft Bellman optimality operator** on `S → ℝ`.
* It is a `γ`-contraction in the sup metric — the `lse` nonexpansion above
  composed with the `γ`-scaling of the expectation.
* `ContractingWith.fixedPoint` on `S → ℝ` (a nonempty complete metric space with
  the sup metric, since `S` is finite) then delivers `VsoftOpt`, and
  `softOptimalPolicy` reads the policy off it. -/

/-- The soft Bellman **optimality** operator on `S → ℝ`. -/
noncomputable def softOptBackup (M : FiniteMDP S A) (τ : ℝ) (V : S → ℝ) (s : S) : ℝ :=
  lse τ (fun a => M.r s a + M.γ * ∑ s', (M.P s a) s' * V s')

/-- The one-step expectation moves by at most `dist V W` in each coordinate. -/
theorem abs_expect_sub_le (M : FiniteMDP S A) (V W : S → ℝ) (s : S) (a : A) :
    |(∑ s', (M.P s a) s' * V s') - ∑ s', (M.P s a) s' * W s'| ≤ dist V W := by
  have hd : ∀ s', |V s' - W s'| ≤ dist V W := by
    intro s'
    have := dist_pi_le_iff' (f := V) (g := W) (r := dist V W) |>.mp le_rfl s'
    rwa [Real.dist_eq] at this
  calc |(∑ s', (M.P s a) s' * V s') - ∑ s', (M.P s a) s' * W s'|
      = |∑ s', (M.P s a) s' * (V s' - W s')| := by
        rw [← Finset.sum_sub_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun s' _ => by ring)
    _ ≤ ∑ s', |(M.P s a) s' * (V s' - W s')| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s', (M.P s a) s' * |V s' - W s'| := by
        exact Finset.sum_congr rfl fun s' _ => by
          rw [abs_mul, abs_of_nonneg ((M.P s a).nonneg s')]
    _ ≤ ∑ s', (M.P s a) s' * dist V W :=
        Finset.sum_le_sum fun s' _ =>
          mul_le_mul_of_nonneg_left (hd s') ((M.P s a).nonneg s')
    _ = dist V W := by rw [← Finset.sum_mul, (M.P s a).sum_eq_one, one_mul]

/-- **`softOptBackup` is a `γ`-contraction in the sup metric.** -/
theorem dist_softOptBackup_le (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hγ₀ : 0 ≤ M.γ) (V W : S → ℝ) :
    dist (softOptBackup M τ V) (softOptBackup M τ W) ≤ M.γ * dist V W := by
  refine (dist_pi_le_iff (mul_nonneg hγ₀ dist_nonneg)).mpr fun s => ?_
  rw [Real.dist_eq]
  refine abs_lse_sub_le τ hτ _ _ _ fun a => ?_
  have hrw : (M.r s a + M.γ * ∑ s', (M.P s a) s' * V s')
        - (M.r s a + M.γ * ∑ s', (M.P s a) s' * W s')
      = M.γ * ((∑ s', (M.P s a) s' * V s') - ∑ s', (M.P s a) s' * W s') := by ring
  rw [hrw, abs_mul, abs_of_nonneg hγ₀]
  exact mul_le_mul_of_nonneg_left (abs_expect_sub_le M V W s a) hγ₀

/-- The contraction packaged for `ContractingWith`, at rate `‖γ‖₊`. -/
theorem contractingWith_softOptBackup (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) :
    ContractingWith ⟨M.γ, hγ₀⟩ (softOptBackup M τ) := by
  refine ⟨?_, ?_⟩
  · exact_mod_cast hγ₁
  · refine LipschitzWith.of_dist_le_mul fun V W => ?_
    exact dist_softOptBackup_le M τ hτ hγ₀ V W

/-- **`Ṽ*_τ` — the optimal soft value**, as the fixed point of the soft Bellman
optimality operator. This is the object Mei's Eq. (26) names.

Constructed, not asserted. -/
noncomputable def VsoftOpt (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) : S → ℝ :=
  ContractingWith.fixedPoint (softOptBackup M τ)
    (contractingWith_softOptBackup M τ hτ hγ₀ hγ₁)

/-- **The soft Bellman optimality equation.** `Ṽ*_τ(s) = τ log ∑ₐ exp(Q̃*_τ(s,a)/τ)`
— Mei's Eq. (26), now a theorem. -/
theorem VsoftOpt_fixed (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) :
    VsoftOpt M τ hτ hγ₀ hγ₁ s
      = lse τ (fun a => M.r s a
          + M.γ * ∑ s', (M.P s a) s' * VsoftOpt M τ hτ hγ₀ hγ₁ s') := by
  have h := ContractingWith.fixedPoint_isFixedPt
    (contractingWith_softOptBackup M τ hτ hγ₀ hγ₁)
  exact (congrFun h.symm s)

/-- The soft-optimal action values, `Q̃*_τ(s,a) = r(s,a) + γ ∑ P(s'|s,a) Ṽ*_τ(s')`. -/
noncomputable def QsoftOpt (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) (a : A) : ℝ :=
  M.r s a + M.γ * ∑ s', (M.P s a) s' * VsoftOpt M τ hτ hγ₀ hγ₁ s'

/-- **`π*_τ` — THE SOFT-OPTIMAL POLICY.** `π*_τ(a|s) = softmax(Q̃*_τ(s,·)/τ)(a)`,
Mei's Eq. (25).

This is the object Lemma 15's right-hand side is stated over, and it did not
exist in this repo before. Every action gets strictly positive probability
(`softOptimalPolicy_pos`). -/
noncomputable def softOptimalPolicy (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) : Policy S A :=
  fun s => softmax (fun a => QsoftOpt M τ hτ hγ₀ hγ₁ s a / τ)

@[simp] theorem softOptimalPolicy_apply (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) (a : A) :
    (softOptimalPolicy M τ hτ hγ₀ hγ₁ s) a
      = Real.exp (QsoftOpt M τ hτ hγ₀ hγ₁ s a / τ)
          / ∑ a', Real.exp (QsoftOpt M τ hτ hγ₀ hγ₁ s a' / τ) := rfl

/-- `π*_τ` is everywhere strictly positive — a softmax never zeroes an action. -/
theorem softOptimalPolicy_pos (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) (a : A) :
    0 < (softOptimalPolicy M τ hτ hγ₀ hγ₁ s) a :=
  softmax_pos _ a


/-! ## 2. `Ṽ^{π*_τ} = Ṽ*_τ = VsoftStarDisc` — the supremum is ATTAINED

This is the fact Lemma 15's right-hand side needs: `Ṽ^{π*_τ}(ρ)` is not merely
*some* value, it is the optimum `VsoftStarDisc`. Three steps:

* `VsoftOpt_eq_softBackup` — `Ṽ*_τ(s)` is the soft backup of `π*_τ` against
  `Q̃*_τ(s,·)` (`softBackup_softmax`, i.e. Mei's Eq. 26 read backwards).
* `VsoftDisc_softOptimalPolicy` — hence `Ṽ*_τ` solves `π*_τ`'s **soft Bellman
  equation**, and by uniqueness of that fixed point (`eq_zero_of_contraction`)
  it *is* `Ṽ^{π*_τ}`.
* `VsoftDisc_le_VsoftOpt` — every policy's soft value is at most `Ṽ*_τ`
  (`softBackup_le` at each state, then the same contraction), so
  `VsoftStarDisc = Ṽ*_τ` and the `⨆` is attained at `π*_τ`. -/

/-- `Ṽ*_τ(s) = ∑ₐ π*_τ(a|s)·Q̃*_τ(s,a) + τ·H(π*_τ(·|s))` — Mei's Eq. (26)
in `softBackup` form. -/
theorem VsoftOpt_eq_softBackup (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) :
    VsoftOpt M τ hτ hγ₀ hγ₁ s
      = softBackup τ (softOptimalPolicy M τ hτ hγ₀ hγ₁ s)
          (QsoftOpt M τ hτ hγ₀ hγ₁ s) := by
  rw [softOptimalPolicy, softBackup_softmax τ hτ (QsoftOpt M τ hτ hγ₀ hγ₁ s)]
  exact VsoftOpt_fixed M τ hτ hγ₀ hγ₁ s

/-- **`Ṽ^{π*_τ} = Ṽ*_τ`.** The soft-optimal policy's own soft value is the fixed
point of the soft Bellman **optimality** operator — the supremum is attained.

Both sides satisfy `π*_τ`'s soft Bellman equation, whose solution is unique by
`eq_zero_of_contraction`. -/
theorem VsoftDisc_softOptimalPolicy (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) :
    VsoftDisc M (softOptimalPolicy M τ hτ hγ₀ hγ₁) τ s = VsoftOpt M τ hτ hγ₀ hγ₁ s := by
  set π : Policy S A := softOptimalPolicy M τ hτ hγ₀ hγ₁ with hπ
  set D : S → ℝ := fun s => VsoftDisc M π τ s - VsoftOpt M τ hτ hγ₀ hγ₁ s with hD
  have hrec : ∀ s, D s = M.γ * ∑ s', step M π s s' * D s' := by
    intro s
    -- `Ṽ^π` satisfies the soft Bellman equation of `π`.
    have h1 : VsoftDisc M π τ s
        = (∑ a, (π s) a * M.r s a) + τ * entropy (π s)
          + M.γ * ∑ s', step M π s s' * VsoftDisc M π τ s' := by
      have := VsoftDisc_bellman M π τ hτ.le hr hγ₀ hγ₁ s
      rw [this]; unfold softRbar; ring
    -- so does `Ṽ*_τ`, by `VsoftOpt_eq_softBackup`.
    have h2 : VsoftOpt M τ hτ hγ₀ hγ₁ s
        = (∑ a, (π s) a * M.r s a) + τ * entropy (π s)
          + M.γ * ∑ s', step M π s s' * VsoftOpt M τ hτ hγ₀ hγ₁ s' := by
      rw [VsoftOpt_eq_softBackup M τ hτ hγ₀ hγ₁ s]
      unfold softBackup QsoftOpt
      rw [step_expect_eq M π (fun s' => VsoftOpt M τ hτ hγ₀ hγ₁ s') s]
      have hsplit : ∑ a, (π s) a
            * (M.r s a + M.γ * ∑ s', (M.P s a) s' * VsoftOpt M τ hτ hγ₀ hγ₁ s')
          = (∑ a, (π s) a * M.r s a)
            + M.γ * ∑ a, (π s) a * ∑ s', (M.P s a) s' * VsoftOpt M τ hτ hγ₀ hγ₁ s' := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hsplit]; ring
    have hsub : ∑ s', step M π s s' * D s'
        = (∑ s', step M π s s' * VsoftDisc M π τ s')
          - ∑ s', step M π s s' * VsoftOpt M τ hτ hγ₀ hγ₁ s' := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s' _ => by simp only [hD]; ring
    simp only [hD]
    rw [hsub, h1, h2]; ring
  have := eq_zero_of_contraction M π hγ₀ hγ₁ D hrec s
  simp only [hD] at this
  linarith

/-- **`Ṽ*_τ` dominates every policy's soft value.**

At each state, `Ṽ^π(s) = B_τ(π(·|s); Q̃^π(s,·)) ≤ τ log ∑ exp(Q̃^π(s,·)/τ)`
(`softBackup_le`), and the `Q̃` gap is a `γ`-discounted push of the value gap, so
the maximum of `Ṽ^π − Ṽ*_τ` is at most `γ` times itself and hence `≤ 0`. -/
theorem VsoftDisc_le_VsoftOpt (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (s : S) :
    VsoftDisc M π τ s ≤ VsoftOpt M τ hτ hγ₀ hγ₁ s := by
  classical
  obtain ⟨s₁⟩ := ‹Nonempty S›
  set D : S → ℝ := fun s => VsoftDisc M π τ s - VsoftOpt M τ hτ hγ₀ hγ₁ s with hD
  set C : ℝ := Finset.univ.sup' ⟨s₁, mem_univ s₁⟩ D with hC
  have hle : ∀ x, D x ≤ C := fun x => Finset.le_sup' (f := D) (mem_univ x)
  -- The key per-state inequality: `Ṽ^π(s) ≤ Ṽ*_τ(s) + γ·C`.
  have hkey : ∀ s, D s ≤ M.γ * max C 0 := by
    intro s
    have hQ : ∀ a, QsoftDisc M π τ s a ≤ QsoftOpt M τ hτ hγ₀ hγ₁ s a + M.γ * max C 0 := by
      intro a
      unfold QsoftDisc QsoftOpt
      have hpt : ∀ s', VsoftDisc M π τ s' ≤ VsoftOpt M τ hτ hγ₀ hγ₁ s' + max C 0 := by
        intro s'
        have := hle s'
        simp only [hD] at this
        have h0 : C ≤ max C 0 := le_max_left _ _
        linarith
      have hexp : ∑ s', (M.P s a) s' * VsoftDisc M π τ s'
          ≤ (∑ s', (M.P s a) s' * VsoftOpt M τ hτ hγ₀ hγ₁ s') + max C 0 := by
        have hstep : ∑ s', (M.P s a) s' * VsoftDisc M π τ s'
            ≤ ∑ s', (M.P s a) s' * (VsoftOpt M τ hτ hγ₀ hγ₁ s' + max C 0) :=
          Finset.sum_le_sum fun s' _ =>
            mul_le_mul_of_nonneg_left (hpt s') ((M.P s a).nonneg s')
        have hexpand : ∑ s', (M.P s a) s' * (VsoftOpt M τ hτ hγ₀ hγ₁ s' + max C 0)
            = (∑ s', (M.P s a) s' * VsoftOpt M τ hτ hγ₀ hγ₁ s') + max C 0 := by
          have hgen : ∀ (c : ℝ) (f g : S → ℝ), (∑ s', f s' = 1) →
              ∑ s', f s' * (g s' + c) = (∑ s', f s' * g s') + c := by
            intro c f g h1
            have : ∑ s', f s' * (g s' + c)
                = (∑ s', f s' * g s') + ∑ s', f s' * c := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun s' _ => by ring
            rw [this, ← Finset.sum_mul, h1, one_mul]
          exact hgen _ _ _ ((M.P s a).sum_eq_one)
        linarith [hstep, hexpand.le, hexpand.ge]
      nlinarith [hexp, hγ₀, le_max_right C 0]
    -- `lse` is monotone-with-offset, `softBackup_le` closes it.
    have h1 : VsoftDisc M π τ s ≤ lse τ (QsoftDisc M π τ s) := by
      rw [VsoftDisc_eq_softBackup M π τ hτ.le hr hγ₀ hγ₁ s]
      exact softBackup_le τ hτ (QsoftDisc M π τ s) (π s)
    have h2 : lse τ (QsoftDisc M π τ s)
        ≤ lse τ (QsoftOpt M τ hτ hγ₀ hγ₁ s) + M.γ * max C 0 :=
      lse_le_add τ hτ _ _ _ hQ
    have h3 : lse τ (QsoftOpt M τ hτ hγ₀ hγ₁ s) = VsoftOpt M τ hτ hγ₀ hγ₁ s :=
      (VsoftOpt_fixed M τ hτ hγ₀ hγ₁ s).symm
    simp only [hD]
    rw [← h3]
    linarith
  -- Therefore `C ≤ γ·max C 0`, forcing `C ≤ 0`.
  have hCle : C ≤ M.γ * max C 0 := by
    obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup' (⟨s₁, mem_univ s₁⟩ :
      (Finset.univ : Finset S).Nonempty) D
    have hCx : C = D x := by rw [hC]; exact hx
    nth_rewrite 1 [hCx]
    exact hkey x
  have hC0 : C ≤ 0 := by
    rcases le_or_gt C 0 with h | h
    · exact h
    · rw [max_eq_left h.le] at hCle; nlinarith
  have := hle s
  simp only [hD] at this
  linarith

/-- **`VsoftStarDisc = Ṽ*_τ`**, and the supremum defining `Ṽ*` is **attained at
`π*_τ`**.

This is the identification Lemma 15's right-hand side needs: `Ṽ^{π*_τ}(ρ)` in the
paper's statement *is* the `⨆` this repo calls `VsoftStarDisc`. -/
theorem VsoftStarDisc_eq_VsoftOpt (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) :
    VsoftStarDisc M τ s = VsoftOpt M τ hτ hγ₀ hγ₁ s := by
  refine le_antisymm (ciSup_le fun π => VsoftDisc_le_VsoftOpt M τ hτ hr hγ₀ hγ₁ π s) ?_
  rw [← VsoftDisc_softOptimalPolicy M τ hτ hr hγ₀ hγ₁ s]
  exact VsoftDisc_le_VsoftStarDisc M τ hτ.le hr hγ₀ hγ₁ _ s

/-- **The supremum defining `Ṽ*` is attained**, stated directly. -/
theorem VsoftStarDisc_eq_VsoftDisc_softOptimalPolicy (M : FiniteMDP S A) (τ : ℝ)
    (hτ : 0 < τ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) :
    VsoftStarDisc M τ s = VsoftDisc M (softOptimalPolicy M τ hτ hγ₀ hγ₁) τ s := by
  rw [VsoftStarDisc_eq_VsoftOpt M τ hτ hr hγ₀ hγ₁ s,
    VsoftDisc_softOptimalPolicy M τ hτ hr hγ₀ hγ₁ s]


/-! ## 3. Mei's Lemma 26 — the soft sub-optimality gap IS an occupancy-weighted KL

**Verbatim, Mei et al., Lemma 26 (Soft sub-optimality lemma), Eq. (724)**:

> For any policy `π`,
> `Ṽ^{π_τ^*}(ρ) − Ṽ^{π}(ρ)
>   = (1/(1−γ)) ∑_s [d_ρ^{π}(s) · τ · D_KL(π(·|s)‖π_τ^*(·|s))]`.

(Our `dinf` is unnormalized — it sums to `1/(1−γ)` rather than `1` — so the
paper's compensating `1/(1−γ)` does not appear here. Same statement, this repo's
convention throughout; cf. `perfDiffSoft`.)

This is now **provable**, because `π*_τ` exists. `perfDiffSoft` run in the
direction `π := π*_τ`, `π' := π_θ` gives

  `Ṽ^{π_θ}(s₀) − Ṽ*_τ(s₀) = ∑_s d^{π_θ}(s₀,s)·[advGapSoft + τ·entGap]`,

and the bracket collapses, state by state, to `−τ·KL(π_θ(·|s)‖π*_τ(·|s))`:
expanding `Ã^{π*_τ}` and folding `entGap`'s `+τ ∑ π_θ log π*` against the
advantage's `−τ ∑ π_θ log π*` leaves `softBackup τ (π_θ s) (Q̃*_τ(s,·)) − Ṽ*_τ(s)`,
which is exactly (minus) `softBackup_sub_eq_KL`. -/

/-- The per-state KL divergence `D_KL(π(·|s) ‖ π*_τ(·|s))`, written without a
`log`-of-a-ratio so that zero probabilities are harmless. -/
noncomputable def klToSoftOpt (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (π : Policy S A) (s : S) : ℝ :=
  ∑ a, (π s) a
    * (Real.log ((π s) a) - Real.log ((softOptimalPolicy M τ hτ hγ₀ hγ₁ s) a))

/-- **The state-local collapse.** The bracket of `perfDiffSoft` at `π = π*_τ` is
exactly `−τ·D_KL(π(·|s) ‖ π*_τ(·|s))`. -/
theorem advGapSoft_add_entGap_softOpt (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (s : S) :
    advGapSoft M (softOptimalPolicy M τ hτ hγ₀ hγ₁) π τ s
        + τ * entGap (softOptimalPolicy M τ hτ hγ₀ hγ₁) π s
      = -(τ * klToSoftOpt M τ hτ hγ₀ hγ₁ π s) := by
  set ps : Policy S A := softOptimalPolicy M τ hτ hγ₀ hγ₁ with hps
  -- `Q̃^{π*_τ} = Q̃*_τ`, since `Ṽ^{π*_τ} = Ṽ*_τ`.
  have hQ : ∀ a, QsoftDisc M ps τ s a = QsoftOpt M τ hτ hγ₀ hγ₁ s a := by
    intro a
    unfold QsoftDisc QsoftOpt
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun s' _ => ?_))
    rw [VsoftDisc_softOptimalPolicy M τ hτ hr hγ₀ hγ₁ s']
  have hV : VsoftDisc M ps τ s = VsoftOpt M τ hτ hγ₀ hγ₁ s :=
    VsoftDisc_softOptimalPolicy M τ hτ hr hγ₀ hγ₁ s
  -- Expand both terms and cancel the two `τ ∑ π log π*` pieces.
  have hexp : advGapSoft M ps π τ s + τ * entGap ps π s
      = ((∑ a, (π s) a * QsoftOpt M τ hτ hγ₀ hγ₁ s a)
            + τ * entropy (π s))
        - VsoftOpt M τ hτ hγ₀ hγ₁ s := by
    unfold advGapSoft advSoft entGap entropy
    have h1 : ∑ a, (π s) a * (QsoftDisc M ps τ s a - τ * Real.log ((ps s) a)
          - VsoftDisc M ps τ s)
        = (∑ a, (π s) a * QsoftOpt M τ hτ hγ₀ hγ₁ s a)
          - τ * (∑ a, (π s) a * Real.log ((ps s) a))
          - VsoftOpt M τ hτ hγ₀ hγ₁ s := by
      have hstep : ∑ a, (π s) a * (QsoftDisc M ps τ s a - τ * Real.log ((ps s) a)
            - VsoftDisc M ps τ s)
          = (∑ a, (π s) a * QsoftDisc M ps τ s a)
            - τ * (∑ a, (π s) a * Real.log ((ps s) a))
            - (∑ a, (π s) a) * VsoftDisc M ps τ s := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hstep, (π s).sum_eq_one, one_mul, hV]
      congr 2
      exact Finset.sum_congr rfl fun a _ => by rw [hQ a]
    have h2 : ∑ a, (π s) a * (Real.log ((ps s) a) - Real.log ((π s) a))
        = (∑ a, (π s) a * Real.log ((ps s) a))
          - ∑ a, (π s) a * Real.log ((π s) a) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [h1, h2]; ring
  rw [hexp]
  -- The right-hand side is `softBackup τ (π s) Q̃*_τ(s,·) − Ṽ*_τ(s)`, and
  -- `Ṽ*_τ(s) = softBackup τ (softmax(Q̃*_τ/τ)) Q̃*_τ` by `VsoftOpt_eq_softBackup`.
  have hgap := softBackup_sub_eq_KL τ hτ (QsoftOpt M τ hτ hγ₀ hγ₁ s) (π s)
  have hstar : softBackup τ (softmax (fun a => QsoftOpt M τ hτ hγ₀ hγ₁ s a / τ))
        (QsoftOpt M τ hτ hγ₀ hγ₁ s)
      = VsoftOpt M τ hτ hγ₀ hγ₁ s :=
    (VsoftOpt_eq_softBackup M τ hτ hγ₀ hγ₁ s).symm
  rw [hstar] at hgap
  have hbk : softBackup τ (π s) (QsoftOpt M τ hτ hγ₀ hγ₁ s)
      = (∑ a, (π s) a * QsoftOpt M τ hτ hγ₀ hγ₁ s a) + τ * entropy (π s) := rfl
  have hkl : klToSoftOpt M τ hτ hγ₀ hγ₁ π s
      = ∑ a, (π s) a * (Real.log ((π s) a)
          - Real.log ((softmax (fun a => QsoftOpt M τ hτ hγ₀ hγ₁ s a / τ)) a)) := rfl
  rw [hkl]
  linarith [hgap, hbk.le, hbk.ge]

/-- **Mei's Lemma 26 (soft sub-optimality), as an exact identity.**

`Ṽ*_τ(s₀) − Ṽ^π(s₀) = ∑_s d^π(s₀,s) · τ · D_KL(π(·|s) ‖ π*_τ(·|s))`.

Quoted verbatim in the section docstring. This puts the KL on Lemma 15's
right-hand side. -/
theorem soft_subopt_eq_KL (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (s₀ : S) :
    VsoftStarDisc M τ s₀ - VsoftDisc M π τ s₀
      = ∑ s, dinf M π s₀ s * (τ * klToSoftOpt M τ hτ hγ₀ hγ₁ π s) := by
  set ps : Policy S A := softOptimalPolicy M τ hτ hγ₀ hγ₁ with hps
  have hpd := perfDiffSoft M ps π τ hτ.le hr hγ₀ hγ₁ s₀
  have hstar : VsoftStarDisc M τ s₀ = VsoftDisc M ps τ s₀ :=
    VsoftStarDisc_eq_VsoftDisc_softOptimalPolicy M τ hτ hr hγ₀ hγ₁ s₀
  unfold pdSoft at hpd
  rw [hstar]
  have hcollapse : ∑ s, dinf M π s₀ s
        * (advGapSoft M ps π τ s + τ * entGap ps π s)
      = ∑ s, dinf M π s₀ s * (-(τ * klToSoftOpt M τ hτ hγ₀ hγ₁ π s)) :=
    Finset.sum_congr rfl fun s _ => by
      rw [advGapSoft_add_entGap_softOpt M τ hτ hr hγ₀ hγ₁ π s]
  rw [hcollapse] at hpd
  have hneg : ∑ s, dinf M π s₀ s * (-(τ * klToSoftOpt M τ hτ hγ₀ hγ₁ π s))
      = -∑ s, dinf M π s₀ s * (τ * klToSoftOpt M τ hτ hγ₀ hγ₁ π s) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hneg] at hpd
  linarith

/-- The KL to `π*_τ` is nonnegative — so the soft sub-optimality gap is too, and
`soft_subopt_eq_KL` reads as a genuine gap decomposition. -/
theorem klToSoftOpt_nonneg (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (π : Policy S A) (s : S) :
    0 ≤ klToSoftOpt M τ hτ hγ₀ hγ₁ π s := by
  set P : Dist A := softOptimalPolicy M τ hτ hγ₀ hγ₁ s with hP
  have hPpos : ∀ a, 0 < P a := fun a => softOptimalPolicy_pos M τ hτ hγ₀ hγ₁ s a
  have hterm : ∀ a, (π s) a - P a ≤ (π s) a * (Real.log ((π s) a) - Real.log (P a)) := by
    intro a
    rcases eq_or_lt_of_le ((π s).nonneg a) with h0 | h0
    · rw [← h0]; simp only [zero_mul, zero_sub, neg_nonpos, sub_zero]
      linarith [(hPpos a).le]
    · have hx : (0:ℝ) < P a / (π s) a := div_pos (hPpos a) h0
      have hlog := Real.log_le_sub_one_of_pos hx
      rw [Real.log_div (ne_of_gt (hPpos a)) (ne_of_gt h0)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog h0.le
      have hrw : (π s) a * (P a / (π s) a - 1) = P a - (π s) a := by field_simp
      rw [hrw] at hmul
      nlinarith [hmul]
  have hsum : ∑ a, ((π s) a - P a)
      ≤ ∑ a, (π s) a * (Real.log ((π s) a) - Real.log (P a)) :=
    Finset.sum_le_sum fun a _ => hterm a
  rw [Finset.sum_sub_distrib, P.sum_eq_one, (π s).sum_eq_one, sub_self] at hsum
  exact hsum

end SoftOptimal

end Proofs
end PolicyGradient
