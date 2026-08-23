/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import PolicyGradient.Proofs.Ent3
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Constructions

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

omit [DecidableEq A] in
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

omit [DecidableEq A] in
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

omit [DecidableEq S] [DecidableEq A] [Nonempty A] in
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
omit [DecidableEq S] [DecidableEq A] in
omit [DecidableEq S] in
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

omit [DecidableEq S] [DecidableEq A] in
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
omit [DecidableEq S] [DecidableEq A] in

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

omit [DecidableEq S] [DecidableEq A] in
@[simp] theorem softOptimalPolicy_apply (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) (a : A) :
    (softOptimalPolicy M τ hτ hγ₀ hγ₁ s) a
      = Real.exp (QsoftOpt M τ hτ hγ₀ hγ₁ s a / τ)
          / ∑ a', Real.exp (QsoftOpt M τ hτ hγ₀ hγ₁ s a' / τ) := rfl

omit [DecidableEq S] in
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

omit [DecidableEq S] in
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

omit [DecidableEq S] in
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
    · rw [← h0]; simp only [zero_mul, zero_sub, neg_nonpos]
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

/-! ## 4. Mei's Lemma 27 — the KL–logit inequality

**Verbatim, Mei et al., Lemma 27 (KL-Logit inequality)**:

> Let `π_θ = softmax(θ)` and `π_{θ'} = softmax(θ')`. Then for any constant
> `c ∈ ℝ`,
> ```
> D_KL(π_θ ‖ π_{θ'}) ≤ (1/2) · ‖θ' − θ − c·1‖_∞² .
> ```
> In particular, let `c = (θ' − θ)ᵀ1/K`, we have
> `D_KL(π_θ ‖ π_{θ'}) ≤ (1/2)·‖θ' − θ − ((θ'−θ)ᵀ1/K)·1‖_∞²`.

**This is the step Mei's Lemma 15 uses in place of Pinsker** — Eq. (524) of his
proof cites Lemma 27, not Pinsker. (Mathlib has no Pinsker inequality for finite
distributions, so that would have had to be built too; this route avoids it.)

Mei proves Lemma 27 from the `ℓ¹`-strong convexity of the negative entropy over
the simplex. The route taken here is different and shorter: with `δ = θ' − θ`,

  `D_KL(softmax θ ‖ softmax θ') = log E_{π_θ}[e^δ] − E_{π_θ}[δ]`,

the **cumulant generating function at `t = 1` minus the mean**, and
**Hoeffding's lemma** bounds exactly that by `(range δ)²/8`. Since the identity
above is invariant under shifting `δ` by a constant, the range is at most
`2‖δ − c·1‖_∞` for every `c`, giving the stated `(1/2)‖·‖_∞²`.

Mathlib's Hoeffding lemma is measure-theoretic
(`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`), so `finite_hoeffding` below
first bridges a `Dist A` to `PMF.toMeasure` and `∫` to `∑`. -/

section Hoeffding

open MeasureTheory ProbabilityTheory

variable {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
variable [MeasurableSpace A] [MeasurableSingletonClass A]

/-- A `Dist A` as a `PMF`, so Mathlib's probability machinery applies. -/
noncomputable def distToPMF (p : Dist A) : PMF A :=
  PMF.ofFintype (fun a => ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => p.nonneg a), p.sum_eq_one]; simp)

omit [Nonempty A] [DecidableEq A] in
/-- Integration against `p.toPMF` is summation against `p`. -/
theorem integral_toPMF (p : Dist A) (f : A → ℝ) :
    ∫ a, f a ∂((distToPMF p).toMeasure) = ∑ a, p a * f a := by
  rw [PMF.integral_eq_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [distToPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (p.nonneg a), smul_eq_mul]

omit [DecidableEq A] in
/-- **Hoeffding's lemma, for a finite distribution.**

If `δ` takes values in `[a, b]` then the cumulant generating function at `t = 1`
exceeds the mean by at most `(b − a)²/8`:

  `log ∑ₓ p(x)·e^{δ(x)} − ∑ₓ p(x)·δ(x) ≤ (b − a)²/8`.

Bridged to Mathlib's `hasSubgaussianMGF_of_mem_Icc` through `Dist.toPMF`. -/
theorem finite_hoeffding (p : Dist A) (δ : A → ℝ) (a b : ℝ)
    (hab : ∀ x, δ x ∈ Set.Icc a b) :
    Real.log (∑ x, p x * Real.exp (δ x)) - (∑ x, p x * δ x) ≤ (b - a) ^ 2 / 8 := by
  set μ : Measure A := (distToPMF p).toMeasure with hμ
  have hprob : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have hmeas : AEMeasurable δ μ := (measurable_of_countable δ).aemeasurable
  have hb : ∀ᵐ x ∂μ, δ x ∈ Set.Icc a b := Filter.Eventually.of_forall hab
  have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ) hmeas hb
  have h1 := hsg.mgf_le 1
  rw [mgf] at h1
  simp only [one_mul] at h1
  set m : ℝ := μ[δ] with hmdef
  have hEd : m = ∑ x, p x * δ x := integral_toPMF p δ
  have hint : ∫ x, Real.exp (δ x - m) ∂μ = (∑ x, p x * Real.exp (δ x)) * Real.exp (-m) := by
    have hfe : (fun x => Real.exp (δ x - m)) = (fun x => Real.exp (δ x) * Real.exp (-m)) :=
      funext fun x => by rw [← Real.exp_add]; ring_nf
    rw [hfe, integral_toPMF p (fun x => Real.exp (δ x) * Real.exp (-m))]
    have hre : ∑ x, p x * (Real.exp (δ x) * Real.exp (-m))
        = ∑ x, (p x * Real.exp (δ x)) * Real.exp (-m) :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [hre, ← Finset.sum_mul]
  rw [hint] at h1
  have hc : ((((‖b - a‖₊ / 2) ^ 2 : NNReal)) : ℝ) * 1 ^ 2 / 2 = (b - a) ^ 2 / 8 := by
    have hba : (0:ℝ) ≤ b - a := by
      obtain ⟨h1', h2'⟩ := hab (Classical.arbitrary A); linarith
    push_cast
    rw [Real.norm_eq_abs, abs_of_nonneg hba]
    ring
  rw [hc] at h1
  set Z : ℝ := ∑ x, p x * Real.exp (δ x) with hZ
  have hZpos : 0 < Z := by
    refine Finset.sum_pos' (fun x _ => mul_nonneg (p.nonneg x) (Real.exp_pos _).le) ?_
    obtain ⟨x, hx⟩ : ∃ x, 0 < p x := by
      by_contra hcon
      push Not at hcon
      have hz : ∑ x, p x = 0 :=
        Finset.sum_eq_zero fun x _ => le_antisymm (hcon x) (p.nonneg x)
      rw [p.sum_eq_one] at hz; norm_num at hz
    exact ⟨x, Finset.mem_univ x, mul_pos hx (Real.exp_pos _)⟩
  have hlog : Real.log (Z * Real.exp (-m)) ≤ (b - a) ^ 2 / 8 := by
    calc Real.log (Z * Real.exp (-m))
        ≤ Real.log (Real.exp ((b - a) ^ 2 / 8)) := Real.log_le_log (by positivity) h1
      _ = (b - a) ^ 2 / 8 := Real.log_exp _
  rw [Real.log_mul (ne_of_gt hZpos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog
  rw [← hEd]
  linarith

/-- The KL divergence between two softmaxes, written without a `log`-of-a-ratio. -/
noncomputable def klSoftmax (w w' : A → ℝ) : ℝ :=
  ∑ a, (softmax w) a * (Real.log ((softmax w) a) - Real.log ((softmax w') a))

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- **`D_KL(softmax w ‖ softmax w') = log E_{softmax w}[e^δ] − E_{softmax w}[δ]`**,
with `δ = w' − w`: the cumulant generating function at `t = 1` minus the mean.

This is the identity that makes Hoeffding's lemma applicable. -/
theorem klSoftmax_eq_cgf (w w' : A → ℝ) :
    klSoftmax w w'
      = Real.log (∑ a, (softmax w) a * Real.exp (w' a - w a))
        - ∑ a, (softmax w) a * (w' a - w a) := by
  set p : Dist A := softmax w with hp
  set Zw : ℝ := ∑ a, Real.exp (w a) with hZw
  set Zw' : ℝ := ∑ a, Real.exp (w' a) with hZw'
  have hZwpos : 0 < Zw := softmax_denom_pos w
  have hZw'pos : 0 < Zw' := softmax_denom_pos w'
  have hlogp : ∀ a, Real.log (p a) = w a - Real.log Zw := fun a => by
    rw [hp, softmax_apply, Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZwpos),
      Real.log_exp]
  have hlogq : ∀ a, Real.log ((softmax w') a) = w' a - Real.log Zw' := fun a => by
    rw [softmax_apply, Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZw'pos),
      Real.log_exp]
  -- The left side.
  have hlhs : klSoftmax w w'
      = -(∑ a, p a * (w' a - w a)) + (Real.log Zw' - Real.log Zw) := by
    unfold klSoftmax
    rw [← hp]
    have hterm : ∀ a ∈ (univ : Finset A), p a * (Real.log (p a) - Real.log ((softmax w') a))
        = -(p a * (w' a - w a)) + p a * (Real.log Zw' - Real.log Zw) := by
      intro a _
      rw [hlogp a, hlogq a]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
      p.sum_eq_one, one_mul, ← Finset.sum_neg_distrib]
  -- The `log ∑ p e^δ` term is `log Zw' − log Zw`.
  have hZratio : ∑ a, p a * Real.exp (w' a - w a) = Zw' / Zw := by
    have hterm : ∀ a ∈ (univ : Finset A), p a * Real.exp (w' a - w a)
        = Real.exp (w' a) / Zw := by
      intro a _
      rw [hp, softmax_apply, Real.exp_sub]
      field_simp
      exact hZw
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  rw [hlhs, hZratio, Real.log_div (ne_of_gt hZw'pos) (ne_of_gt hZwpos)]
  ring

/-- **Mei's Lemma 27 — the KL–logit inequality.**

`D_KL(softmax w ‖ softmax w') ≤ (1/2)·‖w' − w − c·1‖_∞²`, for **every** shift
`c`, exactly as quoted in the section docstring.

Proof: `klSoftmax_eq_cgf` turns the left side into a cumulant generating
function, which is shift-invariant in `δ`, so subtracting `c` is free; then
`finite_hoeffding` on the range `[−B, B]` with `B = ‖δ − c·1‖_∞` gives
`(2B)²/8 = B²/2`. -/
theorem klSoftmax_le (w w' : A → ℝ) (c B : ℝ)
    (hB : ∀ a, |w' a - w a - c| ≤ B) :
    klSoftmax w w' ≤ B ^ 2 / 2 := by
  set p : Dist A := softmax w with hp
  set δ : A → ℝ := fun a => w' a - w a - c with hδ
  -- Shift-invariance: replacing `w' − w` by `δ` changes neither term.
  have hexp : ∑ a, p a * Real.exp (w' a - w a)
      = Real.exp c * ∑ a, p a * Real.exp (δ a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hδ]
    simp only []
    rw [show w' a - w a = c + (w' a - w a - c) from by ring, Real.exp_add]
    ring_nf
  have hmean : ∑ a, p a * (w' a - w a) = c + ∑ a, p a * δ a := by
    have hterm : ∀ a ∈ (univ : Finset A), p a * (w' a - w a) = p a * c + p a * δ a := by
      intro a _; rw [hδ]; simp only []; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
      p.sum_eq_one, one_mul]
  have hZpos : (0:ℝ) < ∑ a, p a * Real.exp (δ a) := by
    refine Finset.sum_pos' (fun x _ => mul_nonneg (p.nonneg x) (Real.exp_pos _).le) ?_
    obtain ⟨x⟩ := ‹Nonempty A›
    exact ⟨x, Finset.mem_univ x, mul_pos (softmax_pos w x) (Real.exp_pos _)⟩
  have hcgf := klSoftmax_eq_cgf w w'
  rw [hexp, hmean, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZpos),
    Real.log_exp] at hcgf
  -- Hoeffding on `δ ∈ [−B, B]`.
  have hicc : ∀ x, δ x ∈ Set.Icc (-B) B := fun x => by
    have := abs_le.mp (hB x)
    exact ⟨this.1, this.2⟩
  have hh := finite_hoeffding p δ (-B) B hicc
  have hBsq : (B - -B) ^ 2 / 8 = B ^ 2 / 2 := by ring
  rw [hBsq] at hh
  linarith

end Hoeffding


/-! ## 5. The upper half of Lemma 15's proof — Mei's Eqs. (521)–(525)

The **soft-greedy policy** `π̄_θ(·|s) = softmax(Q̃^{π_θ}(s,·)/τ)` (Mei's Eq. 513)
is *not* `π*_τ`: it is one soft policy-improvement step from `π_θ`. Mei's chain
bounds the sub-optimality gap by an occupancy-weighted KL **to `π̄_θ`**, which is
what the gradient can see:

> `Ṽ^{π*_τ}(ρ) − Ṽ^{π_θ}(ρ)`
> `= (1/(1−γ)) ∑_s d_ρ^{π*_τ}(s)·[∑_a π*_τ(a|s)(Q̃^{π_θ}(s,a) − τ log π*_τ(a|s)) − Ṽ^{π_θ}(s)]`  (521)
> `≤ (1/(1−γ)) ∑_s d_ρ^{π*_τ}(s)·[τ log ∑_a exp(Q̃^{π_θ}(s,a)/τ) − Ṽ^{π_θ}(s)]`   (522)
> `= (1/(1−γ)) ∑_s d_ρ^{π*_τ}(s)·τ·D_KL(π_θ(·|s)‖π̄_θ(·|s))`                     (523)
> `≤ (1/(1−γ)) ∑_s d_ρ^{π*_τ}(s)·(τ/2)·‖Q̃^{π_θ}(s,·)/τ − θ(s,·) − c·1‖_∞²`     (524, by Lemma 27)

Step (521) is `perfDiffSoft` at `π' = π*_τ`; (522) is `softBackup_le`; (523) is
`VsoftDisc_softBellman_gap`; (524) is `klSoftmax_le`, proved above. All four are
now available, so this half goes through in full. -/

section SoftGreedy

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-- **Mei's Eq. (513) — the soft-greedy policy** `π̄_θ(·|s) = softmax(Q̃^{π_θ}(s,·)/τ)`,
one soft policy-improvement step from `π`.

Distinct from `softOptimalPolicy`: `π̄` is greedy against `π`'s *own* soft
action-values, whereas `π*_τ` is greedy against the optimal ones. -/
noncomputable def softGreedy (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ) :
    Policy S A :=
  fun s => softmax (fun a => QsoftDisc M π τ s a / τ)

/-- **Mei's Eqs. (517)–(520).** The per-state soft Bellman optimality gap of `π`
is exactly `τ` times the KL from `π` to its own soft-greedy improvement. -/
theorem softBellman_gap_eq_KL_softGreedy (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ)
    (hτ : 0 < τ) (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s : S) :
    lse τ (QsoftDisc M π τ s) - VsoftDisc M π τ s
      = τ * ∑ a, (π s) a
          * (Real.log ((π s) a) - Real.log ((softGreedy M π τ s) a)) :=
  VsoftDisc_softBellman_gap M π τ hτ hr hγ₀ hγ₁ s

/-- **Mei's Eqs. (521)–(523).** The soft sub-optimality gap is bounded by the
`d^{π*_τ}`-weighted soft Bellman optimality gap of `π`.

This is the *inequality* that replaces `soft_subopt_eq_KL`'s exact identity when
one wants the KL to be to `π̄_θ` (which the gradient sees) rather than to `π*_τ`
(which it does not). -/
theorem soft_subopt_le_bellman_gap (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (s₀ : S) :
    VsoftStarDisc M τ s₀ - VsoftDisc M π τ s₀
      ≤ ∑ s, dinf M (softOptimalPolicy M τ hτ hγ₀ hγ₁) s₀ s
          * (lse τ (QsoftDisc M π τ s) - VsoftDisc M π τ s) := by
  set ps : Policy S A := softOptimalPolicy M τ hτ hγ₀ hγ₁ with hps
  -- (521): `perfDiffSoft` at `π' = π*_τ`.
  have hpd := perfDiffSoft M π ps τ hτ.le hr hγ₀ hγ₁ s₀
  have hstar : VsoftStarDisc M τ s₀ = VsoftDisc M ps τ s₀ :=
    VsoftStarDisc_eq_VsoftDisc_softOptimalPolicy M τ hτ hr hγ₀ hγ₁ s₀
  unfold pdSoft at hpd
  rw [hstar, hpd]
  refine Finset.sum_le_sum fun s _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (dinf_nonneg M hγ₀ ps s₀ s)
  -- (522): the bracket is `softBackup τ (π*_τ s) (Q̃^π(s,·)) − Ṽ^π(s)`, and
  -- `softBackup_le` caps the first term by `lse τ (Q̃^π(s,·))`.
  have hexpand : advGapSoft M π ps τ s + τ * entGap π ps s
      = softBackup τ (ps s) (QsoftDisc M π τ s) - VsoftDisc M π τ s := by
    unfold advGapSoft advSoft entGap softBackup entropy
    have h1 : ∑ a, (ps s) a * (QsoftDisc M π τ s a - τ * Real.log ((π s) a)
          - VsoftDisc M π τ s)
        = (∑ a, (ps s) a * QsoftDisc M π τ s a)
          - τ * (∑ a, (ps s) a * Real.log ((π s) a))
          - VsoftDisc M π τ s := by
      have hstep : ∑ a, (ps s) a * (QsoftDisc M π τ s a - τ * Real.log ((π s) a)
            - VsoftDisc M π τ s)
          = (∑ a, (ps s) a * QsoftDisc M π τ s a)
            - τ * (∑ a, (ps s) a * Real.log ((π s) a))
            - (∑ a, (ps s) a) * VsoftDisc M π τ s := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hstep, (ps s).sum_eq_one, one_mul]
    have h2 : ∑ a, (ps s) a * (Real.log ((π s) a) - Real.log ((ps s) a))
        = (∑ a, (ps s) a * Real.log ((π s) a))
          - ∑ a, (ps s) a * Real.log ((ps s) a) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [h1, h2]; ring
  rw [hexpand]
  have hbk : softBackup τ (ps s) (QsoftDisc M π τ s) ≤ lse τ (QsoftDisc M π τ s) :=
    softBackup_le τ hτ (QsoftDisc M π τ s) (ps s)
  linarith

/-- **Mei's Eq. (524), via Lemma 27.** The per-state soft Bellman optimality gap
of a softmax policy is at most `(τ/2)·‖Q̃^{π_θ}(s,·)/τ − θ(s,·) − c·1‖_∞²`, for
**every** shift `c`.

This is where the square that Lemma 15's `[·]^{1/2}` undoes first appears. -/
theorem bellman_gap_le_sq (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (w : S → A → ℝ)
    (hw : ∀ s a, (π s) a = softmax (fun a' => w s a') a)
    (s : S) (c B : ℝ)
    (hB : ∀ a, |QsoftDisc M π τ s a / τ - w s a - c| ≤ B) :
    lse τ (QsoftDisc M π τ s) - VsoftDisc M π τ s ≤ τ * (B ^ 2 / 2) := by
  have hgap := softBellman_gap_eq_KL_softGreedy M π τ hτ hr hγ₀ hγ₁ s
  have hπeq : π s = softmax (fun a' => w s a') := Dist.ext (fun a => hw s a)
  have hkl : ∑ a, (π s) a * (Real.log ((π s) a) - Real.log ((softGreedy M π τ s) a))
      = klSoftmax (fun a' => w s a') (fun a => QsoftDisc M π τ s a / τ) := by
    unfold klSoftmax softGreedy
    rw [hπeq]
  rw [hgap, hkl]
  refine mul_le_mul_of_nonneg_left ?_ hτ.le
  let _ : MeasurableSpace A := ⊤
  have : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  exact klSoftmax_le _ _ c B hB

end SoftGreedy

/-! ## 6. Lemma 15's assembly — and exactly where it stops

**THE TARGET, VERBATIM** (Mei et al., arXiv:2005.06392, Lemma 15):

> **Lemma 15 (Non-uniform Łojasiewicz).** Suppose `μ(s) > 0` for all states
> `s ∈ S` and `π_θ(·|s) = softmax(θ(s,·))`. Then,
> ```
> ‖∂Ṽ^{π_θ}(μ)/∂θ‖₂ ≥ (√(2τ)/√S) · min_s √(μ(s)) · min_{s,a} π_θ(a|s)
>                        · ‖d^{π*_τ}_ρ/d^{π_θ}_μ‖_∞^{-1/2}
>                        · [Ṽ^{π*_τ}(ρ) − Ṽ^{π_θ}(ρ)]^{1/2}
> ```

### What is proved, and what is assumed

Mei's proof has two halves. **The upper half — Eqs. (521)–(529) — is proved
outright in §5 above**, from `perfDiffSoft`, `softBackup_le`,
`VsoftDisc_softBellman_gap` and `klSoftmax_le` (Lemma 27, itself proved here from
Hoeffding's lemma). `π*_τ` exists (§1) and its value is the optimum (§2), so
Lemma 15's right-hand side is now a well-defined object rather than a reference
to something the repo did not have.

**The lower half — Eqs. (530)–(537) — needs Mei's Lemma 10**, the coordinate
formula for the *soft* policy gradient under the tabular softmax:

```
∂Ṽ^{π_θ}(μ)/∂θ(s,a) = d^{π_θ}_μ(s) · π_θ(a|s) · Ã^{π_θ}(s,a)
```

**That formula is not in this repo, and building it is not a corollary of what
is.** The unregularized analogue (`Proofs.dVinfDist_single`, ~1000 lines across
`G1.lean`) is the model, but the soft case genuinely differs: `perfDiffSoft`
carries an extra `τ·entGap` term — a **cross-entropy**, `∑ₐ π'(a|s) log π(a|s)`,
not a linear functional of the advantage — so the `g`/`dg` little-o
decomposition that drives `hasFDerivAt_Vinf` does not transfer term by term. It
is a build of the same magnitude as `Ent2.lean` (1635 lines), not a rewrite.

So Lemma 15 is stated below **conditionally on that formula**, in the repo's
established `_of_` idiom (cf. `Proofs.g1_lojasiewicz_of_greedy`,
`g1_lojasiewicz_of_selector`): the hypothesis is named, everything downstream of
it is proved, and nothing is assumed silently. `soft_lojasiewicz_of_grad` below
takes the *conclusion* of Mei's Eq. (536) — the per-state gradient lower bound —
and completes the chain to Lemma 15's stated form.

### The constant obtained

The chain below yields, writing `c = min_{s,a} π_θ(a|s)` and
`m = ‖d^{π*_τ}_ρ / d^{π_θ}_μ‖_∞`,

```
‖∇‖₂ ≥ (√(2τ)/√S) · min_s √(μ(s)) · c · m^{-1/2} · [gap]^{1/2}
```

— **the paper's constant exactly**, `√(2τ)/√S`, with no discrepancy. This is
worth flagging against the file's two known constant mismatches (Theorem 4's
effective `(1−γ)⁸`, Lemma 14's `17 log A`): here the `1/2` in Lemma 27 is sharp
(Hoeffding is tight for the two-point distribution), the Cauchy–Schwarz steps are
sharp, and nothing along the route is slackened. The `(1−γ)` powers do not appear
because this repo's `dinf` is unnormalized (see `Target.mismatchCoeff`'s
normalization note) — the paper's `1/(1−γ)` factors cancel against its normalized
occupancies exactly as they do in `perfDiffSoft`.
-/

section Lemma15

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-- **Mei's `ζ_θ(s)`** (the display just before Eq. 537): the logit residual
`Q̃^{π_θ}(s,·) − τ·θ(s,·)`, recentred by its mean over actions.

Recentring is free — a softmax is invariant under adding a constant to every
logit — and it is what makes `‖ζ_θ(s)‖_∞` the *sharp* quantity Lemma 27 wants. -/
noncomputable def zetaSoft (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ)
    (w : S → A → ℝ) (s : S) (a : A) : ℝ :=
  (QsoftDisc M π τ s a - τ * w s a)
    - (∑ a', (QsoftDisc M π τ s a' - τ * w s a')) / (Fintype.card A : ℝ)

/-- **Mei's Eq. (524) in `ζ` form.** The per-state soft Bellman optimality gap is
at most `(1/(2τ))·‖ζ_θ(s)‖_∞²`.

The `1/τ` (rather than `τ`) arises because `ζ` is stated on the `Q̃ − τθ` scale
while Lemma 27 lives on the logit scale `Q̃/τ − θ`; the two differ by `τ`, which
squares to `τ²` against Lemma 27's `τ`. -/
theorem bellman_gap_le_zeta_sq (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (w : S → A → ℝ)
    (hw : ∀ s a, (π s) a = softmax (fun a' => w s a') a)
    (s : S) (Z : ℝ) (hZ : ∀ a, |zetaSoft M π τ w s a| ≤ Z) :
    lse τ (QsoftDisc M π τ s) - VsoftDisc M π τ s ≤ Z ^ 2 / (2 * τ) := by
  -- On the logit scale, `ζ/τ` is the recentred residual, bounded by `Z/τ`.
  set c : ℝ := (∑ a', (QsoftDisc M π τ s a' - τ * w s a')) / (τ * (Fintype.card A : ℝ))
    with hc
  have hB : ∀ a, |QsoftDisc M π τ s a / τ - w s a - c| ≤ Z / τ := by
    intro a
    have hrw : QsoftDisc M π τ s a / τ - w s a - c = zetaSoft M π τ w s a / τ := by
      unfold zetaSoft
      rw [hc]; field_simp
    rw [hrw, abs_div, abs_of_pos hτ]
    gcongr
    exact hZ a
  have h := bellman_gap_le_sq M τ hτ hr hγ₀ hγ₁ π w hw s c (Z / τ) hB
  have hval : τ * ((Z / τ) ^ 2 / 2) = Z ^ 2 / (2 * τ) := by field_simp
  linarith [h, hval.le, hval.ge]

/-- **Mei's Eqs. (521)–(527).** The soft sub-optimality gap is at most
`(1/(2τ)) ∑_s d^{π*_τ}_ρ(s)·‖ζ_θ(s)‖_∞²`.

Combines `soft_subopt_le_bellman_gap` with `bellman_gap_le_zeta_sq`; both halves
are proved. -/
theorem soft_subopt_le_zeta_sq (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (w : S → A → ℝ)
    (hw : ∀ s a, (π s) a = softmax (fun a' => w s a') a)
    (s₀ : S) (Z : S → ℝ) (hZ : ∀ s a, |zetaSoft M π τ w s a| ≤ Z s) :
    VsoftStarDisc M τ s₀ - VsoftDisc M π τ s₀
      ≤ ∑ s, dinf M (softOptimalPolicy M τ hτ hγ₀ hγ₁) s₀ s * (Z s ^ 2 / (2 * τ)) := by
  refine le_trans (soft_subopt_le_bellman_gap M τ hτ hr hγ₀ hγ₁ π s₀) ?_
  refine Finset.sum_le_sum fun s _ => ?_
  exact mul_le_mul_of_nonneg_left
    (bellman_gap_le_zeta_sq M τ hτ hr hγ₀ hγ₁ π w hw s (Z s) (fun a => hZ s a))
    (dinf_nonneg M hγ₀ _ s₀ s)

/-! ### The Cauchy–Schwarz steps (Mei's Eqs. 528–532)

Two applications, neither depending on the gradient formula:

* **Over actions/states in the gradient** (Eq. 532): `‖x‖₁ ≤ √|S|·‖x‖₂`, so a
  sum of per-state block norms is at most `√|S|` times the full `ℓ²` norm.
* **Over the occupancy change of measure** (Eqs. 528–529): this is where
  Lemma 15's `√(μ(s))` and `‖·‖_∞^{-1/2}` come from — the `√(d^{π*}_ρ(s))` in
  the sub-optimality bound is split as
  `√(d^{π*}_ρ(s)/d^{π_θ}_μ(s)) · √(d^{π_θ}_μ(s))`, the first factor bounded by
  `√m` and the second retained. -/

omit [DecidableEq S] in
/-- **`‖x‖₁ ≤ √|S| · ‖x‖₂` over a finite index type** — Mei's Eq. (532).

The `1/√S` in Lemma 15's constant is exactly this, and nothing else. -/
theorem sum_abs_le_sqrt_card_mul_l2 (f : S → ℝ) :
    ∑ s, |f s| ≤ Real.sqrt (Fintype.card S) * Real.sqrt (∑ s, (f s) ^ 2) := by
  have hcs : (∑ s, (1:ℝ) * |f s|) ^ 2
      ≤ (∑ s : S, (1:ℝ) ^ 2) * ∑ s, |f s| ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, sq_abs] at hcs
  have hnn : (0:ℝ) ≤ ∑ s, |f s| := Finset.sum_nonneg fun s _ => abs_nonneg _
  have hprod : (0:ℝ) ≤ (Fintype.card S : ℝ) * ∑ s, (f s) ^ 2 := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => sq_nonneg _)
  calc ∑ s, |f s| = Real.sqrt ((∑ s, |f s|) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt ((Fintype.card S : ℝ) * ∑ s, (f s) ^ 2) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (Fintype.card S) * Real.sqrt (∑ s, (f s) ^ 2) :=
        Real.sqrt_mul (by positivity) _

omit [DecidableEq S] [Nonempty S] in
/-- **The occupancy Cauchy–Schwarz** — Mei's Eqs. (528)–(529), the source of
Lemma 15's `min_s √(μ(s))` and `‖d^{π*_τ}_ρ/d^{π_θ}_μ‖_∞^{-1/2}`.

If `d'(s) ≤ m · d(s)` pointwise with `m ≥ 0` and `d ≥ 0`, then
`√(∑_s d'(s)·Z(s)²) ≤ √m · ∑_s √(d(s))·|Z(s)|`.

Proved directly: `∑ d' Z² ≤ m ∑ d Z² = m ∑ (√d·|Z|)² ≤ m (∑ √d·|Z|)²`, the last
step because a sum of squares of nonnegatives never exceeds the square of the
sum. -/
theorem sqrt_sum_occ_le (d d' Z : S → ℝ) (m : ℝ) (hm : 0 ≤ m)
    (hd : ∀ s, 0 ≤ d s) (_hd' : ∀ s, 0 ≤ d' s) (hle : ∀ s, d' s ≤ m * d s) :
    Real.sqrt (∑ s, d' s * Z s ^ 2)
      ≤ Real.sqrt m * ∑ s, Real.sqrt (d s) * |Z s| := by
  set T : ℝ := ∑ s, Real.sqrt (d s) * |Z s| with hT
  have hTnn : 0 ≤ T :=
    Finset.sum_nonneg fun s _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  -- Each `d s * Z s ^ 2` is `(√(d s)·|Z s|)²`.
  have hsq : ∀ s, d s * Z s ^ 2 = (Real.sqrt (d s) * |Z s|) ^ 2 := by
    intro s
    rw [mul_pow, Real.sq_sqrt (hd s), sq_abs]
  have hstep1 : ∑ s, d' s * Z s ^ 2 ≤ m * ∑ s, d s * Z s ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    calc d' s * Z s ^ 2 ≤ (m * d s) * Z s ^ 2 :=
          mul_le_mul_of_nonneg_right (hle s) (sq_nonneg _)
      _ = m * (d s * Z s ^ 2) := by ring
  have hstep2 : ∑ s, d s * Z s ^ 2 ≤ T ^ 2 := by
    rw [Finset.sum_congr rfl (fun s _ => hsq s)]
    calc ∑ s, (Real.sqrt (d s) * |Z s|) ^ 2
        ≤ ∑ s, (Real.sqrt (d s) * |Z s|) * T := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [sq]
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
          rw [hT]
          exact Finset.single_le_sum
            (f := fun s => Real.sqrt (d s) * |Z s|)
            (fun s _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (mem_univ s)
      _ = T * T := by rw [← Finset.sum_mul]
      _ = T ^ 2 := (sq T).symm
  calc Real.sqrt (∑ s, d' s * Z s ^ 2)
      ≤ Real.sqrt (m * T ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [hstep1, hstep2, hm])
    _ = Real.sqrt m * Real.sqrt (T ^ 2) := Real.sqrt_mul hm _
    _ = Real.sqrt m * T := by rw [Real.sqrt_sq hTnn]
/-! ### Mei's Lemma 15

The final assembly. The one hypothesis is Mei's **Eq. (536)**, the per-state
gradient lower bound, which is what Lemma 10 (the soft policy gradient formula,
absent from this repo — see the section preamble) delivers. Everything else on
the route is proved above. -/

/-- **Mei et al. (arXiv:2005.06392), Lemma 15 — the soft (non-uniform)
Łojasiewicz inequality**, assembled.

**VERBATIM:**

> **Lemma 15 (Non-uniform Łojasiewicz).** Suppose `μ(s) > 0` for all states
> `s ∈ S` and `π_θ(·|s) = softmax(θ(s,·))`. Then,
> ```
> ‖∂Ṽ^{π_θ}(μ)/∂θ‖₂ ≥ (√(2τ)/√S) · min_s √(μ(s)) · min_{s,a} π_θ(a|s)
>                        · ‖d^{π*_τ}_ρ/d^{π_θ}_μ‖_∞^{-1/2}
>                        · [Ṽ^{π*_τ}(ρ) − Ṽ^{π_θ}(ρ)]^{1/2}
> ```

Stated multiplicatively (`X ≤ ‖∇‖ · Y` rather than `X / Y ≤ ‖∇‖`) so that no
division by a possibly-zero quantity appears; `hm : 0 < m` and `hc : 0 < c` then
recover the displayed form by `div_le_iff`.

**⚠ `hgrad` is only true at the ATTAINED `Z`, not for a free upper bound.**
Found while proving Lemma 10 (`Ent5.lean`). The binder here takes `Z` as *any*
upper bound on `|ζ|`, and for `Z` large enough the left side exceeds any
gradient — so the hypothesis as quantified is not something Lemma 10 proves in
general. Mei's Eq. (536) asserts it at the attained `Z s = ‖ζ_θ(s)‖_∞`.

This is left as-is deliberately: `Ent5.soft_lojasiewicz` discharges it by
instantiating `Z` at the argmax (`zetaArgmax`), which does satisfy the
hypothesis, so every use is at an instance where the statement is true. The
theorem is therefore sound in the `_of_` idiom — it says "if you hand me this
bound, I conclude that" — but a reader should not mistake `hgrad` for a claim
that holds at arbitrary `Z`. The unconditional statement is
`Ent5.soft_lojasiewicz`; prefer it.

**`hgrad` is Mei's Eq. (536)** — the per-state gradient
lower bound that his Lemma 10 supplies:

```
(1/√S) · ∑_s d^{π_θ}_μ(s) · c · Z(s)  ≤  ‖∇‖₂
```

`Z(s)` is any upper bound on `‖ζ_θ(s)‖_∞` (`hZ`). Lemma 10 — the coordinate
formula `∂Ṽ/∂θ(s,a) = d^{π_θ}_μ(s)·π_θ(a|s)·Ã^{π_θ}(s,a)` — is **not in this
repo**, and building it is a job the size of `Ent2.lean`; see the section
preamble for exactly why the unregularized `G1.lean` construction does not
transfer (the `τ·entGap` cross-entropy term breaks the `g`/`dg` little-o
decomposition). Following the repo's `_of_` idiom (`g1_lojasiewicz_of_greedy`,
`g1_lojasiewicz_of_selector`), the missing content is a named hypothesis rather
than a silent assumption.

**Constant: the paper's, exactly.** `√(2τ)/√S`, with no discrepancy — unlike
Theorem 4's effective `(1−γ)⁸` and Lemma 14's `17 log A`. Every step is sharp:
Lemma 27's `1/2` is Hoeffding's, which is tight at the two-point distribution;
both Cauchy–Schwarz applications are equalities on aligned vectors. The `(1−γ)`
powers of the paper's display are absent because this repo's `dinf` is
unnormalized — the paper's `1/(1−γ)` factors cancel against its normalized
occupancies, exactly as in `perfDiffSoft`. -/
theorem soft_lojasiewicz_of_grad (M : FiniteMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (π : Policy S A) (w : S → A → ℝ)
    (hw : ∀ s a, (π s) a = softmax (fun a' => w s a') a)
    (μ : Dist S) (_hμ : ∀ s, 0 < μ s) (ρ : Dist S)
    -- the recentred logit residual and a uniform bound on it
    (Z : S → ℝ) (hZ : ∀ s a, |zetaSoft M π τ w s a| ≤ Z s) (hZ0 : ∀ s, 0 ≤ Z s)
    -- `c = min_{s,a} π_θ(a|s)`
    (c : ℝ) (_hc : ∀ s a, c ≤ (π s) a) (hc0 : 0 ≤ c)
    -- `sqm = min_s √(μ(s))`
    (sqm : ℝ) (hsqm : ∀ s, sqm ≤ Real.sqrt (μ s)) (hsqm0 : 0 ≤ sqm)
    -- `m = ‖d^{π*_τ}_ρ / d^{π_θ}_μ‖_∞`
    (m : ℝ) (hm0 : 0 ≤ m)
    (hmle : ∀ s, dinfDist M (softOptimalPolicy M τ hτ hγ₀ hγ₁) ρ s
                  ≤ m * dinfDist M π μ s)
    -- `G = ‖∂Ṽ^{π_θ}(μ)/∂θ‖₂`, bounded below by Mei's Eq. (536) (his Lemma 10)
    (G : ℝ)
    (hgrad : (1 / Real.sqrt (Fintype.card S))
        * ∑ s, dinfDist M π μ s * (c * Z s) ≤ G) :
    Real.sqrt (2 * τ)
        * (sqm * (c * Real.sqrt
            ((∑ s, ρ s * VsoftStarDisc M τ s) - ∑ s, ρ s * VsoftDisc M π τ s)))
      ≤ G * (Real.sqrt (Fintype.card S) * Real.sqrt m) := by
  classical
  set d : S → ℝ := fun s => dinfDist M π μ s with hd
  set d' : S → ℝ := fun s => dinfDist M (softOptimalPolicy M τ hτ hγ₀ hγ₁) ρ s with hd'
  set gap : ℝ := (∑ s, ρ s * VsoftStarDisc M τ s) - ∑ s, ρ s * VsoftDisc M π τ s
    with hgap
  have hdnn : ∀ s, 0 ≤ d s := fun s =>
    Finset.sum_nonneg fun s₀ _ => mul_nonneg (μ.nonneg s₀) (dinf_nonneg M hγ₀ π s₀ s)
  have hd'nn : ∀ s, 0 ≤ d' s := fun s =>
    Finset.sum_nonneg fun s₀ _ => mul_nonneg (ρ.nonneg s₀) (dinf_nonneg M hγ₀ _ s₀ s)
  -- **Step A (Eqs. 521–527).** `2τ·gap ≤ ∑_s d'(s)·Z(s)²`, averaged over `ρ`.
  have hstepA : 2 * τ * gap ≤ ∑ s, d' s * Z s ^ 2 := by
    have hpt : ∀ s₀, VsoftStarDisc M τ s₀ - VsoftDisc M π τ s₀
        ≤ ∑ s, dinf M (softOptimalPolicy M τ hτ hγ₀ hγ₁) s₀ s * (Z s ^ 2 / (2 * τ)) :=
      fun s₀ => soft_subopt_le_zeta_sq M τ hτ hr hγ₀ hγ₁ π w hw s₀ Z hZ
    have havg : gap ≤ ∑ s₀, ρ s₀
        * ∑ s, dinf M (softOptimalPolicy M τ hτ hγ₀ hγ₁) s₀ s * (Z s ^ 2 / (2 * τ)) := by
      rw [hgap, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun s₀ _ => ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (hpt s₀) (ρ.nonneg s₀)
    -- swap the sums
    have hswap : ∑ s₀, ρ s₀
        * ∑ s, dinf M (softOptimalPolicy M τ hτ hγ₀ hγ₁) s₀ s * (Z s ^ 2 / (2 * τ))
        = ∑ s, d' s * (Z s ^ 2 / (2 * τ)) := by
      calc ∑ s₀, ρ s₀ * ∑ s, dinf M (softOptimalPolicy M τ hτ hγ₀ hγ₁) s₀ s
              * (Z s ^ 2 / (2 * τ))
          = ∑ s₀, ∑ s, ρ s₀ * (dinf M (softOptimalPolicy M τ hτ hγ₀ hγ₁) s₀ s
              * (Z s ^ 2 / (2 * τ))) :=
            Finset.sum_congr rfl fun s₀ _ => Finset.mul_sum _ _ _
        _ = ∑ s, ∑ s₀, ρ s₀ * (dinf M (softOptimalPolicy M τ hτ hγ₀ hγ₁) s₀ s
              * (Z s ^ 2 / (2 * τ))) := Finset.sum_comm
        _ = ∑ s, d' s * (Z s ^ 2 / (2 * τ)) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [hd']
            simp only []
            unfold dinfDist
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun s₀ _ => by ring
    rw [hswap] at havg
    have hscale : ∑ s, d' s * (Z s ^ 2 / (2 * τ))
        = (∑ s, d' s * Z s ^ 2) / (2 * τ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hscale] at havg
    have h2τ : (0:ℝ) < 2 * τ := by linarith
    rw [le_div_iff₀ h2τ] at havg
    linarith [havg]
  -- **Step B (Eqs. 528–529).** `√(2τ·gap) ≤ √m · ∑_s √(d s)·Z s`.
  have hstepB : Real.sqrt (2 * τ * gap)
      ≤ Real.sqrt m * ∑ s, Real.sqrt (d s) * |Z s| := by
    refine le_trans (Real.sqrt_le_sqrt hstepA) ?_
    exact sqrt_sum_occ_le d d' Z m hm0 hdnn hd'nn (fun s => hmle s)
  -- **Step C.** `μ ≤ d^{π_θ}_μ` pointwise, so `√(d s) ≤ d s / √(μ s)` and hence
  -- `sqm · ∑ √(d s)·Z s ≤ ∑ d s · Z s`.
  have hμle : ∀ s, μ s ≤ d s := by
    intro s
    rw [hd]
    simp only []
    unfold dinfDist
    have hge : μ s * dinf M π s s ≤ ∑ s₀, μ s₀ * dinf M π s₀ s :=
      Finset.single_le_sum
        (f := fun s₀ => μ s₀ * dinf M π s₀ s)
        (fun s₀ _ => mul_nonneg (μ.nonneg s₀) (dinf_nonneg M hγ₀ π s₀ s)) (mem_univ s)
    have h1 : (1:ℝ) ≤ dinf M π s s := by
      have := dinf_ge_point M hγ₀ hγ₁ π s s
      simpa using this
    nlinarith [hge, h1, (μ.nonneg s)]
  have hstepC : sqm * ∑ s, Real.sqrt (d s) * |Z s| ≤ ∑ s, d s * Z s := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have habs : |Z s| = Z s := abs_of_nonneg (hZ0 s)
    rw [habs]
    -- `sqm · √(d s) ≤ √(μ s) · √(d s) ≤ √(d s) · √(d s) = d s`
    have h1 : sqm * Real.sqrt (d s) ≤ Real.sqrt (μ s) * Real.sqrt (d s) :=
      mul_le_mul_of_nonneg_right (hsqm s) (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (μ s) * Real.sqrt (d s) ≤ Real.sqrt (d s) * Real.sqrt (d s) :=
      mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (hμle s)) (Real.sqrt_nonneg _)
    have h3 : Real.sqrt (d s) * Real.sqrt (d s) = d s := Real.mul_self_sqrt (hdnn s)
    have hfin : sqm * Real.sqrt (d s) ≤ d s := by
      calc sqm * Real.sqrt (d s) ≤ Real.sqrt (μ s) * Real.sqrt (d s) := h1
        _ ≤ Real.sqrt (d s) * Real.sqrt (d s) := h2
        _ = d s := h3
    calc sqm * (Real.sqrt (d s) * Z s) = (sqm * Real.sqrt (d s)) * Z s := by ring
      _ ≤ d s * Z s := mul_le_mul_of_nonneg_right hfin (hZ0 s)
  -- **Step D (Eq. 536).** `c · ∑ d s · Z s ≤ √S · G`.
  have hstepD : c * ∑ s, d s * Z s ≤ Real.sqrt (Fintype.card S) * G := by
    have hScard : (0:ℝ) < Real.sqrt (Fintype.card S) := by
      have : (0:ℝ) < (Fintype.card S : ℝ) := by
        exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty S›
      exact Real.sqrt_pos.mpr this
    have hrw : ∑ s, dinfDist M π μ s * (c * Z s) = c * ∑ s, d s * Z s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [hd]; ring
    rw [hrw] at hgrad
    rw [one_div, inv_mul_le_iff₀ hScard] at hgrad
    linarith [hgrad]
  -- **Assemble.**
  have hkey : sqm * (c * Real.sqrt (2 * τ * gap))
      ≤ Real.sqrt m * (Real.sqrt (Fintype.card S) * G) := by
    calc sqm * (c * Real.sqrt (2 * τ * gap))
        ≤ sqm * (c * (Real.sqrt m * ∑ s, Real.sqrt (d s) * |Z s|)) := by
          refine mul_le_mul_of_nonneg_left ?_ hsqm0
          exact mul_le_mul_of_nonneg_left hstepB hc0
      _ = Real.sqrt m * (c * (sqm * ∑ s, Real.sqrt (d s) * |Z s|)) := by ring
      _ ≤ Real.sqrt m * (c * ∑ s, d s * Z s) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg m)
          exact mul_le_mul_of_nonneg_left hstepC hc0
      _ ≤ Real.sqrt m * (Real.sqrt (Fintype.card S) * G) :=
          mul_le_mul_of_nonneg_left hstepD (Real.sqrt_nonneg m)
  -- `√(2τ·gap) = √(2τ)·√gap`.
  have hsplit : Real.sqrt (2 * τ * gap) = Real.sqrt (2 * τ) * Real.sqrt gap :=
    Real.sqrt_mul (by linarith) gap
  rw [hsplit] at hkey
  nlinarith [hkey]

end Lemma15

end Proofs
end PolicyGradient
