/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import PolicyGradient.Target
import PolicyGradient.Proofs.G1
import PolicyGradient.Proofs.G1b
import PolicyGradient.Proofs.Conv7

/-!
# Proofs/TRPO.lean — discharging the frozen TRPO goals

Schulman, Levine, Moritz, Jordan, Abbeel, *Trust Region Policy Optimization*,
ICML 2015, arXiv:1502.05477.

## Route

The paper's appendix proves Theorem 1 by an explicit **probabilistic coupling**
of the two trajectory distributions (Definition 1, Lemmas 2 and 3), which needs
a joint measure over action pairs that this repo has no machinery for. The
route taken here is the *same argument in occupancy-measure form*, which is
purely algebraic and reaches the identical constant:

* Lemma 1 (`perfDiffInf`) gives `η(π') − η(π) = ∑_s d^{π'}(s)·Ā(s)`, and the
  surrogate is by definition `L = η(π) + ∑_s d^{π}(s)·Ā(s)`, so
  `η(π') − L = ∑_s (d^{π'}(s) − d^{π}(s))·Ā(s)`.
* `|Ā(s)| ≤ 2αε` — the paper's Lemma 2, provable directly from
  `∑_a π(a|s)·A_π(s,a) = 0` and `‖π(·|s) − π'(·|s)‖₁ = 2·D_TV ≤ 2α`.
* `∑_s |d^{π'}(s) − d^{π}(s)| ≤ 2αγ/(1−γ)²` — the occupancy-difference bound,
  from `∑_s |visit^{π'}_t − visit^{π}_t| ≤ 2αt` by induction on `t` and
  `∑_t γ^t·t = γ/(1−γ)²`.

Multiplying gives exactly `4γεα²/(1−γ)²`, the paper's constant.

## Normalization check

The repo's `dinf` is `∑' t, γ^t · visit`, i.e. **unnormalized**: it sums over
states to `1/(1−γ)`, not `1`. The paper's `ρ_π` in eq. (3) is likewise
unnormalized (`ρ_π(s) = P(s₀=s) + γP(s₁=s) + γ²P(s₂=s) + …`), so the two agree
and the constant `4γε/(1−γ)²` transfers without adjustment. This was verified
before the constant was trusted; see the warning on `mismatchCoeff` in
`Target.lean` for why it needed checking.
-/

open Finset

namespace PolicyGradient
namespace Proofs

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-! ### Lemma 1 -/

/-- **TRPO Lemma 1** (`trpo_lemma1`). This is literally `Proofs.perfDiffInf`
read through `pdInf` and `advGapInf`, both of which are definitional
unfoldings, so the proof is the reference itself. -/
theorem trpo_lemma1_proof (M : FiniteMDP S A) (π π' : Policy S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s₀ : S) :
    Vinf M π' s₀ - Vinf M π s₀
      = ∑ s, dinf M π' s₀ s * ∑ a, (π' s) a * advInf M π s a :=
  perfDiffInf M π π' hr hγ₀ hγ₁ s₀

/-! ### `tvMax` basics -/

theorem tvAt_nonneg (π π' : Policy S A) (s : S) : 0 ≤ tvAt π π' s := by
  unfold tvAt
  positivity

theorem tvAt_le_tvMax (π π' : Policy S A) (s : S) : tvAt π π' s ≤ tvMax π π' :=
  le_ciSup (Finite.bddAbove_range _) s

theorem tvMax_nonneg (π π' : Policy S A) : 0 ≤ tvMax π π' :=
  le_trans (tvAt_nonneg π π' (Classical.arbitrary S)) (tvAt_le_tvMax π π' _)

/-- The `ℓ¹` distance between the two action distributions at `s` is twice the
total-variation distance, hence at most `2α`. -/
theorem l1_le_two_tvMax (π π' : Policy S A) (s : S) :
    ∑ a, |(π s) a - (π' s) a| ≤ 2 * tvMax π π' := by
  have h : tvAt π π' s ≤ tvMax π π' := tvAt_le_tvMax π π' s
  unfold tvAt at h
  linarith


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
          exact abs_add_le _ _
      _ = (∑ s, |∑ s', (visit M π' t s₀ s' - visit M π t s₀ s') * step M π' s' s|)
            + ∑ s, |∑ s', visit M π t s₀ s' * (step M π' s' s - step M π s' s)| :=
          Finset.sum_add_distrib
      _ ≤ 2 * tvMax π π' * t + 2 * tvMax π π' := add_le_add hA hB
      _ = 2 * tvMax π π' * (t + 1 : ℕ) := by push_cast; ring

/-- **The occupancy-difference bound.**

`∑_s |d^{π'}(s₀,s) − d^{π}(s₀,s)| ≤ 2α · γ/(1−γ)²`.

Summing `visit_l1_le` against `γ^t` and using `∑_t t·γ^t = γ/(1−γ)²`. -/
theorem dinf_l1_le (M : FiniteMDP S A) (π π' : Policy S A)
    (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1) (s₀ : S) :
    ∑ s, |dinf M π' s₀ s - dinf M π s₀ s|
      ≤ 2 * tvMax π π' * (M.γ / (1 - M.γ) ^ 2) := by
  have hnorm : ‖M.γ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hγ₀]; exact hγ₁
  have hsum : Summable (fun t : ℕ => (t : ℝ) * M.γ ^ t) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  have htsum : ∑' t : ℕ, (t : ℝ) * M.γ ^ t = M.γ / (1 - M.γ) ^ 2 :=
    tsum_coe_mul_geometric_of_norm_lt_one hnorm
  have hsumv : ∀ s : S,
      Summable (fun t : ℕ => M.γ ^ t * |visit M π' t s₀ s - visit M π t s₀ s|) := by
    intro s
    refine Summable.of_nonneg_of_le (fun t => by positivity) (fun t => ?_)
      ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right 2)
    have h1 : visit M π' t s₀ s ≤ 1 := by
      have hle : visit M π' t s₀ s ≤ ∑ s', visit M π' t s₀ s' :=
        Finset.single_le_sum (fun s' _ => visit_nonneg M π' t s₀ s') (mem_univ s)
      rw [visit_sum_eq_one M π' t s₀] at hle; exact hle
    have h2 : visit M π t s₀ s ≤ 1 := by
      have hle : visit M π t s₀ s ≤ ∑ s', visit M π t s₀ s' :=
        Finset.single_le_sum (fun s' _ => visit_nonneg M π t s₀ s') (mem_univ s)
      rw [visit_sum_eq_one M π t s₀] at hle; exact hle
    have habs : |visit M π' t s₀ s - visit M π t s₀ s| ≤ 2 := by
      rw [abs_le]
      constructor <;>
        [linarith [visit_nonneg M π' t s₀ s, h2]; linarith [visit_nonneg M π t s₀ s, h1]]
    exact mul_le_mul_of_nonneg_left habs (pow_nonneg hγ₀ t)
  have hptwise : ∀ s : S, |dinf M π' s₀ s - dinf M π s₀ s|
      ≤ ∑' t : ℕ, M.γ ^ t * |visit M π' t s₀ s - visit M π t s₀ s| := by
    intro s
    have habs : ∀ t : ℕ, ‖M.γ ^ t * visit M π' t s₀ s - M.γ ^ t * visit M π t s₀ s‖
        = M.γ ^ t * |visit M π' t s₀ s - visit M π t s₀ s| := by
      intro t
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
    have hdiff : dinf M π' s₀ s - dinf M π s₀ s
        = ∑' t : ℕ, (M.γ ^ t * visit M π' t s₀ s - M.γ ^ t * visit M π t s₀ s) := by
      unfold dinf
      exact (Summable.tsum_sub (summable_dvisit M π' hγ₀ hγ₁ s₀ s)
        (summable_dvisit M π hγ₀ hγ₁ s₀ s)).symm
    have hsA : Summable (fun t : ℕ =>
        ‖M.γ ^ t * visit M π' t s₀ s - M.γ ^ t * visit M π t s₀ s‖) := by
      simpa only [habs] using hsumv s
    have hkey := norm_tsum_le_tsum_norm hsA
    rw [Real.norm_eq_abs] at hkey
    rw [hdiff]
    exact le_trans hkey (le_of_eq (tsum_congr habs))
  have hswap : ∑ s, ∑' t : ℕ, M.γ ^ t * |visit M π' t s₀ s - visit M π t s₀ s|
      = ∑' t : ℕ, ∑ s, M.γ ^ t * |visit M π' t s₀ s - visit M π t s₀ s| :=
    (Summable.tsum_finsetSum (fun s _ => hsumv s)).symm
  refine le_trans (Finset.sum_le_sum fun s _ => hptwise s) ?_
  rw [hswap]
  have hterm : ∀ t : ℕ, ∑ s, M.γ ^ t * |visit M π' t s₀ s - visit M π t s₀ s|
      ≤ (2 * tvMax π π') * ((t : ℝ) * M.γ ^ t) := by
    intro t
    rw [← Finset.mul_sum]
    nlinarith [pow_nonneg hγ₀ t, visit_l1_le M π π' s₀ t]
  have hsum2 : Summable (fun t : ℕ => (2 * tvMax π π') * ((t : ℝ) * M.γ ^ t)) :=
    hsum.mul_left _
  have hsum1 : Summable (fun t : ℕ =>
      ∑ s, M.γ ^ t * |visit M π' t s₀ s - visit M π t s₀ s|) :=
    Summable.of_nonneg_of_le (fun t => Finset.sum_nonneg fun s _ => by positivity)
      hterm hsum2
  refine le_trans (Summable.tsum_le_tsum hterm hsum1 hsum2) (le_of_eq ?_)
  rw [hsum.tsum_mul_left (2 * tvMax π π'), htsum]

/-! ### The paper's Lemma 2 — the expected-advantage bound -/

/-- **TRPO Lemma 2** (appendix eq. (28)), in occupancy form rather than
coupling form:

> `Ā(s) ≤ 2α max_{s,a} |A_π(s,a)|`

Since `∑_a π(a|s)·A_π(s,a) = 0` (`advGapInf_self`), the `π'`-averaged advantage
equals `∑_a (π'(a|s) − π(a|s))·A_π(s,a)`, which is bounded by
`‖π'(·|s) − π(·|s)‖₁ · ε ≤ 2αε`. This is exactly the paper's `2α·max|A_π|`;
the coupling argument is a probabilistic rephrasing of the same `ℓ¹` estimate. -/
theorem abs_advGapInf_le (M : FiniteMDP S A) (π π' : Policy S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (ε : ℝ) (hε : ∀ s a, |advInf M π s a| ≤ ε) (s : S) :
    |advGapInf M π π' s| ≤ 2 * tvMax π π' * ε := by
  have hεnn : 0 ≤ ε := le_trans (abs_nonneg _) (hε s (Classical.arbitrary A))
  have hzero : advGapInf M π π s = 0 := advGapInf_self M π hr hγ₀ hγ₁ s
  have hrw : advGapInf M π π' s = ∑ a, ((π' s) a - (π s) a) * advInf M π s a := by
    have : advGapInf M π π' s - advGapInf M π π s
        = ∑ a, ((π' s) a - (π s) a) * advInf M π s a := by
      unfold advGapInf
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [← this, hzero, sub_zero]
  rw [hrw]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hb : ∀ a ∈ (univ : Finset A), |((π' s) a - (π s) a) * advInf M π s a|
      ≤ |(π s) a - (π' s) a| * ε := by
    intro a _
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hε s a) (abs_nonneg _)
  refine le_trans (Finset.sum_le_sum hb) ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (l1_le_two_tvMax π π' s) hεnn

/-! ### Theorem 1 -/

/-- **TRPO Theorem 1** (`trpo_theorem1`), the policy improvement bound:

> `η(π_new) ≥ L_{π_old}(π_new) − (4γε/(1−γ)²)·α²`

Assembled from the three pieces above:

* `trpo_lemma1_proof`  — `η(π') − η(π) = ∑_s d^{π'}(s)·Ā(s)`;
* the surrogate is by definition `η(π) + ∑_s d^{π}(s)·Ā(s)`, so the error is
  `∑_s (d^{π'}(s) − d^{π}(s))·Ā(s)`;
* `dinf_l1_le`         — `∑_s |d^{π'}(s) − d^{π}(s)| ≤ 2α·γ/(1−γ)²`;
* `abs_advGapInf_le`   — `|Ā(s)| ≤ 2αε`.

Their product is `(2αγ/(1−γ)²)·(2αε) = 4γεα²/(1−γ)²`, **exactly** the paper's
constant. No discrepancy: the repo's unnormalized `dinf` matches the paper's
unnormalized `ρ_π` from eq. (3). -/
theorem trpo_theorem1_proof (M : FiniteMDP S A) (π π' : Policy S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (ε : ℝ) (hε : ∀ s a, |advInf M π s a| ≤ ε) (s₀ : S) :
    trpoSurrogate M π π' s₀ - 4 * M.γ * ε / (1 - M.γ) ^ 2 * tvMax π π' ^ 2
      ≤ Vinf M π' s₀ := by
  have hεnn : 0 ≤ ε := le_trans (abs_nonneg _) (hε s₀ (Classical.arbitrary A))
  have hαnn : 0 ≤ tvMax π π' := tvMax_nonneg π π'
  have hpos : (0:ℝ) < (1 - M.γ) ^ 2 := by positivity
  -- the surrogate error
  have hL : trpoSurrogate M π π' s₀
      = Vinf M π s₀ + ∑ s, dinf M π s₀ s * advGapInf M π π' s := rfl
  have hη : Vinf M π' s₀
      = Vinf M π s₀ + ∑ s, dinf M π' s₀ s * advGapInf M π π' s := by
    have := trpo_lemma1_proof M π π' hr hγ₀ hγ₁ s₀
    have h2 : ∑ s, dinf M π' s₀ s * ∑ a, (π' s) a * advInf M π s a
        = ∑ s, dinf M π' s₀ s * advGapInf M π π' s := rfl
    rw [h2] at this
    linarith
  have hgap : trpoSurrogate M π π' s₀ - Vinf M π' s₀
      = ∑ s, (dinf M π s₀ s - dinf M π' s₀ s) * advGapInf M π π' s := by
    have hsplit : ∑ s, (dinf M π s₀ s - dinf M π' s₀ s) * advGapInf M π π' s
        = (∑ s, dinf M π s₀ s * advGapInf M π π' s)
          - ∑ s, dinf M π' s₀ s * advGapInf M π π' s := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit, hL, hη]
    ring
  -- bound the error
  have hbound : |trpoSurrogate M π π' s₀ - Vinf M π' s₀|
      ≤ (2 * tvMax π π' * (M.γ / (1 - M.γ) ^ 2)) * (2 * tvMax π π' * ε) := by
    rw [hgap]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hb : ∀ s ∈ (univ : Finset S),
        |(dinf M π s₀ s - dinf M π' s₀ s) * advGapInf M π π' s|
          ≤ |dinf M π' s₀ s - dinf M π s₀ s| * (2 * tvMax π π' * ε) := by
      intro s _
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left
        (abs_advGapInf_le M π π' hr hγ₀ hγ₁ ε hε s) (abs_nonneg _)
    refine le_trans (Finset.sum_le_sum hb) ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (dinf_l1_le M π π' hγ₀ hγ₁ s₀)
      (by positivity)
  -- unwind
  have hle : trpoSurrogate M π π' s₀ - Vinf M π' s₀
      ≤ (2 * tvMax π π' * (M.γ / (1 - M.γ) ^ 2)) * (2 * tvMax π π' * ε) :=
    le_trans (le_abs_self _) hbound
  have hconst : (2 * tvMax π π' * (M.γ / (1 - M.γ) ^ 2)) * (2 * tvMax π π' * ε)
      = 4 * M.γ * ε / (1 - M.γ) ^ 2 * tvMax π π' ^ 2 := by
    field_simp
    ring
  rw [hconst] at hle
  linarith

/-! ### The KL corollary -/

/-- `tvMax` is attained: `S` is a nonempty finite type, so the `ciSup` defining
it is a maximum. -/
theorem tvMax_eq_tvAt (π π' : Policy S A) : ∃ s : S, tvMax π π' = tvAt π π' s := by
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image (univ : Finset S) (tvAt π π')
    ⟨Classical.arbitrary S, mem_univ _⟩
  refine ⟨s, le_antisymm ?_ (tvAt_le_tvMax π π' s)⟩
  exact ciSup_le fun s' => hs s' (mem_univ s')

/-- **TRPO eq. (9)** (`trpo_kl_bound`), the KL form of the improvement bound.

The frozen `hkl : ∀ s, tvAt π π' s ^ 2 ≤ klMax` already carries the Pinsker step
(`D_TV(p‖q)² ≤ D_KL(p‖q)`) as a hypothesis, so what is left is to move the
per-state bound to the max: `tvMax` is a supremum over a nonempty *finite*
type, hence attained (`tvMax_eq_tvAt`), so `tvMax² ≤ klMax` follows and
`trpo_theorem1_proof` applies with `klMax` substituted for `α²`. -/
theorem trpo_kl_bound_proof (M : FiniteMDP S A) (π π' : Policy S A)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (ε : ℝ) (hε : ∀ s a, |advInf M π s a| ≤ ε)
    (klMax : ℝ) (hkl : ∀ s, tvAt π π' s ^ 2 ≤ klMax) (s₀ : S) :
    trpoSurrogate M π π' s₀ - 4 * M.γ * ε / (1 - M.γ) ^ 2 * klMax
      ≤ Vinf M π' s₀ := by
  have hεnn : 0 ≤ ε := le_trans (abs_nonneg _) (hε s₀ (Classical.arbitrary A))
  have hpos : (0:ℝ) < (1 - M.γ) ^ 2 := by positivity
  obtain ⟨s, hs⟩ := tvMax_eq_tvAt (A := A) π π'
  have hsq : tvMax π π' ^ 2 ≤ klMax := by rw [hs]; exact hkl s
  have hC : 0 ≤ 4 * M.γ * ε / (1 - M.γ) ^ 2 := by positivity
  have hmono : 4 * M.γ * ε / (1 - M.γ) ^ 2 * tvMax π π' ^ 2
      ≤ 4 * M.γ * ε / (1 - M.γ) ^ 2 * klMax :=
    mul_le_mul_of_nonneg_left hsq hC
  have := trpo_theorem1_proof M π π' hr hγ₀ hγ₁ ε hε s₀
  linarith

/-! ### Type-match controls

Each frozen goal's statement is re-stated here **verbatim** with its own binders
and checked to be inhabited by the corresponding proof term. If a proof had a
weaker or differently-shaped type, these would fail to elaborate — this is the
`rfl` negative control the frozen-statement discipline calls for. -/

section TypeMatch

example : ∀ (M : FiniteMDP S A) (π π' : Policy S A),
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 → ∀ (s₀ : S),
    Vinf M π' s₀ - Vinf M π s₀
      = ∑ s, dinf M π' s₀ s * ∑ a, (π' s) a * advInf M π s a :=
  fun M π π' hr hγ₀ hγ₁ s₀ => trpo_lemma1_proof M π π' hr hγ₀ hγ₁ s₀

example : ∀ (M : FiniteMDP S A) (π π' : Policy S A),
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (ε : ℝ), (∀ s a, |advInf M π s a| ≤ ε) → ∀ (s₀ : S),
    trpoSurrogate M π π' s₀ - 4 * M.γ * ε / (1 - M.γ) ^ 2 * tvMax π π' ^ 2
      ≤ Vinf M π' s₀ :=
  fun M π π' hr hγ₀ hγ₁ ε hε s₀ => trpo_theorem1_proof M π π' hr hγ₀ hγ₁ ε hε s₀

example : ∀ (M : FiniteMDP S A) (π π' : Policy S A),
    (∀ s a, |M.r s a| ≤ 1) → 0 ≤ M.γ → M.γ < 1 →
    ∀ (ε : ℝ), (∀ s a, |advInf M π s a| ≤ ε) →
    ∀ (klMax : ℝ), (∀ s, tvAt π π' s ^ 2 ≤ klMax) → ∀ (s₀ : S),
    trpoSurrogate M π π' s₀ - 4 * M.γ * ε / (1 - M.γ) ^ 2 * klMax
      ≤ Vinf M π' s₀ :=
  fun M π π' hr hγ₀ hγ₁ ε hε klMax hkl s₀ =>
    trpo_kl_bound_proof M π π' hr hγ₀ hγ₁ ε hε klMax hkl s₀

end TypeMatch

#print axioms trpo_lemma1_proof
#print axioms trpo_theorem1_proof
#print axioms trpo_kl_bound_proof
#print axioms abs_advGapInf_le
#print axioms dinf_l1_le
#print axioms visit_l1_le
#print axioms step_l1_le
#print axioms l1_le_two_tvMax
#print axioms tvMax_eq_tvAt
#print axioms tvMax_nonneg
#print axioms tvAt_le_tvMax
#print axioms tvAt_nonneg

end Proofs
end PolicyGradient
