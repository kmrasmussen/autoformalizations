/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import PolicyGradient.TRPO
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

end Proofs
end PolicyGradient
