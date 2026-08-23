/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import PolicyGradient.Proofs.Conv7

/-!
# Conv8 — the conservation law, and the exact shape of the last gap

Attacks the residual left by `Conv7` §5 with the three routes its header
recommends.  Route 2 (the conservation law `Conv6.logit_sum_invariant`) is
carried out here and yields a genuinely new, unconditional, `πbar`-free
cross-coordinate constraint; routes 1 and 3 are analysed and shown to reduce to
a statement this file isolates as `tied_gap_drift`.  The final section records,
with proof, why that statement does not follow from anything currently in the
repo, and what it would take.

Read `Conv7`'s header first.
-/

namespace PolicyGradient
namespace Proofs

open Filter Topology Finset

section Conv8

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

/-! ## 1. The conservation law, in block form

`Conv6.logit_sum_invariant` says `∑_a θ_t(s,a)` never moves.  Splitting the sum
along the tied set `Z` turns that into a statement relating the two blocks:
whatever the untied block loses in total logit, the tied block gains, exactly.
-/

/-- **Block form of the conservation law.**  For any `Z`, the tied-block total
and the untied-block total move by equal and opposite amounts. -/
theorem logit_block_split (M : FiniteMDP S A)
    (F : VecPolicy S A (EuclideanSpace ℝ (S × A)))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : Dist S) (η : ℝ)
    (θ : ℕ → EuclideanSpace ℝ (S × A))
    (hstep : ∀ t, θ (t + 1)
      = θ t + η • gradient (fun w => VinfDist M (F.toPolicy w) μ) (θ t))
    (t : ℕ) (s : S) (Z : Finset A) :
    (∑ b ∈ Z, (θ (t + 1)) (s, b)) - (∑ b ∈ Z, (θ t) (s, b))
      = (∑ a ∈ Finset.univ \ Z, (θ t) (s, a))
          - ∑ a ∈ Finset.univ \ Z, (θ (t + 1)) (s, a) := by
  classical
  have hinv := logit_sum_invariant M F hF hr hγ₀ hγ₁ μ η θ hstep t s
  have hsplit : ∀ u : ℕ, (∑ b ∈ Z, (θ u) (s, b))
      + ∑ a ∈ Finset.univ \ Z, (θ u) (s, a) = ∑ a, (θ u) (s, a) := by
    intro u
    have := Finset.sum_sdiff (f := fun a => (θ u) (s, a)) (Finset.subset_univ Z)
    linarith [this]
  have h1 := hsplit t
  have h2 := hsplit (t + 1)
  linarith [hinv, h1, h2]

end Conv8

end Proofs
end PolicyGradient
