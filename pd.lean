import PolicyGradient.Proofs.Ent5
open Finset
namespace PolicyGradient.Proofs
section P
variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable [Nonempty S] [Nonempty A]

-- Need: a selector b attaining the sup of |ζ(s,·)|, so that
--   Z s := |ζ(s, b s)|  satisfies BOTH  (∀ a, |ζ(s,a)| ≤ Z s)  and  soft_grad_lower.
noncomputable def zetaArgmax (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ)
    (w : S → A → ℝ) (s : S) : A :=
  (Finset.exists_max_image (univ : Finset A) (fun a => |zetaSoft M π τ w s a|)
    univ_nonempty).choose

theorem zetaArgmax_spec (M : FiniteMDP S A) (π : Policy S A) (τ : ℝ)
    (w : S → A → ℝ) (s : S) (a : A) :
    |zetaSoft M π τ w s a| ≤ |zetaSoft M π τ w s (zetaArgmax M π τ w s)| := by
  have h := (Finset.exists_max_image (univ : Finset A)
    (fun a => |zetaSoft M π τ w s a|) univ_nonempty).choose_spec
  exact h.2 a (mem_univ a)

/-- **Mei et al. (arXiv:2005.06392), Lemma 15 — the soft non-uniform
Łojasiewicz inequality, UNCONDITIONALLY.**

**VERBATIM:**

> **Lemma 15 (Non-uniform Łojasiewicz).** Suppose `μ(s) > 0` for all states
> `s ∈ S` and `π_θ(·|s) = softmax(θ(s,·))`. Then,
> ```
> ‖∂Ṽ^{π_θ}(μ)/∂θ‖₂ ≥ (√(2τ)/√S) · min_s √(μ(s)) · min_{s,a} π_θ(a|s)
>                        · ‖d^{π*_τ}_ρ/d^{π_θ}_μ‖_∞^{-1/2}
>                        · [Ṽ^{π*_τ}(ρ) − Ṽ^{π_θ}(ρ)]^{1/2}
> ```

This is `Ent4.soft_lojasiewicz_of_grad` with its `hgrad` hypothesis — Mei's
Eq. (536) — **discharged**, by `soft_grad_lower`. The gradient `G` is no longer
a free real bounded below by an assumption: it is the actual operator norm
`‖fderiv ℝ (fun t => Ṽ^{π_t}(μ)) θ‖`, and `Z s` is the actual attained
`‖ζ_θ(s)‖_∞` rather than an arbitrary upper bound. -/
theorem soft_lojasiewicz (M : FiniteMDP S A)
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (τ : ℝ) (hτ : 0 < τ)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (θ : E S A)
    (w : S → A → ℝ) (hw : ∀ s a, (F.toPolicy θ s) a = softmax (fun a' => w s a') a)
    (μ : Dist S) (hμ : ∀ s, 0 < μ s) (ρ : Dist S)
    (c : ℝ) (hc : ∀ s a, c ≤ (F.toPolicy θ s) a) (hc0 : 0 ≤ c)
    (sqm : ℝ) (hsqm : ∀ s, sqm ≤ Real.sqrt (μ s)) (hsqm0 : 0 ≤ sqm)
    (m : ℝ) (hm0 : 0 ≤ m)
    (hmle : ∀ s, dinfDist M (softOptimalPolicy M τ hτ hγ₀ hγ₁) ρ s
                  ≤ m * dinfDist M (F.toPolicy θ) μ s) :
    Real.sqrt (2 * τ)
        * (sqm * (c * Real.sqrt
            ((∑ s, ρ s * VsoftStarDisc M τ s)
              - ∑ s, ρ s * VsoftDisc M (F.toPolicy θ) τ s)))
      ≤ ‖fderiv ℝ (fun t => VsoftDist M (F.toPolicy t) τ μ) θ‖
          * (Real.sqrt (Fintype.card S) * Real.sqrt m) := by
  classical
  set π : Policy S A := F.toPolicy θ with hπ
  set b : S → A := fun s => zetaArgmax M π τ w s with hb
  set Z : S → ℝ := fun s => |zetaSoft M π τ w s (b s)| with hZdef
  refine soft_lojasiewicz_of_grad M τ hτ hr hγ₀ hγ₁ π w hw μ hμ ρ
    Z (fun s a => zetaArgmax_spec M π τ w s a) (fun s => abs_nonneg _)
    c hc hc0 sqm hsqm hsqm0 m hm0 hmle
    (‖fderiv ℝ (fun t => VsoftDist M (F.toPolicy t) τ μ) θ‖) ?_
  exact soft_grad_lower M F hF τ hτ.le hr hγ₀ hγ₁ θ w hw μ c hc hc0 b
end P
end PolicyGradient.Proofs
