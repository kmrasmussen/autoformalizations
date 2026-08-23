
/-! ## 4. Assembly: `hclosed` from a single positivity

Everything above composes.  The remaining hypothesis is isolated as
`AstarInLimitSupport` and is discussed in the module docstring. -/

/-- **The remaining hypothesis, named.**

Some subsequential limit policy `π̄` of the ascent trajectory keeps the optimal
action in its support at every state that it reaches from `μ`, i.e. `a*` is not
asymptotically extinguished where it matters.

Two conjuncts, both strictly positivity statements about `π̄` alone:

* `0 < dinf M πbar μ s` — `s` is reached from `μ` under `π̄`.  This is *not*
  removable: `Proofs.greedy_limit_points_frozen_is_false` refutes the `∀ s` form
  of the greedy condition, because the gradient coordinate at an unreachable
  state is identically `0` and constrains nothing.
* `0 < (πbar s) (astar s)` — `a*(s)` survives in the limit.

Compare `AKM51b.LimitAdvNonpos`, which demands `A^{π̄}(s,a) ≤ 0` for **all**
`s, a`; and `AKM51b.limitAdvNonpos_of_offsupport`, whose residue is the
off-support half `π̄(a|s) = 0 → A^{π̄}(s,a) ≤ 0`.  `AstarInLimitSupport` is
`|S|` strict inequalities about one designated action, with no statement about
the suboptimal actions and no rate. -/
abbrev AstarInLimitSupport (M : FiniteMDP S A) (F : VecPolicy S A (E S A))
    (μ : S) (θ : ℕ → E S A) (astar : S → A) : Prop :=
  ∃ πbar : Policy S A,
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k s a => (F.toPolicy (θ (φ k)) s) a) atTop
        (nhds (fun s a => (πbar s) a))) ∧
    (∀ s, 0 < dinf M πbar μ s) ∧
    (∀ s, 0 < (πbar s) (astar s))

/-- **`hclosed` — discharged, from `AstarInLimitSupport`.**

The deliverable.  Chain:

1. `AstarInLimitSupport` supplies `π̄` and a subsequence `φ` with
   `π_{θ(φ k)} → π̄`.
2. `greedy_limit_points_proof`, applied along the subsequence, gives
   `A^{π̄}(s, a*(s)) = 0` at every `s` — the occupancy conjunct discharges its
   `0 < dinf` side condition and the support conjunct its `0 < π̄(a|s)` one.
3. `vinf_eq_vstar_of_adv_astar_zero` (§3) upgrades that to `V^{π̄}(μ) = V*(μ)`.
   This is the step that makes the single-action hypothesis enough.
4. `tendsto_Vinf_of_tendsto_policy` sends the subsequence's values to
   `V^{π̄}(μ)`, and a subsequence of a convergent sequence has the same limit,
   so `L = V^{π̄}(μ) = V*(μ)`.

Note the subsequence in step 2: `greedy_limit_points_proof` is stated for the
full trajectory `θ`, so it is applied to the reindexed parameters `θ ∘ φ`, whose
own recursion `hstep` does *not* hold.  That is why the proof re-derives the
vanishing product directly from `tendsto_norm_grad_zero` on the full trajectory
and then composes with `hφ.tendsto_atTop`, rather than calling
`greedy_limit_points_proof` on `θ ∘ φ`. -/
theorem hclosed_of_astarInLimitSupport
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : S) (θ : ℕ → E S A) (htraj : AscentTraj M F μ θ) (hasc : VecAscent M F μ)
    (πstar : Policy S A) (hstar : ∀ s, Vinf M πstar s = Vstar M s)
    (astar : S → A) (hastar : ∀ s, 0 < (πstar s) (astar s))
    (hsupp : AstarInLimitSupport M F μ θ astar)
    (L : ℝ) (hL : Tendsto (fun t => Vinf M (F.toPolicy (θ t)) μ) atTop (nhds L)) :
    Vstar M μ ≤ L := by
  obtain ⟨πbar, ⟨φ, hφ, hlim⟩, hd, hπ⟩ := hsupp
  -- the gradient norm vanishes along the FULL trajectory
  have hgrad : Tendsto (fun t => ‖gradient (fun w => Vinf M (F.toPolicy w) μ) (θ t)‖)
      atTop (nhds 0) :=
    tendsto_norm_grad_zero (M := M) F hr hγ₀ hγ₁ μ θ htraj hasc
  -- hence along the subsequence
  have hgrad' : Tendsto
      (fun k => ‖gradient (fun w => Vinf M (F.toPolicy w) μ) (θ (φ k))‖)
      atTop (nhds 0) := hgrad.comp hφ.tendsto_atTop
  -- each gradient coordinate IS the product `d · π · A`, so it tends to zero
  have hprod : ∀ x b, Tendsto
      (fun k => dinf M (F.toPolicy (θ (φ k))) μ x
        * ((F.toPolicy (θ (φ k)) x) b * advInf M (F.toPolicy (θ (φ k))) x b))
      atTop (nhds 0) := by
    intro x b
    refine squeeze_zero_norm (fun k => ?_) hgrad'
    rw [Real.norm_eq_abs]
    exact abs_dinf_pi_adv_le_norm_grad M F hF hr hγ₀ hγ₁ μ (θ (φ k)) x b
  -- the occupancy converges along `hlim`
  have hdlim : ∀ x, Tendsto (fun k => dinf M (F.toPolicy (θ (φ k))) μ x)
      atTop (nhds (dinf M πbar μ x)) :=
    fun x => tendsto_dinf_of_tendsto_policy M hγ₀ hγ₁
      (fun k => F.toPolicy (θ (φ k))) πbar hlim μ x
  -- step 2: the advantage vanishes at `a*` at EVERY state
  have hadv : ∀ s, advInf M πbar s (astar s) := fun s =>
    greedy_limit_points_reachable M hr hγ₀ hγ₁
      (fun k => F.toPolicy (θ (φ k))) πbar hlim
      (fun k x => dinf M (F.toPolicy (θ (φ k))) μ x) (fun x => dinf M πbar μ x)
      hdlim hprod s (astar s) (hd s) (hπ s)
  -- step 3: the upgrade lemma
  have hopt : Vinf M πbar μ = Vstar M μ :=
    vinf_eq_vstar_of_adv_astar_zero (M := M) hr hγ₀ hγ₁ πstar hstar astar hastar
      πbar hadv μ
  -- step 4: identify `L`
  have hsub : Tendsto (fun k => Vinf M (F.toPolicy (θ (φ k))) μ) atTop
      (nhds (Vinf M πbar μ)) :=
    tendsto_Vinf_of_tendsto_policy M hr hγ₀ hγ₁
      (fun k => F.toPolicy (θ (φ k))) πbar hlim μ
  have hsub' : Tendsto (fun k => Vinf M (F.toPolicy (θ (φ k))) μ) atTop (nhds L) :=
    hL.comp hφ.tendsto_atTop
  have hLeq : L = Vinf M πbar μ := tendsto_nhds_unique hsub' hsub
  rw [hLeq, hopt]

/-- **`Goal.softmax_ascent_converges`'s conclusion, from `AstarInLimitSupport`.**

`AKM51.tendsto_vstar_of_limit_optimal` fed with the `hclosed` just proved. -/
theorem tendsto_vstar_of_astarInLimitSupport
    (F : VecPolicy S A (E S A))
    (hF : ∀ θ s a, (F.toPolicy θ s) a = softmax (fun a' => θ (s, a')) a)
    (hr : ∀ s a, |M.r s a| ≤ 1) (hγ₀ : 0 ≤ M.γ) (hγ₁ : M.γ < 1)
    (μ : S) (θ : ℕ → E S A) (htraj : AscentTraj M F μ θ) (hasc : VecAscent M F μ)
    (πstar : Policy S A) (hstar : ∀ s, Vinf M πstar s = Vstar M s)
    (astar : S → A) (hastar : ∀ s, 0 < (πstar s) (astar s))
    (hsupp : AstarInLimitSupport M F μ θ astar) :
    Tendsto (fun t => Vinf M (F.toPolicy (θ t)) μ) atTop (nhds (Vstar M μ)) :=
  tendsto_vstar_of_limit_optimal (M := M) F hr hγ₀ hγ₁ μ θ htraj hasc
    (fun L hL => hclosed_of_astarInLimitSupport (M := M) F hF hr hγ₀ hγ₁ μ θ htraj
      hasc πstar hstar astar hastar hsupp L hL)
