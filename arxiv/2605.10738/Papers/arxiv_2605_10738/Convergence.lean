module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Studt, Georg Schildbach, "Decentralized
   Contingency MPC based on Safe Sets for Nonlinear Multi-agent Collision Avoidance",
   arXiv:2605.10738, https://arxiv.org/abs/2605.10738. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10738.MainTheorems

/-!
# Lyapunov-Type Decrease and Equilibrium Convergence

Asymptotic decrease and equilibrium convergence guarantees for decentralized contingency MPC with
Freeze-or-Shift (`FoS`) local safe sets under standard Lean axioms:

1. **Lyapunov-type decrease and tracking-error convergence**: `lyap_cost_step_le`,
   `lyap_cost_nonneg`, `lyap_cost_antitone`, `lyap_cost_convergent`, `stageCost_partial_sum_le`,
   `stageCost_summable`, `tendsto_stageCost_zero`, `tendsto_error_norm_zero`,
   `tendsto_stateError_zero`, `tendsto_inputError_zero`, and the bundled `lyap_decrease` package.
2. **Fixed-equilibrium convergence and closed-loop specializations**:
   `fixed_equilibrium_convergence`, `lyap_decrease_of_closedLoopExec`, and
   `fixed_equilibrium_convergence_of_closedLoopExec`.

## Main declarations

- `Papers.arxiv_2605_10738.lyap_cost_step_le`,
  `Papers.arxiv_2605_10738.lyap_cost_antitone`,
  `Papers.arxiv_2605_10738.lyap_cost_convergent`,
  `Papers.arxiv_2605_10738.stageCost_summable`.
- `Papers.arxiv_2605_10738.tendsto_error_norm_zero`,
  `Papers.arxiv_2605_10738.tendsto_stateError_zero`,
  `Papers.arxiv_2605_10738.tendsto_inputError_zero`.
- `Papers.arxiv_2605_10738.lyap_decrease`,
  `Papers.arxiv_2605_10738.lyap_decrease_of_closedLoopExec`.
- `Papers.arxiv_2605_10738.fixed_equilibrium_convergence`,
  `Papers.arxiv_2605_10738.fixed_equilibrium_convergence_of_closedLoopExec`.

## Source correspondence

`autosam.tex`:
- Section 6 and Appendix E (`\label{prop:lyap_decrease}`, lines 1111--1146 and 1933--2009):
  `lyap_cost_step_le`, `lyap_cost_nonneg`, `lyap_cost_antitone`, `lyap_cost_convergent`,
  `stageCost_partial_sum_le`, `stageCost_summable`, `tendsto_stageCost_zero`,
  `tendsto_error_norm_zero`, `tendsto_stateError_zero`, `tendsto_inputError_zero`,
  `lyap_decrease`, `lyap_decrease_of_closedLoopExec`.
- Section 6 and Appendix F (`\label{cor:fixed_ss_convergence}`, lines 1152--1155 and 2011--2038):
  `fixed_equilibrium_convergence`, `fixed_equilibrium_convergence_of_closedLoopExec`.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_2605_10738

/-! ## 1. Lyapunov-Type Decrease and Error Convergence -/

section LyapunovDecrease

variable {np : ℕ} {A : AgentCfg np}
  {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
  {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
  {x : ℕ → EuclideanSpace ℝ (Fin A.stateDim)}
  {u : ℕ → EuclideanSpace ℝ (Fin A.inputDim)}
  {S : ℕ → SafeBall np} {Jhat : ℕ → ℝ} {plans : ℕ → MpcPlan A}

/-- One-step contingency-cost decrease inequality induced by the shifted-tail Lyapunov bound
constraint and update law. -/
theorem lyap_cost_step_le
    (hFeas : ∀ t : ℕ, IsFeasiblePlan A X U (x t) (S t) (Jhat t) (plans t))
    (hJhat : ∀ t : ℕ, Jhat (t + 1) = lyapBoundUpdate A (x t) (plans t).cont (u t))
    (t : ℕ) :
    (plans (t + 1)).cont.cost A ≤ (plans t).cont.cost A -
      A.contStageCost (x t - (plans t).cont.xBar) (u t - (plans t).cont.uBar) := by
  have hle := (hFeas (t + 1)).2.2.2
  rwa [hJhat t, lyapBoundUpdate_def] at hle

/-- Nonnegativity of the contingency cost sequence under `HasRegularityAndCoercivity`. -/
theorem lyap_cost_nonneg (hReg : HasRegularityAndCoercivity A X U) (plans : ℕ → MpcPlan A)
    (t : ℕ) : 0 ≤ (plans t).cont.cost A :=
  ContPlan.cost_nonneg_of_hasRegularityAndCoercivity hReg (plans t).cont

/-- Monotone nonincreasingness (`Antitone`) of the contingency cost sequence along any sequence of
feasible plans updating `Jhat` via `lyapBoundUpdate` under `HasRegularityAndCoercivity`. -/
theorem lyap_cost_antitone
    (hFeas : ∀ t : ℕ, IsFeasiblePlan A X U (x t) (S t) (Jhat t) (plans t))
    (hJhat : ∀ t : ℕ, Jhat (t + 1) = lyapBoundUpdate A (x t) (plans t).cont (u t))
    (hReg : HasRegularityAndCoercivity A X U) :
    Antitone (fun t : ℕ ↦ (plans t).cont.cost A) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  have hstep := lyap_cost_step_le hFeas hJhat t
  have hnonneg : 0 ≤ A.contStageCost (x t - (plans t).cont.xBar) (u t - (plans t).cont.uBar) :=
    hReg.2.1.2 _ _
  linarith

/-- Convergence of the contingency cost sequence to a nonnegative limit. -/
theorem lyap_cost_convergent
    (hFeas : ∀ t : ℕ, IsFeasiblePlan A X U (x t) (S t) (Jhat t) (plans t))
    (hJhat : ∀ t : ℕ, Jhat (t + 1) = lyapBoundUpdate A (x t) (plans t).cont (u t))
    (hReg : HasRegularityAndCoercivity A X U) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun t : ℕ ↦ (plans t).cont.cost A) atTop (𝓝 L) := by
  let Jc : ℕ → ℝ := fun t ↦ (plans t).cont.cost A
  have hAnti := lyap_cost_antitone hFeas hJhat hReg
  have hBdd : BddBelow (Set.range Jc) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact lyap_cost_nonneg hReg plans t
  refine ⟨⨅ t : ℕ, Jc t, ?_, tendsto_atTop_ciInf hAnti hBdd⟩
  exact le_ciInf (fun t ↦ lyap_cost_nonneg hReg plans t)

/-- Telescoping partial-sum bound for the contingency stage cost in equilibrium-tracking
coordinates. -/
theorem stageCost_partial_sum_le
    (hFeas : ∀ t : ℕ, IsFeasiblePlan A X U (x t) (S t) (Jhat t) (plans t))
    (hJhat : ∀ t : ℕ, Jhat (t + 1) = lyapBoundUpdate A (x t) (plans t).cont (u t))
    (T : ℕ) :
    ∑ t ∈ Finset.range T,
        A.contStageCost (x t - (plans t).cont.xBar) (u t - (plans t).cont.uBar) ≤
      (plans 0).cont.cost A - (plans T).cont.cost A := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have hstep := lyap_cost_step_le hFeas hJhat T
    linarith

/-- Summability of the contingency stage cost along the closed-loop trajectory. -/
theorem stageCost_summable
    (hFeas : ∀ t : ℕ, IsFeasiblePlan A X U (x t) (S t) (Jhat t) (plans t))
    (hJhat : ∀ t : ℕ, Jhat (t + 1) = lyapBoundUpdate A (x t) (plans t).cont (u t))
    (hReg : HasRegularityAndCoercivity A X U) :
    Summable (fun t : ℕ ↦
      A.contStageCost (x t - (plans t).cont.xBar) (u t - (plans t).cont.uBar)) := by
  refine summable_of_sum_range_le (c := (plans 0).cont.cost A) (fun _ ↦ hReg.2.1.2 _ _) fun T ↦ ?_
  have hsum := stageCost_partial_sum_le hFeas hJhat T
  have hnonneg := lyap_cost_nonneg hReg plans T
  linarith

/-- Convergence of the contingency stage cost in equilibrium-tracking coordinates to `0`. -/
theorem tendsto_stageCost_zero
    (hFeas : ∀ t : ℕ, IsFeasiblePlan A X U (x t) (S t) (Jhat t) (plans t))
    (hJhat : ∀ t : ℕ, Jhat (t + 1) = lyapBoundUpdate A (x t) (plans t).cont (u t))
    (hReg : HasRegularityAndCoercivity A X U) :
    Tendsto (fun t : ℕ ↦
      A.contStageCost (x t - (plans t).cont.xBar) (u t - (plans t).cont.uBar)) atTop (𝓝 0) :=
  (stageCost_summable hFeas hJhat hReg).tendsto_atTop_zero

/-- Asymptotic convergence to zero of the joint equilibrium-tracking error norm
`‖WithLp.toLp 2 (x t - (plans t).cont.xBar, u t - (plans t).cont.uBar)‖`. -/
theorem tendsto_error_norm_zero
    (hFeas : ∀ t : ℕ, IsFeasiblePlan A X U (x t) (S t) (Jhat t) (plans t))
    (hx_step : ∀ t : ℕ, x (t + 1) = A.dynamics (x t) (u t))
    (hu : ∀ t : ℕ, u t = (plans t).cont.uCont ⟨0, (hFeas t).1⟩)
    (hJhat : ∀ t : ℕ, Jhat (t + 1) = lyapBoundUpdate A (x t) (plans t).cont (u t))
    (hReg : HasRegularityAndCoercivity A X U) :
    Tendsto (fun t : ℕ ↦
      ‖WithLp.toLp 2 (x t - (plans t).cont.xBar, u t - (plans t).cont.uBar)‖) atTop (𝓝 0) := by
  obtain ⟨αlLo, _, hLo, _, hbound⟩ := hReg.2.2.2.2.1
  have htend := tendsto_stageCost_zero hFeas hJhat hReg
  have hx_mem : ∀ t : ℕ, 1 ≤ t → x t ∈ X := by
    intro t ht
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ht)
    have hps := hFeas s
    have hNc := hps.1
    have hu0 : u s = (plans s).cont.uCont ⟨0, hNc⟩ := hu s
    have hx0 : (plans s).cont.xCont (⟨0, hNc⟩ : Fin A.contHorizon).castSucc = x s := hps.2.2.1.1
    have hdyn := hps.2.2.1.2.1 ⟨0, hNc⟩
    have hmem := (hps.2.2.1.2.2.1 ⟨0, hNc⟩).1
    rw [hx_step s, hu0, ← hx0, ← hdyn]
    exact hmem
  have hu_mem : ∀ t : ℕ, u t ∈ U := by
    intro t
    rw [hu t]
    exact ((hFeas t).2.2.1.2.2.1 ⟨0, (hFeas t).1⟩).2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (αlLo ε) (hLo.isClassK.pos hε)
  refine ⟨max N 1, fun t ht ↦ ?_⟩
  have htN : N ≤ t := le_trans (le_max_left N 1) ht
  have ht1 : 1 ≤ t := le_trans (le_max_right N 1) ht
  have hpt := hFeas t
  have hlow := (hbound (x t) (subset_closure (hx_mem t ht1)) (u t) (subset_closure (hu_mem t))
    (plans t).cont.xBar (subset_closure hpt.2.2.1.2.2.2.2.2.1.1)
    (plans t).cont.uBar (subset_closure hpt.2.2.1.2.2.2.2.2.1.2.1)).1
  have hstage_lt : A.contStageCost (x t - (plans t).cont.xBar) (u t - (plans t).cont.uBar) <
      αlLo ε := by
    have hdist := hN t htN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hReg.2.1.2 _ _)] at hdist
    exact hdist
  have hlt : ‖WithLp.toLp 2 (x t - (plans t).cont.xBar, u t - (plans t).cont.uBar)‖ < ε :=
    hLo.isClassK.lt_of_apply_lt (norm_nonneg _) hε.le (lt_of_le_of_lt hlow hstage_lt)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact hlt

private lemma norm_fst_le_prod {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (a : E) (b : F) : ‖a‖ ≤ ‖WithLp.toLp 2 (a, b)‖ := by
  have hsq : ‖WithLp.toLp 2 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    simpa only [WithLp.toLp_fst, WithLp.toLp_snd] using
      WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (a, b))
  have hle : ‖a‖ ^ 2 ≤ ‖WithLp.toLp 2 (a, b)‖ ^ 2 := by
    rw [hsq]; exact le_add_of_nonneg_right (sq_nonneg _)
  nlinarith [norm_nonneg a, norm_nonneg (WithLp.toLp 2 (a, b))]

private lemma norm_snd_le_prod {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (a : E) (b : F) : ‖b‖ ≤ ‖WithLp.toLp 2 (a, b)‖ := by
  have hsq : ‖WithLp.toLp 2 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    simpa only [WithLp.toLp_fst, WithLp.toLp_snd] using
      WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (a, b))
  have hle : ‖b‖ ^ 2 ≤ ‖WithLp.toLp 2 (a, b)‖ ^ 2 := by
    rw [hsq]; exact le_add_of_nonneg_left (sq_nonneg _)
  nlinarith [norm_nonneg b, norm_nonneg (WithLp.toLp 2 (a, b))]

/-- Asymptotic convergence to zero of the state tracking error norm
`‖x t - (plans t).cont.xBar‖`. -/
theorem tendsto_stateError_zero
    (hFeas : ∀ t : ℕ, IsFeasiblePlan A X U (x t) (S t) (Jhat t) (plans t))
    (hx_step : ∀ t : ℕ, x (t + 1) = A.dynamics (x t) (u t))
    (hu : ∀ t : ℕ, u t = (plans t).cont.uCont ⟨0, (hFeas t).1⟩)
    (hJhat : ∀ t : ℕ, Jhat (t + 1) = lyapBoundUpdate A (x t) (plans t).cont (u t))
    (hReg : HasRegularityAndCoercivity A X U) :
    Tendsto (fun t : ℕ ↦ ‖x t - (plans t).cont.xBar‖) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_error_norm_zero hFeas hx_step hu hJhat hReg)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_fst_le_prod _ _)

/-- Asymptotic convergence to zero of the input tracking error norm
`‖u t - (plans t).cont.uBar‖`. -/
theorem tendsto_inputError_zero
    (hFeas : ∀ t : ℕ, IsFeasiblePlan A X U (x t) (S t) (Jhat t) (plans t))
    (hx_step : ∀ t : ℕ, x (t + 1) = A.dynamics (x t) (u t))
    (hu : ∀ t : ℕ, u t = (plans t).cont.uCont ⟨0, (hFeas t).1⟩)
    (hJhat : ∀ t : ℕ, Jhat (t + 1) = lyapBoundUpdate A (x t) (plans t).cont (u t))
    (hReg : HasRegularityAndCoercivity A X U) :
    Tendsto (fun t : ℕ ↦ ‖u t - (plans t).cont.uBar‖) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_error_norm_zero hFeas hx_step hu hJhat hReg)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_snd_le_prod _ _)

/-- Full Lyapunov-type decrease package: monotone decrease and convergence of the contingency
cost sequence, summability and zero convergence of the contingency stage cost, and convergence of
the equilibrium-tracking error norms to zero. -/
theorem lyap_decrease
    (hFeas : ∀ t : ℕ, IsFeasiblePlan A X U (x t) (S t) (Jhat t) (plans t))
    (hx_step : ∀ t : ℕ, x (t + 1) = A.dynamics (x t) (u t))
    (hu : ∀ t : ℕ, u t = (plans t).cont.uCont ⟨0, (hFeas t).1⟩)
    (hJhat : ∀ t : ℕ, Jhat (t + 1) = lyapBoundUpdate A (x t) (plans t).cont (u t))
    (hReg : HasRegularityAndCoercivity A X U) :
    (∀ t : ℕ, (plans (t + 1)).cont.cost A ≤ (plans t).cont.cost A -
      A.contStageCost (x t - (plans t).cont.xBar) (u t - (plans t).cont.uBar)) ∧
    Antitone (fun t : ℕ ↦ (plans t).cont.cost A) ∧
    (∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun t : ℕ ↦ (plans t).cont.cost A) atTop (𝓝 L)) ∧
    Summable (fun t : ℕ ↦
      A.contStageCost (x t - (plans t).cont.xBar) (u t - (plans t).cont.uBar)) ∧
    Tendsto (fun t : ℕ ↦
      A.contStageCost (x t - (plans t).cont.xBar) (u t - (plans t).cont.uBar)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℕ ↦
      ‖WithLp.toLp 2 (x t - (plans t).cont.xBar, u t - (plans t).cont.uBar)‖) atTop (𝓝 0) ∧
    Tendsto (fun t : ℕ ↦ ‖x t - (plans t).cont.xBar‖) atTop (𝓝 0) ∧
    Tendsto (fun t : ℕ ↦ ‖u t - (plans t).cont.uBar‖) atTop (𝓝 0) :=
  ⟨lyap_cost_step_le hFeas hJhat,
   lyap_cost_antitone hFeas hJhat hReg,
   lyap_cost_convergent hFeas hJhat hReg,
   stageCost_summable hFeas hJhat hReg,
   tendsto_stageCost_zero hFeas hJhat hReg,
   tendsto_error_norm_zero hFeas hx_step hu hJhat hReg,
   tendsto_stateError_zero hFeas hx_step hu hJhat hReg,
   tendsto_inputError_zero hFeas hx_step hu hJhat hReg⟩

end LyapunovDecrease

/-! ## 2. Convergence to a Fixed Contingency Equilibrium -/

section FixedEquilibriumConvergence

/-- If the selected terminal contingency equilibrium pair remains constant from some time `tBar`
onward, then the closed-loop state and input trajectories converge to that equilibrium pair. -/
theorem fixed_equilibrium_convergence {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x : ℕ → EuclideanSpace ℝ (Fin A.stateDim)}
    {u : ℕ → EuclideanSpace ℝ (Fin A.inputDim)}
    {S : ℕ → SafeBall np} {Jhat : ℕ → ℝ} {plans : ℕ → MpcPlan A}
    {xStar : EuclideanSpace ℝ (Fin A.stateDim)}
    {uStar : EuclideanSpace ℝ (Fin A.inputDim)}
    (hFeas : ∀ t : ℕ, IsFeasiblePlan A X U (x t) (S t) (Jhat t) (plans t))
    (hx_step : ∀ t : ℕ, x (t + 1) = A.dynamics (x t) (u t))
    (hu : ∀ t : ℕ, u t = (plans t).cont.uCont ⟨0, (hFeas t).1⟩)
    (hJhat : ∀ t : ℕ, Jhat (t + 1) = lyapBoundUpdate A (x t) (plans t).cont (u t))
    (hReg : HasRegularityAndCoercivity A X U)
    (hfixed : ∃ tBar : ℕ, ∀ t ≥ tBar, (plans t).cont.xBar = xStar ∧ (plans t).cont.uBar = uStar) :
    Tendsto x atTop (𝓝 xStar) ∧ Tendsto u atTop (𝓝 uStar) := by
  obtain ⟨tBar, htBar⟩ := hfixed
  have hxNorm := tendsto_stateError_zero hFeas hx_step hu hJhat hReg
  have huNorm := tendsto_inputError_zero hFeas hx_step hu hJhat hReg
  have hxLim : Tendsto (fun t : ℕ ↦ ‖x t - xStar‖) atTop (𝓝 0) := by
    refine hxNorm.congr' ?_
    filter_upwards [eventually_ge_atTop tBar] with t ht
    rw [(htBar t ht).1]
  have huLim : Tendsto (fun t : ℕ ↦ ‖u t - uStar‖) atTop (𝓝 0) := by
    refine huNorm.congr' ?_
    filter_upwards [eventually_ge_atTop tBar] with t ht
    rw [(htBar t ht).2]
  exact ⟨tendsto_iff_norm_sub_tendsto_zero.mpr hxLim,
    tendsto_iff_norm_sub_tendsto_zero.mpr huLim⟩

section ClosedLoopSpecializations

variable {ι : Type*} {np : ℕ} {I : Finset ι} {agents : ι → AgentCfg np}
  {X : ∀ i, Set (EuclideanSpace ℝ (Fin (agents i).stateDim))}
  {U : ∀ i, Set (EuclideanSpace ℝ (Fin (agents i).inputDim))}
  {x0 : ∀ i, EuclideanSpace ℝ (Fin (agents i).stateDim)}
  {S0 : ι → SafeBall np} {Jhat0 : ι → ℝ}
  {x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (agents i).stateDim)}
  {u : ℕ → ∀ i, EuclideanSpace ℝ (Fin (agents i).inputDim)}
  {S : ℕ → ι → SafeBall np} {Jhat : ℕ → ι → ℝ}
  {plans : ℕ → ∀ i, MpcPlan (agents i)}

/-- Lyapunov-type decrease package derived directly for any active agent `i ∈ I` along an
`IsClosedLoopExec` under initial feasibility, nonnegative body radii, nominal completion, and
`HasRegularityAndCoercivity`. -/
theorem lyap_decrease_of_closedLoopExec
    (hexec : IsClosedLoopExec I agents X U x0 S0 Jhat0 x u S Jhat plans)
    (hinit : IsInitiallyFeasible I agents X U x0 S0 Jhat0)
    (hr : ∀ i ∈ I, 0 ≤ (agents i).bodyRadius)
    (hNom : ∀ i ∈ I, HasNominalCompletion (agents i) (X i) (U i))
    (hReg : ∀ i ∈ I, HasRegularityAndCoercivity (agents i) (X i) (U i))
    {i : ι} (hi : i ∈ I) :
    let A := agents i
    (∀ t : ℕ, (plans (t + 1) i).cont.cost A ≤ (plans t i).cont.cost A -
      A.contStageCost (x t i - (plans t i).cont.xBar) (u t i - (plans t i).cont.uBar)) ∧
    Antitone (fun t : ℕ ↦ (plans t i).cont.cost A) ∧
    (∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun t : ℕ ↦ (plans t i).cont.cost A) atTop (𝓝 L)) ∧
    Summable (fun t : ℕ ↦
      A.contStageCost (x t i - (plans t i).cont.xBar) (u t i - (plans t i).cont.uBar)) ∧
    Tendsto (fun t : ℕ ↦
      A.contStageCost (x t i - (plans t i).cont.xBar) (u t i - (plans t i).cont.uBar))
      atTop (𝓝 0) ∧
    Tendsto (fun t : ℕ ↦
      ‖WithLp.toLp 2 (x t i - (plans t i).cont.xBar, u t i - (plans t i).cont.uBar)‖)
      atTop (𝓝 0) ∧
    Tendsto (fun t : ℕ ↦ ‖x t i - (plans t i).cont.xBar‖) atTop (𝓝 0) ∧
    Tendsto (fun t : ℕ ↦ ‖u t i - (plans t i).cont.uBar‖) atTop (𝓝 0) := by
  have hrec := recursive_feasibility_of_reg hexec hinit hr hNom hReg
  have hFeas : ∀ t : ℕ,
      IsFeasiblePlan (agents i) (X i) (U i) (x t i) (S t i) (Jhat t i) (plans t i) :=
    fun t ↦ (hrec.2 t i hi).2.1
  have hu : ∀ t : ℕ, u t i = (plans t i).cont.uCont ⟨0, (hFeas t).1⟩ := fun t ↦ by
    rw [(hexec.2 t i hi).2.1, dite_eq_left (hFeas t).1]
  exact lyap_decrease hFeas (fun t ↦ (hrec.2 t i hi).2.2.2.2) hu
    (fun t ↦ (hexec.2 t i hi).2.2.2.2) (hReg i hi)

/-- Fixed-equilibrium convergence specialized to any active agent `i ∈ I` along an
`IsClosedLoopExec`. -/
theorem fixed_equilibrium_convergence_of_closedLoopExec
    (hexec : IsClosedLoopExec I agents X U x0 S0 Jhat0 x u S Jhat plans)
    (hinit : IsInitiallyFeasible I agents X U x0 S0 Jhat0)
    (hr : ∀ i ∈ I, 0 ≤ (agents i).bodyRadius)
    (hNom : ∀ i ∈ I, HasNominalCompletion (agents i) (X i) (U i))
    (hReg : ∀ i ∈ I, HasRegularityAndCoercivity (agents i) (X i) (U i))
    {i : ι} (hi : i ∈ I)
    {xStar : EuclideanSpace ℝ (Fin (agents i).stateDim)}
    {uStar : EuclideanSpace ℝ (Fin (agents i).inputDim)}
    (hfixed : ∃ tBar : ℕ, ∀ t ≥ tBar,
      (plans t i).cont.xBar = xStar ∧ (plans t i).cont.uBar = uStar) :
    Tendsto (fun t : ℕ ↦ x t i) atTop (𝓝 xStar) ∧
    Tendsto (fun t : ℕ ↦ u t i) atTop (𝓝 uStar) := by
  have hrec := recursive_feasibility_of_reg hexec hinit hr hNom hReg
  have hFeas : ∀ t : ℕ,
      IsFeasiblePlan (agents i) (X i) (U i) (x t i) (S t i) (Jhat t i) (plans t i) :=
    fun t ↦ (hrec.2 t i hi).2.1
  have hu : ∀ t : ℕ, u t i = (plans t i).cont.uCont ⟨0, (hFeas t).1⟩ := fun t ↦ by
    rw [(hexec.2 t i hi).2.1, dite_eq_left (hFeas t).1]
  exact fixed_equilibrium_convergence hFeas (fun t ↦ (hrec.2 t i hi).2.2.2.2) hu
    (fun t ↦ (hexec.2 t i hi).2.2.2.2) (hReg i hi) hfixed

end ClosedLoopSpecializations

end FixedEquilibriumConvergence

end Papers.arxiv_2605_10738
