module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stone Yao, Vipin Kumar, Roberto Guglielmi,
   "Physics Informed Neural Networks for Nonlinear Delay Differential Equations", arXiv:2607.00380,
   https://arxiv.org/abs/2607.00380. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2607_00380.Segmentation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Example 2: Delayed Logistic DDE Benchmark, Analytical Properties, and Segmented Trial-PINN

This module formalizes **Example 2** (`\label{ex:logistic}`, Table 2, and
Fig. `\ref{fig:example4}`) from Yao, Kumar, and Guglielmi (`arXiv:2607.00380`, Section 3):

1. **Delayed logistic DDE and well-posedness**: we define the autonomous delayed logistic field
   `logisticField _ u v = u * (1 - v)`, constant history `logisticHistory c _ = c`, and canonical
   method-of-steps solution
   `logisticSol τ c = ODE.constantDelaySol τ logisticField (logisticHistory c)`.
   We prove global and finite-horizon existence and uniqueness via
   `PaperLib.Analysis.ODE.ConstantDelay` for arbitrary `τ > 0`, `T ≥ 0`, `c : ℝ`, and
   specialize to the benchmark configurations `c = 5`, `T = 10` with delays `τ = 2`
   (`\eqref{DDE-2}`) and `τ = 1, 4` (Fig. `\ref{fig:example4}`).
2. **Closed-form first-step transient, global positivity, turnaround, and exponential bound**:
   - On `[0, τ]`, `logisticSol τ c t = c * Real.exp ((1 - c) * t)`, specializing for `c = 5` to
     `5 * Real.exp (-4 * t)` with steep initial right-hand slope `-20` at `t = 0`, strict
     antitonicity on `[0, τ]`, and `logisticSol 2 5 2 = 5 * Real.exp (-8) < 1`.
   - On every step `[k * τ, (k + 1) * τ]`, `logisticSol τ c` satisfies the integrating-factor
     representation `u(k * τ) * Real.exp (∫ s in (k * τ)..t, (1 - u(s - τ)))`, yielding global
     strict positivity `0 < logisticSol τ c t` for all `t ≥ -τ` whenever `c > 0`, `τ > 0`.
   - For `τ = 2`, `c = 5`, we identify the turning point `t* = 2 + Real.log 5 / 4 ∈ (2, 4)`,
     proving strict decrease on `[0, t*]`, zero derivative at `t*`, and strict turnaround increase
     on `[t*, 4]`.
   - For all `0 < c`, `0 < τ`, and `t ≥ 0`, we prove the global exponential bound
     `logisticSol τ c t ≤ c * Real.exp t` (strict for `t > 0`).
3. **Segmented Trial-PINN instantiation, delay-gradient decoupling, capacity, and loss optimality**:
   - `logisticPartition : TimePartition 10 10` partitions `[0, 10]` into `10` unit-width segments,
     so `1 < τ` for `τ = 2, 4` gives complete Fréchet gradient decoupling of `stoppedDelayValue`
     across every closed segment `[segLeft k, segRight k]` (and on `[segLeft k, segRight k)` for
     `τ = 1`), instantiated also on `EuclideanSpace ℝ (Fin 1)` with `evalNormalizedMLP`.
   - Exact parameter counts for the baseline architectures (`4 × 10`: `361`, `5 × 15`: `1006`,
     `5 × 20`: `1741`) and strict capacity hierarchy `361 < 1006 < 1741`.
   - Zero-loss and global `IsMinOn` optimality of `logisticSol τ 5` (`τ = 2, 1, 4`) under the
     paper loss weights `(wDDE, wHist, wBC) = (2.5, 1, 2)` on `Fin 10 → Fin 1000 → ℝ` interior
     collocation grids and `Fin 2000 → ℝ` history grids (plus non-segmented `K = 1` optimality),
     together with `ddeMAE` / `ddeRMSE` metric bounds.

## Main declarations

- **Delayed logistic DDE**: `logisticField`, `logisticHistory`, `logisticSol`,
  `logisticField_isStepLipschitzOn`, `isGlobalConstantDelaySol_logisticSol`,
  `isConstantDelaySolOn_logisticSol`, `eqOn_logisticSol_of_isConstantDelaySolOn`,
  `eqOn_logisticSol_of_isGlobalConstantDelaySol`, `existsUnique_isConstantDelaySolOn_logistic`,
  `existsUnique_isGlobalConstantDelaySol_logistic`, `isConstantDelaySolOn_logisticSol_tau2`,
  `isConstantDelaySolOn_logisticSol_tau1`, `isConstantDelaySolOn_logisticSol_tau4`.
- **Analytic transient, positivity, turnaround, and growth bounds**:
  `logisticSol_eq_exp_on_firstStep`, `logisticSol_five_eq_exp_on_firstStep`,
  `hasDerivWithinAt_logisticSol_five_zero`, `hasDerivAt_logisticSol_five_firstStep`,
  `deriv_logisticSol_five_firstStep`, `tendsto_deriv_logisticSol_five_zero_right`,
  `strictAntiOn_logisticSol_five_firstStep`, `logisticSol_five_firstStep_bounds`,
  `logisticSol_two_five_at_two`, `logisticSol_step_eq_exp_integral`, `logisticSol_pos`,
  `log_five_div_four_lt_two`, `logisticSol_two_five_deriv_formula`,
  `logisticSol_two_five_delayed_lt_one`, `deriv_logisticSol_two_five_pos_on_turnaround`,
  `deriv_logisticSol_two_five_at_turnaround`, `deriv_logisticSol_two_five_neg_on_initial_decay`,
  `strictAntiOn_logisticSol_two_five_initial_decay`, `strictMonoOn_logisticSol_two_five_turnaround`,
  `isMinOn_logisticSol_two_five_turnaround`, `logisticSol_lt_mul_exp_of_pos`,
  `logisticSol_le_mul_exp`, `exists_networkTarget_logisticSol`.
- **Segmented Trial-PINN, decoupling, capacity, and optimality**:
  `logisticPartition`, `knots_logisticPartition`, `segLeft_logisticPartition`,
  `segRight_logisticPartition`, `segWidth_logisticPartition`,
  `logisticPartition_delay_decoupling_of_one_lt`, `logisticPartition_delay_decoupling`,
  `logisticPartition_delay_decoupling_tau4`, `logisticPartition_delay_decoupling_tau1_Ico`,
  `exists_logisticPartition_mlp_decoupling`, `paramCount_pinn1`, `paramCount_pinn2`,
  `paramCount_pinn3`, `logistic_baseline_capacity_hierarchy`,
  `exists_logistic_baseline_architectures`, `totalDDEPINNLoss_logistic_eq_zero`,
  `isMinOn_totalDDEPINNLoss_logistic`, `totalDDEPINNLoss_logistic_tau1_eq_zero`,
  `isMinOn_totalDDEPINNLoss_logistic_tau1`, `totalDDEPINNLoss_logistic_tau4_eq_zero`,
  `isMinOn_totalDDEPINNLoss_logistic_tau4`, `totalDDEPINNLoss_nonseg_logistic_eq_zero`,
  `isMinOn_totalDDEPINNLoss_nonseg_logistic`, `exists_logistic_collocation_grids`,
  `ddeMAE_logistic_le_ddeRMSE`, `ddeRMSE_logistic_eq_zero_iff`.

## Source correspondence

From `IFAC-WC2026_v2.tex` (`arXiv:2607.00380`, Section 3):

- `\label{ex:logistic}` and `\label{DDE-2}`: `logisticField`, `logisticHistory`, `logisticSol`,
  exact first-step transient, global positivity, second-step turnaround, and `logisticPartition`.
- Loss and baseline capacity comparison (lines 320–337):
  `logisticPartition_delay_decoupling`, `paramCount_pinn1`/`paramCount_pinn2`/`paramCount_pinn3`,
  `logistic_baseline_capacity_hierarchy`, `totalDDEPINNLoss_logistic_eq_zero`,
  `isMinOn_totalDDEPINNLoss_logistic`, and `ddeMAE_logistic_le_ddeRMSE`.
- Additional delay comparison (`\label{fig:example4}`, line 374, `\tau = 1` and `\tau = 4`):
  `isConstantDelaySolOn_logisticSol_tau1`, `isConstantDelaySolOn_logisticSol_tau4`,
  `logisticPartition_delay_decoupling_tau4`, `logisticPartition_delay_decoupling_tau1_Ico`,
  and zero-loss/global-minimizer theorems for `τ = 1` and `τ = 4`.

## Formalization Notes

None.
-/

@[expose] public section

namespace SegmentedTrialPINN

open NeuralNetwork

/-! ### 1. Delayed Logistic DDE and Well-Posedness -/

section LogisticDDE

/-- Autonomous delayed logistic vector field `f(t, u, v) = u * (1 - v)`. -/
def logisticField (_ u v : ℝ) : ℝ :=
  u * (1 - v)

/-- Definitional expansion of `logisticField`. -/
lemma logisticField_def (t u v : ℝ) : logisticField t u v = u * (1 - v) := rfl

@[simp, grind =]
lemma logisticField_apply (t u v : ℝ) : logisticField t u v = u * (1 - v) := rfl

/-- Constant initial history function `h(t) = c` for the delayed logistic benchmark. -/
def logisticHistory (c : ℝ) (_ : ℝ) : ℝ := c

/-- Definitional expansion of `logisticHistory`. -/
lemma logisticHistory_def (c t : ℝ) : logisticHistory c t = c := rfl

@[simp, grind =]
lemma logisticHistory_apply (c t : ℝ) : logisticHistory c t = c := rfl

/-- Canonical method-of-steps solution of the delayed logistic DDE
`y'(t) = y(t) * (1 - y(t - τ))` with constant initial history `y(t) = c` on `[-τ, 0]`. -/
noncomputable def logisticSol (τ c : ℝ) : ℝ → ℝ :=
  ODE.constantDelaySol τ logisticField (logisticHistory c)

/-- Definitional expansion of `logisticSol`. -/
lemma logisticSol_def (τ c : ℝ) :
    logisticSol τ c = ODE.constantDelaySol τ logisticField (logisticHistory c) := rfl

/-- On the history half-line `t ≤ 0`, `logisticSol τ c t` equals `c`. -/
theorem logisticSol_of_nonpos {τ c t : ℝ} (ht : t ≤ 0) : logisticSol τ c t = c := by
  rw [logisticSol_def, ODE.constantDelaySol_of_nonpos τ logisticField (logisticHistory c) ht,
    logisticHistory_apply]

/-- At the initial time `t = 0`, `logisticSol τ c 0 = c`. -/
@[simp, grind =]
theorem logisticSol_zero (τ c : ℝ) : logisticSol τ c 0 = c :=
  logisticSol_of_nonpos le_rfl

/-- The delayed logistic field `logisticField` is globally step-Lipschitz on `[0, ∞)`. -/
theorem logisticField_isStepLipschitzOn : ODE.IsStepLipschitzOn logisticField (Set.Ici 0) :=
  ODE.isStepLipschitzOn_logisticField

/-- Global well-posedness: for every `τ > 0` and `c : ℝ`, `logisticSol τ c` is a global
constant-delay solution of the delayed logistic DDE on `[-τ, ∞)`. -/
theorem isGlobalConstantDelaySol_logisticSol {τ : ℝ} (hτ : 0 < τ) (c : ℝ) :
    ODE.IsGlobalConstantDelaySol τ logisticField (logisticHistory c) (logisticSol τ c) :=
  ODE.isGlobalConstantDelaySol_logistic hτ continuousOn_const

/-- Finite-horizon well-posedness: for every `τ > 0`, `T ≥ 0`, and `c : ℝ`, `logisticSol τ c`
is a constant-delay solution on `[-τ, T]`. -/
theorem isConstantDelaySolOn_logisticSol {τ T : ℝ} (hτ : 0 < τ) (hT : 0 ≤ T) (c : ℝ) :
    ODE.IsConstantDelaySolOn τ T logisticField (logisticHistory c) (logisticSol τ c) :=
  ODE.isConstantDelaySolOn_constantDelaySol hτ hT continuousOn_const
    (logisticField_isStepLipschitzOn.mono Set.Icc_subset_Ici_self)

/-- Finite-horizon uniqueness: any constant-delay solution of the delayed logistic DDE on
`[-τ, T]` with constant history `c` coincides with `logisticSol τ c` on `[-τ, T]`. -/
theorem eqOn_logisticSol_of_isConstantDelaySolOn {τ T c : ℝ} (hτ : 0 < τ) (hT : 0 ≤ T)
    {v : ℝ → ℝ}
    (hv : ODE.IsConstantDelaySolOn τ T logisticField (logisticHistory c) v) :
    Set.EqOn v (logisticSol τ c) (Set.Icc (-τ) T) :=
  ODE.eqOn_of_isConstantDelaySolOn hτ hT
    (logisticField_isStepLipschitzOn.mono Set.Icc_subset_Ici_self) hv
    (isConstantDelaySolOn_logisticSol hτ hT c)

/-- Global uniqueness: any global constant-delay solution of the delayed logistic DDE with
constant history `c` coincides with `logisticSol τ c` on `[-τ, ∞)`. -/
theorem eqOn_logisticSol_of_isGlobalConstantDelaySol {τ c : ℝ} (hτ : 0 < τ) {v : ℝ → ℝ}
    (hv : ODE.IsGlobalConstantDelaySol τ logisticField (logisticHistory c) v) :
    Set.EqOn v (logisticSol τ c) (Set.Ici (-τ)) :=
  ODE.eqOn_of_isGlobalConstantDelaySol hτ logisticField_isStepLipschitzOn hv
    (isGlobalConstantDelaySol_logisticSol hτ c)

/-- Finite-horizon existence and uniqueness for the delayed logistic DDE on `[-τ, T]`. -/
theorem existsUnique_isConstantDelaySolOn_logistic {τ T : ℝ} (hτ : 0 < τ) (hT : 0 ≤ T)
    (c : ℝ) :
    ∃ u : ℝ → ℝ, ODE.IsConstantDelaySolOn τ T logisticField (logisticHistory c) u ∧
      ∀ v : ℝ → ℝ, ODE.IsConstantDelaySolOn τ T logisticField (logisticHistory c) v →
        Set.EqOn v u (Set.Icc (-τ) T) :=
  ⟨logisticSol τ c, isConstantDelaySolOn_logisticSol hτ hT c,
    fun _ hv ↦ eqOn_logisticSol_of_isConstantDelaySolOn hτ hT hv⟩

/-- Global existence and uniqueness for the delayed logistic DDE on `[-τ, ∞)`. -/
theorem existsUnique_isGlobalConstantDelaySol_logistic {τ : ℝ} (hτ : 0 < τ) (c : ℝ) :
    ∃ u : ℝ → ℝ, ODE.IsGlobalConstantDelaySol τ logisticField (logisticHistory c) u ∧
      ∀ v : ℝ → ℝ, ODE.IsGlobalConstantDelaySol τ logisticField (logisticHistory c) v →
        Set.EqOn v u (Set.Ici (-τ)) :=
  ⟨logisticSol τ c, isGlobalConstantDelaySol_logisticSol hτ c,
    fun _ hv ↦ eqOn_logisticSol_of_isGlobalConstantDelaySol hτ hv⟩

/-- Delayed logistic benchmark (`τ = 2`, `T = 10`, `h ≡ 5`): `logisticSol 2 5` solves the
delayed logistic DDE on `[-2, 10]`. -/
theorem isConstantDelaySolOn_logisticSol_tau2 :
    ODE.IsConstantDelaySolOn 2 10 logisticField (logisticHistory 5) (logisticSol 2 5) :=
  isConstantDelaySolOn_logisticSol (by norm_num) (by norm_num) 5

/-- Shorter-delay logistic benchmark (`τ = 1`, `T = 10`, `h ≡ 5`): `logisticSol 1 5` solves
the delayed logistic DDE on `[-1, 10]`. -/
theorem isConstantDelaySolOn_logisticSol_tau1 :
    ODE.IsConstantDelaySolOn 1 10 logisticField (logisticHistory 5) (logisticSol 1 5) :=
  isConstantDelaySolOn_logisticSol (by norm_num) (by norm_num) 5

/-- Longer-delay logistic benchmark (`τ = 4`, `T = 10`, `h ≡ 5`): `logisticSol 4 5` solves
the delayed logistic DDE on `[-4, 10]`. -/
theorem isConstantDelaySolOn_logisticSol_tau4 :
    ODE.IsConstantDelaySolOn 4 10 logisticField (logisticHistory 5) (logisticSol 4 5) :=
  isConstantDelaySolOn_logisticSol (by norm_num) (by norm_num) 5

end LogisticDDE

/-! ### 2. Exact First-Step Transient, Global Positivity, Turnaround, and Growth Bounds -/

section AnalyticProperties

/-- **Exact closed-form first-step solution**: for any `τ > 0`, `c : ℝ`, and `t ∈ [0, τ]`,
`logisticSol τ c t = c * Real.exp ((1 - c) * t)`. -/
theorem logisticSol_eq_exp_on_firstStep {τ c t : ℝ} (hτ : 0 < τ) (ht : t ∈ Set.Icc 0 τ) :
    logisticSol τ c t = c * Real.exp ((1 - c) * t) := by
  let w : ℝ → ℝ := fun s ↦ if s ≤ 0 then c else c * Real.exp ((1 - c) * s)
  have hleft : ContinuousOn w (Set.Icc (-τ) 0) :=
    (continuousOn_const (c := c)).congr fun s hs ↦ by simp [w, hs.2]
  have hright : ContinuousOn w (Set.Icc 0 τ) := by
    refine (Continuous.continuousOn (f := fun s : ℝ ↦ c * Real.exp ((1 - c) * s))
      (by fun_prop)).congr fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp [w]
    · simp [w, not_le.mpr hs_pos]
  have hcont : ContinuousOn w (Set.Icc (-τ) τ) := by
    rw [← Set.Icc_union_Icc_eq_Icc (neg_nonpos.mpr hτ.le) hτ.le]
    exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
  have hw_sol : ODE.IsConstantDelaySolOn τ τ logisticField (logisticHistory c) w := by
    refine ⟨fun s hs ↦ by simp [w, hs.2], hcont, fun s hs ↦ ?_⟩
    have hdel : w (s - τ) = c := by simp [w, sub_nonpos.mpr hs.2]
    have hexp : HasDerivAt (fun r : ℝ ↦ c * Real.exp ((1 - c) * r))
        (c * ((1 - c) * Real.exp ((1 - c) * s))) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ (1 - c) * r) (1 - c) s := by
        simpa using (hasDerivAt_id s).const_mul (1 - c)
      exact ((hlin.exp).const_mul c).congr_deriv (by ring)
    have hwev : w =ᶠ[nhds s] fun r ↦ c * Real.exp ((1 - c) * r) := by
      filter_upwards [lt_mem_nhds hs.1] with r hr
      simp [w, not_le.mpr hr]
    have hd : HasDerivAt w (logisticField s (w s) (w (s - τ))) s := by
      rw [logisticField_apply, hdel]
      have hws : w s = c * Real.exp ((1 - c) * s) := by simp [w, not_le.mpr hs.1]
      rw [hws]
      exact (hexp.congr_of_eventuallyEq hwev).congr_deriv (by ring)
    exact hd.hasDerivWithinAt
  have heq := (eqOn_logisticSol_of_isConstantDelaySolOn hτ hτ.le hw_sol
    ⟨(neg_nonpos.mpr hτ.le).trans ht.1, ht.2⟩).symm
  rw [heq]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [w]
  · simp [w, not_le.mpr ht_pos]

/-- Specialization of the first-step closed form to `c = 5`: for `τ > 0` and `t ∈ [0, τ]`,
`logisticSol τ 5 t = 5 * Real.exp (-4 * t)`. -/
theorem logisticSol_five_eq_exp_on_firstStep {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Set.Icc 0 τ) :
    logisticSol τ 5 t = 5 * Real.exp (-4 * t) := by
  rw [logisticSol_eq_exp_on_firstStep hτ ht]
  norm_num

/-- Initial right-hand derivative at `t = 0`: for any `τ > 0`, `logisticSol τ 5` has
within-`[0, τ]` derivative `-20` at `0`. -/
theorem hasDerivWithinAt_logisticSol_five_zero {τ : ℝ} (hτ : 0 < τ) :
    HasDerivWithinAt (logisticSol τ 5) (-20) (Set.Icc 0 τ) 0 := by
  have hd : HasDerivAt (fun s : ℝ ↦ 5 * Real.exp (-4 * s)) (-20) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (-4 : ℝ) * s) (-4) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-4 : ℝ)
    convert (hlin.exp).const_mul (5 : ℝ) using 1
    norm_num
  exact hd.hasDerivWithinAt.congr
    (fun s hs ↦ logisticSol_five_eq_exp_on_firstStep hτ hs)
    (logisticSol_five_eq_exp_on_firstStep hτ ⟨le_rfl, hτ.le⟩)

/-- Interior first-step derivative: for `τ > 0` and `t ∈ (0, τ)`, `logisticSol τ 5` has
two-sided derivative `-20 * Real.exp (-4 * t)` at `t`. -/
theorem hasDerivAt_logisticSol_five_firstStep {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Set.Ioo 0 τ) :
    HasDerivAt (logisticSol τ 5) (-20 * Real.exp (-4 * t)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ 5 * Real.exp (-4 * s)) (-20 * Real.exp (-4 * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (-4 : ℝ) * s) (-4) t := by
      simpa using (hasDerivAt_id t).const_mul (-4 : ℝ)
    convert (hlin.exp).const_mul (5 : ℝ) using 1
    ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact logisticSol_five_eq_exp_on_firstStep hτ (Set.Ioo_subset_Icc_self hs)

/-- Exact first-step derivative formula on `(0, τ)`:
`deriv (logisticSol τ 5) t = -20 * exp (-4t)`. -/
theorem deriv_logisticSol_five_firstStep {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Set.Ioo 0 τ) :
    deriv (logisticSol τ 5) t = -20 * Real.exp (-4 * t) :=
  (hasDerivAt_logisticSol_five_firstStep hτ ht).deriv

/-- Right-hand derivative limit at `0⁺`: `deriv (logisticSol τ 5) t → -20` as `t → 0⁺`. -/
theorem tendsto_deriv_logisticSol_five_zero_right {τ : ℝ} (hτ : 0 < τ) :
    Filter.Tendsto (deriv (logisticSol τ 5)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-20)) := by
  have hlim : Filter.Tendsto (fun t : ℝ ↦ -20 * Real.exp (-4 * t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-20)) := by
    have hcont : Continuous (fun t : ℝ ↦ -20 * Real.exp (-4 * t)) := by fun_prop
    simpa using (hcont.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)).tendsto
  have hmem : Set.Ioo 0 τ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds hτ)
  refine hlim.congr' (Filter.eventually_of_mem hmem fun t ht ↦ ?_)
  exact (deriv_logisticSol_five_firstStep hτ ht).symm

/-- Strict antitonicity on `[0, τ]`: `logisticSol τ 5` is strictly decreasing on `[0, τ]`. -/
theorem strictAntiOn_logisticSol_five_firstStep {τ : ℝ} (hτ : 0 < τ) :
    StrictAntiOn (logisticSol τ 5) (Set.Icc 0 τ) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [logisticSol_five_eq_exp_on_firstStep hτ ht₁, logisticSol_five_eq_exp_on_firstStep hτ ht₂]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by norm_num)

/-- First-step range bounds for `c = 5`: on `[0, τ]`,
`0 < 5 * Real.exp (-4 * τ) ≤ logisticSol τ 5 t ≤ 5`. -/
theorem logisticSol_five_firstStep_bounds {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Set.Icc 0 τ) :
    0 < 5 * Real.exp (-4 * τ) ∧ 5 * Real.exp (-4 * τ) ≤ logisticSol τ 5 t ∧
    logisticSol τ 5 t ≤ 5 := by
  have hanti := strictAntiOn_logisticSol_five_firstStep hτ
  refine ⟨by positivity, ?_, ?_⟩
  · have he := logisticSol_five_eq_exp_on_firstStep hτ ⟨hτ.le, le_rfl⟩
    rw [← he]
    exact hanti.antitoneOn ht ⟨hτ.le, le_rfl⟩ ht.2
  · calc logisticSol τ 5 t ≤ logisticSol τ 5 0 := hanti.antitoneOn ⟨le_rfl, hτ.le⟩ ht ht.1
      _ = 5 := logisticSol_zero τ 5

/-- For the paper benchmark `τ = 2, c = 5`, at the end of the first step `t = 2`,
`logisticSol 2 5 2 = 5 * Real.exp (-8) < 1`. -/
theorem logisticSol_two_five_at_two :
    logisticSol 2 5 2 = 5 * Real.exp (-8) ∧ logisticSol 2 5 2 < 1 := by
  have heq : logisticSol 2 5 2 = 5 * Real.exp (-8) := by
    have h := logisticSol_five_eq_exp_on_firstStep (τ := 2) (t := 2) (by norm_num)
      ⟨by norm_num, le_rfl⟩
    norm_num at h
    exact h
  refine ⟨heq, ?_⟩
  rw [heq, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 8)]
  have hexp : (8 : ℝ) + 1 ≤ Real.exp 8 := Real.add_one_le_exp (8 : ℝ)
  linarith

/-- **Integrating-factor representation on every delay step**: for any `τ > 0`, `c : ℝ`, `k : ℕ`,
and `t ∈ [k * τ, (k + 1) * τ]`, `logisticSol τ c t` equals
`logisticSol τ c (k * τ) * Real.exp (∫ s in (k * τ)..t, (1 - logisticSol τ c (s - τ)))`. -/
theorem logisticSol_step_eq_exp_integral {τ c : ℝ} (hτ : 0 < τ) (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ)) :
    logisticSol τ c t =
      logisticSol τ c ((k : ℝ) * τ) *
        Real.exp (∫ s in ((k : ℝ) * τ)..t, (1 - logisticSol τ c (s - τ))) := by
  let u := logisticSol τ c
  have hu : ODE.IsGlobalConstantDelaySol τ logisticField (logisticHistory c) u :=
    isGlobalConstantDelaySol_logisticSol hτ c
  let a : ℝ := (k : ℝ) * τ
  let b : ℝ := ((k + 1 : ℕ) : ℝ) * τ
  have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) hτ.le
  have hab : a ≤ b := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hτ.le
  let v : ℝ → ℝ := fun s ↦ 1 - u (s - τ)
  have hv_cont : ContinuousOn v (Set.Icc a b) := by
    refine continuousOn_const.sub (hu.continuousOn.comp
      (continuous_id.sub continuous_const).continuousOn fun s hs ↦ ?_)
    change -τ ≤ s - τ
    have hk1 : (-1 : ℝ) ≤ (k : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hτa : -τ ≤ a - τ := by
      have : (-1 : ℝ) * τ ≤ ((k : ℝ) - 1) * τ := mul_le_mul_of_nonneg_right hk1 hτ.le
      linarith
    linarith [hs.1]
  let vExt : ℝ → ℝ := fun s ↦ v (Set.projIcc a b hab s)
  have hvExt_cont : Continuous vExt :=
    hv_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
      fun s ↦ (Set.projIcc a b hab s).2
  let I : ℝ → ℝ := fun r ↦ ∫ s in a..r, vExt s
  have hI_deriv : ∀ r : ℝ, HasDerivAt I (vExt r) r := fun r ↦
    (hvExt_cont.integral_hasStrictDerivAt a r).hasDerivAt
  have hI_eq : ∀ r ∈ Set.Icc a b, I r = ∫ s in a..r, v s := fun r hr ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      dsimp only [vExt]
      rw [Set.projIcc_of_mem hab (Set.uIcc_subset_Icc ⟨le_rfl, hab⟩ hr hs)]
  let g : ℝ → ℝ := fun r ↦ u r * Real.exp (-I r)
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    refine (hu.continuousOn.mono
      (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith)))).mul ?_
    have hI_cont : Continuous I :=
      intervalIntegral.continuous_primitive (fun c d ↦ hvExt_cont.intervalIntegrable c d) a
    exact (Real.continuous_exp.comp hI_cont.neg).continuousOn
  have hg_deriv : ∀ r ∈ Set.Ioo a b, HasDerivAt g 0 r := by
    intro r hr
    have hr_pos : 0 < r := ha0.trans_lt hr.1
    have hu_d : HasDerivAt u (u r * v r) r := by
      simpa only [logisticField_apply] using hu.hasDerivAt hr_pos
    have hI_d : HasDerivAt I (v r) r := by
      have hr_mem : r ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hr
      simpa only [vExt, Set.projIcc_of_mem hab hr_mem] using hI_deriv r
    have hexp_d : HasDerivAt (fun x ↦ Real.exp (-I x)) (-(v r * Real.exp (-I r))) r :=
      ((hI_d.fun_neg).exp).congr_deriv (by ring)
    have hprod := hu_d.mul hexp_d
    refine hprod.congr_deriv ?_
    ring
  have hg_a : g a = u a := by simp [g, I]
  have hg_t : g t = u a := by
    rcases eq_or_lt_of_le ht.1 with hta | hta
    · rw [← hta, hg_a]
    · obtain ⟨c₀, _, hc₀⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hta
        (hg_cont.mono (Set.Icc_subset_Icc_right ht.2))
        (fun r hr ↦ hg_deriv r ⟨hr.1, hr.2.trans_le ht.2⟩)
      have hsub : g t - g a = 0 := by
        have ht0 : t - a ≠ 0 := sub_ne_zero.mpr hta.ne'
        rw [eq_comm, div_eq_iff ht0] at hc₀
        simpa using hc₀
      rw [sub_eq_zero.mp hsub, hg_a]
  have hu_t : u t = u a * Real.exp (I t) := by
    calc u t = (u t * Real.exp (-I t)) * Real.exp (I t) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = g t * Real.exp (I t) := rfl
      _ = u a * Real.exp (I t) := by rw [hg_t]
  simpa only [u, a, v, hI_eq t ht] using hu_t

/-- **Global strict positivity**: if `τ > 0` and `c > 0`, then `0 < logisticSol τ c t` for
every `t ∈ Set.Ici (-τ)`. -/
theorem logisticSol_pos {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c) {t : ℝ}
    (ht : t ∈ Set.Ici (-τ)) : 0 < logisticSol τ c t := by
  have hstep : ∀ k : ℕ, ∀ s ∈ Set.Icc (-τ) ((k : ℝ) * τ), 0 < logisticSol τ c s := by
    intro k
    induction k with
    | zero =>
      intro s hs
      rw [Nat.cast_zero, zero_mul] at hs
      rw [logisticSol_of_nonpos hs.2]
      exact hc
    | succ k ih =>
      intro s hs
      by_cases hsk : s ≤ (k : ℝ) * τ
      · exact ih s ⟨hs.1, hsk⟩
      · have hs_ge : (k : ℝ) * τ ≤ s := (not_le.mp hsk).le
        rw [logisticSol_step_eq_exp_integral hτ k ⟨hs_ge, hs.2⟩]
        have ha_mem : (k : ℝ) * τ ∈ Set.Icc (-τ) ((k : ℝ) * τ) :=
          ⟨(neg_nonpos.mpr hτ.le).trans (mul_nonneg (Nat.cast_nonneg k) hτ.le), le_rfl⟩
        exact mul_pos (ih ((k : ℝ) * τ) ha_mem) (Real.exp_pos _)
  obtain ⟨k, hk⟩ := exists_nat_gt (t / τ)
  have htk : t ≤ (k : ℝ) * τ := ((div_lt_iff₀ hτ).mp hk).le
  exact hstep k t ⟨ht, htk⟩

/-- Upper bound on the turning-point offset: `Real.log 5 / 4 < 2`. -/
theorem log_five_div_four_lt_two : Real.log 5 / 4 < 2 := by
  have hexp : (5 : ℝ) < Real.exp 8 := by
    have h := Real.add_one_le_exp (8 : ℝ)
    linarith
  have hlog : Real.log 5 < 8 := by
    have hlt := Real.log_lt_log (by norm_num) hexp
    rwa [Real.log_exp] at hlt
  linarith

private lemma two_lt_two_add_log_five_div_four : 2 < 2 + Real.log 5 / 4 := by
  have hlog : 0 < Real.log 5 := Real.log_pos (by norm_num)
  linarith

private lemma two_add_log_five_div_four_lt_four : 2 + Real.log 5 / 4 < 4 := by
  linarith [log_five_div_four_lt_two]

/-- Derivative identity for `logisticSol 2 5` at any `t > 0`. -/
theorem logisticSol_two_five_deriv_formula {t : ℝ} (ht : 0 < t) :
    HasDerivAt (logisticSol 2 5) (logisticSol 2 5 t * (1 - logisticSol 2 5 (t - 2))) t ∧
    deriv (logisticSol 2 5) t = logisticSol 2 5 t * (1 - logisticSol 2 5 (t - 2)) := by
  have hd := (isGlobalConstantDelaySol_logisticSol (by norm_num : (0 : ℝ) < 2) 5).hasDerivAt ht
  rw [logisticField_apply] at hd
  exact ⟨hd, hd.deriv⟩

/-- Delayed factor bound on the turnaround interval: for `t ∈ (2 + Real.log 5 / 4, 4]`,
`logisticSol 2 5 (t - 2) < 1`. -/
theorem logisticSol_two_five_delayed_lt_one {t : ℝ}
    (ht : t ∈ Set.Ioc (2 + Real.log 5 / 4) 4) :
    logisticSol 2 5 (t - 2) < 1 := by
  have hlog_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have ht_sub : t - 2 ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [logisticSol_five_eq_exp_on_firstStep (by norm_num) ht_sub]
  have hexp_lt : Real.exp (-4 * (t - 2)) < Real.exp (-Real.log 5) :=
    Real.exp_lt_exp.mpr (by linarith [ht.1])
  have hval : 5 * Real.exp (-Real.log 5) = 1 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  linarith [mul_lt_mul_of_pos_left hexp_lt (by norm_num : (0 : ℝ) < 5)]

/-- **Second-step turnaround derivative sign**: for `t ∈ (2 + Real.log 5 / 4, 4]`,
`0 < deriv (logisticSol 2 5) t`. -/
theorem deriv_logisticSol_two_five_pos_on_turnaround {t : ℝ}
    (ht : t ∈ Set.Ioc (2 + Real.log 5 / 4) 4) :
    0 < deriv (logisticSol 2 5) t := by
  have ht_pos : 0 < t := by linarith [two_lt_two_add_log_five_div_four, ht.1]
  rw [(logisticSol_two_five_deriv_formula ht_pos).2]
  have hu_pos : 0 < logisticSol 2 5 t :=
    logisticSol_pos (by norm_num) (by norm_num) (by linarith : (-2 : ℝ) ≤ t)
  have hdel := logisticSol_two_five_delayed_lt_one ht
  exact mul_pos hu_pos (sub_pos.mpr hdel)

/-- Zero derivative at the turning point `t* = 2 + Real.log 5 / 4`. -/
theorem deriv_logisticSol_two_five_at_turnaround :
    deriv (logisticSol 2 5) (2 + Real.log 5 / 4) = 0 := by
  have ht_pos : 0 < 2 + Real.log 5 / 4 := by linarith [two_lt_two_add_log_five_div_four]
  rw [(logisticSol_two_five_deriv_formula ht_pos).2]
  have hmem : (2 + Real.log 5 / 4) - 2 ∈ Set.Icc (0 : ℝ) 2 :=
    ⟨by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 5)],
      by linarith [log_five_div_four_lt_two]⟩
  rw [logisticSol_five_eq_exp_on_firstStep (by norm_num) hmem]
  have hexp : 5 * Real.exp (-4 * (2 + Real.log 5 / 4 - 2)) = 1 := by
    have heq : -4 * (2 + Real.log 5 / 4 - 2) = -Real.log 5 := by ring
    rw [heq, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [hexp, sub_self, mul_zero]

/-- Negative derivative throughout `(0, 2 + Real.log 5 / 4)`: the solution decreases strictly
until the turning point `2 + Real.log 5 / 4`. -/
theorem deriv_logisticSol_two_five_neg_on_initial_decay {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (2 + Real.log 5 / 4)) :
    deriv (logisticSol 2 5) t < 0 := by
  rw [(logisticSol_two_five_deriv_formula ht.1).2]
  have hu_pos : 0 < logisticSol 2 5 t :=
    logisticSol_pos (by norm_num) (by norm_num) (by linarith [ht.1] : (-2 : ℝ) ≤ t)
  have hdel_gt : 1 < logisticSol 2 5 (t - 2) := by
    by_cases ht2 : t ≤ 2
    · rw [logisticSol_of_nonpos (by linarith : t - 2 ≤ 0)]
      norm_num
    · have hgt2 : 2 < t := not_le.mp ht2
      have hmem : t - 2 ∈ Set.Icc (0 : ℝ) 2 :=
        ⟨by linarith, by linarith [ht.2, two_add_log_five_div_four_lt_four]⟩
      rw [logisticSol_five_eq_exp_on_firstStep (by norm_num) hmem]
      have hexp_gt : Real.exp (-Real.log 5) < Real.exp (-4 * (t - 2)) :=
        Real.exp_lt_exp.mpr (by linarith [ht.2])
      have hval : 5 * Real.exp (-Real.log 5) = 1 := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]
        norm_num
      linarith [mul_lt_mul_of_pos_left hexp_gt (by norm_num : (0 : ℝ) < 5)]
  exact mul_neg_of_pos_of_neg hu_pos (sub_neg.mpr hdel_gt)

/-- Strict decrease on `[0, 2 + Real.log 5 / 4]`: `logisticSol 2 5` decreases strictly from `5`
down to its turning point at `2 + Real.log 5 / 4`. -/
theorem strictAntiOn_logisticSol_two_five_initial_decay :
    StrictAntiOn (logisticSol 2 5) (Set.Icc 0 (2 + Real.log 5 / 4)) := by
  have hu := isGlobalConstantDelaySol_logisticSol (by norm_num : (0 : ℝ) < 2) 5
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (hu.continuousOn.mono
      (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by norm_num)))) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  exact deriv_logisticSol_two_five_neg_on_initial_decay ht

/-- **Second-step turnaround monotonicity**: `logisticSol 2 5` is strictly increasing on
`[2 + Real.log 5 / 4, 4]`. -/
theorem strictMonoOn_logisticSol_two_five_turnaround :
    StrictMonoOn (logisticSol 2 5) (Set.Icc (2 + Real.log 5 / 4) 4) := by
  have hu := isGlobalConstantDelaySol_logisticSol (by norm_num : (0 : ℝ) < 2) 5
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (hu.continuousOn.mono (Set.Icc_subset_Ici_self.trans
      (Set.Ici_subset_Ici.mpr (by linarith [two_lt_two_add_log_five_div_four]))))
    fun t ht ↦ ?_
  rw [interior_Icc] at ht
  exact deriv_logisticSol_two_five_pos_on_turnaround (Set.Ioo_subset_Ioc_self ht)

/-- On `[0, 4]`, `2 + Real.log 5 / 4` is the global minimizer of `logisticSol 2 5`, and
`logisticSol 2 5 (2 + Real.log 5 / 4) < logisticSol 2 5 4`. -/
theorem isMinOn_logisticSol_two_five_turnaround :
    IsMinOn (logisticSol 2 5) (Set.Icc 0 4) (2 + Real.log 5 / 4) ∧
    logisticSol 2 5 (2 + Real.log 5 / 4) < logisticSol 2 5 4 := by
  let tStar := 2 + Real.log 5 / 4
  have ht0 : 0 ≤ tStar := by dsimp only [tStar]; linarith [two_lt_two_add_log_five_div_four]
  have ht4 : tStar < 4 := two_add_log_five_div_four_lt_four
  refine ⟨fun t ht ↦ ?_, strictMonoOn_logisticSol_two_five_turnaround
    ⟨le_rfl, ht4.le⟩ ⟨ht4.le, le_rfl⟩ ht4⟩
  by_cases hle : t ≤ tStar
  · exact strictAntiOn_logisticSol_two_five_initial_decay.antitoneOn
      ⟨ht.1, hle⟩ ⟨ht0, le_rfl⟩ hle
  · exact strictMonoOn_logisticSol_two_five_turnaround.monotoneOn
      ⟨le_rfl, ht4.le⟩ ⟨(not_le.mp hle).le, ht.2⟩ (not_le.mp hle).le

/-- **Strict global exponential upper bound for `t > 0`**: when `0 < τ`, `0 < c`, and `0 < t`,
`logisticSol τ c t < c * Real.exp t`. -/
theorem logisticSol_lt_mul_exp_of_pos {τ c t : ℝ} (hτ : 0 < τ) (hc : 0 < c) (ht : 0 < t) :
    logisticSol τ c t < c * Real.exp t := by
  let u := logisticSol τ c
  have hu := isGlobalConstantDelaySol_logisticSol hτ c
  let q : ℝ → ℝ := fun s ↦ u s * Real.exp (-s)
  have hq_cont : ContinuousOn q (Set.Icc 0 t) :=
    (hu.continuousOn.mono
      (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (neg_nonpos.mpr hτ.le)))).mul
      (Real.continuous_exp.comp continuous_neg).continuousOn
  have hq_deriv : ∀ s ∈ Set.Ioo 0 t,
      HasDerivAt q (-(u s * u (s - τ) * Real.exp (-s))) s := by
    intro s hs
    have hu_d : HasDerivAt u (u s * (1 - u (s - τ))) s := by
      simpa only [logisticField_apply] using hu.hasDerivAt hs.1
    have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_id s).neg.exp
    refine (hu_d.mul hexp_d).congr_deriv ?_
    ring
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope q
    (fun s ↦ -(u s * u (s - τ) * Real.exp (-s))) ht hq_cont hq_deriv
  have hus : 0 < u s := logisticSol_pos hτ hc (Set.mem_Ici.mpr (by linarith [hs.1]))
  have hudel : 0 < u (s - τ) := logisticSol_pos hτ hc (Set.mem_Ici.mpr (by linarith [hs.1]))
  have hder_neg : -(u s * u (s - τ) * Real.exp (-s)) < 0 :=
    neg_lt_zero.mpr (mul_pos (mul_pos hus hudel) (Real.exp_pos (-s)))
  have hqt_lt : q t < q 0 := by
    rw [hslope] at hder_neg
    exact sub_neg.mp ((div_neg_iff.mp hder_neg).elim
      (fun h ↦ absurd (sub_pos.mpr ht) h.2.not_gt) (fun h ↦ h.1))
  have hq0 : q 0 = c := by simp [q, u]
  rw [hq0] at hqt_lt
  calc u t = q t * Real.exp t := by
        dsimp only [q]
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ < c * Real.exp t := mul_lt_mul_of_pos_right hqt_lt (Real.exp_pos t)

/-- **Global exponential upper bound**: for `0 < τ`, `0 < c`, and `0 ≤ t`,
`logisticSol τ c t ≤ c * Real.exp t`. -/
theorem logisticSol_le_mul_exp {τ c t : ℝ} (hτ : 0 < τ) (hc : 0 < c) (ht : 0 ≤ t) :
    logisticSol τ c t ≤ c * Real.exp t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · exact (logisticSol_lt_mul_exp_of_pos hτ hc ht_pos).le

/-- Trial-solution representation of `logisticSol τ c` on `[-τ, T]` (`0 < τ`, `0 < T`):
there exists a neural-target correction `g` with `trialSolution T (logisticHistory c) g = u`
on `[-τ, T]`. -/
theorem exists_networkTarget_logisticSol {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) (c : ℝ) :
    ∃ g : ℝ → ℝ,
      (∀ t, g t = (T / t) * (logisticSol τ c t - c)) ∧
      Set.EqOn (trialSolution T (logisticHistory c) g) (logisticSol τ c) (Set.Icc (-τ) T) := by
  have hu := isConstantDelaySolOn_logisticSol hτ hT.le c
  simpa only [smul_eq_mul, logisticHistory_apply] using
    exists_networkTarget_of_trialSolution_eq hT hu.eqOn

end AnalyticProperties

/-! ### 3. Segmented Trial-PINN Instantiation, Decoupling, Capacity, and Loss Optimality -/

section SegmentedLogisticPINN

/-- Uniform temporal partition of `[0, 10]` into `K = 10` unit-width subintervals `[k, k + 1]`
for the delayed logistic benchmark. -/
noncomputable def logisticPartition : TimePartition 10 10 :=
  uniformPartition 10 10 (by norm_num) (by norm_num)

/-- Definitional expansion of `logisticPartition`. -/
lemma logisticPartition_def :
    logisticPartition = uniformPartition 10 10 (by norm_num) (by norm_num) := rfl

/-- Explicit knots of `logisticPartition`: `logisticPartition.knots i = i` for `i : Fin 11`. -/
@[simp, grind =]
theorem knots_logisticPartition (i : Fin 11) : logisticPartition.knots i = (i : ℝ) := by
  rw [logisticPartition_def, knots_uniformPartition]
  ring

/-- Left endpoint of segment `k : Fin 10` in `logisticPartition`: `segLeft k = k`. -/
@[grind =]
theorem segLeft_logisticPartition (k : Fin 10) : logisticPartition.segLeft k = (k : ℝ) := by
  rw [TimePartition.segLeft_apply, knots_logisticPartition, Fin.val_castSucc]

/-- Right endpoint of segment `k : Fin 10` in `logisticPartition`: `segRight k = k + 1`. -/
@[grind =]
theorem segRight_logisticPartition (k : Fin 10) :
    logisticPartition.segRight k = (k : ℝ) + 1 := by
  rw [TimePartition.segRight_apply, knots_logisticPartition, Fin.val_succ, Nat.cast_add,
    Nat.cast_one]

/-- Every subinterval of `logisticPartition` has unit width `1`. -/
@[grind =]
theorem segWidth_logisticPartition (k : Fin 10) : logisticPartition.segWidth k = 1 := by
  rw [logisticPartition_def, segWidth_uniformPartition]
  norm_num

/-- **Delay-gradient decoupling for `τ > 1` on `logisticPartition`**: since each segment has
width `1 < τ`, for every segment `k : Fin 10` and every `t ∈ [segLeft k, segRight k]`,
`stoppedDelayValue` has zero Fréchet derivative with respect to the segment weights `w`. -/
theorem logisticPartition_delay_decoupling_of_one_lt {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (prevSubmodel h : ℝ → E) {τ : ℝ} (hτ : 1 < τ) (curSubmodel : W → ℝ → E)
    (k : Fin 10) {t : ℝ}
    (ht : t ∈ Set.Icc (logisticPartition.segLeft k) (logisticPartition.segRight k))
    (w : W) :
    HasFDerivAt (fun w' ↦ stoppedDelayValue prevSubmodel h
        (logisticPartition.segLeft k) τ t curSubmodel w') (0 : W →L[ℝ] E) w ∧
    fderiv ℝ (fun w' ↦ stoppedDelayValue prevSubmodel h
        (logisticPartition.segLeft k) τ t curSubmodel w') w = 0 := by
  have hlen : logisticPartition.segRight k - logisticPartition.segLeft k < τ := by
    rw [← TimePartition.segWidth_apply, segWidth_logisticPartition]
    exact hτ
  exact segmentDelay_gradient_decoupling prevSubmodel h curSubmodel (Or.inl ⟨hlen, ht⟩) w

/-- **Complete gradient decoupling for delay `τ = 2` on `logisticPartition`**: across all `10`
segments `k : Fin 10` and every `t ∈ [segLeft k, segRight k]`, `stoppedDelayValue` with `τ = 2`
has zero Fréchet derivative in the segment weights `w`. -/
theorem logisticPartition_delay_decoupling {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (prevSubmodel h : ℝ → E) (curSubmodel : W → ℝ → E) (k : Fin 10) {t : ℝ}
    (ht : t ∈ Set.Icc (logisticPartition.segLeft k) (logisticPartition.segRight k))
    (w : W) :
    HasFDerivAt (fun w' ↦ stoppedDelayValue prevSubmodel h
        (logisticPartition.segLeft k) 2 t curSubmodel w') (0 : W →L[ℝ] E) w ∧
    fderiv ℝ (fun w' ↦ stoppedDelayValue prevSubmodel h
        (logisticPartition.segLeft k) 2 t curSubmodel w') w = 0 :=
  logisticPartition_delay_decoupling_of_one_lt prevSubmodel h (by norm_num) curSubmodel k ht w

/-- Complete gradient decoupling on `logisticPartition` for the longer delay `τ = 4`:
every `t ∈ [segLeft k, segRight k]` has zero Fréchet derivative in `w`. -/
theorem logisticPartition_delay_decoupling_tau4 {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (prevSubmodel h : ℝ → E) (curSubmodel : W → ℝ → E) (k : Fin 10) {t : ℝ}
    (ht : t ∈ Set.Icc (logisticPartition.segLeft k) (logisticPartition.segRight k))
    (w : W) :
    HasFDerivAt (fun w' ↦ stoppedDelayValue prevSubmodel h
        (logisticPartition.segLeft k) 4 t curSubmodel w') (0 : W →L[ℝ] E) w ∧
    fderiv ℝ (fun w' ↦ stoppedDelayValue prevSubmodel h
        (logisticPartition.segLeft k) 4 t curSubmodel w') w = 0 :=
  logisticPartition_delay_decoupling_of_one_lt prevSubmodel h (by norm_num) curSubmodel k ht w

/-- Half-open gradient decoupling on `logisticPartition` for the critical delay `τ = 1`:
since `segWidth k = 1 ≤ τ`, `stoppedDelayValue` has zero Fréchet derivative for every
`t ∈ [segLeft k, segRight k)`. -/
theorem logisticPartition_delay_decoupling_tau1_Ico {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (prevSubmodel h : ℝ → E) (curSubmodel : W → ℝ → E) (k : Fin 10) {t : ℝ}
    (ht : t ∈ Set.Ico (logisticPartition.segLeft k) (logisticPartition.segRight k))
    (w : W) :
    HasFDerivAt (fun w' ↦ stoppedDelayValue prevSubmodel h
        (logisticPartition.segLeft k) 1 t curSubmodel w') (0 : W →L[ℝ] E) w ∧
    fderiv ℝ (fun w' ↦ stoppedDelayValue prevSubmodel h
        (logisticPartition.segLeft k) 1 t curSubmodel w') w = 0 := by
  have hlen : logisticPartition.segRight k - logisticPartition.segLeft k ≤ (1 : ℝ) := by
    rw [← TimePartition.segWidth_apply, segWidth_logisticPartition]
  exact segmentDelay_gradient_decoupling prevSubmodel h curSubmodel
    (Or.inr (Or.inl ⟨hlen, ht⟩)) w

/-- Concrete MLP instantiation of gradient decoupling on `logisticPartition` with `τ = 2`,
history `5`, and `4 × 10` normalized `tanh`-MLP segment submodels on `EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_logisticPartition_mlp_decoupling :
    ∃ (prevSubmodel : ℝ → EuclideanSpace ℝ (Fin 1))
      (curSubmodel : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1)),
      let h : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (5 : ℝ))
      ∀ k : Fin 10, ∀ t ∈ Set.Icc (logisticPartition.segLeft k) (logisticPartition.segRight k),
        ∀ w : EuclideanSpace ℝ (Fin 1),
          HasFDerivAt (fun w' ↦ stoppedDelayValue prevSubmodel h
              (logisticPartition.segLeft k) 2 t curSubmodel w')
            (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) w ∧
          fderiv ℝ (fun w' ↦ stoppedDelayValue prevSubmodel h
              (logisticPartition.segLeft k) 2 t curSubmodel w') w = 0 := by
  let Φof : EuclideanSpace ℝ (Fin 1) → NeuralNetwork.ANN :=
    fun w ↦ mkEntryMLP 10 4 1 (w 0)
  let h : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (5 : ℝ))
  let curSubmodel : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun w t ↦ mlpTrialSolution 10 h (Φof w) rfl rfl t
  refine ⟨fun _ ↦ h 0, curSubmodel, fun k t ht w ↦ ?_⟩
  exact logisticPartition_delay_decoupling (fun _ ↦ h 0) h curSubmodel k ht w

/-- Parameter count for `PINN-1` and each segmented subnetwork (`4 × 10`, `361` parameters). -/
theorem paramCount_pinn1 {Φ : NeuralNetwork.ANN} (h : IsMLPArchitecture 10 4 1 Φ) :
    Φ.paramCount = 361 :=
  h.paramCount_baseline_scalar

/-- Parameter count for non-segmented baseline `PINN-2` (`5 × 15`, `1006` parameters). -/
theorem paramCount_pinn2 {Φ : NeuralNetwork.ANN} (h : IsMLPArchitecture 15 5 1 Φ) :
    Φ.paramCount = 1006 := by
  rw [h.paramCount_eq_succ]

/-- Parameter count for non-segmented baseline `PINN-3` (`5 × 20`, `1741` parameters). -/
theorem paramCount_pinn3 {Φ : NeuralNetwork.ANN} (h : IsMLPArchitecture 20 5 1 Φ) :
    Φ.paramCount = 1741 := by
  rw [h.paramCount_eq_succ]

/-- Strict parameter-capacity hierarchy across the three baseline architectures
(`361 < 1006 < 1741`), together with the `10`-segment total parameter count `10 * 361 = 3610`. -/
theorem logistic_baseline_capacity_hierarchy {Φ₁ Φ₂ Φ₃ : NeuralNetwork.ANN}
    (h₁ : IsMLPArchitecture 10 4 1 Φ₁) (h₂ : IsMLPArchitecture 15 5 1 Φ₂)
    (h₃ : IsMLPArchitecture 20 5 1 Φ₃) :
    Φ₁.paramCount = 361 ∧ Φ₂.paramCount = 1006 ∧ Φ₃.paramCount = 1741 ∧
    Φ₁.paramCount < Φ₂.paramCount ∧ Φ₂.paramCount < Φ₃.paramCount ∧
    10 * Φ₁.paramCount = 3610 := by
  have hp1 := paramCount_pinn1 h₁
  have hp2 := paramCount_pinn2 h₂
  have hp3 := paramCount_pinn3 h₃
  refine ⟨hp1, hp2, hp3, ?_, ?_, ?_⟩ <;> omega

/-- Non-vacuity witness constructing concrete `NeuralNetwork.ANN` instances for `PINN-1`,
`PINN-2`, and `PINN-3`. -/
theorem exists_logistic_baseline_architectures :
    ∃ Φ₁ Φ₂ Φ₃ : NeuralNetwork.ANN,
      IsMLPArchitecture 10 4 1 Φ₁ ∧ IsMLPArchitecture 15 5 1 Φ₂ ∧
      IsMLPArchitecture 20 5 1 Φ₃ ∧
      Φ₁.paramCount = 361 ∧ Φ₂.paramCount = 1006 ∧ Φ₃.paramCount = 1741 ∧
      Φ₁.paramCount < Φ₂.paramCount ∧ Φ₂.paramCount < Φ₃.paramCount := by
  refine ⟨mkBaselineMLP, mkZeroMLP 15 5 1, mkZeroMLP 20 5 1,
    isMLPArchitecture_mkBaselineMLP, isMLPArchitecture_mkZeroMLP 15 5 1,
    isMLPArchitecture_mkZeroMLP 20 5 1, ?_⟩
  have h1 := paramCount_pinn1 isMLPArchitecture_mkBaselineMLP
  have h2 := paramCount_pinn2 (isMLPArchitecture_mkZeroMLP 15 5 1)
  have h3 := paramCount_pinn3 (isMLPArchitecture_mkZeroMLP 20 5 1)
  refine ⟨h1, h2, h3, ?_, ?_⟩ <;> omega

/-- General zero-loss theorem on `logisticPartition` for any `τ > 0` and `c : ℝ` under the
paper weights `(wDDE, wHist, wBC) = (2.5, 1, 2)`. -/
theorem totalDDEPINNLoss_logistic_eq_zero_of_pos {τ c : ℝ} (hτ : 0 < τ)
    {ι : Fin 10 → Type*} [∀ k, Fintype (ι k)] {ιH : Type*} [Fintype ιH]
    (pts : ∀ k : Fin 10, ι k → ℝ) (ptsHist : ιH → ℝ)
    (hpts : ∀ k j, pts k j ∈ Set.Ioo (0 : ℝ) 10)
    (hptsH : ∀ i, ptsHist i ∈ Set.Icc (-τ) 0) :
    totalDDEPINNLoss logisticPartition 2.5 1 2 logisticField τ (logisticHistory c)
      pts (logisticHistory c) ptsHist (fun _ ↦ logisticSol τ c) = 0 :=
  totalDDEPINNLoss_eq_zero_of_isConstantDelaySolOn logisticPartition 2.5 1 2 hτ.le
    logisticField (logisticHistory c) (logisticSol τ c) pts (logisticHistory c) ptsHist
    (isConstantDelaySolOn_logisticSol hτ (by norm_num) c) hpts hptsH fun _ ↦ rfl

/-- General global minimizer (`IsMinOn ... Set.univ`) theorem on `logisticPartition` for any
`τ > 0` and `c : ℝ` under `(wDDE, wHist, wBC) = (2.5, 1, 2)`. -/
theorem isMinOn_totalDDEPINNLoss_logistic_of_pos {τ c : ℝ} (hτ : 0 < τ)
    {ι : Fin 10 → Type*} [∀ k, Fintype (ι k)] {ιH : Type*} [Fintype ιH]
    (pts : ∀ k : Fin 10, ι k → ℝ) (ptsHist : ιH → ℝ)
    (hpts : ∀ k j, pts k j ∈ Set.Ioo (0 : ℝ) 10)
    (hptsH : ∀ i, ptsHist i ∈ Set.Icc (-τ) 0) :
    IsMinOn (totalDDEPINNLoss logisticPartition 2.5 1 2 logisticField τ (logisticHistory c)
        pts (logisticHistory c) ptsHist)
      Set.univ (fun _ ↦ logisticSol τ c) :=
  isMinOn_totalDDEPINNLoss_of_isConstantDelaySolOn logisticPartition
    (by norm_num) (by norm_num) (by norm_num) hτ.le
    logisticField (logisticHistory c) (logisticSol τ c) pts (logisticHistory c) ptsHist
    (isConstantDelaySolOn_logisticSol hτ (by norm_num) c) hpts hptsH fun _ ↦ rfl

/-- Zero total PINN loss for the delayed logistic benchmark (`τ = 2`, `c = 5`, `K = 10`,
`N_f = 1000` interior points per segment, `N_h = 2000` history points). -/
theorem totalDDEPINNLoss_logistic_eq_zero
    (pts : Fin 10 → Fin 1000 → ℝ) (ptsHist : Fin 2000 → ℝ)
    (hpts : ∀ k j, pts k j ∈ Set.Ioo (0 : ℝ) 10)
    (hptsH : ∀ i, ptsHist i ∈ Set.Icc (-2 : ℝ) 0) :
    totalDDEPINNLoss logisticPartition 2.5 1 2 logisticField 2 (logisticHistory 5)
      pts (logisticHistory 5) ptsHist (fun _ ↦ logisticSol 2 5) = 0 :=
  totalDDEPINNLoss_logistic_eq_zero_of_pos (by norm_num) pts ptsHist hpts hptsH

/-- Global optimality (`IsMinOn ... Set.univ`) of `logisticSol 2 5` for the delayed logistic
total loss with `N_f = 1000` interior points per segment and `N_h = 2000` history points. -/
theorem isMinOn_totalDDEPINNLoss_logistic
    (pts : Fin 10 → Fin 1000 → ℝ) (ptsHist : Fin 2000 → ℝ)
    (hpts : ∀ k j, pts k j ∈ Set.Ioo (0 : ℝ) 10)
    (hptsH : ∀ i, ptsHist i ∈ Set.Icc (-2 : ℝ) 0) :
    IsMinOn (totalDDEPINNLoss logisticPartition 2.5 1 2 logisticField 2 (logisticHistory 5)
        pts (logisticHistory 5) ptsHist)
      Set.univ (fun _ ↦ logisticSol 2 5) :=
  isMinOn_totalDDEPINNLoss_logistic_of_pos (by norm_num) pts ptsHist hpts hptsH

/-- Zero total PINN loss for the delayed logistic benchmark with shorter delay `τ = 1`. -/
theorem totalDDEPINNLoss_logistic_tau1_eq_zero
    (pts : Fin 10 → Fin 1000 → ℝ) (ptsHist : Fin 2000 → ℝ)
    (hpts : ∀ k j, pts k j ∈ Set.Ioo (0 : ℝ) 10)
    (hptsH : ∀ i, ptsHist i ∈ Set.Icc (-1 : ℝ) 0) :
    totalDDEPINNLoss logisticPartition 2.5 1 2 logisticField 1 (logisticHistory 5)
      pts (logisticHistory 5) ptsHist (fun _ ↦ logisticSol 1 5) = 0 :=
  totalDDEPINNLoss_logistic_eq_zero_of_pos (by norm_num) pts ptsHist hpts hptsH

/-- Global optimality (`IsMinOn ... Set.univ`) of `logisticSol 1 5` for the segmented total
loss on `logisticPartition`. -/
theorem isMinOn_totalDDEPINNLoss_logistic_tau1
    (pts : Fin 10 → Fin 1000 → ℝ) (ptsHist : Fin 2000 → ℝ)
    (hpts : ∀ k j, pts k j ∈ Set.Ioo (0 : ℝ) 10)
    (hptsH : ∀ i, ptsHist i ∈ Set.Icc (-1 : ℝ) 0) :
    IsMinOn (totalDDEPINNLoss logisticPartition 2.5 1 2 logisticField 1 (logisticHistory 5)
        pts (logisticHistory 5) ptsHist)
      Set.univ (fun _ ↦ logisticSol 1 5) :=
  isMinOn_totalDDEPINNLoss_logistic_of_pos (by norm_num) pts ptsHist hpts hptsH

/-- Zero total PINN loss for the delayed logistic benchmark with longer delay `τ = 4`. -/
theorem totalDDEPINNLoss_logistic_tau4_eq_zero
    (pts : Fin 10 → Fin 1000 → ℝ) (ptsHist : Fin 2000 → ℝ)
    (hpts : ∀ k j, pts k j ∈ Set.Ioo (0 : ℝ) 10)
    (hptsH : ∀ i, ptsHist i ∈ Set.Icc (-4 : ℝ) 0) :
    totalDDEPINNLoss logisticPartition 2.5 1 2 logisticField 4 (logisticHistory 5)
      pts (logisticHistory 5) ptsHist (fun _ ↦ logisticSol 4 5) = 0 :=
  totalDDEPINNLoss_logistic_eq_zero_of_pos (by norm_num) pts ptsHist hpts hptsH

/-- Global optimality (`IsMinOn ... Set.univ`) of `logisticSol 4 5` for the segmented total
loss on `logisticPartition`. -/
theorem isMinOn_totalDDEPINNLoss_logistic_tau4
    (pts : Fin 10 → Fin 1000 → ℝ) (ptsHist : Fin 2000 → ℝ)
    (hpts : ∀ k j, pts k j ∈ Set.Ioo (0 : ℝ) 10)
    (hptsH : ∀ i, ptsHist i ∈ Set.Icc (-4 : ℝ) 0) :
    IsMinOn (totalDDEPINNLoss logisticPartition 2.5 1 2 logisticField 4 (logisticHistory 5)
        pts (logisticHistory 5) ptsHist)
      Set.univ (fun _ ↦ logisticSol 4 5) :=
  isMinOn_totalDDEPINNLoss_logistic_of_pos (by norm_num) pts ptsHist hpts hptsH

/-- Zero total PINN loss for the non-segmented baseline (`K = 1` via `trivialPartition 10`). -/
theorem totalDDEPINNLoss_nonseg_logistic_eq_zero {τ : ℝ} (hτ : 0 < τ)
    {ι : Fin 1 → Type*} [∀ k, Fintype (ι k)] {ιH : Type*} [Fintype ιH]
    (pts : ∀ k : Fin 1, ι k → ℝ) (ptsHist : ιH → ℝ)
    (hpts : ∀ k j, pts k j ∈ Set.Ioo (0 : ℝ) 10)
    (hptsH : ∀ i, ptsHist i ∈ Set.Icc (-τ) 0) :
    totalDDEPINNLoss (trivialPartition 10 (by norm_num)) 2.5 1 2 logisticField τ
      (logisticHistory 5) pts (logisticHistory 5) ptsHist (fun _ ↦ logisticSol τ 5) = 0 :=
  totalDDEPINNLoss_eq_zero_of_isConstantDelaySolOn (trivialPartition 10 (by norm_num))
    2.5 1 2 hτ.le logisticField (logisticHistory 5) (logisticSol τ 5) pts
    (logisticHistory 5) ptsHist (isConstantDelaySolOn_logisticSol hτ (by norm_num) 5)
    hpts hptsH fun _ ↦ rfl

/-- Global optimality of `logisticSol τ 5` for the non-segmented baseline (`K = 1`). -/
theorem isMinOn_totalDDEPINNLoss_nonseg_logistic {τ : ℝ} (hτ : 0 < τ)
    {ι : Fin 1 → Type*} [∀ k, Fintype (ι k)] {ιH : Type*} [Fintype ιH]
    (pts : ∀ k : Fin 1, ι k → ℝ) (ptsHist : ιH → ℝ)
    (hpts : ∀ k j, pts k j ∈ Set.Ioo (0 : ℝ) 10)
    (hptsH : ∀ i, ptsHist i ∈ Set.Icc (-τ) 0) :
    IsMinOn (totalDDEPINNLoss (trivialPartition 10 (by norm_num)) 2.5 1 2 logisticField τ
        (logisticHistory 5) pts (logisticHistory 5) ptsHist)
      Set.univ (fun _ ↦ logisticSol τ 5) :=
  isMinOn_totalDDEPINNLoss_of_isConstantDelaySolOn (trivialPartition 10 (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) hτ.le logisticField (logisticHistory 5)
    (logisticSol τ 5) pts (logisticHistory 5) ptsHist
    (isConstantDelaySolOn_logisticSol hτ (by norm_num) 5) hpts hptsH fun _ ↦ rfl

/-- Non-vacuity witness constructing explicit segmented interior collocation points
`pts : Fin 10 → Fin 1000 → ℝ` (`pts k j ∈ (segLeft k, segRight k) ⊆ (0, 10)`) and history
samples `ptsHist : Fin 2000 → ℝ` in `[-τ, 0]` for any `τ > 0`. -/
theorem exists_logistic_collocation_grids {τ : ℝ} (hτ : 0 < τ) :
    ∃ (pts : Fin 10 → Fin 1000 → ℝ) (ptsHist : Fin 2000 → ℝ),
      (∀ k j,
        pts k j ∈ Set.Ioo (logisticPartition.segLeft k) (logisticPartition.segRight k)) ∧
      (∀ k j, pts k j ∈ Set.Ioo (0 : ℝ) 10) ∧
      (∀ i, ptsHist i ∈ Set.Icc (-τ) 0) := by
  let pts : Fin 10 → Fin 1000 → ℝ := fun k j ↦ (k : ℝ) + ((j : ℝ) + 1) / 1001
  let ptsHist : Fin 2000 → ℝ := fun i ↦ -τ * (((i : ℝ) + 1) / 2001)
  refine ⟨pts, ptsHist, ?_, ?_, ?_⟩
  · intro k j
    rw [segLeft_logisticPartition, segRight_logisticPartition]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j.1
    have hj1 : (j : ℝ) < 1000 := by exact_mod_cast j.isLt
    exact ⟨by dsimp only [pts]; linarith, by dsimp only [pts]; linarith⟩
  · intro k j
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k.1
    have hk1 : (k : ℝ) ≤ 9 := by exact_mod_cast Nat.le_pred_of_lt k.isLt
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j.1
    have hj1 : (j : ℝ) < 1000 := by exact_mod_cast j.isLt
    exact ⟨by dsimp only [pts]; linarith, by dsimp only [pts]; linarith⟩
  · intro i
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i.1
    have hi1 : (i : ℝ) < 2000 := by exact_mod_cast i.isLt
    have hfrac0 : (0 : ℝ) ≤ ((i : ℝ) + 1) / 2001 := by positivity
    have hfrac1 : ((i : ℝ) + 1) / 2001 ≤ 1 := by linarith
    refine ⟨?_, ?_⟩
    · dsimp only [ptsHist]
      nlinarith
    · dsimp only [ptsHist]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ.le) hfrac0

/-- Evaluation metric inequality: on any nonempty finite evaluation grid `evalPts : ι → ℝ`, any
predictor `pred : ι → ℝ` satisfies `ddeMAE ≤ ddeRMSE` against the exact delayed logistic
reference `logisticSol τ 5`. -/
theorem ddeMAE_logistic_le_ddeRMSE {ι : Type*} [Fintype ι] [Nonempty ι]
    (τ : ℝ) (evalPts : ι → ℝ) (pred : ι → ℝ) :
    ddeMAE pred (fun i ↦ logisticSol τ 5 (evalPts i)) ≤
      ddeRMSE pred (fun i ↦ logisticSol τ 5 (evalPts i)) :=
  ddeMAE_le_ddeRMSE pred fun i ↦ logisticSol τ 5 (evalPts i)

/-- Exact zero-error characterization for `ddeRMSE` against `logisticSol τ 5`. -/
theorem ddeRMSE_logistic_eq_zero_iff {ι : Type*} [Fintype ι]
    (τ : ℝ) (evalPts : ι → ℝ) (pred : ι → ℝ) :
    ddeRMSE pred (fun i ↦ logisticSol τ 5 (evalPts i)) = 0 ↔
      ∀ i, pred i = logisticSol τ 5 (evalPts i) := by
  rw [ddeRMSE_eq_zero_iff, funext_iff]

end SegmentedLogisticPINN

end SegmentedTrialPINN
