module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes G. Borgqvist, "Analytical
   characterisation of the Mi- and To-phases in HeMiTo dynamics: exponential growth and logistic
   saturation of toxic prion-like proteins", arXiv:2604.00871 (v1),
   https://arxiv.org/abs/2604.00871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00871.MiPhaseExponential
public import Papers.arxiv_2604_00871.ToPhaseLogistic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Witnesses, Figure Benchmarks, and Source-Errata Counterexamples

Non-vacuity witnesses on concrete nonlinear prion-like heterodimer models, numerical parameter
checks matching Figures 2 and 3 of Borgqvist (`arXiv:2604.00871v1`), and compiling counterexamples
on genuine intended-domain trajectories for the three statement discrepancies documented in
`README.md#formalization-notes`:

1. **Nonlinear model (`nonlinearConversionFn`, `nonlinear_intended_domain_witness`)**:
   the smooth rational conversion function `f(v) = 2 / (1 + v^2)` with parameters `c₁ = 3 / 2`,
   `c₂ = 1`, `ε = 1 / 2`, exhibiting both steady states `HSS = (3 / 2, 0)` (saddle) and
   `TSS = (1, 1)` (linearly stable node with `f'(1) = -1 < 0`), positive Mi-phase exponential
   growth (`λ = 1 / 5 > 0` at `u₀ = 3 / 4`, `v₀ = 1 / 2`), non-degenerate To-phase logistic
   parameters (`Ψ'(1) < 0`, `γ > 0`, `κ = 1`), and genuine Picard–Lindelöf solutions.
2. **Figures 2 and 3 parameter benchmark (`fig23_benchmark_witness`)**:
   exact verification at `c₁ = 1.75`, `c₂ = 0.70`, `u₀ = 1.00`, `v₀ = 0.05`, `f(v₀) = 1.80` of
   the healthy steady-state maximum `c₁ / c₂ = 2.50`, Mi-phase growth rate `λ = 0.80 > 0`, and
   quadratic discrepancy coefficient `1 / 32`.
3. **Compiling counterexamples to literal source statements
   (`erratum_eq21_missing_c2_counterexample`, `erratum_lemma1_pos_time_counterexample`,
   `erratum_theorem3_full2d_counterexample`)**:
   - Missing `c₂` factor in Eq. `\eqref{eq:u_He_increasing}` (Section 3.2, line 293).
   - Failure of exact `du/dτ = ε (v₂* - v f(v) / f(v₂*))` for `τ > 0` in Lemma 1
     (`\label{lemma:quasi}`, Eq. `\eqref{eq:u_TSS}`, lines 429–436) once `u(τ)` moves off `u₂*`.
   - Failure of `O(τ³)` logistic approximation for the unreduced 2D trajectory initialized at
     `u(0) = u₂*` in Theorem 3 (`\label{thm:logistic}`, Eq. `\eqref{eq:logistic}`, lines 503–510),
     where `v'_2D(0) - v'_log(0) = -45 / 49051 ≠ 0` whereas the reduced scalar QSSA trajectory
     satisfies `v_QSSA(τ) - v_log(τ) = O(τ³)`.

## Main declarations

- `Papers.«arxiv-2604.00871».nonlinearConversionFn`,
  `Papers.«arxiv-2604.00871».nonlinear_isStableToxicSteadyState`,
  `Papers.«arxiv-2604.00871».nonlinear_intended_domain_witness`.
- `Papers.«arxiv-2604.00871».fig23_benchmark_witness`.
- `Papers.«arxiv-2604.00871».erratum_eq21_missing_c2_counterexample`,
  `Papers.«arxiv-2604.00871».erratum_lemma1_pos_time_counterexample`,
  `Papers.«arxiv-2604.00871».erratum_theorem3_full2d_counterexample`.

## Source correspondence

- `2026_Borgqvist_HeMiTo_exponential_logistic_arxiv.tex`
  (`arXiv:2604.00871v1`):
  - Section 3.2, Fig. 2 caption (`\label{fig:matching}`, line 300) and Section 3.3, Fig. 3 caption
    (`\label{fig:exp_approx}`, line 399): `fig23_benchmark_witness`.
  - Section 3.2, Eq. `\eqref{eq:u_He_increasing}` (line 293):
    `erratum_eq21_missing_c2_counterexample`.
  - Section 3.4, Lemma 1 (`\label{lemma:quasi}`, Eq. `\eqref{eq:u_TSS}`, lines 423–448):
    `erratum_lemma1_pos_time_counterexample`.
  - Section 3.4, Theorem 3 (`\label{thm:logistic}`, Eq. `\eqref{eq:logistic}`, lines 500–527):
    `erratum_theorem3_full2d_counterexample`.

## Formalization notes

See `README.md#formalization-notes` for full mathematical discussion of the three discrepancies
demonstrated by `erratum_eq21_missing_c2_counterexample`, `erratum_lemma1_pos_time_counterexample`,
and `erratum_theorem3_full2d_counterexample`.
-/

public section

open Asymptotics Filter Set Topology

namespace Papers.arxiv_2604_00871

/-! ### 1. Nonlinear Intended-Domain Witness (`f(v) = 2 / (1 + v^2)`) -/

section IntendedDomainWitnesses

/-- Smooth, strictly positive, nonlinear decreasing conversion rate `f(v) = 2 / (1 + v^2)`. -/
noncomputable def nonlinearConversionFn (v : ℝ) : ℝ :=
  2 / (1 + v ^ 2)

theorem nonlinearConversionFn_def :
    nonlinearConversionFn = fun v ↦ 2 / (1 + v ^ 2) := by
  unfold nonlinearConversionFn; rfl

@[simp, grind =] theorem nonlinearConversionFn_apply (v : ℝ) :
    nonlinearConversionFn v = 2 / (1 + v ^ 2) := by
  unfold nonlinearConversionFn; rfl

/-- `nonlinearConversionFn` is `C^∞` on `ℝ`. -/
theorem contDiff_nonlinearConversionFn : ContDiff ℝ ⊤ nonlinearConversionFn := by
  rw [nonlinearConversionFn_def]
  refine contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) fun v ↦ ?_
  have hsq : 0 ≤ v ^ 2 := sq_nonneg v
  linarith

/-- Explicit derivative `f'(v) = -4 * v / (1 + v^2)^2` of `nonlinearConversionFn`. -/
theorem hasDerivAt_nonlinearConversionFn (v : ℝ) :
    HasDerivAt nonlinearConversionFn (-4 * v / (1 + v ^ 2) ^ 2) v := by
  have hden_pos : 0 < 1 + v ^ 2 := by
    have : 0 ≤ v ^ 2 := sq_nonneg v
    linarith
  have hd : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * v) v := by
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * v) v := by
      simpa using hasDerivAt_pow 2 v
    simpa using hp.const_add (1 : ℝ)
  refine ((hasDerivAt_const v (2 : ℝ)).div hd hden_pos.ne').congr_deriv ?_
  ring

/-- `deriv nonlinearConversionFn 1 = -1`. -/
theorem deriv_nonlinearConversionFn_one :
    deriv nonlinearConversionFn 1 = -1 := by
  rw [(hasDerivAt_nonlinearConversionFn 1).deriv]
  norm_num

/-- With `c₁ = 3 / 2`, `c₂ = 1`, `ε = 1 / 2`, and `f(v) = 2 / (1 + v^2)`, `v₂* = 1` satisfies the
linearly stable toxic steady-state conditions `IsStableToxicSteadyState` (Eqs. 5–8) with
strictly negative slope `f'(1) = -1 < 0`. -/
theorem nonlinear_isStableToxicSteadyState :
    IsStableToxicSteadyState (3 / 2) 1 (1 / 2) nonlinearConversionFn 1 := by
  refine ⟨⟨zero_lt_one, ?_, ?_⟩, fun v hv ↦ ?_, ?_, ?_⟩
  · simp [nonlinearConversionFn_apply]
  · simp only [nonlinearConversionFn_apply]
    norm_num
  · rw [stabilityBoundCurve_apply, nonlinearConversionFn_apply]
    have hv0 : 0 ≤ v := hv.1
    have hv1 : v < 1 := hv.2
    have hden1 : 0 < 3 / 2 - 1 / 2 * v := by linarith
    have hden2 : 0 < 1 + v ^ 2 := by
      have : 0 ≤ v ^ 2 := sq_nonneg v
      linarith
    rw [div_lt_div_iff₀ hden1 hden2]
    have hfac : 0 < (1 - v) * (2 + v) := by
      have h1 : 0 < 1 - v := by linarith
      have h2 : 0 < 2 + v := by linarith
      positivity
    nlinarith
  · rw [stabilityBoundCurve_apply, nonlinearConversionFn_apply]
    norm_num
  · rw [deriv_nonlinearConversionFn_one]
    norm_num

/-- Joint non-vacuity witness across all regimes of the paper on the genuine nonlinear system
`c₁ = 3 / 2`, `c₂ = 1`, `ε = 1 / 2`, `f(v) = 2 / (1 + v^2)`:
1. `HSS = (3 / 2, 0)` is a saddle (`det < 0`) and `TSS = (1, 1)` is linearly asymptotically stable.
2. In the Mi-phase at `(u₀, v₀) = (3 / 4, 1 / 2)`, `u_He` increases strictly to `3 / 2`,
   `u_Mi` decreases strictly from `3 / 2`, and the toxic growth rate is `λ = 1 / 5 > 0`.
3. In the To-phase at `TSS = (1, 1)`, `Ψ(1) = 0`, `Ψ'(1) < 0`, `γ(1) > 0`, and `κ(1) = 1`.
4. Genuine local solutions exist for both the 2D heterodimer ODE and the 1D QSSA ODE. -/
theorem nonlinear_intended_domain_witness :
    IsStableToxicSteadyState (3 / 2) 1 (1 / 2) nonlinearConversionFn 1 ∧
      (heterodimerJacobian 1 (1 / 2) nonlinearConversionFn ((3 / 2) / 1) 0).det < 0 ∧
      ODE.IsLocallyAsymptoticallyStable
        (heterodimerField (3 / 2) 1 (1 / 2) nonlinearConversionFn)
        (toxicSteadyState (3 / 2) 1 (1 / 2) nonlinearConversionFn 1) ∧
      toxicGrowthRate nonlinearConversionFn (3 / 4) (1 / 2) = 1 / 5 ∧
      0 < toxicGrowthRate nonlinearConversionFn (3 / 4) (1 / 2) ∧
      deriv (qssaPsi (3 / 2) 1 (1 / 2) nonlinearConversionFn) 1 < 0 ∧
      0 < logisticGrowthRate (3 / 2) 1 (1 / 2) nonlinearConversionFn 1 ∧
      logisticCarryingCapacity (3 / 2) 1 (1 / 2) nonlinearConversionFn 1 = 1 ∧
      (∃ u v : ℝ → ℝ, ∃ δ > (0 : ℝ),
        u 0 = 1 ∧ v 0 = 1 / 2 ∧
          IsHeterodimerSolOn (3 / 2) 1 (1 / 2) nonlinearConversionFn u v (Ioo (-δ) δ)) ∧
      (∃ v : ℝ → ℝ, ∃ δ > (0 : ℝ),
        v 0 = 9 / 10 ∧
          IsQssaToxicSolOn (3 / 2) 1 (1 / 2) nonlinearConversionFn v (Ioo (-δ) δ)) := by
  have hstab := nonlinear_isStableToxicSteadyState
  have hcd : ContDiff ℝ 1 nonlinearConversionFn := contDiff_nonlinearConversionFn.of_le le_top
  refine ⟨hstab, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact heterodimerJacobian_healthySteadyState_det_neg
      (by norm_num) zero_lt_one (by norm_num) hstab
  · exact isLocallyAsymptoticallyStable_toxicSteadyState
      zero_lt_one (by norm_num)
      ((hcd.differentiable one_ne_zero).differentiableAt) hstab
  · simp only [toxicGrowthRate_apply, nonlinearConversionFn_apply]
    norm_num
  · simp only [toxicGrowthRate_apply, nonlinearConversionFn_apply]
    norm_num
  · exact deriv_qssaPsi_tss_neg zero_lt_one (by norm_num)
      ((hcd.differentiable one_ne_zero).differentiableAt) hstab
  · rw [logisticGrowthRate_tss zero_lt_one (by norm_num) hstab.1]
    have hψ' := deriv_qssaPsi_tss_neg zero_lt_one (by norm_num)
      ((hcd.differentiable one_ne_zero).differentiableAt) hstab
    nlinarith
  · exact logisticCarryingCapacity_tss zero_lt_one (by norm_num) hstab.1
  · simpa using exists_local_heterodimerSol (3 / 2) 1 (1 / 2) 1 (1 / 2) 0 hcd
  · have hden : (1 : ℝ) + 1 / 2 * (9 / 10) * nonlinearConversionFn (9 / 10) ≠ 0 := by
      simp only [nonlinearConversionFn_apply]
      norm_num
    simpa using exists_local_qssaToxicSol (3 / 2) 1 (1 / 2) (9 / 10) 0 hcd hden

/-- Benchmark check on the exact numerical parameters from Figures 2 and 3 of Borgqvist
(`c₁ = 1.75`, `c₂ = 0.70`, `u₀ = 1.00`, `v₀ = 0.05`, `f(v₀) = 1.80`):
- healthy steady-state maximum `c₁ / c₂ = 5 / 2` (`2.50`),
- exponential growth rate `λ = 4 / 5` (`0.80 > 0`),
- quadratic discrepancy coefficient `(v₀ / 2) * (f(v₀) * (c₁ - c₂ * u₀) - λ^2) = 1 / 32`. -/
theorem fig23_benchmark_witness :
    let c₁ : ℝ := 175 / 100
    let c₂ : ℝ := 70 / 100
    let u₀ : ℝ := 1
    let v₀ : ℝ := 5 / 100
    let f : ℝ → ℝ := fun _ ↦ 180 / 100
    c₁ / c₂ = 5 / 2 ∧
      toxicGrowthRate f u₀ v₀ = 4 / 5 ∧
      0 < toxicGrowthRate f u₀ v₀ ∧
      (v₀ / 2) * (f v₀ * (c₁ - c₂ * u₀) - toxicGrowthRate f u₀ v₀ ^ 2) = 1 / 32 ∧
      ((fun τ ↦ innerToxic c₁ c₂ f u₀ v₀ τ - innerToxicExpApprox f u₀ v₀ τ) =O[𝓝 0]
        (fun τ ↦ τ ^ 2)) := by
  dsimp only
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · simp only [toxicGrowthRate_apply]; norm_num
  · simp only [toxicGrowthRate_apply]; norm_num
  · simp only [toxicGrowthRate_apply]; norm_num
  · exact innerToxic_sub_expApprox_isBigO (by norm_num) _ 1 (5 / 100)

end IntendedDomainWitnesses

/-! ### 2. Compiling Counterexamples for Source-Errata Discrepancies -/

section SourceErrataCounterexamples

/-- **Counterexample 1 (Section 3.2, Eq. `\eqref{eq:u_He_increasing}`, line 293)**:
Equation (21) writes `du_He/dτ = (c₁ / c₂ - u₀) * exp(-c₂ * τ)` without the front factor `c₂`.
For the standing biological parameters `c₁ = 3`, `c₂ = 2`, `u₀ = 1 / 2`
(`0 < u₀ < c₁ / c₂ = 3 / 2`), at `τ = 0` the true derivative `deriv (outerHealthy 3 2 (1 / 2)) 0`
equals `2`, whereas `(3 / 2 - 1 / 2) * exp(-2 * 0)` equals `1`. -/
theorem erratum_eq21_missing_c2_counterexample :
    (0 : ℝ) < 3 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 3 / 2 ∧
      deriv (outerHealthy 3 2 (1 / 2)) 0 = 2 ∧
      (3 / 2 - (1 / 2 : ℝ)) * Real.exp (-2 * 0) = 1 ∧
      deriv (outerHealthy 3 2 (1 / 2)) 0 ≠ (3 / 2 - (1 / 2 : ℝ)) * Real.exp (-2 * 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num, ?_⟩
  · rw [(hasDerivAt_outerHealthy_explicit (c₁ := 3) (c₂ := 2) (by norm_num) (1 / 2) 0).deriv]
    norm_num
  · rw [(hasDerivAt_outerHealthy_explicit (c₁ := 3) (c₂ := 2) (by norm_num) (1 / 2) 0).deriv]
    norm_num

/-- **Counterexample 2 (Section 3.4, Lemma 1 `\label{lemma:quasi}`, Eq. `\eqref{eq:u_TSS}`,
lines 429–436)**:
Lemma 1 states that when `u₀ = u₂*`, for all `τ ≥ 0`,
`du/dτ = ε * (v₂* - v * f(v) / f(v₂*))`.
On the genuine nonlinear system `c₁ = 3 / 2`, `c₂ = 1`, `ε = 1 / 2`, `f(v) = 2 / (1 + v^2)` with
linearly stable `TSS = (1, 1)`, any local solution `(u, v)` initialized at `u(0) = u₂* = 1` and
`v(0) = 1 / 2` satisfies the identity at `τ = 0` (`deriv u 0 = 1 / 10`), but for all sufficiently
small `τ > 0` we have `u(τ) > u₂*` and hence
`deriv u τ < ε * (v₂* - v(τ) * f(v(τ)) / f(v₂*))`. -/
theorem erratum_lemma1_pos_time_counterexample
    {u v : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsol : IsHeterodimerSolOn (3 / 2) 1 (1 / 2) nonlinearConversionFn u v (Ioo (-δ) δ))
    (hu0 : u 0 = toxicSteadyStateU nonlinearConversionFn 1)
    (hv0 : v 0 = 1 / 2) :
    ∃ δ₁ ∈ Ioc 0 δ, ∀ τ ∈ Ioo 0 δ₁,
      deriv u τ ≠
        (1 / 2 : ℝ) * (1 - v τ * nonlinearConversionFn (v τ) / nonlinearConversionFn 1) := by
  have hroot := nonlinear_isStableToxicSteadyState.1
  have hu0_val : u 0 = 1 := by
    rw [hu0, toxicSteadyStateU_apply, nonlinearConversionFn_apply]
    norm_num
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have h0_nhds : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds h0_mem
  have hu0_deriv : HasDerivAt u (1 / 10 : ℝ) 0 := by
    have hd := (hsol.hasDerivAt h0_nhds).1
    rw [hu0_val, hv0, healthyField_apply, nonlinearConversionFn_apply] at hd
    refine hd.congr_deriv ?_
    norm_num
  have hle_ioi : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] 0 :=
    nhdsWithin_mono 0 (fun _ hx ↦ ne_of_gt hx)
  have hslope : Tendsto (fun τ ↦ (u τ - u 0) / τ) (𝓝[>] 0) (𝓝 (1 / 10 : ℝ)) := by
    have hs := hu0_deriv.tendsto_slope_zero
    have heq : (fun τ : ℝ ↦ τ⁻¹ • (u (0 + τ) - u 0)) = (fun τ ↦ (u τ - u 0) / τ) := by
      ext τ
      rw [zero_add, smul_eq_mul, inv_mul_eq_div]
    rw [heq] at hs
    exact hs.mono_left hle_ioi
  have hev_gt : ∀ᶠ τ in 𝓝[>] 0, (0 : ℝ) < (u τ - u 0) / τ :=
    hslope.eventually (Ioi_mem_nhds (by norm_num))
  have hev_ioo : ∀ᶠ τ in 𝓝[>] 0, τ ∈ Ioo 0 δ :=
    Ioo_mem_nhdsGT hδ
  obtain ⟨δ₁, hδ₁_pos, hball⟩ :=
    Metric.nhds_basis_ball.mem_iff.mp (eventually_nhdsWithin_iff.mp (hev_gt.and hev_ioo))
  refine ⟨min δ₁ δ, ⟨lt_min hδ₁_pos hδ, min_le_right _ _⟩, fun τ hτ ↦ ?_⟩
  have hτ_ball : τ ∈ Metric.ball (0 : ℝ) δ₁ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ.1]
    exact lt_of_lt_of_le hτ.2 (min_le_left _ _)
  obtain ⟨hpos_q, hτ_Ioo⟩ := hball hτ_ball hτ.1
  have hu_gt : 1 < u τ := by
    have hmul : 0 < u τ - u 0 := (div_pos_iff_of_pos_right hτ.1).mp hpos_q
    linarith
  have hτ_nhds : Ioo (-δ) δ ∈ 𝓝 τ :=
    isOpen_Ioo.mem_nhds (Ioo_subset_Ioo (neg_lt_zero.mpr hδ).le le_rfl hτ_Ioo)
  have hdu : deriv u τ = healthyField (3 / 2) 1 (1 / 2) nonlinearConversionFn (u τ) (v τ) :=
    (hsol.hasDerivAt hτ_nhds).1.deriv
  rw [hdu, healthyField_eq_of_root (by norm_num) hroot]
  have hcoeff_pos : 0 < 1 + (1 / 2 : ℝ) * v τ * nonlinearConversionFn (v τ) := by
    rw [nonlinearConversionFn_apply]
    have hden : 0 < 1 + v τ ^ 2 := by have := sq_nonneg (v τ); linarith
    have hv_bound : -(1 : ℝ) ≤ v τ * (2 / (1 + v τ ^ 2)) := by
      rw [← mul_div_assoc, le_div_iff₀ hden]
      have hsq : 0 ≤ (v τ + 1) ^ 2 := sq_nonneg _
      nlinarith
    rw [mul_assoc]
    linarith
  have hu_diff_pos : 0 < u τ - toxicSteadyStateU nonlinearConversionFn 1 := by
    rw [toxicSteadyStateU_apply, nonlinearConversionFn_apply]
    norm_num
    linarith
  have hrest_pos :
      0 < (1 + (1 / 2 : ℝ) * v τ * nonlinearConversionFn (v τ)) *
        (u τ - toxicSteadyStateU nonlinearConversionFn 1) :=
    mul_pos hcoeff_pos hu_diff_pos
  linarith

/-- **Counterexample 3 (Section 3.4, Theorem 3 `\label{thm:logistic}`, Eq. `\eqref{eq:logistic}`,
lines 503–510)**:
Theorem 3 is stated for solutions `(u, v)` of the full 2D heterodimer system (Eqs. 1–3)
initialized at `u(0) = u₂*`, whereas the proof replaces `u(τ)` by the algebraic QSSA manifold
`u_QSSA(v) = c₁ / (c₂ + ε v f(v))` (Eq. 34). On the genuine nonlinear system `c₁ = 3 / 2`,
`c₂ = 1`, `ε = 1 / 2`, `f(v) = 2 / (1 + v^2)` with linearly stable `TSS = (1, 1)`, any 2D solution
`(u, v)` initialized at `u(0) = u₂* = 1` and `v(0) = 9 / 10` satisfies
`v'_2D(0) = 171 / 3620 ≠ 261 / 5420 = v'_log(0)`, so `v(τ) - v_log(τ)` is NOT `O(τ³)` as
`τ → 0` (unlike the reduced scalar QSSA solution, which satisfies `v_QSSA(τ) - v_log(τ) = O(τ³)`
by `qssaToxicSol_sub_logisticApprox_isBigO`). -/
theorem erratum_theorem3_full2d_counterexample
    {u v : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsol : IsHeterodimerSolOn (3 / 2) 1 (1 / 2) nonlinearConversionFn u v (Ioo (-δ) δ))
    (hu0 : u 0 = toxicSteadyStateU nonlinearConversionFn 1)
    (hv0 : v 0 = 9 / 10) :
    let γ := logisticGrowthRate (3 / 2) 1 (1 / 2) nonlinearConversionFn (9 / 10)
    let κ := logisticCarryingCapacity (3 / 2) 1 (1 / 2) nonlinearConversionFn (9 / 10)
    deriv v 0 = 171 / 3620 ∧
      deriv (logisticApprox γ κ (9 / 10)) 0 = 261 / 5420 ∧
      ¬ ((fun τ ↦ v τ - logisticApprox γ κ (9 / 10) τ) =O[𝓝 0] (fun τ ↦ τ ^ 3)) := by
  dsimp only
  set γ := logisticGrowthRate (3 / 2) 1 (1 / 2) nonlinearConversionFn (9 / 10)
  set κ := logisticCarryingCapacity (3 / 2) 1 (1 / 2) nonlinearConversionFn (9 / 10)
  have hcd : ContDiff ℝ 1 nonlinearConversionFn := contDiff_nonlinearConversionFn.of_le le_top
  have hdiff : DifferentiableAt ℝ nonlinearConversionFn (9 / 10) :=
    (hcd.differentiable one_ne_zero).differentiableAt
  have hden_pos : 0 < 1 + (1 / 2 : ℝ) * (9 / 10) * nonlinearConversionFn (9 / 10) := by
    rw [nonlinearConversionFn_apply]
    norm_num
  have hψ_val : qssaPsi (3 / 2) 1 (1 / 2) nonlinearConversionFn (9 / 10) = 29 / 271 := by
    rw [qssaPsi_apply, nonlinearConversionFn_apply]
    norm_num
  have hψ'_val : deriv (qssaPsi (3 / 2) 1 (1 / 2) nonlinearConversionFn) (9 / 10) =
      -84000 / 73441 := by
    rw [deriv_qssaPsi_eq hdiff hden_pos.ne', (hasDerivAt_nonlinearConversionFn (9 / 10)).deriv,
      nonlinearConversionFn_apply]
    norm_num
  have hψ'_ne : deriv (qssaPsi (3 / 2) 1 (1 / 2) nonlinearConversionFn) (9 / 10) ≠ 0 := by
    rw [hψ'_val]
    norm_num
  have hκ_val : κ = 83459 / 84000 := by
    dsimp [κ]
    rw [nonlinearConversionFn_apply, hψ'_val]
    norm_num
  have hκ_ne : κ ≠ 0 := by
    rw [hκ_val]
    norm_num
  have hu0_val : u 0 = 1 := by
    rw [hu0, toxicSteadyStateU_apply, nonlinearConversionFn_apply]
    norm_num
  have h0_nhds : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hv_deriv : HasDerivAt v (171 / 3620 : ℝ) 0 := by
    have hd := (hsol.hasDerivAt h0_nhds).2
    rw [hu0_val, hv0, toxicField_apply, nonlinearConversionFn_apply] at hd
    refine hd.congr_deriv ?_
    norm_num
  have hvLog_deriv : HasDerivAt (logisticApprox γ κ (9 / 10)) (261 / 5420 : ℝ) 0 := by
    have hden0 : 1 + ((κ - 9 / 10) / (9 / 10)) * Real.exp (-γ * 0) ≠ 0 := by
      rw [mul_zero, Real.exp_zero, mul_one, hκ_val]
      norm_num
    have hd := hasDerivAt_logisticApprox (γ := γ) (κ := κ) (v₀ := 9 / 10) (τ := 0) hκ_ne hden0
    refine hd.congr_deriv ?_
    rw [logisticApprox_zero hκ_ne (by norm_num),
      logisticField_eq_taylor hψ'_ne hκ_ne (9 / 10), sub_self, mul_zero, add_zero, hψ_val]
    norm_num
  refine ⟨hv_deriv.deriv, hvLog_deriv.deriv, ?_⟩
  intro hbigo
  have hdiff_deriv : HasDerivAt (fun τ ↦ v τ - logisticApprox γ κ (9 / 10) τ)
      (171 / 3620 - 261 / 5420 : ℝ) 0 := hv_deriv.sub hvLog_deriv
  have hdiff_zero : v 0 - logisticApprox γ κ (9 / 10) 0 = 0 := by
    rw [hv0, logisticApprox_zero hκ_ne (by norm_num), sub_self]
  have hle_ioi : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] 0 :=
    nhdsWithin_mono 0 (fun _ hx ↦ ne_of_gt hx)
  have hslope : Tendsto (fun τ ↦ (v τ - logisticApprox γ κ (9 / 10) τ) / τ)
      (𝓝[>] 0) (𝓝 (-45 / 49051 : ℝ)) := by
    have hs := hdiff_deriv.tendsto_slope_zero
    have heq : (fun τ : ℝ ↦ τ⁻¹ • ((v (0 + τ) - logisticApprox γ κ (9 / 10) (0 + τ)) -
        (v 0 - logisticApprox γ κ (9 / 10) 0))) =
        (fun τ ↦ (v τ - logisticApprox γ κ (9 / 10) τ) / τ) := by
      ext τ
      rw [zero_add, hdiff_zero, sub_zero, smul_eq_mul, inv_mul_eq_div]
    rw [heq] at hs
    have hval : (171 / 3620 - 261 / 5420 : ℝ) = -45 / 49051 := by norm_num
    rw [hval] at hs
    exact hs.mono_left hle_ioi
  obtain ⟨C, hC⟩ := hbigo.bound
  have hev_bound : ∀ᶠ τ in 𝓝[>] 0, |(v τ - logisticApprox γ κ (9 / 10) τ) / τ| ≤ C * τ ^ 2 := by
    filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with τ hτ hτ_pos
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hτ_pos] at hτ
    rw [abs_div, abs_of_pos hτ_pos, div_le_iff₀ hτ_pos]
    calc |v τ - logisticApprox γ κ (9 / 10) τ|
      _ ≤ C * τ ^ 3 := hτ
      _ = C * τ ^ 2 * τ := by ring
  obtain ⟨δ₂, hδ₂_pos, hball⟩ :=
    Metric.nhds_basis_ball.mem_iff.mp
      (eventually_nhdsWithin_iff.mp
        (hev_bound.and (hslope.eventually
          (Metric.ball_mem_nhds (-45 / 49051 : ℝ) (by norm_num : (0 : ℝ) < 1 / 5000)))))
  set τ₀ := min (δ₂ / 2) (1 / (3000 * (|C| + 1)))
  have hτ₀_pos : 0 < τ₀ := by
    dsimp [τ₀]
    positivity
  have hτ₀_lt : τ₀ < δ₂ :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₂_pos)
  have hτ₀_ball : τ₀ ∈ Metric.ball (0 : ℝ) δ₂ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ₀_pos]
    exact hτ₀_lt
  obtain ⟨hb0, hs0⟩ := hball hτ₀_ball hτ₀_pos
  rw [Real.dist_eq, abs_lt] at hs0
  have hτ₀_le1 : τ₀ ≤ 1 := by
    have hle := min_le_right (δ₂ / 2) (1 / (3000 * (|C| + 1)))
    have hsmall : 1 / (3000 * (|C| + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : 0 ≤ |C| := abs_nonneg C
      linarith
    exact le_trans hle hsmall
  have hτ₀_le_bound : τ₀ ≤ 1 / (3000 * (|C| + 1)) := min_le_right _ _
  have hC_sq : C * τ₀ ^ 2 ≤ 1 / 3000 := by
    have h1 : C * τ₀ ^ 2 ≤ |C| * τ₀ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg τ₀)
    have h2 : |C| * τ₀ ^ 2 ≤ (|C| + 1) * τ₀ := by
      calc |C| * τ₀ ^ 2 = (|C| * τ₀) * τ₀ := by ring
        _ ≤ ((|C| + 1) * 1) * τ₀ := by gcongr; linarith
        _ = (|C| + 1) * τ₀ := by ring
    have h3 : (|C| + 1) * τ₀ ≤ 1 / 3000 := by
      have hmul : 3000 * (|C| + 1) * τ₀ ≤ 1 := by
        calc 3000 * (|C| + 1) * τ₀
          _ ≤ 3000 * (|C| + 1) * (1 / (3000 * (|C| + 1))) :=
              mul_le_mul_of_nonneg_left hτ₀_le_bound (by positivity)
          _ = 1 := mul_one_div_cancel (by positivity)
      linarith
    linarith
  have habs_ge : (45 / 49051 : ℝ) - 1 / 5000 ≤ |(v τ₀ - logisticApprox γ κ (9 / 10) τ₀) / τ₀| := by
    have hneg_lt : (v τ₀ - logisticApprox γ κ (9 / 10) τ₀) / τ₀ < -45 / 49051 + 1 / 5000 := by
      linarith [hs0.2]
    have habs : -((v τ₀ - logisticApprox γ κ (9 / 10) τ₀) / τ₀) ≤
        |(v τ₀ - logisticApprox γ κ (9 / 10) τ₀) / τ₀| := neg_le_abs _
    linarith
  linarith

end SourceErrataCounterexamples

end Papers.arxiv_2604_00871
