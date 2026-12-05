module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter von Schultzendorff, Jakub Wiktor
   Both, Jan Martin Nordbotten, Tor Harald Sandve, "Efficient design of continuation methods for
   hyperbolic transport problems in porous media", arXiv:2603.10730,
   https://arxiv.org/abs/2603.10730. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.RootFinding.HomotopyContinuation.Basic
public import PaperLib.NumericalAnalysis.RootFinding.HomotopyContinuation.NewtonTraceability
public import Papers.arxiv_2603_10730.CoreyFlux

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Riemann Benchmark Configurations, Flow Comparisons, and Phase-Relabeling Symmetry

This module formalizes the numerical benchmark configurations, constitutive flow comparisons,
safeguarded Appleyard corrector updates, and exact phase-relabeling symmetry isomorphism for
one-dimensional two-phase Buckley--Leverett homotopy continuation (`arXiv:2603.10730v1`).

## Main declarations

* `RiemannBenchmarkCase`, `IsAdmissibleCase`, `case1`, `case2a`, `case2b`, `case2c`: parameter
  configurations for the four quadratic-Corey Riemann test problems and their admissibility.
* `benchmarkCells`, `benchmarkTimeStep`, `benchmarkMeshSize`, `riemannInitialSat`: spatial and
  temporal discretization constants and piecewise-constant half-domain Riemann initial profile.
* `appleyardSaturationUpdate`: Appleyard step-chopped and `[0, 1]`-clamped corrector update and
  its saturation-bound invariance.
* `omegaSmall`, `omegaOptimal`, `omegaLarge`: vanishing artificial diffusion strengths and their
  strict ordering.
* Analytical comparisons of linear relative permeability, quadratic Corey, lower convex hull, and
  upper concave hull fractional-flow functions across the four benchmark regimes, including
  opposite-side bending relative to the diagonal and endpoint degeneracy versus interior
  non-degeneracy.
* `phaseSwapCase`, `phaseSwapState`, `phaseSwapCurvePoint`: exact phase-relabeling symmetry
  isomorphism establishing residual anti-symmetry and invariance of arclength speed, total
  curvature, admissible predictor radius, and normalized convergence metrics.
-/

public section

namespace Papers.arxiv_2603_10730

noncomputable section

open PaperLib.NumericalAnalysis.HomotopyContinuation

/-! ### Riemann Benchmark Configurations and Safeguarded Corrector Setup -/

/-- Parameter specification `(M, S_L^0, S_R^0, S_i)` for a one-dimensional two-phase Riemann
problem with viscosity ratio `M` and constant initial saturations `S_R^0` on `[0, 1/2]` and
`S_L^0` on `[1/2, 1]`. -/
@[ext]
structure RiemannBenchmarkCase where
  /-- Mobility/viscosity ratio `M = μ_w / μ_n`. -/
  viscosityRatio : ℝ
  /-- Initial wetting saturation on the right half-domain `[1/2, 1]`. -/
  satLeft : ℝ
  /-- Initial wetting saturation on the left half-domain `[0, 1/2]`. -/
  satRight : ℝ
  /-- Inlet boundary wetting saturation at `x = 0`. -/
  satInlet : ℝ

/-- Physical admissibility of a Riemann benchmark configuration: positive viscosity ratio and
initial/inlet saturations lying in `[0, 1]`. -/
def IsAdmissibleCase (c : RiemannBenchmarkCase) : Prop :=
  0 < c.viscosityRatio ∧
    c.satLeft ∈ Set.Icc (0 : ℝ) 1 ∧
    c.satRight ∈ Set.Icc (0 : ℝ) 1 ∧
    c.satInlet ∈ Set.Icc (0 : ℝ) 1

theorem isAdmissibleCase_def (c : RiemannBenchmarkCase) :
    IsAdmissibleCase c ↔
      0 < c.viscosityRatio ∧
        c.satLeft ∈ Set.Icc (0 : ℝ) 1 ∧
        c.satRight ∈ Set.Icc (0 : ℝ) 1 ∧
        c.satInlet ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

@[simp]
theorem isAdmissibleCase_iff (c : RiemannBenchmarkCase) :
    IsAdmissibleCase c ↔
      0 < c.viscosityRatio ∧
        c.satLeft ∈ Set.Icc (0 : ℝ) 1 ∧
        c.satRight ∈ Set.Icc (0 : ℝ) 1 ∧
        c.satInlet ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- Unit-viscosity-ratio drainage Riemann benchmark (`M = 1, S_L^0 = 0, S_R^0 = 1, S_i = 0`). -/
def case1 : RiemannBenchmarkCase := ⟨1, 0, 1, 0⟩

/-- Unfavorable-mobility drainage Riemann benchmark (`M = 10, S_L^0 = 0, S_R^0 = 1, S_i = 0`). -/
def case2a : RiemannBenchmarkCase := ⟨10, 0, 1, 0⟩

/-- Degenerate imbibition Riemann benchmark (`M = 10, S_L^0 = 1, S_R^0 = 0, S_i = 1`). -/
def case2b : RiemannBenchmarkCase := ⟨10, 1, 0, 1⟩

/-- Non-degenerate imbibition Riemann benchmark
(`M = 10, S_L^0 = 0.8, S_R^0 = 0.2, S_i = 0.8`). -/
def case2c : RiemannBenchmarkCase := ⟨10, 4 / 5, 1 / 5, 4 / 5⟩

theorem case1_def : case1 = ⟨1, 0, 1, 0⟩ := by rw [case1]
theorem case2a_def : case2a = ⟨10, 0, 1, 0⟩ := by rw [case2a]
theorem case2b_def : case2b = ⟨10, 1, 0, 1⟩ := by rw [case2b]
theorem case2c_def : case2c = ⟨10, 4 / 5, 1 / 5, 4 / 5⟩ := by rw [case2c]

theorem isAdmissibleCase_case1 : IsAdmissibleCase case1 := by
  simp only [isAdmissibleCase_iff, case1, Set.mem_Icc]
  norm_num

theorem isAdmissibleCase_case2a : IsAdmissibleCase case2a := by
  simp only [isAdmissibleCase_iff, case2a, Set.mem_Icc]
  norm_num

theorem isAdmissibleCase_case2b : IsAdmissibleCase case2b := by
  simp only [isAdmissibleCase_iff, case2b, Set.mem_Icc]
  norm_num

theorem isAdmissibleCase_case2c : IsAdmissibleCase case2c := by
  simp only [isAdmissibleCase_iff, case2c, Set.mem_Icc]
  norm_num

/-- Number of spatial control volumes `N_K = 100` in the Riemann benchmark discretization. -/
def benchmarkCells : ℕ := 100

/-- Single backward-Euler time step size `τ^1 = 25` in the Riemann benchmark discretization. -/
def benchmarkTimeStep : ℝ := 25

/-- Uniform spatial mesh size `Δx = 1 / 100` on `[0, 1]` with `N_K = 100` cells. -/
def benchmarkMeshSize : ℝ := 1 / 100

theorem benchmarkCells_def : benchmarkCells = 100 := by rw [benchmarkCells]
theorem benchmarkTimeStep_def : benchmarkTimeStep = 25 := by rw [benchmarkTimeStep]
theorem benchmarkMeshSize_def : benchmarkMeshSize = 1 / 100 := by rw [benchmarkMeshSize]

theorem benchmarkCells_pos : 0 < benchmarkCells := by decide
theorem benchmarkTimeStep_pos : 0 < benchmarkTimeStep := by norm_num [benchmarkTimeStep]
theorem benchmarkMeshSize_pos : 0 < benchmarkMeshSize := by norm_num [benchmarkMeshSize]

theorem benchmarkCells_mul_benchmarkMeshSize :
    (benchmarkCells : ℝ) * benchmarkMeshSize = 1 := by
  norm_num [benchmarkCells, benchmarkMeshSize]

/-- Piecewise-constant Riemann initial cell saturation profile on `N` cells: `c.satRight` on
the first half (`2 * k < N`) and `c.satLeft` on the second half (`N ≤ 2 * k`). -/
def riemannInitialSat (c : RiemannBenchmarkCase) (N : ℕ) (k : Fin N) : ℝ :=
  if 2 * k.1 < N then c.satRight else c.satLeft

theorem riemannInitialSat_def (c : RiemannBenchmarkCase) (N : ℕ) (k : Fin N) :
    riemannInitialSat c N k = if 2 * k.1 < N then c.satRight else c.satLeft := by
  rw [riemannInitialSat]

theorem riemannInitialSat_of_lt_half (c : RiemannBenchmarkCase) {N : ℕ} {k : Fin N}
    (hk : 2 * k.1 < N) : riemannInitialSat c N k = c.satRight := by
  simp [riemannInitialSat_def, hk]

theorem riemannInitialSat_of_half_le (c : RiemannBenchmarkCase) {N : ℕ} {k : Fin N}
    (hk : N ≤ 2 * k.1) : riemannInitialSat c N k = c.satLeft := by
  simp [riemannInitialSat_def, not_lt.mpr hk]

/-- Every cell saturation of the Riemann initial profile lies in `[0, 1]` whenever the benchmark
case is admissible. -/
theorem riemannInitialSat_mem_Icc {c : RiemannBenchmarkCase} (hc : IsAdmissibleCase c)
    (N : ℕ) (k : Fin N) : riemannInitialSat c N k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [riemannInitialSat_def]
  split_ifs
  · exact hc.2.2.1
  · exact hc.2.1

/-- Appleyard step-chopped and `[0, 1]`-clamped Newton corrector update in cell `k`. -/
def appleyardSaturationUpdate {N : ℕ} (dMax : ℝ) (S delta : Fin N → ℝ) (k : Fin N) : ℝ :=
  safeguardedUpdate 0 1 dMax (S k) (delta k)

theorem appleyardSaturationUpdate_def {N : ℕ} (dMax : ℝ) (S delta : Fin N → ℝ) (k : Fin N) :
    appleyardSaturationUpdate dMax S delta k = safeguardedUpdate 0 1 dMax (S k) (delta k) := by
  rw [appleyardSaturationUpdate]

/-- Physical saturation-bound invariance: every Appleyard-damped and clamped corrector update
remains inside `[0, 1]` in every cell. -/
theorem appleyardSaturationUpdate_mem_Icc {N : ℕ} (dMax : ℝ) (S delta : Fin N → ℝ) (k : Fin N) :
    appleyardSaturationUpdate dMax S delta k ∈ Set.Icc (0 : ℝ) 1 :=
  safeguardedUpdate_mem_Icc zero_le_one dMax (S k) (delta k)

/-- Maximum per-iteration saturation change bound `|S_k^+ - S_k| ≤ dMax` when `S_k ∈ [0, 1]` and
`0 ≤ dMax`. -/
theorem abs_appleyardSaturationUpdate_sub_self_le {N : ℕ} {dMax : ℝ} (hd : 0 ≤ dMax)
    {S : Fin N → ℝ} (hS : ∀ k, S k ∈ Set.Icc (0 : ℝ) 1) (delta : Fin N → ℝ) (k : Fin N) :
    |appleyardSaturationUpdate dMax S delta k - S k| ≤ dMax :=
  abs_safeguardedUpdate_sub_self_le (hS k) hd (delta k)

/-- Small vanishing artificial diffusion strength `ω = 10⁻⁵`. -/
def omegaSmall : ℝ := 1e-5

/-- Intermediate vanishing artificial diffusion strength `ω = 2 × 10⁻³`. -/
def omegaOptimal : ℝ := 2e-3

/-- Large vanishing artificial diffusion strength `ω = 10⁻¹`. -/
def omegaLarge : ℝ := 1e-1

theorem omegaSmall_def : omegaSmall = 1e-5 := by rw [omegaSmall]
theorem omegaOptimal_def : omegaOptimal = 2e-3 := by rw [omegaOptimal]
theorem omegaLarge_def : omegaLarge = 1e-1 := by rw [omegaLarge]

/-- Strict positivity and ordering `0 < 10⁻⁵ < 2 × 10⁻³ < 10⁻¹` of the three vanishing diffusion
strengths. -/
theorem omega_strict_order :
    0 < omegaSmall ∧ omegaSmall < omegaOptimal ∧ omegaOptimal < omegaLarge := by
  norm_num [omegaSmall, omegaOptimal, omegaLarge]

/-! ### Analytical Comparison of Fractional-Flow Functions Across Benchmark Cases -/

private lemma welgeConcaveShockSat_eq_sqrt (M : ℝ) :
    welgeConcaveShockSat M = Real.sqrt (M / (1 + M)) := rfl

private lemma welgeConvexShockSat_eq_sub (M : ℝ) :
    welgeConvexShockSat M = 1 - welgeConcaveShockSat M⁻¹ := rfl

private lemma quadCoreyConcaveHull_eq_ite (M S : ℝ) :
    quadCoreyConcaveHull M S =
      if S ≤ welgeConcaveShockSat M then welgeConcaveShockSpeed M * S else quadCoreyFlux M S := rfl

private lemma quadCoreyConvexHull_eq_sub (M S : ℝ) :
    quadCoreyConvexHull M S = 1 - quadCoreyConcaveHull M⁻¹ (1 - S) := rfl

/-- For `case1` (`M = 1`), the linear relative permeability fractional flow reduces to the
identity `f_lin(S) = S`. -/
theorem case1_linearRelPermFlux (S : ℝ) :
    linearRelPermFlux case1.viscosityRatio S = S :=
  linearRelPermFlux_one_eq_id S

/-- For `case1` (`M = 1`), the unique interior inflection point of the quadratic Corey flux is
`S_infl = 1 / 2`. -/
theorem case1_quadCoreyInflection :
    quadCoreyInflection case1.viscosityRatio = 1 / 2 :=
  quadCoreyInflection_one

/-- For `case1` (`M = 1, S_i = 0 < S_R = 1`), the lower convex hull `quadCoreyConvexHull 1`
applies with Welge shock saturation `1 - √(1 / 2)`. -/
theorem case1_welgeConvexShockSat :
    case1.satInlet < case1.satRight ∧
      welgeConvexShockSat case1.viscosityRatio = 1 - Real.sqrt (1 / 2) := by
  refine ⟨by norm_num [case1], ?_⟩
  rw [case1_def, welgeConvexShockSat_eq_sub, welgeConcaveShockSat_eq_sqrt]
  norm_num

/-- Self-duality of the unit-viscosity-ratio quadratic Corey flux:
`1 - f_1(1 - S) = f_1(S)` for all `S ∈ ℝ`. -/
theorem case1_quadCoreyFlux_dual (S : ℝ) :
    1 - quadCoreyFlux case1.viscosityRatio (1 - S) = quadCoreyFlux case1.viscosityRatio S := by
  simpa [case1_def] using one_sub_quadCoreyFlux_one_sub (M := 1) zero_lt_one S

/-- For `case2a` (`M = 10, S_i = 0 < S_R = 1`), the lower convex hull applies with Welge shock
saturation `1 - √(1 / 11)` and shock speed `σ_s > 1`. -/
theorem case2a_convexHull_properties :
    case2a.satInlet < case2a.satRight ∧
      welgeConvexShockSat case2a.viscosityRatio = 1 - Real.sqrt (1 / 11) ∧
      1 < welgeConvexShockSpeed case2a.viscosityRatio := by
  have hMinv : (0 : ℝ) < (10 : ℝ)⁻¹ := by norm_num
  have hs_eq : welgeConcaveShockSat (10 : ℝ)⁻¹ = Real.sqrt (1 / 11) := by
    rw [welgeConcaveShockSat_eq_sqrt]
    norm_num
  refine ⟨by norm_num [case2a_def], ?_, ?_⟩
  · rw [case2a_def, welgeConvexShockSat_eq_sub, hs_eq]
  · change 1 < welgeConcaveShockSpeed (10 : ℝ)⁻¹
    rw [welgeConcaveShockSpeed_eq hMinv, hs_eq]
    have hs_pos : 0 < Real.sqrt (1 / 11) := Real.sqrt_pos.mpr (by norm_num)
    have hs_lt : Real.sqrt (1 / 11) < 1 := by rw [Real.sqrt_lt' zero_lt_one]; norm_num
    have hs_sq : Real.sqrt (1 / 11) ^ 2 = 1 / 11 := Real.sq_sqrt (by norm_num)
    rw [lt_div_iff₀ (by linarith)]
    nlinarith

/-- For `case2a` (`M = 10`), the linear relative permeability fractional flow is strictly
convex on `[0, 1]`. -/
theorem case2a_strictConvexOn_linearRelPermFlux :
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) (linearRelPermFlux case2a.viscosityRatio) :=
  strictConvexOn_linearRelPermFlux (by norm_num [case2a_def])

/-- For `case2b` (`M = 10, S_i = 1, S_R = 0`) and `case2c` (`M = 10, S_i = 0.8, S_R = 0.2`), the
upper concave hull `quadCoreyConcaveHull 10` applies (`S_R < S_i`) with identical Welge shock
saturation `√(10 / 11)`. -/
theorem case2b_case2c_concaveHull_properties :
    case2b.satRight < case2b.satInlet ∧
      case2c.satRight < case2c.satInlet ∧
      welgeConcaveShockSat case2b.viscosityRatio = Real.sqrt (10 / 11) ∧
      welgeConcaveShockSat case2c.viscosityRatio = Real.sqrt (10 / 11) := by
  refine ⟨by norm_num [case2b_def], by norm_num [case2c_def], ?_, ?_⟩ <;>
  · simp only [case2b_def, case2c_def]
    rw [welgeConcaveShockSat_eq_sqrt]
    norm_num

/-- Opposite-side bending at `M = 10` (Cases 2b and 2c): for every interior saturation
`S ∈ (0, 1)`, the linear-relative-permeability flux lies strictly below the diagonal `y = S`
whereas the upper concave hull lies strictly above `y = S`. -/
theorem linearRelPermFlux_lt_id_lt_quadCoreyConcaveHull_ten {S : ℝ} (hS : S ∈ Set.Ioo (0 : ℝ) 1) :
    linearRelPermFlux 10 S < S ∧ S < quadCoreyConcaveHull 10 S := by
  refine ⟨?_, ?_⟩
  · rw [linearRelPermFlux_def]
    exact div_lt_self hS.1 (by linarith [hS.2])
  · have hs_eq : welgeConcaveShockSat 10 = Real.sqrt (10 / 11) := by
      rw [welgeConcaveShockSat_eq_sqrt]; norm_num
    have hs_sq : Real.sqrt (10 / 11) ^ 2 = 10 / 11 := Real.sq_sqrt (by norm_num)
    have hs_pos : 0 < Real.sqrt (10 / 11) := Real.sqrt_pos.mpr (by norm_num)
    have hs_lt : Real.sqrt (10 / 11) < 1 := by rw [Real.sqrt_lt' zero_lt_one]; norm_num
    rw [quadCoreyConcaveHull_eq_ite]
    split_ifs with hle
    · rw [welgeConcaveShockSpeed_eq (by norm_num : (0 : ℝ) < 10), hs_eq]
      have hspeed : 1 < Real.sqrt (10 / 11) / (2 * 10 * (1 - Real.sqrt (10 / 11))) := by
        rw [lt_div_iff₀ (by linarith)]; nlinarith
      nlinarith [hS.1]
    · rw [hs_eq] at hle
      push Not at hle
      rw [quadCoreyFlux_def, lt_div_iff₀ (quadCoreyFlux_denom_pos (by norm_num) S)]
      have hS_gt : 10 / 11 < S := by nlinarith
      have hpos3 : 0 < S * (1 - S) * (11 * S - 10) :=
        mul_pos (mul_pos hS.1 (sub_pos.mpr hS.2)) (by linarith)
      linarith [show S ^ 2 - S * (S ^ 2 + 10 * (1 - S) ^ 2) =
        S * (1 - S) * (11 * S - 10) by ring]

/-- Interior non-degeneracy of `case2c`: `f'(S_R^0) = f'(0.2) > 0` for `M = 10`, contrasting with
endpoint degeneracy `f'(0) = f'(1) = 0` in `case1`, `case2a`, and `case2b`. -/
theorem case2c_nondegenerate_vs_endpoint_degenerate :
    0 < deriv (quadCoreyFlux case2c.viscosityRatio) case2c.satRight ∧
      deriv (quadCoreyFlux case1.viscosityRatio) case1.satLeft = 0 ∧
      deriv (quadCoreyFlux case2a.viscosityRatio) case2a.satLeft = 0 ∧
      deriv (quadCoreyFlux case2b.viscosityRatio) case2b.satRight = 0 ∧
      deriv (quadCoreyFlux case2b.viscosityRatio) case2b.satLeft = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact deriv_quadCoreyFlux_pos (by norm_num [case2c_def])
      ⟨by norm_num [case2c_def], by norm_num [case2c_def]⟩
  · exact deriv_quadCoreyFlux_zero (by norm_num [case1_def])
  · exact deriv_quadCoreyFlux_zero (by norm_num [case2a_def])
  · exact deriv_quadCoreyFlux_zero (by norm_num [case2b_def])
  · exact deriv_quadCoreyFlux_one (by norm_num [case2b_def])

/-! ### Exact Phase-Relabeling Symmetry Isomorphism -/

/-- Phase-relabeling involution `(M, S_L^0, S_R^0, S_i) ↦ (M⁻¹, 1 - S_L^0, 1 - S_R^0, 1 - S_i)`
exchanging wetting and non-wetting phases in a Riemann benchmark problem. -/
def phaseSwapCase (c : RiemannBenchmarkCase) : RiemannBenchmarkCase :=
  ⟨c.viscosityRatio⁻¹, 1 - c.satLeft, 1 - c.satRight, 1 - c.satInlet⟩

/-- Phase-relabeling involution `S ↦ 1 - S` on discrete cell-saturation vectors. -/
def phaseSwapState {N : ℕ} (S : Fin N → ℝ) : Fin N → ℝ :=
  fun k ↦ 1 - S k

/-- Phase-relabeling affine isometry `(S, λ) ↦ (1 - S, λ)` on continuation curve points in
`WithLp 2 ((Fin N → ℝ) × ℝ)`. -/
def phaseSwapCurvePoint {N : ℕ} (q : WithLp 2 ((Fin N → ℝ) × ℝ)) :
    WithLp 2 ((Fin N → ℝ) × ℝ) :=
  WithLp.toLp 2 (phaseSwapState (WithLp.ofLp q).1, (WithLp.ofLp q).2)

theorem phaseSwapCase_def (c : RiemannBenchmarkCase) :
    phaseSwapCase c = ⟨c.viscosityRatio⁻¹, 1 - c.satLeft, 1 - c.satRight, 1 - c.satInlet⟩ := by
  rw [phaseSwapCase]

theorem phaseSwapState_def {N : ℕ} (S : Fin N → ℝ) (k : Fin N) :
    phaseSwapState S k = 1 - S k := by
  rw [phaseSwapState]

theorem phaseSwapCurvePoint_def {N : ℕ} (q : WithLp 2 ((Fin N → ℝ) × ℝ)) :
    phaseSwapCurvePoint q =
      WithLp.toLp 2 (phaseSwapState (WithLp.ofLp q).1, (WithLp.ofLp q).2) := by
  rw [phaseSwapCurvePoint]

@[simp]
theorem phaseSwapCase_involutive (c : RiemannBenchmarkCase) :
    phaseSwapCase (phaseSwapCase c) = c := by
  ext <;> simp [phaseSwapCase_def]

@[simp]
theorem phaseSwapState_involutive {N : ℕ} (S : Fin N → ℝ) :
    phaseSwapState (phaseSwapState S) = S := by
  ext k; simp [phaseSwapState_def]

@[simp]
theorem phaseSwapCurvePoint_involutive {N : ℕ} (q : WithLp 2 ((Fin N → ℝ) × ℝ)) :
    phaseSwapCurvePoint (phaseSwapCurvePoint q) = q := by
  apply WithLp.ofLp_injective
  ext <;> simp [phaseSwapCurvePoint_def]

/-- Phase relabeling preserves physical admissibility of Riemann benchmark cases. -/
theorem isAdmissibleCase_phaseSwapCase {c : RiemannBenchmarkCase} (hc : IsAdmissibleCase c) :
    IsAdmissibleCase (phaseSwapCase c) := by
  rcases hc with ⟨hM, hL, hR, hi⟩
  refine ⟨inv_pos.mpr hM, ?_, ?_, ?_⟩
  · exact ⟨sub_nonneg.mpr hL.2, sub_le_self 1 hL.1⟩
  · exact ⟨sub_nonneg.mpr hR.2, sub_le_self 1 hR.1⟩
  · exact ⟨sub_nonneg.mpr hi.2, sub_le_self 1 hi.1⟩

/-- Phase relabeling commutes with constructing the piecewise-constant Riemann initial profile. -/
theorem riemannInitialSat_phaseSwapCase (c : RiemannBenchmarkCase) (N : ℕ) (k : Fin N) :
    riemannInitialSat (phaseSwapCase c) N k = phaseSwapState (riemannInitialSat c N) k := by
  simp only [riemannInitialSat_def, phaseSwapCase_def, phaseSwapState_def]
  split_ifs <;> rfl

/-- Phase relabeling maps `case2a` (`M = 10, S_L^0 = 0, S_R^0 = 1, S_i = 0`) to the symmetric
Riemann problem `(M = 0.1, S_L^0 = 1, S_R^0 = 0, S_i = 1)`. -/
theorem phaseSwapCase_case2a :
    phaseSwapCase case2a = ⟨1 / 10, 1, 0, 1⟩ := by
  ext <;> norm_num [phaseSwapCase_def, case2a_def]

/-- Phase-relabeling duality for linear relative permeability fractional flow on `[0, 1]`:
`1 - f_{lin, M}(1 - S) = f_{lin, M⁻¹}(S)`. -/
theorem one_sub_linearRelPermFlux_one_sub {M : ℝ} (hM : 0 < M)
    {S : ℝ} (hS : S ∈ Set.Icc (0 : ℝ) 1) :
    1 - linearRelPermFlux M (1 - S) = linearRelPermFlux M⁻¹ S := by
  rw [linearRelPermFlux_eq_coreyFlux, linearRelPermFlux_eq_coreyFlux]
  exact one_sub_coreyFlux_one_sub zero_lt_one zero_lt_one hM hS

/-- Phase-relabeling duality exchanging the lower convex hull at viscosity ratio `M` and the
upper concave hull at `M⁻¹`. -/
theorem one_sub_quadCoreyConvexHull_one_sub (M S : ℝ) :
    1 - quadCoreyConvexHull M (1 - S) = quadCoreyConcaveHull M⁻¹ S := by
  rw [quadCoreyConvexHull_eq_sub, sub_sub_cancel, sub_sub_cancel]

/-- Phase-relabeling duality exchanging the upper concave hull at viscosity ratio `M` and the
lower convex hull at `M⁻¹`. -/
theorem one_sub_quadCoreyConcaveHull_one_sub (M S : ℝ) :
    1 - quadCoreyConcaveHull M (1 - S) = quadCoreyConvexHull M⁻¹ S := by
  rw [quadCoreyConvexHull_eq_sub, inv_inv]

/-- General upwind CCFVM cell-residual anti-symmetry under phase relabeling `S ↦ 1 - S` for any
flux pair `(f, f_swap)` satisfying `1 - f (1 - u) = f_swap u`. -/
theorem upwindResidual_phaseSwap_of_dual {f f_swap : ℝ → ℝ}
    (hdual : ∀ u : ℝ, 1 - f (1 - u) = f_swap u) (s_k s_prev s_up tau dx : ℝ) :
    ((1 - s_k) - (1 - s_prev)) / tau + (f_swap (1 - s_k) - f_swap (1 - s_up)) / dx =
      -((s_k - s_prev) / tau + (f s_k - f s_up) / dx) := by
  have h1 : f_swap (1 - s_k) = 1 - f s_k := by
    simpa [sub_sub_cancel] using (hdual (1 - s_k)).symm
  have h2 : f_swap (1 - s_up) = 1 - f s_up := by
    simpa [sub_sub_cancel] using (hdual (1 - s_up)).symm
  rw [h1, h2]
  ring

/-- Exact upwind CCFVM residual anti-symmetry under phase relabeling for the quadratic Corey
fractional flow (`f_M` ↔ `f_{M⁻¹}`). -/
theorem upwindResidual_phaseSwap_quadCoreyFlux {M : ℝ} (hM : 0 < M) {N : ℕ}
    (S S_prev : Fin N → ℝ) (k : Fin N) (S_up tau dx : ℝ) :
    ((1 - S k) - (1 - S_prev k)) / tau +
        (quadCoreyFlux M⁻¹ (1 - S k) - quadCoreyFlux M⁻¹ (1 - S_up)) / dx =
      -((S k - S_prev k) / tau + (quadCoreyFlux M (S k) - quadCoreyFlux M S_up) / dx) :=
  upwindResidual_phaseSwap_of_dual (one_sub_quadCoreyFlux_one_sub hM) (S k) (S_prev k) S_up tau dx

/-- Exact upwind CCFVM residual anti-symmetry under phase relabeling for the linear relative
permeability fractional flow (`f_{lin, M}` ↔ `f_{lin, M⁻¹}`) on `[0, 1]`. -/
theorem upwindResidual_phaseSwap_linearRelPermFlux {M : ℝ} (hM : 0 < M) {N : ℕ}
    {S : Fin N → ℝ} (hS : ∀ j, S j ∈ Set.Icc (0 : ℝ) 1) (S_prev : Fin N → ℝ) (k : Fin N)
    {S_up : ℝ} (hSup : S_up ∈ Set.Icc (0 : ℝ) 1) (tau dx : ℝ) :
    ((1 - S k) - (1 - S_prev k)) / tau +
        (linearRelPermFlux M⁻¹ (1 - S k) - linearRelPermFlux M⁻¹ (1 - S_up)) / dx =
      -((S k - S_prev k) / tau +
        (linearRelPermFlux M (S k) - linearRelPermFlux M S_up) / dx) := by
  have h1 : linearRelPermFlux M⁻¹ (1 - S k) = 1 - linearRelPermFlux M (S k) := by
    have h1S : 1 - S k ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (hS k).2, sub_le_self 1 (hS k).1⟩
    simpa [sub_sub_cancel] using (one_sub_linearRelPermFlux_one_sub hM h1S).symm
  have h2 : linearRelPermFlux M⁻¹ (1 - S_up) = 1 - linearRelPermFlux M S_up := by
    have h1u : 1 - S_up ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hSup.2, sub_le_self 1 hSup.1⟩
    simpa [sub_sub_cancel] using (one_sub_linearRelPermFlux_one_sub hM h1u).symm
  rw [h1, h2]
  ring

/-- Exact upwind CCFVM residual anti-symmetry under phase relabeling pairing the lower convex
hull at `M` with the upper concave hull at `M⁻¹`. -/
theorem upwindResidual_phaseSwap_hull (M : ℝ) {N : ℕ}
    (S S_prev : Fin N → ℝ) (k : Fin N) (S_up tau dx : ℝ) :
    ((1 - S k) - (1 - S_prev k)) / tau +
        (quadCoreyConcaveHull M⁻¹ (1 - S k) - quadCoreyConcaveHull M⁻¹ (1 - S_up)) / dx =
      -((S k - S_prev k) / tau +
        (quadCoreyConvexHull M (S k) - quadCoreyConvexHull M S_up) / dx) :=
  upwindResidual_phaseSwap_of_dual (one_sub_quadCoreyConvexHull_one_sub M)
    (S k) (S_prev k) S_up tau dx

/-- Linear isometry equivalence `(δS, δλ) ↦ (-δS, δλ)` underlying the phase-relabeling affine
isometry on `WithLp 2 ((Fin N → ℝ) × ℝ)`. -/
def phaseSwapLinearIsometry (N : ℕ) :
    WithLp 2 ((Fin N → ℝ) × ℝ) ≃ₗᵢ[ℝ] WithLp 2 ((Fin N → ℝ) × ℝ) where
  toFun v := WithLp.toLp 2 (-(WithLp.ofLp v).1, (WithLp.ofLp v).2)
  invFun v := WithLp.toLp 2 (-(WithLp.ofLp v).1, (WithLp.ofLp v).2)
  map_add' u v := by
    apply WithLp.ofLp_injective
    ext <;> simp [add_comm]
  map_smul' r v := by
    apply WithLp.ofLp_injective
    ext <;> simp
  left_inv v := by
    apply WithLp.ofLp_injective
    ext <;> simp
  right_inv v := by
    apply WithLp.ofLp_injective
    ext <;> simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simp

/-- Decomposition of `phaseSwapCurvePoint` as the translation by `(1, 0)` followed by the linear
isometry `phaseSwapLinearIsometry N`. -/
theorem phaseSwapCurvePoint_eq_add_linearIsometry {N : ℕ} (q : WithLp 2 ((Fin N → ℝ) × ℝ)) :
    phaseSwapCurvePoint q =
      WithLp.toLp 2 (fun _ ↦ (1 : ℝ), (0 : ℝ)) +
        (phaseSwapLinearIsometry N).toContinuousLinearEquiv q := by
  apply WithLp.ofLp_injective
  ext i <;> simp [phaseSwapCurvePoint, phaseSwapState, phaseSwapLinearIsometry, sub_eq_add_neg]

/-- Differentiability of a continuation curve `q : ℝ → WithLp 2 ((Fin N → ℝ) × ℝ)` at `s` is
preserved equivalently under `phaseSwapCurvePoint`. -/
theorem differentiableAt_phaseSwapCurvePoint_comp_iff {N : ℕ}
    (q : ℝ → WithLp 2 ((Fin N → ℝ) × ℝ)) (s : ℝ) :
    DifferentiableAt ℝ (phaseSwapCurvePoint ∘ q) s ↔ DifferentiableAt ℝ q s := by
  let L := (phaseSwapLinearIsometry N).toContinuousLinearEquiv
  have hfun : (phaseSwapCurvePoint ∘ q) =
      fun t ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ), (0 : ℝ)) + L (q t) := by
    ext t
    exact phaseSwapCurvePoint_eq_add_linearIsometry (q t)
  rw [hfun]
  constructor
  · intro h
    have hL : DifferentiableAt ℝ (fun t ↦ L (q t)) s := by
      simpa using h.const_sub (WithLp.toLp 2 (fun _ ↦ (1 : ℝ), (0 : ℝ)))
    have hcomp : DifferentiableAt ℝ (L.symm ∘ fun t ↦ L (q t)) s :=
      L.symm.differentiableAt.comp s hL
    have heq : (L.symm ∘ fun t ↦ L (q t)) = q := funext fun t ↦ L.symm_apply_apply (q t)
    rwa [heq] at hcomp
  · intro h
    exact (L.differentiableAt.comp s h).const_add _

/-- First derivative along `phaseSwapCurvePoint ∘ q` transforms equivariantly via
`phaseSwapLinearIsometry N` for every curve `q` and parameter `s`. -/
theorem deriv_phaseSwapCurvePoint_comp {N : ℕ}
    (q : ℝ → WithLp 2 ((Fin N → ℝ) × ℝ)) (s : ℝ) :
    deriv (phaseSwapCurvePoint ∘ q) s =
      (phaseSwapLinearIsometry N).toContinuousLinearEquiv (deriv q s) := by
  let L := (phaseSwapLinearIsometry N).toContinuousLinearEquiv
  by_cases hq : DifferentiableAt ℝ q s
  · have hfun : (phaseSwapCurvePoint ∘ q) =
        fun t ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ), (0 : ℝ)) + L (q t) := by
      ext t
      exact phaseSwapCurvePoint_eq_add_linearIsometry (q t)
    have hd : HasDerivAt (phaseSwapCurvePoint ∘ q) (L (deriv q s)) s := by
      rw [hfun]
      exact (L.hasFDerivAt.comp_hasDerivAt s hq.hasDerivAt).const_add _
    exact hd.deriv
  · have hq' : ¬ DifferentiableAt ℝ (phaseSwapCurvePoint ∘ q) s :=
      mt (differentiableAt_phaseSwapCurvePoint_comp_iff q s).mp hq
    rw [deriv_zero_of_not_differentiableAt hq', deriv_zero_of_not_differentiableAt hq, map_zero]

/-- Second derivative along `phaseSwapCurvePoint ∘ q` transforms equivariantly via
`phaseSwapLinearIsometry N` for every curve `q` and parameter `s`. -/
theorem deriv_deriv_phaseSwapCurvePoint_comp {N : ℕ}
    (q : ℝ → WithLp 2 ((Fin N → ℝ) × ℝ)) (s : ℝ) :
    deriv (deriv (phaseSwapCurvePoint ∘ q)) s =
      (phaseSwapLinearIsometry N).toContinuousLinearEquiv (deriv (deriv q) s) := by
  let L := (phaseSwapLinearIsometry N).toContinuousLinearEquiv
  have h1 : deriv (phaseSwapCurvePoint ∘ q) = fun t ↦ L (deriv q t) :=
    funext (deriv_phaseSwapCurvePoint_comp q)
  rw [h1]
  by_cases hdq : DifferentiableAt ℝ (deriv q) s
  · exact (L.hasFDerivAt.comp_hasDerivAt s hdq.hasDerivAt).deriv
  · have hdq' : ¬ DifferentiableAt ℝ (fun t ↦ L (deriv q t)) s := by
      intro h
      have hcomp : DifferentiableAt ℝ (L.symm ∘ fun t ↦ L (deriv q t)) s :=
        L.symm.differentiableAt.comp s h
      have heq : (L.symm ∘ fun t ↦ L (deriv q t)) = deriv q :=
        funext fun t ↦ L.symm_apply_apply (deriv q t)
      exact hdq (heq ▸ hcomp)
    rw [deriv_zero_of_not_differentiableAt hdq', deriv_zero_of_not_differentiableAt hdq, map_zero]

/-- Exact invariance of unit-speed arclength parameterization under `phaseSwapCurvePoint`. -/
theorem isUnitSpeedOn_phaseSwapCurvePoint_comp_iff {N : ℕ}
    (q : ℝ → WithLp 2 ((Fin N → ℝ) × ℝ)) (I : Set ℝ) :
    IsUnitSpeedOn (phaseSwapCurvePoint ∘ q) I ↔ IsUnitSpeedOn q I := by
  simp only [isUnitSpeedOn_def, differentiableAt_phaseSwapCurvePoint_comp_iff,
    deriv_phaseSwapCurvePoint_comp, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.norm_map]

/-- Exact invariance of total continuation curve curvature `κ(s)` under `phaseSwapCurvePoint`. -/
theorem curveCurvature_phaseSwapCurvePoint_comp {N : ℕ}
    (q : ℝ → WithLp 2 ((Fin N → ℝ) × ℝ)) (s : ℝ) :
    curveCurvature (phaseSwapCurvePoint ∘ q) s = curveCurvature q s := by
  rw [curveCurvature_def, curveCurvature_def, deriv_deriv_phaseSwapCurvePoint_comp]
  exact (phaseSwapLinearIsometry N).norm_map _

/-- Exact equivariance of the first-order Euler tangent predictor under `phaseSwapCurvePoint`. -/
theorem tangentPredictor_phaseSwapCurvePoint_comp {N : ℕ}
    (q : ℝ → WithLp 2 ((Fin N → ℝ) × ℝ)) (s γ : ℝ) :
    tangentPredictor (phaseSwapCurvePoint ∘ q) s γ =
      phaseSwapCurvePoint (tangentPredictor q s γ) := by
  rw [tangentPredictor_def, tangentPredictor_def, Function.comp_apply,
    deriv_phaseSwapCurvePoint_comp, phaseSwapCurvePoint_eq_add_linearIsometry (q s),
    phaseSwapCurvePoint_eq_add_linearIsometry (q s + γ • deriv q s), map_add, map_smul]
  abel

/-- Exact invariance of the longest admissible tangent predictor step size `r(s)` under
`phaseSwapCurvePoint` for any phase-symmetric corrector convergence criterion. -/
theorem maxPredictorStep_phaseSwapCurvePoint_comp {N : ℕ}
    (conv : WithLp 2 ((Fin N → ℝ) × ℝ) → Prop)
    (hconv : ∀ p, conv (phaseSwapCurvePoint p) ↔ conv p)
    (q : ℝ → WithLp 2 ((Fin N → ℝ) × ℝ)) (s rMax : ℝ) :
    maxPredictorStep (fun γ ↦ conv (tangentPredictor (phaseSwapCurvePoint ∘ q) s γ)) rMax =
      maxPredictorStep (fun γ ↦ conv (tangentPredictor q s γ)) rMax := by
  have hpred :
      (fun γ ↦ conv (tangentPredictor (phaseSwapCurvePoint ∘ q) s γ)) =
        fun γ ↦ conv (tangentPredictor q s γ) := by
    ext γ
    rw [tangentPredictor_phaseSwapCurvePoint_comp, hconv]
  rw [hpred]

/-- Exact invariance of the normalized convergence metric `r̃(s) = r(s) |λ̇(s)| / λ(s)` under
`phaseSwapCurvePoint`. -/
theorem normalizedConvMetric_phaseSwapCurvePoint_comp {N : ℕ}
    (conv : WithLp 2 ((Fin N → ℝ) × ℝ) → Prop)
    (hconv : ∀ p, conv (phaseSwapCurvePoint p) ↔ conv p)
    (q : ℝ → WithLp 2 ((Fin N → ℝ) × ℝ)) (s rMax : ℝ) :
    normalizedConvMetric
        (maxPredictorStep (fun γ ↦ conv (tangentPredictor (phaseSwapCurvePoint ∘ q) s γ)) rMax)
        (WithLp.ofLp (phaseSwapCurvePoint (q s))).2
        (deriv (fun t ↦ (WithLp.ofLp (phaseSwapCurvePoint (q t))).2) s) =
      normalizedConvMetric
        (maxPredictorStep (fun γ ↦ conv (tangentPredictor q s γ)) rMax)
        (WithLp.ofLp (q s)).2
        (deriv (fun t ↦ (WithLp.ofLp (q t)).2) s) := by
  have hlam :
      (fun t ↦ (WithLp.ofLp (phaseSwapCurvePoint (q t))).2) =
        fun t ↦ (WithLp.ofLp (q t)).2 := by
    ext t
    rfl
  rw [maxPredictorStep_phaseSwapCurvePoint_comp conv hconv q s rMax, hlam]
  rfl

end

end Papers.arxiv_2603_10730
