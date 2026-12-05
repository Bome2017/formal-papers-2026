module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McBride, Pratik Khandagale, Cristina
   Garcia-Cardona, Yen Ting Lin, "Wasserstein Gradient Flows and Forward-Only Diffusion Are Not
   Enough for Multimodal Sampling", arXiv:2610.02081 (v1), https://arxiv.org/abs/2610.02081v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Discretized Fokker–Planck Operator, Reversibility, and Discrete Spectral Mixing

Finite-volume / upwind discretization of the one-dimensional Fokker–Planck operator on `[-L, L]`
with reflective boundaries, its continuous-time Markov generator structure, detailed balance,
unique stationary distribution, weighted Dirichlet form, diagonal similarity to a real symmetric
tridiagonal matrix, real nonpositive spectrum, simple zero eigenvalue, and discrete eigenfunction
expansion under standard Lean axioms.

## Main declarations

* `gridStep`, `gridPoint`, `leftRate`, `rightRate`, `gridDrift`,
  `leftRate_and_rightRate_pos_iff`, `leftRate_and_rightRate_nonneg_iff`.
* `discreteFPO`, interior/boundary/off-tridiagonal entry lemmas, `sum_col_discreteFPO`,
  `sum_discreteFPO_trajectory_eq`, `mulVec_discreteFPO_const_drift_interior`.
* `discreteStationaryWeight`, `discreteStationaryDist`, `discreteWeightedInner`,
  `detailedBalance_discreteStationaryDist`, `discreteFPO_mulVec_stationaryDist`,
  `discreteWeightedInner_discreteFPO_stationaryDist`.
* `discreteSymmetrizedFPO`, `isSymm_discreteSymmetrizedFPO`, `discreteFPO_mulVec_eq_zero_iff`,
  `complex_eigenvalue_im_eq_zero_and_re_nonpos_of_discreteFPO`, `discreteSpectralMixingTime`,
  `discreteEigenExpansion`, `discreteFPOEigenvalues`, `discreteFPOEigenbasis`, `discreteFPOCoeffs`,
  `discreteFPOEigenvalues_zero_and_spectral_gap`, `discreteEigenExpansion_weighted_dist_le`.

## Source correspondence

Corresponds to `neurips_2026.tex`:
* Appendix C (`\label{app:discretization}`, lines 885–911): uniform grid on `[-L, L]`, rates
  `l_j, r_j`, score drift `v_j`,
  discretized matrix `L^\dagger` with reflective boundaries, and mass conservation.
* Section 2.2 (`\label{sec:spectral}`, Footnote 2 line 242, `\label{eq:eigenExpansion}` lines
  244–248, 252) and Section 3.2 (line 295): weighted `\ell^2(\pi^{-1})` symmetry, symmetrization,
  real nonpositive spectrum, stationary mode, `T_{\mathrm{mix}} = |\lambda_1|^{-1}`, and decay.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2610_02081

/-! ### 1. Uniform Grid on `[-L, L]` and Transition Rates -/

/-- Uniform mesh spacing `\Delta = 2L / (N - 1)` on `[-L, L]` with `N` grid points. -/
def gridStep (L : ℝ) (N : ℕ) : ℝ := 2 * L / ((N : ℝ) - 1)

theorem gridStep_def (L : ℝ) (N : ℕ) : gridStep L N = 2 * L / ((N : ℝ) - 1) := rfl

@[simp, grind =]
theorem gridStep_zero_left (N : ℕ) : gridStep 0 N = 0 := by simp [gridStep_def]

/-- For `0 < L` and `2 ≤ N`, the uniform mesh spacing `gridStep L N` is strictly positive. -/
theorem gridStep_pos {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 2 ≤ N) : 0 < gridStep L N := by
  have hN' : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  exact div_pos (by linarith) (by linarith)

/-- For `L ≠ 0` and `2 ≤ N`, the uniform mesh spacing `gridStep L N` is nonzero. -/
theorem gridStep_ne_zero {L : ℝ} {N : ℕ} (hL : L ≠ 0) (hN : 2 ≤ N) : gridStep L N ≠ 0 := by
  have hN' : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  exact div_ne_zero (mul_ne_zero two_ne_zero hL) (by linarith)

/-- The `i`-th uniform grid point `x_i = -L + i \Delta` on `[-L, L]` (`0`-indexed `i : Fin N`). -/
def gridPoint (L : ℝ) (N : ℕ) (i : Fin N) : ℝ := -L + (i.1 : ℝ) * gridStep L N

theorem gridPoint_def (L : ℝ) (N : ℕ) :
    gridPoint L N = fun i : Fin N ↦ -L + (i.1 : ℝ) * gridStep L N := rfl

@[simp, grind =]
theorem gridPoint_apply (L : ℝ) (N : ℕ) (i : Fin N) :
    gridPoint L N i = -L + (i.1 : ℝ) * gridStep L N := rfl

/-- Left endpoint of the uniform grid: `x_0 = -L`. -/
theorem gridPoint_zero (L : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    gridPoint L N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩ = -L := by simp

/-- Right endpoint of the uniform grid for `2 ≤ N`: `x_{N-1} = L`. -/
theorem gridPoint_last (L : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    gridPoint L N ⟨N - 1, by omega⟩ = L := by
  rw [gridPoint_apply, gridStep_def]
  have hN1 : 1 ≤ N := by omega
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    simpa only [Nat.cast_one] using (Nat.cast_sub hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - (1 : ℕ))
  rw [hsub, mul_div_cancel₀ _ (by linarith)]; ring

/-- Adjacent uniform grid points are separated by `gridStep L N`. -/
theorem gridPoint_succ_sub (L : ℝ) {N k : ℕ} (hk : k + 1 < N) :
    gridPoint L N ⟨k + 1, hk⟩ - gridPoint L N ⟨k, by omega⟩ = gridStep L N := by
  simp only [gridPoint_apply, Nat.cast_add, Nat.cast_one]; ring

/-- For `0 < L` and `2 ≤ N`, `gridPoint L N` is strictly increasing on `Fin N`. -/
theorem strictMono_gridPoint {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 2 ≤ N) :
    StrictMono (gridPoint L N) := fun i j hij ↦ by
  simp only [gridPoint_apply]
  linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij : (i.1 : ℝ) < j.1) (gridStep_pos hL hN)]

/-- Every uniform grid point lies in `[-L, L]` when `0 < L` and `2 ≤ N`. -/
theorem gridPoint_mem_Icc {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 2 ≤ N) (i : Fin N) :
    gridPoint L N i ∈ Set.Icc (-L) L := by
  have hmono := (strictMono_gridPoint hL hN).monotone
  have hiN : i.1 < N := i.2
  have h0 : (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩ : Fin N) ≤ i :=
    Fin.le_def.mpr (Nat.zero_le i.1)
  have hlast : i ≤ (⟨N - 1, by omega⟩ : Fin N) := Fin.le_def.mpr (by dsimp; omega)
  exact ⟨by simpa only [gridPoint_zero L hN] using hmono h0,
    by simpa only [gridPoint_last L hN] using hmono hlast⟩

/-- Left transition rate `l_j = 1 / \Delta^2 - v_j / (2 \Delta)` at grid node `j`. -/
def leftRate (Δ v_j : ℝ) : ℝ := 1 / Δ ^ 2 - v_j / (2 * Δ)

theorem leftRate_def (Δ v_j : ℝ) : leftRate Δ v_j = 1 / Δ ^ 2 - v_j / (2 * Δ) := rfl

@[simp, grind =]
theorem leftRate_zero_drift (Δ : ℝ) : leftRate Δ 0 = 1 / Δ ^ 2 := by simp [leftRate_def]

/-- Right transition rate `r_j = 1 / \Delta^2 + v_j / (2 \Delta)` at grid node `j`. -/
def rightRate (Δ v_j : ℝ) : ℝ := 1 / Δ ^ 2 + v_j / (2 * Δ)

theorem rightRate_def (Δ v_j : ℝ) : rightRate Δ v_j = 1 / Δ ^ 2 + v_j / (2 * Δ) := rfl

@[simp, grind =]
theorem rightRate_zero_drift (Δ : ℝ) : rightRate Δ 0 = 1 / Δ ^ 2 := by simp [rightRate_def]

/-- Score drift `v_j = \frac{\mathrm{d}}{\mathrm{d}x} \log \nu(x_j)` at `gridPoint L N j`. -/
def gridDrift (ν : ℝ → ℝ) (L : ℝ) (N : ℕ) (j : Fin N) : ℝ :=
  deriv (fun x ↦ Real.log (ν x)) (gridPoint L N j)

theorem gridDrift_def (ν : ℝ → ℝ) (L : ℝ) (N : ℕ) :
    gridDrift ν L N = fun j : Fin N ↦ deriv (fun x ↦ Real.log (ν x)) (gridPoint L N j) := rfl

@[simp, grind =]
theorem gridDrift_apply (ν : ℝ → ℝ) (L : ℝ) (N : ℕ) (j : Fin N) :
    gridDrift ν L N j = deriv (fun x ↦ Real.log (ν x)) (gridPoint L N j) := rfl

/-- When `\nu` is differentiable and nonzero at `gridPoint L N j`, `gridDrift = \nu' / \nu`. -/
theorem gridDrift_eq_deriv_div {ν : ℝ → ℝ} {L : ℝ} {N : ℕ} {j : Fin N}
    (hν : DifferentiableAt ℝ ν (gridPoint L N j)) (hne : ν (gridPoint L N j) ≠ 0) :
    gridDrift ν L N j = deriv ν (gridPoint L N j) / ν (gridPoint L N j) :=
  (hν.hasDerivAt.log hne).deriv

/-- Sum of left and right transition rates at any node equals `2 / \Delta^2`. -/
@[simp, grind =]
theorem leftRate_add_rightRate (Δ v_j : ℝ) :
    leftRate Δ v_j + rightRate Δ v_j = 2 / Δ ^ 2 := by rw [leftRate_def, rightRate_def]; ring

/-- Difference of right and left transition rates equals `v_j / \Delta` when `\Delta ≠ 0`. -/
theorem rightRate_sub_leftRate {Δ : ℝ} (hΔ : Δ ≠ 0) (v_j : ℝ) :
    rightRate Δ v_j - leftRate Δ v_j = v_j / Δ := by
  rw [rightRate_def, leftRate_def, eq_div_iff hΔ]; field_simp [hΔ]; ring

/-- Strict positivity of `leftRate Δ v_j` for `0 < Δ`. -/
theorem leftRate_pos_iff {Δ : ℝ} (hΔ : 0 < Δ) (v_j : ℝ) :
    0 < leftRate Δ v_j ↔ v_j * Δ < 2 := by
  have h2 : 0 < 2 * Δ ^ 2 := by positivity
  have hkey : leftRate Δ v_j = (2 - v_j * Δ) / (2 * Δ ^ 2) := by
    rw [leftRate_def]; field_simp [hΔ.ne']
  rw [hkey, div_pos_iff_of_pos_right h2]; constructor <;> intro h <;> linarith

/-- Strict positivity of `rightRate Δ v_j` for `0 < Δ`. -/
theorem rightRate_pos_iff {Δ : ℝ} (hΔ : 0 < Δ) (v_j : ℝ) :
    0 < rightRate Δ v_j ↔ -2 < v_j * Δ := by
  have h2 : 0 < 2 * Δ ^ 2 := by positivity
  have hkey : rightRate Δ v_j = (2 + v_j * Δ) / (2 * Δ ^ 2) := by
    rw [rightRate_def]; field_simp [hΔ.ne']
  rw [hkey, div_pos_iff_of_pos_right h2]; constructor <;> intro h <;> linarith

/-- Nonnegativity of `leftRate Δ v_j` for `0 < Δ`. -/
theorem leftRate_nonneg_iff {Δ : ℝ} (hΔ : 0 < Δ) (v_j : ℝ) :
    0 ≤ leftRate Δ v_j ↔ v_j * Δ ≤ 2 := by
  have h2 : 0 < 2 * Δ ^ 2 := by positivity
  have hkey : leftRate Δ v_j = (2 - v_j * Δ) / (2 * Δ ^ 2) := by
    rw [leftRate_def]; field_simp [hΔ.ne']
  rw [hkey, div_nonneg_iff]
  exact ⟨fun h ↦ by rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith, fun h ↦ Or.inl ⟨by linarith, h2.le⟩⟩

/-- Nonnegativity of `rightRate Δ v_j` for `0 < Δ`. -/
theorem rightRate_nonneg_iff {Δ : ℝ} (hΔ : 0 < Δ) (v_j : ℝ) :
    0 ≤ rightRate Δ v_j ↔ -2 ≤ v_j * Δ := by
  have h2 : 0 < 2 * Δ ^ 2 := by positivity
  have hkey : rightRate Δ v_j = (2 + v_j * Δ) / (2 * Δ ^ 2) := by
    rw [rightRate_def]; field_simp [hΔ.ne']
  rw [hkey, div_nonneg_iff]
  exact ⟨fun h ↦ by rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith, fun h ↦ Or.inl ⟨by linarith, h2.le⟩⟩

/-- Exact Péclet mesh condition for simultaneous strict positivity of `leftRate` and `rightRate`. -/
theorem leftRate_and_rightRate_pos_iff {Δ : ℝ} (hΔ : 0 < Δ) (v_j : ℝ) :
    (0 < leftRate Δ v_j ∧ 0 < rightRate Δ v_j) ↔ |v_j| * Δ < 2 := by
  rw [leftRate_pos_iff hΔ, rightRate_pos_iff hΔ, ← abs_of_pos hΔ, ← abs_mul, abs_lt, and_comm]
  simp only [abs_of_pos hΔ]

/-- Exact Péclet mesh condition for simultaneous nonnegativity of `leftRate` and `rightRate`. -/
theorem leftRate_and_rightRate_nonneg_iff {Δ : ℝ} (hΔ : 0 < Δ) (v_j : ℝ) :
    (0 ≤ leftRate Δ v_j ∧ 0 ≤ rightRate Δ v_j) ↔ |v_j| * Δ ≤ 2 := by
  rw [leftRate_nonneg_iff hΔ, rightRate_nonneg_iff hΔ, ← abs_of_pos hΔ, ← abs_mul, abs_le, and_comm]
  simp only [abs_of_pos hΔ]

/-! ### 2. Discretized Fokker–Planck Matrix `discreteFPO` -/

/-- The `N × N` finite-volume discretized Fokker–Planck matrix `L^\dagger` with reflective boundary
conditions at indices `0` and `N - 1` (and `0` in the degenerate case `N ≤ 1`). -/
def discreteFPO (N : ℕ) (Δ : ℝ) (v : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  if N ≤ 1 then 0
  else Matrix.of fun i j ↦
    if j.1 = 0 then
      if i.1 = 0 then -rightRate Δ (v j) else if i.1 = 1 then rightRate Δ (v j) else 0
    else if j.1 + 1 = N then
      if i.1 + 1 = j.1 then leftRate Δ (v j) else if i.1 = j.1 then -leftRate Δ (v j) else 0
    else
      if i.1 + 1 = j.1 then leftRate Δ (v j)
      else if i.1 = j.1 then -(leftRate Δ (v j) + rightRate Δ (v j))
      else if i.1 = j.1 + 1 then rightRate Δ (v j) else 0

theorem discreteFPO_def (N : ℕ) (Δ : ℝ) (v : Fin N → ℝ) :
    discreteFPO N Δ v =
      if N ≤ 1 then 0
      else Matrix.of fun i j ↦
        if j.1 = 0 then
          if i.1 = 0 then -rightRate Δ (v j) else if i.1 = 1 then rightRate Δ (v j) else 0
        else if j.1 + 1 = N then
          if i.1 + 1 = j.1 then leftRate Δ (v j) else if i.1 = j.1 then -leftRate Δ (v j) else 0
        else
          if i.1 + 1 = j.1 then leftRate Δ (v j)
          else if i.1 = j.1 then -(leftRate Δ (v j) + rightRate Δ (v j))
          else if i.1 = j.1 + 1 then rightRate Δ (v j) else 0 := rfl

@[simp, grind =]
theorem discreteFPO_apply (N : ℕ) (Δ : ℝ) (v : Fin N → ℝ) (i j : Fin N) :
    discreteFPO N Δ v i j =
      if N ≤ 1 then 0
      else if j.1 = 0 then
        if i.1 = 0 then -rightRate Δ (v j) else if i.1 = 1 then rightRate Δ (v j) else 0
      else if j.1 + 1 = N then
        if i.1 + 1 = j.1 then leftRate Δ (v j) else if i.1 = j.1 then -leftRate Δ (v j) else 0
      else
        if i.1 + 1 = j.1 then leftRate Δ (v j)
        else if i.1 = j.1 then -(leftRate Δ (v j) + rightRate Δ (v j))
        else if i.1 = j.1 + 1 then rightRate Δ (v j) else 0 := by
  rw [discreteFPO_def]
  by_cases hN : N ≤ 1 <;> simp [hN]

theorem discreteFPO_of_le_one {N : ℕ} (hN : N ≤ 1) (Δ : ℝ) (v : Fin N → ℝ) :
    discreteFPO N Δ v = 0 := by
  ext i j; simp [discreteFPO_apply, hN]

/-- Unified rate-balance formula for every entry of `discreteFPO N Δ v`, valid for all `N : ℕ`. -/
private theorem discreteFPO_eq_rate_balance (N : ℕ) (Δ : ℝ) (v : Fin N → ℝ) (i j : Fin N) :
    discreteFPO N Δ v i j =
      (if i.1 + 1 = j.1 then leftRate Δ (v j) else 0) +
      (if i.1 = j.1 + 1 then rightRate Δ (v j) else 0) -
      (if i = j then
        (if 0 < j.1 then leftRate Δ (v j) else 0) +
        (if j.1 + 1 < N then rightRate Δ (v j) else 0)
       else 0) := by
  have hi : i.1 < N := i.2
  have hj : j.1 < N := j.2
  have hij_iff : (i = j) ↔ (i.1 = j.1) := Fin.ext_iff
  rw [discreteFPO_apply]; simp only [hij_iff]
  split_ifs <;> try (exfalso; omega)
  all_goals ring

/-- Upper-bidiagonal entry (`i + 1 = j`) of `discreteFPO` at any column `j`. -/
theorem discreteFPO_of_add_one_eq {N : ℕ} (Δ : ℝ) (v : Fin N → ℝ) {i j : Fin N}
    (hij : i.1 + 1 = j.1) : discreteFPO N Δ v i j = leftRate Δ (v j) := by
  rw [discreteFPO_eq_rate_balance]
  have hij_iff : (i = j) ↔ (i.1 = j.1) := Fin.ext_iff
  simp only [hij_iff]; split_ifs <;> try (exfalso; omega)
  ring

/-- Lower-bidiagonal entry (`i = j + 1`) of `discreteFPO` at any column `j`. -/
theorem discreteFPO_of_eq_add_one {N : ℕ} (Δ : ℝ) (v : Fin N → ℝ) {i j : Fin N}
    (hij : i.1 = j.1 + 1) : discreteFPO N Δ v i j = rightRate Δ (v j) := by
  rw [discreteFPO_eq_rate_balance]
  have hij_iff : (i = j) ↔ (i.1 = j.1) := Fin.ext_iff
  simp only [hij_iff]; split_ifs <;> try (exfalso; omega)
  ring

/-- Interior superdiagonal entry (`i.1 + 1 = j.1`) for `0 < j.1`, `j.1 + 1 < N`. -/
theorem discreteFPO_interior_subdiag {N : ℕ} (hN : 2 ≤ N) (Δ : ℝ) (v : Fin N → ℝ)
    {i j : Fin N} (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (hij : i.1 + 1 = j.1) :
    discreteFPO N Δ v i j = leftRate Δ (v j) := by
  have hjN' : j.1 + 1 ≠ N := ne_of_lt hjN
  rw [discreteFPO_apply]; split_ifs <;> first | rfl | (exfalso; omega)

/-- Interior diagonal entry (`i = j`) for `0 < j.1`, `j.1 + 1 < N`. -/
theorem discreteFPO_interior_diag {N : ℕ} (hN : 2 ≤ N) (Δ : ℝ) (v : Fin N → ℝ)
    {i j : Fin N} (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (hij : i = j) :
    discreteFPO N Δ v i j = -(leftRate Δ (v j) + rightRate Δ (v j)) := by
  subst hij; rw [discreteFPO_apply]; split_ifs <;> first | rfl | (exfalso; omega)

/-- Interior subdiagonal entry (`i.1 = j.1 + 1`) for `0 < j.1`, `j.1 + 1 < N`. -/
theorem discreteFPO_interior_superdiag {N : ℕ} (hN : 2 ≤ N) (Δ : ℝ) (v : Fin N → ℝ)
    {i j : Fin N} (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (hij : i.1 = j.1 + 1) :
    discreteFPO N Δ v i j = rightRate Δ (v j) := by
  rw [discreteFPO_apply]; split_ifs <;> first | rfl | (exfalso; omega)

/-- Left reflective boundary diagonal entry (`j.1 = 0`, `i.1 = 0`) when `2 ≤ N`. -/
theorem discreteFPO_left_boundary_diag {N : ℕ} (hN : 2 ≤ N) (Δ : ℝ) (v : Fin N → ℝ)
    {i j : Fin N} (hj : j.1 = 0) (hi : i.1 = 0) :
    discreteFPO N Δ v i j = -rightRate Δ (v j) := by
  rw [discreteFPO_apply]; split_ifs <;> first | rfl | (exfalso; omega)

/-- Left reflective boundary subdiagonal entry (`j.1 = 0`, `i.1 = 1`) when `2 ≤ N`. -/
theorem discreteFPO_left_boundary_sub {N : ℕ} (hN : 2 ≤ N) (Δ : ℝ) (v : Fin N → ℝ)
    {i j : Fin N} (hj : j.1 = 0) (hi : i.1 = 1) :
    discreteFPO N Δ v i j = rightRate Δ (v j) := by
  rw [discreteFPO_apply]; split_ifs <;> first | rfl | (exfalso; omega)

/-- Right reflective boundary superdiagonal entry (`j.1 = N - 1`, `i.1 = N - 2`) when `2 ≤ N`. -/
theorem discreteFPO_right_boundary_super {N : ℕ} (hN : 2 ≤ N) (Δ : ℝ) (v : Fin N → ℝ)
    {i j : Fin N} (hj : j.1 = N - 1) (hi : i.1 = N - 2) :
    discreteFPO N Δ v i j = leftRate Δ (v j) := by
  rw [discreteFPO_apply]; split_ifs <;> first | rfl | (exfalso; omega)

/-- Right reflective boundary diagonal entry (`j.1 = N - 1`, `i.1 = N - 1`) when `2 ≤ N`. -/
theorem discreteFPO_right_boundary_diag {N : ℕ} (hN : 2 ≤ N) (Δ : ℝ) (v : Fin N → ℝ)
    {i j : Fin N} (hj : j.1 = N - 1) (hi : i.1 = N - 1) :
    discreteFPO N Δ v i j = -leftRate Δ (v j) := by
  rw [discreteFPO_apply]; split_ifs <;> first | rfl | (exfalso; omega)

/-- Entries of `discreteFPO` strictly outside the tridiagonal band vanish. -/
theorem discreteFPO_eq_zero_of_dist_gt_one {N : ℕ} (Δ : ℝ) (v : Fin N → ℝ) {i j : Fin N}
    (hdist : 1 < |(i.1 : ℤ) - (j.1 : ℤ)|) :
    discreteFPO N Δ v i j = 0 := by
  rw [lt_abs] at hdist; rw [discreteFPO_eq_rate_balance]
  have h1 : ¬ (i.1 + 1 = j.1) := by omega
  have h2 : ¬ (i.1 = j.1 + 1) := by omega
  have h3 : i ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
  simp only [h1, h2, h3, ↓reduceIte, add_zero, sub_zero]

/-! ### 3. Probability Mass Conservation, Markov Q-Matrix Structure, and Consistency -/

/-- Edge probability flux `J_m(u) = r_m u_m - l_{m+1} u_{m+1}` across edge `(m, m + 1)`. -/
private def discreteEdgeFlux {N : ℕ} (Δ : ℝ) (v u : Fin N → ℝ) (m : Fin (N - 1)) : ℝ :=
  rightRate Δ (v ⟨m.1, by omega⟩) * u ⟨m.1, by omega⟩ -
    leftRate Δ (v ⟨m.1 + 1, by omega⟩) * u ⟨m.1 + 1, by omega⟩

private lemma sum_ite_val_add_one_eq {N : ℕ} (f : Fin N → ℝ) (k : ℕ) :
    (∑ j : Fin N, if k + 1 = j.1 then f j else 0) =
      if hk : k + 1 < N then f ⟨k + 1, hk⟩ else 0 := by
  split_ifs with hk
  · have hiff : ∀ j : Fin N, (k + 1 = j.1) ↔ j = ⟨k + 1, hk⟩ := fun j ↦ by
      rw [Fin.ext_iff]; exact eq_comm
    simp_rw [hiff]; simp
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hjN : j.1 < N := j.2
    have hne : k + 1 ≠ j.1 := by omega
    simp [hne]

private lemma sum_ite_eq_val_add_one {N : ℕ} (f : Fin N → ℝ) (k : ℕ) :
    (∑ j : Fin N, if k = j.1 + 1 then f j else 0) =
      if hk : 0 < k ∧ k < N + 1 then f ⟨k - 1, by omega⟩ else 0 := by
  split_ifs with hk
  · have hiff : ∀ j : Fin N, (k = j.1 + 1) ↔ j = ⟨k - 1, by omega⟩ := fun j ↦ by
      rw [Fin.ext_iff]; dsimp; omega
    simp_rw [hiff]; simp
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hjN : j.1 < N := j.2
    have hne : k ≠ j.1 + 1 := fun h ↦ hk ⟨by omega, by omega⟩
    simp [hne]

/-- Discrete divergence decomposition: `(L^\dagger u)_i = J_{i-1}(u) - J_i(u)`. -/
private theorem mulVec_discreteFPO_eq_flux_diff {N : ℕ} (Δ : ℝ) (v u : Fin N → ℝ) (i : Fin N) :
    (discreteFPO N Δ v *ᵥ u) i =
      (if h1 : 0 < i.1 then discreteEdgeFlux Δ v u ⟨i.1 - 1, by omega⟩ else 0) -
        (if h2 : i.1 + 1 < N then discreteEdgeFlux Δ v u ⟨i.1, by omega⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin N, discreteFPO N Δ v i j * u j =
      (if i.1 + 1 = j.1 then leftRate Δ (v j) * u j else 0) +
      (if i.1 = j.1 + 1 then rightRate Δ (v j) * u j else 0) -
      (if i = j then
        ((if 0 < j.1 then leftRate Δ (v j) else 0) +
          (if j.1 + 1 < N then rightRate Δ (v j) else 0)) * u j
       else 0) := fun j ↦ by
    rw [discreteFPO_eq_rate_balance]; split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_ite_val_add_one_eq (fun j ↦ leftRate Δ (v j) * u j) i.1,
    sum_ite_eq_val_add_one (fun j ↦ rightRate Δ (v j) * u j) i.1]
  have hdiag : (∑ j : Fin N, if i = j then
      ((if 0 < j.1 then leftRate Δ (v j) else 0) +
        (if j.1 + 1 < N then rightRate Δ (v j) else 0)) * u j else 0) =
      ((if 0 < i.1 then leftRate Δ (v i) else 0) +
        (if i.1 + 1 < N then rightRate Δ (v i) else 0)) * u i := by simp
  rw [hdiag]
  have hiN1 : i.1 < N + 1 := Nat.lt_trans i.2 (Nat.lt_succ_self N)
  by_cases h1 : 0 < i.1 <;> by_cases h2 : i.1 + 1 < N
  · have hmk : (⟨i.1 - 1 + 1, by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
    simp only [h1, h2, hiN1, and_self, ↓reduceDIte, ↓reduceIte, discreteEdgeFlux, hmk]; ring
  · have hmk : (⟨i.1 - 1 + 1, by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
    simp only [h1, h2, hiN1, and_self, ↓reduceDIte, ↓reduceIte, discreteEdgeFlux, hmk]; ring
  · simp only [h1, h2, false_and, ↓reduceDIte, ↓reduceIte, discreteEdgeFlux]; ring
  · simp only [h1, h2, false_and, ↓reduceDIte, ↓reduceIte]; ring

/-- Discrete summation-by-parts identity for `discreteFPO N Δ v *ᵥ u` against `\varphi`. -/
private theorem sum_mulVec_discreteFPO_mul {N : ℕ} (Δ : ℝ) (v u φ : Fin N → ℝ) :
    ∑ i : Fin N, (discreteFPO N Δ v *ᵥ u) i * φ i =
      ∑ m : Fin (N - 1),
        discreteEdgeFlux Δ v u m * (φ ⟨m.1 + 1, by omega⟩ - φ ⟨m.1, by omega⟩) := by
  have hstep : ∀ i : Fin N, (discreteFPO N Δ v *ᵥ u) i * φ i =
      (if h1 : 0 < i.1 then discreteEdgeFlux Δ v u ⟨i.1 - 1, by omega⟩ * φ i else 0) -
      (if h2 : i.1 + 1 < N then discreteEdgeFlux Δ v u ⟨i.1, by omega⟩ * φ i else 0) := fun i ↦ by
    rw [mulVec_discreteFPO_eq_flux_diff]; split_ifs <;> ring
  simp_rw [hstep, Finset.sum_sub_distrib]
  have hleft : (∑ i : Fin N,
        if h1 : 0 < i.1 then discreteEdgeFlux Δ v u ⟨i.1 - 1, by omega⟩ * φ i else 0) =
      ∑ m : Fin (N - 1), discreteEdgeFlux Δ v u m * φ ⟨m.1 + 1, by omega⟩ := by
    rw [← Finset.sum_filter_of_ne (p := fun i : Fin N ↦ 0 < i.1) (by
      intro i _ hne; by_contra hnp; simp [hnp] at hne)]
    symm
    refine Finset.sum_bij (fun (m : Fin (N - 1)) _ ↦ (⟨m.1 + 1, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro m _; simp
    · intro m1 _ m2 _ h; have hval := congrArg Fin.val h; dsimp at hval; exact Fin.ext (by omega)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro m _
      have hm0 : 0 < m.1 + 1 := by omega
      have hmk : (⟨m.1 + 1 - 1, by omega⟩ : Fin (N - 1)) = m := rfl
      dsimp only; simp only [hm0, ↓reduceDIte, hmk]
  have hright : (∑ i : Fin N,
        if h2 : i.1 + 1 < N then discreteEdgeFlux Δ v u ⟨i.1, by omega⟩ * φ i else 0) =
      ∑ m : Fin (N - 1), discreteEdgeFlux Δ v u m * φ ⟨m.1, by omega⟩ := by
    rw [← Finset.sum_filter_of_ne (p := fun i : Fin N ↦ i.1 + 1 < N) (by
      intro i _ hne; by_contra hnp; simp [hnp] at hne)]
    symm
    refine Finset.sum_bij (fun (m : Fin (N - 1)) _ ↦ (⟨m.1, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro m _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro m1 _ m2 _ h; have hval := congrArg Fin.val h; dsimp at hval; exact Fin.ext hval
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro m _
      have hmN : m.1 + 1 < N := by omega
      dsimp only; simp only [hmN, ↓reduceDIte]
  rw [hleft, hright, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Every image vector `discreteFPO N Δ v *ᵥ p` has zero total sum. -/
@[simp, grind =]
theorem sum_mulVec_discreteFPO (N : ℕ) (Δ : ℝ) (v p : Fin N → ℝ) :
    ∑ i : Fin N, (discreteFPO N Δ v *ᵥ p) i = 0 := by
  have h := sum_mulVec_discreteFPO_mul Δ v p (fun _ ↦ 1)
  simpa only [mul_one, sub_self, mul_zero, Finset.sum_const_zero] using h

/-- **Unconditional column-sum conservation**: every column of `discreteFPO N Δ v` sums to zero
for every `N`, `\Delta`, and drift vector `v`. -/
theorem sum_col_discreteFPO (N : ℕ) (Δ : ℝ) (v : Fin N → ℝ) (j : Fin N) :
    ∑ i : Fin N, discreteFPO N Δ v i j = 0 := by
  have h := sum_mulVec_discreteFPO N Δ v (Pi.single j 1)
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using h

private lemma hasDerivAt_fin_sum {N : ℕ} {f : ℝ → Fin N → ℝ} {f' : Fin N → ℝ} {s : ℝ}
    (hf : ∀ i : Fin N, HasDerivAt (fun τ ↦ f τ i) (f' i) s) :
    HasDerivAt (fun τ ↦ ∑ i : Fin N, f τ i) (∑ i : Fin N, f' i) s := by
  have h := HasDerivAt.sum (u := (Finset.univ : Finset (Fin N))) (A := fun i τ ↦ f τ i)
    (fun i _ ↦ hf i)
  have hfn : (∑ i : Fin N, fun τ ↦ f τ i) = fun τ ↦ ∑ i : Fin N, f τ i := by ext τ; simp
  rwa [hfn] at h

/-- Total probability mass `∑ i, p t i` is conserved along any differentiable trajectory solving
the discretized Fokker–Planck ODE `\partial_t p_t = L^\dagger p_t` on `[0, T]`. -/
theorem sum_discreteFPO_trajectory_eq {N : ℕ} {Δ T : ℝ} {v : Fin N → ℝ}
    {p : ℝ → Fin N → ℝ}
    (hp : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin N,
      HasDerivAt (fun s ↦ p s i) ((discreteFPO N Δ v *ᵥ p t) i) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∑ i : Fin N, p t i = ∑ i : Fin N, p 0 i := by
  have hderiv0 : ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun τ ↦ ∑ i : Fin N, p τ i) 0 s := fun s hs ↦ by
    simpa only [sum_mulVec_discreteFPO] using hasDerivAt_fin_sum (fun i ↦ hp s hs i)
  exact constant_of_has_deriv_right_zero
    (fun s hs ↦ (hderiv0 s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hderiv0 s (Set.mem_Icc_of_Ico hs)).hasDerivWithinAt) t ht

/-- Forward Kolmogorov off-diagonal nonnegativity of `discreteFPO` under `∀ j, |v j| * Δ ≤ 2`. -/
theorem discreteFPO_offDiag_nonneg {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ ≤ 2) {i j : Fin N} (hij : i ≠ j) :
    0 ≤ discreteFPO N Δ v i j := by
  have hrate := (leftRate_and_rightRate_nonneg_iff hΔ (v j)).mpr (hv j)
  rw [discreteFPO_eq_rate_balance]; simp only [hij, ↓reduceIte, sub_zero]
  exact add_nonneg (by split_ifs; exacts [hrate.1, le_rfl]) (by split_ifs; exacts [hrate.2, le_rfl])

/-- Forward Kolmogorov diagonal nonpositivity of `discreteFPO` under `∀ j, |v j| * Δ ≤ 2`. -/
theorem discreteFPO_diag_nonpos {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ ≤ 2) (j : Fin N) :
    discreteFPO N Δ v j j ≤ 0 := by
  have hrate := (leftRate_and_rightRate_nonneg_iff hΔ (v j)).mpr (hv j)
  rw [discreteFPO_eq_rate_balance]
  have h1 : ¬ (j.1 + 1 = j.1) := by omega
  have h2 : ¬ (j.1 = j.1 + 1) := by omega
  simp only [h1, h2, ↓reduceIte, add_zero, zero_sub, Left.neg_nonpos_iff]
  exact add_nonneg (by split_ifs; exacts [hrate.1, le_rfl]) (by split_ifs; exacts [hrate.2, le_rfl])

/-- Strict diagonal negativity of `discreteFPO` when `2 ≤ N`, `0 < Δ`, and `∀ j, |v j| * Δ < 2`. -/
theorem discreteFPO_diag_neg {N : ℕ} (hN : 2 ≤ N) {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ < 2) (j : Fin N) :
    discreteFPO N Δ v j j < 0 := by
  have hrate := (leftRate_and_rightRate_pos_iff hΔ (v j)).mpr (hv j)
  rw [discreteFPO_eq_rate_balance]
  have h1 : ¬ (j.1 + 1 = j.1) := by omega
  have h2 : ¬ (j.1 = j.1 + 1) := by omega
  simp only [h1, h2, ↓reduceIte, add_zero, zero_sub, Left.neg_neg_iff]
  have hjN : j.1 < N := j.2
  by_cases hj0 : 0 < j.1
  · have hr_nn : 0 ≤ if j.1 + 1 < N then rightRate Δ (v j) else 0 := by
      split_ifs; exacts [hrate.2.le, le_rfl]
    simp only [hj0, ↓reduceIte]; linarith [hrate.1]
  · have hj1 : j.1 + 1 < N := by omega
    simp only [hj0, hj1, ↓reduceIte]; linarith [hrate.2]

/-- Conservative centered finite-difference action of `discreteFPO` at any interior grid node. -/
theorem mulVec_discreteFPO_interior {N : ℕ} {Δ : ℝ} (hΔ : Δ ≠ 0) (v u : Fin N → ℝ)
    {j : Fin N} (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) :
    (discreteFPO N Δ v *ᵥ u) j =
      -(v ⟨j.1 + 1, hjN⟩ * u ⟨j.1 + 1, hjN⟩ -
          v ⟨j.1 - 1, by omega⟩ * u ⟨j.1 - 1, by omega⟩) / (2 * Δ) +
        (u ⟨j.1 + 1, hjN⟩ - 2 * u j + u ⟨j.1 - 1, by omega⟩) / Δ ^ 2 := by
  rw [mulVec_discreteFPO_eq_flux_diff]
  simp only [hj0, hjN, ↓reduceDIte, discreteEdgeFlux, leftRate_def, rightRate_def]
  have hmk : (⟨j.1 - 1 + 1, by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
  rw [hmk]; field_simp [hΔ]; ring

/-- Centered finite-difference consistency of `discreteFPO` at interior nodes (`0 < j.1`,
`j.1 + 1 < N`, `\Delta ≠ 0`) for constant drift `v_j = b`. -/
theorem mulVec_discreteFPO_const_drift_interior {N : ℕ} {Δ : ℝ} (hΔ : Δ ≠ 0) (b : ℝ)
    (u : Fin N → ℝ) {j : Fin N} (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) :
    (discreteFPO N Δ (fun _ ↦ b) *ᵥ u) j =
      -b * (u ⟨j.1 + 1, hjN⟩ - u ⟨j.1 - 1, by omega⟩) / (2 * Δ) +
        (u ⟨j.1 + 1, hjN⟩ - 2 * u j + u ⟨j.1 - 1, by omega⟩) / Δ ^ 2 := by
  rw [mulVec_discreteFPO_interior hΔ (fun _ ↦ b) u hj0 hjN]; ring

/-! ### 4. Detailed Balance, Stationary Distribution, Symmetrization, and Spectrum -/

/-- Unnormalized birth–death stationary weight `\prod_{k < i} (r_k / l_{k+1})` at grid index `i`. -/
def discreteStationaryWeight (N : ℕ) (Δ : ℝ) (v : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∏ k ∈ (Finset.range i.1).attach,
    rightRate Δ (v ⟨k.1, Nat.lt_trans (Finset.mem_range.mp k.2) i.2⟩) /
      leftRate Δ (v ⟨k.1 + 1, Nat.lt_of_le_of_lt (Finset.mem_range.mp k.2) i.2⟩)

theorem discreteStationaryWeight_def (N : ℕ) (Δ : ℝ) (v : Fin N → ℝ) :
    discreteStationaryWeight N Δ v = fun i : Fin N ↦
      ∏ k ∈ (Finset.range i.1).attach,
        rightRate Δ (v ⟨k.1, Nat.lt_trans (Finset.mem_range.mp k.2) i.2⟩) /
          leftRate Δ (v ⟨k.1 + 1, Nat.lt_of_le_of_lt (Finset.mem_range.mp k.2) i.2⟩) := rfl

@[simp, grind =]
theorem discreteStationaryWeight_apply (N : ℕ) (Δ : ℝ) (v : Fin N → ℝ) (i : Fin N) :
    discreteStationaryWeight N Δ v i =
      ∏ k ∈ (Finset.range i.1).attach,
        rightRate Δ (v ⟨k.1, Nat.lt_trans (Finset.mem_range.mp k.2) i.2⟩) /
          leftRate Δ (v ⟨k.1 + 1, Nat.lt_of_le_of_lt (Finset.mem_range.mp k.2) i.2⟩) := rfl

theorem discreteStationaryWeight_zero {N : ℕ} (hN : 0 < N) (Δ : ℝ) (v : Fin N → ℝ) :
    discreteStationaryWeight N Δ v ⟨0, hN⟩ = 1 := by simp

/-- Multiplicative step recurrence for `discreteStationaryWeight`. -/
theorem discreteStationaryWeight_succ {N : ℕ} (Δ : ℝ) (v : Fin N → ℝ) {m : ℕ} (hm : m + 1 < N) :
    discreteStationaryWeight N Δ v ⟨m + 1, hm⟩ =
      discreteStationaryWeight N Δ v ⟨m, by omega⟩ *
        (rightRate Δ (v ⟨m, by omega⟩) / leftRate Δ (v ⟨m + 1, hm⟩)) := by
  let g : ℕ → ℝ := fun k ↦
    if hk : k + 1 < N then rightRate Δ (v ⟨k, by omega⟩) / leftRate Δ (v ⟨k + 1, hk⟩) else 0
  have hrew : ∀ i : Fin N, discreteStationaryWeight N Δ v i = ∏ k ∈ Finset.range i.1, g k := by
    intro i
    rw [← Finset.prod_attach (Finset.range i.1) g]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hkN : k.1 + 1 < N := Nat.lt_of_le_of_lt (Finset.mem_range.mp k.2) i.2
    simp only [g, hkN, ↓reduceDIte]
  rw [hrew ⟨m + 1, hm⟩, hrew ⟨m, by omega⟩, Finset.prod_range_succ]
  simp only [g, hm, ↓reduceDIte]

/-- Under `∀ j, |v j| * Δ < 2`, every `discreteStationaryWeight N Δ v i` is strictly positive. -/
theorem discreteStationaryWeight_pos {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ < 2) (i : Fin N) :
    0 < discreteStationaryWeight N Δ v i := by
  rw [discreteStationaryWeight_apply]
  refine Finset.prod_pos fun k _ ↦ div_pos
    (((leftRate_and_rightRate_pos_iff hΔ _).mpr
      (hv ⟨k.1, Nat.lt_trans (Finset.mem_range.mp k.2) i.2⟩)).2)
    (((leftRate_and_rightRate_pos_iff hΔ _).mpr
      (hv ⟨k.1 + 1, Nat.lt_of_le_of_lt (Finset.mem_range.mp k.2) i.2⟩)).1)

/-- Normalized stationary probability distribution `\pi` of `discreteFPO N Δ v` on `Fin N`. -/
def discreteStationaryDist (N : ℕ) (Δ : ℝ) (v : Fin N → ℝ) (i : Fin N) : ℝ :=
  discreteStationaryWeight N Δ v i / ∑ j : Fin N, discreteStationaryWeight N Δ v j

theorem discreteStationaryDist_def (N : ℕ) (Δ : ℝ) (v : Fin N → ℝ) :
    discreteStationaryDist N Δ v = fun i : Fin N ↦
      discreteStationaryWeight N Δ v i / ∑ j : Fin N, discreteStationaryWeight N Δ v j := rfl

@[simp, grind =]
theorem discreteStationaryDist_apply (N : ℕ) (Δ : ℝ) (v : Fin N → ℝ) (i : Fin N) :
    discreteStationaryDist N Δ v i =
      discreteStationaryWeight N Δ v i / ∑ j : Fin N, discreteStationaryWeight N Δ v j := rfl

/-- Strict positivity of every entry of `discreteStationaryDist N Δ v` under `∀ j, |v j| * Δ < 2`.
-/
theorem discreteStationaryDist_pos {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ < 2) (i : Fin N) :
    0 < discreteStationaryDist N Δ v i :=
  div_pos (discreteStationaryWeight_pos hΔ hv i)
    (Finset.sum_pos (fun j _ ↦ discreteStationaryWeight_pos hΔ hv j) ⟨i, Finset.mem_univ i⟩)

/-- Normalization `∑ i, discreteStationaryDist N Δ v i = 1` when `2 ≤ N`, `0 < Δ`, and
`∀ j, |v j| * Δ < 2`. -/
theorem sum_discreteStationaryDist {N : ℕ} (hN : 2 ≤ N) {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ < 2) :
    ∑ i : Fin N, discreteStationaryDist N Δ v i = 1 := by
  simp only [discreteStationaryDist_apply, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun j _ ↦ discreteStationaryWeight_pos hΔ hv j)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩).ne'

/-- **Detailed balance**: `r_m \pi_m = l_{m+1} \pi_{m+1}` across every adjacent edge `(m, m + 1)`.
-/
theorem detailedBalance_discreteStationaryDist {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ < 2) {m : ℕ} {hm1 : m < N} (hm2 : m + 1 < N) :
    rightRate Δ (v ⟨m, hm1⟩) * discreteStationaryDist N Δ v ⟨m, hm1⟩ =
      leftRate Δ (v ⟨m + 1, hm2⟩) * discreteStationaryDist N Δ v ⟨m + 1, hm2⟩ := by
  have hl : leftRate Δ (v ⟨m + 1, hm2⟩) ≠ 0 :=
    (((leftRate_and_rightRate_pos_iff hΔ _).mpr (hv ⟨m + 1, hm2⟩)).1).ne'
  simp only [discreteStationaryDist_apply]
  rw [discreteStationaryWeight_succ Δ v hm2]
  have hfin : (⟨m, by omega⟩ : Fin N) = ⟨m, hm1⟩ := rfl
  rw [hfin]; field_simp [hl]

/-- **Stationary equilibrium**: `discreteStationaryDist N Δ v` lies in the right kernel of
`discreteFPO N Δ v` (`L^\dagger \pi = 0`). -/
theorem discreteFPO_mulVec_stationaryDist {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ < 2) :
    discreteFPO N Δ v *ᵥ discreteStationaryDist N Δ v = 0 := by
  ext i
  rw [Pi.zero_apply, mulVec_discreteFPO_eq_flux_diff]
  have hflux : ∀ m : Fin (N - 1),
      discreteEdgeFlux Δ v (discreteStationaryDist N Δ v) m = 0 := fun m ↦
    sub_eq_zero.mpr (detailedBalance_discreteStationaryDist hΔ hv (by omega))
  simp [hflux]

/-- Discrete weighted `\ell^2(\pi^{-1})` bilinear form `\sum_i u_i w_i / \pi_i`. -/
def discreteWeightedInner {N : ℕ} (π u w : Fin N → ℝ) : ℝ := ∑ i : Fin N, u i * w i / π i

theorem discreteWeightedInner_def {N : ℕ} (π u w : Fin N → ℝ) :
    discreteWeightedInner π u w = ∑ i : Fin N, u i * w i / π i := rfl

@[simp, grind =]
theorem discreteWeightedInner_apply {N : ℕ} (π u w : Fin N → ℝ) :
    discreteWeightedInner π u w = ∑ i : Fin N, u i * w i / π i := rfl

theorem discreteWeightedInner_zero_left {N : ℕ} (π w : Fin N → ℝ) :
    discreteWeightedInner π 0 w = 0 := by simp

theorem discreteWeightedInner_zero_right {N : ℕ} (π u : Fin N → ℝ) :
    discreteWeightedInner π u 0 = 0 := by simp

theorem discreteWeightedInner_comm {N : ℕ} (π u w : Fin N → ℝ) :
    discreteWeightedInner π u w = discreteWeightedInner π w u :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

theorem discreteWeightedInner_add_left {N : ℕ} (π u₁ u₂ w : Fin N → ℝ) :
    discreteWeightedInner π (u₁ + u₂) w =
      discreteWeightedInner π u₁ w + discreteWeightedInner π u₂ w := by
  simp only [discreteWeightedInner_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem discreteWeightedInner_sub_left {N : ℕ} (π u₁ u₂ w : Fin N → ℝ) :
    discreteWeightedInner π (u₁ - u₂) w =
      discreteWeightedInner π u₁ w - discreteWeightedInner π u₂ w := by
  simp only [discreteWeightedInner_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem discreteWeightedInner_smul_left {N : ℕ} (π : Fin N → ℝ) (c : ℝ) (u w : Fin N → ℝ) :
    discreteWeightedInner π (c • u) w = c * discreteWeightedInner π u w := by
  simp only [discreteWeightedInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem discreteWeightedInner_smul_right {N : ℕ} (π : Fin N → ℝ) (c : ℝ) (u w : Fin N → ℝ) :
    discreteWeightedInner π u (c • w) = c * discreteWeightedInner π u w := by
  rw [discreteWeightedInner_comm, discreteWeightedInner_smul_left, discreteWeightedInner_comm]

theorem discreteWeightedInner_self_nonneg {N : ℕ} {π : Fin N → ℝ} (hπ : ∀ i, 0 < π i)
    (u : Fin N → ℝ) : 0 ≤ discreteWeightedInner π u u :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg (mul_self_nonneg (u i)) (hπ i).le

/-- Definite positivity of `discreteWeightedInner π` when `0 < π i` for all `i`. -/
theorem discreteWeightedInner_self_eq_zero_iff {N : ℕ} {π : Fin N → ℝ} (hπ : ∀ i, 0 < π i)
    (u : Fin N → ℝ) : discreteWeightedInner π u u = 0 ↔ u = 0 := by
  rw [discreteWeightedInner_def]; refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    div_nonneg (mul_self_nonneg (u i)) (hπ i).le).mp h
  ext i
  exact (div_eq_zero_iff.mp (hall i (Finset.mem_univ i))).elim mul_self_eq_zero.mp fun h0 ↦
    absurd h0 (hπ i).ne'

/-- Pairing against the weight `\pi` itself recovers `\sum_i u_i`. -/
theorem discreteWeightedInner_self_right {N : ℕ} {π : Fin N → ℝ} (hπ : ∀ i, π i ≠ 0)
    (u : Fin N → ℝ) : discreteWeightedInner π u π = ∑ i : Fin N, u i :=
  Finset.sum_congr rfl fun i _ ↦ mul_div_cancel_right₀ (u i) (hπ i)

/-- **Exact discrete Dirichlet-form identity** for any nonzero `\pi` satisfying detailed balance. -/
theorem discreteWeightedInner_discreteFPO_of_detailedBalance {N : ℕ} {Δ : ℝ} {v π : Fin N → ℝ}
    (hπ : ∀ i, π i ≠ 0)
    (hdb : ∀ m : Fin (N - 1), rightRate Δ (v ⟨m.1, by omega⟩) * π ⟨m.1, by omega⟩ =
      leftRate Δ (v ⟨m.1 + 1, by omega⟩) * π ⟨m.1 + 1, by omega⟩)
    (u w : Fin N → ℝ) :
    discreteWeightedInner π (discreteFPO N Δ v *ᵥ u) w =
      -∑ m : Fin (N - 1), rightRate Δ (v ⟨m.1, by omega⟩) * π ⟨m.1, by omega⟩ *
        (u ⟨m.1 + 1, by omega⟩ / π ⟨m.1 + 1, by omega⟩ - u ⟨m.1, by omega⟩ / π ⟨m.1, by omega⟩) *
        (w ⟨m.1 + 1, by omega⟩ / π ⟨m.1 + 1, by omega⟩ -
          w ⟨m.1, by omega⟩ / π ⟨m.1, by omega⟩) := by
  have hmul : discreteWeightedInner π (discreteFPO N Δ v *ᵥ u) w =
      ∑ i : Fin N, (discreteFPO N Δ v *ᵥ u) i * (w i / π i) := by
    simp only [discreteWeightedInner_def, mul_div_assoc]
  rw [hmul, sum_mulVec_discreteFPO_mul Δ v u (fun i ↦ w i / π i), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hu0 : u ⟨m.1, by omega⟩ = π ⟨m.1, by omega⟩ * (u ⟨m.1, by omega⟩ / π ⟨m.1, by omega⟩) :=
    (mul_div_cancel₀ _ (hπ _)).symm
  have hu1 : u ⟨m.1 + 1, by omega⟩ =
      π ⟨m.1 + 1, by omega⟩ * (u ⟨m.1 + 1, by omega⟩ / π ⟨m.1 + 1, by omega⟩) :=
    (mul_div_cancel₀ _ (hπ _)).symm
  have hflux : discreteEdgeFlux Δ v u m =
      -(rightRate Δ (v ⟨m.1, by omega⟩) * π ⟨m.1, by omega⟩ *
        (u ⟨m.1 + 1, by omega⟩ / π ⟨m.1 + 1, by omega⟩ -
          u ⟨m.1, by omega⟩ / π ⟨m.1, by omega⟩)) := by
    rw [discreteEdgeFlux]; conv_lhs => rw [hu0, hu1, ← mul_assoc, ← mul_assoc, ← hdb m]
    ring
  rw [hflux]; ring

/-- **Exact discrete Dirichlet-form identity** in `\ell^2(\pi^{-1})` for
`\pi = discreteStationaryDist N Δ v`. -/
theorem discreteWeightedInner_discreteFPO_stationaryDist {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    {v : Fin N → ℝ} (hv : ∀ j, |v j| * Δ < 2) (u w : Fin N → ℝ) :
    let π := discreteStationaryDist N Δ v
    discreteWeightedInner π (discreteFPO N Δ v *ᵥ u) w =
      -∑ m : Fin (N - 1), rightRate Δ (v ⟨m.1, by omega⟩) * π ⟨m.1, by omega⟩ *
        (u ⟨m.1 + 1, by omega⟩ / π ⟨m.1 + 1, by omega⟩ - u ⟨m.1, by omega⟩ / π ⟨m.1, by omega⟩) *
        (w ⟨m.1 + 1, by omega⟩ / π ⟨m.1 + 1, by omega⟩ - w ⟨m.1, by omega⟩ / π ⟨m.1, by omega⟩) :=
  discreteWeightedInner_discreteFPO_of_detailedBalance
    (fun i ↦ (discreteStationaryDist_pos hΔ hv i).ne')
    (fun _ ↦ detailedBalance_discreteStationaryDist hΔ hv (by omega)) u w

/-- Symmetry (self-adjointness) of `discreteFPO N Δ v` in `discreteWeightedInner π`. -/
theorem discreteWeightedInner_discreteFPO_symm {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    {v : Fin N → ℝ} (hv : ∀ j, |v j| * Δ < 2) (u w : Fin N → ℝ) :
    discreteWeightedInner (discreteStationaryDist N Δ v) (discreteFPO N Δ v *ᵥ u) w =
      discreteWeightedInner (discreteStationaryDist N Δ v) u (discreteFPO N Δ v *ᵥ w) := by
  rw [discreteWeightedInner_comm _ u _,
    discreteWeightedInner_discreteFPO_stationaryDist hΔ hv u w,
    discreteWeightedInner_discreteFPO_stationaryDist hΔ hv w u]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Diagonal-similarity symmetrized Fokker–Planck matrix
`S_{ij} = \sqrt{\pi_j / \pi_i} \, [L^\dagger]_{ij}`. -/
def discreteSymmetrizedFPO (N : ℕ) (Δ : ℝ) (v : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    Real.sqrt (discreteStationaryDist N Δ v j / discreteStationaryDist N Δ v i) *
      discreteFPO N Δ v i j

theorem discreteSymmetrizedFPO_def (N : ℕ) (Δ : ℝ) (v : Fin N → ℝ) :
    discreteSymmetrizedFPO N Δ v = Matrix.of fun i j ↦
      Real.sqrt (discreteStationaryDist N Δ v j / discreteStationaryDist N Δ v i) *
        discreteFPO N Δ v i j := rfl

@[simp, grind =]
theorem discreteSymmetrizedFPO_apply (N : ℕ) (Δ : ℝ) (v : Fin N → ℝ) (i j : Fin N) :
    discreteSymmetrizedFPO N Δ v i j =
      Real.sqrt (discreteStationaryDist N Δ v j / discreteStationaryDist N Δ v i) *
        discreteFPO N Δ v i j := rfl

private lemma sqrt_div_mul_eq_sqrt_mul_sqrt {a b πa πb : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hπa : 0 < πa) (_hπb : 0 < πb) (hdb : a * πa = b * πb) :
    Real.sqrt (πb / πa) * b = Real.sqrt a * Real.sqrt b := by
  have hratio : πb / πa = a / b := by rw [div_eq_div_iff hπa.ne' hb.ne']; linarith
  rw [hratio, Real.sqrt_div ha.le, div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr hb).ne',
    mul_assoc, Real.mul_self_sqrt hb.le]

/-- **Symmetry of `discreteSymmetrizedFPO`** under `0 < Δ` and `∀ j, |v j| * Δ < 2`. -/
theorem isSymm_discreteSymmetrizedFPO {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ < 2) :
    (discreteSymmetrizedFPO N Δ v).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, discreteSymmetrizedFPO_apply, discreteSymmetrizedFPO_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases h1 : i.1 + 1 = j.1
    · rw [discreteFPO_of_eq_add_one Δ v h1.symm, discreteFPO_of_add_one_eq Δ v h1]
      have hri := (leftRate_and_rightRate_pos_iff hΔ (v i)).mpr (hv i)
      have hrj := (leftRate_and_rightRate_pos_iff hΔ (v j)).mpr (hv j)
      have hπi := discreteStationaryDist_pos hΔ hv i
      have hπj := discreteStationaryDist_pos hΔ hv j
      have hj_mk : (⟨i.1 + 1, by omega⟩ : Fin N) = j := Fin.ext h1
      have hdb := detailedBalance_discreteStationaryDist hΔ hv (hm1 := i.2) (hm2 := by omega)
      simp only [Fin.eta, hj_mk] at hdb
      rw [sqrt_div_mul_eq_sqrt_mul_sqrt hrj.1 hri.2 hπj hπi hdb.symm,
        sqrt_div_mul_eq_sqrt_mul_sqrt hri.2 hrj.1 hπi hπj hdb, mul_comm]
    · by_cases h2 : j.1 + 1 = i.1
      · rw [discreteFPO_of_add_one_eq Δ v h2, discreteFPO_of_eq_add_one Δ v h2.symm]
        have hrj := (leftRate_and_rightRate_pos_iff hΔ (v j)).mpr (hv j)
        have hri := (leftRate_and_rightRate_pos_iff hΔ (v i)).mpr (hv i)
        have hπj := discreteStationaryDist_pos hΔ hv j
        have hπi := discreteStationaryDist_pos hΔ hv i
        have hi_mk : (⟨j.1 + 1, by omega⟩ : Fin N) = i := Fin.ext h2
        have hdb := detailedBalance_discreteStationaryDist hΔ hv (hm1 := j.2) (hm2 := by omega)
        simp only [Fin.eta, hi_mk] at hdb
        rw [sqrt_div_mul_eq_sqrt_mul_sqrt hrj.2 hri.1 hπj hπi hdb,
          sqrt_div_mul_eq_sqrt_mul_sqrt hri.1 hrj.2 hπi hπj hdb.symm, mul_comm]
      · have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
        have hd1 : 1 < |(j.1 : ℤ) - (i.1 : ℤ)| := by rw [lt_abs]; omega
        have hd2 : 1 < |(i.1 : ℤ) - (j.1 : ℤ)| := by rw [lt_abs]; omega
        rw [discreteFPO_eq_zero_of_dist_gt_one Δ v hd1,
          discreteFPO_eq_zero_of_dist_gt_one Δ v hd2, mul_zero, mul_zero]

/-- Explicit diagonal similarity `D^{-1} L^\dagger D = discreteSymmetrizedFPO N Δ v` with
`D = \mathrm{diag}(\sqrt{\pi})`. -/
theorem discreteSymmetrizedFPO_eq_diagonal_conj {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ < 2) :
    let π := discreteStationaryDist N Δ v
    Matrix.diagonal (fun i ↦ (Real.sqrt (π i))⁻¹) * discreteFPO N Δ v *
        Matrix.diagonal (fun i ↦ Real.sqrt (π i)) =
      discreteSymmetrizedFPO N Δ v := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, discreteSymmetrizedFPO_apply]
  rw [Real.sqrt_div (discreteStationaryDist_pos hΔ hv j).le]; ring

/-- Inverse diagonal similarity `D \, discreteSymmetrizedFPO N Δ v \, D^{-1} = discreteFPO N Δ v`.
-/
theorem discreteFPO_eq_diagonal_conj_symmetrized {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ < 2) :
    let π := discreteStationaryDist N Δ v
    Matrix.diagonal (fun i ↦ Real.sqrt (π i)) * discreteSymmetrizedFPO N Δ v *
        Matrix.diagonal (fun i ↦ (Real.sqrt (π i))⁻¹) =
      discreteFPO N Δ v := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, discreteSymmetrizedFPO_apply]
  have hsi : Real.sqrt (discreteStationaryDist N Δ v i) ≠ 0 :=
    (Real.sqrt_pos.mpr (discreteStationaryDist_pos hΔ hv i)).ne'
  have hsj : Real.sqrt (discreteStationaryDist N Δ v j) ≠ 0 :=
    (Real.sqrt_pos.mpr (discreteStationaryDist_pos hΔ hv j)).ne'
  rw [Real.sqrt_div (discreteStationaryDist_pos hΔ hv j).le]; field_simp [hsi, hsj]

private lemma const_ratio_of_step_eq {N : ℕ} (hN : 2 ≤ N) (q : Fin N → ℝ)
    (hstep : ∀ m : Fin (N - 1), q ⟨m.1 + 1, by omega⟩ = q ⟨m.1, by omega⟩) (i : Fin N) :
    q i = q ⟨0, by omega⟩ := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => rfl
  | succ k ih => exact (hstep ⟨k, by omega⟩).trans (ih (by omega))

private lemma dirichlet_term_nonneg {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ < 2) (u : Fin N → ℝ) (m : Fin (N - 1)) :
    let π := discreteStationaryDist N Δ v
    0 ≤ rightRate Δ (v ⟨m.1, by omega⟩) * π ⟨m.1, by omega⟩ *
      (u ⟨m.1 + 1, by omega⟩ / π ⟨m.1 + 1, by omega⟩ - u ⟨m.1, by omega⟩ / π ⟨m.1, by omega⟩) *
      (u ⟨m.1 + 1, by omega⟩ / π ⟨m.1 + 1, by omega⟩ - u ⟨m.1, by omega⟩ / π ⟨m.1, by omega⟩) := by
  have hr := ((leftRate_and_rightRate_pos_iff hΔ _).mpr (hv ⟨m.1, by omega⟩)).2
  dsimp only; rw [mul_assoc]
  exact mul_nonneg (mul_nonneg hr.le (discreteStationaryDist_pos hΔ hv _).le) (mul_self_nonneg _)

/-- **Exact one-dimensional kernel (simplicity of `\lambda_0 = 0`)**: for `2 ≤ N`, `0 < Δ`, and
`∀ j, |v j| * Δ < 2`, the right kernel of `discreteFPO N Δ v` is spanned by
`discreteStationaryDist N Δ v`. -/
theorem discreteFPO_mulVec_eq_zero_iff {N : ℕ} (hN : 2 ≤ N) {Δ : ℝ} (hΔ : 0 < Δ)
    {v : Fin N → ℝ} (hv : ∀ j, |v j| * Δ < 2) (u : Fin N → ℝ) :
    discreteFPO N Δ v *ᵥ u = 0 ↔ ∃ c : ℝ, u = c • discreteStationaryDist N Δ v := by
  let π := discreteStationaryDist N Δ v
  refine ⟨fun hu ↦ ?_, by rintro ⟨c, rfl⟩; rw [Matrix.mulVec_smul,
    discreteFPO_mulVec_stationaryDist hΔ hv, smul_zero]⟩
  have hdir := discreteWeightedInner_discreteFPO_stationaryDist hΔ hv u u
  dsimp only at hdir; rw [hu, discreteWeightedInner_zero_left, eq_comm, neg_eq_zero] at hdir
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ dirichlet_term_nonneg hΔ hv u m).mp hdir
  have hstep : ∀ m : Fin (N - 1),
      u ⟨m.1 + 1, by omega⟩ / π ⟨m.1 + 1, by omega⟩ = u ⟨m.1, by omega⟩ / π ⟨m.1, by omega⟩ :=
    fun m ↦ by
      have hm := hall m (Finset.mem_univ m)
      have hr := ((leftRate_and_rightRate_pos_iff hΔ _).mpr (hv ⟨m.1, by omega⟩)).2
      rw [mul_assoc, mul_eq_zero] at hm
      exact sub_eq_zero.mp (mul_self_eq_zero.mp
        (hm.resolve_left (mul_pos hr (discreteStationaryDist_pos hΔ hv _)).ne'))
  refine ⟨u ⟨0, by omega⟩ / π ⟨0, by omega⟩, funext fun i ↦ ?_⟩
  have hq := const_ratio_of_step_eq hN (fun k ↦ u k / π k) hstep i
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← hq, div_mul_cancel₀ _ (discreteStationaryDist_pos hΔ hv i).ne']

/-- Uniqueness of the normalized stationary probability vector of `discreteFPO N Δ v`. -/
theorem eq_discreteStationaryDist_of_mulVec_eq_zero {N : ℕ} (hN : 2 ≤ N) {Δ : ℝ} (hΔ : 0 < Δ)
    {v : Fin N → ℝ} (hv : ∀ j, |v j| * Δ < 2) {u : Fin N → ℝ}
    (hu : discreteFPO N Δ v *ᵥ u = 0) (hsum : ∑ i : Fin N, u i = 1) :
    u = discreteStationaryDist N Δ v := by
  obtain ⟨c, rfl⟩ := (discreteFPO_mulVec_eq_zero_iff hN hΔ hv u).mp hu
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    sum_discreteStationaryDist hN hΔ hv, mul_one] at hsum
  subst hsum; exact one_smul ℝ _

/-- Every real eigenvalue `\lambda` of `discreteFPO N Δ v` is nonpositive (`\lambda ≤ 0`). -/
theorem eigenvalue_nonpos_of_discreteFPO {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ < 2) {u : Fin N → ℝ} {r : ℝ}
    (heig : discreteFPO N Δ v *ᵥ u = r • u) (hu : u ≠ 0) :
    r ≤ 0 := by
  let π := discreteStationaryDist N Δ v
  have hπ : ∀ i, 0 < π i := discreteStationaryDist_pos hΔ hv
  have hpos : 0 < discreteWeightedInner π u u :=
    lt_of_le_of_ne (discreteWeightedInner_self_nonneg hπ u)
      (Ne.symm (mt (discreteWeightedInner_self_eq_zero_iff hπ u).mp hu))
  have hdir := discreteWeightedInner_discreteFPO_stationaryDist hΔ hv u u
  dsimp only at hdir; rw [heig, discreteWeightedInner_smul_left] at hdir
  have hnn := Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) ↦ dirichlet_term_nonneg hΔ hv u m
  exact nonpos_of_mul_nonpos_left (by linarith) hpos

/-- Every nonzero mass-zero real eigenvector (`\sum_i u_i = 0`) of `discreteFPO N Δ v` has a
strictly negative eigenvalue (`\lambda < 0`). -/
theorem eigenvalue_neg_of_discreteFPO_sum_zero {N : ℕ} (hN : 2 ≤ N) {Δ : ℝ} (hΔ : 0 < Δ)
    {v : Fin N → ℝ} (hv : ∀ j, |v j| * Δ < 2) {u : Fin N → ℝ} {r : ℝ}
    (heig : discreteFPO N Δ v *ᵥ u = r • u) (hu : u ≠ 0) (hsum : ∑ i : Fin N, u i = 0) :
    r < 0 := by
  refine lt_of_le_of_ne (eigenvalue_nonpos_of_discreteFPO hΔ hv heig hu) ?_
  rintro rfl; rw [zero_smul] at heig
  obtain ⟨c, rfl⟩ := (discreteFPO_mulVec_eq_zero_iff hN hΔ hv u).mp heig
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    sum_discreteStationaryDist hN hΔ hv, mul_one] at hsum
  subst hsum; exact hu (zero_smul ℝ _)

private lemma re_map_ofReal_mulVec {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℂ)
    (i : Fin N) : ((M.map Complex.ofReal *ᵥ z) i).re = (M *ᵥ fun j ↦ (z j).re) i := by
  simp [Matrix.mulVec, dotProduct]

private lemma im_map_ofReal_mulVec {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℂ)
    (i : Fin N) : ((M.map Complex.ofReal *ᵥ z) i).im = (M *ᵥ fun j ↦ (z j).im) i := by
  simp [Matrix.mulVec, dotProduct]

/-- **Complex spectrum of `discreteFPO`**: every complex eigenpair
`(discreteFPO N Δ v).map Complex.ofReal *ᵥ z = μ • z` (`z ≠ 0`) has `μ.im = 0 ∧ μ.re ≤ 0`. -/
theorem complex_eigenvalue_im_eq_zero_and_re_nonpos_of_discreteFPO {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    {v : Fin N → ℝ} (hv : ∀ j, |v j| * Δ < 2) {z : Fin N → ℂ} {μ : ℂ}
    (heig : (discreteFPO N Δ v).map Complex.ofReal *ᵥ z = μ • z) (hz : z ≠ 0) :
    μ.im = 0 ∧ μ.re ≤ 0 := by
  let L := discreteFPO N Δ v
  let π := discreteStationaryDist N Δ v
  let x : Fin N → ℝ := fun j ↦ (z j).re
  let y : Fin N → ℝ := fun j ↦ (z j).im
  have hπ : ∀ i, 0 < π i := discreteStationaryDist_pos hΔ hv
  have hx_eq : L *ᵥ x = μ.re • x - μ.im • y := funext fun i ↦ by
    have hre := congrArg Complex.re (congrFun heig i); rw [re_map_ofReal_mulVec] at hre
    simpa only [L, x, y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_re] using hre
  have hy_eq : L *ᵥ y = μ.re • y + μ.im • x := funext fun i ↦ by
    have him := congrArg Complex.im (congrFun heig i); rw [im_map_ofReal_mulVec] at him
    simpa only [L, x, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_im] using him
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hboth; push Not at hboth
    exact hz (funext fun j ↦ Complex.ext (congrFun hboth.1 j) (congrFun hboth.2 j))
  have hnorm_pos : 0 < discreteWeightedInner π x x + discreteWeightedInner π y y := by
    have hxx := discreteWeightedInner_self_nonneg hπ x
    have hyy := discreteWeightedInner_self_nonneg hπ y
    rcases hxy_ne with hx0 | hy0
    · have hne := Ne.symm (mt (discreteWeightedInner_self_eq_zero_iff hπ x).mp hx0)
      linarith [lt_of_le_of_ne hxx hne]
    · have hne := Ne.symm (mt (discreteWeightedInner_self_eq_zero_iff hπ y).mp hy0)
      linarith [lt_of_le_of_ne hyy hne]
  have hsym' : discreteWeightedInner π (L *ᵥ x) y - discreteWeightedInner π (L *ᵥ y) x = 0 := by
    rw [discreteWeightedInner_discreteFPO_symm hΔ hv x y,
      discreteWeightedInner_comm π x (L *ᵥ y), sub_self]
  rw [hx_eq, hy_eq, discreteWeightedInner_sub_left, discreteWeightedInner_add_left,
    discreteWeightedInner_smul_left, discreteWeightedInner_smul_left,
    discreteWeightedInner_smul_left, discreteWeightedInner_smul_left,
    discreteWeightedInner_comm π y x] at hsym'
  have him0 : μ.im = 0 :=
    (mul_eq_zero.mp (show μ.im * (discreteWeightedInner π x x + discreteWeightedInner π y y) = 0 by
      linarith)).resolve_right hnorm_pos.ne'
  refine ⟨him0, ?_⟩
  rw [him0, zero_smul, sub_zero] at hx_eq
  rw [him0, zero_smul, add_zero] at hy_eq
  exact hxy_ne.elim (eigenvalue_nonpos_of_discreteFPO hΔ hv hx_eq)
    (eigenvalue_nonpos_of_discreteFPO hΔ hv hy_eq)

/-- Every nonzero mass-zero complex eigenvector (`\sum_i z_i = 0`) of `discreteFPO` has `μ.im = 0`
and `μ.re < 0`. -/
theorem complex_eigenvalue_re_neg_of_discreteFPO_sum_zero {N : ℕ} (hN : 2 ≤ N) {Δ : ℝ}
    (hΔ : 0 < Δ) {v : Fin N → ℝ} (hv : ∀ j, |v j| * Δ < 2) {z : Fin N → ℂ} {μ : ℂ}
    (heig : (discreteFPO N Δ v).map Complex.ofReal *ᵥ z = μ • z) (hz : z ≠ 0)
    (hsum : ∑ i : Fin N, z i = 0) :
    μ.im = 0 ∧ μ.re < 0 := by
  obtain ⟨him0, _⟩ := complex_eigenvalue_im_eq_zero_and_re_nonpos_of_discreteFPO hΔ hv heig hz
  refine ⟨him0, ?_⟩
  let x : Fin N → ℝ := fun j ↦ (z j).re
  let y : Fin N → ℝ := fun j ↦ (z j).im
  have hx_eq : discreteFPO N Δ v *ᵥ x = μ.re • x := funext fun i ↦ by
    have hre := congrArg Complex.re (congrFun heig i); rw [re_map_ofReal_mulVec] at hre
    simpa only [x, y, him0, zero_mul, sub_zero, Pi.smul_apply, smul_eq_mul, Complex.mul_re]
      using hre
  have hy_eq : discreteFPO N Δ v *ᵥ y = μ.re • y := funext fun i ↦ by
    have him := congrArg Complex.im (congrFun heig i); rw [im_map_ofReal_mulVec] at him
    simpa only [x, y, him0, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul, Complex.mul_im]
      using him
  have hx_sum : ∑ i : Fin N, x i = 0 := by
    simpa only [x, Complex.re_sum, Complex.zero_re] using congrArg Complex.re hsum
  have hy_sum : ∑ i : Fin N, y i = 0 := by
    simpa only [y, Complex.im_sum, Complex.zero_im] using congrArg Complex.im hsum
  by_cases hx0 : x = 0
  · have hy0 : y ≠ 0 := fun hy0 ↦ hz (funext fun j ↦ Complex.ext (congrFun hx0 j) (congrFun hy0 j))
    exact eigenvalue_neg_of_discreteFPO_sum_zero hN hΔ hv hy_eq hy0 hy_sum
  · exact eigenvalue_neg_of_discreteFPO_sum_zero hN hΔ hv hx_eq hx0 hx_sum

/-! ### 5. Discrete Eigenfunction Expansion and Exponential Relaxation -/

/-- Discrete spectral mixing timescale `T_{\mathrm{mix}} = |\lambda_1|^{-1}`. -/
def discreteSpectralMixingTime (r : ℝ) : ℝ := |r|⁻¹

theorem discreteSpectralMixingTime_def (r : ℝ) : discreteSpectralMixingTime r = |r|⁻¹ := rfl

@[simp, grind =]
theorem discreteSpectralMixingTime_neg (r : ℝ) :
    discreteSpectralMixingTime (-r) = discreteSpectralMixingTime r := by
  simp [discreteSpectralMixingTime_def]

@[simp, grind =]
theorem inv_discreteSpectralMixingTime (r : ℝ) : (discreteSpectralMixingTime r)⁻¹ = |r| := by
  simp [discreteSpectralMixingTime_def]

theorem discreteSpectralMixingTime_pos {r : ℝ} (hr : r < 0) :
    0 < discreteSpectralMixingTime r := inv_pos.mpr (abs_pos.mpr hr.ne)

/-- Discrete eigenfunction expansion `\sum_n c_n e^{\lambda_n t} \psi_n(i)` on `Fin N`. -/
def discreteEigenExpansion {M N : ℕ} (c eigval : Fin M → ℝ) (ψ : Fin M → Fin N → ℝ)
    (t : ℝ) (i : Fin N) : ℝ :=
  ∑ n : Fin M, c n * Real.exp (eigval n * t) * ψ n i

theorem discreteEigenExpansion_def {M N : ℕ} (c eigval : Fin M → ℝ) (ψ : Fin M → Fin N → ℝ) :
    discreteEigenExpansion c eigval ψ = fun t i ↦
      ∑ n : Fin M, c n * Real.exp (eigval n * t) * ψ n i := rfl

@[simp, grind =]
theorem discreteEigenExpansion_apply {M N : ℕ} (c eigval : Fin M → ℝ) (ψ : Fin M → Fin N → ℝ)
    (t : ℝ) (i : Fin N) :
    discreteEigenExpansion c eigval ψ t i =
      ∑ n : Fin M, c n * Real.exp (eigval n * t) * ψ n i := rfl

theorem discreteEigenExpansion_zero {M N : ℕ} (c eigval : Fin M → ℝ) (ψ : Fin M → Fin N → ℝ)
    (i : Fin N) :
    discreteEigenExpansion c eigval ψ 0 i = ∑ n : Fin M, c n * ψ n i := by simp

/-- **ODE solution property of `discreteEigenExpansion`**: whenever each `\psi_n` is a right
eigenvector of `discreteFPO N Δ v` with eigenvalue `eigval n`, `discreteEigenExpansion` solves
`\partial_t p_t = L^\dagger p_t` for all `t : ℝ`. -/
theorem hasDerivAt_discreteEigenExpansion {M N : ℕ} (Δ : ℝ) (v : Fin N → ℝ)
    (c eigval : Fin M → ℝ) (ψ : Fin M → Fin N → ℝ)
    (hψ : ∀ n : Fin M, discreteFPO N Δ v *ᵥ ψ n = eigval n • ψ n) (t : ℝ) (i : Fin N) :
    HasDerivAt (fun s ↦ discreteEigenExpansion c eigval ψ s i)
      ((discreteFPO N Δ v *ᵥ discreteEigenExpansion c eigval ψ t) i) t := by
  have hterm : ∀ n : Fin M,
      HasDerivAt (fun s ↦ c n * Real.exp (eigval n * s) * ψ n i)
        (c n * Real.exp (eigval n * t) * (eigval n * ψ n i)) t := fun n ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (eigval n * s))
        (Real.exp (eigval n * t) * eigval n) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (eigval n)).exp
    convert (hexp.const_mul (c n)).mul_const (ψ n i) using 1; ring
  have hsum := hasDerivAt_fin_sum (f := fun s n ↦ c n * Real.exp (eigval n * s) * ψ n i) hterm
  have hrhs : (∑ n : Fin M, c n * Real.exp (eigval n * t) * (eigval n * ψ n i)) =
      (discreteFPO N Δ v *ᵥ discreteEigenExpansion c eigval ψ t) i := by
    simp only [Matrix.mulVec, dotProduct, discreteEigenExpansion_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hn := congrFun (hψ n) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hn
    rw [← hn, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simpa only [discreteEigenExpansion_apply, ← hrhs] using hsum

/-- Weighted-norm Parseval decay for any `discreteWeightedInner π`-orthonormal family of
perturbation modes with eigenvalues bounded above by `r₁ ≤ 0`. -/
theorem discreteWeightedInner_discreteEigenExpansion_le {M N : ℕ} {π : Fin N → ℝ}
    (c : Fin M → ℝ) {eigval : Fin M → ℝ} {ψ : Fin M → Fin N → ℝ} {r₁ t : ℝ}
    (horth : ∀ m n : Fin M, discreteWeightedInner π (ψ m) (ψ n) = if m = n then 1 else 0)
    (hr₁ : r₁ ≤ 0) (heig_le : ∀ n : Fin M, eigval n ≤ r₁) (ht : 0 ≤ t) :
    discreteWeightedInner π (discreteEigenExpansion c eigval ψ t)
        (discreteEigenExpansion c eigval ψ t) ≤
      Real.exp (-2 * t / discreteSpectralMixingTime r₁) *
        discreteWeightedInner π (discreteEigenExpansion c eigval ψ 0)
          (discreteEigenExpansion c eigval ψ 0) := by
  have hexpand : ∀ s : ℝ,
      discreteWeightedInner π (discreteEigenExpansion c eigval ψ s)
        (discreteEigenExpansion c eigval ψ s) =
      ∑ n : Fin M, (c n * Real.exp (eigval n * s)) ^ 2 := fun s ↦ by
    have hbilin : discreteWeightedInner π (discreteEigenExpansion c eigval ψ s)
          (discreteEigenExpansion c eigval ψ s) =
        ∑ m : Fin M, ∑ n : Fin M,
          (c m * Real.exp (eigval m * s)) * (c n * Real.exp (eigval n * s)) *
            discreteWeightedInner π (ψ m) (ψ n) := by
      simp only [discreteWeightedInner_def, discreteEigenExpansion_apply]
      trans ∑ i : Fin N, ∑ m : Fin M, ∑ n : Fin M,
          (c m * Real.exp (eigval m * s)) * (c n * Real.exp (eigval n * s)) *
            (ψ m i * ψ n i / π i)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hbilin]
    simp_rw [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sq]
  rw [hexpand t, hexpand 0, Finset.mul_sum]
  have hrate : -2 * t / discreteSpectralMixingTime r₁ = 2 * (r₁ * t) := by
    rw [discreteSpectralMixingTime_def, div_inv_eq_mul, abs_of_nonpos hr₁]; ring
  rw [hrate]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  simp only [mul_zero, Real.exp_zero, mul_one]
  have hexp_sq : (c n * Real.exp (eigval n * t)) ^ 2 =
      Real.exp (2 * (eigval n * t)) * (c n) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]; ring
  rw [hexp_sq]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [heig_le n]))
    (sq_nonneg (c n))

/-- Euclidean symmetry of `discreteSymmetrizedFPO N Δ v` as an operator on `EuclideanSpace ℝ`. -/
theorem isSymmetric_toEuclideanLin_discreteSymmetrizedFPO {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    {v : Fin N → ℝ} (hv : ∀ j, |v j| * Δ < 2) :
    (Matrix.toEuclideanLin (discreteSymmetrizedFPO N Δ v)).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (isSymm_discreteSymmetrizedFPO hΔ hv)

/-- Canonical decreasingly ordered real eigenvalues
`0 = \lambda_0 > \lambda_1 \ge \dots \ge \lambda_{N-1}` of `discreteFPO N Δ v`. -/
def discreteFPOEigenvalues {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ < 2) : Fin N → ℝ :=
  (isSymmetric_toEuclideanLin_discreteSymmetrizedFPO hΔ hv).eigenvalues finrank_euclideanSpace_fin

theorem discreteFPOEigenvalues_def {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ < 2) :
    discreteFPOEigenvalues hΔ hv =
      (isSymmetric_toEuclideanLin_discreteSymmetrizedFPO hΔ hv).eigenvalues
        finrank_euclideanSpace_fin := rfl

@[simp, grind =]
theorem discreteFPOEigenvalues_apply {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ < 2) (k : Fin N) :
    discreteFPOEigenvalues hΔ hv k =
      (isSymmetric_toEuclideanLin_discreteSymmetrizedFPO hΔ hv).eigenvalues
        finrank_euclideanSpace_fin k := rfl

/-- Canonical `discreteWeightedInner π`-orthonormal right eigenbasis of `discreteFPO N Δ v`
obtained via `\psi_k(i) = \sqrt{\pi_i} \phi_k(i)` from `discreteSymmetrizedFPO N Δ v`. -/
def discreteFPOEigenbasis {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ < 2) (k : Fin N) (i : Fin N) : ℝ :=
  Real.sqrt (discreteStationaryDist N Δ v i) *
    ((isSymmetric_toEuclideanLin_discreteSymmetrizedFPO hΔ hv).eigenvectorBasis
      finrank_euclideanSpace_fin k).ofLp i

theorem discreteFPOEigenbasis_def {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ < 2) :
    discreteFPOEigenbasis hΔ hv = fun k i ↦
      Real.sqrt (discreteStationaryDist N Δ v i) *
        ((isSymmetric_toEuclideanLin_discreteSymmetrizedFPO hΔ hv).eigenvectorBasis
          finrank_euclideanSpace_fin k).ofLp i := rfl

@[simp, grind =]
theorem discreteFPOEigenbasis_apply {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ < 2) (k i : Fin N) :
    discreteFPOEigenbasis hΔ hv k i =
      Real.sqrt (discreteStationaryDist N Δ v i) *
        ((isSymmetric_toEuclideanLin_discreteSymmetrizedFPO hΔ hv).eigenvectorBasis
          finrank_euclideanSpace_fin k).ofLp i := rfl

/-- Weighted inner-product coefficients `c_k(p_0) = \langle p_0, \psi_k \rangle_{\pi^{-1}}`. -/
def discreteFPOCoeffs {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ < 2) (p₀ : Fin N → ℝ) (k : Fin N) : ℝ :=
  discreteWeightedInner (discreteStationaryDist N Δ v) p₀ (discreteFPOEigenbasis hΔ hv k)

theorem discreteFPOCoeffs_def {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ < 2) (p₀ : Fin N → ℝ) :
    discreteFPOCoeffs hΔ hv p₀ = fun k ↦
      discreteWeightedInner (discreteStationaryDist N Δ v) p₀ (discreteFPOEigenbasis hΔ hv k) := rfl

@[simp, grind =]
theorem discreteFPOCoeffs_apply {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ < 2) (p₀ : Fin N → ℝ) (k : Fin N) :
    discreteFPOCoeffs hΔ hv p₀ k =
      discreteWeightedInner (discreteStationaryDist N Δ v) p₀ (discreteFPOEigenbasis hΔ hv k) := rfl

/-- Antitonicity `\lambda_0 \ge \lambda_1 \ge \dots \ge \lambda_{N-1}` of
`discreteFPOEigenvalues`. -/
theorem antitone_discreteFPOEigenvalues {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ < 2) :
    Antitone (discreteFPOEigenvalues hΔ hv) := by
  rw [discreteFPOEigenvalues_def]
  exact (isSymmetric_toEuclideanLin_discreteSymmetrizedFPO hΔ hv).eigenvalues_antitone
    finrank_euclideanSpace_fin

/-- Each `discreteFPOEigenbasis hΔ hv k` is a right eigenvector of `discreteFPO N Δ v` with
eigenvalue `discreteFPOEigenvalues hΔ hv k`. -/
theorem mulVec_discreteFPOEigenbasis {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ < 2) (k : Fin N) :
    discreteFPO N Δ v *ᵥ discreteFPOEigenbasis hΔ hv k =
      discreteFPOEigenvalues hΔ hv k • discreteFPOEigenbasis hΔ hv k := by
  let hS := isSymmetric_toEuclideanLin_discreteSymmetrizedFPO hΔ hv
  let φ := hS.eigenvectorBasis finrank_euclideanSpace_fin k
  have hSeig : discreteSymmetrizedFPO N Δ v *ᵥ φ.ofLp =
      discreteFPOEigenvalues hΔ hv k • φ.ofLp := by
    have happ := congrArg WithLp.ofLp (hS.apply_eigenvectorBasis finrank_euclideanSpace_fin k)
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul] at happ
    exact happ
  have hsim := discreteFPO_eq_diagonal_conj_symmetrized hΔ hv
  dsimp only at hsim; rw [← hsim]
  have hdinv : Matrix.diagonal (fun i ↦ (Real.sqrt (discreteStationaryDist N Δ v i))⁻¹) *ᵥ
      discreteFPOEigenbasis hΔ hv k = φ.ofLp := funext fun i ↦ by
    rw [Matrix.mulVec_diagonal, discreteFPOEigenbasis_apply]
    exact inv_mul_cancel_left₀
      (Real.sqrt_pos.mpr (discreteStationaryDist_pos hΔ hv i)).ne' (φ.ofLp i)
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdinv, hSeig,
    Matrix.mulVec_smul]
  ext i
  rw [Pi.smul_apply, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul, smul_eq_mul,
    discreteFPOEigenbasis_apply]

/-- Orthonormality of `discreteFPOEigenbasis` in `discreteWeightedInner π`. -/
theorem discreteWeightedInner_discreteFPOEigenbasis {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {v : Fin N → ℝ}
    (hv : ∀ j, |v j| * Δ < 2) (j k : Fin N) :
    discreteWeightedInner (discreteStationaryDist N Δ v)
      (discreteFPOEigenbasis hΔ hv j) (discreteFPOEigenbasis hΔ hv k) =
      if j = k then 1 else 0 := by
  let b := (isSymmetric_toEuclideanLin_discreteSymmetrizedFPO hΔ hv).eigenvectorBasis
    finrank_euclideanSpace_fin
  rw [← b.inner_eq_ite j k, discreteWeightedInner_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [discreteFPOEigenbasis_apply, discreteFPOEigenbasis_apply, RCLike.inner_apply, conj_trivial]
  have hπi : 0 < discreteStationaryDist N Δ v i := discreteStationaryDist_pos hΔ hv i
  have hsq := Real.mul_self_sqrt hπi.le
  change Real.sqrt (discreteStationaryDist N Δ v i) * (b j).ofLp i *
      (Real.sqrt (discreteStationaryDist N Δ v i) * (b k).ofLp i) /
      discreteStationaryDist N Δ v i = (b k).ofLp i * (b j).ofLp i
  calc
    Real.sqrt (discreteStationaryDist N Δ v i) * (b j).ofLp i *
        (Real.sqrt (discreteStationaryDist N Δ v i) * (b k).ofLp i) /
        discreteStationaryDist N Δ v i =
      (Real.sqrt (discreteStationaryDist N Δ v i) *
        Real.sqrt (discreteStationaryDist N Δ v i)) * ((b j).ofLp i * (b k).ofLp i) /
        discreteStationaryDist N Δ v i := by ring
    _ = (b k).ofLp i * (b j).ofLp i := by rw [hsq, mul_div_cancel_left₀ _ hπi.ne', mul_comm]

/-- Completeness of `discreteFPOEigenbasis`: every `p₀ : Fin N → ℝ` equals its expansion at `0`. -/
theorem discreteEigenExpansion_discreteFPOCoeffs_zero {N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    {v : Fin N → ℝ} (hv : ∀ j, |v j| * Δ < 2) (p₀ : Fin N → ℝ) :
    discreteEigenExpansion (discreteFPOCoeffs hΔ hv p₀) (discreteFPOEigenvalues hΔ hv)
      (discreteFPOEigenbasis hΔ hv) 0 = p₀ := by
  let π := discreteStationaryDist N Δ v
  let b := (isSymmetric_toEuclideanLin_discreteSymmetrizedFPO hΔ hv).eigenvectorBasis
    finrank_euclideanSpace_fin
  let w : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun j ↦ p₀ j / Real.sqrt (π j)
  have hrepr : ∀ k : Fin N, b.repr w k = discreteFPOCoeffs hΔ hv p₀ k := fun k ↦ by
    rw [OrthonormalBasis.repr_apply_apply, PiLp.inner_apply, discreteFPOCoeffs_apply,
      discreteWeightedInner_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hπj : 0 < π j := discreteStationaryDist_pos hΔ hv j
    have hsj : Real.sqrt (π j) ≠ 0 := (Real.sqrt_pos.mpr hπj).ne'
    have hsq : Real.sqrt (π j) * Real.sqrt (π j) = π j := Real.mul_self_sqrt hπj.le
    rw [discreteFPOEigenbasis_apply, RCLike.inner_apply, conj_trivial]
    change (p₀ j / Real.sqrt (π j)) * (b k).ofLp j =
      p₀ j * (Real.sqrt (π j) * (b k).ofLp j) / π j
    rw [div_mul_eq_mul_div, div_eq_div_iff hsj hπj.ne']
    calc p₀ j * (b k).ofLp j * π j
        = p₀ j * (b k).ofLp j * (Real.sqrt (π j) * Real.sqrt (π j)) := by rw [hsq]
      _ = p₀ j * (Real.sqrt (π j) * (b k).ofLp j) * Real.sqrt (π j) := by ring
  ext i; rw [discreteEigenExpansion_zero]
  have hi : ∑ k : Fin N, b.repr w k * (b k).ofLp i = p₀ i / Real.sqrt (π i) := by
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      w] using congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u.ofLp i) (b.sum_repr w)
  have hsi : Real.sqrt (π i) ≠ 0 := (Real.sqrt_pos.mpr (discreteStationaryDist_pos hΔ hv i)).ne'
  calc
    ∑ k : Fin N, discreteFPOCoeffs hΔ hv p₀ k * discreteFPOEigenbasis hΔ hv k i =
      Real.sqrt (π i) * ∑ k : Fin N, b.repr w k * (b k).ofLp i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hrepr k, discreteFPOEigenbasis_apply]
      change discreteFPOCoeffs hΔ hv p₀ k * (Real.sqrt (π i) * (b k).ofLp i) =
        Real.sqrt (π i) * (discreteFPOCoeffs hΔ hv p₀ k * (b k).ofLp i)
      ring
    _ = p₀ i := by rw [hi, mul_div_cancel₀ _ hsi]

/-- **Leading eigenvalue `\lambda_0 = 0` and strict spectral gap `\lambda_1 < 0`** for
`discreteFPO N Δ v` whenever `2 ≤ N`, `0 < Δ`, and `∀ j, |v j| * Δ < 2`. -/
theorem discreteFPOEigenvalues_zero_and_spectral_gap {N : ℕ} (hN : 2 ≤ N) {Δ : ℝ} (hΔ : 0 < Δ)
    {v : Fin N → ℝ} (hv : ∀ j, |v j| * Δ < 2) :
    discreteFPOEigenvalues hΔ hv ⟨0, by omega⟩ = 0 ∧
      discreteFPOEigenvalues hΔ hv ⟨1, by omega⟩ < 0 := by
  have hne : ∀ k : Fin N, discreteFPOEigenbasis hΔ hv k ≠ 0 := fun k hk ↦ by
    have horth := discreteWeightedInner_discreteFPOEigenbasis hΔ hv k k
    simp only [↓reduceIte, hk, discreteWeightedInner_zero_left] at horth
    exact zero_ne_one horth
  have heig_nonpos : ∀ k : Fin N, discreteFPOEigenvalues hΔ hv k ≤ 0 := fun k ↦
    eigenvalue_nonpos_of_discreteFPO hΔ hv (mulVec_discreteFPOEigenbasis hΔ hv k) (hne k)
  have h0_eq : discreteFPOEigenvalues hΔ hv ⟨0, by omega⟩ = 0 := by
    refine le_antisymm (heig_nonpos ⟨0, by omega⟩) ?_
    by_contra hlt; push Not at hlt
    have hall_neg : ∀ k : Fin N, discreteFPOEigenvalues hΔ hv k < 0 := fun k ↦
      lt_of_le_of_lt (antitone_discreteFPOEigenvalues hΔ hv
        (Fin.le_def.mpr (Nat.zero_le k.1))) hlt
    let π := discreteStationaryDist N Δ v
    have hπ_exp := (discreteEigenExpansion_discreteFPOCoeffs_zero hΔ hv π).symm
    have hcoeff0 : ∀ k : Fin N, discreteFPOCoeffs hΔ hv π k = 0 := fun k ↦ by
      have hsym := discreteWeightedInner_discreteFPO_symm hΔ hv π (discreteFPOEigenbasis hΔ hv k)
      rw [discreteFPO_mulVec_stationaryDist hΔ hv, discreteWeightedInner_zero_left,
        mulVec_discreteFPOEigenbasis hΔ hv k, discreteWeightedInner_smul_right] at hsym
      exact (mul_eq_zero.mp hsym.symm).resolve_left (hall_neg k).ne
    have hπ0 : ∀ i : Fin N, π i = 0 := fun i ↦ by
      have hi := congrFun hπ_exp i; rw [discreteEigenExpansion_zero] at hi
      simpa only [hcoeff0, zero_mul, Finset.sum_const_zero] using hi
    have hsum1 := sum_discreteStationaryDist hN hΔ hv
    simp only [show discreteStationaryDist N Δ v = π from rfl, hπ0, Finset.sum_const_zero] at hsum1
    exact zero_ne_one hsum1
  refine ⟨h0_eq, lt_of_le_of_ne (heig_nonpos ⟨1, by omega⟩) ?_⟩
  intro h1_eq
  have hk0 : discreteFPO N Δ v *ᵥ discreteFPOEigenbasis hΔ hv ⟨0, by omega⟩ = 0 := by
    simpa only [h0_eq, zero_smul] using mulVec_discreteFPOEigenbasis hΔ hv ⟨0, by omega⟩
  have hk1 : discreteFPO N Δ v *ᵥ discreteFPOEigenbasis hΔ hv ⟨1, by omega⟩ = 0 := by
    simpa only [h1_eq, zero_smul] using mulVec_discreteFPOEigenbasis hΔ hv ⟨1, by omega⟩
  obtain ⟨c0, hc0⟩ := (discreteFPO_mulVec_eq_zero_iff hN hΔ hv _).mp hk0
  obtain ⟨c1, hc1⟩ := (discreteFPO_mulVec_eq_zero_iff hN hΔ hv _).mp hk1
  have hc0_ne : c0 ≠ 0 := fun h0 ↦ hne ⟨0, by omega⟩ (by rw [hc0, h0, zero_smul])
  have hc1_ne : c1 ≠ 0 := fun h1 ↦ hne ⟨1, by omega⟩ (by rw [hc1, h1, zero_smul])
  have horth01 := discreteWeightedInner_discreteFPOEigenbasis hΔ hv ⟨0, by omega⟩ ⟨1, by omega⟩
  have h01_ne : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := fun h ↦ by
    have hval := congrArg Fin.val h; dsimp at hval; omega
  simp only [h01_ne, ↓reduceIte] at horth01
  rw [hc0, hc1, discreteWeightedInner_smul_left, discreteWeightedInner_smul_right,
    discreteWeightedInner_self_right (fun i ↦ (discreteStationaryDist_pos hΔ hv i).ne'),
    sum_discreteStationaryDist hN hΔ hv, mul_one] at horth01
  exact mul_ne_zero hc0_ne hc1_ne horth01

/-- Uniqueness of trajectories: every differentiable solution of `\partial_t p_t = L^\dagger p_t`
on `[0, T]` coincides with the canonical `discreteEigenExpansion` of `p 0`. -/
theorem eq_discreteEigenExpansion_of_hasDerivAt {N : ℕ} {Δ T : ℝ} (hΔ : 0 < Δ)
    {v : Fin N → ℝ} (hv : ∀ j, |v j| * Δ < 2) {p : ℝ → Fin N → ℝ}
    (hp : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin N,
      HasDerivAt (fun s ↦ p s i) ((discreteFPO N Δ v *ᵥ p t) i) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    p t = discreteEigenExpansion (discreteFPOCoeffs hΔ hv (p 0))
      (discreteFPOEigenvalues hΔ hv) (discreteFPOEigenbasis hΔ hv) t := by
  have hcoord : ∀ k : Fin N, discreteFPOCoeffs hΔ hv (p t) k =
      discreteFPOCoeffs hΔ hv (p 0) k * Real.exp (discreteFPOEigenvalues hΔ hv k * t) := by
    intro k
    let r := discreteFPOEigenvalues hΔ hv k
    let g : ℝ → ℝ := fun s ↦ Real.exp (-(r * s)) * discreteFPOCoeffs hΔ hv (p s) k
    have hg_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivAt g 0 s := fun s hs ↦ by
      have hinner : HasDerivAt (fun τ ↦ discreteFPOCoeffs hΔ hv (p τ) k)
          (r * discreteFPOCoeffs hΔ hv (p s) k) s := by
        have hsum := hasDerivAt_fin_sum (f := fun τ i ↦ p τ i * (discreteFPOEigenbasis hΔ hv k i /
          discreteStationaryDist N Δ v i)) (fun i ↦ (hp s hs i).mul_const _)
        have hfn : (fun τ ↦ ∑ i : Fin N, p τ i * (discreteFPOEigenbasis hΔ hv k i /
            discreteStationaryDist N Δ v i)) = fun τ ↦ discreteFPOCoeffs hΔ hv (p τ) k := by
          ext τ; simp [discreteFPOCoeffs_apply, mul_div_assoc]
        have hval : (∑ i : Fin N, (discreteFPO N Δ v *ᵥ p s) i * (discreteFPOEigenbasis hΔ hv k i /
            discreteStationaryDist N Δ v i)) = r * discreteFPOCoeffs hΔ hv (p s) k := by
          have hsym := discreteWeightedInner_discreteFPO_symm hΔ hv (p s)
            (discreteFPOEigenbasis hΔ hv k)
          rw [mulVec_discreteFPOEigenbasis hΔ hv k, discreteWeightedInner_smul_right] at hsym
          exact (by simp [mul_div_assoc] : (∑ i : Fin N, (discreteFPO N Δ v *ᵥ p s) i *
            (discreteFPOEigenbasis hΔ hv k i / discreteStationaryDist N Δ v i)) =
            discreteWeightedInner (discreteStationaryDist N Δ v) (discreteFPO N Δ v *ᵥ p s)
              (discreteFPOEigenbasis hΔ hv k)).trans hsym
        rwa [hfn, hval] at hsum
      have hexp : HasDerivAt (fun τ ↦ Real.exp (-(r * τ))) (Real.exp (-(r * s)) * (-r)) s := by
        simpa only [id_eq, mul_one, neg_mul] using ((hasDerivAt_id s).const_mul (-r)).exp
      convert hexp.mul hinner using 1; ring
    have hg_eq : Real.exp (-(r * t)) * discreteFPOCoeffs hΔ hv (p t) k =
        discreteFPOCoeffs hΔ hv (p 0) k := by
      simpa only [g, mul_zero, neg_zero, Real.exp_zero, one_mul] using
        constant_of_has_deriv_right_zero
          (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
          (fun s hs ↦ (hg_deriv s (Set.mem_Icc_of_Ico hs)).hasDerivWithinAt) t ht
    rw [show discreteFPOCoeffs hΔ hv (p t) k =
      Real.exp (r * t) * (Real.exp (-(r * t)) * discreteFPOCoeffs hΔ hv (p t) k) by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul], hg_eq, mul_comm]
  conv_lhs => rw [← discreteEigenExpansion_discreteFPOCoeffs_zero hΔ hv (p t)]
  ext i; rw [discreteEigenExpansion_zero, discreteEigenExpansion_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hcoord k]

/-- **Exponential `\ell^2(\pi^{-1})` relaxation at rate `|\lambda_1| = T_{\mathrm{mix}}^{-1}`**:
for any initial probability vector `p₀` (`\sum_i p_0(i) = 1`) and `t ≥ 0`, the discrete
eigenexpansion `p(t)` converges to `discreteStationaryDist N Δ v` at rate `|\lambda_1|`. -/
theorem discreteEigenExpansion_weighted_dist_le {N : ℕ} (hN : 2 ≤ N) {Δ : ℝ} (hΔ : 0 < Δ)
    {v : Fin N → ℝ} (hv : ∀ j, |v j| * Δ < 2) {p₀ : Fin N → ℝ}
    (hp₀ : ∑ i : Fin N, p₀ i = 1) {t : ℝ} (ht : 0 ≤ t) :
    let π := discreteStationaryDist N Δ v
    let r₁ := discreteFPOEigenvalues hΔ hv ⟨1, by omega⟩
    let p := discreteEigenExpansion (discreteFPOCoeffs hΔ hv p₀)
      (discreteFPOEigenvalues hΔ hv) (discreteFPOEigenbasis hΔ hv)
    discreteWeightedInner π (p t - π) (p t - π) ≤
      Real.exp (-2 * t / discreteSpectralMixingTime r₁) *
        discreteWeightedInner π (p₀ - π) (p₀ - π) := by
  let π := discreteStationaryDist N Δ v
  let eig := discreteFPOEigenvalues hΔ hv
  let ψ := discreteFPOEigenbasis hΔ hv
  obtain ⟨hr0, hr1⟩ := discreteFPOEigenvalues_zero_and_spectral_gap hN hΔ hv
  have hk0 : discreteFPO N Δ v *ᵥ ψ ⟨0, by omega⟩ = 0 := by
    simpa only [eig, ψ, hr0, zero_smul] using mulVec_discreteFPOEigenbasis hΔ hv ⟨0, by omega⟩
  obtain ⟨s, hs⟩ := (discreteFPO_mulVec_eq_zero_iff hN hΔ hv (ψ ⟨0, by omega⟩)).mp hk0
  have hs_sq : s * s = 1 := by
    have horth0 := discreteWeightedInner_discreteFPOEigenbasis hΔ hv ⟨0, by omega⟩ ⟨0, by omega⟩
    simp only [↓reduceIte] at horth0
    change discreteWeightedInner π (ψ ⟨0, by omega⟩) (ψ ⟨0, by omega⟩) = 1 at horth0
    rw [hs, discreteWeightedInner_smul_left, discreteWeightedInner_smul_right,
      discreteWeightedInner_self_right (fun i ↦ (discreteStationaryDist_pos hΔ hv i).ne'),
      sum_discreteStationaryDist hN hΔ hv, mul_one] at horth0
    exact horth0
  have hmode0 : ∀ i : Fin N,
      discreteFPOCoeffs hΔ hv p₀ ⟨0, by omega⟩ * ψ ⟨0, by omega⟩ i = π i := fun i ↦ by
    rw [discreteFPOCoeffs_apply]
    change discreteWeightedInner π p₀ (ψ ⟨0, by omega⟩) * ψ ⟨0, by omega⟩ i = π i
    rw [hs, discreteWeightedInner_smul_right,
      discreteWeightedInner_self_right (fun j ↦ (discreteStationaryDist_pos hΔ hv j).ne'), hp₀,
      mul_one, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hs_sq, one_mul]
  let c' : Fin (N - 1) → ℝ := fun m ↦ discreteFPOCoeffs hΔ hv p₀ ⟨m.1 + 1, by omega⟩
  let eig' : Fin (N - 1) → ℝ := fun m ↦ eig ⟨m.1 + 1, by omega⟩
  let ψ' : Fin (N - 1) → Fin N → ℝ := fun m ↦ ψ ⟨m.1 + 1, by omega⟩
  have hsplit : ∀ τ : ℝ,
      discreteEigenExpansion (discreteFPOCoeffs hΔ hv p₀) eig ψ τ - π =
        discreteEigenExpansion c' eig' ψ' τ := fun τ ↦ funext fun i ↦ by
    rw [Pi.sub_apply, discreteEigenExpansion_apply, discreteEigenExpansion_apply]
    have hbij : (∑ k : Fin N, discreteFPOCoeffs hΔ hv p₀ k * Real.exp (eig k * τ) * ψ k i) =
        discreteFPOCoeffs hΔ hv p₀ ⟨0, by omega⟩ * Real.exp (eig ⟨0, by omega⟩ * τ) *
          ψ ⟨0, by omega⟩ i +
        ∑ m : Fin (N - 1), c' m * Real.exp (eig' m * τ) * ψ' m i := by
      obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, by omega⟩
      rw [Fin.sum_univ_succ]; rfl
    have hr0' : eig ⟨0, by omega⟩ = 0 := hr0
    rw [hbij, hr0', zero_mul, Real.exp_zero, mul_one, hmode0 i, add_sub_cancel_left]
  have horth' : ∀ m n : Fin (N - 1),
      discreteWeightedInner π (ψ' m) (ψ' n) = if m = n then 1 else 0 := fun m n ↦ by
    change discreteWeightedInner (discreteStationaryDist N Δ v)
      (discreteFPOEigenbasis hΔ hv ⟨m.1 + 1, by omega⟩)
      (discreteFPOEigenbasis hΔ hv ⟨n.1 + 1, by omega⟩) = if m = n then 1 else 0
    rw [discreteWeightedInner_discreteFPOEigenbasis hΔ hv]
    simp only [show (⟨m.1 + 1, by omega⟩ : Fin N) = ⟨n.1 + 1, by omega⟩ ↔ m = n by
      simp [Fin.ext_iff]]
  have heig_le' : ∀ m : Fin (N - 1), eig' m ≤ eig ⟨1, by omega⟩ := fun m ↦
    antitone_discreteFPOEigenvalues hΔ hv (Fin.le_def.mpr (by dsimp; omega))
  have hdecay := discreteWeightedInner_discreteEigenExpansion_le c' horth' hr1.le heig_le' ht
  have h0_eq : p₀ - π = discreteEigenExpansion c' eig' ψ' 0 := by
    rw [← hsplit 0, discreteEigenExpansion_discreteFPOCoeffs_zero hΔ hv p₀]
  change discreteWeightedInner π (discreteEigenExpansion (discreteFPOCoeffs hΔ hv p₀) eig ψ t - π)
      (discreteEigenExpansion (discreteFPOCoeffs hΔ hv p₀) eig ψ t - π) ≤
    Real.exp (-2 * t / discreteSpectralMixingTime (eig ⟨1, by omega⟩)) *
      discreteWeightedInner π (p₀ - π) (p₀ - π)
  rw [hsplit t, h0_eq]; exact hdecay

/-! ### 6. Non-Vacuity Witness on a Genuine Grid Configuration -/

/-- Non-vacuity witness: on `[-1, 1]` with `N = 3` (`\Delta = 1`) and Ornstein–Uhlenbeck score
drift `v(x) = -x`, all hypotheses (`2 ≤ N`, `0 < \Delta`, `∀ j, |v_j| \Delta < 2`) hold
simultaneously, yielding a normalized stationary law and strict spectral gap `\lambda_1 < 0`. -/
theorem discreteFPO_ornsteinUhlenbeck_witness :
    let Δ : ℝ := gridStep 1 3
    let v : Fin 3 → ℝ := fun j ↦ -gridPoint 1 3 j
    ∃ (hΔ : 0 < Δ) (hv : ∀ j : Fin 3, |v j| * Δ < 2),
      (∑ i : Fin 3, discreteStationaryDist 3 Δ v i = 1) ∧
      discreteFPOEigenvalues hΔ hv ⟨1, by omega⟩ < 0 := by
  have hΔ : 0 < gridStep 1 3 := by norm_num [gridStep_def]
  have hv : ∀ j : Fin 3, |-gridPoint 1 3 j| * gridStep 1 3 < 2 := fun j ↦ by
    fin_cases j <;> norm_num [gridPoint_def, gridStep_def]
  exact ⟨hΔ, hv, sum_discreteStationaryDist (by omega) hΔ hv,
    (discreteFPOEigenvalues_zero_and_spectral_gap (by omega) hΔ hv).2⟩

end Papers.arxiv_2610_02081
