module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Duraisamy, "Fully Discrete Active
   Flux Method based on Transported Acoustic Increments for the Compressible Euler Equations",
   arXiv:2605.12915, https://arxiv.org/abs/2605.12915. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.RadialEquations
public import PaperLib.NumericalAnalysis.FiniteElement.BiquadraticQ2
public import PaperLib.NumericalAnalysis.FiniteElement.BiquadraticQ2Error
public import PaperLib.NumericalAnalysis.FiniteVolume.SpaceTimeSimpson
public import PaperLib.NumericalAnalysis.SemiLagrangian.PicardFootpoint
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Module

/-!
# Two-Dimensional Active Flux Infrastructure, $Q_2$ Reconstruction, and Conservative Updates

Formalization of the two-dimensional compressible Euler Active Flux infrastructure, biquadratic
($Q_2$) primitive reconstruction with conservative Simpson cell-center inversion, two-step Picard
characteristic advection, Roe--Barsukow additive point evolution, unsplit space-time Simpson
cell-average conservation, and the semi-discrete method-of-lines Active Flux operators from
Sections 2, 3.1, 5, and Appendix A of Duraisamy (`arXiv:2605.12915v1`):

1. **2D ideal-gas compressible Euler states, fluxes, and entropy** (Section 2, Section 5):
   `primToCons2D`, `consToPrim2D`, `soundSpeedSq2D` (bridged to
   `CompressibleEuler.polytropicSoundSpeedSq`), `soundSpeed2D`, `acousticImpedance2D`,
   `eulerFluxX2D`, `eulerFluxY2D`, `IsPhysicalPrim2D`, `IsPhysicalCons2D`, and `mathEntropy2D`,
   together with conservative/primitive bijectivity on positive-density states, physical-domain
   equivalence, positivity of sound speed and acoustic impedance, and isentropic vanishing of
   mathematical entropy.
2. **2D periodic Cartesian Active Flux degrees of freedom, center inversion, and $Q_2$ continuity**
   (Section 2, L344–355 `\label{eq:center-node}`):
   `ActiveFluxField2D`, `uniformActiveFluxField2D`, `localBoundaryConsNodes`,
   `recoveredCenterCons`, `localConsNodes`, `recoveredCenterPrim`, `localPrimNodes`, and
   `cellPrimReconstruct`, proving the explicit Simpson inversion formula, exact cell-average
   consistency `FiniteElement.simpsonAvg2D (localConsNodes γ Z i j) = Z.cellAvg i j`, uniform-state
   preservation, and global inter-element $C^0$ continuity across vertical and horizontal cell
   interfaces.
3. **Two-step Picard advection, Roe--Barsukow additive point update, and space-time Simpson
   conservation** (Section 3.1, Eqs. `\label{eq:adv-footpoint}`):
   `primVelocity2D`, `eulerConvectiveFoot2D`, `eulerPicardAdvect2D` with third-order $O(\tau^3)$
   local temporal accuracy, `rbPointUpdate`, spatial and space-time Simpson interface fluxes
   `eulerVertSimpsonFlux`, `eulerHorizSimpsonFlux`, `eulerSpaceTimeVertFlux`,
   `eulerSpaceTimeHorizFlux`, and the conservative cell-average update `eulerCellAvgUpdate`,
   proving exact global conservation on `ZMod Nx × ZMod Ny` and uniform-state preservation.
4. **Semi-discrete method-of-lines Active Flux operators** (Appendix A `\label{sec:semidiscrete}`):
   `semiDiscretePrimRHS` and `semiDiscreteCellAvgRHS`, proving vanishing on uniform states,
   exact conservative-flux divergence compatibility for smooth solutions, and exact global
   semi-discrete conservation `∑ i, ∑ j, semiDiscreteCellAvgRHS Nx Ny γ h Z i j = 0`.

## Main declarations

* `Papers.arxiv_2605_12915.primToCons2D`, `Papers.arxiv_2605_12915.consToPrim2D`,
  `Papers.arxiv_2605_12915.soundSpeedSq2D`, `Papers.arxiv_2605_12915.soundSpeed2D`,
  `Papers.arxiv_2605_12915.acousticImpedance2D`, `Papers.arxiv_2605_12915.eulerFluxX2D`,
  `Papers.arxiv_2605_12915.eulerFluxY2D`, `Papers.arxiv_2605_12915.IsPhysicalPrim2D`,
  `Papers.arxiv_2605_12915.IsPhysicalCons2D`, `Papers.arxiv_2605_12915.mathEntropy2D`
* `Papers.arxiv_2605_12915.ActiveFluxField2D`,
  `Papers.arxiv_2605_12915.uniformActiveFluxField2D`,
  `Papers.arxiv_2605_12915.recoveredCenterCons`, `Papers.arxiv_2605_12915.recoveredCenterPrim`,
  `Papers.arxiv_2605_12915.cellPrimReconstruct`
* `Papers.arxiv_2605_12915.eulerConvectiveFoot2D`,
  `Papers.arxiv_2605_12915.eulerPicardAdvect2D`, `Papers.arxiv_2605_12915.rbPointUpdate`,
  `Papers.arxiv_2605_12915.eulerCellAvgUpdate`,
  `Papers.arxiv_2605_12915.sum_eulerCellAvgUpdate`
* `Papers.arxiv_2605_12915.semiDiscretePrimRHS`,
  `Papers.arxiv_2605_12915.semiDiscreteCellAvgRHS`,
  `Papers.arxiv_2605_12915.sum_semiDiscreteCellAvgRHS_eq_zero`

## Source correspondence

* `main.tex` (`arXiv:2605.12915v1`):
  - Section 2 (`\label{sec:infra}`, L279–366)
  - Section 3.1 (`\label{sec:barsukow}`, L375–468)
  - Section 5 (L1401: mathematical entropy)
  - Appendix A (`\label{sec:semidiscrete}`, L2105–2159)

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_12915

open CompressibleEuler FiniteElement NumericalAnalysis NumericalAnalysis.FiniteVolume
open Set Filter Asymptotics
open scoped Topology ContDiff

/-! ### 1. 2D Ideal-Gas Compressible Euler Variables, Fluxes, and Entropy -/

section EulerStates2D

/-- Map a 2D primitive Euler vector `![ρ, u, v, p]` with adiabatic index `γ` to conservative
variables `![ρ, ρ * u, ρ * v, p / (γ - 1) + (1 / 2) * ρ * (u ^ 2 + v ^ 2)]` (Sec. 2). -/
def primToCons2D (γ : ℝ) (W : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![W 0, W 0 * W 1, W 0 * W 2, W 3 / (γ - 1) + (1 / 2) * W 0 * (W 1 ^ 2 + W 2 ^ 2)]
/-- Definitional equation for `primToCons2D`. -/
theorem primToCons2D_def (γ : ℝ) (W : Fin 4 → ℝ) :
    primToCons2D γ W =
      ![W 0, W 0 * W 1, W 0 * W 2, W 3 / (γ - 1) + (1 / 2) * W 0 * (W 1 ^ 2 + W 2 ^ 2)] := by rfl
/-- Density component of `primToCons2D`. -/
@[simp, grind =] theorem primToCons2D_zero (γ : ℝ) (W : Fin 4 → ℝ) :
    primToCons2D γ W 0 = W 0 := by rfl
/-- $x$-momentum component of `primToCons2D`. -/
@[simp, grind =] theorem primToCons2D_one (γ : ℝ) (W : Fin 4 → ℝ) :
    primToCons2D γ W 1 = W 0 * W 1 := by rfl
/-- $y$-momentum component of `primToCons2D`. -/
@[simp, grind =] theorem primToCons2D_two (γ : ℝ) (W : Fin 4 → ℝ) :
    primToCons2D γ W 2 = W 0 * W 2 := by rfl
/-- Total energy component of `primToCons2D`. -/
@[simp, grind =] theorem primToCons2D_three (γ : ℝ) (W : Fin 4 → ℝ) :
    primToCons2D γ W 3 = W 3 / (γ - 1) + (1 / 2) * W 0 * (W 1 ^ 2 + W 2 ^ 2) := by rfl

/-- Map a 2D conservative Euler vector `![ρ, m_x, m_y, E]` with adiabatic index `γ` to primitive
variables `![ρ, m_x / ρ, m_y / ρ, (γ - 1) * (E - (m_x ^ 2 + m_y ^ 2) / (2 * ρ))]` (Sec. 2). -/
def consToPrim2D (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![U 0, U 1 / U 0, U 2 / U 0, (γ - 1) * (U 3 - (U 1 ^ 2 + U 2 ^ 2) / (2 * U 0))]
/-- Definitional equation for `consToPrim2D`. -/
theorem consToPrim2D_def (γ : ℝ) (U : Fin 4 → ℝ) :
    consToPrim2D γ U =
      ![U 0, U 1 / U 0, U 2 / U 0, (γ - 1) * (U 3 - (U 1 ^ 2 + U 2 ^ 2) / (2 * U 0))] := by rfl
/-- Density component of `consToPrim2D`. -/
@[simp, grind =] theorem consToPrim2D_zero (γ : ℝ) (U : Fin 4 → ℝ) :
    consToPrim2D γ U 0 = U 0 := by rfl
/-- $x$-velocity component of `consToPrim2D`. -/
@[simp, grind =] theorem consToPrim2D_one (γ : ℝ) (U : Fin 4 → ℝ) :
    consToPrim2D γ U 1 = U 1 / U 0 := by rfl
/-- $y$-velocity component of `consToPrim2D`. -/
@[simp, grind =] theorem consToPrim2D_two (γ : ℝ) (U : Fin 4 → ℝ) :
    consToPrim2D γ U 2 = U 2 / U 0 := by rfl
/-- Pressure component of `consToPrim2D`. -/
@[simp, grind =] theorem consToPrim2D_three (γ : ℝ) (U : Fin 4 → ℝ) :
    consToPrim2D γ U 3 = (γ - 1) * (U 3 - (U 1 ^ 2 + U 2 ^ 2) / (2 * U 0)) := by rfl

/-- Squared ideal-gas sound speed $c^2 = \gamma p / \rho$ for a 2D primitive vector `W`. -/
def soundSpeedSq2D (γ : ℝ) (W : Fin 4 → ℝ) : ℝ := γ * W 3 / W 0
/-- Definitional equation for `soundSpeedSq2D`. -/
theorem soundSpeedSq2D_def (γ : ℝ) (W : Fin 4 → ℝ) : soundSpeedSq2D γ W = γ * W 3 / W 0 := by rfl
/-- Canonical bridge identifying `soundSpeedSq2D` with
`CompressibleEuler.polytropicSoundSpeedSq`. -/
theorem soundSpeedSq2D_eq_polytropicSoundSpeedSq (γ : ℝ) (W : Fin 4 → ℝ) :
    soundSpeedSq2D γ W = CompressibleEuler.polytropicSoundSpeedSq γ (W 0) (W 3) := by
  rw [soundSpeedSq2D_def, CompressibleEuler.polytropicSoundSpeedSq_def]

/-- Ideal-gas sound speed $c = \sqrt{\gamma p / \rho}$ for a 2D primitive vector `W`. -/
def soundSpeed2D (γ : ℝ) (W : Fin 4 → ℝ) : ℝ := Real.sqrt (soundSpeedSq2D γ W)
/-- Definitional equation for `soundSpeed2D`. -/
theorem soundSpeed2D_def (γ : ℝ) (W : Fin 4 → ℝ) :
    soundSpeed2D γ W = Real.sqrt (soundSpeedSq2D γ W) := by rfl

/-- Acoustic impedance $Z = \rho c$ for a 2D primitive vector `W`. -/
def acousticImpedance2D (γ : ℝ) (W : Fin 4 → ℝ) : ℝ := W 0 * soundSpeed2D γ W
/-- Definitional equation for `acousticImpedance2D`. -/
theorem acousticImpedance2D_def (γ : ℝ) (W : Fin 4 → ℝ) :
    acousticImpedance2D γ W = W 0 * soundSpeed2D γ W := by rfl

/-- The $x$-direction 2D compressible Euler flux $\bm F(\bm W)$ evaluated on primitive variables. -/
def eulerFluxX2D (γ : ℝ) (W : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![W 0 * W 1, W 0 * W 1 ^ 2 + W 3, W 0 * W 1 * W 2,
    (W 3 / (γ - 1) + (1 / 2) * W 0 * (W 1 ^ 2 + W 2 ^ 2) + W 3) * W 1]
/-- Definitional equation for `eulerFluxX2D`. -/
theorem eulerFluxX2D_def (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerFluxX2D γ W =
      ![W 0 * W 1, W 0 * W 1 ^ 2 + W 3, W 0 * W 1 * W 2,
        (W 3 / (γ - 1) + (1 / 2) * W 0 * (W 1 ^ 2 + W 2 ^ 2) + W 3) * W 1] := by rfl
/-- Mass-flux component of `eulerFluxX2D`. -/
@[simp, grind =] theorem eulerFluxX2D_zero (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerFluxX2D γ W 0 = W 0 * W 1 := by rfl
/-- Normal momentum-flux component of `eulerFluxX2D`. -/
@[simp, grind =] theorem eulerFluxX2D_one (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerFluxX2D γ W 1 = W 0 * W 1 ^ 2 + W 3 := by rfl
/-- Transverse momentum-flux component of `eulerFluxX2D`. -/
@[simp, grind =] theorem eulerFluxX2D_two (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerFluxX2D γ W 2 = W 0 * W 1 * W 2 := by rfl
/-- Energy-flux component of `eulerFluxX2D`. -/
@[simp, grind =] theorem eulerFluxX2D_three (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerFluxX2D γ W 3 =
      (W 3 / (γ - 1) + (1 / 2) * W 0 * (W 1 ^ 2 + W 2 ^ 2) + W 3) * W 1 := by rfl

/-- The $y$-direction 2D compressible Euler flux $\bm G(\bm W)$ evaluated on primitive variables. -/
def eulerFluxY2D (γ : ℝ) (W : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![W 0 * W 2, W 0 * W 1 * W 2, W 0 * W 2 ^ 2 + W 3,
    (W 3 / (γ - 1) + (1 / 2) * W 0 * (W 1 ^ 2 + W 2 ^ 2) + W 3) * W 2]
/-- Definitional equation for `eulerFluxY2D`. -/
theorem eulerFluxY2D_def (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerFluxY2D γ W =
      ![W 0 * W 2, W 0 * W 1 * W 2, W 0 * W 2 ^ 2 + W 3,
        (W 3 / (γ - 1) + (1 / 2) * W 0 * (W 1 ^ 2 + W 2 ^ 2) + W 3) * W 2] := by rfl
/-- Mass-flux component of `eulerFluxY2D`. -/
@[simp, grind =] theorem eulerFluxY2D_zero (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerFluxY2D γ W 0 = W 0 * W 2 := by rfl
/-- Transverse momentum-flux component of `eulerFluxY2D`. -/
@[simp, grind =] theorem eulerFluxY2D_one (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerFluxY2D γ W 1 = W 0 * W 1 * W 2 := by rfl
/-- Normal momentum-flux component of `eulerFluxY2D`. -/
@[simp, grind =] theorem eulerFluxY2D_two (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerFluxY2D γ W 2 = W 0 * W 2 ^ 2 + W 3 := by rfl
/-- Energy-flux component of `eulerFluxY2D`. -/
@[simp, grind =] theorem eulerFluxY2D_three (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerFluxY2D γ W 3 =
      (W 3 / (γ - 1) + (1 / 2) * W 0 * (W 1 ^ 2 + W 2 ^ 2) + W 3) * W 2 := by rfl

/-- Physical admissibility predicate for a 2D primitive vector (`1 < γ`, `0 < ρ`, `0 < p`). -/
def IsPhysicalPrim2D (γ : ℝ) (W : Fin 4 → ℝ) : Prop := 1 < γ ∧ 0 < W 0 ∧ 0 < W 3
/-- Definitional equation for `IsPhysicalPrim2D`. -/
theorem isPhysicalPrim2D_def (γ : ℝ) (W : Fin 4 → ℝ) :
    IsPhysicalPrim2D γ W = (1 < γ ∧ 0 < W 0 ∧ 0 < W 3) := by rfl
/-- Unfolding equivalence for `IsPhysicalPrim2D`. -/
theorem isPhysicalPrim2D_iff (γ : ℝ) (W : Fin 4 → ℝ) :
    IsPhysicalPrim2D γ W ↔ 1 < γ ∧ 0 < W 0 ∧ 0 < W 3 := Iff.rfl

/-- Physical admissibility predicate for a 2D conservative vector (`1 < γ`, `0 < ρ`, `0 < p(U)`). -/
def IsPhysicalCons2D (γ : ℝ) (U : Fin 4 → ℝ) : Prop :=
  1 < γ ∧ 0 < U 0 ∧ 0 < (γ - 1) * (U 3 - ((U 1) ^ 2 + (U 2) ^ 2) / (2 * U 0))
/-- Definitional equation for `IsPhysicalCons2D`. -/
theorem isPhysicalCons2D_def (γ : ℝ) (U : Fin 4 → ℝ) :
    IsPhysicalCons2D γ U =
      (1 < γ ∧ 0 < U 0 ∧ 0 < (γ - 1) * (U 3 - ((U 1) ^ 2 + (U 2) ^ 2) / (2 * U 0))) := by rfl
/-- Unfolding equivalence for `IsPhysicalCons2D`. -/
theorem isPhysicalCons2D_iff (γ : ℝ) (U : Fin 4 → ℝ) :
    IsPhysicalCons2D γ U ↔
      1 < γ ∧ 0 < U 0 ∧ 0 < (γ - 1) * (U 3 - ((U 1) ^ 2 + (U 2) ^ 2) / (2 * U 0)) := Iff.rfl

/-- Mathematical entropy density $-\rho \log(p / \rho^\gamma)$ for a 2D primitive Euler vector
(Sec. 5). -/
def mathEntropy2D (γ : ℝ) (W : Fin 4 → ℝ) : ℝ := -(W 0 * Real.log (W 3 / (W 0) ^ γ))
/-- Definitional equation for `mathEntropy2D`. -/
theorem mathEntropy2D_def (γ : ℝ) (W : Fin 4 → ℝ) :
    mathEntropy2D γ W = -(W 0 * Real.log (W 3 / (W 0) ^ γ)) := by rfl

/-- Exact left inverse: `consToPrim2D γ (primToCons2D γ W) = W` whenever `γ ≠ 1` and `W 0 ≠ 0`. -/
theorem consToPrim2D_primToCons2D {γ : ℝ} {W : Fin 4 → ℝ} (hγ : γ ≠ 1) (hρ : W 0 ≠ 0) :
    consToPrim2D γ (primToCons2D γ W) = W := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  ext k; fin_cases k
  · simp
  · simp [mul_div_cancel_left₀ _ hρ]
  · simp [mul_div_cancel_left₀ _ hρ]
  · change consToPrim2D γ (primToCons2D γ W) 3 = W 3
    simp only [consToPrim2D_three, primToCons2D_zero, primToCons2D_one,
      primToCons2D_two, primToCons2D_three]
    field_simp [hγ1, hρ]; ring

/-- Exact right inverse: `primToCons2D γ (consToPrim2D γ U) = U` whenever `γ ≠ 1` and `U 0 ≠ 0`. -/
theorem primToCons2D_consToPrim2D {γ : ℝ} {U : Fin 4 → ℝ} (hγ : γ ≠ 1) (hρ : U 0 ≠ 0) :
    primToCons2D γ (consToPrim2D γ U) = U := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  ext k; fin_cases k
  · simp
  · simp [mul_div_cancel₀ _ hρ]
  · simp [mul_div_cancel₀ _ hρ]
  · change primToCons2D γ (consToPrim2D γ U) 3 = U 3
    simp only [primToCons2D_three, consToPrim2D_zero, consToPrim2D_one,
      consToPrim2D_two, consToPrim2D_three]
    field_simp [hγ1, hρ]; ring

/-- Physical admissibility of `primToCons2D γ W` is equivalent to `IsPhysicalPrim2D γ W`. -/
@[simp, grind =]
theorem isPhysicalCons2D_primToCons2D_iff (γ : ℝ) (W : Fin 4 → ℝ) :
    IsPhysicalCons2D γ (primToCons2D γ W) ↔ IsPhysicalPrim2D γ W := by
  constructor
  · rintro ⟨hγ, hρ, hp⟩; refine ⟨hγ, hρ, ?_⟩
    have heq : (γ - 1) * (primToCons2D γ W 3 - (primToCons2D γ W 1 ^ 2 +
        primToCons2D γ W 2 ^ 2) / (2 * primToCons2D γ W 0)) = W 3 := by
      simp only [primToCons2D_zero, primToCons2D_one, primToCons2D_two, primToCons2D_three]
      field_simp [sub_ne_zero.mpr hγ.ne', hρ.ne']; ring
    rwa [heq] at hp
  · rintro ⟨hγ, hρ, hp⟩; refine ⟨hγ, hρ, ?_⟩
    have heq : (γ - 1) * (primToCons2D γ W 3 - (primToCons2D γ W 1 ^ 2 +
        primToCons2D γ W 2 ^ 2) / (2 * primToCons2D γ W 0)) = W 3 := by
      simp only [primToCons2D_zero, primToCons2D_one, primToCons2D_two, primToCons2D_three]
      field_simp [sub_ne_zero.mpr hγ.ne', hρ.ne']; ring
    rwa [heq]

/-- Physical admissibility of `consToPrim2D γ U` is equivalent to `IsPhysicalCons2D γ U`. -/
@[simp, grind =]
theorem isPhysicalPrim2D_consToPrim2D_iff (γ : ℝ) (U : Fin 4 → ℝ) :
    IsPhysicalPrim2D γ (consToPrim2D γ U) ↔ IsPhysicalCons2D γ U := by
  simp [isPhysicalPrim2D_iff, isPhysicalCons2D_iff]

/-- Positivity of squared sound speed on physical primitive states. -/
theorem soundSpeedSq2D_pos {γ : ℝ} {W : Fin 4 → ℝ} (hW : IsPhysicalPrim2D γ W) :
    0 < soundSpeedSq2D γ W := by
  rw [soundSpeedSq2D_def]; exact div_pos (mul_pos (by linarith [hW.1]) hW.2.2) hW.2.1

/-- Positivity of sound speed on physical primitive states. -/
theorem soundSpeed2D_pos {γ : ℝ} {W : Fin 4 → ℝ} (hW : IsPhysicalPrim2D γ W) :
    0 < soundSpeed2D γ W := by
  rw [soundSpeed2D_def]; exact Real.sqrt_pos.mpr (soundSpeedSq2D_pos hW)

/-- Squaring `soundSpeed2D` recovers `soundSpeedSq2D` on physical primitive states. -/
theorem soundSpeed2D_sq {γ : ℝ} {W : Fin 4 → ℝ} (hW : IsPhysicalPrim2D γ W) :
    soundSpeed2D γ W ^ 2 = soundSpeedSq2D γ W := by
  rw [soundSpeed2D_def]; exact Real.sq_sqrt (soundSpeedSq2D_pos hW).le

/-- Positivity of acoustic impedance $Z = \rho c$ on physical primitive states. -/
theorem acousticImpedance2D_pos {γ : ℝ} {W : Fin 4 → ℝ} (hW : IsPhysicalPrim2D γ W) :
    0 < acousticImpedance2D γ W := by
  rw [acousticImpedance2D_def]; exact mul_pos hW.2.1 (soundSpeed2D_pos hW)

/-- Mathematical entropy vanishes on isentropic states satisfying `p = ρ ^ γ` and `0 < ρ`
(including the isentropic vortex initial data of Sec. 5.1). -/
theorem mathEntropy2D_isentropic_eq_zero {γ : ℝ} {W : Fin 4 → ℝ}
    (hρ : 0 < W 0) (hp : W 3 = W 0 ^ γ) : mathEntropy2D γ W = 0 := by
  have hpow : 0 < W 0 ^ γ := Real.rpow_pos_of_pos hρ γ
  rw [mathEntropy2D_def, hp, div_self hpow.ne', Real.log_one, mul_zero, neg_zero]

end EulerStates2D

/-! ### 2. 2D Periodic Cartesian Active Flux DOF Carrier, Center Inversion, and $Q_2$ Continuity -/

section ActiveFluxDOF2D

/-- Two-dimensional periodic Cartesian Active Flux degrees of freedom on an $N_x \times N_y$ grid
(Sec. 2): conservative cell averages $\overline{\bm U}_{i,j}$ together with primitive point values
at vertices $\bm W^V_{i,j}$, vertical-edge midpoints $\bm W^{E_v}_{i,j}$, and horizontal-edge
midpoints $\bm W^{E_h}_{i,j}$. -/
@[ext]
structure ActiveFluxField2D (Nx Ny : ℕ) where
  /-- Conservative cell average $\overline{\bm U}_{i,j}$ on cell $C_{i,j}$. -/
  cellAvg : ZMod Nx → ZMod Ny → (Fin 4 → ℝ)
  /-- Primitive vertex value $\bm W^V_{i,j}$ at $(x_i, y_j)$. -/
  vertex : ZMod Nx → ZMod Ny → (Fin 4 → ℝ)
  /-- Primitive vertical-edge midpoint value $\bm W^{E_v}_{i,j}$ at $(x_i, y_{j+1/2})$. -/
  vertEdge : ZMod Nx → ZMod Ny → (Fin 4 → ℝ)
  /-- Primitive horizontal-edge midpoint value $\bm W^{E_h}_{i,j}$ at $(x_{i+1/2}, y_j)$. -/
  horizEdge : ZMod Nx → ZMod Ny → (Fin 4 → ℝ)

/-- Spatially uniform Active Flux field generated by a constant primitive vector `W₀`. -/
def uniformActiveFluxField2D (Nx Ny : ℕ) (γ : ℝ) (W₀ : Fin 4 → ℝ) : ActiveFluxField2D Nx Ny where
  cellAvg _ _ := primToCons2D γ W₀
  vertex _ _ := W₀
  vertEdge _ _ := W₀
  horizEdge _ _ := W₀
/-- Definitional equation for `uniformActiveFluxField2D`. -/
theorem uniformActiveFluxField2D_def (Nx Ny : ℕ) (γ : ℝ) (W₀ : Fin 4 → ℝ) :
    uniformActiveFluxField2D Nx Ny γ W₀ =
      ⟨fun _ _ ↦ primToCons2D γ W₀, fun _ _ ↦ W₀, fun _ _ ↦ W₀, fun _ _ ↦ W₀⟩ := by rfl
/-- Cell-average field of `uniformActiveFluxField2D`. -/
@[simp, grind =] theorem uniformActiveFluxField2D_cellAvg (Nx Ny : ℕ) (γ : ℝ) (W₀ : Fin 4 → ℝ)
    (i : ZMod Nx) (j : ZMod Ny) :
    (uniformActiveFluxField2D Nx Ny γ W₀).cellAvg i j = primToCons2D γ W₀ := by rfl
/-- Vertex field of `uniformActiveFluxField2D`. -/
@[simp, grind =] theorem uniformActiveFluxField2D_vertex (Nx Ny : ℕ) (γ : ℝ) (W₀ : Fin 4 → ℝ)
    (i : ZMod Nx) (j : ZMod Ny) :
    (uniformActiveFluxField2D Nx Ny γ W₀).vertex i j = W₀ := by rfl
/-- Vertical-edge field of `uniformActiveFluxField2D`. -/
@[simp, grind =] theorem uniformActiveFluxField2D_vertEdge (Nx Ny : ℕ) (γ : ℝ) (W₀ : Fin 4 → ℝ)
    (i : ZMod Nx) (j : ZMod Ny) :
    (uniformActiveFluxField2D Nx Ny γ W₀).vertEdge i j = W₀ := by rfl
/-- Horizontal-edge field of `uniformActiveFluxField2D`. -/
@[simp, grind =] theorem uniformActiveFluxField2D_horizEdge (Nx Ny : ℕ) (γ : ℝ) (W₀ : Fin 4 → ℝ)
    (i : ZMod Nx) (j : ZMod Ny) :
    (uniformActiveFluxField2D Nx Ny γ W₀).horizEdge i j = W₀ := by rfl

/-- Nine-node cell boundary conservative array on cell $C_{i,j}$, placing `primToCons2D γ` of the
four corners `(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)` and four edge midpoints
`(horizEdge i j, horizEdge i (j + 1), vertEdge i j, vertEdge (i + 1) j)` on the boundary nodes of
`Fin 3 × Fin 3` and `0` at the interior center `(1, 1)`. -/
def localBoundaryConsNodes {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) (a b : Fin 3) : Fin 4 → ℝ :=
  match a, b with
  | 0, 0 => primToCons2D γ (Z.vertex i j) | 2, 0 => primToCons2D γ (Z.vertex (i + 1) j)
  | 0, 2 => primToCons2D γ (Z.vertex i (j + 1)) | 2, 2 => primToCons2D γ (Z.vertex (i + 1) (j + 1))
  | 1, 0 => primToCons2D γ (Z.horizEdge i j) | 1, 2 => primToCons2D γ (Z.horizEdge i (j + 1))
  | 0, 1 => primToCons2D γ (Z.vertEdge i j) | 2, 1 => primToCons2D γ (Z.vertEdge (i + 1) j)
  | 1, 1 => 0
/-- Definitional equation for `localBoundaryConsNodes`. -/
theorem localBoundaryConsNodes_def {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) (a b : Fin 3) :
    localBoundaryConsNodes γ Z i j a b = match a, b with
      | 0, 0 => primToCons2D γ (Z.vertex i j) | 2, 0 => primToCons2D γ (Z.vertex (i + 1) j)
      | 0, 2 => primToCons2D γ (Z.vertex i (j + 1))
      | 2, 2 => primToCons2D γ (Z.vertex (i + 1) (j + 1))
      | 1, 0 => primToCons2D γ (Z.horizEdge i j) | 1, 2 => primToCons2D γ (Z.horizEdge i (j + 1))
      | 0, 1 => primToCons2D γ (Z.vertEdge i j) | 2, 1 => primToCons2D γ (Z.vertEdge (i + 1) j)
      | 1, 1 => 0 := by rfl
/-- Bottom-left corner `(0, 0)` of `localBoundaryConsNodes`. -/
@[simp, grind =] theorem localBoundaryConsNodes_zero_zero {Nx Ny : ℕ} (γ : ℝ)
    (Z : ActiveFluxField2D Nx Ny) (i : ZMod Nx) (j : ZMod Ny) :
    localBoundaryConsNodes γ Z i j 0 0 = primToCons2D γ (Z.vertex i j) := by rfl
/-- Bottom-right corner `(2, 0)` of `localBoundaryConsNodes`. -/
@[simp, grind =] theorem localBoundaryConsNodes_two_zero {Nx Ny : ℕ} (γ : ℝ)
    (Z : ActiveFluxField2D Nx Ny) (i : ZMod Nx) (j : ZMod Ny) :
    localBoundaryConsNodes γ Z i j 2 0 = primToCons2D γ (Z.vertex (i + 1) j) := by rfl
/-- Top-left corner `(0, 2)` of `localBoundaryConsNodes`. -/
@[simp, grind =] theorem localBoundaryConsNodes_zero_two {Nx Ny : ℕ} (γ : ℝ)
    (Z : ActiveFluxField2D Nx Ny) (i : ZMod Nx) (j : ZMod Ny) :
    localBoundaryConsNodes γ Z i j 0 2 = primToCons2D γ (Z.vertex i (j + 1)) := by rfl
/-- Top-right corner `(2, 2)` of `localBoundaryConsNodes`. -/
@[simp, grind =] theorem localBoundaryConsNodes_two_two {Nx Ny : ℕ} (γ : ℝ)
    (Z : ActiveFluxField2D Nx Ny) (i : ZMod Nx) (j : ZMod Ny) :
    localBoundaryConsNodes γ Z i j 2 2 = primToCons2D γ (Z.vertex (i + 1) (j + 1)) := by rfl
/-- Bottom-edge midpoint `(1, 0)` of `localBoundaryConsNodes`. -/
@[simp, grind =] theorem localBoundaryConsNodes_one_zero {Nx Ny : ℕ} (γ : ℝ)
    (Z : ActiveFluxField2D Nx Ny) (i : ZMod Nx) (j : ZMod Ny) :
    localBoundaryConsNodes γ Z i j 1 0 = primToCons2D γ (Z.horizEdge i j) := by rfl
/-- Top-edge midpoint `(1, 2)` of `localBoundaryConsNodes`. -/
@[simp, grind =] theorem localBoundaryConsNodes_one_two {Nx Ny : ℕ} (γ : ℝ)
    (Z : ActiveFluxField2D Nx Ny) (i : ZMod Nx) (j : ZMod Ny) :
    localBoundaryConsNodes γ Z i j 1 2 = primToCons2D γ (Z.horizEdge i (j + 1)) := by rfl
/-- Left-edge midpoint `(0, 1)` of `localBoundaryConsNodes`. -/
@[simp, grind =] theorem localBoundaryConsNodes_zero_one {Nx Ny : ℕ} (γ : ℝ)
    (Z : ActiveFluxField2D Nx Ny) (i : ZMod Nx) (j : ZMod Ny) :
    localBoundaryConsNodes γ Z i j 0 1 = primToCons2D γ (Z.vertEdge i j) := by rfl
/-- Right-edge midpoint `(2, 1)` of `localBoundaryConsNodes`. -/
@[simp, grind =] theorem localBoundaryConsNodes_two_one {Nx Ny : ℕ} (γ : ℝ)
    (Z : ActiveFluxField2D Nx Ny) (i : ZMod Nx) (j : ZMod Ny) :
    localBoundaryConsNodes γ Z i j 2 1 = primToCons2D γ (Z.vertEdge (i + 1) j) := by rfl
/-- Center placeholder `(1, 1)` of `localBoundaryConsNodes`. -/
@[simp, grind =] theorem localBoundaryConsNodes_one_one {Nx Ny : ℕ} (γ : ℝ)
    (Z : ActiveFluxField2D Nx Ny) (i : ZMod Nx) (j : ZMod Ny) :
    localBoundaryConsNodes γ Z i j 1 1 = 0 := by rfl

/-- Conservative cell-center nodal value $\bm U_c$ on cell $C_{i,j}$ recovered by inverting the
two-dimensional Simpson rule (`\label{eq:center-node}`, Sec. 2, L344--355). -/
def recoveredCenterCons {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) : Fin 4 → ℝ :=
  FiniteElement.centerNodeFromAvg (Z.cellAvg i j) (localBoundaryConsNodes γ Z i j)
/-- Definitional equation for `recoveredCenterCons`. -/
theorem recoveredCenterCons_def {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) :
    recoveredCenterCons γ Z i j =
      FiniteElement.centerNodeFromAvg (Z.cellAvg i j) (localBoundaryConsNodes γ Z i j) := by rfl
/-- Explicit expanded formula for `recoveredCenterCons`, matching `\label{eq:center-node}`
(Sec. 2, L344--355) of Duraisamy (`arXiv:2605.12915v1`):
$\bm U_c = \frac{9}{4}\left(\overline{\bm U}_{i,j} - \frac{1}{36}\sum_{\mathrm{corners}}\bm U
- \frac{1}{9}\sum_{\mathrm{edges}}\bm U\right)$. -/
theorem recoveredCenterCons_eq {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) :
    recoveredCenterCons γ Z i j =
      (9 / 4 : ℝ) • (Z.cellAvg i j -
        (1 / 36 : ℝ) • (primToCons2D γ (Z.vertex i j) + primToCons2D γ (Z.vertex (i + 1) j) +
          primToCons2D γ (Z.vertex i (j + 1)) + primToCons2D γ (Z.vertex (i + 1) (j + 1))) -
        (1 / 9 : ℝ) • (primToCons2D γ (Z.horizEdge i j) + primToCons2D γ (Z.horizEdge i (j + 1)) +
          primToCons2D γ (Z.vertEdge i j) + primToCons2D γ (Z.vertEdge (i + 1) j))) := by
  rw [recoveredCenterCons_def, FiniteElement.centerNodeFromAvg_def]; rfl

/-- Complete nine-node conservative array on cell $C_{i,j}$ obtained by inserting
`recoveredCenterCons γ Z i j` at the center node `(1, 1)`. -/
def localConsNodes {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) : Fin 3 → Fin 3 → (Fin 4 → ℝ) :=
  FiniteElement.updateCenter (localBoundaryConsNodes γ Z i j) (recoveredCenterCons γ Z i j)
/-- Definitional equation for `localConsNodes`. -/
theorem localConsNodes_def {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) :
    localConsNodes γ Z i j =
      FiniteElement.updateCenter (localBoundaryConsNodes γ Z i j)
        (recoveredCenterCons γ Z i j) := by rfl
/-- Center entry `(1, 1)` of `localConsNodes` equals `recoveredCenterCons`. -/
@[simp, grind =] theorem localConsNodes_one_one {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) :
    localConsNodes γ Z i j 1 1 = recoveredCenterCons γ Z i j := by
  rw [localConsNodes_def, FiniteElement.updateCenter_one_one]
/-- Exact 2D Simpson cell-average consistency: the tensor-product Simpson average of
`localConsNodes γ Z i j` equals `Z.cellAvg i j`. -/
@[simp, grind =] theorem simpsonAvg2D_localConsNodes {Nx Ny : ℕ} (γ : ℝ)
    (Z : ActiveFluxField2D Nx Ny) (i : ZMod Nx) (j : ZMod Ny) :
    FiniteElement.simpsonAvg2D (localConsNodes γ Z i j) = Z.cellAvg i j :=
  FiniteElement.simpsonAvg2D_updateCenter_centerNodeFromAvg (Z.cellAvg i j)
    (localBoundaryConsNodes γ Z i j)

/-- Primitive cell-center nodal value $\bm W_c = \mathrm{consToPrim2D}(\gamma, \bm U_c)$ on cell
$C_{i,j}$ (Sec. 2). -/
def recoveredCenterPrim {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) : Fin 4 → ℝ :=
  consToPrim2D γ (recoveredCenterCons γ Z i j)
/-- Definitional equation for `recoveredCenterPrim`. -/
theorem recoveredCenterPrim_def {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) :
    recoveredCenterPrim γ Z i j = consToPrim2D γ (recoveredCenterCons γ Z i j) := by rfl

/-- Complete nine-node primitive array $\bm W_{a,b}^{i,j}$ on cell $C_{i,j}$ combining the eight
shared boundary primitive degrees of freedom with the recovered center node
`recoveredCenterPrim γ Z i j` (Sec. 2). -/
def localPrimNodes {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) (a b : Fin 3) : Fin 4 → ℝ :=
  match a, b with
  | 0, 0 => Z.vertex i j | 2, 0 => Z.vertex (i + 1) j
  | 0, 2 => Z.vertex i (j + 1) | 2, 2 => Z.vertex (i + 1) (j + 1)
  | 1, 0 => Z.horizEdge i j | 1, 2 => Z.horizEdge i (j + 1)
  | 0, 1 => Z.vertEdge i j | 2, 1 => Z.vertEdge (i + 1) j
  | 1, 1 => recoveredCenterPrim γ Z i j
/-- Definitional equation for `localPrimNodes`. -/
theorem localPrimNodes_def {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) (a b : Fin 3) :
    localPrimNodes γ Z i j a b = match a, b with
      | 0, 0 => Z.vertex i j | 2, 0 => Z.vertex (i + 1) j
      | 0, 2 => Z.vertex i (j + 1) | 2, 2 => Z.vertex (i + 1) (j + 1)
      | 1, 0 => Z.horizEdge i j | 1, 2 => Z.horizEdge i (j + 1)
      | 0, 1 => Z.vertEdge i j | 2, 1 => Z.vertEdge (i + 1) j
      | 1, 1 => recoveredCenterPrim γ Z i j := by rfl
/-- Bottom-left corner `(0, 0)` of `localPrimNodes`. -/
@[simp, grind =] theorem localPrimNodes_zero_zero {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) : localPrimNodes γ Z i j 0 0 = Z.vertex i j := by rfl
/-- Bottom-right corner `(2, 0)` of `localPrimNodes`. -/
@[simp, grind =] theorem localPrimNodes_two_zero {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) : localPrimNodes γ Z i j 2 0 = Z.vertex (i + 1) j := by rfl
/-- Top-left corner `(0, 2)` of `localPrimNodes`. -/
@[simp, grind =] theorem localPrimNodes_zero_two {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) : localPrimNodes γ Z i j 0 2 = Z.vertex i (j + 1) := by rfl
/-- Top-right corner `(2, 2)` of `localPrimNodes`. -/
@[simp, grind =] theorem localPrimNodes_two_two {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) : localPrimNodes γ Z i j 2 2 = Z.vertex (i + 1) (j + 1) := by rfl
/-- Bottom-edge midpoint `(1, 0)` of `localPrimNodes`. -/
@[simp, grind =] theorem localPrimNodes_one_zero {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) : localPrimNodes γ Z i j 1 0 = Z.horizEdge i j := by rfl
/-- Top-edge midpoint `(1, 2)` of `localPrimNodes`. -/
@[simp, grind =] theorem localPrimNodes_one_two {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) : localPrimNodes γ Z i j 1 2 = Z.horizEdge i (j + 1) := by rfl
/-- Left-edge midpoint `(0, 1)` of `localPrimNodes`. -/
@[simp, grind =] theorem localPrimNodes_zero_one {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) : localPrimNodes γ Z i j 0 1 = Z.vertEdge i j := by rfl
/-- Right-edge midpoint `(2, 1)` of `localPrimNodes`. -/
@[simp, grind =] theorem localPrimNodes_two_one {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) : localPrimNodes γ Z i j 2 1 = Z.vertEdge (i + 1) j := by rfl
/-- Interior center node `(1, 1)` of `localPrimNodes`. -/
@[simp, grind =] theorem localPrimNodes_one_one {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) :
    localPrimNodes γ Z i j 1 1 = recoveredCenterPrim γ Z i j := by rfl

/-- Shared nodal values along the vertical interface $x_{i+1}$ between cell $C_{i,j}$ (`a = 2`) and
cell $C_{i+1,j}$ (`a = 0`). -/
theorem localPrimNodes_match_vertical {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) (b : Fin 3) :
    localPrimNodes γ Z i j 2 b = localPrimNodes γ Z (i + 1) j 0 b := by fin_cases b <;> rfl

/-- Shared nodal values along the horizontal interface $y_{j+1}$ between cell $C_{i,j}$ (`b = 2`)
and cell $C_{i,j+1}$ (`b = 0`). -/
theorem localPrimNodes_match_horizontal {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) (a : Fin 3) :
    localPrimNodes γ Z i j a 2 = localPrimNodes γ Z i (j + 1) a 0 := by fin_cases a <;> rfl

/-- On `uniformActiveFluxField2D`, conservative center recovery reproduces `primToCons2D γ W₀`. -/
@[simp, grind =] theorem recoveredCenterCons_uniform (Nx Ny : ℕ) (γ : ℝ) (W₀ : Fin 4 → ℝ)
    (i : ZMod Nx) (j : ZMod Ny) :
    recoveredCenterCons γ (uniformActiveFluxField2D Nx Ny γ W₀) i j = primToCons2D γ W₀ := by
  rw [recoveredCenterCons_eq]
  simp only [uniformActiveFluxField2D_cellAvg, uniformActiveFluxField2D_vertex,
    uniformActiveFluxField2D_horizEdge, uniformActiveFluxField2D_vertEdge]
  module

/-- On `uniformActiveFluxField2D`, all nine entries of `localConsNodes` equal `primToCons2D γ W₀`.
-/
@[simp] theorem localConsNodes_uniform (Nx Ny : ℕ) (γ : ℝ) (W₀ : Fin 4 → ℝ)
    (i : ZMod Nx) (j : ZMod Ny) :
    localConsNodes γ (uniformActiveFluxField2D Nx Ny γ W₀) i j = fun _ _ ↦ primToCons2D γ W₀ := by
  ext a b k
  fin_cases a <;> fin_cases b <;>
    simp [localConsNodes_def, FiniteElement.updateCenter_def, localBoundaryConsNodes_def]

/-- On `uniformActiveFluxField2D`, primitive center recovery reproduces `W₀` whenever `γ ≠ 1` and
`W₀ 0 ≠ 0`. -/
theorem recoveredCenterPrim_uniform (Nx Ny : ℕ) {γ : ℝ} {W₀ : Fin 4 → ℝ}
    (hγ : γ ≠ 1) (hρ : W₀ 0 ≠ 0) (i : ZMod Nx) (j : ZMod Ny) :
    recoveredCenterPrim γ (uniformActiveFluxField2D Nx Ny γ W₀) i j = W₀ := by
  rw [recoveredCenterPrim_def, recoveredCenterCons_uniform]
  exact consToPrim2D_primToCons2D hγ hρ

/-- On `uniformActiveFluxField2D`, all nine entries of `localPrimNodes` equal `W₀` whenever
`γ ≠ 1` and `W₀ 0 ≠ 0`. -/
theorem localPrimNodes_uniform (Nx Ny : ℕ) {γ : ℝ} {W₀ : Fin 4 → ℝ}
    (hγ : γ ≠ 1) (hρ : W₀ 0 ≠ 0) (i : ZMod Nx) (j : ZMod Ny) :
    localPrimNodes γ (uniformActiveFluxField2D Nx Ny γ W₀) i j = fun _ _ ↦ W₀ := by
  ext a b k
  fin_cases a <;> fin_cases b <;>
    simp [localPrimNodes_def, recoveredCenterPrim_uniform Nx Ny hγ hρ i j]

/-- Cellwise primitive biquadratic ($Q_2$) reconstruction $\bm W_{i,j}^{\mathrm{recon}}(\xi, \eta)$
on reference coordinates $(\xi, \eta) \in [-1, 1]^2$ (Sec. 2, L357--364). -/
def cellPrimReconstruct {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) (ξ η : ℝ) : Fin 4 → ℝ :=
  FiniteElement.q2Reconstruct (localPrimNodes γ Z i j) ξ η
/-- Definitional equation for `cellPrimReconstruct`. -/
theorem cellPrimReconstruct_def {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) (ξ η : ℝ) :
    cellPrimReconstruct γ Z i j ξ η =
      FiniteElement.q2Reconstruct (localPrimNodes γ Z i j) ξ η := by rfl
/-- Nodal interpolation of `cellPrimReconstruct` at `(nodeRef a, nodeRef b)`. -/
@[simp, grind =] theorem cellPrimReconstruct_nodeRef {Nx Ny : ℕ} (γ : ℝ)
    (Z : ActiveFluxField2D Nx Ny) (i : ZMod Nx) (j : ZMod Ny) (a b : Fin 3) :
    cellPrimReconstruct γ Z i j (FiniteElement.nodeRef a) (FiniteElement.nodeRef b) =
      localPrimNodes γ Z i j a b := by
  rw [cellPrimReconstruct_def, FiniteElement.q2Reconstruct_nodeRef]

/-- Global inter-element $C^0$ continuity of `cellPrimReconstruct` across the vertical cell
interface $x_{i+1}$ (`ξ = 1` in cell $C_{i,j}$ vs. `ξ = -1` in cell $C_{i+1,j}$, Sec. 2). -/
theorem cellPrimReconstruct_match_vertical {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) (η : ℝ) :
    cellPrimReconstruct γ Z i j 1 η = cellPrimReconstruct γ Z (i + 1) j (-1) η :=
  FiniteElement.q2Reconstruct_match_vertical_edge (localPrimNodes_match_vertical γ Z i j) η

/-- Global inter-element $C^0$ continuity of `cellPrimReconstruct` across the horizontal cell
interface $y_{j+1}$ (`η = 1` in cell $C_{i,j}$ vs. `η = -1` in cell $C_{i,j+1}$, Sec. 2). -/
theorem cellPrimReconstruct_match_horizontal {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) (ξ : ℝ) :
    cellPrimReconstruct γ Z i j ξ 1 = cellPrimReconstruct γ Z i (j + 1) ξ (-1) :=
  FiniteElement.q2Reconstruct_match_horizontal_edge (localPrimNodes_match_horizontal γ Z i j) ξ

/-- Constant-state reproduction of `cellPrimReconstruct` on `uniformActiveFluxField2D` whenever
`γ ≠ 1` and `W₀ 0 ≠ 0`. -/
theorem cellPrimReconstruct_uniform (Nx Ny : ℕ) {γ : ℝ} {W₀ : Fin 4 → ℝ}
    (hγ : γ ≠ 1) (hρ : W₀ 0 ≠ 0) (i : ZMod Nx) (j : ZMod Ny) (ξ η : ℝ) :
    cellPrimReconstruct γ (uniformActiveFluxField2D Nx Ny γ W₀) i j ξ η = W₀ := by
  rw [cellPrimReconstruct_def, localPrimNodes_uniform Nx Ny hγ hρ i j,
    FiniteElement.q2Reconstruct_const]

end ActiveFluxDOF2D

/-! ### 3. Picard Advection, Additive RB Point Update, and Space-Time Simpson Conservation -/

section PicardAndSimpson2D

/-- Extract the 2D velocity vector `![u, v]` from a primitive Euler vector `W = ![ρ, u, v, p]`. -/
def primVelocity2D (W : Fin 4 → ℝ) : Fin 2 → ℝ := ![W 1, W 2]
/-- Definitional equation for `primVelocity2D`. -/
theorem primVelocity2D_def (W : Fin 4 → ℝ) : primVelocity2D W = ![W 1, W 2] := by rfl
/-- First ($x$-velocity) component of `primVelocity2D`. -/
@[simp, grind =] theorem primVelocity2D_zero (W : Fin 4 → ℝ) : primVelocity2D W 0 = W 1 := by rfl
/-- Second ($y$-velocity) component of `primVelocity2D`. -/
@[simp, grind =] theorem primVelocity2D_one (W : Fin 4 → ℝ) : primVelocity2D W 1 = W 2 := by rfl

/-- `primVelocity2D` is smooth (`ContDiff ℝ n`) of every order `n`. -/
theorem contDiff_primVelocity2D (n : WithTop ℕ∞) : ContDiff ℝ n primVelocity2D :=
  contDiff_pi' fun k ↦ by
    fin_cases k
    · exact contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) (1 : Fin 4)
    · exact contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) (2 : Fin 4)

/-- Two-step Picard convective footpoint $P - \tau \bm u(P - \tau \bm u(P))$ associated with a 2D
primitive field `Wfield` (`\label{eq:adv-footpoint}`, Sec. 3.1). -/
def eulerConvectiveFoot2D (Wfield : (Fin 2 → ℝ) → (Fin 4 → ℝ)) (τ : ℝ) (P : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  NumericalAnalysis.picardFootpoint (fun Q ↦ primVelocity2D (Wfield Q)) τ P
/-- Definitional equation for `eulerConvectiveFoot2D`. -/
theorem eulerConvectiveFoot2D_def (Wfield : (Fin 2 → ℝ) → (Fin 4 → ℝ)) (τ : ℝ) (P : Fin 2 → ℝ) :
    eulerConvectiveFoot2D Wfield τ P =
      NumericalAnalysis.picardFootpoint (fun Q ↦ primVelocity2D (Wfield Q)) τ P := by rfl
/-- Explicit two-step displacement formula for `eulerConvectiveFoot2D`. -/
theorem eulerConvectiveFoot2D_eq (Wfield : (Fin 2 → ℝ) → (Fin 4 → ℝ)) (τ : ℝ) (P : Fin 2 → ℝ) :
    eulerConvectiveFoot2D Wfield τ P =
      P - τ • primVelocity2D (Wfield (P - τ • primVelocity2D (Wfield P))) := by
  rw [eulerConvectiveFoot2D_def, NumericalAnalysis.picardFootpoint_def]
/-- At `τ = 0`, `eulerConvectiveFoot2D` returns `P`. -/
@[simp, grind =] theorem eulerConvectiveFoot2D_zero (Wfield : (Fin 2 → ℝ) → (Fin 4 → ℝ))
    (P : Fin 2 → ℝ) : eulerConvectiveFoot2D Wfield 0 P = P :=
  NumericalAnalysis.picardFootpoint_zero _ P
/-- On a spatially constant primitive field `W₀`, `eulerConvectiveFoot2D` shifts `P` by
`-τ • primVelocity2D W₀`. -/
@[simp] theorem eulerConvectiveFoot2D_const (W₀ : Fin 4 → ℝ) (τ : ℝ) (P : Fin 2 → ℝ) :
    eulerConvectiveFoot2D (fun _ ↦ W₀) τ P = P - τ • primVelocity2D W₀ := by
  rw [eulerConvectiveFoot2D_def, NumericalAnalysis.picardFootpoint_const]

/-- Two-step Picard nonlinear Euler advection point operator
$S_{\mathrm{adv}}(\tau)\bm W^n(P) = \bm W^n(P - \tau \bm u^n(P - \tau \bm u^n(P)))$
(`\label{eq:adv-footpoint}`, Sec. 3.1, L413--418). -/
def eulerPicardAdvect2D (Wfield : (Fin 2 → ℝ) → (Fin 4 → ℝ)) (τ : ℝ) (P : Fin 2 → ℝ) :
    Fin 4 → ℝ :=
  NumericalAnalysis.picardAdvectionUpdate primVelocity2D Wfield τ P
/-- Definitional equation for `eulerPicardAdvect2D`. -/
theorem eulerPicardAdvect2D_def (Wfield : (Fin 2 → ℝ) → (Fin 4 → ℝ)) (τ : ℝ) (P : Fin 2 → ℝ) :
    eulerPicardAdvect2D Wfield τ P =
      NumericalAnalysis.picardAdvectionUpdate primVelocity2D Wfield τ P := by rfl
/-- `eulerPicardAdvect2D` evaluates `Wfield` at `eulerConvectiveFoot2D Wfield τ P`. -/
theorem eulerPicardAdvect2D_eq_eval_foot (Wfield : (Fin 2 → ℝ) → (Fin 4 → ℝ))
    (τ : ℝ) (P : Fin 2 → ℝ) :
    eulerPicardAdvect2D Wfield τ P = Wfield (eulerConvectiveFoot2D Wfield τ P) := by
  rw [eulerPicardAdvect2D_def, NumericalAnalysis.picardAdvectionUpdate_def,
    eulerConvectiveFoot2D_def]
/-- At `τ = 0`, `eulerPicardAdvect2D` acts as the identity. -/
@[simp, grind =] theorem eulerPicardAdvect2D_zero (Wfield : (Fin 2 → ℝ) → (Fin 4 → ℝ))
    (P : Fin 2 → ℝ) : eulerPicardAdvect2D Wfield 0 P = Wfield P :=
  NumericalAnalysis.picardAdvectionUpdate_zero primVelocity2D Wfield P
/-- Constant-state preservation of `eulerPicardAdvect2D`. -/
@[simp] theorem eulerPicardAdvect2D_const (W₀ : Fin 4 → ℝ) (τ : ℝ) (P : Fin 2 → ℝ) :
    eulerPicardAdvect2D (fun _ ↦ W₀) τ P = W₀ := by
  rw [eulerPicardAdvect2D_def, NumericalAnalysis.picardAdvectionUpdate_const_state]

/-- Third-order local temporal accuracy $O(\tau^3)$ of `eulerPicardAdvect2D` for any $C^3$ solution
of the 2D nonlinear Euler advection subsystem $\partial_t \bm W + (\bm u(\bm W) \cdot \nabla) \bm W
= 0$ near `(0, P)` (Sec. 3.1). -/
theorem eulerPicardAdvect2D_sub_isBigO {W : ℝ → (Fin 2 → ℝ) → (Fin 4 → ℝ)} {P : Fin 2 → ℝ}
    (hW : ContDiffAt ℝ 3 (Function.uncurry W) (0, P))
    (hpde : ∀ᶠ q : ℝ × (Fin 2 → ℝ) in 𝓝 (0, P),
      deriv (fun t ↦ W t q.2) q.1 + fderiv ℝ (W q.1) q.2 (primVelocity2D (W q.1 q.2)) = 0) :
    (fun τ : ℝ ↦ W τ P - eulerPicardAdvect2D (W 0) τ P) =O[𝓝 0] fun τ ↦ τ ^ 3 :=
  NumericalAnalysis.picardAdvectionUpdate_sub_isBigO hW (contDiff_primVelocity2D 2).contDiffAt hpde

/-- Discrete Roe--Barsukow additive point update
$\bm W^{n+\tau}_{\mathrm{RB}}(P) = S_{\mathrm{ac}}(\tau)\bm W^n(P) +
S_{\mathrm{adv}}(\tau)\bm W^n(P) - \bm W^n(P)$ (`\label{eq:barsukow-additive}`,
Sec. 3.1, L424--433). -/
def rbPointUpdate (Wac Wadv Wn : Fin 4 → ℝ) : Fin 4 → ℝ := Wac + Wadv - Wn
/-- Definitional equation for `rbPointUpdate`. -/
theorem rbPointUpdate_def (Wac Wadv Wn : Fin 4 → ℝ) :
    rbPointUpdate Wac Wadv Wn = Wac + Wadv - Wn := by rfl
/-- Uniform-state preservation of `rbPointUpdate`. -/
@[simp, grind =] theorem rbPointUpdate_self (W₀ : Fin 4 → ℝ) : rbPointUpdate W₀ W₀ W₀ = W₀ := by
  rw [rbPointUpdate_def, add_sub_cancel_right]
/-- Increment decomposition of `rbPointUpdate` into acoustic plus advective increments above `Wn`.
-/
theorem rbPointUpdate_eq_add_increments (Wac Wadv Wn : Fin 4 → ℝ) :
    rbPointUpdate Wac Wadv Wn = Wn + (Wac - Wn) + (Wadv - Wn) := by rw [rbPointUpdate_def]; abel

/-- Spatial Simpson $x$-flux $\widehat{\bm F}_{i,j}$ along the vertical interface $x = x_i$
connecting `(vertex i j, vertEdge i j, vertex i (j + 1))`
(Sec. 3.1, Appendix A, L2145--2150). -/
def eulerVertSimpsonFlux {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) : Fin 4 → ℝ :=
  NumericalAnalysis.FiniteVolume.simpsonEdgeFlux1D (eulerFluxX2D γ (Z.vertex i j))
    (eulerFluxX2D γ (Z.vertEdge i j)) (eulerFluxX2D γ (Z.vertex i (j + 1)))
/-- Definitional equation for `eulerVertSimpsonFlux`. -/
theorem eulerVertSimpsonFlux_def {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) :
    eulerVertSimpsonFlux γ Z i j =
      NumericalAnalysis.FiniteVolume.simpsonEdgeFlux1D (eulerFluxX2D γ (Z.vertex i j))
        (eulerFluxX2D γ (Z.vertEdge i j)) (eulerFluxX2D γ (Z.vertex i (j + 1))) := by rfl
/-- On `uniformActiveFluxField2D`, `eulerVertSimpsonFlux` evaluates to `eulerFluxX2D γ W₀`. -/
@[simp, grind =] theorem eulerVertSimpsonFlux_uniform (Nx Ny : ℕ) (γ : ℝ) (W₀ : Fin 4 → ℝ)
    (i : ZMod Nx) (j : ZMod Ny) :
    eulerVertSimpsonFlux γ (uniformActiveFluxField2D Nx Ny γ W₀) i j = eulerFluxX2D γ W₀ := by
  simp [eulerVertSimpsonFlux_def]

/-- Spatial Simpson $y$-flux $\widehat{\bm G}_{i,j}$ along the horizontal interface $y = y_j$
connecting `(vertex i j, horizEdge i j, vertex (i + 1) j)` (Sec. 3.1, Appendix A). -/
def eulerHorizSimpsonFlux {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) : Fin 4 → ℝ :=
  NumericalAnalysis.FiniteVolume.simpsonEdgeFlux1D (eulerFluxY2D γ (Z.vertex i j))
    (eulerFluxY2D γ (Z.horizEdge i j)) (eulerFluxY2D γ (Z.vertex (i + 1) j))
/-- Definitional equation for `eulerHorizSimpsonFlux`. -/
theorem eulerHorizSimpsonFlux_def {Nx Ny : ℕ} (γ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) :
    eulerHorizSimpsonFlux γ Z i j =
      NumericalAnalysis.FiniteVolume.simpsonEdgeFlux1D (eulerFluxY2D γ (Z.vertex i j))
        (eulerFluxY2D γ (Z.horizEdge i j)) (eulerFluxY2D γ (Z.vertex (i + 1) j)) := by rfl
/-- On `uniformActiveFluxField2D`, `eulerHorizSimpsonFlux` evaluates to `eulerFluxY2D γ W₀`. -/
@[simp, grind =] theorem eulerHorizSimpsonFlux_uniform (Nx Ny : ℕ) (γ : ℝ) (W₀ : Fin 4 → ℝ)
    (i : ZMod Nx) (j : ZMod Ny) :
    eulerHorizSimpsonFlux γ (uniformActiveFluxField2D Nx Ny γ W₀) i j = eulerFluxY2D γ W₀ := by
  simp [eulerHorizSimpsonFlux_def]

/-- Space-time Simpson vertical-edge Euler flux $\widehat{\bm F}_{i,j} = \frac{1}{6}\widehat{\bm F}
^0_{i,j} + \frac{4}{6}\widehat{\bm F}^{1/2}_{i,j} + \frac{1}{6}\widehat{\bm F}^1_{i,j}$ across
$(t^n, t^{n+1/2}, t^{n+1})$ (Sec. 3.1, L444--452). -/
def eulerSpaceTimeVertFlux {Nx Ny : ℕ} (γ : ℝ)
    (Z0 ZHalf Z1 : ActiveFluxField2D Nx Ny) (i : ZMod Nx) (j : ZMod Ny) : Fin 4 → ℝ :=
  NumericalAnalysis.FiniteVolume.spaceTimeSimpsonFlux (eulerVertSimpsonFlux γ Z0 i j)
    (eulerVertSimpsonFlux γ ZHalf i j) (eulerVertSimpsonFlux γ Z1 i j)
/-- Definitional equation for `eulerSpaceTimeVertFlux`. -/
theorem eulerSpaceTimeVertFlux_def {Nx Ny : ℕ} (γ : ℝ)
    (Z0 ZHalf Z1 : ActiveFluxField2D Nx Ny) (i : ZMod Nx) (j : ZMod Ny) :
    eulerSpaceTimeVertFlux γ Z0 ZHalf Z1 i j =
      NumericalAnalysis.FiniteVolume.spaceTimeSimpsonFlux (eulerVertSimpsonFlux γ Z0 i j)
        (eulerVertSimpsonFlux γ ZHalf i j) (eulerVertSimpsonFlux γ Z1 i j) := by rfl
/-- On uniform stage fields, `eulerSpaceTimeVertFlux` evaluates to `eulerFluxX2D γ W₀`. -/
@[simp, grind =] theorem eulerSpaceTimeVertFlux_uniform (Nx Ny : ℕ) (γ : ℝ) (W₀ : Fin 4 → ℝ)
    (i : ZMod Nx) (j : ZMod Ny) :
    eulerSpaceTimeVertFlux γ (uniformActiveFluxField2D Nx Ny γ W₀)
      (uniformActiveFluxField2D Nx Ny γ W₀) (uniformActiveFluxField2D Nx Ny γ W₀) i j =
      eulerFluxX2D γ W₀ := by
  simp [eulerSpaceTimeVertFlux_def]

/-- Space-time Simpson horizontal-edge Euler flux $\widehat{\bm G}_{i,j} = \frac{1}{6}
\widehat{\bm G}^0_{i,j} + \frac{4}{6}\widehat{\bm G}^{1/2}_{i,j} + \frac{1}{6}\widehat{\bm G}^1_
{i,j}$ across $(t^n, t^{n+1/2}, t^{n+1})$ (Sec. 3.1). -/
def eulerSpaceTimeHorizFlux {Nx Ny : ℕ} (γ : ℝ)
    (Z0 ZHalf Z1 : ActiveFluxField2D Nx Ny) (i : ZMod Nx) (j : ZMod Ny) : Fin 4 → ℝ :=
  NumericalAnalysis.FiniteVolume.spaceTimeSimpsonFlux (eulerHorizSimpsonFlux γ Z0 i j)
    (eulerHorizSimpsonFlux γ ZHalf i j) (eulerHorizSimpsonFlux γ Z1 i j)
/-- Definitional equation for `eulerSpaceTimeHorizFlux`. -/
theorem eulerSpaceTimeHorizFlux_def {Nx Ny : ℕ} (γ : ℝ)
    (Z0 ZHalf Z1 : ActiveFluxField2D Nx Ny) (i : ZMod Nx) (j : ZMod Ny) :
    eulerSpaceTimeHorizFlux γ Z0 ZHalf Z1 i j =
      NumericalAnalysis.FiniteVolume.spaceTimeSimpsonFlux (eulerHorizSimpsonFlux γ Z0 i j)
        (eulerHorizSimpsonFlux γ ZHalf i j) (eulerHorizSimpsonFlux γ Z1 i j) := by rfl
/-- On uniform stage fields, `eulerSpaceTimeHorizFlux` evaluates to `eulerFluxY2D γ W₀`. -/
@[simp, grind =] theorem eulerSpaceTimeHorizFlux_uniform (Nx Ny : ℕ) (γ : ℝ) (W₀ : Fin 4 → ℝ)
    (i : ZMod Nx) (j : ZMod Ny) :
    eulerSpaceTimeHorizFlux γ (uniformActiveFluxField2D Nx Ny γ W₀)
      (uniformActiveFluxField2D Nx Ny γ W₀) (uniformActiveFluxField2D Nx Ny γ W₀) i j =
      eulerFluxY2D γ W₀ := by
  simp [eulerSpaceTimeHorizFlux_def]

/-- Unsplit conservative Active Flux cell-average update on a periodic Cartesian grid of spacing `h`
(`\label{eq:af-average-update}`, Sec. 3.1, L454--463). -/
def eulerCellAvgUpdate {Nx Ny : ℕ} (γ dt h : ℝ)
    (Z0 ZHalf Z1 : ActiveFluxField2D Nx Ny) (i : ZMod Nx) (j : ZMod Ny) : Fin 4 → ℝ :=
  NumericalAnalysis.FiniteVolume.conservativeCellAvgStep Nx Ny dt h h Z0.cellAvg
    (eulerSpaceTimeVertFlux γ Z0 ZHalf Z1) (eulerSpaceTimeHorizFlux γ Z0 ZHalf Z1) i j
/-- Definitional equation for `eulerCellAvgUpdate`. -/
theorem eulerCellAvgUpdate_def {Nx Ny : ℕ} (γ dt h : ℝ)
    (Z0 ZHalf Z1 : ActiveFluxField2D Nx Ny) (i : ZMod Nx) (j : ZMod Ny) :
    eulerCellAvgUpdate γ dt h Z0 ZHalf Z1 i j =
      NumericalAnalysis.FiniteVolume.conservativeCellAvgStep Nx Ny dt h h Z0.cellAvg
        (eulerSpaceTimeVertFlux γ Z0 ZHalf Z1) (eulerSpaceTimeHorizFlux γ Z0 ZHalf Z1) i j := by rfl
/-- Explicit flux-difference formula for `eulerCellAvgUpdate`, matching
`\label{eq:af-average-update}` (Sec. 3.1, L454--463):
$\overline{\bm U}^{n+1}_{i,j} = \overline{\bm U}^n_{i,j} - \frac{\Delta t}{h}(\widehat{\bm F}_{i+1,
j} - \widehat{\bm F}_{i,j}) - \frac{\Delta t}{h}(\widehat{\bm G}_{i,j+1} - \widehat{\bm G}_{i,j})$.
-/
theorem eulerCellAvgUpdate_eq {Nx Ny : ℕ} (γ dt h : ℝ)
    (Z0 ZHalf Z1 : ActiveFluxField2D Nx Ny) (i : ZMod Nx) (j : ZMod Ny) :
    eulerCellAvgUpdate γ dt h Z0 ZHalf Z1 i j =
      Z0.cellAvg i j -
        (dt / h) • (eulerSpaceTimeVertFlux γ Z0 ZHalf Z1 (i + 1) j -
          eulerSpaceTimeVertFlux γ Z0 ZHalf Z1 i j) -
        (dt / h) • (eulerSpaceTimeHorizFlux γ Z0 ZHalf Z1 i (j + 1) -
          eulerSpaceTimeHorizFlux γ Z0 ZHalf Z1 i j) := by
  rw [eulerCellAvgUpdate_def, NumericalAnalysis.FiniteVolume.conservativeCellAvgStep_def]
/-- At zero time step `dt = 0`, `eulerCellAvgUpdate` returns `Z0.cellAvg i j`. -/
@[simp, grind =] theorem eulerCellAvgUpdate_zero_dt {Nx Ny : ℕ} (γ h : ℝ)
    (Z0 ZHalf Z1 : ActiveFluxField2D Nx Ny) (i : ZMod Nx) (j : ZMod Ny) :
    eulerCellAvgUpdate γ 0 h Z0 ZHalf Z1 i j = Z0.cellAvg i j := by simp [eulerCellAvgUpdate_eq]

/-- **Exact discrete periodic conservation** of `eulerCellAvgUpdate` across the entire
$N_x \times N_y$ grid for arbitrary stage fields `Z0`, `ZHalf`, `Z1` (Sec. 3.1). -/
theorem sum_eulerCellAvgUpdate (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (γ dt h : ℝ)
    (Z0 ZHalf Z1 : ActiveFluxField2D Nx Ny) :
    ∑ i : ZMod Nx, ∑ j : ZMod Ny, eulerCellAvgUpdate γ dt h Z0 ZHalf Z1 i j =
      ∑ i : ZMod Nx, ∑ j : ZMod Ny, Z0.cellAvg i j :=
  NumericalAnalysis.FiniteVolume.sum_conservativeCellAvgStep Nx Ny dt h h Z0.cellAvg
    (eulerSpaceTimeVertFlux γ Z0 ZHalf Z1) (eulerSpaceTimeHorizFlux γ Z0 ZHalf Z1)

/-- Uniform-state preservation of `eulerCellAvgUpdate`. -/
@[simp, grind =] theorem eulerCellAvgUpdate_uniform (Nx Ny : ℕ) (γ dt h : ℝ) (W₀ : Fin 4 → ℝ)
    (i : ZMod Nx) (j : ZMod Ny) :
    eulerCellAvgUpdate γ dt h (uniformActiveFluxField2D Nx Ny γ W₀)
      (uniformActiveFluxField2D Nx Ny γ W₀) (uniformActiveFluxField2D Nx Ny γ W₀) i j =
      primToCons2D γ W₀ := by
  simp [eulerCellAvgUpdate_eq]

end PicardAndSimpson2D

/-! ### 4. Semi-Discrete Method-of-Lines Point and Cell-Average Operators -/

section SemiDiscreteActiveFlux

/-- Semi-discrete Active Flux primitive point right-hand side $\mathcal{L}^P_{\mathrm{SD}}(Z_h)$
evaluated from primitive state `W = ![ρ, u, v, p]` and spatial derivatives `Wx`, `Wy`
(Appendix A `\label{sec:semidiscrete}`, L2125--2133):
$-\bigl(u\rho_x + v\rho_y + \rho(u_x + v_y),\; u u_x + v u_y + p_x/\rho,\;
u v_x + v v_y + p_y/\rho,\; u p_x + v p_y + \gamma p(u_x + v_y)\bigr)^T$. -/
def semiDiscretePrimRHS (γ : ℝ) (W Wx Wy : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-(W 1 * Wx 0 + W 2 * Wy 0 + W 0 * (Wx 1 + Wy 2)),
    -(W 1 * Wx 1 + W 2 * Wy 1 + Wx 3 / W 0),
    -(W 1 * Wx 2 + W 2 * Wy 2 + Wy 3 / W 0),
    -(W 1 * Wx 3 + W 2 * Wy 3 + γ * W 3 * (Wx 1 + Wy 2))]
/-- Definitional equation for `semiDiscretePrimRHS`. -/
theorem semiDiscretePrimRHS_def (γ : ℝ) (W Wx Wy : Fin 4 → ℝ) :
    semiDiscretePrimRHS γ W Wx Wy =
      ![-(W 1 * Wx 0 + W 2 * Wy 0 + W 0 * (Wx 1 + Wy 2)),
        -(W 1 * Wx 1 + W 2 * Wy 1 + Wx 3 / W 0),
        -(W 1 * Wx 2 + W 2 * Wy 2 + Wy 3 / W 0),
        -(W 1 * Wx 3 + W 2 * Wy 3 + γ * W 3 * (Wx 1 + Wy 2))] := by rfl
/-- Density-rate component of `semiDiscretePrimRHS`. -/
@[simp, grind =] theorem semiDiscretePrimRHS_zero (γ : ℝ) (W Wx Wy : Fin 4 → ℝ) :
    semiDiscretePrimRHS γ W Wx Wy 0 = -(W 1 * Wx 0 + W 2 * Wy 0 + W 0 * (Wx 1 + Wy 2)) := by rfl
/-- $x$-velocity rate component of `semiDiscretePrimRHS`. -/
@[simp, grind =] theorem semiDiscretePrimRHS_one (γ : ℝ) (W Wx Wy : Fin 4 → ℝ) :
    semiDiscretePrimRHS γ W Wx Wy 1 = -(W 1 * Wx 1 + W 2 * Wy 1 + Wx 3 / W 0) := by rfl
/-- $y$-velocity rate component of `semiDiscretePrimRHS`. -/
@[simp, grind =] theorem semiDiscretePrimRHS_two (γ : ℝ) (W Wx Wy : Fin 4 → ℝ) :
    semiDiscretePrimRHS γ W Wx Wy 2 = -(W 1 * Wx 2 + W 2 * Wy 2 + Wy 3 / W 0) := by rfl
/-- Pressure-rate component of `semiDiscretePrimRHS`. -/
@[simp, grind =] theorem semiDiscretePrimRHS_three (γ : ℝ) (W Wx Wy : Fin 4 → ℝ) :
    semiDiscretePrimRHS γ W Wx Wy 3 = -(W 1 * Wx 3 + W 2 * Wy 3 + γ * W 3 * (Wx 1 + Wy 2)) := by rfl
/-- `semiDiscretePrimRHS` vanishes when both spatial derivative vectors are zero. -/
@[simp, grind =] theorem semiDiscretePrimRHS_zero_grad (γ : ℝ) (W : Fin 4 → ℝ) :
    semiDiscretePrimRHS γ W 0 0 = 0 := by ext k; fin_cases k <;> simp
/-- `semiDiscretePrimRHS` vanishes whenever `Wx = 0` and `Wy = 0`. -/
theorem semiDiscretePrimRHS_eq_zero_of_grad_eq_zero (γ : ℝ) (W : Fin 4 → ℝ)
    {Wx Wy : Fin 4 → ℝ} (hWx : Wx = 0) (hWy : Wy = 0) :
    semiDiscretePrimRHS γ W Wx Wy = 0 := by rw [hWx, hWy, semiDiscretePrimRHS_zero_grad]

/-- Exact PDE consistency between the primitive semi-discrete operator `semiDiscretePrimRHS` and
the conservative 2D Euler equations: if a primitive trajectory `W : ℝ → ℝ → ℝ → (Fin 4 → ℝ)`
satisfies $\partial_t \bm W = \mathcal{L}^P_{\mathrm{SD}}(\bm W, \partial_x \bm W, \partial_y
\bm W)$ at `(t, x, y)` with `γ ≠ 1` and `W t x y 0 ≠ 0`, then `primToCons2D γ (W · · ·)` satisfies
$\partial_t \bm U + \partial_x \bm F(\bm W) + \partial_y \bm G(\bm W) = 0$ at `(t, x, y)`. -/
theorem hasDerivAt_primToCons2D_add_flux_div_eq_zero {γ : ℝ} (hγ : γ ≠ 1)
    {W : ℝ → ℝ → ℝ → (Fin 4 → ℝ)} {t x y : ℝ} {Wx Wy : Fin 4 → ℝ} (hρ : W t x y 0 ≠ 0)
    (ht : ∀ k : Fin 4,
      HasDerivAt (fun s ↦ W s x y k) (semiDiscretePrimRHS γ (W t x y) Wx Wy k) t)
    (hx : ∀ k : Fin 4, HasDerivAt (fun s ↦ W t s y k) (Wx k) x)
    (hy : ∀ k : Fin 4, HasDerivAt (fun s ↦ W t x s k) (Wy k) y) :
    ∃ Ut Fx Gy : Fin 4 → ℝ,
      (∀ k : Fin 4, HasDerivAt (fun s ↦ primToCons2D γ (W s x y) k) (Ut k) t) ∧
      (∀ k : Fin 4, HasDerivAt (fun s ↦ eulerFluxX2D γ (W t s y) k) (Fx k) x) ∧
      (∀ k : Fin 4, HasDerivAt (fun s ↦ eulerFluxY2D γ (W t x s) k) (Gy k) y) ∧
      Ut + Fx + Gy = 0 := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  let W0 := W t x y
  let Wt := semiDiscretePrimRHS γ W0 Wx Wy
  let dCons : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun dW ↦
    ![dW 0, dW 0 * W0 1 + W0 0 * dW 1, dW 0 * W0 2 + W0 0 * dW 2,
      dW 3 / (γ - 1) + ((1 / 2) * dW 0 * (W0 1 ^ 2 + W0 2 ^ 2) +
        (1 / 2) * W0 0 * (2 * W0 1 ^ (2 - 1) * dW 1 + 2 * W0 2 ^ (2 - 1) * dW 2))]
  let dFluxX : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun dW ↦
    ![dW 0 * W0 1 + W0 0 * dW 1, (dW 0 * W0 1 ^ 2 + W0 0 * (2 * W0 1 ^ (2 - 1) * dW 1)) + dW 3,
      (dW 0 * W0 1 + W0 0 * dW 1) * W0 2 + (W0 0 * W0 1) * dW 2,
      (dW 3 / (γ - 1) + ((1 / 2) * dW 0 * (W0 1 ^ 2 + W0 2 ^ 2) +
          (1 / 2) * W0 0 * (2 * W0 1 ^ (2 - 1) * dW 1 + 2 * W0 2 ^ (2 - 1) * dW 2)) + dW 3) *
        W0 1 + (W0 3 / (γ - 1) + (1 / 2) * W0 0 * (W0 1 ^ 2 + W0 2 ^ 2) + W0 3) * dW 1]
  let dFluxY : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun dW ↦
    ![dW 0 * W0 2 + W0 0 * dW 2, (dW 0 * W0 1 + W0 0 * dW 1) * W0 2 + (W0 0 * W0 1) * dW 2,
      (dW 0 * W0 2 ^ 2 + W0 0 * (2 * W0 2 ^ (2 - 1) * dW 2)) + dW 3,
      (dW 3 / (γ - 1) + ((1 / 2) * dW 0 * (W0 1 ^ 2 + W0 2 ^ 2) +
          (1 / 2) * W0 0 * (2 * W0 1 ^ (2 - 1) * dW 1 + 2 * W0 2 ^ (2 - 1) * dW 2)) + dW 3) *
        W0 2 + (W0 3 / (γ - 1) + (1 / 2) * W0 0 * (W0 1 ^ 2 + W0 2 ^ 2) + W0 3) * dW 2]
  refine ⟨dCons Wt, dFluxX Wx, dFluxY Wy, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k
    · exact ht 0
    · exact (ht 0).mul (ht 1)
    · exact (ht 0).mul (ht 2)
    · exact ((ht 3).div_const (γ - 1)).add
        (((ht 0).const_mul (1 / 2)).mul (((ht 1).pow 2).add ((ht 2).pow 2)))
  · intro k; fin_cases k
    · exact (hx 0).mul (hx 1)
    · exact ((hx 0).mul ((hx 1).pow 2)).add (hx 3)
    · exact ((hx 0).mul (hx 1)).mul (hx 2)
    · exact ((((hx 3).div_const (γ - 1)).add
          (((hx 0).const_mul (1 / 2)).mul (((hx 1).pow 2).add ((hx 2).pow 2)))).add (hx 3)).mul
        (hx 1)
  · intro k; fin_cases k
    · exact (hy 0).mul (hy 2)
    · exact ((hy 0).mul (hy 1)).mul (hy 2)
    · exact ((hy 0).mul ((hy 2).pow 2)).add (hy 3)
    · exact ((((hy 3).div_const (γ - 1)).add
          (((hy 0).const_mul (1 / 2)).mul (((hy 1).pow 2).add ((hy 2).pow 2)))).add (hy 3)).mul
        (hy 2)
  · have hρ' : W0 0 ≠ 0 := hρ
    ext k; fin_cases k
    · change dCons Wt 0 + dFluxX Wx 0 + dFluxY Wy 0 = 0
      simp only [dCons, dFluxX, dFluxY, Wt, W0, Matrix.cons_val_zero, semiDiscretePrimRHS_zero]
      ring
    · change dCons Wt 1 + dFluxX Wx 1 + dFluxY Wy 1 = 0
      simp only [dCons, dFluxX, dFluxY, Wt, W0, Matrix.cons_val_one, Matrix.cons_val_zero,
        semiDiscretePrimRHS_zero, semiDiscretePrimRHS_one]
      field_simp [hρ']; ring
    · change dCons Wt 2 + dFluxX Wx 2 + dFluxY Wy 2 = 0
      simp only [dCons, dFluxX, dFluxY, Wt, W0, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, semiDiscretePrimRHS_zero, semiDiscretePrimRHS_two]
      field_simp [hρ']; ring
    · change dCons Wt 3 + dFluxX Wx 3 + dFluxY Wy 3 = 0
      simp only [dCons, dFluxX, dFluxY, Wt, W0, Matrix.cons_val_three, Matrix.tail_cons,
        Matrix.head_cons, semiDiscretePrimRHS_zero, semiDiscretePrimRHS_one,
        semiDiscretePrimRHS_two, semiDiscretePrimRHS_three]
      field_simp [hγ1, hρ']; ring

private lemma sum_zmod_shift_sub {G : Type*} [AddCommGroup G] {N : ℕ} [NeZero N]
    (g : ZMod N → G) : ∑ i : ZMod N, (g (i + 1) - g i) = 0 := by
  have hshift : ∑ i : ZMod N, g (i + 1) = ∑ i : ZMod N, g i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) g
  rw [Finset.sum_sub_distrib, hshift, sub_self]

/-- Semi-discrete method-of-lines Active Flux cell-average right-hand side
$\frac{d}{dt}\overline{\bm U}_{i,j} = -h^{-1}(\widehat{\bm F}_{i+1,j} - \widehat{\bm F}_{i,j})
- h^{-1}(\widehat{\bm G}_{i,j+1} - \widehat{\bm G}_{i,j})$
(Appendix A `\label{sec:semidiscrete}`, L2138--2151). -/
def semiDiscreteCellAvgRHS (Nx Ny : ℕ) (γ h : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) : Fin 4 → ℝ :=
  -(h⁻¹ • (eulerVertSimpsonFlux γ Z (i + 1) j - eulerVertSimpsonFlux γ Z i j)) -
    h⁻¹ • (eulerHorizSimpsonFlux γ Z i (j + 1) - eulerHorizSimpsonFlux γ Z i j)
/-- Definitional equation for `semiDiscreteCellAvgRHS`. -/
theorem semiDiscreteCellAvgRHS_def (Nx Ny : ℕ) (γ h : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) :
    semiDiscreteCellAvgRHS Nx Ny γ h Z i j =
      -(h⁻¹ • (eulerVertSimpsonFlux γ Z (i + 1) j - eulerVertSimpsonFlux γ Z i j)) -
        h⁻¹ • (eulerHorizSimpsonFlux γ Z i (j + 1) - eulerHorizSimpsonFlux γ Z i j) := by rfl

/-- Forward Euler step of `semiDiscreteCellAvgRHS` coincides with `conservativeCellAvgStep` using
the instantaneous Simpson edge fluxes. -/
theorem cellAvg_add_smul_semiDiscreteCellAvgRHS (Nx Ny : ℕ) (γ dt h : ℝ)
    (Z : ActiveFluxField2D Nx Ny) (i : ZMod Nx) (j : ZMod Ny) :
    Z.cellAvg i j + dt • semiDiscreteCellAvgRHS Nx Ny γ h Z i j =
      NumericalAnalysis.FiniteVolume.conservativeCellAvgStep Nx Ny dt h h
        Z.cellAvg (eulerVertSimpsonFlux γ Z) (eulerHorizSimpsonFlux γ Z) i j := by
  rw [semiDiscreteCellAvgRHS_def, NumericalAnalysis.FiniteVolume.conservativeCellAvgStep_def,
    div_eq_mul_inv]
  module

/-- **Exact semi-discrete periodic conservation**: the sum of `semiDiscreteCellAvgRHS` over all
cells `(i, j) ∈ ZMod Nx × ZMod Ny` vanishes identically for every Active Flux state `Z`
(Appendix A). -/
theorem sum_semiDiscreteCellAvgRHS_eq_zero (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (γ h : ℝ) (Z : ActiveFluxField2D Nx Ny) :
    ∑ i : ZMod Nx, ∑ j : ZMod Ny, semiDiscreteCellAvgRHS Nx Ny γ h Z i j = 0 := by
  simp_rw [semiDiscreteCellAvgRHS_def, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hX : ∑ i : ZMod Nx, ∑ j : ZMod Ny,
      h⁻¹ • (eulerVertSimpsonFlux γ Z (i + 1) j - eulerVertSimpsonFlux γ Z i j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.smul_sum, sum_zmod_shift_sub (fun i ↦ eulerVertSimpsonFlux γ Z i j), smul_zero]
  have hY : ∑ i : ZMod Nx, ∑ j : ZMod Ny,
      h⁻¹ • (eulerHorizSimpsonFlux γ Z i (j + 1) - eulerHorizSimpsonFlux γ Z i j) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.smul_sum, sum_zmod_shift_sub (fun j ↦ eulerHorizSimpsonFlux γ Z i j), smul_zero]
  rw [hX, hY, neg_zero, sub_zero]

/-- `semiDiscreteCellAvgRHS` vanishes identically on `uniformActiveFluxField2D`. -/
@[simp, grind =] theorem semiDiscreteCellAvgRHS_uniform (Nx Ny : ℕ) (γ h : ℝ) (W₀ : Fin 4 → ℝ)
    (i : ZMod Nx) (j : ZMod Ny) :
    semiDiscreteCellAvgRHS Nx Ny γ h (uniformActiveFluxField2D Nx Ny γ W₀) i j = 0 := by
  simp [semiDiscreteCellAvgRHS_def]

/-- Non-trivial periodic flux redistribution on `ZMod 2 × ZMod 2`: a spatially varying pressure
field produces a nonzero instantaneous cell-average rate `semiDiscreteCellAvgRHS 2 2 (7 / 5) 1 Z 0 0
≠ 0` and changes individual cell averages under `eulerCellAvgUpdate`, while conserving both the
semi-discrete and fully discrete global sums. -/
theorem semiDiscreteCellAvgRHS_nontrivial :
    let Z : ActiveFluxField2D 2 2 :=
      { cellAvg := fun _ _ ↦ ![1, 0, 0, 5 / 2]
        vertex := fun _ _ ↦ ![1, 0, 0, 1]
        vertEdge := fun i _ ↦ if i = 0 then ![1, 0, 0, 1] else ![1, 0, 0, 2]
        horizEdge := fun _ _ ↦ ![1, 0, 0, 1] }
    semiDiscreteCellAvgRHS 2 2 (7 / 5) 1 Z 0 0 ≠ 0 ∧
      eulerCellAvgUpdate (7 / 5) 1 1 Z Z Z 0 0 ≠ Z.cellAvg 0 0 ∧
      (∑ i : ZMod 2, ∑ j : ZMod 2, semiDiscreteCellAvgRHS 2 2 (7 / 5) 1 Z i j = 0) ∧
      (∑ i : ZMod 2, ∑ j : ZMod 2, eulerCellAvgUpdate (7 / 5) 1 1 Z Z Z i j =
        ∑ i : ZMod 2, ∑ j : ZMod 2, Z.cellAvg i j) := by
  intro Z
  have hne : (0 + 1 : ZMod 2) ≠ 0 := by decide
  refine ⟨?_, ?_, sum_semiDiscreteCellAvgRHS_eq_zero 2 2 (7 / 5) 1 Z,
    sum_eulerCellAvgUpdate 2 2 (7 / 5) 1 1 Z Z Z⟩
  · intro hzero
    have h1 := congr_fun hzero 1
    simp only [Z, semiDiscreteCellAvgRHS_def, eulerVertSimpsonFlux_def, eulerHorizSimpsonFlux_def,
      NumericalAnalysis.FiniteVolume.simpsonEdgeFlux1D_def, hne, ↓reduceIte, Pi.sub_apply,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply, eulerFluxX2D_one,
      eulerFluxY2D_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, smul_eq_mul] at h1
    norm_num at h1
  · intro heq
    have h1 := congr_fun heq 1
    simp only [Z, eulerCellAvgUpdate_eq, eulerSpaceTimeVertFlux_def, eulerSpaceTimeHorizFlux_def,
      NumericalAnalysis.FiniteVolume.spaceTimeSimpsonFlux_self, eulerVertSimpsonFlux_def,
      eulerHorizSimpsonFlux_def, NumericalAnalysis.FiniteVolume.simpsonEdgeFlux1D_def, hne,
      ↓reduceIte, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, eulerFluxX2D_one, eulerFluxY2D_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      smul_eq_mul] at h1
    norm_num at h1

end SemiDiscreteActiveFlux

end Papers.arxiv_2605_12915
