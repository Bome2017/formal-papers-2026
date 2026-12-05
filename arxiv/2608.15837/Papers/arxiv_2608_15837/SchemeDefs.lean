module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zefeng Chen, Riccardo Demattè, Walter
   Boscheri, Stephen Millmore, "A Structure- and Pressure-Positivity-Preserving Semi-implicit
   IMEX Finite Volume Scheme for Ideal MHD at All Acoustic Mach and Alfvén Mach Numbers with
   Generic Equation of State", arXiv:2608.15837, https://arxiv.org/abs/2608.15837. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15837.Defs
public import PaperLib.NumericalAnalysis.TimeIntegration.DIRKTableaus
public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Semi-Implicit IMEX MHD Scheme Definitions (§3.1–§3.4, §3.7–§3.8)

Foundational finite-volume, shock-stabilisation, positivity-modification, and time-integration
definitions for the semi-implicit IMEX finite-volume ideal MHD scheme (`arXiv:2608.15837`):

1. **Advective sub-system** (`§3.1`, lines 831–929): projection `rusanovProj`, conserved fluid
   velocities `conservedVelX` / `conservedVelY`, projected Rusanov MHD flux `rusanovMHDFlux`
   linked to `rusanovFlux`, 2D minmod MUSCL edge reconstructions `musclReconstructX` /
   `musclReconstructY` wrapping `NumericalAnalysis.FiniteVolume.musclRightMinus` /
   `musclLeftPlus`, and velocity-based CFL time step `advectiveCFLTimeStep`.
2. **Shock-activated stabilisation** (`§3.3`, `§3.8`, lines 1409–1468, 2438–2502): Balsara MHD
   flattener `localFlattener` and `3 × 3` stencil maximum `stencilFlattener`, shock-activated
   viscosity coefficients `shockKappaX` / `shockKappaY`, and conservative discrete Laplacian
   `discreteLaplacian` honoring periodic and reflective boundary conditions.
3. **Positivity-preserving steep-slope modification** (`§3.4`, lines 1517–1560, 1613–1635):
   `vModSlope`, `vMod`, ideal-gas specialization `vModIdeal`, continuity, strict and strong
   monotonicity, branch derivatives, integral representation `vMod_eq_integral`, and local penalty
   identities `localPenaltyIdentity`.
4. **Second-order LSDIRK2 IMEX-RK tableau** (`§3.7`, lines 2308–2382): `lsdirk2Ctilde` and
   `lsdirk2Tableau` built on `dirk2Nu` and `dirk2Tableau`, together with DIRK–explicit,
   node-consistency, stiff-accuracy, order-2 IMEX, negative non-shared-nodes / explicit-SA
   witnesses, and the stage readout identity `lsdirk2_stageOut_eq_last_implicit`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_15837

open NumericalAnalysis.FiniteVolume

/-! ## 1. Advective Rusanov Flux, Minmod MUSCL, and Velocity CFL (§3.1) -/

section AdvectiveSubsystem

/-- Diagonal projection matrix `P = diag(1, 1, 1, 1, 1, 0, 0, 0)` restricting Rusanov upwind
dissipation to `(ρ, ρu, ρv, ρw, E)` (`eq:rusanov_flux`, line 880). -/
noncomputable def rusanovProj : Fin 8 → ℝ := ![1, 1, 1, 1, 1, 0, 0, 0]

/-- Definitional unfolding of `rusanovProj`. -/
lemma rusanovProj_def : rusanovProj = ![1, 1, 1, 1, 1, 0, 0, 0] := (rfl)

/-- Componentwise evaluation of `rusanovProj`. -/
@[simp, grind =] lemma rusanovProj_apply (k : Fin 8) :
    rusanovProj k = if k.1 < 5 then 1 else 0 := by
  fin_cases k <;> rfl

/-- Fluid `x`-velocity `u = (ρu) / ρ` extracted from conserved vector `U : Fin 8 → ℝ`. -/
noncomputable def conservedVelX (U : Fin 8 → ℝ) : ℝ := U 1 / U 0

/-- Definitional unfolding of `conservedVelX`. -/
lemma conservedVelX_def : conservedVelX = fun U ↦ U 1 / U 0 := (rfl)

/-- Pointwise evaluation of `conservedVelX`. -/
@[simp, grind =] lemma conservedVelX_apply (U : Fin 8 → ℝ) :
    conservedVelX U = U 1 / U 0 := (rfl)

/-- Fluid `y`-velocity `v = (ρv) / ρ` extracted from conserved vector `U : Fin 8 → ℝ`. -/
noncomputable def conservedVelY (U : Fin 8 → ℝ) : ℝ := U 2 / U 0

/-- Definitional unfolding of `conservedVelY`. -/
lemma conservedVelY_def : conservedVelY = fun U ↦ U 2 / U 0 := (rfl)

/-- Pointwise evaluation of `conservedVelY`. -/
@[simp, grind =] lemma conservedVelY_apply (U : Fin 8 → ℝ) :
    conservedVelY U = U 2 / U 0 := (rfl)

/-- Advective Rusanov numerical flux (`eq:rusanov_flux`, lines 861–894) with velocity dissipation
`s^max = max(|speedFn U^L|, |speedFn U^R|)` restricted by `rusanovProj`. -/
noncomputable def rusanovMHDFlux (fluxFn : (Fin 8 → ℝ) → Fin 8 → ℝ)
    (speedFn : (Fin 8 → ℝ) → ℝ) (UL UR : Fin 8 → ℝ) : Fin 8 → ℝ :=
  fun k ↦ (1 / 2 : ℝ) * (fluxFn UL k + fluxFn UR k) -
    (1 / 2 : ℝ) * max |speedFn UL| |speedFn UR| * rusanovProj k * (UR k - UL k)

/-- Definitional unfolding of `rusanovMHDFlux`. -/
lemma rusanovMHDFlux_def (fluxFn : (Fin 8 → ℝ) → Fin 8 → ℝ)
    (speedFn : (Fin 8 → ℝ) → ℝ) (UL UR : Fin 8 → ℝ) :
    rusanovMHDFlux fluxFn speedFn UL UR = fun k ↦
      (1 / 2 : ℝ) * (fluxFn UL k + fluxFn UR k) -
        (1 / 2 : ℝ) * max |speedFn UL| |speedFn UR| * rusanovProj k * (UR k - UL k) := (rfl)

/-- Componentwise evaluation of `rusanovMHDFlux`. -/
@[simp, grind =] lemma rusanovMHDFlux_apply (fluxFn : (Fin 8 → ℝ) → Fin 8 → ℝ)
    (speedFn : (Fin 8 → ℝ) → ℝ) (UL UR : Fin 8 → ℝ) (k : Fin 8) :
    rusanovMHDFlux fluxFn speedFn UL UR k =
      (1 / 2 : ℝ) * (fluxFn UL k + fluxFn UR k) -
        (1 / 2 : ℝ) * max |speedFn UL| |speedFn UR| * rusanovProj k * (UR k - UL k) := (rfl)

/-- For fluid components `k.1 < 5`, `rusanovMHDFlux` reduces to the scalar `rusanovFlux` when the
`k`-th flux component factors through `f : ℝ → ℝ` at `UL k` and `UR k`. -/
theorem rusanovMHDFlux_eq_rusanovFlux (fluxFn : (Fin 8 → ℝ) → Fin 8 → ℝ)
    (speedFn : (Fin 8 → ℝ) → ℝ) {UL UR : Fin 8 → ℝ} {k : Fin 8} (hk : k.1 < 5) {f : ℝ → ℝ}
    (hfL : f (UL k) = fluxFn UL k) (hfR : f (UR k) = fluxFn UR k) :
    rusanovMHDFlux fluxFn speedFn UL UR k =
      rusanovFlux f (max |speedFn UL| |speedFn UR|) (UL k) (UR k) := by
  rw [rusanovMHDFlux_apply, rusanovProj_apply]
  rw [ite_eq_left hk, rusanovFlux_def, hfL, hfR]
  ring

/-- For magnetic components `5 ≤ k.1`, `rusanovProj k = 0` so the Rusanov dissipative jump
vanishes. -/
theorem rusanovMHDFlux_ge_five (fluxFn : (Fin 8 → ℝ) → Fin 8 → ℝ)
    (speedFn : (Fin 8 → ℝ) → ℝ) (UL UR : Fin 8 → ℝ) {k : Fin 8} (hk : 5 ≤ k.1) :
    rusanovMHDFlux fluxFn speedFn UL UR k = (1 / 2 : ℝ) * (fluxFn UL k + fluxFn UR k) := by
  rw [rusanovMHDFlux_apply, rusanovProj_apply]
  rw [ite_eq_right (by omega)]
  ring

/-- Consistency of `rusanovMHDFlux` on identical left and right states. -/
@[simp, grind =] theorem rusanovMHDFlux_diag (fluxFn : (Fin 8 → ℝ) → Fin 8 → ℝ)
    (speedFn : (Fin 8 → ℝ) → ℝ) (U : Fin 8 → ℝ) :
    rusanovMHDFlux fluxFn speedFn U U = fluxFn U := by
  ext k
  rw [rusanovMHDFlux_apply]
  ring

/-- Second-order TVD minmod MUSCL interface reconstruction `(U^L_{i+1/2,j}, U^R_{i+1/2,j})`
across the right `x`-face of cell `c` (`main.tex`, §3.1, line 906). -/
noncomputable def musclReconstructX (G : Grid2D) (U : G.CellIdx → Fin 8 → ℝ)
    (c : G.CellIdx) : (Fin 8 → ℝ) × (Fin 8 → ℝ) :=
  (fun k ↦ musclRightMinus
      (U (neighborXPred G c.1, c.2) k) (U c k) (U (neighborXSucc G c.1, c.2) k),
    fun k ↦ musclLeftPlus
      (U c k) (U (neighborXSucc G c.1, c.2) k)
      (U (neighborXSucc G (neighborXSucc G c.1), c.2) k))

/-- Definitional unfolding of `musclReconstructX`. -/
lemma musclReconstructX_def (G : Grid2D) (U : G.CellIdx → Fin 8 → ℝ) :
    musclReconstructX G U = fun c ↦
      (fun k ↦ musclRightMinus
          (U (neighborXPred G c.1, c.2) k) (U c k) (U (neighborXSucc G c.1, c.2) k),
        fun k ↦ musclLeftPlus
          (U c k) (U (neighborXSucc G c.1, c.2) k)
          (U (neighborXSucc G (neighborXSucc G c.1), c.2) k)) := (rfl)

/-- Componentwise evaluation of `musclReconstructX`. -/
@[simp, grind =] lemma musclReconstructX_apply (G : Grid2D) (U : G.CellIdx → Fin 8 → ℝ)
    (c : G.CellIdx) :
    musclReconstructX G U c =
      (fun k ↦ musclRightMinus
          (U (neighborXPred G c.1, c.2) k) (U c k) (U (neighborXSucc G c.1, c.2) k),
        fun k ↦ musclLeftPlus
          (U c k) (U (neighborXSucc G c.1, c.2) k)
          (U (neighborXSucc G (neighborXSucc G c.1), c.2) k)) := (rfl)

/-- Second-order TVD minmod MUSCL interface reconstruction `(U^L_{i,j+1/2}, U^R_{i,j+1/2})`
across the top `y`-face of cell `c` (`main.tex`, §3.1, line 906). -/
noncomputable def musclReconstructY (G : Grid2D) (U : G.CellIdx → Fin 8 → ℝ)
    (c : G.CellIdx) : (Fin 8 → ℝ) × (Fin 8 → ℝ) :=
  (fun k ↦ musclRightMinus
      (U (c.1, neighborYPred G c.2) k) (U c k) (U (c.1, neighborYSucc G c.2) k),
    fun k ↦ musclLeftPlus
      (U c k) (U (c.1, neighborYSucc G c.2) k)
      (U (c.1, neighborYSucc G (neighborYSucc G c.2)) k))

/-- Definitional unfolding of `musclReconstructY`. -/
lemma musclReconstructY_def (G : Grid2D) (U : G.CellIdx → Fin 8 → ℝ) :
    musclReconstructY G U = fun c ↦
      (fun k ↦ musclRightMinus
          (U (c.1, neighborYPred G c.2) k) (U c k) (U (c.1, neighborYSucc G c.2) k),
        fun k ↦ musclLeftPlus
          (U c k) (U (c.1, neighborYSucc G c.2) k)
          (U (c.1, neighborYSucc G (neighborYSucc G c.2)) k)) := (rfl)

/-- Componentwise evaluation of `musclReconstructY`. -/
@[simp, grind =] lemma musclReconstructY_apply (G : Grid2D) (U : G.CellIdx → Fin 8 → ℝ)
    (c : G.CellIdx) :
    musclReconstructY G U c =
      (fun k ↦ musclRightMinus
          (U (c.1, neighborYPred G c.2) k) (U c k) (U (c.1, neighborYSucc G c.2) k),
        fun k ↦ musclLeftPlus
          (U c k) (U (c.1, neighborYSucc G c.2) k)
          (U (c.1, neighborYSucc G (neighborYSucc G c.2)) k)) := (rfl)

/-- `musclReconstructX` is exact on spatially constant state fields. -/
theorem musclReconstructX_const (G : Grid2D) (u : Fin 8 → ℝ) (c : G.CellIdx) :
    musclReconstructX G (fun _ ↦ u) c = (u, u) := by
  ext k <;> simp

/-- `musclReconstructY` is exact on spatially constant state fields. -/
theorem musclReconstructY_const (G : Grid2D) (u : Fin 8 → ℝ) (c : G.CellIdx) :
    musclReconstructY G (fun _ ↦ u) c = (u, u) := by
  ext k <;> simp

/-- `musclReconstructX` preserves componentwise nonnegativity. -/
theorem musclReconstructX_nonneg (G : Grid2D) {U : G.CellIdx → Fin 8 → ℝ} {k : Fin 8}
    (hU : ∀ c', 0 ≤ U c' k) (c : G.CellIdx) :
    0 ≤ (musclReconstructX G U c).1 k ∧ 0 ≤ (musclReconstructX G U c).2 k :=
  ⟨musclRightMinus_nonneg _ (hU _) (hU _), musclLeftPlus_nonneg (hU _) (hU _) _⟩

/-- `musclReconstructY` preserves componentwise nonnegativity. -/
theorem musclReconstructY_nonneg (G : Grid2D) {U : G.CellIdx → Fin 8 → ℝ} {k : Fin 8}
    (hU : ∀ c', 0 ≤ U c' k) (c : G.CellIdx) :
    0 ≤ (musclReconstructY G U c).1 k ∧ 0 ≤ (musclReconstructY G U c).2 k :=
  ⟨musclRightMinus_nonneg _ (hU _) (hU _), musclLeftPlus_nonneg (hU _) (hU _) _⟩

/-- Velocity-based CFL time step (`eq:cfl_advective`, lines 910–919). -/
noncomputable def advectiveCFLTimeStep (cfl uMax vMax dx dy : ℝ) : ℝ :=
  cfl / (uMax / dx + vMax / dy)

/-- Definitional unfolding of `advectiveCFLTimeStep`. -/
lemma advectiveCFLTimeStep_def (cfl uMax vMax dx dy : ℝ) :
    advectiveCFLTimeStep cfl uMax vMax dx dy = cfl / (uMax / dx + vMax / dy) := (rfl)

/-- Evaluation formula for `advectiveCFLTimeStep`. -/
@[simp, grind =] lemma advectiveCFLTimeStep_apply (cfl uMax vMax dx dy : ℝ) :
    advectiveCFLTimeStep cfl uMax vMax dx dy = cfl / (uMax / dx + vMax / dy) := (rfl)

/-- Positivity of the advective CFL time step when `0 < cfl` and `0 < uMax / dx + vMax / dy`. -/
theorem advectiveCFLTimeStep_pos {cfl uMax vMax dx dy : ℝ} (hcfl : 0 < cfl)
    (hden : 0 < uMax / dx + vMax / dy) :
    0 < advectiveCFLTimeStep cfl uMax vMax dx dy :=
  div_pos hcfl hden

/-- Exact CFL number identity `(uMax / dx + vMax / dy) * Δt = cfl` for nonzero denominator. -/
theorem advectiveCFLTimeStep_mul_den {cfl uMax vMax dx dy : ℝ}
    (hden : uMax / dx + vMax / dy ≠ 0) :
    (uMax / dx + vMax / dy) * advectiveCFLTimeStep cfl uMax vMax dx dy = cfl := by
  rw [advectiveCFLTimeStep_apply, mul_div_cancel₀ _ hden]

end AdvectiveSubsystem

/-! ## 2. Balsara MHD Flattener, Shock Dissipation, and Discrete Laplacian (§3.3, §3.8) -/

section FlattenerAndLaplacian

/-- Cell-centred Balsara MHD shock flattener `χ̃^n` (`eq:flattener_mhd`, lines 1411–1414). -/
noncomputable def localFlattener (delta divU k1 cfMin : ℝ) : ℝ :=
  min 1 (max 0 (-(delta * divU + k1 * cfMin) / (k1 * cfMin)))

/-- Definitional unfolding of `localFlattener`. -/
lemma localFlattener_def (delta divU k1 cfMin : ℝ) :
    localFlattener delta divU k1 cfMin =
      min 1 (max 0 (-(delta * divU + k1 * cfMin) / (k1 * cfMin))) := (rfl)

/-- Evaluation formula for `localFlattener`. -/
@[simp, grind =] lemma localFlattener_apply (delta divU k1 cfMin : ℝ) :
    localFlattener delta divU k1 cfMin =
      min 1 (max 0 (-(delta * divU + k1 * cfMin) / (k1 * cfMin))) := (rfl)

/-- `localFlattener` always takes values in `[0, 1]`. -/
theorem localFlattener_mem_Icc (delta divU k1 cfMin : ℝ) :
    localFlattener delta divU k1 cfMin ∈ Set.Icc 0 1 := by
  rw [localFlattener_apply]
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- When `0 < k1 * cfMin` and `-(delta * divU) ≤ k1 * cfMin` (including expansion `0 ≤ divU` or
stiff acoustic/magnetic regimes with large `cfMin`), `localFlattener` vanishes. -/
theorem localFlattener_eq_zero_of_le {delta divU k1 cfMin : ℝ} (hkcf : 0 < k1 * cfMin)
    (hle : -(delta * divU) ≤ k1 * cfMin) :
    localFlattener delta divU k1 cfMin = 0 := by
  rw [localFlattener_apply]
  have hnonpos : -(delta * divU + k1 * cfMin) / (k1 * cfMin) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hkcf.le
  rw [max_eq_left hnonpos]
  norm_num

/-- 1D `3 × 3`-stencil axis offset mapping `0 ↦ pred`, `1 ↦ id`, `2 ↦ succ` on `Fin n`. -/
def stencilAxisStep {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin 3 → Fin n
  | ⟨0, _⟩ => shiftPred hn i
  | ⟨1, _⟩ => i
  | ⟨2, _⟩ => shiftSucc hn i

/-- Definitional unfolding of `stencilAxisStep`. -/
lemma stencilAxisStep_def {n : ℕ} (hn : 0 < n) (i : Fin n) :
    stencilAxisStep hn i = fun o ↦ match o with
      | ⟨0, _⟩ => shiftPred hn i
      | ⟨1, _⟩ => i
      | ⟨2, _⟩ => shiftSucc hn i := (rfl)

/-- Evaluation formula for `stencilAxisStep` at `o = 0`. -/
@[simp, grind =] lemma stencilAxisStep_zero {n : ℕ} (hn : 0 < n) (i : Fin n) :
    stencilAxisStep hn i 0 = shiftPred hn i := (rfl)

/-- Evaluation formula for `stencilAxisStep` at `o = 1`. -/
@[simp, grind =] lemma stencilAxisStep_one {n : ℕ} (hn : 0 < n) (i : Fin n) :
    stencilAxisStep hn i 1 = i := (rfl)

/-- Evaluation formula for `stencilAxisStep` at `o = 2`. -/
@[simp, grind =] lemma stencilAxisStep_two {n : ℕ} (hn : 0 < n) (i : Fin n) :
    stencilAxisStep hn i 2 = shiftSucc hn i := (rfl)

/-- Stencil-maximized Balsara MHD flattener `χ^n = max_{3×3} χ̃^n` (`eq:flattener_mhd`, line
1416). -/
noncomputable def stencilFlattener {Nx Ny : ℕ} (chiTilde : (Fin Nx × Fin Ny) → ℝ)
    (c : Fin Nx × Fin Ny) : ℝ :=
  (Finset.univ : Finset (Fin 3 × Fin 3)).sup' Finset.univ_nonempty fun o ↦
    chiTilde (stencilAxisStep (Fin.pos c.1) c.1 o.1, stencilAxisStep (Fin.pos c.2) c.2 o.2)

/-- Definitional unfolding of `stencilFlattener`. -/
lemma stencilFlattener_def {Nx Ny : ℕ} (chiTilde : (Fin Nx × Fin Ny) → ℝ) :
    stencilFlattener chiTilde = fun c ↦
      (Finset.univ : Finset (Fin 3 × Fin 3)).sup' Finset.univ_nonempty fun o ↦
        chiTilde
          (stencilAxisStep (Fin.pos c.1) c.1 o.1, stencilAxisStep (Fin.pos c.2) c.2 o.2) := (rfl)

/-- Evaluation formula for `stencilFlattener`. -/
@[simp, grind =] lemma stencilFlattener_apply {Nx Ny : ℕ} (chiTilde : (Fin Nx × Fin Ny) → ℝ)
    (c : Fin Nx × Fin Ny) :
    stencilFlattener chiTilde c =
      (Finset.univ : Finset (Fin 3 × Fin 3)).sup' Finset.univ_nonempty fun o ↦
        chiTilde
          (stencilAxisStep (Fin.pos c.1) c.1 o.1, stencilAxisStep (Fin.pos c.2) c.2 o.2) := (rfl)

/-- `stencilFlattener` dominates the cell-centre flattener value. -/
theorem le_stencilFlattener_center {Nx Ny : ℕ} (chiTilde : (Fin Nx × Fin Ny) → ℝ)
    (c : Fin Nx × Fin Ny) :
    chiTilde c ≤ stencilFlattener chiTilde c := by
  rw [stencilFlattener_apply]
  have hmem := Finset.le_sup' (f := fun o : Fin 3 × Fin 3 ↦
    chiTilde (stencilAxisStep (Fin.pos c.1) c.1 o.1, stencilAxisStep (Fin.pos c.2) c.2 o.2))
    (Finset.mem_univ ((1, 1) : Fin 3 × Fin 3))
  simpa only [stencilAxisStep_one] using hmem

/-- `stencilFlattener` stays in `[0, 1]` whenever all cell values `chiTilde` lie in `[0, 1]`. -/
theorem stencilFlattener_mem_Icc {Nx Ny : ℕ} {chiTilde : (Fin Nx × Fin Ny) → ℝ}
    (hchi : ∀ x, chiTilde x ∈ Set.Icc 0 1) (c : Fin Nx × Fin Ny) :
    stencilFlattener chiTilde c ∈ Set.Icc 0 1 := by
  refine ⟨(hchi c).1.trans (le_stencilFlattener_center chiTilde c), ?_⟩
  rw [stencilFlattener_apply]
  exact Finset.sup'_le Finset.univ_nonempty _ fun o _ ↦ (hchi _).2

/-- Shock-activated `x`-direction dissipation coefficient
`κ̃^x = V'(p) * χ * |u| * Δx` (`equ:kappa_V`, line 1447, line 2497). -/
noncomputable def shockKappaX (Vprime chi u dx : ℝ) : ℝ := Vprime * chi * |u| * dx

/-- Definitional unfolding of `shockKappaX`. -/
lemma shockKappaX_def (Vprime chi u dx : ℝ) :
    shockKappaX Vprime chi u dx = Vprime * chi * |u| * dx := (rfl)

/-- Evaluation formula for `shockKappaX`. -/
@[simp, grind =] lemma shockKappaX_apply (Vprime chi u dx : ℝ) :
    shockKappaX Vprime chi u dx = Vprime * chi * |u| * dx := (rfl)

/-- Shock-activated `y`-direction dissipation coefficient
`κ̃^y = V'(p) * χ * |v| * Δy` (`equ:kappa_V`, line 1449, line 2501). -/
noncomputable def shockKappaY (Vprime chi v dy : ℝ) : ℝ := Vprime * chi * |v| * dy

/-- Definitional unfolding of `shockKappaY`. -/
lemma shockKappaY_def (Vprime chi v dy : ℝ) :
    shockKappaY Vprime chi v dy = Vprime * chi * |v| * dy := (rfl)

/-- Evaluation formula for `shockKappaY`. -/
@[simp, grind =] lemma shockKappaY_apply (Vprime chi v dy : ℝ) :
    shockKappaY Vprime chi v dy = Vprime * chi * |v| * dy := (rfl)

/-- Nonnegativity of `shockKappaX` when `0 ≤ Vprime`, `0 ≤ chi`, and `0 ≤ dx`. -/
theorem shockKappaX_nonneg {Vprime chi dx : ℝ} (hVp : 0 ≤ Vprime) (hchi : 0 ≤ chi)
    (hdx : 0 ≤ dx) (u : ℝ) :
    0 ≤ shockKappaX Vprime chi u dx := by
  rw [shockKappaX_apply]
  positivity

/-- Nonnegativity of `shockKappaY` when `0 ≤ Vprime`, `0 ≤ chi`, and `0 ≤ dy`. -/
theorem shockKappaY_nonneg {Vprime chi dy : ℝ} (hVp : 0 ≤ Vprime) (hchi : 0 ≤ chi)
    (hdy : 0 ≤ dy) (v : ℝ) :
    0 ≤ shockKappaY Vprime chi v dy := by
  rw [shockKappaY_apply]
  positivity

/-- Right `x`-face diffusive flux `κ^x_{i+1/2,j} (q_{i+1,j} - q_{i,j})` (vanishing at the right
domain wall `i + 1 = Nx` for reflective boundaries). -/
noncomputable def xFaceDiffFlux (G : Grid2D) (kxFace : Fin G.Nx × Fin G.Ny → ℝ)
    (q : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  match G.bc with
  | .periodic => kxFace c * (q (shiftSucc G.nx_pos c.1, c.2) - q c)
  | .reflective =>
      if c.1.1 + 1 < G.Nx then kxFace c * (q (shiftSucc G.nx_pos c.1, c.2) - q c) else 0

/-- Definitional unfolding of `xFaceDiffFlux`. -/
lemma xFaceDiffFlux_def (G : Grid2D) (kxFace : Fin G.Nx × Fin G.Ny → ℝ) (q : G.CellIdx → ℝ) :
    xFaceDiffFlux G kxFace q = fun c ↦ match G.bc with
      | .periodic => kxFace c * (q (shiftSucc G.nx_pos c.1, c.2) - q c)
      | .reflective =>
          if c.1.1 + 1 < G.Nx then kxFace c * (q (shiftSucc G.nx_pos c.1, c.2) - q c) else 0 :=
  (rfl)

/-- Evaluation formula for `xFaceDiffFlux`. -/
@[simp, grind =] lemma xFaceDiffFlux_apply (G : Grid2D) (kxFace : Fin G.Nx × Fin G.Ny → ℝ)
    (q : G.CellIdx → ℝ) (c : G.CellIdx) :
    xFaceDiffFlux G kxFace q c = match G.bc with
      | .periodic => kxFace c * (q (shiftSucc G.nx_pos c.1, c.2) - q c)
      | .reflective =>
          if c.1.1 + 1 < G.Nx then kxFace c * (q (shiftSucc G.nx_pos c.1, c.2) - q c) else 0 :=
  (rfl)

/-- Top `y`-face diffusive flux `κ^y_{i,j+1/2} (q_{i,j+1} - q_{i,j})` (vanishing at the top domain
wall `j + 1 = Ny` for reflective boundaries). -/
noncomputable def yFaceDiffFlux (G : Grid2D) (kyFace : Fin G.Nx × Fin G.Ny → ℝ)
    (q : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  match G.bc with
  | .periodic => kyFace c * (q (c.1, shiftSucc G.ny_pos c.2) - q c)
  | .reflective =>
      if c.2.1 + 1 < G.Ny then kyFace c * (q (c.1, shiftSucc G.ny_pos c.2) - q c) else 0

/-- Definitional unfolding of `yFaceDiffFlux`. -/
lemma yFaceDiffFlux_def (G : Grid2D) (kyFace : Fin G.Nx × Fin G.Ny → ℝ) (q : G.CellIdx → ℝ) :
    yFaceDiffFlux G kyFace q = fun c ↦ match G.bc with
      | .periodic => kyFace c * (q (c.1, shiftSucc G.ny_pos c.2) - q c)
      | .reflective =>
          if c.2.1 + 1 < G.Ny then kyFace c * (q (c.1, shiftSucc G.ny_pos c.2) - q c) else 0 :=
  (rfl)

/-- Evaluation formula for `yFaceDiffFlux`. -/
@[simp, grind =] lemma yFaceDiffFlux_apply (G : Grid2D) (kyFace : Fin G.Nx × Fin G.Ny → ℝ)
    (q : G.CellIdx → ℝ) (c : G.CellIdx) :
    yFaceDiffFlux G kyFace q c = match G.bc with
      | .periodic => kyFace c * (q (c.1, shiftSucc G.ny_pos c.2) - q c)
      | .reflective =>
          if c.2.1 + 1 < G.Ny then kyFace c * (q (c.1, shiftSucc G.ny_pos c.2) - q c) else 0 :=
  (rfl)

/-- Conservative 5-point discrete Laplacian `𝕃(κ, q)` (`eq:laplacian`, lines 2438–2444) honoring
periodic and reflective boundary conditions. -/
noncomputable def discreteLaplacian (G : Grid2D) (kxFace : Fin G.Nx × Fin G.Ny → ℝ)
    (kyFace : Fin G.Nx × Fin G.Ny → ℝ) (q : G.CellIdx → ℝ) : G.CellIdx → ℝ :=
  fun c ↦
    (xFaceDiffFlux G kxFace q c -
        xFaceDiffFlux G kxFace q (shiftPred G.nx_pos c.1, c.2)) / G.dx ^ 2 +
      (yFaceDiffFlux G kyFace q c -
        yFaceDiffFlux G kyFace q (c.1, shiftPred G.ny_pos c.2)) / G.dy ^ 2

/-- Definitional unfolding of `discreteLaplacian`. -/
lemma discreteLaplacian_def (G : Grid2D) (kxFace : Fin G.Nx × Fin G.Ny → ℝ)
    (kyFace : Fin G.Nx × Fin G.Ny → ℝ) (q : G.CellIdx → ℝ) :
    discreteLaplacian G kxFace kyFace q = fun c ↦
      (xFaceDiffFlux G kxFace q c -
          xFaceDiffFlux G kxFace q (shiftPred G.nx_pos c.1, c.2)) / G.dx ^ 2 +
        (yFaceDiffFlux G kyFace q c -
          yFaceDiffFlux G kyFace q (c.1, shiftPred G.ny_pos c.2)) / G.dy ^ 2 := (rfl)

/-- Cell-wise evaluation of `discreteLaplacian`. -/
@[simp, grind =] lemma discreteLaplacian_apply (G : Grid2D) (kxFace : Fin G.Nx × Fin G.Ny → ℝ)
    (kyFace : Fin G.Nx × Fin G.Ny → ℝ) (q : G.CellIdx → ℝ) (c : G.CellIdx) :
    discreteLaplacian G kxFace kyFace q c =
      (xFaceDiffFlux G kxFace q c -
          xFaceDiffFlux G kxFace q (shiftPred G.nx_pos c.1, c.2)) / G.dx ^ 2 +
        (yFaceDiffFlux G kyFace q c -
          yFaceDiffFlux G kyFace q (c.1, shiftPred G.ny_pos c.2)) / G.dy ^ 2 := (rfl)

/-- Explicit periodic evaluation formula for `discreteLaplacian`. -/
theorem discreteLaplacian_periodic (G : Grid2D) (hbc : G.bc = .periodic)
    (kxFace kyFace : Fin G.Nx × Fin G.Ny → ℝ) (q : G.CellIdx → ℝ) (i : Fin G.Nx)
    (j : Fin G.Ny) :
    discreteLaplacian G kxFace kyFace q (i, j) =
      (kxFace (i, j) * (q (shiftSucc G.nx_pos i, j) - q (i, j)) -
        kxFace (shiftPred G.nx_pos i, j) * (q (i, j) - q (shiftPred G.nx_pos i, j))) /
          G.dx ^ 2 +
      (kyFace (i, j) * (q (i, shiftSucc G.ny_pos j) - q (i, j)) -
        kyFace (i, shiftPred G.ny_pos j) * (q (i, j) - q (i, shiftPred G.ny_pos j))) /
          G.dy ^ 2 := by
  simp only [discreteLaplacian_apply, xFaceDiffFlux_apply, yFaceDiffFlux_apply, hbc,
    shiftSucc_shiftPred]

/-- Explicit reflective-boundary evaluation formula for `discreteLaplacian`, enforcing zero normal
flux on `i = 0`, `i + 1 = Nx`, `j = 0`, and `j + 1 = Ny`. -/
theorem discreteLaplacian_reflective (G : Grid2D) (hbc : G.bc = .reflective)
    (kxFace kyFace : Fin G.Nx × Fin G.Ny → ℝ) (q : G.CellIdx → ℝ) (i : Fin G.Nx)
    (j : Fin G.Ny) :
    discreteLaplacian G kxFace kyFace q (i, j) =
      ((if i.1 + 1 < G.Nx then kxFace (i, j) * (q (shiftSucc G.nx_pos i, j) - q (i, j)) else 0) -
        (if 0 < i.1 then
          kxFace (shiftPred G.nx_pos i, j) * (q (i, j) - q (shiftPred G.nx_pos i, j))
        else 0)) / G.dx ^ 2 +
      ((if j.1 + 1 < G.Ny then kyFace (i, j) * (q (i, shiftSucc G.ny_pos j) - q (i, j)) else 0) -
        (if 0 < j.1 then
          kyFace (i, shiftPred G.ny_pos j) * (q (i, j) - q (i, shiftPred G.ny_pos j))
        else 0)) / G.dy ^ 2 := by
  simp only [discreteLaplacian_apply, xFaceDiffFlux_apply, yFaceDiffFlux_apply, hbc,
    shiftPred_val_succ_lt_iff, shiftSucc_shiftPred]

/-- `discreteLaplacian` vanishes on constant scalar fields. -/
theorem discreteLaplacian_const (G : Grid2D) (kxFace kyFace : Fin G.Nx × Fin G.Ny → ℝ) (a : ℝ) :
    discreteLaplacian G kxFace kyFace (fun _ ↦ a) = 0 := by
  ext c
  cases hbc : G.bc <;>
    simp [discreteLaplacian_apply, xFaceDiffFlux_apply, yFaceDiffFlux_apply, hbc]

/-- Additivity of `discreteLaplacian` in `q`. -/
theorem discreteLaplacian_add (G : Grid2D) (kxFace kyFace : Fin G.Nx × Fin G.Ny → ℝ)
    (q r : G.CellIdx → ℝ) :
    discreteLaplacian G kxFace kyFace (q + r) =
      discreteLaplacian G kxFace kyFace q + discreteLaplacian G kxFace kyFace r := by
  ext c
  cases hbc : G.bc <;>
    simp only [discreteLaplacian_apply, xFaceDiffFlux_apply, yFaceDiffFlux_apply, hbc,
      Pi.add_apply, div_eq_mul_inv] <;>
    (try split_ifs) <;> ring

/-- Scalar homogeneity of `discreteLaplacian` in `q`. -/
theorem discreteLaplacian_smul (G : Grid2D) (kxFace kyFace : Fin G.Nx × Fin G.Ny → ℝ)
    (a : ℝ) (q : G.CellIdx → ℝ) :
    discreteLaplacian G kxFace kyFace (a • q) = a • discreteLaplacian G kxFace kyFace q := by
  ext c
  cases hbc : G.bc <;>
    simp only [discreteLaplacian_apply, xFaceDiffFlux_apply, yFaceDiffFlux_apply, hbc,
      Pi.smul_apply, smul_eq_mul, div_eq_mul_inv] <;>
    (try split_ifs) <;> ring

/-- Global conservation (zero sum over all cells) of `discreteLaplacian`. -/
theorem sum_discreteLaplacian_eq_zero (G : Grid2D) (kxFace kyFace : Fin G.Nx × Fin G.Ny → ℝ)
    (q : G.CellIdx → ℝ) :
    ∑ c : G.CellIdx, discreteLaplacian G kxFace kyFace q c = 0 := by
  have hx : ∑ c : G.CellIdx,
      (xFaceDiffFlux G kxFace q c -
        xFaceDiffFlux G kxFace q (shiftPred G.nx_pos c.1, c.2)) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    symm
    refine Fintype.sum_bijective (fun c : G.CellIdx ↦ (shiftPred G.nx_pos c.1, c.2)) ?_ _ _
      (fun _ ↦ rfl)
    exact (shiftPred_bijective G.nx_pos).prodMap Function.bijective_id
  have hy : ∑ c : G.CellIdx,
      (yFaceDiffFlux G kyFace q c -
        yFaceDiffFlux G kyFace q (c.1, shiftPred G.ny_pos c.2)) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    symm
    refine Fintype.sum_bijective (fun c : G.CellIdx ↦ (c.1, shiftPred G.ny_pos c.2)) ?_ _ _
      (fun _ ↦ rfl)
    exact Function.bijective_id.prodMap (shiftPred_bijective G.ny_pos)
  simp only [discreteLaplacian_apply, Finset.sum_add_distrib, ← Finset.sum_div, hx, hy, zero_div,
    add_zero]

end FlattenerAndLaplacian

/-! ## 3. Positivity-Preserving Steep-Slope Modification (§3.4) -/

section PositivityModification

/-- Modified internal-energy slope `∂V_mod / ∂p` (`eq:Vmod_slope`, lines 1517–1523). -/
noncomputable def vModSlope (dVdp : ℝ → ℝ) (pEps M p : ℝ) : ℝ :=
  if pEps ≤ p then dVdp p else M

/-- Definitional unfolding of `vModSlope`. -/
lemma vModSlope_def (dVdp : ℝ → ℝ) (pEps M : ℝ) :
    vModSlope dVdp pEps M = fun p ↦ if pEps ≤ p then dVdp p else M := (rfl)

/-- Pointwise evaluation of `vModSlope`. -/
@[simp, grind =] lemma vModSlope_apply (dVdp : ℝ → ℝ) (pEps M p : ℝ) :
    vModSlope dVdp pEps M p = if pEps ≤ p then dVdp p else M := (rfl)

/-- Uniform positive lower bound `min M alpha0 ≤ vModSlope dVdp pEps M p` (`equ:alpha0`, line
1627). -/
theorem min_le_vModSlope {dVdp : ℝ → ℝ} {pEps M alpha0 : ℝ}
    (hdV : ∀ p, pEps ≤ p → alpha0 ≤ dVdp p) (p : ℝ) :
    min M alpha0 ≤ vModSlope dVdp pEps M p := by
  rw [vModSlope_apply]
  split_ifs with hp
  · exact (min_le_right _ _).trans (hdV p hp)
  · exact min_le_left _ _

/-- Continuous steep-slope modification `V_mod(p)` of the EOS internal-energy law `V(p)` anchored
at `pEps` (`eq:Vmod`, lines 1529–1535). -/
noncomputable def vMod (V : ℝ → ℝ) (pEps M p : ℝ) : ℝ :=
  if pEps ≤ p then V p else V pEps + M * (p - pEps)

/-- Definitional unfolding of `vMod`. -/
lemma vMod_def (V : ℝ → ℝ) (pEps M : ℝ) :
    vMod V pEps M = fun p ↦ if pEps ≤ p then V p else V pEps + M * (p - pEps) := (rfl)

/-- Pointwise evaluation of `vMod`. -/
@[simp, grind =] lemma vMod_apply (V : ℝ → ℝ) (pEps M p : ℝ) :
    vMod V pEps M p = if pEps ≤ p then V p else V pEps + M * (p - pEps) := (rfl)

/-- Ideal-gas specialization `V(q) = q / (γ - 1)` of `vMod` (`eq:Vmod`, lines 1526–1535). -/
noncomputable def vModIdeal (γ pEps M p : ℝ) : ℝ :=
  vMod (fun q ↦ q / (γ - 1)) pEps M p

/-- Definitional unfolding of `vModIdeal`. -/
lemma vModIdeal_def (γ pEps M : ℝ) :
    vModIdeal γ pEps M = fun p ↦ vMod (fun q ↦ q / (γ - 1)) pEps M p := (rfl)

/-- Pointwise evaluation of `vModIdeal`. -/
@[simp, grind =] lemma vModIdeal_apply (γ pEps M p : ℝ) :
    vModIdeal γ pEps M p = vMod (fun q ↦ q / (γ - 1)) pEps M p := (rfl)

/-- Continuity anchor at `p = pEps`: `vMod V pEps M pEps = V pEps`. -/
@[grind =] theorem vMod_at_pEps (V : ℝ → ℝ) (pEps M : ℝ) :
    vMod V pEps M pEps = V pEps := by
  simp [vMod_apply]

/-- Global continuity of `vMod V pEps M` whenever `V` is continuous on `[pEps, ∞)`. -/
theorem vMod_continuous {V : ℝ → ℝ} {pEps : ℝ} (M : ℝ)
    (hV : ContinuousOn V (Set.Ici pEps)) :
    Continuous (vMod V pEps M) := by
  rw [← continuousOn_univ]
  have hUnion : Set.Iic pEps ∪ Set.Ici pEps = (Set.univ : Set ℝ) := Set.Iic_union_Ici
  rw [← hUnion]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
  · have haff : ContinuousOn (fun p ↦ V pEps + M * (p - pEps)) (Set.Iic pEps) := by fun_prop
    refine haff.congr fun p hp ↦ ?_
    rw [vMod_apply]
    rcases lt_or_eq_of_le hp with hlt | rfl
    · simp [not_le.mpr hlt]
    · simp
  · refine hV.congr fun p hp ↦ ?_
    have hp' : pEps ≤ p := hp
    simp [vMod_apply, hp']

/-- Strict monotonicity of `vMod V pEps M` on `ℝ` when `V` is strictly monotone on `[pEps, ∞)`
and `0 < M`. -/
theorem vMod_strictMono {V : ℝ → ℝ} {pEps M : ℝ}
    (hV : StrictMonoOn V (Set.Ici pEps)) (hM : 0 < M) :
    StrictMono (vMod V pEps M) := by
  intro p q hpq
  rw [vMod_apply, vMod_apply]
  by_cases hp : pEps ≤ p
  · have hq : pEps ≤ q := hp.trans hpq.le
    rw [ite_eq_left hp, ite_eq_left hq]
    exact hV hp hq hpq
  · by_cases hq : pEps ≤ q
    · rw [ite_eq_right hp, ite_eq_left hq]
      have hplt : p < pEps := lt_of_not_ge hp
      have h1 : V pEps + M * (p - pEps) < V pEps := by nlinarith
      have h2 : V pEps ≤ V q := by
        rcases eq_or_lt_of_le hq with rfl | hqgt
        · exact le_rfl
        · exact (hV le_rfl hq hqgt).le
      exact h1.trans_le h2
    · rw [ite_eq_right hp, ite_eq_right hq]
      nlinarith

/-- Global strong monotonicity of `vMod V pEps M`: if `V` is `alpha0`-strongly monotone on
`[pEps, ∞)` and `0 < M`, `0 < alpha0`, then `vMod V pEps M` is `(min M alpha0)`-strongly monotone
on all of `ℝ`. -/
theorem vMod_strongMonotone {V : ℝ → ℝ} {pEps M alpha0 : ℝ}
    (hV : ∀ p ≥ pEps, ∀ q ≥ pEps, p ≤ q → alpha0 * (q - p) ≤ V q - V p)
    {p q : ℝ} (hpq : p ≤ q) :
    min M alpha0 * (q - p) ≤ vMod V pEps M q - vMod V pEps M p := by
  rw [vMod_apply, vMod_apply]
  by_cases hp : pEps ≤ p
  · have hq : pEps ≤ q := hp.trans hpq
    rw [ite_eq_left hq, ite_eq_left hp]
    calc
      min M alpha0 * (q - p) ≤ alpha0 * (q - p) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hpq)
      _ ≤ V q - V p := hV p hp q hq hpq
  · by_cases hq : pEps ≤ q
    · rw [ite_eq_left hq, ite_eq_right hp]
      have h1 : min M alpha0 * (q - pEps) ≤ V q - V pEps :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hq)).trans
          (hV pEps le_rfl q hq hq)
      have h2 : min M alpha0 * (pEps - p) ≤ M * (pEps - p) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
      linarith
    · rw [ite_eq_right hq, ite_eq_right hp]
      calc
        min M alpha0 * (q - p) ≤ M * (q - p) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hpq)
        _ = (V pEps + M * (q - pEps)) - (V pEps + M * (p - pEps)) := by ring

/-- Derivative-based criterion for strong monotonicity on `[pEps, ∞)` via the Mean Value
Theorem (`equ:alpha0`, lines 1618–1628). -/
theorem strongMonotoneOn_of_hasDerivAt {V dVdp : ℝ → ℝ} {pEps alpha0 : ℝ}
    (hcont : ContinuousOn V (Set.Ici pEps))
    (hderiv : ∀ x, pEps < x → HasDerivAt V (dVdp x) x)
    (hbound : ∀ x, pEps < x → alpha0 ≤ dVdp x) :
    ∀ p ≥ pEps, ∀ q ≥ pEps, p ≤ q → alpha0 * (q - p) ≤ V q - V p := by
  intro p hp q hq hpq
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · simp
  · have hcont_Icc : ContinuousOn V (Set.Icc p q) :=
      hcont.mono (fun x hx ↦ hp.trans hx.1)
    have hdiff_Ioo : ∀ x ∈ Set.Ioo p q, HasDerivAt V (dVdp x) x :=
      fun x hx ↦ hderiv x (hp.trans_lt hx.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope V dVdp hlt hcont_Icc hdiff_Ioo
    have hge : alpha0 ≤ (V q - V p) / (q - p) := hslope ▸ hbound c (hp.trans_lt hc.1)
    exact (le_div_iff₀ (sub_pos.mpr hlt)).mp hge

/-- Derivative of `vMod V pEps M` on the physical branch `p > pEps`. -/
theorem hasDerivAt_vMod_gt {V : ℝ → ℝ} {pEps M p dV : ℝ} (hp : pEps < p)
    (hV : HasDerivAt V dV p) :
    HasDerivAt (vMod V pEps M) dV p := by
  refine hV.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hp] with x hx
  simp [vMod_apply, hx.le]

/-- Derivative of `vMod V pEps M` on the floored steep-slope branch `p < pEps`. -/
theorem hasDerivAt_vMod_lt (V : ℝ → ℝ) {pEps M p : ℝ} (hp : p < pEps) :
    HasDerivAt (vMod V pEps M) M p := by
  have haff : HasDerivAt (fun x ↦ V pEps + M * (x - pEps)) M p :=
    ((((hasDerivAt_id p).sub_const pEps).const_mul M).const_add (V pEps)).congr_deriv
      (mul_one M)
  refine haff.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hp] with x hx
  simp [vMod_apply, not_le.mpr hx]

/-- Right-sided derivative of `vMod V pEps M` at the floor `pEps`. -/
theorem hasDerivWithinAt_vMod_Ici {V : ℝ → ℝ} {pEps M dV : ℝ}
    (hV : HasDerivWithinAt V dV (Set.Ici pEps) pEps) :
    HasDerivWithinAt (vMod V pEps M) dV (Set.Ici pEps) pEps := by
  refine hV.congr (fun x hx ↦ ?_) (by simp)
  have hx' : pEps ≤ x := hx
  simp [vMod_apply, hx']

/-- Left-sided derivative of `vMod V pEps M` at the floor `pEps`. -/
theorem hasDerivWithinAt_vMod_Iic (V : ℝ → ℝ) (pEps M : ℝ) :
    HasDerivWithinAt (vMod V pEps M) M (Set.Iic pEps) pEps := by
  have haff : HasDerivWithinAt (fun x ↦ V pEps + M * (x - pEps)) M (Set.Iic pEps) pEps :=
    ((((hasDerivAt_id pEps).sub_const pEps).const_mul M).const_add (V pEps)).hasDerivWithinAt
      (s := Set.Iic pEps) |>.congr_deriv (mul_one M)
  refine haff.congr (fun x hx ↦ ?_) (by simp)
  rw [vMod_apply]
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp
  · simp [not_le.mpr hlt]

/-- Integral representation recovering `vMod` from `vModSlope` anchored at `V pEps`
(`eq:Vmod_slope`, lines 1517–1525). -/
theorem vMod_eq_integral {V dVdp : ℝ → ℝ} {pEps M : ℝ}
    (hcont : ContinuousOn V (Set.Ici pEps))
    (hderiv : ∀ x, pEps < x → HasDerivAt V (dVdp x) x)
    (hint : ∀ q, pEps ≤ q → IntervalIntegrable dVdp MeasureTheory.volume pEps q)
    (p : ℝ) :
    vMod V pEps M p = V pEps + ∫ q in pEps..p, vModSlope dVdp pEps M q := by
  rw [vMod_apply]
  by_cases hp : pEps ≤ p
  · rw [ite_eq_left hp]
    have hcongr : Set.EqOn (vModSlope dVdp pEps M) dVdp (Set.uIcc pEps p) := by
      intro q hq
      rw [Set.uIcc_of_le hp] at hq
      simp [vModSlope_apply, hq.1]
    rw [intervalIntegral.integral_congr hcongr]
    have hftc : (∫ q in pEps..p, dVdp q) = V p - V pEps :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp
        (hcont.mono (fun x hx ↦ hx.1))
        (fun x hx ↦ hderiv x hx.1)
        (hint p hp)
    rw [hftc]
    ring
  · have hlt : p < pEps := lt_of_not_ge hp
    rw [ite_eq_right hp]
    have hae : ∀ᵐ q ∂MeasureTheory.volume, q ∈ Set.uIoc pEps p →
        vModSlope dVdp pEps M q = M := by
      have hne : ∀ᵐ q ∂MeasureTheory.volume, q ≠ pEps := by
        rw [MeasureTheory.ae_iff]
        simp
      filter_upwards [hne] with q hqne hqmem
      rw [Set.uIoc_of_ge hlt.le] at hqmem
      have hqlt : q < pEps := lt_of_le_of_ne hqmem.2 hqne
      simp [vModSlope_apply, not_le.mpr hqlt]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
    ring

/-- Heuristic local penalty identity (`eq:penalty`, lines 1548–1550) for a floored cell
`p_i < pEps` satisfying `vMod V pEps M p_i + T_ii * p_i = β_i`. -/
theorem localPenaltyIdentity {V : ℝ → ℝ} {pEps M Tii pi betai : ℝ}
    (hM : M ≠ 0) (hpi : pi < pEps)
    (heq : vMod V pEps M pi + Tii * pi = betai) :
    pi = pEps + (betai - V pEps - Tii * pi) / M := by
  rw [vMod_apply, ite_eq_right (not_le.mpr hpi)] at heq
  have hmul : M * (pi - pEps) = betai - V pEps - Tii * pi := by linarith
  have hdiv : pi - pEps = (betai - V pEps - Tii * pi) / M := by
    field_simp [hM]
    linarith
  linarith

/-- Shifted linear-diagonal form `(M + T_ii) * (p_i - pEps) = β_i - V(pEps) - T_ii * pEps` of
`eq:penalty`. -/
theorem localPenaltyIdentity_shifted {V : ℝ → ℝ} {pEps M Tii pi betai : ℝ}
    (hpi : pi < pEps) (heq : vMod V pEps M pi + Tii * pi = betai) :
    (M + Tii) * (pi - pEps) = betai - V pEps - Tii * pEps := by
  rw [vMod_apply, ite_eq_right (not_le.mpr hpi)] at heq
  linarith

end PositivityModification

/-! ## 4. Second-Order Stiffly Accurate LSDIRK2 IMEX-RK Tableau (§3.7) -/

section LSDIRK2Tableau

/-- Equivalence between `1 - 1 / √2` (`main.tex`, line 2329) and `dirk2Nu = 1 - √2 / 2`
(`DIRKTableaus.lean`). -/
theorem one_sub_inv_sqrt_two_eq_dirk2Nu : 1 - 1 / Real.sqrt 2 = dirk2Nu := by
  rw [dirk2Nu_def]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  have hinv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    field_simp [hne]
    nlinarith [hsq]
  rw [hinv]

/-- Explicit stage abscissa `c̃ = 1 / (2 ν)` of the LSDIRK2 IMEX-RK scheme (`main.tex`, line
2331). -/
noncomputable def lsdirk2Ctilde : ℝ := 1 / (2 * dirk2Nu)

/-- Definitional unfolding of `lsdirk2Ctilde`. -/
lemma lsdirk2Ctilde_def : lsdirk2Ctilde = 1 / (2 * dirk2Nu) := (rfl)

/-- Positivity `0 < lsdirk2Ctilde`. -/
theorem lsdirk2Ctilde_pos : 0 < lsdirk2Ctilde := by
  rw [lsdirk2Ctilde_def]
  exact div_pos one_pos (mul_pos (by norm_num) dirk2Nu_pos)

/-- Nonvanishing `lsdirk2Ctilde ≠ 0`. -/
theorem lsdirk2Ctilde_ne_zero : lsdirk2Ctilde ≠ 0 := lsdirk2Ctilde_pos.ne'

/-- Key quadrature cancellation `lsdirk2Ctilde * dirk2Nu = 1 / 2`. -/
theorem lsdirk2Ctilde_mul_dirk2Nu : lsdirk2Ctilde * dirk2Nu = 1 / 2 := by
  rw [lsdirk2Ctilde_def]
  have hnu : dirk2Nu ≠ 0 := dirk2Nu_ne_zero
  field_simp

/-- The 2-stage, second-order stiffly accurate `LSDIRK2` IMEX-RK double Butcher tableau
(`eq:butcher`, lines 2312–2332), pairing `dirk2Tableau` with explicit tableau
`(Â = [[0, 0], [c̃, 0]], b̂ = [1 - ν, ν], ĉ = [0, c̃])`. -/
noncomputable def lsdirk2Tableau : IMEXButcherTableau 2 where
  implicit := dirk2Tableau
  explicit := ⟨![![0, 0], ![lsdirk2Ctilde, 0]], ![1 - dirk2Nu, dirk2Nu], ![0, lsdirk2Ctilde]⟩

/-- Definitional unfolding of `lsdirk2Tableau`. -/
lemma lsdirk2Tableau_def :
    lsdirk2Tableau =
      ⟨dirk2Tableau,
        ⟨![![0, 0], ![lsdirk2Ctilde, 0]], ![1 - dirk2Nu, dirk2Nu], ![0, lsdirk2Ctilde]⟩⟩ :=
  (rfl)

@[simp, grind =] lemma lsdirk2Tableau_implicit_eq :
    lsdirk2Tableau.implicit = dirk2Tableau := (rfl)

@[simp, grind =] lemma lsdirk2Tableau_explicit_matrix_zero_zero :
    lsdirk2Tableau.explicit.matrix 0 0 = 0 := (rfl)

@[simp, grind =] lemma lsdirk2Tableau_explicit_matrix_zero_one :
    lsdirk2Tableau.explicit.matrix 0 1 = 0 := (rfl)

@[simp, grind =] lemma lsdirk2Tableau_explicit_matrix_one_zero :
    lsdirk2Tableau.explicit.matrix 1 0 = lsdirk2Ctilde := (rfl)

@[simp, grind =] lemma lsdirk2Tableau_explicit_matrix_one_one :
    lsdirk2Tableau.explicit.matrix 1 1 = 0 := (rfl)

@[simp, grind =] lemma lsdirk2Tableau_explicit_weights_zero :
    lsdirk2Tableau.explicit.weights 0 = 1 - dirk2Nu := (rfl)

@[simp, grind =] lemma lsdirk2Tableau_explicit_weights_one :
    lsdirk2Tableau.explicit.weights 1 = dirk2Nu := (rfl)

@[simp, grind =] lemma lsdirk2Tableau_explicit_nodes_zero :
    lsdirk2Tableau.explicit.nodes 0 = 0 := (rfl)

@[simp, grind =] lemma lsdirk2Tableau_explicit_nodes_one :
    lsdirk2Tableau.explicit.nodes 1 = lsdirk2Ctilde := (rfl)

/-- `lsdirk2Tableau` is DIRK–explicit (`main.tex`, lines 2303–2306). -/
theorem lsdirk2Tableau_isDIRKExplicit : lsdirk2Tableau.IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, lsdirk2Tableau_implicit_eq]
  refine ⟨dirk2Tableau_isDiagonallyImplicit, ?_⟩
  rw [ButcherTableau.isExplicit_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- The implicit part of `lsdirk2Tableau` is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem lsdirk2Tableau_implicit_isNodeConsistent : lsdirk2Tableau.implicit.IsNodeConsistent :=
  dirk2Tableau_isNodeConsistent

/-- The explicit part of `lsdirk2Tableau` is node-consistent (`ĉ_i = ∑_j â_{ij}`). -/
theorem lsdirk2Tableau_explicit_isNodeConsistent : lsdirk2Tableau.explicit.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- The implicit tableau of `lsdirk2Tableau` is stiffly accurate (`main.tex`, lines 2333–2336). -/
theorem lsdirk2Tableau_implicit_isStifflyAccurate : lsdirk2Tableau.implicit.IsStifflyAccurate :=
  dirk2Tableau_isStifflyAccurate

/-- The explicit and implicit weight vectors of `lsdirk2Tableau` coincide (`b̂ = b`, line 2333). -/
theorem lsdirk2Tableau_weights_eq :
    lsdirk2Tableau.explicit.weights = lsdirk2Tableau.implicit.weights := by
  ext i
  fin_cases i <;> simp

/-- `lsdirk2Tableau` satisfies all classical and coupled order-2 IMEX Butcher conditions. -/
theorem lsdirk2Tableau_isIMEXOrderTwo : lsdirk2Tableau.IsIMEXOrderTwo := by
  rw [IMEXButcherTableau.isIMEXOrderTwo_iff, lsdirk2Tableau_implicit_eq]
  refine ⟨dirk2Tableau_isOrderTwo, ?_, ?_, ?_⟩
  · rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
    simp only [Fin.sum_univ_two, lsdirk2Tableau_explicit_weights_zero,
      lsdirk2Tableau_explicit_weights_one, lsdirk2Tableau_explicit_nodes_zero,
      lsdirk2Tableau_explicit_nodes_one]
    exact ⟨by ring, by linear_combination lsdirk2Ctilde_mul_dirk2Nu⟩
  · simp only [Fin.sum_univ_two, dirk2Tableau_weights_zero, dirk2Tableau_weights_one,
      lsdirk2Tableau_explicit_nodes_zero, lsdirk2Tableau_explicit_nodes_one]
    linear_combination lsdirk2Ctilde_mul_dirk2Nu
  · simp only [Fin.sum_univ_two, lsdirk2Tableau_explicit_weights_zero,
      lsdirk2Tableau_explicit_weights_one, dirk2Tableau_nodes_zero, dirk2Tableau_nodes_one]
    linear_combination -dirk2Nu_sq

/-- `lsdirk2Tableau` does not have shared stage nodes (`c ≠ ĉ`, since `c₀ = ν ≠ 0 = ĉ₀`). -/
theorem not_lsdirk2Tableau_hasSharedNodes : ¬ lsdirk2Tableau.HasSharedNodes := by
  intro hc
  have h0 := hc.apply 0
  rw [lsdirk2Tableau_implicit_eq, dirk2Tableau_nodes_zero, lsdirk2Tableau_explicit_nodes_zero] at h0
  exact dirk2Nu_ne_zero h0

/-- The explicit component of `lsdirk2Tableau` is not stiffly accurate (`â_{1,1} = 0 ≠ ν = b̂₁`). -/
theorem not_lsdirk2Tableau_explicit_isStifflyAccurate :
    ¬ lsdirk2Tableau.explicit.IsStifflyAccurate := by
  intro hSA
  have h1 := (ButcherTableau.isStifflyAccurate_iff.mp hSA) 1
  simp at h1
  exact dirk2Nu_ne_zero h1.symm

/-- Autonomous semi-implicit IMEX stage recurrence (`equ:stage_flux`, lines 2342–2373):
`U_E^i = u₀ + dt • ∑_j â_{ij} • k_j`, `U_I^i = u₀ + dt • ∑_j a_{ij} • k_j`, and
`k_i = H (U_E^i) (U_I^i)`. -/
def IsSemiImplicitStageSolution {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : IMEXButcherTableau s) (H : E → E → E) (dt : ℝ) (u₀ : E)
    (uE uI k : Fin s → E) : Prop :=
  (∀ i : Fin s, uE i = u₀ + dt • ∑ j : Fin s, T.explicit.matrix i j • k j) ∧
  (∀ i : Fin s, uI i = u₀ + dt • ∑ j : Fin s, T.implicit.matrix i j • k j) ∧
  (∀ i : Fin s, k i = H (uE i) (uI i))

/-- Definitional unfolding of `IsSemiImplicitStageSolution`. -/
lemma isSemiImplicitStageSolution_def {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : IMEXButcherTableau s) (H : E → E → E) (dt : ℝ) (u₀ : E) (uE uI k : Fin s → E) :
    IsSemiImplicitStageSolution T H dt u₀ uE uI k =
      ((∀ i : Fin s, uE i = u₀ + dt • ∑ j : Fin s, T.explicit.matrix i j • k j) ∧
      (∀ i : Fin s, uI i = u₀ + dt • ∑ j : Fin s, T.implicit.matrix i j • k j) ∧
      (∀ i : Fin s, k i = H (uE i) (uI i))) := (rfl)

/-- Characterization of `IsSemiImplicitStageSolution`. -/
@[simp, grind =] lemma isSemiImplicitStageSolution_iff {s : ℕ} {E : Type*} [AddCommMonoid E]
    [Module ℝ E] {T : IMEXButcherTableau s} {H : E → E → E} {dt : ℝ} {u₀ : E}
    {uE uI k : Fin s → E} :
    IsSemiImplicitStageSolution T H dt u₀ uE uI k ↔
      (∀ i : Fin s, uE i = u₀ + dt • ∑ j : Fin s, T.explicit.matrix i j • k j) ∧
      (∀ i : Fin s, uI i = u₀ + dt • ∑ j : Fin s, T.implicit.matrix i j • k j) ∧
      (∀ i : Fin s, k i = H (uE i) (uI i)) := Iff.rfl

/-- Explicit stage expansion for `lsdirk2Tableau` matching `equ:stage_flux` (lines 2344–2372). -/
theorem lsdirk2_stage_explicit_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {H : E → E → E} {dt : ℝ} {u₀ : E} {uE uI k : Fin 2 → E}
    (hsol : IsSemiImplicitStageSolution lsdirk2Tableau H dt u₀ uE uI k) :
    uE 0 = u₀ ∧
    uE 1 = u₀ + (dt * lsdirk2Ctilde) • k 0 ∧
    uI 0 = u₀ + (dt * dirk2Nu) • k 0 ∧
    uI 1 = u₀ + (dt * (1 - dirk2Nu)) • k 0 + (dt * dirk2Nu) • k 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Fin.sum_univ_two] using hsol.1 0
  · simpa [Fin.sum_univ_two, smul_smul] using hsol.1 1
  · simpa [Fin.sum_univ_two, smul_smul] using hsol.2.1 0
  · have h1 := hsol.2.1 1
    simp only [Fin.sum_univ_two, lsdirk2Tableau_implicit_eq, dirk2Tableau_matrix_one_zero,
      dirk2Tableau_matrix_one_one, smul_add, smul_smul] at h1
    simpa [add_assoc] using h1

/-- Stiff accuracy of `lsdirk2Tableau` (`main.tex`, lines 2380–2382): under the autonomous IMEX
stage recurrence `equ:stage_flux`, the step output `u₀ + dt • ∑ j, b_j • k_j` equals the last
implicit stage `uI 1`. -/
theorem lsdirk2_stageOut_eq_last_implicit {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {H : E → E → E} {dt : ℝ} {u₀ : E} {uE uI k : Fin 2 → E}
    (hsol : IsSemiImplicitStageSolution lsdirk2Tableau H dt u₀ uE uI k) :
    u₀ + dt • ∑ j : Fin 2, lsdirk2Tableau.implicit.weights j • k j = uI 1 := by
  have hlast := hsol.2.1 1
  have hweights : (∑ j : Fin 2, lsdirk2Tableau.implicit.weights j • k j) =
      ∑ j : Fin 2, lsdirk2Tableau.implicit.matrix (Fin.last 1) j • k j :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [lsdirk2Tableau_implicit_isStifflyAccurate j]
  rw [hweights]
  exact hlast.symm

end LSDIRK2Tableau

end Papers.arxiv_2608_15837
