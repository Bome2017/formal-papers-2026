module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chetan Singh, Harish Kumar, Deepak Bhoriya,
   Dinshaw S. Balsara, "Entropy stable numerical schemes for divergence diminishing Chew,
   Goldberger & Low equations for plasma flows", arXiv:2602.20757 (v2),
   https://arxiv.org/abs/2602.20757. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the GLM-CGL System

Canonical Lean 4 definitions on `Fin 10 → ℝ` and `Matrix (Fin 10) (Fin 10) ℝ` for the
Generalized Lagrange Multiplier Chew--Goldberger--Low (GLM-CGL) equations of Singh, Kumar,
Bhoriya, and Balsara (`arXiv:2602.20757v2`), covering Sections 2--3 and Appendices A--C.

## Main declarations

* Conservative/primitive state accessors and conversions (`primToCons`, `consToPrim`,
  `pressureTensor`, `cglEnergy`, `pPerp`, `deltaP`, `avgPressure`).
* Admissible domain `IsAdmissibleDomain` (`Ω`), Kato bounds `pMin`, `pMax`, and Kato wave
  ordering regimes (`IsKatoRegime1`, `IsKatoRegime2`, `IsKatoRegime3`).
* Entropy `entropyFun`, entropy fluxes `entropyFluxX`/`entropyFluxY`, entropy variable
  `entropyVar` (`V`), conservative/CGL/GLM fluxes (`fluxCglX`, `fluxGlmX`, `fluxX`, and `Y`),
  Godunov degree-1 homogeneous functional `phiGodunov`/`phiGodunovOfV`, gradient `phiDerivAt`,
  and potentials `potentialX`/`potentialY`.
* Non-conservative terms (`upsilonX`, `upsilonY`, `ncMatX`, `ncMatY`) and wave-speed eigenvalues
  (`symEigX`, `symEigY`, `glmCglEigTildeX`, `glmCglEigX`, and `Y`).

## Source correspondence

* `cas-sc-main.tex` (`arXiv:2602.20757v2`):
  Section 2 (`\label{CGL_analysis}`, Eq. `\eqref{eq:cgl_con}`, `\eqref{eq:EOS}`),
  Section 3 (`\label{GLM_formulation}`, Eqs. `\eqref{eq:glm_cgl_con}`--`\eqref{eq:eigenval_y}`),
  Appendix A (`\label{Eiegn_value_admissible domain}`), Appendix B (`\label{NC_CGL_Matrices}`,
  where `ncMatY` restores the omitted 10th zero row of $\mathbf{C}_y(\mathbf{U})$ at
  `cas-sc-main.tex:1374-1385`; see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2602_20757

section StateAccessors

/-- Conservative density $\rho = U_0$. -/
def rho (U : Fin 10 → ℝ) : ℝ := U 0

theorem rho_def (U : Fin 10 → ℝ) : rho U = U 0 := by rfl

@[simp] theorem rho_apply (U : Fin 10 → ℝ) : rho U = U 0 := by rfl

/-- Conservative $x$-momentum $\rho v_x = U_1$. -/
def momX (U : Fin 10 → ℝ) : ℝ := U 1

@[simp] theorem momX_apply (U : Fin 10 → ℝ) : momX U = U 1 := by rfl

/-- Conservative $y$-momentum $\rho v_y = U_2$. -/
def momY (U : Fin 10 → ℝ) : ℝ := U 2

@[simp] theorem momY_apply (U : Fin 10 → ℝ) : momY U = U 2 := by rfl

/-- Conservative $z$-momentum $\rho v_z = U_3$. -/
def momZ (U : Fin 10 → ℝ) : ℝ := U 3

@[simp] theorem momZ_apply (U : Fin 10 → ℝ) : momZ U = U 3 := by rfl

/-- Parallel pressure component $p_\parallel = U_4$. -/
def pPar (U : Fin 10 → ℝ) : ℝ := U 4

@[simp] theorem pPar_apply (U : Fin 10 → ℝ) : pPar U = U 4 := by rfl

/-- Modified total energy $E = U_5$ including the GLM contribution $\frac{1}{2}\Psi^2$. -/
def totalEnergy (U : Fin 10 → ℝ) : ℝ := U 5

@[simp] theorem totalEnergy_apply (U : Fin 10 → ℝ) : totalEnergy U = U 5 := by rfl

/-- Magnetic field $x$-component $B_x = U_6$. -/
def magX (U : Fin 10 → ℝ) : ℝ := U 6

@[simp] theorem magX_apply (U : Fin 10 → ℝ) : magX U = U 6 := by rfl

/-- Magnetic field $y$-component $B_y = U_7$. -/
def magY (U : Fin 10 → ℝ) : ℝ := U 7

@[simp] theorem magY_apply (U : Fin 10 → ℝ) : magY U = U 7 := by rfl

/-- Magnetic field $z$-component $B_z = U_8$. -/
def magZ (U : Fin 10 → ℝ) : ℝ := U 8

@[simp] theorem magZ_apply (U : Fin 10 → ℝ) : magZ U = U 8 := by rfl

/-- GLM divergence-cleaning scalar potential $\Psi = U_9$. -/
def psi (U : Fin 10 → ℝ) : ℝ := U 9

@[simp] theorem psi_apply (U : Fin 10 → ℝ) : psi U = U 9 := by rfl

/-- Velocity $x$-component $v_x = (\rho v_x)/\rho$ extracted from conservative variables. -/
noncomputable def vx (U : Fin 10 → ℝ) : ℝ := U 1 / U 0

@[simp] theorem vx_apply (U : Fin 10 → ℝ) : vx U = U 1 / U 0 := by rfl

/-- Velocity $y$-component $v_y = (\rho v_y)/\rho$ extracted from conservative variables. -/
noncomputable def vy (U : Fin 10 → ℝ) : ℝ := U 2 / U 0

@[simp] theorem vy_apply (U : Fin 10 → ℝ) : vy U = U 2 / U 0 := by rfl

/-- Velocity $z$-component $v_z = (\rho v_z)/\rho$ extracted from conservative variables. -/
noncomputable def vz (U : Fin 10 → ℝ) : ℝ := U 3 / U 0

@[simp] theorem vz_apply (U : Fin 10 → ℝ) : vz U = U 3 / U 0 := by rfl

/-- Squared flow speed $|\mathbf{v}|^2 = v_x^2 + v_y^2 + v_z^2$. -/
noncomputable def velSq (U : Fin 10 → ℝ) : ℝ := vx U ^ 2 + vy U ^ 2 + vz U ^ 2

@[simp] theorem velSq_apply (U : Fin 10 → ℝ) :
    velSq U = (U 1 / U 0) ^ 2 + (U 2 / U 0) ^ 2 + (U 3 / U 0) ^ 2 := by rfl

/-- Squared magnetic field norm $|\mathbf{B}|^2 = B_x^2 + B_y^2 + B_z^2$. -/
def magSq (U : Fin 10 → ℝ) : ℝ := U 6 ^ 2 + U 7 ^ 2 + U 8 ^ 2

@[simp] theorem magSq_apply (U : Fin 10 → ℝ) : magSq U = U 6 ^ 2 + U 7 ^ 2 + U 8 ^ 2 := by rfl

/-- Euclidean norm $|\mathbf{B}| = \sqrt{B_x^2 + B_y^2 + B_z^2}$ of the magnetic field. -/
noncomputable def magNorm (U : Fin 10 → ℝ) : ℝ := Real.sqrt (magSq U)

@[simp] theorem magNorm_apply (U : Fin 10 → ℝ) :
    magNorm U = Real.sqrt (U 6 ^ 2 + U 7 ^ 2 + U 8 ^ 2) := by rfl

/-- Unit magnetic vector components $b_x, b_y, b_z = B_x/|\mathbf{B}|, \dots$. -/
noncomputable def unitBX (U : Fin 10 → ℝ) : ℝ := U 6 / magNorm U

@[simp] theorem unitBX_apply (U : Fin 10 → ℝ) : unitBX U = U 6 / magNorm U := by rfl

/-- Unit magnetic vector $y$-component $b_y = B_y / |\mathbf{B}|$. -/
noncomputable def unitBY (U : Fin 10 → ℝ) : ℝ := U 7 / magNorm U

@[simp] theorem unitBY_apply (U : Fin 10 → ℝ) : unitBY U = U 7 / magNorm U := by rfl

/-- Unit magnetic vector $z$-component $b_z = B_z / |\mathbf{B}|$. -/
noncomputable def unitBZ (U : Fin 10 → ℝ) : ℝ := U 8 / magNorm U

@[simp] theorem unitBZ_apply (U : Fin 10 → ℝ) : unitBZ U = U 8 / magNorm U := by rfl

/-- Euclidean dot product $\mathbf{v} \cdot \mathbf{B}$. -/
noncomputable def vDotB (U : Fin 10 → ℝ) : ℝ := vx U * U 6 + vy U * U 7 + vz U * U 8

@[simp] theorem vDotB_apply (U : Fin 10 → ℝ) :
    vDotB U = (U 1 / U 0) * U 6 + (U 2 / U 0) * U 7 + (U 3 / U 0) * U 8 := by rfl

/-- Dot product $\mathbf{v} \cdot \mathbf{b}$ with the unit magnetic vector. -/
noncomputable def vDotUnitB (U : Fin 10 → ℝ) : ℝ :=
  vx U * unitBX U + vy U * unitBY U + vz U * unitBZ U

@[simp] theorem vDotUnitB_apply (U : Fin 10 → ℝ) :
    vDotUnitB U =
      (U 1 / U 0) * unitBX U + (U 2 / U 0) * unitBY U + (U 3 / U 0) * unitBZ U := by rfl

/-- Perpendicular pressure component $p_\perp$ recovered from $E$ via Eq. `\eqref{eq:AEOS}`:
$p_\perp = E - \frac{1}{2}\rho |\mathbf{v}|^2 - \frac{1}{2}|\mathbf{B}|^2
- \frac{1}{2}p_\parallel - \frac{1}{2}\Psi^2$. -/
noncomputable def pPerp (U : Fin 10 → ℝ) : ℝ :=
  U 5 - (1 / 2 : ℝ) * (U 0 * velSq U) - (1 / 2 : ℝ) * magSq U -
    (1 / 2 : ℝ) * U 4 - (1 / 2 : ℝ) * U 9 ^ 2

theorem pPerp_def (U : Fin 10 → ℝ) :
    pPerp U = U 5 - (1 / 2 : ℝ) * (U 0 * velSq U) - (1 / 2 : ℝ) * magSq U -
      (1 / 2 : ℝ) * U 4 - (1 / 2 : ℝ) * U 9 ^ 2 := by rfl

@[simp] theorem pPerp_apply (U : Fin 10 → ℝ) :
    pPerp U = U 5 - (1 / 2 : ℝ) * (U 0 * ((U 1 / U 0) ^ 2 + (U 2 / U 0) ^ 2 + (U 3 / U 0) ^ 2)) -
      (1 / 2 : ℝ) * (U 6 ^ 2 + U 7 ^ 2 + U 8 ^ 2) - (1 / 2 : ℝ) * U 4 -
      (1 / 2 : ℝ) * U 9 ^ 2 := by rfl

/-- Average scalar pressure $p = \frac{2 p_\perp + p_\parallel}{3}$. -/
noncomputable def avgPressure (U : Fin 10 → ℝ) : ℝ := (2 * pPerp U + U 4) / 3

@[simp] theorem avgPressure_apply (U : Fin 10 → ℝ) :
    avgPressure U = (2 * pPerp U + U 4) / 3 := by rfl

/-- CGL total energy $e = \frac{1}{2}(\rho|\mathbf{v}|^2 + |\mathbf{B}|^2 + 3p)$ from
Eq. `\eqref{eq:EOS}`. -/
noncomputable def cglEnergy (U : Fin 10 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (U 0 * velSq U + magSq U + 3 * avgPressure U)

theorem cglEnergy_def (U : Fin 10 → ℝ) :
    cglEnergy U = (1 / 2 : ℝ) * (U 0 * velSq U + magSq U + 3 * avgPressure U) := by rfl

@[simp] theorem cglEnergy_eq (U : Fin 10 → ℝ) :
    cglEnergy U = U 5 - (1 / 2 : ℝ) * U 9 ^ 2 := by
  rw [cglEnergy_def, avgPressure_apply, pPerp_def]
  ring

/-- Pressure anisotropy difference $\Delta P = p_\parallel - p_\perp$. -/
noncomputable def deltaP (U : Fin 10 → ℝ) : ℝ := U 4 - pPerp U

@[simp] theorem deltaP_apply (U : Fin 10 → ℝ) : deltaP U = U 4 - pPerp U := by rfl

/-- Gyrotropic CGL pressure tensor
$\mathbf{P} = p_\parallel \mathbf{b}\mathbf{b}^\top +
p_\perp(\mathbf{I} - \mathbf{b}\mathbf{b}^\top)$. -/
noncomputable def pressureTensor (U : Fin 10 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let b : Fin 3 → ℝ := fun i ↦ match i.1 with | 0 => unitBX U | 1 => unitBY U | _ => unitBZ U
  Matrix.of fun i j ↦
    pPerp U * (if i = j then 1 else 0) + (U 4 - pPerp U) * (b i * b j)

theorem pressureTensor_def (U : Fin 10 → ℝ) :
    pressureTensor U =
      Matrix.of fun i j ↦
        let b : Fin 3 → ℝ := fun k ↦ match k.1 with
          | 0 => unitBX U | 1 => unitBY U | _ => unitBZ U
        pPerp U * (if i = j then 1 else 0) + (U 4 - pPerp U) * (b i * b j) := by rfl

theorem pressureTensor_isSymm (U : Fin 10 → ℝ) : (pressureTensor U).IsSymm := by
  ext i j
  simp only [pressureTensor_def, Matrix.transpose_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := fun h ↦ hij h.symm
    simp only [hij, hji, ↓reduceIte]
    ring

/-- Unit magnetic vector squared norm identity `b_x^2 + b_y^2 + b_z^2 = 1`
when `|\mathbf{B}|^2 > 0`. -/
theorem unitBSq_sum {U : Fin 10 → ℝ} (hB : 0 < magSq U) :
    unitBX U ^ 2 + unitBY U ^ 2 + unitBZ U ^ 2 = 1 := by
  rw [unitBX_apply, unitBY_apply, unitBZ_apply, magNorm_apply]
  have hB' : U 6 ^ 2 + U 7 ^ 2 + U 8 ^ 2 ≠ 0 := by simpa [magSq_apply] using hB.ne'
  have hsq : Real.sqrt (U 6 ^ 2 + U 7 ^ 2 + U 8 ^ 2) ^ 2 = U 6 ^ 2 + U 7 ^ 2 + U 8 ^ 2 :=
    Real.sq_sqrt hB.le
  calc
    (U 6 / Real.sqrt (U 6 ^ 2 + U 7 ^ 2 + U 8 ^ 2)) ^ 2 +
        (U 7 / Real.sqrt (U 6 ^ 2 + U 7 ^ 2 + U 8 ^ 2)) ^ 2 +
        (U 8 / Real.sqrt (U 6 ^ 2 + U 7 ^ 2 + U 8 ^ 2)) ^ 2
        = (U 6 ^ 2 + U 7 ^ 2 + U 8 ^ 2) / Real.sqrt (U 6 ^ 2 + U 7 ^ 2 + U 8 ^ 2) ^ 2 := by
          ring
    _ = 1 := by rw [hsq]; exact div_self hB'

end StateAccessors

section PrimConsConversions

/-- Map primitive variables $\mathbf{w} = (\rho, v_x, v_y, v_z, p_\parallel, p_\perp,
B_x, B_y, B_z, \Psi)$ to conservative variables $\mathbf{U}$. -/
noncomputable def primToCons (W : Fin 10 → ℝ) : Fin 10 → ℝ := fun i ↦
  match i.1 with
  | 0 => W 0
  | 1 => W 0 * W 1
  | 2 => W 0 * W 2
  | 3 => W 0 * W 3
  | 4 => W 4
  | 5 => (1 / 2 : ℝ) * W 0 * (W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2) +
      (1 / 2 : ℝ) * (W 6 ^ 2 + W 7 ^ 2 + W 8 ^ 2) +
      (1 / 2 : ℝ) * W 4 + W 5 + (1 / 2 : ℝ) * W 9 ^ 2
  | 6 => W 6
  | 7 => W 7
  | 8 => W 8
  | _ => W 9

theorem primToCons_def (W : Fin 10 → ℝ) :
    primToCons W = fun i ↦
      match i.1 with
      | 0 => W 0
      | 1 => W 0 * W 1
      | 2 => W 0 * W 2
      | 3 => W 0 * W 3
      | 4 => W 4
      | 5 => (1 / 2 : ℝ) * W 0 * (W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2) +
          (1 / 2 : ℝ) * (W 6 ^ 2 + W 7 ^ 2 + W 8 ^ 2) +
          (1 / 2 : ℝ) * W 4 + W 5 + (1 / 2 : ℝ) * W 9 ^ 2
      | 6 => W 6
      | 7 => W 7
      | 8 => W 8
      | _ => W 9 := by rfl

@[simp] theorem primToCons_zero (W : Fin 10 → ℝ) : primToCons W 0 = W 0 := by rfl
@[simp] theorem primToCons_one (W : Fin 10 → ℝ) : primToCons W 1 = W 0 * W 1 := by rfl
@[simp] theorem primToCons_two (W : Fin 10 → ℝ) : primToCons W 2 = W 0 * W 2 := by rfl
@[simp] theorem primToCons_three (W : Fin 10 → ℝ) : primToCons W 3 = W 0 * W 3 := by rfl
@[simp] theorem primToCons_four (W : Fin 10 → ℝ) : primToCons W 4 = W 4 := by rfl
@[simp] theorem primToCons_five (W : Fin 10 → ℝ) :
    primToCons W 5 = (1 / 2 : ℝ) * W 0 * (W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2) +
      (1 / 2 : ℝ) * (W 6 ^ 2 + W 7 ^ 2 + W 8 ^ 2) +
      (1 / 2 : ℝ) * W 4 + W 5 + (1 / 2 : ℝ) * W 9 ^ 2 := by rfl
@[simp] theorem primToCons_six (W : Fin 10 → ℝ) : primToCons W 6 = W 6 := by rfl
@[simp] theorem primToCons_seven (W : Fin 10 → ℝ) : primToCons W 7 = W 7 := by rfl
@[simp] theorem primToCons_eight (W : Fin 10 → ℝ) : primToCons W 8 = W 8 := by rfl
@[simp] theorem primToCons_nine (W : Fin 10 → ℝ) : primToCons W 9 = W 9 := by rfl

/-- Map conservative variables $\mathbf{U}$ to primitive variables $\mathbf{w}$. -/
noncomputable def consToPrim (U : Fin 10 → ℝ) : Fin 10 → ℝ := fun i ↦
  match i.1 with
  | 0 => U 0
  | 1 => vx U
  | 2 => vy U
  | 3 => vz U
  | 4 => U 4
  | 5 => pPerp U
  | 6 => U 6
  | 7 => U 7
  | 8 => U 8
  | _ => U 9

theorem consToPrim_def (U : Fin 10 → ℝ) :
    consToPrim U = fun i ↦
      match i.1 with
      | 0 => U 0
      | 1 => vx U
      | 2 => vy U
      | 3 => vz U
      | 4 => U 4
      | 5 => pPerp U
      | 6 => U 6
      | 7 => U 7
      | 8 => U 8
      | _ => U 9 := by rfl

@[simp] theorem consToPrim_zero (U : Fin 10 → ℝ) : consToPrim U 0 = U 0 := by rfl
@[simp] theorem consToPrim_one (U : Fin 10 → ℝ) : consToPrim U 1 = vx U := by rfl
@[simp] theorem consToPrim_two (U : Fin 10 → ℝ) : consToPrim U 2 = vy U := by rfl
@[simp] theorem consToPrim_three (U : Fin 10 → ℝ) : consToPrim U 3 = vz U := by rfl
@[simp] theorem consToPrim_four (U : Fin 10 → ℝ) : consToPrim U 4 = U 4 := by rfl
@[simp] theorem consToPrim_five (U : Fin 10 → ℝ) : consToPrim U 5 = pPerp U := by rfl
@[simp] theorem consToPrim_six (U : Fin 10 → ℝ) : consToPrim U 6 = U 6 := by rfl
@[simp] theorem consToPrim_seven (U : Fin 10 → ℝ) : consToPrim U 7 = U 7 := by rfl
@[simp] theorem consToPrim_eight (U : Fin 10 → ℝ) : consToPrim U 8 = U 8 := by rfl
@[simp] theorem consToPrim_nine (U : Fin 10 → ℝ) : consToPrim U 9 = U 9 := by rfl

/-- `consToPrim` is a left inverse of `primToCons` whenever density $W_0 \neq 0$. -/
theorem consToPrim_primToCons {W : Fin 10 → ℝ} (hρ : W 0 ≠ 0) :
    consToPrim (primToCons W) = W := by
  ext i
  fin_cases i <;> simp [hρ]
  field_simp [hρ]; ring

/-- `primToCons` is a left inverse of `consToPrim` whenever density $U_0 \neq 0$. -/
theorem primToCons_consToPrim {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) :
    primToCons (consToPrim U) = U := by
  ext i
  fin_cases i <;> simp <;> field_simp [hρ]; ring

end PrimConsConversions

section DomainAndKato

/-- Inverse perpendicular pressure parameter $\beta_\perp = \rho / p_\perp$. -/
noncomputable def betaPerp (U : Fin 10 → ℝ) : ℝ := U 0 / pPerp U

@[simp] theorem betaPerp_apply (U : Fin 10 → ℝ) : betaPerp U = U 0 / pPerp U := by rfl

/-- Inverse parallel pressure parameter $\beta_\parallel = \rho / p_\parallel$. -/
noncomputable def betaPar (U : Fin 10 → ℝ) : ℝ := U 0 / U 4

@[simp] theorem betaPar_apply (U : Fin 10 → ℝ) : betaPar U = U 0 / U 4 := by rfl

/-- Kato lower hyperbolicity bound $p_m = \frac{p_\perp^2}{6 p_\perp + 3|\mathbf{B}|^2}$
(Appendix A, `cas-sc-main.tex:1311`). -/
noncomputable def pMin (U : Fin 10 → ℝ) : ℝ :=
  pPerp U ^ 2 / (6 * pPerp U + 3 * magSq U)

@[simp] theorem pMin_apply (U : Fin 10 → ℝ) :
    pMin U = pPerp U ^ 2 / (6 * pPerp U + 3 * magSq U) := by rfl

/-- Kato upper hyperbolicity bound $p_M = |\mathbf{B}|^2 + p_\perp$
(Appendix A, `cas-sc-main.tex:1311`). -/
noncomputable def pMax (U : Fin 10 → ℝ) : ℝ := magSq U + pPerp U

@[simp] theorem pMax_apply (U : Fin 10 → ℝ) : pMax U = magSq U + pPerp U := by rfl

/-- Strict positivity domain $\rho > 0, p_\parallel > 0, p_\perp > 0$ required for physical
entropy convexity and Barth eigenvector scaling. -/
def IsPositiveState (U : Fin 10 → ℝ) : Prop :=
  0 < U 0 ∧ 0 < U 4 ∧ 0 < pPerp U

theorem isPositiveState_def (U : Fin 10 → ℝ) :
    IsPositiveState U = (0 < U 0 ∧ 0 < U 4 ∧ 0 < pPerp U) := by rfl

@[simp] theorem isPositiveState_iff {U : Fin 10 → ℝ} :
    IsPositiveState U ↔ 0 < U 0 ∧ 0 < U 4 ∧ 0 < pPerp U := by exact Iff.rfl

/-- Admissible hyperbolicity domain $\Omega$ for the CGL / GLM-CGL system
(Eq. `\eqref{eq:cgl_domain_new}`): $\rho > 0, p_\parallel > 0, p_\perp > 0,
p_m \le p_\parallel \le p_M$. -/
def IsAdmissibleDomain (U : Fin 10 → ℝ) : Prop :=
  IsPositiveState U ∧ pMin U ≤ U 4 ∧ U 4 ≤ pMax U

theorem isAdmissibleDomain_def (U : Fin 10 → ℝ) :
    IsAdmissibleDomain U = (IsPositiveState U ∧ pMin U ≤ U 4 ∧ U 4 ≤ pMax U) := by rfl

@[simp] theorem isAdmissibleDomain_iff {U : Fin 10 → ℝ} :
    IsAdmissibleDomain U ↔ IsPositiveState U ∧ pMin U ≤ U 4 ∧ U 4 ≤ pMax U := by exact Iff.rfl

theorem IsAdmissibleDomain.isPositiveState {U : Fin 10 → ℝ} (h : IsAdmissibleDomain U) :
    IsPositiveState U := h.1

/-- Kato wave-ordering Regime 1: $p_m \le p_\parallel \le p_M / 4$. -/
def IsKatoRegime1 (U : Fin 10 → ℝ) : Prop :=
  IsAdmissibleDomain U ∧ U 4 ≤ pMax U / 4

@[simp] theorem isKatoRegime1_iff {U : Fin 10 → ℝ} :
    IsKatoRegime1 U ↔ IsAdmissibleDomain U ∧ U 4 ≤ pMax U / 4 := by exact Iff.rfl

/-- Kato wave-ordering Regime 2: $p_M / 4 \le p_\parallel \le p_M / 4 + 3 p_m / 4$. -/
def IsKatoRegime2 (U : Fin 10 → ℝ) : Prop :=
  IsAdmissibleDomain U ∧ pMax U / 4 ≤ U 4 ∧ U 4 ≤ pMax U / 4 + 3 * pMin U / 4

@[simp] theorem isKatoRegime2_iff {U : Fin 10 → ℝ} :
    IsKatoRegime2 U ↔
      IsAdmissibleDomain U ∧ pMax U / 4 ≤ U 4 ∧
        U 4 ≤ pMax U / 4 + 3 * pMin U / 4 := by exact Iff.rfl

/-- Kato wave-ordering Regime 3: $p_M / 4 + 3 p_m / 4 \le p_\parallel \le p_M$. -/
def IsKatoRegime3 (U : Fin 10 → ℝ) : Prop :=
  IsAdmissibleDomain U ∧ pMax U / 4 + 3 * pMin U / 4 ≤ U 4

@[simp] theorem isKatoRegime3_iff {U : Fin 10 → ℝ} :
    IsKatoRegime3 U ↔
      IsAdmissibleDomain U ∧ pMax U / 4 + 3 * pMin U / 4 ≤ U 4 := by exact Iff.rfl

end DomainAndKato

section EntropyAndFluxes

/-- Specific CGL entropy $s = \ln(p_\parallel p_\perp^2 / \rho^5)$
(`cas-sc-main.tex:342`). -/
noncomputable def specificEntropy (U : Fin 10 → ℝ) : ℝ :=
  Real.log (U 4 * pPerp U ^ 2 / U 0 ^ 5)

@[simp] theorem specificEntropy_apply (U : Fin 10 → ℝ) :
    specificEntropy U = Real.log (U 4 * pPerp U ^ 2 / U 0 ^ 5) := by rfl

/-- Mathematical entropy $\mathcal{E}(\mathbf{U}) = -\rho s$ (`cas-sc-main.tex:339`). -/
noncomputable def entropyFun (U : Fin 10 → ℝ) : ℝ := -(U 0) * specificEntropy U

@[simp] theorem entropyFun_apply (U : Fin 10 → ℝ) :
    entropyFun U = -(U 0) * specificEntropy U := by rfl

/-- Entropy flux in $x$-direction $q_x = v_x \mathcal{E}$. -/
noncomputable def entropyFluxX (U : Fin 10 → ℝ) : ℝ := vx U * entropyFun U

@[simp] theorem entropyFluxX_apply (U : Fin 10 → ℝ) :
    entropyFluxX U = vx U * entropyFun U := by rfl

/-- Entropy flux in $y$-direction $q_y = v_y \mathcal{E}$. -/
noncomputable def entropyFluxY (U : Fin 10 → ℝ) : ℝ := vy U * entropyFun U

@[simp] theorem entropyFluxY_apply (U : Fin 10 → ℝ) :
    entropyFluxY U = vy U * entropyFun U := by rfl

/-- Entropy variable vector $\mathbf{V} = \nabla_{\mathbf{U}}\mathcal{E}$ from
Eq. `\eqref{eq:envar_glm}` (`cas-sc-main.tex:346`). -/
noncomputable def entropyVar (U : Fin 10 → ℝ) : Fin 10 → ℝ := fun i ↦
  match i.1 with
  | 0 => 5 - specificEntropy U - betaPerp U * velSq U
  | 1 => 2 * betaPerp U * vx U
  | 2 => 2 * betaPerp U * vy U
  | 3 => 2 * betaPerp U * vz U
  | 4 => -betaPar U + betaPerp U
  | 5 => -2 * betaPerp U
  | 6 => 2 * betaPerp U * U 6
  | 7 => 2 * betaPerp U * U 7
  | 8 => 2 * betaPerp U * U 8
  | _ => 2 * betaPerp U * U 9

theorem entropyVar_def (U : Fin 10 → ℝ) :
    entropyVar U = fun i ↦
      match i.1 with
      | 0 => 5 - specificEntropy U - betaPerp U * velSq U
      | 1 => 2 * betaPerp U * vx U
      | 2 => 2 * betaPerp U * vy U
      | 3 => 2 * betaPerp U * vz U
      | 4 => -betaPar U + betaPerp U
      | 5 => -2 * betaPerp U
      | 6 => 2 * betaPerp U * U 6
      | 7 => 2 * betaPerp U * U 7
      | 8 => 2 * betaPerp U * U 8
      | _ => 2 * betaPerp U * U 9 := by rfl

@[simp] theorem entropyVar_zero (U : Fin 10 → ℝ) :
    entropyVar U 0 = 5 - specificEntropy U - betaPerp U * velSq U := by rfl
@[simp] theorem entropyVar_one (U : Fin 10 → ℝ) : entropyVar U 1 = 2 * betaPerp U * vx U := by rfl
@[simp] theorem entropyVar_two (U : Fin 10 → ℝ) : entropyVar U 2 = 2 * betaPerp U * vy U := by rfl
@[simp] theorem entropyVar_three (U : Fin 10 → ℝ) : entropyVar U 3 = 2 * betaPerp U * vz U := by rfl
@[simp] theorem entropyVar_four (U : Fin 10 → ℝ) :
    entropyVar U 4 = -betaPar U + betaPerp U := by rfl
@[simp] theorem entropyVar_five (U : Fin 10 → ℝ) : entropyVar U 5 = -2 * betaPerp U := by rfl
@[simp] theorem entropyVar_six (U : Fin 10 → ℝ) : entropyVar U 6 = 2 * betaPerp U * U 6 := by rfl
@[simp] theorem entropyVar_seven (U : Fin 10 → ℝ) : entropyVar U 7 = 2 * betaPerp U * U 7 := by rfl
@[simp] theorem entropyVar_eight (U : Fin 10 → ℝ) : entropyVar U 8 = 2 * betaPerp U * U 8 := by rfl
@[simp] theorem entropyVar_nine (U : Fin 10 → ℝ) : entropyVar U 9 = 2 * betaPerp U * U 9 := by rfl

/-- Conservative reformulated flux $\mathbf{f}_x$ in the $x$-direction from
Eq. `\eqref{eq:glm_cgl_ref_noncons}` (`cas-sc-main.tex:446-457`). -/
noncomputable def fluxX (ch : ℝ) (U : Fin 10 → ℝ) : Fin 10 → ℝ := fun i ↦
  match i.1 with
  | 0 => U 0 * vx U
  | 1 => U 0 * vx U ^ 2 + pPerp U - (U 6 ^ 2 - magSq U / 2)
  | 2 => U 0 * vx U * vy U - U 6 * U 7
  | 3 => U 0 * vx U * vz U - U 6 * U 8
  | 4 => U 4 * vx U
  | 5 => vx U * (cglEnergy U + pPerp U + magSq U / 2) - U 6 * vDotB U + ch * U 9 * U 6
  | 6 => ch * U 9
  | 7 => vx U * U 7 - vy U * U 6
  | 8 => vx U * U 8 - vz U * U 6
  | _ => ch * U 6

theorem fluxX_def (ch : ℝ) (U : Fin 10 → ℝ) :
    fluxX ch U = fun i ↦
      match i.1 with
      | 0 => U 0 * vx U
      | 1 => U 0 * vx U ^ 2 + pPerp U - (U 6 ^ 2 - magSq U / 2)
      | 2 => U 0 * vx U * vy U - U 6 * U 7
      | 3 => U 0 * vx U * vz U - U 6 * U 8
      | 4 => U 4 * vx U
      | 5 => vx U * (cglEnergy U + pPerp U + magSq U / 2) - U 6 * vDotB U + ch * U 9 * U 6
      | 6 => ch * U 9
      | 7 => vx U * U 7 - vy U * U 6
      | 8 => vx U * U 8 - vz U * U 6
      | _ => ch * U 6 := by rfl

@[simp] theorem fluxX_zero (ch : ℝ) (U : Fin 10 → ℝ) : fluxX ch U 0 = U 0 * vx U := by rfl
@[simp] theorem fluxX_one (ch : ℝ) (U : Fin 10 → ℝ) :
    fluxX ch U 1 = U 0 * vx U ^ 2 + pPerp U - (U 6 ^ 2 - magSq U / 2) := by rfl
@[simp] theorem fluxX_two (ch : ℝ) (U : Fin 10 → ℝ) :
    fluxX ch U 2 = U 0 * vx U * vy U - U 6 * U 7 := by rfl
@[simp] theorem fluxX_three (ch : ℝ) (U : Fin 10 → ℝ) :
    fluxX ch U 3 = U 0 * vx U * vz U - U 6 * U 8 := by rfl
@[simp] theorem fluxX_four (ch : ℝ) (U : Fin 10 → ℝ) : fluxX ch U 4 = U 4 * vx U := by rfl
@[simp] theorem fluxX_five (ch : ℝ) (U : Fin 10 → ℝ) :
    fluxX ch U 5 =
      vx U * (cglEnergy U + pPerp U + magSq U / 2) - U 6 * vDotB U + ch * U 9 * U 6 := by rfl
@[simp] theorem fluxX_six (ch : ℝ) (U : Fin 10 → ℝ) : fluxX ch U 6 = ch * U 9 := by rfl
@[simp] theorem fluxX_seven (ch : ℝ) (U : Fin 10 → ℝ) :
    fluxX ch U 7 = vx U * U 7 - vy U * U 6 := by rfl
@[simp] theorem fluxX_eight (ch : ℝ) (U : Fin 10 → ℝ) :
    fluxX ch U 8 = vx U * U 8 - vz U * U 6 := by rfl
@[simp] theorem fluxX_nine (ch : ℝ) (U : Fin 10 → ℝ) : fluxX ch U 9 = ch * U 6 := by rfl

/-- Conservative reformulated flux $\mathbf{f}_y$ in the $y$-direction from
Eq. `\eqref{eq:glm_cgl_ref_noncons}` (`cas-sc-main.tex:457-468`). -/
noncomputable def fluxY (ch : ℝ) (U : Fin 10 → ℝ) : Fin 10 → ℝ := fun i ↦
  match i.1 with
  | 0 => U 0 * vy U
  | 1 => U 0 * vx U * vy U - U 6 * U 7
  | 2 => U 0 * vy U ^ 2 + pPerp U - (U 7 ^ 2 - magSq U / 2)
  | 3 => U 0 * vy U * vz U - U 7 * U 8
  | 4 => U 4 * vy U
  | 5 => vy U * (cglEnergy U + pPerp U + magSq U / 2) - U 7 * vDotB U + ch * U 9 * U 7
  | 6 => vy U * U 6 - vx U * U 7
  | 7 => ch * U 9
  | 8 => vy U * U 8 - vz U * U 7
  | _ => ch * U 7

theorem fluxY_def (ch : ℝ) (U : Fin 10 → ℝ) :
    fluxY ch U = fun i ↦
      match i.1 with
      | 0 => U 0 * vy U
      | 1 => U 0 * vx U * vy U - U 6 * U 7
      | 2 => U 0 * vy U ^ 2 + pPerp U - (U 7 ^ 2 - magSq U / 2)
      | 3 => U 0 * vy U * vz U - U 7 * U 8
      | 4 => U 4 * vy U
      | 5 => vy U * (cglEnergy U + pPerp U + magSq U / 2) - U 7 * vDotB U + ch * U 9 * U 7
      | 6 => vy U * U 6 - vx U * U 7
      | 7 => ch * U 9
      | 8 => vy U * U 8 - vz U * U 7
      | _ => ch * U 7 := by rfl

@[simp] theorem fluxY_zero (ch : ℝ) (U : Fin 10 → ℝ) : fluxY ch U 0 = U 0 * vy U := by rfl
@[simp] theorem fluxY_one (ch : ℝ) (U : Fin 10 → ℝ) :
    fluxY ch U 1 = U 0 * vx U * vy U - U 6 * U 7 := by rfl
@[simp] theorem fluxY_two (ch : ℝ) (U : Fin 10 → ℝ) :
    fluxY ch U 2 = U 0 * vy U ^ 2 + pPerp U - (U 7 ^ 2 - magSq U / 2) := by rfl
@[simp] theorem fluxY_three (ch : ℝ) (U : Fin 10 → ℝ) :
    fluxY ch U 3 = U 0 * vy U * vz U - U 7 * U 8 := by rfl
@[simp] theorem fluxY_four (ch : ℝ) (U : Fin 10 → ℝ) : fluxY ch U 4 = U 4 * vy U := by rfl
@[simp] theorem fluxY_five (ch : ℝ) (U : Fin 10 → ℝ) :
    fluxY ch U 5 =
      vy U * (cglEnergy U + pPerp U + magSq U / 2) - U 7 * vDotB U + ch * U 9 * U 7 := by rfl
@[simp] theorem fluxY_six (ch : ℝ) (U : Fin 10 → ℝ) :
    fluxY ch U 6 = vy U * U 6 - vx U * U 7 := by rfl
@[simp] theorem fluxY_seven (ch : ℝ) (U : Fin 10 → ℝ) : fluxY ch U 7 = ch * U 9 := by rfl
@[simp] theorem fluxY_eight (ch : ℝ) (U : Fin 10 → ℝ) :
    fluxY ch U 8 = vy U * U 8 - vz U * U 7 := by rfl
@[simp] theorem fluxY_nine (ch : ℝ) (U : Fin 10 → ℝ) : fluxY ch U 9 = ch * U 7 := by rfl

/-- Pure GLM conservative flux $\mathbf{f}_{glm,x}$ (`cas-sc-main.tex:304-311`). -/
def fluxGlmX (ch : ℝ) (U : Fin 10 → ℝ) : Fin 10 → ℝ := fun i ↦
  match i.1 with | 5 => ch * U 9 * U 6 | 6 => ch * U 9 | 9 => ch * U 6 | _ => 0

@[simp] theorem fluxGlmX_apply (ch : ℝ) (U : Fin 10 → ℝ) (i : Fin 10) :
    fluxGlmX ch U i =
      match i.1 with | 5 => ch * U 9 * U 6 | 6 => ch * U 9 | 9 => ch * U 6 | _ => 0 := by rfl

/-- Pure GLM conservative flux $\mathbf{f}_{glm,y}$ (`cas-sc-main.tex:304-311`). -/
def fluxGlmY (ch : ℝ) (U : Fin 10 → ℝ) : Fin 10 → ℝ := fun i ↦
  match i.1 with | 5 => ch * U 9 * U 7 | 7 => ch * U 9 | 9 => ch * U 7 | _ => 0

@[simp] theorem fluxGlmY_apply (ch : ℝ) (U : Fin 10 → ℝ) (i : Fin 10) :
    fluxGlmY ch U i =
      match i.1 with | 5 => ch * U 9 * U 7 | 7 => ch * U 9 | 9 => ch * U 7 | _ => 0 := by rfl

/-- Pressure-anisotropy flux contribution $\Delta P\, b_x (\mathbf{b}, \mathbf{v}\cdot\mathbf{b})$
separating $\mathbf{f}_{cgl,x}$ from $\mathbf{f}_{C,x}$. -/
noncomputable def deltaPFluxX (U : Fin 10 → ℝ) : Fin 10 → ℝ := fun i ↦
  match i.1 with
  | 1 => deltaP U * unitBX U ^ 2
  | 2 => deltaP U * unitBX U * unitBY U
  | 3 => deltaP U * unitBX U * unitBZ U
  | 5 => deltaP U * unitBX U * vDotUnitB U
  | _ => 0

@[simp] theorem deltaPFluxX_apply (U : Fin 10 → ℝ) (i : Fin 10) :
    deltaPFluxX U i =
      match i.1 with
      | 1 => deltaP U * unitBX U ^ 2
      | 2 => deltaP U * unitBX U * unitBY U
      | 3 => deltaP U * unitBX U * unitBZ U
      | 5 => deltaP U * unitBX U * vDotUnitB U
      | _ => 0 := by rfl

/-- Pressure-anisotropy flux contribution $\Delta P\, b_y (\mathbf{b}, \mathbf{v}\cdot\mathbf{b})$
separating $\mathbf{f}_{cgl,y}$ from $\mathbf{f}_{C,y}$. -/
noncomputable def deltaPFluxY (U : Fin 10 → ℝ) : Fin 10 → ℝ := fun i ↦
  match i.1 with
  | 1 => deltaP U * unitBX U * unitBY U
  | 2 => deltaP U * unitBY U ^ 2
  | 3 => deltaP U * unitBY U * unitBZ U
  | 5 => deltaP U * unitBY U * vDotUnitB U
  | _ => 0

@[simp] theorem deltaPFluxY_apply (U : Fin 10 → ℝ) (i : Fin 10) :
    deltaPFluxY U i =
      match i.1 with
      | 1 => deltaP U * unitBX U * unitBY U
      | 2 => deltaP U * unitBY U ^ 2
      | 3 => deltaP U * unitBY U * unitBZ U
      | 5 => deltaP U * unitBY U * vDotUnitB U
      | _ => 0 := by rfl

/-- Full CGL $x$-flux $\mathbf{f}_{cgl,x} = \mathbf{f}_x|_{c_h=0} + \Delta P$ anisotropy flux. -/
noncomputable def fluxCglX (U : Fin 10 → ℝ) : Fin 10 → ℝ := fluxX 0 U + deltaPFluxX U

@[simp] theorem fluxCglX_apply (U : Fin 10 → ℝ) (i : Fin 10) :
    fluxCglX U i = fluxX 0 U i + deltaPFluxX U i := by rfl

/-- Full CGL $y$-flux $\mathbf{f}_{cgl,y} = \mathbf{f}_y|_{c_h=0} + \Delta P$ anisotropy flux. -/
noncomputable def fluxCglY (U : Fin 10 → ℝ) : Fin 10 → ℝ := fluxY 0 U + deltaPFluxY U

@[simp] theorem fluxCglY_apply (U : Fin 10 → ℝ) (i : Fin 10) :
    fluxCglY U i = fluxY 0 U i + deltaPFluxY U i := by rfl

/-- Godunov homogeneous degree-1 functional
$\Phi(\mathbf{U}) = 2\rho(\mathbf{v}\cdot\mathbf{B}) / p_\perp$ from Eq. `\eqref{eq:Phi}`
(`cas-sc-main.tex:505`). -/
noncomputable def phiGodunov (U : Fin 10 → ℝ) : ℝ := 2 * U 0 * vDotB U / pPerp U

@[simp] theorem phiGodunov_apply (U : Fin 10 → ℝ) :
    phiGodunov U = 2 * U 0 * vDotB U / pPerp U := by rfl

/-- Godunov functional expressed directly on entropy variables:
$\Phi(\mathbf{V}) = -(V_1 V_6 + V_2 V_7 + V_3 V_8) / V_5$ (`cas-sc-main.tex:508`). -/
noncomputable def phiGodunovOfV (V : Fin 10 → ℝ) : ℝ :=
  -(V 1 * V 6 + V 2 * V 7 + V 3 * V 8) / V 5

@[simp] theorem phiGodunovOfV_apply (V : Fin 10 → ℝ) :
    phiGodunovOfV V = -(V 1 * V 6 + V 2 * V 7 + V 3 * V 8) / V 5 := by rfl

/-- Gradient vector $\Phi'(\mathbf{V})^\top = (0, \mathbf{B}, 0, \mathbf{B}\cdot\mathbf{v},
\mathbf{v}, 0)^\top$ evaluated at conservative state $\mathbf{U}$ (`cas-sc-main.tex:511`). -/
noncomputable def phiDerivAt (U : Fin 10 → ℝ) : Fin 10 → ℝ := fun i ↦
  match i.1 with
  | 1 => U 6 | 2 => U 7 | 3 => U 8
  | 5 => vDotB U
  | 6 => vx U | 7 => vy U | 8 => vz U
  | _ => 0

@[simp] theorem phiDerivAt_apply (U : Fin 10 → ℝ) (i : Fin 10) :
    phiDerivAt U i =
      match i.1 with
      | 1 => U 6 | 2 => U 7 | 3 => U 8
      | 5 => vDotB U
      | 6 => vx U | 7 => vy U | 8 => vz U
      | _ => 0 := by rfl

/-- Entropy potential $\mathcal{F}_x = 2\rho v_x + \beta_\perp v_x |\mathbf{B}|^2 +
2 c_h \beta_\perp \Psi B_x$ (`cas-sc-main.tex:520`). -/
noncomputable def potentialX (ch : ℝ) (U : Fin 10 → ℝ) : ℝ :=
  2 * U 0 * vx U + betaPerp U * vx U * magSq U + 2 * ch * betaPerp U * U 9 * U 6

@[simp] theorem potentialX_apply (ch : ℝ) (U : Fin 10 → ℝ) :
    potentialX ch U =
      2 * U 0 * vx U + betaPerp U * vx U * magSq U + 2 * ch * betaPerp U * U 9 * U 6 := by rfl

/-- Entropy potential $\mathcal{F}_y = 2\rho v_y + \beta_\perp v_y |\mathbf{B}|^2 +
2 c_h \beta_\perp \Psi B_y$ (`cas-sc-main.tex:521`). -/
noncomputable def potentialY (ch : ℝ) (U : Fin 10 → ℝ) : ℝ :=
  2 * U 0 * vy U + betaPerp U * vy U * magSq U + 2 * ch * betaPerp U * U 9 * U 7

@[simp] theorem potentialY_apply (ch : ℝ) (U : Fin 10 → ℝ) :
    potentialY ch U =
      2 * U 0 * vy U + betaPerp U * vy U * magSq U + 2 * ch * betaPerp U * U 9 * U 7 := by rfl

end EntropyAndFluxes

section NonConservativeTerms

/-- GLM non-conservative coupling vector
$\Upsilon_x = (0, \mathbf{0}, 0, \Psi v_x, \mathbf{0}, v_x)^\top$ (`cas-sc-main.tex:469`). -/
noncomputable def upsilonX (U : Fin 10 → ℝ) : Fin 10 → ℝ := fun i ↦
  match i.1 with | 5 => U 9 * vx U | 9 => vx U | _ => 0

@[simp] theorem upsilonX_apply (U : Fin 10 → ℝ) (i : Fin 10) :
    upsilonX U i = match i.1 with | 5 => U 9 * vx U | 9 => vx U | _ => 0 := by rfl

/-- GLM non-conservative coupling vector
$\Upsilon_y = (0, \mathbf{0}, 0, \Psi v_y, \mathbf{0}, v_y)^\top$ (`cas-sc-main.tex:469`). -/
noncomputable def upsilonY (U : Fin 10 → ℝ) : Fin 10 → ℝ := fun i ↦
  match i.1 with | 5 => U 9 * vy U | 9 => vy U | _ => 0

@[simp] theorem upsilonY_apply (U : Fin 10 → ℝ) (i : Fin 10) :
    upsilonY U i = match i.1 with | 5 => U 9 * vy U | 9 => vy U | _ => 0 := by rfl

/-- Appendix B coefficient $\Gamma_i = \Delta P(1 - b_i^2)$ (`cas-sc-main.tex:1389`). -/
noncomputable def ncGamma (U : Fin 10 → ℝ) (bi : ℝ) : ℝ :=
  deltaP U * (1 - bi ^ 2)

@[simp] theorem ncGamma_apply (U : Fin 10 → ℝ) (bi : ℝ) :
    ncGamma U bi = deltaP U * (1 - bi ^ 2) := by rfl

/-- Appendix B entry $\Theta_1^x$ (`cas-sc-main.tex:1390`). -/
noncomputable def ncTheta1X (U : Fin 10 → ℝ) : ℝ :=
  let bx := unitBX U; let by_ := unitBY U; let bz := unitBZ U; let bn := magNorm U
  (vDotUnitB U + bx * vx U) * (ncGamma U bx / bn) -
    deltaP U * (bx ^ 2 * by_ * vy U / bn) - deltaP U * (bx ^ 2 * bz * vz U / bn)

@[simp] theorem ncTheta1X_apply (U : Fin 10 → ℝ) :
    ncTheta1X U =
      (vDotUnitB U + unitBX U * vx U) * (ncGamma U (unitBX U) / magNorm U) -
        deltaP U * (unitBX U ^ 2 * unitBY U * vy U / magNorm U) -
        deltaP U * (unitBX U ^ 2 * unitBZ U * vz U / magNorm U) := by rfl

/-- Appendix B entry $\Theta_2^x$ (`cas-sc-main.tex:1390`). -/
noncomputable def ncTheta2X (U : Fin 10 → ℝ) : ℝ :=
  let bx := unitBX U; let by_ := unitBY U; let bz := unitBZ U; let bn := magNorm U
  ncGamma U by_ * (bx * vy U / bn) - deltaP U * (bx * by_ * bz * vz U / bn) -
    (vDotUnitB U + bx * vx U) * (deltaP U * bx * by_ / bn)

@[simp] theorem ncTheta2X_apply (U : Fin 10 → ℝ) :
    ncTheta2X U =
      ncGamma U (unitBY U) * (unitBX U * vy U / magNorm U) -
        deltaP U * (unitBX U * unitBY U * unitBZ U * vz U / magNorm U) -
        (vDotUnitB U + unitBX U * vx U) * (deltaP U * unitBX U * unitBY U / magNorm U) := by rfl

/-- Appendix B entry $\Theta_3^x$ (`cas-sc-main.tex:1391`). -/
noncomputable def ncTheta3X (U : Fin 10 → ℝ) : ℝ :=
  let bx := unitBX U; let by_ := unitBY U; let bz := unitBZ U; let bn := magNorm U
  ncGamma U bz * (bx * vz U / bn) - deltaP U * (bx * by_ * bz * vy U / bn) -
    (vDotUnitB U + bx * vx U) * (deltaP U * bx * bz / bn)

@[simp] theorem ncTheta3X_apply (U : Fin 10 → ℝ) :
    ncTheta3X U =
      ncGamma U (unitBZ U) * (unitBX U * vz U / magNorm U) -
        deltaP U * (unitBX U * unitBY U * unitBZ U * vy U / magNorm U) -
        (vDotUnitB U + unitBX U * vx U) * (deltaP U * unitBX U * unitBZ U / magNorm U) := by rfl

/-- Appendix B entry $\Theta_1^y$ (`cas-sc-main.tex:1391`). -/
noncomputable def ncTheta1Y (U : Fin 10 → ℝ) : ℝ :=
  let bx := unitBX U; let by_ := unitBY U; let bz := unitBZ U; let bn := magNorm U
  ncGamma U bx * (by_ * vx U / bn) - deltaP U * (bx * by_ * bz * vz U / bn) -
    (vDotUnitB U + by_ * vy U) * (deltaP U * bx * by_ / bn)

@[simp] theorem ncTheta1Y_apply (U : Fin 10 → ℝ) :
    ncTheta1Y U =
      ncGamma U (unitBX U) * (unitBY U * vx U / magNorm U) -
        deltaP U * (unitBX U * unitBY U * unitBZ U * vz U / magNorm U) -
        (vDotUnitB U + unitBY U * vy U) * (deltaP U * unitBX U * unitBY U / magNorm U) := by rfl

/-- Appendix B entry $\Theta_2^y$ (`cas-sc-main.tex:1392`). -/
noncomputable def ncTheta2Y (U : Fin 10 → ℝ) : ℝ :=
  let bx := unitBX U; let by_ := unitBY U; let bz := unitBZ U; let bn := magNorm U
  (vDotUnitB U + by_ * vy U) * (ncGamma U by_ / bn) -
    deltaP U * (by_ ^ 2 * bx * vx U / bn) - deltaP U * (by_ ^ 2 * bz * vz U / bn)

@[simp] theorem ncTheta2Y_apply (U : Fin 10 → ℝ) :
    ncTheta2Y U =
      (vDotUnitB U + unitBY U * vy U) * (ncGamma U (unitBY U) / magNorm U) -
        deltaP U * (unitBY U ^ 2 * unitBX U * vx U / magNorm U) -
        deltaP U * (unitBY U ^ 2 * unitBZ U * vz U / magNorm U) := by rfl

/-- Appendix B entry $\Theta_3^y$ (`cas-sc-main.tex:1392`). -/
noncomputable def ncTheta3Y (U : Fin 10 → ℝ) : ℝ :=
  let bx := unitBX U; let by_ := unitBY U; let bz := unitBZ U; let bn := magNorm U
  ncGamma U bz * (by_ * vz U / bn) - deltaP U * (bx * by_ * bz * vx U / bn) -
    (vDotUnitB U + by_ * vy U) * (deltaP U * by_ * bz / bn)

@[simp] theorem ncTheta3Y_apply (U : Fin 10 → ℝ) :
    ncTheta3Y U =
      ncGamma U (unitBZ U) * (unitBY U * vz U / magNorm U) -
        deltaP U * (unitBX U * unitBY U * unitBZ U * vx U / magNorm U) -
        (vDotUnitB U + unitBY U * vy U) * (deltaP U * unitBY U * unitBZ U / magNorm U) := by rfl

/-- Non-conservative Jacobian matrix $\mathbf{C}_x(\mathbf{U})$ from Appendix B
(`cas-sc-main.tex:1362-1373`). -/
noncomputable def ncMatX (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j ↦
  let bx := unitBX U; let by_ := unitBY U; let bz := unitBZ U; let bn := magNorm U
  let dp := deltaP U; let vs := velSq U; let bv := vDotUnitB U
  let bdv := bx * vx U + by_ * vy U + bz * vz U
  match i.1, j.1 with
  | 1, 0 => -bx ^ 2 * vs / 2 | 1, 1 => bx ^ 2 * vx U | 1, 2 => bx ^ 2 * vy U
  | 1, 3 => bx ^ 2 * vz U | 1, 4 => 3 / 2 * bx ^ 2 | 1, 5 => -bx ^ 2
  | 1, 6 => bx ^ 2 * U 6 + 2 * ncGamma U bx * bx / bn
  | 1, 7 => bx ^ 2 * U 7 - 2 * dp * by_ * bx ^ 2 / bn
  | 1, 8 => bx ^ 2 * U 8 - 2 * dp * bz * bx ^ 2 / bn | 1, 9 => bx ^ 2 * U 9
  | 2, 0 => -bx * by_ * vs / 2 | 2, 1 => bx * by_ * vx U | 2, 2 => bx * by_ * vy U
  | 2, 3 => bx * by_ * vz U | 2, 4 => 3 / 2 * bx * by_ | 2, 5 => -bx * by_
  | 2, 6 => bx * by_ * U 6 + (ncGamma U bx * by_ - dp * by_ * bx ^ 2) / bn
  | 2, 7 => bx * by_ * U 7 + (ncGamma U by_ * bx - dp * bx * by_ ^ 2) / bn
  | 2, 8 => bx * by_ * U 8 - 2 * dp * bx * by_ * bz / bn | 2, 9 => bx * by_ * U 9
  | 3, 0 => -bx * bz * vs / 2 | 3, 1 => bx * bz * vx U | 3, 2 => bx * bz * vy U
  | 3, 3 => bx * bz * vz U | 3, 4 => 3 / 2 * bx * bz | 3, 5 => -bx * bz
  | 3, 6 => bx * bz * U 6 + (ncGamma U bx * bz - dp * bz * bx ^ 2) / bn
  | 3, 7 => bx * bz * U 7 - 2 * dp * bx * by_ * bz / bn
  | 3, 8 => bx * bz * U 8 + (ncGamma U bz * bx - dp * bx * bz ^ 2) / bn
  | 3, 9 => bx * bz * U 9
  | 4, 0 => -(2 * U 4 * bx / U 0) * bdv | 4, 1 => (2 * U 4 * bx / U 0) * bx
  | 4, 2 => (2 * U 4 * bx / U 0) * by_ | 4, 3 => (2 * U 4 * bx / U 0) * bz
  | 5, 0 => -bx * bv * vs / 2 - dp * bx * bv / U 0
  | 5, 1 => bx * bv * vx U + dp * bx ^ 2 / U 0
  | 5, 2 => bx * bv * vy U + dp * bx * by_ / U 0
  | 5, 3 => bx * bv * vz U + dp * bx * bz / U 0
  | 5, 4 => 3 / 2 * bx * bv | 5, 5 => -bx * bv
  | 5, 6 => bx * bv * U 6 + ncTheta1X U | 5, 7 => bx * bv * U 7 + ncTheta2X U
  | 5, 8 => bx * bv * U 8 + ncTheta3X U | 5, 9 => bx * bv * U 9
  | _, _ => 0

theorem ncMatX_def (U : Fin 10 → ℝ) :
    ncMatX U = Matrix.of fun i j ↦
      let bx := unitBX U; let by_ := unitBY U; let bz := unitBZ U; let bn := magNorm U
      let dp := deltaP U; let vs := velSq U; let bv := vDotUnitB U
      let bdv := bx * vx U + by_ * vy U + bz * vz U
      match i.1, j.1 with
      | 1, 0 => -bx ^ 2 * vs / 2 | 1, 1 => bx ^ 2 * vx U | 1, 2 => bx ^ 2 * vy U
      | 1, 3 => bx ^ 2 * vz U | 1, 4 => 3 / 2 * bx ^ 2 | 1, 5 => -bx ^ 2
      | 1, 6 => bx ^ 2 * U 6 + 2 * ncGamma U bx * bx / bn
      | 1, 7 => bx ^ 2 * U 7 - 2 * dp * by_ * bx ^ 2 / bn
      | 1, 8 => bx ^ 2 * U 8 - 2 * dp * bz * bx ^ 2 / bn | 1, 9 => bx ^ 2 * U 9
      | 2, 0 => -bx * by_ * vs / 2 | 2, 1 => bx * by_ * vx U | 2, 2 => bx * by_ * vy U
      | 2, 3 => bx * by_ * vz U | 2, 4 => 3 / 2 * bx * by_ | 2, 5 => -bx * by_
      | 2, 6 => bx * by_ * U 6 + (ncGamma U bx * by_ - dp * by_ * bx ^ 2) / bn
      | 2, 7 => bx * by_ * U 7 + (ncGamma U by_ * bx - dp * bx * by_ ^ 2) / bn
      | 2, 8 => bx * by_ * U 8 - 2 * dp * bx * by_ * bz / bn | 2, 9 => bx * by_ * U 9
      | 3, 0 => -bx * bz * vs / 2 | 3, 1 => bx * bz * vx U | 3, 2 => bx * bz * vy U
      | 3, 3 => bx * bz * vz U | 3, 4 => 3 / 2 * bx * bz | 3, 5 => -bx * bz
      | 3, 6 => bx * bz * U 6 + (ncGamma U bx * bz - dp * bz * bx ^ 2) / bn
      | 3, 7 => bx * bz * U 7 - 2 * dp * bx * by_ * bz / bn
      | 3, 8 => bx * bz * U 8 + (ncGamma U bz * bx - dp * bx * bz ^ 2) / bn
      | 3, 9 => bx * bz * U 9
      | 4, 0 => -(2 * U 4 * bx / U 0) * bdv | 4, 1 => (2 * U 4 * bx / U 0) * bx
      | 4, 2 => (2 * U 4 * bx / U 0) * by_ | 4, 3 => (2 * U 4 * bx / U 0) * bz
      | 5, 0 => -bx * bv * vs / 2 - dp * bx * bv / U 0
      | 5, 1 => bx * bv * vx U + dp * bx ^ 2 / U 0
      | 5, 2 => bx * bv * vy U + dp * bx * by_ / U 0
      | 5, 3 => bx * bv * vz U + dp * bx * bz / U 0
      | 5, 4 => 3 / 2 * bx * bv | 5, 5 => -bx * bv
      | 5, 6 => bx * bv * U 6 + ncTheta1X U | 5, 7 => bx * bv * U 7 + ncTheta2X U
      | 5, 8 => bx * bv * U 8 + ncTheta3X U | 5, 9 => bx * bv * U 9
      | _, _ => 0 := by rfl

/-- Non-conservative Jacobian matrix $\mathbf{C}_y(\mathbf{U})$ from Appendix B
(`cas-sc-main.tex:1374-1385`, with the omitted 10th zero row restored). -/
noncomputable def ncMatY (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j ↦
  let bx := unitBX U; let by_ := unitBY U; let bz := unitBZ U; let bn := magNorm U
  let dp := deltaP U; let vs := velSq U; let bv := vDotUnitB U
  let bdv := bx * vx U + by_ * vy U + bz * vz U
  match i.1, j.1 with
  | 1, 0 => -bx * by_ * vs / 2 | 1, 1 => bx * by_ * vx U | 1, 2 => bx * by_ * vy U
  | 1, 3 => bx * by_ * vz U | 1, 4 => 3 / 2 * bx * by_ | 1, 5 => -bx * by_
  | 1, 6 => bx * by_ * U 6 + (ncGamma U bx * by_ - dp * by_ * bx ^ 2) / bn
  | 1, 7 => bx * by_ * U 7 + (ncGamma U by_ * bx - dp * bx * by_ ^ 2) / bn
  | 1, 8 => bx * by_ * U 8 - 2 * dp * bx * by_ * bz / bn | 1, 9 => bx * by_ * U 9
  | 2, 0 => -by_ ^ 2 * vs / 2 | 2, 1 => by_ ^ 2 * vx U | 2, 2 => by_ ^ 2 * vy U
  | 2, 3 => by_ ^ 2 * vz U | 2, 4 => 3 / 2 * by_ ^ 2 | 2, 5 => -by_ ^ 2
  | 2, 6 => by_ ^ 2 * U 6 - 2 * dp * bx * by_ ^ 2 / bn
  | 2, 7 => by_ ^ 2 * U 7 + 2 * ncGamma U by_ * by_ / bn
  | 2, 8 => by_ ^ 2 * U 8 - 2 * dp * bz * by_ ^ 2 / bn | 2, 9 => by_ ^ 2 * U 9
  | 3, 0 => -by_ * bz * vs / 2 | 3, 1 => by_ * bz * vx U | 3, 2 => by_ * bz * vy U
  | 3, 3 => by_ * bz * vz U | 3, 4 => 3 / 2 * by_ * bz | 3, 5 => -by_ * bz
  | 3, 6 => by_ * bz * U 6 - 2 * dp * bx * by_ * bz / bn
  | 3, 7 => by_ * bz * U 7 + (ncGamma U by_ * bz - dp * bz * by_ ^ 2) / bn
  | 3, 8 => by_ * bz * U 8 + (ncGamma U bz * by_ - dp * by_ * bz ^ 2) / bn
  | 3, 9 => by_ * bz * U 9
  | 4, 0 => -(2 * U 4 * by_ / U 0) * bdv | 4, 1 => (2 * U 4 * by_ / U 0) * bx
  | 4, 2 => (2 * U 4 * by_ / U 0) * by_ | 4, 3 => (2 * U 4 * by_ / U 0) * bz
  | 5, 0 => -by_ * bv * vs / 2 - dp * by_ * bv / U 0
  | 5, 1 => by_ * bv * vx U + dp * bx * by_ / U 0
  | 5, 2 => by_ * bv * vy U + dp * by_ ^ 2 / U 0
  | 5, 3 => by_ * bv * vz U + dp * by_ * bz / U 0
  | 5, 4 => 3 / 2 * by_ * bv | 5, 5 => -by_ * bv
  | 5, 6 => by_ * bv * U 6 + ncTheta1Y U | 5, 7 => by_ * bv * U 7 + ncTheta2Y U
  | 5, 8 => by_ * bv * U 8 + ncTheta3Y U | 5, 9 => by_ * bv * U 9
  | _, _ => 0

theorem ncMatY_def (U : Fin 10 → ℝ) :
    ncMatY U = Matrix.of fun i j ↦
      let bx := unitBX U; let by_ := unitBY U; let bz := unitBZ U; let bn := magNorm U
      let dp := deltaP U; let vs := velSq U; let bv := vDotUnitB U
      let bdv := bx * vx U + by_ * vy U + bz * vz U
      match i.1, j.1 with
      | 1, 0 => -bx * by_ * vs / 2 | 1, 1 => bx * by_ * vx U | 1, 2 => bx * by_ * vy U
      | 1, 3 => bx * by_ * vz U | 1, 4 => 3 / 2 * bx * by_ | 1, 5 => -bx * by_
      | 1, 6 => bx * by_ * U 6 + (ncGamma U bx * by_ - dp * by_ * bx ^ 2) / bn
      | 1, 7 => bx * by_ * U 7 + (ncGamma U by_ * bx - dp * bx * by_ ^ 2) / bn
      | 1, 8 => bx * by_ * U 8 - 2 * dp * bx * by_ * bz / bn | 1, 9 => bx * by_ * U 9
      | 2, 0 => -by_ ^ 2 * vs / 2 | 2, 1 => by_ ^ 2 * vx U | 2, 2 => by_ ^ 2 * vy U
      | 2, 3 => by_ ^ 2 * vz U | 2, 4 => 3 / 2 * by_ ^ 2 | 2, 5 => -by_ ^ 2
      | 2, 6 => by_ ^ 2 * U 6 - 2 * dp * bx * by_ ^ 2 / bn
      | 2, 7 => by_ ^ 2 * U 7 + 2 * ncGamma U by_ * by_ / bn
      | 2, 8 => by_ ^ 2 * U 8 - 2 * dp * bz * by_ ^ 2 / bn | 2, 9 => by_ ^ 2 * U 9
      | 3, 0 => -by_ * bz * vs / 2 | 3, 1 => by_ * bz * vx U | 3, 2 => by_ * bz * vy U
      | 3, 3 => by_ * bz * vz U | 3, 4 => 3 / 2 * by_ * bz | 3, 5 => -by_ * bz
      | 3, 6 => by_ * bz * U 6 - 2 * dp * bx * by_ * bz / bn
      | 3, 7 => by_ * bz * U 7 + (ncGamma U by_ * bz - dp * bz * by_ ^ 2) / bn
      | 3, 8 => by_ * bz * U 8 + (ncGamma U bz * by_ - dp * by_ * bz ^ 2) / bn
      | 3, 9 => by_ * bz * U 9
      | 4, 0 => -(2 * U 4 * by_ / U 0) * bdv | 4, 1 => (2 * U 4 * by_ / U 0) * bx
      | 4, 2 => (2 * U 4 * by_ / U 0) * by_ | 4, 3 => (2 * U 4 * by_ / U 0) * bz
      | 5, 0 => -by_ * bv * vs / 2 - dp * by_ * bv / U 0
      | 5, 1 => by_ * bv * vx U + dp * bx * by_ / U 0
      | 5, 2 => by_ * bv * vy U + dp * by_ ^ 2 / U 0
      | 5, 3 => by_ * bv * vz U + dp * by_ * bz / U 0
      | 5, 4 => 3 / 2 * by_ * bv | 5, 5 => -by_ * bv
      | 5, 6 => by_ * bv * U 6 + ncTheta1Y U | 5, 7 => by_ * bv * U 7 + ncTheta2Y U
      | 5, 8 => by_ * bv * U 8 + ncTheta3Y U | 5, 9 => by_ * bv * U 9
      | _, _ => 0 := by rfl

end NonConservativeTerms

section WaveSpeedsAndEigenvalues

/-- Perpendicular sound speed squared $a^2 = 2 p_\perp / \rho$ (`cas-sc-main.tex:569`). -/
noncomputable def perpSoundSq (U : Fin 10 → ℝ) : ℝ := 2 * pPerp U / U 0

@[simp] theorem perpSoundSq_apply (U : Fin 10 → ℝ) : perpSoundSq U = 2 * pPerp U / U 0 := by rfl

/-- Total Alfvén speed squared $v_a^2 = |\mathbf{B}|^2 / \rho$ (`cas-sc-main.tex:569`). -/
noncomputable def totalAlfvenSq (U : Fin 10 → ℝ) : ℝ := magSq U / U 0

@[simp] theorem totalAlfvenSq_apply (U : Fin 10 → ℝ) : totalAlfvenSq U = magSq U / U 0 := by rfl

/-- Directional Alfvén speed squared $v_{ad}^2 = B_d^2 / \rho$ for magnetic component `Bd`. -/
noncomputable def dirAlfvenSq (U : Fin 10 → ℝ) (Bd : ℝ) : ℝ := Bd ^ 2 / U 0

@[simp] theorem dirAlfvenSq_apply (U : Fin 10 → ℝ) (Bd : ℝ) :
    dirAlfvenSq U Bd = Bd ^ 2 / U 0 := by rfl

/-- Fast wave speed squared of the symmetrized Godunov+GLM system `\eqref{eq:eigenval_x}`
(`cas-sc-main.tex:570`). -/
noncomputable def symFastSq (U : Fin 10 → ℝ) (Bd : ℝ) : ℝ :=
  let s := totalAlfvenSq U + perpSoundSq U
  (1 / 2 : ℝ) * (s + Real.sqrt (s ^ 2 - 4 * dirAlfvenSq U Bd * perpSoundSq U))

@[simp] theorem symFastSq_apply (U : Fin 10 → ℝ) (Bd : ℝ) :
    symFastSq U Bd =
      let s := totalAlfvenSq U + perpSoundSq U
      (1 / 2 : ℝ) * (s + Real.sqrt (s ^ 2 - 4 * dirAlfvenSq U Bd * perpSoundSq U)) := by rfl

/-- Slow wave speed squared of the symmetrized Godunov+GLM system `\eqref{eq:eigenval_x}`
(`cas-sc-main.tex:570`). -/
noncomputable def symSlowSq (U : Fin 10 → ℝ) (Bd : ℝ) : ℝ :=
  let s := totalAlfvenSq U + perpSoundSq U
  (1 / 2 : ℝ) * (s - Real.sqrt (s ^ 2 - 4 * dirAlfvenSq U Bd * perpSoundSq U))

@[simp] theorem symSlowSq_apply (U : Fin 10 → ℝ) (Bd : ℝ) :
    symSlowSq U Bd =
      let s := totalAlfvenSq U + perpSoundSq U
      (1 / 2 : ℝ) * (s - Real.sqrt (s ^ 2 - 4 * dirAlfvenSq U Bd * perpSoundSq U)) := by rfl

/-- Kato trace factor $T = |\mathbf{B}|^2 + 2 p_\perp + u(2 p_\parallel - p_\perp)$
(`cas-sc-main.tex:1306`). -/
def katoTrace (bsq pParVal pPerpVal u : ℝ) : ℝ :=
  bsq + 2 * pPerpVal + u * (2 * pParVal - pPerpVal)

@[simp] theorem katoTrace_apply (bsq pParVal pPerpVal u : ℝ) :
    katoTrace bsq pParVal pPerpVal u = bsq + 2 * pPerpVal + u * (2 * pParVal - pPerpVal) := by rfl

/-- Kato discriminant shift $D_4 = 4(p_\perp^2 u(1-u) - 3 p_\parallel p_\perp u(2-u) +
3 p_\parallel^2 u^2 - 3 u |\mathbf{B}|^2 p_\parallel)$ (`cas-sc-main.tex:1306`). -/
def katoDiscShift (bsq pParVal pPerpVal u : ℝ) : ℝ :=
  4 * (pPerpVal ^ 2 * u * (1 - u) - 3 * pParVal * pPerpVal * u * (2 - u) +
    3 * pParVal ^ 2 * u ^ 2 - 3 * u * bsq * pParVal)

@[simp] theorem katoDiscShift_apply (bsq pParVal pPerpVal u : ℝ) :
    katoDiscShift bsq pParVal pPerpVal u =
      4 * (pPerpVal ^ 2 * u * (1 - u) - 3 * pParVal * pPerpVal * u * (2 - u) +
        3 * pParVal ^ 2 * u ^ 2 - 3 * u * bsq * pParVal) := by rfl

/-- Kato CGL Alfvén wave speed squared $c_a^2 = (B_d^2 - (p_\parallel - p_\perp) b_d^2) / \rho$
(`cas-sc-main.tex:1305`). -/
noncomputable def katoAlfvenSq (rhoVal bsq pParVal pPerpVal u : ℝ) : ℝ :=
  u * (bsq + pPerpVal - pParVal) / rhoVal

@[simp] theorem katoAlfvenSq_apply (rhoVal bsq pParVal pPerpVal u : ℝ) :
    katoAlfvenSq rhoVal bsq pParVal pPerpVal u = u * (bsq + pPerpVal - pParVal) / rhoVal := by rfl

/-- Kato CGL fast wave speed squared $c_f^2$ (`cas-sc-main.tex:1306`). -/
noncomputable def katoFastSq (rhoVal bsq pParVal pPerpVal u : ℝ) : ℝ :=
  let t := katoTrace bsq pParVal pPerpVal u
  let d4 := katoDiscShift bsq pParVal pPerpVal u
  (t + Real.sqrt (t ^ 2 + d4)) / (2 * rhoVal)

@[simp] theorem katoFastSq_apply (rhoVal bsq pParVal pPerpVal u : ℝ) :
    katoFastSq rhoVal bsq pParVal pPerpVal u =
      (katoTrace bsq pParVal pPerpVal u +
        Real.sqrt (katoTrace bsq pParVal pPerpVal u ^ 2 +
          katoDiscShift bsq pParVal pPerpVal u)) / (2 * rhoVal) := by rfl

/-- Kato CGL slow wave speed squared $c_s^2$ (`cas-sc-main.tex:1307`). -/
noncomputable def katoSlowSq (rhoVal bsq pParVal pPerpVal u : ℝ) : ℝ :=
  let t := katoTrace bsq pParVal pPerpVal u
  let d4 := katoDiscShift bsq pParVal pPerpVal u
  (t - Real.sqrt (t ^ 2 + d4)) / (2 * rhoVal)

@[simp] theorem katoSlowSq_apply (rhoVal bsq pParVal pPerpVal u : ℝ) :
    katoSlowSq rhoVal bsq pParVal pPerpVal u =
      (katoTrace bsq pParVal pPerpVal u -
        Real.sqrt (katoTrace bsq pParVal pPerpVal u ^ 2 +
          katoDiscShift bsq pParVal pPerpVal u)) / (2 * rhoVal) := by rfl

/-- Symmetrized system eigenvalues $K_x$ (`cas-sc-main.tex:565`) ordered to match
$R_{\mathbf{w}}^x$ columns in Appendix C:
`(v_x-c_f, v_x-c_s, v_x-c_h, v_x-v_{ax}, v_x, v_x, v_x+v_{ax}, v_x+c_h, v_x+c_s, v_x+c_f)`. -/
noncomputable def symEigX (ch : ℝ) (U : Fin 10 → ℝ) : Fin 10 → ℝ := fun k ↦
  let v := vx U
  let vax := Real.sqrt (dirAlfvenSq U (U 6))
  let cf := Real.sqrt (symFastSq U (U 6))
  let cs := Real.sqrt (symSlowSq U (U 6))
  match k.1 with
  | 0 => v - cf | 1 => v - cs | 2 => v - ch | 3 => v - vax
  | 4 => v | 5 => v
  | 6 => v + vax | 7 => v + ch | 8 => v + cs | _ => v + cf

@[simp] theorem symEigX_apply (ch : ℝ) (U : Fin 10 → ℝ) (k : Fin 10) :
    symEigX ch U k =
      let v := vx U
      let vax := Real.sqrt (dirAlfvenSq U (U 6))
      let cf := Real.sqrt (symFastSq U (U 6))
      let cs := Real.sqrt (symSlowSq U (U 6))
      match k.1 with
      | 0 => v - cf | 1 => v - cs | 2 => v - ch | 3 => v - vax
      | 4 => v | 5 => v
      | 6 => v + vax | 7 => v + ch | 8 => v + cs | _ => v + cf := by rfl

/-- Symmetrized system eigenvalues $K_y$ (`cas-sc-main.tex:575`) ordered to match
$R_{\mathbf{w}}^y$ columns in Appendix C. -/
noncomputable def symEigY (ch : ℝ) (U : Fin 10 → ℝ) : Fin 10 → ℝ := fun k ↦
  let v := vy U
  let vay := Real.sqrt (dirAlfvenSq U (U 7))
  let cf := Real.sqrt (symFastSq U (U 7))
  let cs := Real.sqrt (symSlowSq U (U 7))
  match k.1 with
  | 0 => v - cf | 1 => v - cs | 2 => v - ch | 3 => v - vay
  | 4 => v | 5 => v
  | 6 => v + vay | 7 => v + ch | 8 => v + cs | _ => v + cf

@[simp] theorem symEigY_apply (ch : ℝ) (U : Fin 10 → ℝ) (k : Fin 10) :
    symEigY ch U k =
      let v := vy U
      let vay := Real.sqrt (dirAlfvenSq U (U 7))
      let cf := Real.sqrt (symFastSq U (U 7))
      let cs := Real.sqrt (symSlowSq U (U 7))
      match k.1 with
      | 0 => v - cf | 1 => v - cs | 2 => v - ch | 3 => v - vay
      | 4 => v | 5 => v
      | 6 => v + vay | 7 => v + ch | 8 => v + cs | _ => v + cf := by rfl

/-- Full GLM-CGL eigenvalues $\tilde{\Lambda}_d$ (`cas-sc-main.tex:1300,1326`) with GLM speeds
$\frac{1}{2}(v_d \pm \sqrt{4c_h^2 + v_d^2})$ and Kato wave speeds $c_a, c_f, c_s$. -/
noncomputable def glmCglEigTilde (vd ch rhoVal bsq pParVal pPerpVal u : ℝ) : Fin 10 → ℝ :=
  fun k ↦
  let ca := Real.sqrt (katoAlfvenSq rhoVal bsq pParVal pPerpVal u)
  let cf := Real.sqrt (katoFastSq rhoVal bsq pParVal pPerpVal u)
  let cs := Real.sqrt (katoSlowSq rhoVal bsq pParVal pPerpVal u)
  let gdisc := Real.sqrt (4 * ch ^ 2 + vd ^ 2)
  match k.1 with
  | 0 => vd - cf | 1 => vd - cs | 2 => (vd - gdisc) / 2 | 3 => vd - ca
  | 4 => vd | 5 => vd
  | 6 => vd + ca | 7 => (vd + gdisc) / 2 | 8 => vd + cs | _ => vd + cf

@[simp] theorem glmCglEigTilde_apply (vd ch rhoVal bsq pParVal pPerpVal u : ℝ) (k : Fin 10) :
    glmCglEigTilde vd ch rhoVal bsq pParVal pPerpVal u k =
      let ca := Real.sqrt (katoAlfvenSq rhoVal bsq pParVal pPerpVal u)
      let cf := Real.sqrt (katoFastSq rhoVal bsq pParVal pPerpVal u)
      let cs := Real.sqrt (katoSlowSq rhoVal bsq pParVal pPerpVal u)
      let gdisc := Real.sqrt (4 * ch ^ 2 + vd ^ 2)
      match k.1 with
      | 0 => vd - cf | 1 => vd - cs | 2 => (vd - gdisc) / 2 | 3 => vd - ca
      | 4 => vd | 5 => vd
      | 6 => vd + ca | 7 => (vd + gdisc) / 2 | 8 => vd + cs | _ => vd + cf := by rfl

/-- Reformulated GLM-CGL eigenvalues $\Lambda_d$ (`cas-sc-main.tex:1337,1348`) with linear
GLM speeds $v_d \pm c_h$ and Kato wave speeds $c_a, c_f, c_s$. -/
noncomputable def glmCglEig (vd ch rhoVal bsq pParVal pPerpVal u : ℝ) : Fin 10 → ℝ := fun k ↦
  let ca := Real.sqrt (katoAlfvenSq rhoVal bsq pParVal pPerpVal u)
  let cf := Real.sqrt (katoFastSq rhoVal bsq pParVal pPerpVal u)
  let cs := Real.sqrt (katoSlowSq rhoVal bsq pParVal pPerpVal u)
  match k.1 with
  | 0 => vd - cf | 1 => vd - cs | 2 => vd - ch | 3 => vd - ca
  | 4 => vd | 5 => vd
  | 6 => vd + ca | 7 => vd + ch | 8 => vd + cs | _ => vd + cf

@[simp] theorem glmCglEig_apply (vd ch rhoVal bsq pParVal pPerpVal u : ℝ) (k : Fin 10) :
    glmCglEig vd ch rhoVal bsq pParVal pPerpVal u k =
      let ca := Real.sqrt (katoAlfvenSq rhoVal bsq pParVal pPerpVal u)
      let cf := Real.sqrt (katoFastSq rhoVal bsq pParVal pPerpVal u)
      let cs := Real.sqrt (katoSlowSq rhoVal bsq pParVal pPerpVal u)
      match k.1 with
      | 0 => vd - cf | 1 => vd - cs | 2 => vd - ch | 3 => vd - ca
      | 4 => vd | 5 => vd
      | 6 => vd + ca | 7 => vd + ch | 8 => vd + cs | _ => vd + cf := by rfl

end WaveSpeedsAndEigenvalues

end Papers.arxiv_2602_20757
