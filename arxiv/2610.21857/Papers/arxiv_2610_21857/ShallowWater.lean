module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Öffner, Michael Redle, Davide
   Torlo, "High-order positivity-preserving well-balanced schemes: combining flux globalization
   with modified Patankar deferred correction methods", arXiv:2610.21857,
   https://arxiv.org/abs/2610.21857. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_21857.FluxGlobalization
public import Papers.arxiv_2610_21857.WenoZ

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# 1-D Saint-Venant Shallow Water System and Semi-Discrete Well-Balancedness

Formalization of Section 1 eq. `(1.2)`, Section 2.3 (`\label{sec2.3}`, eqs. `(2.18)`–`(2.23)`),
the dry-state adjustments of Section 4 (`\label{sec4}`, lines 1067–1110), and the semi-discrete
well-balancedness theorem for the fifth-order A-WENO PCCU scheme applied to the 1-D shallow water
equations in Öffner, Redle, and Torlo (`arXiv:2610.21857`), under standard Lean axioms.

## Source correspondence
- `PatankarWB.tex`, Section 1 (`\label{sec1}`, eq. `(1.2)`,
  lines 229–241), Section 2.3 (`\label{sec2.3}`, eqs. `(2.18)`–`(2.23)`, lines 580–686), and
  Section 4 (`\label{sec4}`, lines 1067–1110).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2610_21857

open Polynomial
open scoped BigOperators

section ShallowWaterSystem

/-- Physical flux `F(U) = (q, q^2 / h + (1/2) g h^2, 0)^T` on `U = (h, q, Z)^T` (`e:sw_vec`). -/
noncomputable def swFlux (g : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![U 1, U 1 ^ 2 / U 0 + (1 / 2) * g * U 0 ^ 2, 0]

/-- Nonconservative bathymetry matrix `B(U)` (`e:sw_vec`, eq. `(1.2)`). -/
def swNonconsMatrix (g : ℝ) (U : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0;
     0, 0, -g * U 0;
     0, 0, 0]

/-- Equilibrium factorization matrix `M(U)` (`e:MU_E`, eq. `(2.18)`). -/
noncomputable def swEqMatrix (U : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     U 1 / U 0, U 0, 0;
     0, 0, 1]

/-- Specific total energy `E = q^2 / (2 h^2) + g (h + Z)` (`e:MU_E`, `e:Ej`). -/
noncomputable def swEnergy (g h q Z : ℝ) : ℝ :=
  q ^ 2 / (2 * h ^ 2) + g * (h + Z)

/-- Equilibrium variable vector `E(U) = (q, E, 0)^T` (`e:MU_E`, eq. `(2.18)`). -/
noncomputable def swEqVars (g : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![U 1, swEnergy g (U 0) (U 1) (U 2), 0]

theorem swFlux_def (g : ℝ) (U : Fin 3 → ℝ) :
    swFlux g U = ![U 1, U 1 ^ 2 / U 0 + (1 / 2) * g * U 0 ^ 2, 0] := by
  unfold swFlux; rfl

@[simp] theorem swFlux_zero (g : ℝ) (U : Fin 3 → ℝ) : swFlux g U 0 = U 1 := by unfold swFlux; rfl

@[simp] theorem swFlux_one (g : ℝ) (U : Fin 3 → ℝ) :
    swFlux g U 1 = U 1 ^ 2 / U 0 + (1 / 2) * g * U 0 ^ 2 := by unfold swFlux; rfl

@[simp] theorem swFlux_two (g : ℝ) (U : Fin 3 → ℝ) : swFlux g U 2 = 0 := by unfold swFlux; rfl

theorem swNonconsMatrix_def (g : ℝ) (U : Fin 3 → ℝ) :
    swNonconsMatrix g U = !![0, 0, 0; 0, 0, -g * U 0; 0, 0, 0] := by
  unfold swNonconsMatrix; rfl

theorem swEqMatrix_def (U : Fin 3 → ℝ) :
    swEqMatrix U = !![1, 0, 0; U 1 / U 0, U 0, 0; 0, 0, 1] := by
  unfold swEqMatrix; rfl

theorem swEnergy_def (g h q Z : ℝ) :
    swEnergy g h q Z = q ^ 2 / (2 * h ^ 2) + g * (h + Z) := by
  unfold swEnergy; rfl

theorem swEqVars_def (g : ℝ) (U : Fin 3 → ℝ) :
    swEqVars g U = ![U 1, swEnergy g (U 0) (U 1) (U 2), 0] := by
  unfold swEqVars; rfl

@[simp] theorem swEqVars_zero (g : ℝ) (U : Fin 3 → ℝ) : swEqVars g U 0 = U 1 := by
  unfold swEqVars; rfl

@[simp] theorem swEqVars_one (g : ℝ) (U : Fin 3 → ℝ) :
    swEqVars g U 1 = swEnergy g (U 0) (U 1) (U 2) := by
  unfold swEqVars; rfl

@[simp] theorem swEqVars_two (g : ℝ) (U : Fin 3 → ℝ) : swEqVars g U 2 = 0 := by
  unfold swEqVars; rfl

private noncomputable def coordProj (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i

private theorem hasFDerivAt_coordProj (i : Fin 3) (U : Fin 3 → ℝ) :
    HasFDerivAt (fun V : Fin 3 → ℝ ↦ V i) (coordProj i) U :=
  (coordProj i).hasFDerivAt

private noncomputable def swFluxFDeriv (g : ℝ) (U : Fin 3 → ℝ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  let d1 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (2 * U 1 / U 0) • coordProj 1 - (U 1 ^ 2 / U 0 ^ 2) • coordProj 0 + (g * U 0) • coordProj 0
  ContinuousLinearMap.pi ![coordProj 1, d1, 0]

private theorem hasFDerivAt_swFlux (g : ℝ) {U : Fin 3 → ℝ} (h0 : U 0 ≠ 0) :
    HasFDerivAt (swFlux g) (swFluxFDeriv g U) U := by
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact hasFDerivAt_coordProj 1 U
  · have hinv := (hasDerivAt_inv h0).comp_hasFDerivAt U (hasFDerivAt_coordProj 0 U)
    have hmul := ((hasFDerivAt_coordProj 1 U).pow 2).mul hinv
    have hgrav := ((hasFDerivAt_coordProj 0 U).pow 2).const_mul ((1 / 2) * g)
    change HasFDerivAt (fun V : Fin 3 → ℝ ↦ V 1 ^ 2 * (V 0)⁻¹ + (1 / 2) * g * V 0 ^ 2) _ U
    refine (hmul.add hgrav).congr_fderiv ?_
    ext dU
    suffices U 1 ^ 2 * (-(U 0 ^ 2)⁻¹ * dU 0) + (U 0)⁻¹ * (2 * U 1 * dU 1) +
        (1 / 2) * g * (2 * U 0 * dU 0) =
      (2 * U 1 / U 0) * dU 1 - (U 1 ^ 2 / U 0 ^ 2) * dU 0 + (g * U 0) * dU 0 by
      simpa [coordProj]
    field_simp [h0]
    ring
  · exact hasFDerivAt_const (0 : ℝ) U

private noncomputable def swEqVarsFDeriv (g : ℝ) (U : Fin 3 → ℝ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  let d1 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (U 1 / U 0 ^ 2) • coordProj 1 - (U 1 ^ 2 / U 0 ^ 3) • coordProj 0 +
      g • (coordProj 0 + coordProj 2)
  ContinuousLinearMap.pi ![coordProj 1, d1, 0]

private theorem hasFDerivAt_swEqVars (g : ℝ) {U : Fin 3 → ℝ} (h0 : U 0 ≠ 0) :
    HasFDerivAt (swEqVars g) (swEqVarsFDeriv g U) U := by
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact hasFDerivAt_coordProj 1 U
  · have hden0 : 2 * U 0 ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 h0)
    have hden := ((hasFDerivAt_coordProj 0 U).pow 2).const_mul 2
    have hinv := (hasDerivAt_inv hden0).comp_hasFDerivAt U hden
    have hmul := ((hasFDerivAt_coordProj 1 U).pow 2).mul hinv
    have hpot := ((hasFDerivAt_coordProj 0 U).add (hasFDerivAt_coordProj 2 U)).const_mul g
    change HasFDerivAt (fun V : Fin 3 → ℝ ↦ V 1 ^ 2 * (2 * V 0 ^ 2)⁻¹ + g * (V 0 + V 2)) _ U
    refine (hmul.add hpot).congr_fderiv ?_
    ext dU
    suffices U 1 ^ 2 * (-((2 * U 0 ^ 2) ^ 2)⁻¹ * (2 * (2 * U 0 * dU 0))) +
        (2 * U 0 ^ 2)⁻¹ * (2 * U 1 * dU 1) + g * (dU 0 + dU 2) =
      (U 1 / U 0 ^ 2) * dU 1 - (U 1 ^ 2 / U 0 ^ 3) * dU 0 + g * (dU 0 + dU 2) by
      simpa [coordProj]
    field_simp [h0]
    ring
  · exact hasFDerivAt_const (0 : ℝ) U

/-- Explicit `3 × 3` Jacobian factorization `D_U F(U) - B(U) = M(U) D_U E(U)` for `h ≠ 0`. -/
theorem sw_jacobian_factorization (g : ℝ) {U : Fin 3 → ℝ} (h0 : U 0 ≠ 0) (dU : Fin 3 → ℝ) :
    fderiv ℝ (swFlux g) U dU - (swNonconsMatrix g U).mulVec dU =
      (swEqMatrix U).mulVec (fderiv ℝ (swEqVars g) U dU) := by
  rw [(hasFDerivAt_swFlux g h0).fderiv, (hasFDerivAt_swEqVars g h0).fderiv]
  ext i
  fin_cases i <;>
    simp [swFluxFDeriv, swNonconsMatrix, swEqMatrix, swEqVarsFDeriv, coordProj, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three]
  field_simp [h0]
  ring

/-- Packaging the 1-D Saint-Venant system as a `NonconsBalanceSystem 3` on `{U | U 0 ≠ 0}`. -/
noncomputable def swBalanceSystem (g : ℝ) : NonconsBalanceSystem 3 where
  flux := swFlux g
  nonconsMat := swNonconsMatrix g
  eqMat := swEqMatrix
  eqVars := swEqVars g
  admissible := fun U ↦ U 0 ≠ 0
  factorization := fun _ h0 dU ↦ sw_jacobian_factorization g h0 dU

/-- Continuous steady-state equilibrium identity (`e:ss`): along any smooth curve with `h x ≠ 0`,
constant discharge `q ξ = q0`, and constant specific energy `swEnergy g (h ξ) (q ξ) (Z ξ) = E0`,
`∂_x F(U(x)) = B(U(x)) ∂_x U(x)`. -/
theorem sw_balance_law_of_const_energy {h q Z : ℝ → ℝ} {g x q0 E0 : ℝ}
    (hh : DifferentiableAt ℝ h x) (hq : DifferentiableAt ℝ q x) (hZ : DifferentiableAt ℝ Z x)
    (hh0 : h x ≠ 0) (hq_const : ∀ ξ, q ξ = q0)
    (hE_const : ∀ ξ, swEnergy g (h ξ) (q ξ) (Z ξ) = E0) :
    deriv (fun ξ ↦ swFlux g ![h ξ, q ξ, Z ξ]) x =
      (swNonconsMatrix g ![h x, q x, Z x]).mulVec (deriv (fun ξ ↦ ![h ξ, q ξ, Z ξ]) x) := by
  let U : ℝ → Fin 3 → ℝ := fun ξ ↦ ![h ξ, q ξ, Z ξ]
  have hU : DifferentiableAt ℝ U x := by
    rw [differentiableAt_pi]
    intro i; fin_cases i <;> assumption
  have hF : DifferentiableAt ℝ (swFlux g) (U x) := (hasFDerivAt_swFlux g hh0).differentiableAt
  have hE : DifferentiableAt ℝ (swEqVars g) (U x) :=
    (hasFDerivAt_swEqVars g hh0).differentiableAt
  have hEqFun : (fun ξ ↦ swEqVars g (U ξ)) = fun _ ↦ ![q0, E0, 0] := by
    ext ξ i; fin_cases i
    · exact hq_const ξ
    · exact hE_const ξ
    · simp
  have hEx : deriv (fun ξ ↦ swEqVars g (U ξ)) x = 0 := by rw [hEqFun, deriv_const]
  exact sub_eq_zero.mp ((swBalanceSystem g).steady_state_of_eqVars_deriv_zero hh0 hF hE hU hEx)

end ShallowWaterSystem

section CharacteristicDecomposition

/-- Reduced `2 × 2` characteristic matrix `C_j = [[u, h], [g, u]]` (`e:CQ`, eq. `(2.21)`). -/
def swReducedCharMatrix (g h u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![u, h;
     g, u]

/-- Right eigenvector matrix `Q_j = [[√h, √h], [-√g, √g]]` of `C_j` (`e:CQ`). -/
noncomputable def swReducedEigenvecs (g h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt h, Real.sqrt h;
     -Real.sqrt g, Real.sqrt g]

/-- Left eigenvector / inverse matrix `Q_j^{-1}` (`e:CQ`). -/
noncomputable def swReducedEigenvecsInv (g h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (2 * Real.sqrt (g * h))) •
    !![Real.sqrt g, -Real.sqrt h;
       Real.sqrt g, Real.sqrt h]

/-- Right-inverse identity `Q_j * Q_j^{-1} = I_2` whenever `0 < g` and `0 < h` (`e:CQ`). -/
theorem swReducedEigenvecs_mul_inv {g h : ℝ} (hg : 0 < g) (hh : 0 < h) :
    swReducedEigenvecs g h * swReducedEigenvecsInv g h = 1 := by
  have hgh : 0 < Real.sqrt (g * h) := Real.sqrt_pos.mpr (mul_pos hg hh)
  have h2gh : 2 * Real.sqrt (g * h) ≠ 0 := by positivity
  have hsqrt : Real.sqrt (g * h) = Real.sqrt g * Real.sqrt h := Real.sqrt_mul (le_of_lt hg) h
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [swReducedEigenvecs, swReducedEigenvecsInv, Matrix.mul_apply, Fin.sum_univ_two, hsqrt] <;>
    field_simp [h2gh] <;> ring

/-- Left-inverse identity `Q_j^{-1} * Q_j = I_2` whenever `0 < g` and `0 < h` (`e:CQ`). -/
theorem swReducedEigenvecsInv_mul {g h : ℝ} (hg : 0 < g) (hh : 0 < h) :
    swReducedEigenvecsInv g h * swReducedEigenvecs g h = 1 := by
  have hgh : 0 < Real.sqrt (g * h) := Real.sqrt_pos.mpr (mul_pos hg hh)
  have h2gh : 2 * Real.sqrt (g * h) ≠ 0 := by positivity
  have hsqrt : Real.sqrt (g * h) = Real.sqrt g * Real.sqrt h := Real.sqrt_mul (le_of_lt hg) h
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [swReducedEigenvecs, swReducedEigenvecsInv, Matrix.mul_apply, Fin.sum_univ_two, hsqrt] <;>
    field_simp [h2gh] <;> ring

private theorem swReducedCharMatrix_mul_eigenvecs {g h : ℝ} (u : ℝ) (hg : 0 < g) (hh : 0 < h) :
    swReducedCharMatrix g h u * swReducedEigenvecs g h =
      swReducedEigenvecs g h * Matrix.diagonal ![u - Real.sqrt (g * h), u + Real.sqrt (g * h)] := by
  have hsqg : Real.sqrt g * Real.sqrt g = g := Real.mul_self_sqrt (le_of_lt hg)
  have hsqh : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt (le_of_lt hh)
  have hsqrt : Real.sqrt (g * h) = Real.sqrt g * Real.sqrt h := Real.sqrt_mul (le_of_lt hg) h
  ext i j; fin_cases i <;> fin_cases j
  · suffices u * Real.sqrt h + -(h * Real.sqrt g) =
        Real.sqrt h * (u - Real.sqrt g * Real.sqrt h) by
      simpa [swReducedCharMatrix, swReducedEigenvecs, Matrix.mul_apply, Fin.sum_univ_two, hsqrt]
    calc u * Real.sqrt h + -(h * Real.sqrt g)
        = u * Real.sqrt h - (Real.sqrt h * Real.sqrt h) * Real.sqrt g := by rw [hsqh]; ring
      _ = Real.sqrt h * (u - Real.sqrt g * Real.sqrt h) := by ring
  · suffices u * Real.sqrt h + h * Real.sqrt g =
        Real.sqrt h * (u + Real.sqrt g * Real.sqrt h) by
      simpa [swReducedCharMatrix, swReducedEigenvecs, Matrix.mul_apply, Fin.sum_univ_two, hsqrt]
    calc u * Real.sqrt h + h * Real.sqrt g
        = u * Real.sqrt h + (Real.sqrt h * Real.sqrt h) * Real.sqrt g := by rw [hsqh]
      _ = Real.sqrt h * (u + Real.sqrt g * Real.sqrt h) := by ring
  · suffices g * Real.sqrt h + -(u * Real.sqrt g) =
        -(Real.sqrt g * (u - Real.sqrt g * Real.sqrt h)) by
      simpa [swReducedCharMatrix, swReducedEigenvecs, Matrix.mul_apply, Fin.sum_univ_two, hsqrt]
    calc g * Real.sqrt h + -(u * Real.sqrt g)
        = (Real.sqrt g * Real.sqrt g) * Real.sqrt h - u * Real.sqrt g := by rw [hsqg]; ring
      _ = -(Real.sqrt g * (u - Real.sqrt g * Real.sqrt h)) := by ring
  · suffices g * Real.sqrt h + u * Real.sqrt g =
        Real.sqrt g * (u + Real.sqrt g * Real.sqrt h) by
      simpa [swReducedCharMatrix, swReducedEigenvecs, Matrix.mul_apply, Fin.sum_univ_two, hsqrt]
    calc g * Real.sqrt h + u * Real.sqrt g
        = (Real.sqrt g * Real.sqrt g) * Real.sqrt h + u * Real.sqrt g := by rw [hsqg]
      _ = Real.sqrt g * (u + Real.sqrt g * Real.sqrt h) := by ring

/-- Exact diagonalization `Q_j^{-1} C_j Q_j = diag(u - √(gh), u + √(gh))` (`e:CQ`). -/
theorem swReducedCharMatrix_diag {g h : ℝ} (u : ℝ) (hg : 0 < g) (hh : 0 < h) :
    swReducedEigenvecsInv g h * swReducedCharMatrix g h u * swReducedEigenvecs g h =
      Matrix.diagonal ![u - Real.sqrt (g * h), u + Real.sqrt (g * h)] := by
  rw [Matrix.mul_assoc, swReducedCharMatrix_mul_eigenvecs u hg hh, ← Matrix.mul_assoc,
    swReducedEigenvecsInv_mul hg hh, Matrix.one_mul]

/-- `3 × 3` block-diagonal right eigenvector matrix with `1` in the `(2, 2)` entry. -/
noncomputable def swEigenvecs3 (g h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.sqrt h, Real.sqrt h, 0;
     -Real.sqrt g, Real.sqrt g, 0;
     0, 0, 1]

/-- `3 × 3` block-diagonal inverse eigenvector matrix with `1` in the `(2, 2)` entry. -/
noncomputable def swEigenvecs3Inv (g h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.sqrt g / (2 * Real.sqrt (g * h)), -Real.sqrt h / (2 * Real.sqrt (g * h)), 0;
     Real.sqrt g / (2 * Real.sqrt (g * h)), Real.sqrt h / (2 * Real.sqrt (g * h)), 0;
     0, 0, 1]

/-- Right-inverse identity `Q_3 * Q_3^{-1} = I_3` whenever `0 < g` and `0 < h`. -/
theorem swEigenvecs3_mul_inv {g h : ℝ} (hg : 0 < g) (hh : 0 < h) :
    swEigenvecs3 g h * swEigenvecs3Inv g h = 1 := by
  have hgh : 0 < Real.sqrt (g * h) := Real.sqrt_pos.mpr (mul_pos hg hh)
  have h2gh : 2 * Real.sqrt (g * h) ≠ 0 := by positivity
  have hsqrt : Real.sqrt (g * h) = Real.sqrt g * Real.sqrt h := Real.sqrt_mul (le_of_lt hg) h
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [swEigenvecs3, swEigenvecs3Inv, Matrix.mul_apply, Fin.sum_univ_three, hsqrt] <;>
    field_simp [h2gh] <;> ring

/-- Left-inverse identity `Q_3^{-1} * Q_3 = I_3` whenever `0 < g` and `0 < h`. -/
theorem swEigenvecs3Inv_mul {g h : ℝ} (hg : 0 < g) (hh : 0 < h) :
    swEigenvecs3Inv g h * swEigenvecs3 g h = 1 := by
  have hgh : 0 < Real.sqrt (g * h) := Real.sqrt_pos.mpr (mul_pos hg hh)
  have h2gh : 2 * Real.sqrt (g * h) ≠ 0 := by positivity
  have hsqrt : Real.sqrt (g * h) = Real.sqrt g * Real.sqrt h := Real.sqrt_mul (le_of_lt hg) h
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [swEigenvecs3, swEigenvecs3Inv, Matrix.mul_apply, Fin.sum_univ_three, hsqrt] <;>
    field_simp [h2gh] <;> ring

end CharacteristicDecomposition

section CubicEquilibrium

/-- Cubic equilibrium polynomial `g h^3 + (g Z - E) h^2 + q^2 / 2` (eqs. `(2.22)`–`(2.23)`). -/
noncomputable def swCubicPoly (g q E Z : ℝ) : ℝ[X] :=
  Polynomial.C g * Polynomial.X ^ 3 + Polynomial.C (g * Z - E) * Polynomial.X ^ 2 +
    Polynomial.C (q ^ 2 / 2)

@[simp]
theorem swCubicPoly_eval (g q E Z h : ℝ) :
    (swCubicPoly g q E Z).eval h = g * h ^ 3 + (g * Z - E) * h ^ 2 + q ^ 2 / 2 := by
  simp [swCubicPoly]

/-- Equivalence between `swEnergy g h q Z = E` and `(swCubicPoly g q E Z).eval h = 0` (`h ≠ 0`). -/
theorem swEnergy_eq_iff_cubic_eval_zero {g h q Z E : ℝ} (hh : h ≠ 0) :
    swEnergy g h q Z = E ↔ (swCubicPoly g q E Z).eval h = 0 := by
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  rw [swEnergy_def, swCubicPoly_eval]
  constructor
  · intro hE
    have hmul : (q ^ 2 / (2 * h ^ 2) + g * (h + Z)) * h ^ 2 = E * h ^ 2 := by rw [hE]
    field_simp [hh2] at hmul; linarith
  · intro hp; field_simp [hh2]; linarith

/-- Critical water depth `h_c = (q^2 / g)^{1/3}`. -/
noncomputable def swCriticalDepth (g q : ℝ) : ℝ :=
  (q ^ 2 / g) ^ ((1 : ℝ) / 3)

/-- Critical specific energy `E_c = (3 / 2) (g |q|)^{2/3} + g Z`. -/
noncomputable def swCriticalEnergy (g q Z : ℝ) : ℝ :=
  (3 / 2) * (g * |q|) ^ ((2 : ℝ) / 3) + g * Z

theorem swCriticalDepth_pos {g q : ℝ} (hg : 0 < g) (hq : q ≠ 0) :
    0 < swCriticalDepth g q :=
  Real.rpow_pos_of_pos (div_pos (sq_pos_of_ne_zero hq) hg) _

/-- At the critical depth `h = swCriticalDepth g q` (`0 < g`, `q ≠ 0`), specific energy equals
`swCriticalEnergy g q Z`. -/
theorem swEnergy_criticalDepth_eq {g q : ℝ} (Z : ℝ) (hg : 0 < g) (hq : q ≠ 0) :
    swEnergy g (swCriticalDepth g q) q Z = swCriticalEnergy g q Z := by
  set hc := swCriticalDepth g q
  have hhc_pos : 0 < hc := swCriticalDepth_pos hg hq
  have hhc_ne : hc ≠ 0 := ne_of_gt hhc_pos
  have hratio_nonneg : 0 ≤ q ^ 2 / g := div_nonneg (sq_nonneg q) (le_of_lt hg)
  have hcube : hc ^ 3 = q ^ 2 / g := by
    dsimp only [hc, swCriticalDepth]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hratio_nonneg]; norm_num
  have hq2 : q ^ 2 = g * hc ^ 3 := by rw [hcube]; field_simp [ne_of_gt hg]
  have hghc : g * hc = (g * |q|) ^ ((2 : ℝ) / 3) := by
    have hsplit : hc = |q| ^ ((2 : ℝ) / 3) * g ^ (-((1 : ℝ) / 3)) := by
      have h2 : (q ^ 2 / g) ^ ((1 : ℝ) / 3) =
          (|q| ^ 2) ^ ((1 : ℝ) / 3) * (g⁻¹) ^ ((1 : ℝ) / 3) := by
        rw [← sq_abs q, div_eq_mul_inv,
          Real.mul_rpow (sq_nonneg |q|) (inv_nonneg.mpr (le_of_lt hg))]
      dsimp only [hc, swCriticalDepth]
      rw [h2, ← Real.rpow_natCast_mul (abs_nonneg q) 2 ((1 : ℝ) / 3),
        Real.inv_rpow (le_of_lt hg), ← Real.rpow_neg (le_of_lt hg)]; norm_num
    calc
      g * hc = (g ^ (1 : ℝ) * g ^ (-((1 : ℝ) / 3))) * |q| ^ ((2 : ℝ) / 3) := by
        rw [Real.rpow_one, hsplit]; ring
      _ = g ^ ((2 : ℝ) / 3) * |q| ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_add hg]; norm_num
      _ = (g * |q|) ^ ((2 : ℝ) / 3) := (Real.mul_rpow (le_of_lt hg) (abs_nonneg q)).symm
  rw [swEnergy_def, swCriticalEnergy, hq2]
  have hkin : g * hc ^ 3 / (2 * hc ^ 2) + g * (hc + Z) = (3 / 2) * (g * hc) + g * Z := by
    field_simp [hhc_ne]; ring
  rw [hkin, hghc]

private theorem swCubicPoly_eval_critical_neg {g q E Z : ℝ} (hg : 0 < g) (hq : q ≠ 0)
    (hE : swCriticalEnergy g q Z < E) :
    (swCubicPoly g q E Z).eval (swCriticalDepth g q) < 0 := by
  set hc := swCriticalDepth g q
  have hhc_pos : 0 < hc := swCriticalDepth_pos hg hq
  have heq : (swCubicPoly g q E Z).eval hc = hc ^ 2 * (swEnergy g hc q Z - E) := by
    rw [swCubicPoly_eval, swEnergy_def]; field_simp [ne_of_gt hhc_pos]; ring
  rw [heq, swEnergy_criticalDepth_eq Z hg hq]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos hhc_pos) (sub_neg.mpr hE)

/-- Existence of a supercritical positive root `0 < h < h_c` when `0 < g`, `q ≠ 0`, `E > E_c`. -/
theorem exists_supercritical_root {g q E Z : ℝ} (hg : 0 < g) (hq : q ≠ 0)
    (hE : swCriticalEnergy g q Z < E) :
    ∃ h : ℝ, 0 < h ∧ h < swCriticalDepth g q ∧ (swCubicPoly g q E Z).eval h = 0 := by
  set P := swCubicPoly g q E Z
  set hc := swCriticalDepth g q
  have hhc_pos : 0 < hc := swCriticalDepth_pos hg hq
  have hP0 : 0 < P.eval 0 := by
    have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq
    simp only [P, swCubicPoly_eval]; linarith
  have hPhc : P.eval hc < 0 := swCubicPoly_eval_critical_neg hg hq hE
  obtain ⟨h, hh_mem, hh_root⟩ :=
    intermediate_value_Icc' (le_of_lt hhc_pos) P.continuous.continuousOn
      ⟨le_of_lt hPhc, le_of_lt hP0⟩
  dsimp only at hh_root
  refine ⟨h, ?_, ?_, hh_root⟩
  · refine lt_of_le_of_ne hh_mem.1 fun hzero ↦ ?_
    rw [← hzero] at hh_root; linarith
  · refine lt_of_le_of_ne hh_mem.2 fun hcrit ↦ ?_
    rw [hcrit] at hh_root; linarith

/-- Existence of a subcritical positive root `h > h_c` when `0 < g`, `q ≠ 0`, `E > E_c`. -/
theorem exists_subcritical_root {g q E Z : ℝ} (hg : 0 < g) (hq : q ≠ 0)
    (hE : swCriticalEnergy g q Z < E) :
    ∃ h : ℝ, swCriticalDepth g q < h ∧ (swCubicPoly g q E Z).eval h = 0 := by
  set P := swCubicPoly g q E Z
  set hc := swCriticalDepth g q
  have hPhc : P.eval hc < 0 := swCubicPoly_eval_critical_neg hg hq hE
  set b : ℝ := max (hc + 1) (|Z| + |E| / g + 1)
  have hcb : hc < b := by have : hc + 1 ≤ b := le_max_left _ _; linarith
  have hb_bound : |Z| + |E| / g + 1 ≤ b := le_max_right _ _
  have hb_pos : 0 < b := lt_trans (swCriticalDepth_pos hg hq) hcb
  have hlin : 0 < g * b + (g * Z - E) := by
    have hZ : -|Z| ≤ Z := neg_abs_le Z
    have hdiv : E / g ≤ |E| / g := div_le_div_of_nonneg_right (le_abs_self E) (le_of_lt hg)
    have hsub : 1 ≤ b + Z - E / g := by linarith
    have hmul : g * 1 ≤ g * (b + Z - E / g) := mul_le_mul_of_nonneg_left hsub (le_of_lt hg)
    have hid : g * (b + Z - E / g) = g * b + (g * Z - E) := by field_simp [ne_of_gt hg]; ring
    linarith
  have hPb : 0 < P.eval b := by
    have hq2 : 0 ≤ q ^ 2 / 2 := by positivity
    have hprod : 0 < b ^ 2 * (g * b + (g * Z - E)) := mul_pos (sq_pos_of_pos hb_pos) hlin
    simp only [P, swCubicPoly_eval]; linarith
  obtain ⟨h, hh_mem, hh_root⟩ :=
    intermediate_value_Icc (le_of_lt hcb) P.continuous.continuousOn ⟨le_of_lt hPhc, le_of_lt hPb⟩
  dsimp only at hh_root
  refine ⟨h, lt_of_le_of_ne hh_mem.1 fun hcrit ↦ ?_, hh_root⟩
  rw [← hcrit] at hh_root; linarith

/-- Lake-at-rest root `h = max 0 (E / g - Z)` of `swCubicPoly g 0 E Z` when `q = 0` and `0 < g`. -/
theorem lakeAtRestDepth_cubic_eval_zero {g E Z : ℝ} (hg : 0 < g) :
    (swCubicPoly g 0 E Z).eval (max 0 (E / g - Z)) = 0 := by
  rcases le_total (E / g - Z) 0 with hle | hge
  · rw [max_eq_left hle, swCubicPoly_eval]; ring
  · rw [max_eq_right hge, swCubicPoly_eval]
    have hcancel : g * (E / g - Z) + (g * Z - E) = 0 := by field_simp [ne_of_gt hg]; ring
    calc g * (E / g - Z) ^ 3 + (g * Z - E) * (E / g - Z) ^ 2 + 0 ^ 2 / 2
        = (E / g - Z) ^ 2 * (g * (E / g - Z) + (g * Z - E)) := by ring
      _ = 0 := by rw [hcancel, mul_zero]

/-- When `q = 0`, `0 < g`, and `g * Z < E`, `max 0 (E / g - Z)` is positive with energy `E`. -/
theorem lakeAtRestDepth_pos_and_energy {g E Z : ℝ} (hg : 0 < g) (hZ : g * Z < E) :
    0 < max 0 (E / g - Z) ∧ swEnergy g (max 0 (E / g - Z)) 0 Z = E := by
  have hsub : 0 < E / g - Z := by rw [sub_pos, lt_div_iff₀ hg]; linarith
  have hmax : max 0 (E / g - Z) = E / g - Z := max_eq_right (le_of_lt hsub)
  refine ⟨by rw [hmax]; exact hsub, ?_⟩
  rw [hmax, swEnergy_def]; field_simp [ne_of_gt hg]; ring

end CubicEquilibrium

section DryStateAdjustments

/-- Shared interface bathymetry `\widehat{Z}_{j+1/2} = (1 / 2) (Z_j^E + Z_{j+1}^W)` (`e:Ejhat`). -/
noncomputable def sharedBathymetry (ZE ZW : ℝ) : ℝ :=
  (1 / 2) * (ZE + ZW)

/-- Symmetric interface height clamping (`e:smallhhat`, line 1081). -/
noncomputable def clampInterfaceHeights (hE hW : ℝ) : ℝ × ℝ :=
  if min hE hW ≤ 1e-15 then (1e-16, 1e-16) else (hE, hW)

theorem clampInterfaceHeights_eq_of_eq {hE hW : ℝ} (h : hE = hW) :
    (clampInterfaceHeights hE hW).1 = (clampInterfaceHeights hE hW).2 := by
  unfold clampInterfaceHeights
  split_ifs
  · rfl
  · exact h

theorem clampInterfaceHeights_pos {hE hW : ℝ} (hhE : 0 < hE) (hhW : 0 < hW) :
    0 < (clampInterfaceHeights hE hW).1 ∧ 0 < (clampInterfaceHeights hE hW).2 := by
  unfold clampInterfaceHeights
  split_ifs
  · constructor <;> norm_num
  · exact ⟨hhE, hhW⟩

/-- Kurganov–Petrova velocity desingularization `u = √2 h q / √(h^4 + max(h^4, ε))`
(`e:desing`, line 1093). -/
noncomputable def desingVelocity (eps h q : ℝ) : ℝ :=
  (Real.sqrt 2 * h * q) / Real.sqrt (h ^ 4 + max (h ^ 4) eps)

theorem desingVelocity_eq_div {eps h q : ℝ} (hh : 0 < h) (heps : eps ≤ h ^ 4) :
    desingVelocity eps h q = q / h := by
  have hmax : max (h ^ 4) eps = h ^ 4 := max_eq_left heps
  have hsum : h ^ 4 + max (h ^ 4) eps = (Real.sqrt 2 * h ^ 2) ^ 2 := by
    rw [hmax]
    calc h ^ 4 + h ^ 4 = 2 * h ^ 4 := by ring
      _ = (Real.sqrt 2 ^ 2) * h ^ 4 := by rw [Real.sq_sqrt (by norm_num)]
      _ = (Real.sqrt 2 * h ^ 2) ^ 2 := by ring
  have hsqrt : Real.sqrt (h ^ 4 + max (h ^ 4) eps) = Real.sqrt 2 * h ^ 2 := by
    rw [hsum, Real.sqrt_sq (by positivity)]
  have hne : h ≠ 0 := ne_of_gt hh
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [desingVelocity, hsqrt]; field_simp [hne, hs2]

theorem desingVelocity_zero_of_q_zero (eps h : ℝ) {q : ℝ} (hq : q = 0) :
    desingVelocity eps h q = 0 := by
  simp [desingVelocity, hq]

end DryStateAdjustments

section SemiDiscreteWellBalanced

/-- Constant equilibrium stencils reconstruct identically to `Eeq` under `switchedEquilibriumRecon`
with `swEigenvecs3` / `swEigenvecs3Inv` in both wet and dry regimes when `0 < g` and `0 < ε_1`. -/
theorem swSwitchedEquilibriumRecon_const {recon : ℝ → Stencil5 ℝ → ℝ}
    {ε ε₁ g : ℝ} (hg : 0 < g) (hε₁ : 0 < ε₁)
    (hconst : ∀ c : ℝ, recon ε (fun _ ↦ c) = c)
    (h : Stencil5 ℝ) (Eeq : Fin 3 → ℝ) :
    switchedEquilibriumRecon recon ε ε₁
      (swEigenvecs3 g (h 2)) (swEigenvecs3Inv g (h 2)) h (fun _ ↦ Eeq) = Eeq := by
  by_cases hdry : stencilMinHeight h < ε₁
  · rw [switchedEquilibriumRecon_eq_of_dry _ _ _ hdry]; ext i; simp [hconst]
  · have hwet : ε₁ ≤ stencilMinHeight h := not_lt.mp hdry
    have hh2_pos : 0 < h 2 := lt_of_lt_of_le hε₁ ((le_stencilMinHeight_iff h ε₁).mp hwet 2)
    exact switchedEquilibriumRecon_const hconst (swEigenvecs3_mul_inv hg hh2_pos) h Eeq

/-- **Fifth-order A-WENO PCCU Semi-Discrete Well-Balancedness for 1-D Shallow Water**:
When cell-center equilibrium variables equal a constant state `Eeq` across all cells, interface
and quarter-cell equilibrium variables are reconstructed via `switchedEquilibriumRecon` (in either
wet or dry regimes, with arbitrary Zhang–Shu-limited conservative heights), and modified interface
states use `clampInterfaceHeights` with matching pre-clamp heights and `sharedBathymetry`, every
second-order PCCU flux and fifth-order A-WENO flux equals `swFlux g (G.UE 0)` and every interior
cell semi-discrete spatial residual vanishes identically. -/
theorem sw_aweno5_pccu_well_balanced
    {g dx ε ε₁ : ℝ} (hg : 0 < g) (hε₁ : 0 < ε₁)
    (G : ReconstructedGridStates 3)
    (h_stencil : ℕ → Stencil5 ℝ)
    (E_stencil : ℕ → Stencil5 (Fin 3 → ℝ))
    (Eeq : Fin 3 → ℝ)
    (hEstencil : ∀ j k, E_stencil j k = Eeq)
    (hGC : ∀ j, G.EC j = Eeq)
    (hGW : ∀ j, G.EW j = switchedEquilibriumRecon aiWenoZWest ε ε₁
      (swEigenvecs3 g (h_stencil j 2)) (swEigenvecs3Inv g (h_stencil j 2))
      (h_stencil j) (E_stencil j))
    (hGE : ∀ j, G.EE j = switchedEquilibriumRecon aiWenoZEast ε ε₁
      (swEigenvecs3 g (h_stencil j 2)) (swEigenvecs3Inv g (h_stencil j 2))
      (h_stencil j) (E_stencil j))
    (hGQM : ∀ j, G.EQM j = switchedEquilibriumRecon aiWenoZQuarterMinus ε ε₁
      (swEigenvecs3 g (h_stencil j 2)) (swEigenvecs3Inv g (h_stencil j 2))
      (h_stencil j) (E_stencil j))
    (hGQP : ∀ j, G.EQP j = switchedEquilibriumRecon aiWenoZQuarterPlus ε ε₁
      (swEigenvecs3 g (h_stencil j 2)) (swEigenvecs3Inv g (h_stencil j 2))
      (h_stencil j) (E_stencil j))
    (hE_raw hW_raw : ℕ → ℝ)
    (hh_raw : ∀ j, hE_raw j = hW_raw j)
    (UhatE UhatW : ℕ → Fin 3 → ℝ)
    (hUhatE : ∀ j, UhatE j =
      ![(clampInterfaceHeights (hE_raw j) (hW_raw j)).1, G.EE j 0,
        sharedBathymetry (G.UE j 2) (G.UW (j + 1) 2)])
    (hUhatW : ∀ j, UhatW (j + 1) =
      ![(clampInterfaceHeights (hE_raw j) (hW_raw j)).2, G.EW (j + 1) 0,
        sharedBathymetry (G.UE j 2) (G.UW (j + 1) 2)])
    (aPlus aMinus : ℕ → ℝ)
    (ha : ∀ j, aPlus j - aMinus j ≠ 0) :
    let K_FV : ℕ → Fin 3 → ℝ := fun j ↦
      pccuFlux (aPlus j) (aMinus j)
        (globalFluxE (swFlux g) swEqMatrix G j)
        (globalFluxW (swFlux g) swEqMatrix G (j + 1))
        (UhatE j) (UhatW (j + 1))
    let K_5 : ℕ → Fin 3 → ℝ := fun j ↦
      awenoFlux5 dx (K_FV (j - 2)) (K_FV (j - 1)) (K_FV j) (K_FV (j + 1)) (K_FV (j + 2))
    (∀ j, K_FV j = swFlux g (G.UE 0)) ∧
    (∀ j, K_5 (j + 2) = swFlux g (G.UE 0)) ∧
    (∀ j, (fun i ↦ -(1 / dx) * (K_5 (j + 3) i - K_5 (j + 2) i)) = 0) := by
  intro K_FV K_5
  have hEstencil_fun : ∀ j, E_stencil j = fun _ ↦ Eeq := fun j ↦ funext (hEstencil j)
  have hEW_const : ∀ j, G.EW j = Eeq := fun j ↦ by
    rw [hGW j, hEstencil_fun j]
    exact swSwitchedEquilibriumRecon_const hg hε₁ (aiWenoZWest_const ε) (h_stencil j) Eeq
  have hEE_const : ∀ j, G.EE j = Eeq := fun j ↦ by
    rw [hGE j, hEstencil_fun j]
    exact swSwitchedEquilibriumRecon_const hg hε₁ (aiWenoZEast_const ε) (h_stencil j) Eeq
  have hEQM_const : ∀ j, G.EQM j = Eeq := fun j ↦ by
    rw [hGQM j, hEstencil_fun j]
    exact swSwitchedEquilibriumRecon_const hg hε₁ (aiWenoZQuarterMinus_const ε) (h_stencil j) Eeq
  have hEQP_const : ∀ j, G.EQP j = Eeq := fun j ↦ by
    rw [hGQP j, hEstencil_fun j]
    exact swSwitchedEquilibriumRecon_const hg hε₁ (aiWenoZQuarterPlus_const ε) (h_stencil j) Eeq
  have hUhat_eq : ∀ j, UhatE j = UhatW (j + 1) := fun j ↦ by
    rw [hUhatE j, hUhatW j, clampInterfaceHeights_eq_of_eq (hh_raw j),
      hEE_const j, hEW_const (j + 1)]
  have hKFV : ∀ j, K_FV j = swFlux g (G.UE 0) := fun j ↦
    pccuFlux_eq_of_const_eq (swFlux g) swEqMatrix G Eeq
      hGC hEW_const hEE_const hEQM_const hEQP_const (ha j) (hUhat_eq j) j
  have hK5 : ∀ j, K_5 (j + 2) = swFlux g (G.UE 0) := fun j ↦
    awenoFlux5_eq_of_const_fv dx
      (hKFV (j + 2 - 2)) (hKFV (j + 2 - 1)) (hKFV (j + 2)) (hKFV (j + 2 + 1)) (hKFV (j + 2 + 2))
  exact ⟨hKFV, hK5, fun j ↦
    semiDiscreteResidual_eq_zero_of_flux_eq dx ((hK5 (j + 1)).trans (hK5 j).symm)⟩

end SemiDiscreteWellBalanced

end Papers.arxiv_2610_21857

end
