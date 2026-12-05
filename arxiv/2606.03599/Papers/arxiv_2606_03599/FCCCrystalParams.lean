module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingkai Zhang, Xing-Long Lyu, Tiexiang Li,
   Wen-Wei Lin, "An Efficient Parity-Blocked Method for Band-Structure Computation of 3D
   Anisotropic Phononic Crystals", arXiv:2606.03599v1, https://arxiv.org/abs/2606.03599. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2606_03599.Defs

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Phase Anisotropic FCC Crystal Material and Geometry Parameters

Formalization of the face-centered cubic (FCC) primitive lattice matrix, irreducible Brillouin zone
high-symmetry points, spherical silicon inclusion geometry predicate, low-quartz matrix and silicon
inclusion Voigt stiffness and mass parameters, subpixel volume-fraction averaging, and positive
definiteness and nodewise locality of the assembled SI-unit stiffness and mass matrices.

## Main declarations

- `Papers.arxiv_2606_03599.fccLatticeMat`, `Papers.arxiv_2606_03599.fccLatticeConst`,
  `Papers.arxiv_2606_03599.det_fccLatticeMat`,
  `Papers.arxiv_2606_03599.isUnit_fccLatticeMat`,
  `Papers.arxiv_2606_03599.isUnit_fccLatticeMat_concrete`.
- `Papers.arxiv_2606_03599.fccHighSymmetryPoint`,
  `Papers.arxiv_2606_03599.fccBlochPhase`, `Papers.arxiv_2606_03599.fccSphereCenter`,
  `Papers.arxiv_2606_03599.fccSphereRadiusNorm`,
  `Papers.arxiv_2606_03599.inFccSphere`,
  `Papers.arxiv_2606_03599.not_inFccSphere_origin`,
  `Papers.arxiv_2606_03599.inFccSphere_center`.
- `Papers.arxiv_2606_03599.lowQuartzDensity`, `Papers.arxiv_2606_03599.siliconDensity`,
  `Papers.arxiv_2606_03599.lowQuartzStiffness`,
  `Papers.arxiv_2606_03599.siliconStiffness`,
  `Papers.arxiv_2606_03599.subpixelDensity`, `Papers.arxiv_2606_03599.subpixelStiffness`,
  `Papers.arxiv_2606_03599.maxStiffnessCoeff`, `Papers.arxiv_2606_03599.shiftRuleDelta`,
  `Papers.arxiv_2606_03599.posDef_lowQuartzStiffness`,
  `Papers.arxiv_2606_03599.posDef_siliconStiffness`,
  `Papers.arxiv_2606_03599.posDef_subpixelStiffness`.
- `Papers.arxiv_2606_03599.nodewiseStiffMat`, `Papers.arxiv_2606_03599.nodewiseMassMat`,
  `Papers.arxiv_2606_03599.gpaToPa`,
  `Papers.arxiv_2606_03599.fccTwoPhaseStiffMat`,
  `Papers.arxiv_2606_03599.fccTwoPhaseMassMat`,
  `Papers.arxiv_2606_03599.isNodewiseLocal_fccTwoPhaseStiffMat`,
  `Papers.arxiv_2606_03599.isNodewiseLocal_fccTwoPhaseMassMat`,
  `Papers.arxiv_2606_03599.posDef_fccTwoPhaseStiffMat`,
  `Papers.arxiv_2606_03599.posDef_fccTwoPhaseMassMat`.

## Source correspondence

- `main.tex` (`arXiv:2606.03599v1`), Section 7.1.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_03599

open Matrix Complex
open scoped ComplexOrder

/-- Face-centered cubic primitive lattice matrix `A_lat = [a₁, a₂, a₃]` with constant `a₀`. -/
noncomputable def fccLatticeMat (a₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, a₀ / 2, a₀ / 2; a₀ / 2, 0, a₀ / 2; a₀ / 2, a₀ / 2, 0]
/-- Definitional unfolding of `fccLatticeMat`. -/
lemma fccLatticeMat_def (a₀ : ℝ) :
    fccLatticeMat a₀ = !![0, a₀ / 2, a₀ / 2; a₀ / 2, 0, a₀ / 2; a₀ / 2, a₀ / 2, 0] := by rfl

/-- Physical lattice constant `a₀ = 3.0 × 10⁻² m` of the FCC unit cell. -/
noncomputable def fccLatticeConst : ℝ := 3 / 100
/-- Definitional unfolding of `fccLatticeConst`. -/
lemma fccLatticeConst_def : fccLatticeConst = 3 / 100 := by rfl

/-- Determinant of `fccLatticeMat a₀` equals `a₀ ^ 3 / 4`. -/
theorem det_fccLatticeMat (a₀ : ℝ) : (fccLatticeMat a₀).det = a₀ ^ 3 / 4 := by
  rw [fccLatticeMat_def, Matrix.det_fin_three]; norm_num; ring

/-- `fccLatticeMat a₀` is invertible whenever `a₀ ≠ 0`. -/
theorem isUnit_fccLatticeMat {a₀ : ℝ} (ha₀ : a₀ ≠ 0) : IsUnit (fccLatticeMat a₀) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_fccLatticeMat, isUnit_iff_ne_zero]
  exact div_ne_zero (pow_ne_zero 3 ha₀) (by norm_num)

/-- Concrete FCC lattice matrix at `a₀ = 3 / 100` is invertible. -/
theorem isUnit_fccLatticeMat_concrete : IsUnit (fccLatticeMat fccLatticeConst) :=
  isUnit_fccLatticeMat (by rw [fccLatticeConst_def]; norm_num)

/-- Reduced reciprocal coordinates `κ = (κ₁, κ₂, κ₃)` of the FCC high-symmetry points. -/
noncomputable def fccHighSymmetryPoint (p : FCCHighSymmetryPoint) : Fin 3 → ℝ :=
  match p with
  | .Gamma => ![0, 0, 0] | .X => ![0, 1 / 2, 1 / 2] | .W => ![1 / 4, 1 / 2, 3 / 4]
  | .K => ![3 / 8, 3 / 8, 3 / 4] | .L => ![1 / 2, 1 / 2, 1 / 2] | .U => ![1 / 4, 5 / 8, 5 / 8]
/-- Evaluation of `fccHighSymmetryPoint` at `Gamma`. -/
@[simp] lemma fccHighSymmetryPoint_Gamma : fccHighSymmetryPoint .Gamma = ![0, 0, 0] := by rfl
/-- Evaluation of `fccHighSymmetryPoint` at `X`. -/
@[simp] lemma fccHighSymmetryPoint_X : fccHighSymmetryPoint .X = ![0, 1 / 2, 1 / 2] := by rfl
/-- Evaluation of `fccHighSymmetryPoint` at `W`. -/
@[simp] lemma fccHighSymmetryPoint_W : fccHighSymmetryPoint .W = ![1 / 4, 1 / 2, 3 / 4] := by rfl
/-- Evaluation of `fccHighSymmetryPoint` at `K`. -/
@[simp] lemma fccHighSymmetryPoint_K : fccHighSymmetryPoint .K = ![3 / 8, 3 / 8, 3 / 4] := by rfl
/-- Evaluation of `fccHighSymmetryPoint` at `L`. -/
@[simp] lemma fccHighSymmetryPoint_L : fccHighSymmetryPoint .L = ![1 / 2, 1 / 2, 1 / 2] := by rfl
/-- Evaluation of `fccHighSymmetryPoint` at `U`. -/
@[simp] lemma fccHighSymmetryPoint_U : fccHighSymmetryPoint .U = ![1 / 4, 5 / 8, 5 / 8] := by rfl

/-- Bloch boundary phase `φ_ℓ = 2π κ_ℓ` associated with an FCC high-symmetry point. -/
noncomputable def fccBlochPhase (p : FCCHighSymmetryPoint) (ℓ : Fin 3) : ℝ :=
  2 * Real.pi * fccHighSymmetryPoint p ℓ
/-- Definitional unfolding of `fccBlochPhase`. -/
lemma fccBlochPhase_def (p : FCCHighSymmetryPoint) :
    fccBlochPhase p = fun ℓ ↦ 2 * Real.pi * fccHighSymmetryPoint p ℓ := by rfl
/-- At `Gamma`, all Bloch boundary phases vanish (`fccBlochPhase .Gamma = 0`). -/
@[simp] lemma fccBlochPhase_Gamma : fccBlochPhase .Gamma = 0 := by
  ext ℓ; fin_cases ℓ <;> simp [fccBlochPhase_def]

/-- Center `(1/2, 1/2, 1/2)` of the spherical silicon inclusion in reduced lattice coordinates. -/
noncomputable def fccSphereCenter : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]
/-- Definitional unfolding of `fccSphereCenter`. -/
lemma fccSphereCenter_def : fccSphereCenter = ![1 / 2, 1 / 2, 1 / 2] := by rfl
/-- Normalized radius `R_sph / a₀ = 0.25` of the spherical silicon inclusion. -/
noncomputable def fccSphereRadiusNorm : ℝ := 1 / 4
/-- Definitional unfolding of `fccSphereRadiusNorm`. -/
lemma fccSphereRadiusNorm_def : fccSphereRadiusNorm = 1 / 4 := by rfl

/-- Spherical inclusion membership predicate `‖A_lat(1) (r - r_0)‖₂ ≤ R_sph / a₀` in reduced
lattice coordinates. -/
noncomputable def inFccSphere (r : Fin 3 → ℝ) : Prop :=
  ∑ i : Fin 3, ((fccLatticeMat 1 *ᵥ (r - fccSphereCenter)) i) ^ 2 ≤ fccSphereRadiusNorm ^ 2
/-- Definitional unfolding of `inFccSphere`. -/
lemma inFccSphere_def (r : Fin 3 → ℝ) :
    inFccSphere r ↔
      ∑ i : Fin 3, ((fccLatticeMat 1 *ᵥ (r - fccSphereCenter)) i) ^ 2 ≤
        fccSphereRadiusNorm ^ 2 := by rfl

/-- The unit-cell origin `(0, 0, 0)` lies outside the spherical silicon inclusion. -/
theorem not_inFccSphere_origin : ¬ inFccSphere 0 := by
  rw [inFccSphere_def, fccLatticeMat_def, fccSphereCenter_def, fccSphereRadiusNorm_def]
  simp only [Fin.sum_univ_three, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.zero_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
  norm_num

/-- The sphere center `(1/2, 1/2, 1/2)` lies inside the spherical silicon inclusion. -/
theorem inFccSphere_center : inFccSphere fccSphereCenter := by
  rw [inFccSphere_def, sub_self, Matrix.mulVec_zero, fccSphereRadiusNorm_def]
  simp only [Pi.zero_apply]
  norm_num

/-- Mass density `ρ₁ = 2650 kg/m³` of the low-quartz matrix. -/
noncomputable def lowQuartzDensity : ℝ := 2650
/-- Definitional unfolding of `lowQuartzDensity`. -/
lemma lowQuartzDensity_def : lowQuartzDensity = 2650 := by rfl
/-- Mass density `ρ₂ = 2329 kg/m³` of the silicon inclusion. -/
noncomputable def siliconDensity : ℝ := 2329
/-- Definitional unfolding of `siliconDensity`. -/
lemma siliconDensity_def : siliconDensity = 2329 := by rfl

/-- Anisotropic Voigt stiffness matrix `C^{(1)}` (in GPa) under `[11, 22, 33, 23, 13, 12]`. -/
noncomputable def lowQuartzStiffness : Matrix (Fin 6) (Fin 6) ℝ :=
  !![86.6, 6.9, 13.6, -17.7, 0, 0; 6.9, 86.6, 13.6, 17.7, 0, 0;
     13.6, 13.6, 106.7, 0, 0, 0; -17.7, 17.7, 0, 57.7, 0, 0;
     0, 0, 0, 0, 57.7, -17.7; 0, 0, 0, 0, -17.7, 39.85]
/-- Definitional unfolding of `lowQuartzStiffness`. -/
lemma lowQuartzStiffness_def : lowQuartzStiffness =
    !![86.6, 6.9, 13.6, -17.7, 0, 0; 6.9, 86.6, 13.6, 17.7, 0, 0;
       13.6, 13.6, 106.7, 0, 0, 0; -17.7, 17.7, 0, 57.7, 0, 0;
       0, 0, 0, 0, 57.7, -17.7; 0, 0, 0, 0, -17.7, 39.85] := by rfl
/-- Cubic Voigt stiffness matrix `C^{(2)}` (in GPa) under `[11, 22, 33, 23, 13, 12]`. -/
noncomputable def siliconStiffness : Matrix (Fin 6) (Fin 6) ℝ :=
  !![166.0, 64.0, 64.0, 0, 0, 0; 64.0, 166.0, 64.0, 0, 0, 0;
     64.0, 64.0, 166.0, 0, 0, 0; 0, 0, 0, 79.6, 0, 0;
     0, 0, 0, 0, 79.6, 0; 0, 0, 0, 0, 0, 79.6]
/-- Definitional unfolding of `siliconStiffness`. -/
lemma siliconStiffness_def : siliconStiffness =
    !![166.0, 64.0, 64.0, 0, 0, 0; 64.0, 166.0, 64.0, 0, 0, 0;
       64.0, 64.0, 166.0, 0, 0, 0; 0, 0, 0, 79.6, 0, 0;
       0, 0, 0, 0, 79.6, 0; 0, 0, 0, 0, 0, 79.6] := by rfl
/-- Subpixel-averaged density `ρ(θ) = (1 - θ) ρ₁ + θ ρ₂`. -/
noncomputable def subpixelDensity (θ : ℝ) : ℝ := (1 - θ) * lowQuartzDensity + θ * siliconDensity
/-- Definitional unfolding of `subpixelDensity`. -/
lemma subpixelDensity_def (θ : ℝ) :
    subpixelDensity θ = (1 - θ) * lowQuartzDensity + θ * siliconDensity := by rfl
/-- Subpixel-averaged Voigt stiffness matrix `C(θ) = (1 - θ) C^{(1)} + θ C^{(2)}` (in GPa). -/
noncomputable def subpixelStiffness (θ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (1 - θ) • lowQuartzStiffness + θ • siliconStiffness
/-- Definitional unfolding of `subpixelStiffness`. -/
lemma subpixelStiffness_def (θ : ℝ) :
    subpixelStiffness θ = (1 - θ) • lowQuartzStiffness + θ • siliconStiffness := by rfl
/-- Maximum absolute Voigt stiffness entry across two `6 × 6` constituent matrices. -/
noncomputable def maxStiffnessCoeff (C₁ C₂ : Matrix (Fin 6) (Fin 6) ℝ) : ℝ :=
  max (Finset.univ.sup' Finset.univ_nonempty fun p : Fin 6 × Fin 6 ↦ |C₁ p.1 p.2|)
    (Finset.univ.sup' Finset.univ_nonempty fun p : Fin 6 × Fin 6 ↦ |C₂ p.1 p.2|)
/-- Definitional unfolding of `maxStiffnessCoeff`. -/
lemma maxStiffnessCoeff_def (C₁ C₂ : Matrix (Fin 6) (Fin 6) ℝ) : maxStiffnessCoeff C₁ C₂ = max
    (Finset.univ.sup' Finset.univ_nonempty fun p : Fin 6 × Fin 6 ↦ |C₁ p.1 p.2|)
    (Finset.univ.sup' Finset.univ_nonempty fun p : Fin 6 × Fin 6 ↦ |C₂ p.1 p.2|) := by rfl
/-- Shift-invert and Gamma-deflation parameter `δ = 0.30 * C_max` for the benchmark. -/
noncomputable def shiftRuleDelta : ℝ :=
  (3 / 10 : ℝ) * maxStiffnessCoeff lowQuartzStiffness siliconStiffness
/-- Definitional unfolding of `shiftRuleDelta`. -/
lemma shiftRuleDelta_def :
    shiftRuleDelta = (3 / 10 : ℝ) * maxStiffnessCoeff lowQuartzStiffness siliconStiffness := by
  rfl

/-- Maximum entry magnitude across `lowQuartzStiffness` and `siliconStiffness` equals `166`. -/
theorem maxStiffnessCoeff_fcc_eq :
    maxStiffnessCoeff lowQuartzStiffness siliconStiffness = 166 := by
  rw [maxStiffnessCoeff_def]; refine le_antisymm ?_ ?_
  · refine max_le (Finset.sup'_le _ _ fun ⟨p, q⟩ _ ↦ ?_) (Finset.sup'_le _ _ fun ⟨p, q⟩ _ ↦ ?_)
    · fin_cases p <;> fin_cases q <;> norm_num [lowQuartzStiffness_def]
    · fin_cases p <;> fin_cases q <;> norm_num [siliconStiffness_def]
  · refine le_max_of_le_right ?_
    have h00 : |siliconStiffness 0 0| = 166 := by norm_num [siliconStiffness_def]
    rw [← h00]; exact Finset.le_sup' (fun p : Fin 6 × Fin 6 ↦ |siliconStiffness p.1 p.2|)
      (Finset.mem_univ (0, 0))

/-- Closed-form value `shiftRuleDelta = 49.8` (`249 / 5`). -/
theorem shiftRuleDelta_eq : shiftRuleDelta = 249 / 5 := by
  rw [shiftRuleDelta_def, maxStiffnessCoeff_fcc_eq]; norm_num
/-- Positivity of `shiftRuleDelta`. -/
theorem shiftRuleDelta_pos : 0 < shiftRuleDelta := by rw [shiftRuleDelta_eq]; norm_num

private lemma isHermitian_lowQuartzStiffness : lowQuartzStiffness.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowQuartzStiffness_def]
private lemma isHermitian_siliconStiffness : siliconStiffness.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [siliconStiffness_def]
private lemma lowQuartzStiffness_quadForm_eq (y : Fin 6 → ℝ) :
    y ⬝ᵥ (lowQuartzStiffness *ᵥ y) =
      (577 / 10 : ℝ) * (y 3 - (177 / 577 : ℝ) * (y 0 - y 1)) ^ 2 +
        (3985 / 100 - 177 ^ 2 / 5770 : ℝ) * (y 0 - y 1) ^ 2 +
        (187 / 4 : ℝ) * (y 0 + y 1 + (136 / 4675 * 10 : ℝ) * y 2) ^ 2 +
        (1067 / 10 - 136 ^ 2 / 4675 : ℝ) * y 2 ^ 2 +
        (577 / 10 : ℝ) * (y 4 - (177 / 577 : ℝ) * y 5) ^ 2 +
        (3985 / 100 - 177 ^ 2 / 5770 : ℝ) * y 5 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_six, lowQuartzStiffness_def,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]; norm_num; ring
private lemma siliconStiffness_quadForm_eq (y : Fin 6 → ℝ) :
    y ⬝ᵥ (siliconStiffness *ᵥ y) = 102 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) +
      64 * (y 0 + y 1 + y 2) ^ 2 + (796 / 10 : ℝ) * (y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_six, siliconStiffness_def,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]; norm_num; ring

/-- `lowQuartzStiffness` is positive definite over `ℝ` via explicit sum-of-squares completion. -/
theorem posDef_lowQuartzStiffness : lowQuartzStiffness.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos isHermitian_lowQuartzStiffness fun y hy ↦ ?_
  simp only [star_trivial]; rw [lowQuartzStiffness_quadForm_eq]
  have h1 : 0 ≤ (577 / 10 : ℝ) * (y 3 - (177 / 577 : ℝ) * (y 0 - y 1)) ^ 2 := by positivity
  have hc2 : (0 : ℝ) < 3985 / 100 - 177 ^ 2 / 5770 := by norm_num
  have h2 : 0 ≤ (3985 / 100 - 177 ^ 2 / 5770 : ℝ) * (y 0 - y 1) ^ 2 := by positivity
  have h3 : 0 ≤ (187 / 4 : ℝ) * (y 0 + y 1 + (136 / 4675 * 10 : ℝ) * y 2) ^ 2 := by positivity
  have hc4 : (0 : ℝ) < 1067 / 10 - 136 ^ 2 / 4675 := by norm_num
  have h4 : 0 ≤ (1067 / 10 - 136 ^ 2 / 4675 : ℝ) * y 2 ^ 2 := by positivity
  have h5 : 0 ≤ (577 / 10 : ℝ) * (y 4 - (177 / 577 : ℝ) * y 5) ^ 2 := by positivity
  have h6 : 0 ≤ (3985 / 100 - 177 ^ 2 / 5770 : ℝ) * y 5 ^ 2 := by positivity
  refine lt_of_le_of_ne' (by linarith) fun hzero ↦ hy ?_
  have hz : ∀ a b : ℝ, 0 < a → a * b ^ 2 = 0 → b = 0 :=
    fun a b ha hab ↦ sq_eq_zero_iff.mp ((mul_eq_zero.mp hab).resolve_left ha.ne')
  have hy5 : y 5 = 0 := hz _ _ hc2 (by linarith)
  have hy4 : y 4 = 0 := by
    have h45 := hz _ _ (by norm_num) (show (577 / 10 : ℝ) * (y 4 - (177 / 577 : ℝ) * y 5) ^ 2 = 0
      by linarith); linarith
  have hy2 : y 2 = 0 := hz _ _ hc4 (by linarith)
  have hy_sub : y 0 - y 1 = 0 := hz _ _ hc2 (by linarith)
  have hy_add : y 0 + y 1 = 0 := by
    have h012 := hz _ _ (by norm_num) (show (187 / 4 : ℝ) * (y 0 + y 1 +
      (136 / 4675 * 10 : ℝ) * y 2) ^ 2 = 0 by linarith); linarith
  have hy0 : y 0 = 0 := by linarith
  have hy1 : y 1 = 0 := by linarith
  have hy3 : y 3 = 0 := by
    have h301 := hz _ _ (by norm_num) (show (577 / 10 : ℝ) * (y 3 -
      (177 / 577 : ℝ) * (y 0 - y 1)) ^ 2 = 0 by linarith); linarith
  ext i; fin_cases i <;> assumption

/-- `siliconStiffness` is positive definite over `ℝ`. -/
theorem posDef_siliconStiffness : siliconStiffness.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos isHermitian_siliconStiffness fun y hy ↦ ?_
  simp only [star_trivial]; rw [siliconStiffness_quadForm_eq]
  have hnn : 0 ≤ 102 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) + 64 * (y 0 + y 1 + y 2) ^ 2 +
      (796 / 10 : ℝ) * (y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2) := by positivity
  refine lt_of_le_of_ne' hnn fun hzero ↦ hy ?_
  have hy0 : y 0 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hy1 : y 1 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hy2 : y 2 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hy3 : y 3 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hy4 : y 4 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hy5 : y 5 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  ext i; fin_cases i <;> assumption

/-- Lifting a real positive-definite matrix to `ℂ` via `Matrix.map Complex.ofReal` preserves
positive definiteness. -/
theorem posDef_map_ofReal {ι : Type*} [Finite ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (A.map Complex.ofReal).PosDef := by
  have := Fintype.ofFinite ι
  have hH : (A.map Complex.ofReal).IsHermitian := by
    ext i j; simpa [Matrix.conjTranspose_apply, Matrix.map_apply] using
      congr_fun (congr_fun hA.isHermitian.eq i) j
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun z hz ↦ ?_
  let x : ι → ℝ := fun i ↦ (z i).re; let y : ι → ℝ := fun i ↦ (z i).im
  have hconj : star (star z ⬝ᵥ ((A.map Complex.ofReal) *ᵥ z)) =
      star z ⬝ᵥ ((A.map Complex.ofReal) *ᵥ z) := by
    rw [← star_dotProduct, star_mulVec, hH.eq, ← dotProduct_mulVec]
  have hreal : star z ⬝ᵥ ((A.map Complex.ofReal) *ᵥ z) =
      ((Complex.re (star z ⬝ᵥ ((A.map Complex.ofReal) *ᵥ z)) : ℝ) : ℂ) := by
    have him := congr_arg Complex.im hconj; simp only [Complex.star_def, Complex.conj_im] at him
    exact Complex.ext rfl (by simp only [Complex.ofReal_im]; linarith)
  have hre : Complex.re (star z ⬝ᵥ ((A.map Complex.ofReal) *ᵥ z)) =
      x ⬝ᵥ (A *ᵥ x) + y ⬝ᵥ (A *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum, Pi.star_apply,
      Matrix.map_apply, x, y]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [hreal, hre, Complex.zero_lt_real]
  have hx_nn : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
    simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg x
  have hy_nn : 0 ≤ y ⬝ᵥ (A *ᵥ y) := by
    simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg y
  by_cases hx0 : x = 0
  · have hy0 : y ≠ 0 := fun hy0 ↦ hz (funext fun i ↦
      Complex.ext (congr_fun hx0 i) (congr_fun hy0 i))
    linarith [show 0 < y ⬝ᵥ (A *ᵥ y) by simpa [star_trivial] using hA.dotProduct_mulVec_pos hy0]
  · linarith [show 0 < x ⬝ᵥ (A *ᵥ x) by simpa [star_trivial] using hA.dotProduct_mulVec_pos hx0]

/-- `lowQuartzStiffness` lifted to `ℂ` is positive definite. -/
theorem posDef_lowQuartzStiffness_complex : (lowQuartzStiffness.map Complex.ofReal).PosDef :=
  posDef_map_ofReal posDef_lowQuartzStiffness
/-- `siliconStiffness` lifted to `ℂ` is positive definite. -/
theorem posDef_siliconStiffness_complex : (siliconStiffness.map Complex.ofReal).PosDef :=
  posDef_map_ofReal posDef_siliconStiffness

/-- Convex subpixel averaging `subpixelStiffness θ` is `PosDef` over `ℝ` for `θ ∈ [0, 1]`. -/
theorem posDef_subpixelStiffness {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    (subpixelStiffness θ).PosDef := by
  rw [subpixelStiffness_def]; rcases hθ with ⟨h0, h1⟩
  by_cases hθ0 : θ = 0
  · rw [hθ0, sub_zero, one_smul, zero_smul, add_zero]; exact posDef_lowQuartzStiffness
  · by_cases hθ1 : θ = 1
    · rw [hθ1, sub_self, zero_smul, one_smul, zero_add]; exact posDef_siliconStiffness
    · exact (posDef_lowQuartzStiffness.smul (sub_pos.mpr (lt_of_le_of_ne h1 hθ1))).add
        (posDef_siliconStiffness.smul (lt_of_le_of_ne h0 (Ne.symm hθ0)))
/-- Convex subpixel averaging `subpixelStiffness θ` lifted to `ℂ` is `PosDef` for `θ ∈ [0, 1]`. -/
theorem posDef_subpixelStiffness_complex {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    ((subpixelStiffness θ).map Complex.ofReal).PosDef :=
  posDef_map_ofReal (posDef_subpixelStiffness hθ)
/-- Subpixel-averaged density `subpixelDensity θ` is strictly positive for all `θ ∈ [0, 1]`. -/
theorem subpixelDensity_pos {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) : 0 < subpixelDensity θ := by
  rw [subpixelDensity_def, lowQuartzDensity_def, siliconDensity_def]
  rcases hθ with ⟨h0, h1⟩; linarith

/-- Nodewise local Voigt stiffness matrix assembled from local `6 × 6` real blocks `C_node`. -/
noncomputable def nodewiseStiffMat (n₁ n₂ n₃ : ℕ)
    (C_node : Grid3D n₁ n₂ n₃ → Matrix (Fin 6) (Fin 6) ℝ) :
    Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then ((C_node p.2 p.1 q.1 : ℝ) : ℂ) else 0
/-- Definitional unfolding of `nodewiseStiffMat`. -/
lemma nodewiseStiffMat_def (n₁ n₂ n₃ : ℕ)
    (C_node : Grid3D n₁ n₂ n₃ → Matrix (Fin 6) (Fin 6) ℝ) : nodewiseStiffMat n₁ n₂ n₃ C_node =
    Matrix.of fun p q ↦ if p.2 = q.2 then ((C_node p.2 p.1 q.1 : ℝ) : ℂ) else 0 := by rfl
/-- Entrywise evaluation of `nodewiseStiffMat`. -/
@[simp] lemma nodewiseStiffMat_apply (n₁ n₂ n₃ : ℕ)
    (C_node : Grid3D n₁ n₂ n₃ → Matrix (Fin 6) (Fin 6) ℝ) (a b : Fin 6) (x y : Grid3D n₁ n₂ n₃) :
    nodewiseStiffMat n₁ n₂ n₃ C_node (a, x) (b, y) =
      if x = y then ((C_node x a b : ℝ) : ℂ) else 0 := by rfl

/-- Nodewise local diagonal mass matrix assembled from a spatially varying density `rho_node`. -/
noncomputable def nodewiseMassMat (n₁ n₂ n₃ : ℕ) (rho_node : Grid3D n₁ n₂ n₃ → ℝ) :
    Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ :=
  Matrix.diagonal fun p ↦ (rho_node p.2 : ℂ)
/-- Definitional unfolding of `nodewiseMassMat`. -/
lemma nodewiseMassMat_def (n₁ n₂ n₃ : ℕ) (rho_node : Grid3D n₁ n₂ n₃ → ℝ) :
    nodewiseMassMat n₁ n₂ n₃ rho_node = Matrix.diagonal fun p ↦ (rho_node p.2 : ℂ) := by rfl

/-- `nodewiseStiffMat` is nodewise local (`IsNodewiseLocal`). -/
theorem isNodewiseLocal_nodewiseStiffMat (n₁ n₂ n₃ : ℕ)
    (C_node : Grid3D n₁ n₂ n₃ → Matrix (Fin 6) (Fin 6) ℝ) :
    IsNodewiseLocal (nodewiseStiffMat n₁ n₂ n₃ C_node) := by
  rw [isNodewiseLocal_iff]; intro a b x y hxy; simp [hxy]
/-- `nodewiseMassMat` is nodewise local (`IsNodewiseLocal`). -/
theorem isNodewiseLocal_nodewiseMassMat (n₁ n₂ n₃ : ℕ) (rho_node : Grid3D n₁ n₂ n₃ → ℝ) :
    IsNodewiseLocal (nodewiseMassMat n₁ n₂ n₃ rho_node) := by
  rw [isNodewiseLocal_iff]; intro a b x y hxy
  rw [nodewiseMassMat_def, Matrix.diagonal_apply]
  have hne : (a, x) ≠ (b, y) := fun h ↦ hxy (congr_arg Prod.snd h); simp [hne]

/-- `nodewiseStiffMat` is `PosDef` whenever every local Voigt matrix `C_node x` is `PosDef`. -/
theorem posDef_nodewiseStiffMat (n₁ n₂ n₃ : ℕ)
    {C_node : Grid3D n₁ n₂ n₃ → Matrix (Fin 6) (Fin 6) ℝ} (hC : ∀ x, (C_node x).PosDef) :
    (nodewiseStiffMat n₁ n₂ n₃ C_node).PosDef := by
  have hC_cplx : ∀ x, ((C_node x).map Complex.ofReal).PosDef := fun x ↦ posDef_map_ofReal (hC x)
  have hH : (nodewiseStiffMat n₁ n₂ n₃ C_node).IsHermitian := by
    ext ⟨a, x⟩ ⟨b, y⟩; simp only [Matrix.conjTranspose_apply, nodewiseStiffMat_apply]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]; congr 1
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun (hC x).isHermitian.eq a) b
    · simp [hxy, Ne.symm hxy]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_
  have hsum : star v ⬝ᵥ (nodewiseStiffMat n₁ n₂ n₃ C_node *ᵥ v) = ∑ x : Grid3D n₁ n₂ n₃,
      star (fun a ↦ v (a, x)) ⬝ᵥ (((C_node x).map Complex.ofReal) *ᵥ (fun a ↦ v (a, x))) := by
    calc star v ⬝ᵥ (nodewiseStiffMat n₁ n₂ n₃ C_node *ᵥ v)
        = ∑ a : Fin 6, ∑ x : Grid3D n₁ n₂ n₃, star (v (a, x)) * ∑ b : Fin 6,
            ∑ y : Grid3D n₁ n₂ n₃, nodewiseStiffMat n₁ n₂ n₃ C_node (a, x) (b, y) * v (b, y) := by
          simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply]
      _ = ∑ x : Grid3D n₁ n₂ n₃, ∑ a : Fin 6,
            star (v (a, x)) * ∑ b : Fin 6, ((C_node x a b : ℝ) : ℂ) * v (b, x) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl
            fun a _ ↦ ?_; congr 1
          rw [Finset.sum_comm, Finset.sum_eq_single x (fun y _ hyx ↦ Finset.sum_eq_zero fun b _ ↦
            by simp [nodewiseStiffMat_apply, Ne.symm hyx])
            (fun hx ↦ absurd (Finset.mem_univ x) hx)]
          exact Finset.sum_congr rfl fun b _ ↦ by simp [nodewiseStiffMat_apply]
      _ = ∑ x : Grid3D n₁ n₂ n₃, star (fun a ↦ v (a, x)) ⬝ᵥ
            (((C_node x).map Complex.ofReal) *ᵥ (fun a ↦ v (a, x))) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply]
  rw [hsum]
  have hex : ∃ x₀ : Grid3D n₁ n₂ n₃, (fun a ↦ v (a, x₀)) ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hv (funext fun ⟨a, x⟩ ↦ congr_fun (hnone x) a)
  rcases hex with ⟨x₀, hx₀⟩
  exact Finset.sum_pos' (fun x _ ↦ (hC_cplx x).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨x₀, Finset.mem_univ x₀, (hC_cplx x₀).dotProduct_mulVec_pos hx₀⟩

/-- `nodewiseMassMat` is positive definite whenever `0 < rho_node x` at every grid node `x`. -/
theorem posDef_nodewiseMassMat (n₁ n₂ n₃ : ℕ) {rho_node : Grid3D n₁ n₂ n₃ → ℝ}
    (hrho : ∀ x, 0 < rho_node x) : (nodewiseMassMat n₁ n₂ n₃ rho_node).PosDef := by
  rw [nodewiseMassMat_def, Matrix.posDef_diagonal_iff]
  intro p; exact Complex.zero_lt_real.mpr (hrho p.2)

/-- SI unit conversion factor `10^9` from GPa to Pa. -/
noncomputable def gpaToPa : ℝ := 10 ^ 9
/-- Definitional unfolding of `gpaToPa`. -/
lemma gpaToPa_def : gpaToPa = 10 ^ 9 := by rfl
/-- Assembled SI-unit two-phase FCC subpixel stiffness matrix `C_h`. -/
noncomputable def fccTwoPhaseStiffMat (n₁ n₂ n₃ : ℕ) (θ : Grid3D n₁ n₂ n₃ → ℝ) :
    Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ :=
  nodewiseStiffMat n₁ n₂ n₃ (fun x ↦ gpaToPa • subpixelStiffness (θ x))
/-- Definitional unfolding of `fccTwoPhaseStiffMat`. -/
lemma fccTwoPhaseStiffMat_def (n₁ n₂ n₃ : ℕ) (θ : Grid3D n₁ n₂ n₃ → ℝ) :
    fccTwoPhaseStiffMat n₁ n₂ n₃ θ =
      nodewiseStiffMat n₁ n₂ n₃ (fun x ↦ gpaToPa • subpixelStiffness (θ x)) := by rfl
/-- Assembled two-phase FCC subpixel mass matrix `M_h`. -/
noncomputable def fccTwoPhaseMassMat (n₁ n₂ n₃ : ℕ) (θ : Grid3D n₁ n₂ n₃ → ℝ) :
    Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ :=
  nodewiseMassMat n₁ n₂ n₃ (fun x ↦ subpixelDensity (θ x))
/-- Definitional unfolding of `fccTwoPhaseMassMat`. -/
lemma fccTwoPhaseMassMat_def (n₁ n₂ n₃ : ℕ) (θ : Grid3D n₁ n₂ n₃ → ℝ) :
    fccTwoPhaseMassMat n₁ n₂ n₃ θ =
      nodewiseMassMat n₁ n₂ n₃ (fun x ↦ subpixelDensity (θ x)) := by rfl

/-- `fccTwoPhaseStiffMat` is nodewise local. -/
theorem isNodewiseLocal_fccTwoPhaseStiffMat (n₁ n₂ n₃ : ℕ) (θ : Grid3D n₁ n₂ n₃ → ℝ) :
    IsNodewiseLocal (fccTwoPhaseStiffMat n₁ n₂ n₃ θ) :=
  isNodewiseLocal_nodewiseStiffMat n₁ n₂ n₃ _
/-- `fccTwoPhaseMassMat` is nodewise local. -/
theorem isNodewiseLocal_fccTwoPhaseMassMat (n₁ n₂ n₃ : ℕ) (θ : Grid3D n₁ n₂ n₃ → ℝ) :
    IsNodewiseLocal (fccTwoPhaseMassMat n₁ n₂ n₃ θ) :=
  isNodewiseLocal_nodewiseMassMat n₁ n₂ n₃ _
/-- `fccTwoPhaseStiffMat` is positive definite whenever `θ x ∈ [0, 1]` at every grid node `x`. -/
theorem posDef_fccTwoPhaseStiffMat (n₁ n₂ n₃ : ℕ) {θ : Grid3D n₁ n₂ n₃ → ℝ}
    (hθ : ∀ x, θ x ∈ Set.Icc 0 1) : (fccTwoPhaseStiffMat n₁ n₂ n₃ θ).PosDef := by
  rw [fccTwoPhaseStiffMat_def]; exact posDef_nodewiseStiffMat n₁ n₂ n₃ fun x ↦
    (posDef_subpixelStiffness (hθ x)).smul (by rw [gpaToPa_def]; positivity)
/-- `fccTwoPhaseMassMat` is positive definite whenever `θ x ∈ [0, 1]` at every grid node `x`. -/
theorem posDef_fccTwoPhaseMassMat (n₁ n₂ n₃ : ℕ) {θ : Grid3D n₁ n₂ n₃ → ℝ}
    (hθ : ∀ x, θ x ∈ Set.Icc 0 1) : (fccTwoPhaseMassMat n₁ n₂ n₃ θ).PosDef := by
  rw [fccTwoPhaseMassMat_def]
  exact posDef_nodewiseMassMat n₁ n₂ n₃ fun x ↦ subpixelDensity_pos (hθ x)

end Papers.arxiv_2606_03599
