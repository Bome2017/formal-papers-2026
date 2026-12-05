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

public import Papers.arxiv_2602_20757.EntropyAndSymmetrization
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flux Derivatives, Non-Conservative Equivalence, and Orthogonality

Formalization of the flux Fréchet derivatives, the exact equivalence between the conservative
GLM-CGL PDE `\eqref{eq:glm_cgl_con}` and its Appendix B non-conservative reformulation
`\eqref{eq:glm_cgl_ref_noncons}`, and the non-conservative entropy orthogonality
`V(U)^T η_{NC} = 0` (`cas-sc-main.tex:398-482`) under standard Lean axioms.

## Main declarations

* Magnetic and anisotropy derivatives: `hasFDerivAt_magSq`, `hasFDerivAt_magNorm`,
  `hasFDerivAt_unitBX`, `hasFDerivAt_unitBY`, `hasFDerivAt_unitBZ`, `hasFDerivAt_deltaP`.
* Non-conservative flux-difference vectors `ncEtaCgl` and `ncEtaNC`, Appendix B chain-rule
  identities `hasDerivAt_deltaPFluxX_comp`, `hasDerivAt_deltaPFluxY_comp`,
  `ncMatX_mulVec_add_ncMatY_mulVec_eq_ncEtaNC`, and orthogonality `entropyVar_dot_ncEtaNC`.
* Conservative flux derivatives `hasFDerivAt_fluxX`, `hasFDerivAt_fluxY`, `differentiableAt_fluxX`,
  `differentiableAt_fluxY`, `fderiv_fluxX_apply`, `fderiv_fluxY_apply`, and PDE equivalence
  `SatisfiesGlmCglCon`, `SatisfiesGlmCglRefNoncons`, `satisfiesGlmCglCon_iff_refNoncons`.

## Source correspondence

* `cas-sc-main.tex` (`arXiv:2602.20757v2`):
  Section 3 (`\eqref{eq:glm_cgl_con}`, `\eqref{eq:glm_cgl_noncon}`,
  `\eqref{eq:glm_cgl_ref_noncons}`) and Appendix B (`\label{NC_CGL_Matrices}`).
-/

public section

namespace Papers.arxiv_2602_20757

open scoped Matrix Topology

section MagneticAndDeltaPDerivs

/-- Fréchet derivative of `magSq` on `Fin 10 → ℝ`. -/
theorem hasFDerivAt_magSq (U : Fin 10 → ℝ) :
    HasFDerivAt magSq
      ((2 * U 6) • projCLM 6 + (2 * U 7) • projCLM 7 + (2 * U 8) • projCLM 8) U := by
  have h6 := (hasFDerivAt_proj 6 U).pow 2
  have h7 := (hasFDerivAt_proj 7 U).pow 2
  have h8 := (hasFDerivAt_proj 8 U).pow 2
  refine (((h6.add h7).add h8).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
  · simp [magSq_apply]
  · ext v; simp

/-- Fréchet derivative of `magNorm` whenever `0 < magSq U`. -/
theorem hasFDerivAt_magNorm {U : Fin 10 → ℝ} (hB : 0 < magSq U) :
    HasFDerivAt magNorm
      ((1 / (2 * magNorm U)) •
        ((2 * U 6) • projCLM 6 + (2 * U 7) • projCLM 7 + (2 * U 8) • projCLM 8)) U := by
  have hsqrt := (hasFDerivAt_magSq U).sqrt hB.ne'
  refine (hsqrt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
  · simp only [magNorm_apply, magSq_apply]
  · ext v
    simp [magNorm_apply, div_eq_mul_inv]

/-- Fréchet derivative of `unitBX` whenever `0 < magSq U`. -/
theorem hasFDerivAt_unitBX {U : Fin 10 → ℝ} (hB : 0 < magSq U) :
    HasFDerivAt unitBX
      (((1 - unitBX U ^ 2) / magNorm U) • projCLM 6 -
        (unitBX U * unitBY U / magNorm U) • projCLM 7 -
        (unitBX U * unitBZ U / magNorm U) • projCLM 8) U := by
  have hbn : magNorm U ≠ 0 := by
    rw [magNorm_apply, ← magSq_apply]
    exact (Real.sqrt_pos.mpr hB).ne'
  have hdiv := hasFDerivAt_div_real (hasFDerivAt_proj 6 U) (hasFDerivAt_magNorm hB) hbn
  refine (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
  · rw [unitBX_apply]
  · ext v
    have hb6 := magX_eq_unit hbn
    have hb7 := magY_eq_unit hbn
    have hb8 := magZ_eq_unit hbn
    simp only [sub_apply, add_apply, smul_apply, projCLM_apply, smul_eq_mul]
    rw [hb6, hb7, hb8]
    field_simp [hbn]
    ring

/-- Fréchet derivative of `unitBY` whenever `0 < magSq U`. -/
theorem hasFDerivAt_unitBY {U : Fin 10 → ℝ} (hB : 0 < magSq U) :
    HasFDerivAt unitBY
      (-((unitBX U * unitBY U / magNorm U) • projCLM 6) +
        ((1 - unitBY U ^ 2) / magNorm U) • projCLM 7 -
        (unitBY U * unitBZ U / magNorm U) • projCLM 8) U := by
  have hbn : magNorm U ≠ 0 := by
    rw [magNorm_apply, ← magSq_apply]
    exact (Real.sqrt_pos.mpr hB).ne'
  have hdiv := hasFDerivAt_div_real (hasFDerivAt_proj 7 U) (hasFDerivAt_magNorm hB) hbn
  refine (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
  · rw [unitBY_apply]
  · ext v
    have hb6 := magX_eq_unit hbn
    have hb7 := magY_eq_unit hbn
    have hb8 := magZ_eq_unit hbn
    simp only [sub_apply, add_apply, neg_apply, smul_apply, projCLM_apply, smul_eq_mul]
    rw [hb6, hb7, hb8]
    field_simp [hbn]
    ring

/-- Fréchet derivative of `unitBZ` whenever `0 < magSq U`. -/
theorem hasFDerivAt_unitBZ {U : Fin 10 → ℝ} (hB : 0 < magSq U) :
    HasFDerivAt unitBZ
      (-((unitBX U * unitBZ U / magNorm U) • projCLM 6) -
        (unitBY U * unitBZ U / magNorm U) • projCLM 7 +
        ((1 - unitBZ U ^ 2) / magNorm U) • projCLM 8) U := by
  have hbn : magNorm U ≠ 0 := by
    rw [magNorm_apply, ← magSq_apply]
    exact (Real.sqrt_pos.mpr hB).ne'
  have hdiv := hasFDerivAt_div_real (hasFDerivAt_proj 8 U) (hasFDerivAt_magNorm hB) hbn
  refine (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
  · rw [unitBZ_apply]
  · ext v
    have hb6 := magX_eq_unit hbn
    have hb7 := magY_eq_unit hbn
    have hb8 := magZ_eq_unit hbn
    simp only [sub_apply, add_apply, neg_apply, smul_apply, projCLM_apply, smul_eq_mul]
    rw [hb6, hb7, hb8]
    field_simp [hbn]
    ring

/-- Fréchet derivative of `deltaP` whenever `U 0 ≠ 0`. -/
theorem hasFDerivAt_deltaP {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) :
    HasFDerivAt deltaP (projCLM 4 - dotProductCLM (pPerpGrad U)) U := by
  refine ((hasFDerivAt_proj 4 U).sub (hasFDerivAt_pPerp hρ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun V ↦ ?_)
  simp [deltaP_apply]

end MagneticAndDeltaPDerivs

section NonConservativeEquivalence

/-- CGL non-conservative source vector `η_{cgl}` in 2D (`cas-sc-main.tex:319-326`). -/
noncomputable def ncEtaCgl (U : ℝ → ℝ → Fin 10 → ℝ) (x y : ℝ) : Fin 10 → ℝ := fun i ↦
  match i.1 with
  | 4 => -2 * U x y 4 *
      (unitBX (U x y) * (unitBX (U x y) * deriv (fun ξ ↦ vx (U ξ y)) x +
        unitBY (U x y) * deriv (fun ξ ↦ vy (U ξ y)) x +
        unitBZ (U x y) * deriv (fun ξ ↦ vz (U ξ y)) x) +
       unitBY (U x y) * (unitBX (U x y) * deriv (fun η ↦ vx (U x η)) y +
        unitBY (U x y) * deriv (fun η ↦ vy (U x η)) y +
        unitBZ (U x y) * deriv (fun η ↦ vz (U x η)) y))
  | _ => 0

theorem ncEtaCgl_def (U : ℝ → ℝ → Fin 10 → ℝ) (x y : ℝ) :
    ncEtaCgl U x y = fun i ↦
      match i.1 with
      | 4 => -2 * U x y 4 *
          (unitBX (U x y) * (unitBX (U x y) * deriv (fun ξ ↦ vx (U ξ y)) x +
            unitBY (U x y) * deriv (fun ξ ↦ vy (U ξ y)) x +
            unitBZ (U x y) * deriv (fun ξ ↦ vz (U ξ y)) x) +
           unitBY (U x y) * (unitBX (U x y) * deriv (fun η ↦ vx (U x η)) y +
            unitBY (U x y) * deriv (fun η ↦ vy (U x η)) y +
            unitBZ (U x y) * deriv (fun η ↦ vz (U x η)) y))
      | _ => 0 := by rfl

@[simp] theorem ncEtaCgl_apply (U : ℝ → ℝ → Fin 10 → ℝ) (x y : ℝ) (i : Fin 10) :
    ncEtaCgl U x y i =
      match i.1 with
      | 4 => -2 * U x y 4 *
          (unitBX (U x y) * (unitBX (U x y) * deriv (fun ξ ↦ vx (U ξ y)) x +
            unitBY (U x y) * deriv (fun ξ ↦ vy (U ξ y)) x +
            unitBZ (U x y) * deriv (fun ξ ↦ vz (U ξ y)) x) +
           unitBY (U x y) * (unitBX (U x y) * deriv (fun η ↦ vx (U x η)) y +
            unitBY (U x y) * deriv (fun η ↦ vy (U x η)) y +
            unitBZ (U x y) * deriv (fun η ↦ vz (U x η)) y))
      | _ => 0 := by rfl

/-- Non-conservative vector `η_{NC}` in 2D (`cas-sc-main.tex:422-429`). -/
noncomputable def ncEtaNC (U : ℝ → ℝ → Fin 10 → ℝ) (x y : ℝ) : Fin 10 → ℝ := fun i ↦
  match i.1 with
  | 1 => deriv (fun ξ ↦ deltaPFluxX (U ξ y) 1) x + deriv (fun η ↦ deltaPFluxY (U x η) 1) y
  | 2 => deriv (fun ξ ↦ deltaPFluxX (U ξ y) 2) x + deriv (fun η ↦ deltaPFluxY (U x η) 2) y
  | 3 => deriv (fun ξ ↦ deltaPFluxX (U ξ y) 3) x + deriv (fun η ↦ deltaPFluxY (U x η) 3) y
  | 4 => -ncEtaCgl U x y 4
  | 5 => deriv (fun ξ ↦ deltaPFluxX (U ξ y) 5) x + deriv (fun η ↦ deltaPFluxY (U x η) 5) y
  | _ => 0

theorem ncEtaNC_def (U : ℝ → ℝ → Fin 10 → ℝ) (x y : ℝ) :
    ncEtaNC U x y = fun i ↦
      match i.1 with
      | 1 => deriv (fun ξ ↦ deltaPFluxX (U ξ y) 1) x + deriv (fun η ↦ deltaPFluxY (U x η) 1) y
      | 2 => deriv (fun ξ ↦ deltaPFluxX (U ξ y) 2) x + deriv (fun η ↦ deltaPFluxY (U x η) 2) y
      | 3 => deriv (fun ξ ↦ deltaPFluxX (U ξ y) 3) x + deriv (fun η ↦ deltaPFluxY (U x η) 3) y
      | 4 => -ncEtaCgl U x y 4
      | 5 => deriv (fun ξ ↦ deltaPFluxX (U ξ y) 5) x + deriv (fun η ↦ deltaPFluxY (U x η) 5) y
      | _ => 0 := by rfl

@[simp] theorem ncEtaNC_apply (U : ℝ → ℝ → Fin 10 → ℝ) (x y : ℝ) (i : Fin 10) :
    ncEtaNC U x y i =
      match i.1 with
      | 1 => deriv (fun ξ ↦ deltaPFluxX (U ξ y) 1) x + deriv (fun η ↦ deltaPFluxY (U x η) 1) y
      | 2 => deriv (fun ξ ↦ deltaPFluxX (U ξ y) 2) x + deriv (fun η ↦ deltaPFluxY (U x η) 2) y
      | 3 => deriv (fun ξ ↦ deltaPFluxX (U ξ y) 3) x + deriv (fun η ↦ deltaPFluxY (U x η) 3) y
      | 4 => -ncEtaCgl U x y 4
      | 5 => deriv (fun ξ ↦ deltaPFluxX (U ξ y) 5) x + deriv (fun η ↦ deltaPFluxY (U x η) 5) y
      | _ => 0 := by rfl

private lemma fin10_val_3 : ((3 : Fin 10) : ℕ) = 3 := rfl
private lemma fin10_val_4 : ((4 : Fin 10) : ℕ) = 4 := rfl
private lemma fin10_val_5 : ((5 : Fin 10) : ℕ) = 5 := rfl
private lemma fin10_val_6 : ((6 : Fin 10) : ℕ) = 6 := rfl
private lemma fin10_val_7 : ((7 : Fin 10) : ℕ) = 7 := rfl
private lemma fin10_val_8 : ((8 : Fin 10) : ℕ) = 8 := rfl
private lemma fin10_val_9 : ((9 : Fin 10) : ℕ) = 9 := rfl

private lemma dotProductCLM_pPerpGrad (U v : Fin 10 → ℝ) :
    dotProductCLM (pPerpGrad U) v =
      (velSq U / 2) * v 0 - vx U * v 1 - vy U * v 2 - vz U * v 3 - (1 / 2 : ℝ) * v 4 +
        v 5 - U 6 * v 6 - U 7 * v 7 - U 8 * v 8 - U 9 * v 9 := by
  simp only [dotProductCLM_apply, dotProduct, sum_fin10, pPerpGrad_zero, pPerpGrad_one,
    pPerpGrad_two, pPerpGrad_three, pPerpGrad_four, pPerpGrad_five, pPerpGrad_six,
    pPerpGrad_seven, pPerpGrad_eight, pPerpGrad_nine]
  ring

private lemma ncMatX_mulVec_one (U v : Fin 10 → ℝ) :
    (ncMatX U *ᵥ v) 1 =
      let bx := unitBX U; let by_ := unitBY U; let bz := unitBZ U; let bn := magNorm U
      let dp := deltaP U; let vs := velSq U
      (-bx ^ 2 * vs / 2) * v 0 + (bx ^ 2 * vx U) * v 1 + (bx ^ 2 * vy U) * v 2 +
        (bx ^ 2 * vz U) * v 3 + (3 / 2 * bx ^ 2) * v 4 + (-bx ^ 2) * v 5 +
        (bx ^ 2 * U 6 + 2 * ncGamma U bx * bx / bn) * v 6 +
        (bx ^ 2 * U 7 - 2 * dp * by_ * bx ^ 2 / bn) * v 7 +
        (bx ^ 2 * U 8 - 2 * dp * bz * bx ^ 2 / bn) * v 8 + (bx ^ 2 * U 9) * v 9 := by
  simp only [Matrix.mulVec, dotProduct, sum_fin10, ncMatX_def, Matrix.of_apply]
  rfl

private lemma ncMatX_mulVec_two (U v : Fin 10 → ℝ) :
    (ncMatX U *ᵥ v) 2 =
      let bx := unitBX U; let by_ := unitBY U; let bz := unitBZ U; let bn := magNorm U
      let dp := deltaP U; let vs := velSq U
      (-bx * by_ * vs / 2) * v 0 + (bx * by_ * vx U) * v 1 + (bx * by_ * vy U) * v 2 +
        (bx * by_ * vz U) * v 3 + (3 / 2 * bx * by_) * v 4 + (-bx * by_) * v 5 +
        (bx * by_ * U 6 + (ncGamma U bx * by_ - dp * by_ * bx ^ 2) / bn) * v 6 +
        (bx * by_ * U 7 + (ncGamma U by_ * bx - dp * bx * by_ ^ 2) / bn) * v 7 +
        (bx * by_ * U 8 - 2 * dp * bx * by_ * bz / bn) * v 8 + (bx * by_ * U 9) * v 9 := by
  simp only [Matrix.mulVec, dotProduct, sum_fin10, ncMatX_def, Matrix.of_apply]
  rfl

private lemma ncMatX_mulVec_three (U v : Fin 10 → ℝ) :
    (ncMatX U *ᵥ v) 3 =
      let bx := unitBX U; let by_ := unitBY U; let bz := unitBZ U; let bn := magNorm U
      let dp := deltaP U; let vs := velSq U
      (-bx * bz * vs / 2) * v 0 + (bx * bz * vx U) * v 1 + (bx * bz * vy U) * v 2 +
        (bx * bz * vz U) * v 3 + (3 / 2 * bx * bz) * v 4 + (-bx * bz) * v 5 +
        (bx * bz * U 6 + (ncGamma U bx * bz - dp * bz * bx ^ 2) / bn) * v 6 +
        (bx * bz * U 7 - 2 * dp * bx * by_ * bz / bn) * v 7 +
        (bx * bz * U 8 + (ncGamma U bz * bx - dp * bx * bz ^ 2) / bn) * v 8 +
        (bx * bz * U 9) * v 9 := by
  simp only [Matrix.mulVec, dotProduct, sum_fin10, ncMatX_def, Matrix.of_apply]
  rfl

private lemma ncMatX_mulVec_four (U v : Fin 10 → ℝ) :
    (ncMatX U *ᵥ v) 4 =
      let bx := unitBX U; let by_ := unitBY U; let bz := unitBZ U
      let bdv := bx * vx U + by_ * vy U + bz * vz U
      (-(2 * U 4 * bx / U 0) * bdv) * v 0 + ((2 * U 4 * bx / U 0) * bx) * v 1 +
        ((2 * U 4 * bx / U 0) * by_) * v 2 + ((2 * U 4 * bx / U 0) * bz) * v 3 := by
  simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, ncMatX_def, Matrix.of_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3, fin10_val_4, fin10_val_5,
    fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9]
  ring

private lemma ncMatX_mulVec_five (U v : Fin 10 → ℝ) :
    (ncMatX U *ᵥ v) 5 =
      let bx := unitBX U; let dp := deltaP U; let vs := velSq U; let bv := vDotUnitB U
      (-bx * bv * vs / 2 - dp * bx * bv / U 0) * v 0 +
        (bx * bv * vx U + dp * bx ^ 2 / U 0) * v 1 +
        (bx * bv * vy U + dp * bx * unitBY U / U 0) * v 2 +
        (bx * bv * vz U + dp * bx * unitBZ U / U 0) * v 3 +
        (3 / 2 * bx * bv) * v 4 + (-bx * bv) * v 5 +
        (bx * bv * U 6 + ncTheta1X U) * v 6 + (bx * bv * U 7 + ncTheta2X U) * v 7 +
        (bx * bv * U 8 + ncTheta3X U) * v 8 + (bx * bv * U 9) * v 9 := by
  simp only [Matrix.mulVec, dotProduct, sum_fin10, ncMatX_def, Matrix.of_apply]
  rfl

private lemma ncMatY_mulVec_one (U v : Fin 10 → ℝ) :
    (ncMatY U *ᵥ v) 1 =
      let bx := unitBX U; let by_ := unitBY U; let bz := unitBZ U; let bn := magNorm U
      let dp := deltaP U; let vs := velSq U
      (-bx * by_ * vs / 2) * v 0 + (bx * by_ * vx U) * v 1 + (bx * by_ * vy U) * v 2 +
        (bx * by_ * vz U) * v 3 + (3 / 2 * bx * by_) * v 4 + (-bx * by_) * v 5 +
        (bx * by_ * U 6 + (ncGamma U bx * by_ - dp * by_ * bx ^ 2) / bn) * v 6 +
        (bx * by_ * U 7 + (ncGamma U by_ * bx - dp * bx * by_ ^ 2) / bn) * v 7 +
        (bx * by_ * U 8 - 2 * dp * bx * by_ * bz / bn) * v 8 + (bx * by_ * U 9) * v 9 := by
  simp only [Matrix.mulVec, dotProduct, sum_fin10, ncMatY_def, Matrix.of_apply]
  rfl

private lemma ncMatY_mulVec_two (U v : Fin 10 → ℝ) :
    (ncMatY U *ᵥ v) 2 =
      let bx := unitBX U; let by_ := unitBY U; let bz := unitBZ U; let bn := magNorm U
      let dp := deltaP U; let vs := velSq U
      (-by_ ^ 2 * vs / 2) * v 0 + (by_ ^ 2 * vx U) * v 1 + (by_ ^ 2 * vy U) * v 2 +
        (by_ ^ 2 * vz U) * v 3 + (3 / 2 * by_ ^ 2) * v 4 + (-by_ ^ 2) * v 5 +
        (by_ ^ 2 * U 6 - 2 * dp * bx * by_ ^ 2 / bn) * v 6 +
        (by_ ^ 2 * U 7 + 2 * ncGamma U by_ * by_ / bn) * v 7 +
        (by_ ^ 2 * U 8 - 2 * dp * bz * by_ ^ 2 / bn) * v 8 + (by_ ^ 2 * U 9) * v 9 := by
  simp only [Matrix.mulVec, dotProduct, sum_fin10, ncMatY_def, Matrix.of_apply]
  rfl

private lemma ncMatY_mulVec_three (U v : Fin 10 → ℝ) :
    (ncMatY U *ᵥ v) 3 =
      let bx := unitBX U; let by_ := unitBY U; let bz := unitBZ U; let bn := magNorm U
      let dp := deltaP U; let vs := velSq U
      (-by_ * bz * vs / 2) * v 0 + (by_ * bz * vx U) * v 1 + (by_ * bz * vy U) * v 2 +
        (by_ * bz * vz U) * v 3 + (3 / 2 * by_ * bz) * v 4 + (-by_ * bz) * v 5 +
        (by_ * bz * U 6 - 2 * dp * bx * by_ * bz / bn) * v 6 +
        (by_ * bz * U 7 + (ncGamma U by_ * bz - dp * bz * by_ ^ 2) / bn) * v 7 +
        (by_ * bz * U 8 + (ncGamma U bz * by_ - dp * by_ * bz ^ 2) / bn) * v 8 +
        (by_ * bz * U 9) * v 9 := by
  simp only [Matrix.mulVec, dotProduct, sum_fin10, ncMatY_def, Matrix.of_apply]
  rfl

private lemma ncMatY_mulVec_four (U v : Fin 10 → ℝ) :
    (ncMatY U *ᵥ v) 4 =
      let bx := unitBX U; let by_ := unitBY U; let bz := unitBZ U
      let bdv := bx * vx U + by_ * vy U + bz * vz U
      (-(2 * U 4 * by_ / U 0) * bdv) * v 0 + ((2 * U 4 * by_ / U 0) * bx) * v 1 +
        ((2 * U 4 * by_ / U 0) * by_) * v 2 + ((2 * U 4 * by_ / U 0) * bz) * v 3 := by
  simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, ncMatY_def, Matrix.of_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3, fin10_val_4, fin10_val_5,
    fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9]
  ring

private lemma ncMatY_mulVec_five (U v : Fin 10 → ℝ) :
    (ncMatY U *ᵥ v) 5 =
      let by_ := unitBY U; let dp := deltaP U; let vs := velSq U; let bv := vDotUnitB U
      (-by_ * bv * vs / 2 - dp * by_ * bv / U 0) * v 0 +
        (by_ * bv * vx U + dp * unitBX U * by_ / U 0) * v 1 +
        (by_ * bv * vy U + dp * by_ ^ 2 / U 0) * v 2 +
        (by_ * bv * vz U + dp * by_ * unitBZ U / U 0) * v 3 +
        (3 / 2 * by_ * bv) * v 4 + (-by_ * bv) * v 5 +
        (by_ * bv * U 6 + ncTheta1Y U) * v 6 + (by_ * bv * U 7 + ncTheta2Y U) * v 7 +
        (by_ * bv * U 8 + ncTheta3Y U) * v 8 + (by_ * bv * U 9) * v 9 := by
  simp only [Matrix.mulVec, dotProduct, sum_fin10, ncMatY_def, Matrix.of_apply]
  rfl

private lemma deriv_deltaPFluxX_1235 {γ : ℝ → Fin 10 → ℝ} {γ' : Fin 10 → ℝ} {s : ℝ}
    (hγ : HasDerivAt γ γ' s) (hρ : γ s 0 ≠ 0) (hB : 0 < magSq (γ s)) :
    deriv (fun ξ ↦ deltaPFluxX (γ ξ) 1) s = (ncMatX (γ s) *ᵥ γ') 1 ∧
      deriv (fun ξ ↦ deltaPFluxX (γ ξ) 2) s = (ncMatX (γ s) *ᵥ γ') 2 ∧
      deriv (fun ξ ↦ deltaPFluxX (γ ξ) 3) s = (ncMatX (γ s) *ᵥ γ') 3 ∧
      deriv (fun ξ ↦ deltaPFluxX (γ ξ) 5) s = (ncMatX (γ s) *ᵥ γ') 5 := by
  set U := γ s
  have hbn : magNorm U ≠ 0 := by
    rw [magNorm_apply, ← magSq_apply]
    exact (Real.sqrt_pos.mpr hB).ne'
  set dpp := γ' 4 - ((velSq U / 2) * γ' 0 - vx U * γ' 1 - vy U * γ' 2 - vz U * γ' 3 -
    (1 / 2 : ℝ) * γ' 4 + γ' 5 - U 6 * γ' 6 - U 7 * γ' 7 - U 8 * γ' 8 - U 9 * γ' 9)
  set dbx := ((1 - unitBX U ^ 2) / magNorm U) * γ' 6 -
    (unitBX U * unitBY U / magNorm U) * γ' 7 - (unitBX U * unitBZ U / magNorm U) * γ' 8
  set dby := -((unitBX U * unitBY U / magNorm U) * γ' 6) +
    ((1 - unitBY U ^ 2) / magNorm U) * γ' 7 - (unitBY U * unitBZ U / magNorm U) * γ' 8
  set dbz := -((unitBX U * unitBZ U / magNorm U) * γ' 6) -
    (unitBY U * unitBZ U / magNorm U) * γ' 7 + ((1 - unitBZ U ^ 2) / magNorm U) * γ' 8
  set dvx := (1 / U 0) * γ' 1 - (vx U / U 0) * γ' 0
  set dvy := (1 / U 0) * γ' 2 - (vy U / U 0) * γ' 0
  set dvz := (1 / U 0) * γ' 3 - (vz U / U 0) * γ' 0
  have hdp : HasDerivAt (fun ξ ↦ deltaP (γ ξ)) dpp s := by
    refine ((hasFDerivAt_deltaP hρ).comp_hasDerivAt s hγ).congr_deriv ?_
    rw [sub_apply, projCLM_apply, dotProductCLM_pPerpGrad]
  have hbx : HasDerivAt (fun ξ ↦ unitBX (γ ξ)) dbx s := by
    refine ((hasFDerivAt_unitBX hB).comp_hasDerivAt s hγ).congr_deriv ?_
    simp [dbx]
  have hby : HasDerivAt (fun ξ ↦ unitBY (γ ξ)) dby s := by
    refine ((hasFDerivAt_unitBY hB).comp_hasDerivAt s hγ).congr_deriv ?_
    simp [dby]
  have hbz : HasDerivAt (fun ξ ↦ unitBZ (γ ξ)) dbz s := by
    refine ((hasFDerivAt_unitBZ hB).comp_hasDerivAt s hγ).congr_deriv ?_
    simp [dbz]
  have hvx : HasDerivAt (fun ξ ↦ vx (γ ξ)) dvx s := by
    refine ((hasFDerivAt_vx hρ).comp_hasDerivAt s hγ).congr_deriv ?_
    simp [dvx]
  have hvy : HasDerivAt (fun ξ ↦ vy (γ ξ)) dvy s := by
    refine ((hasFDerivAt_vy hρ).comp_hasDerivAt s hγ).congr_deriv ?_
    simp [dvy]
  have hvz : HasDerivAt (fun ξ ↦ vz (γ ξ)) dvz s := by
    refine ((hasFDerivAt_vz hρ).comp_hasDerivAt s hγ).congr_deriv ?_
    simp [dvz]
  have hbv : HasDerivAt (fun ξ ↦ vDotUnitB (γ ξ))
      (dvx * unitBX U + vx U * dbx + (dvy * unitBY U + vy U * dby) +
        (dvz * unitBZ U + vz U * dbz)) s := by
    refine (((hvx.mul hbx).add (hvy.mul hby)).add (hvz.mul hbz)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp [vDotUnitB_apply, add_assoc]
  have h1 : HasDerivAt (fun ξ ↦ deltaPFluxX (γ ξ) 1) _ s :=
    (hdp.mul (hbx.pow 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ by simp [deltaPFluxX_apply])
  have h2 : HasDerivAt (fun ξ ↦ deltaPFluxX (γ ξ) 2) _ s :=
    ((hdp.mul hbx).mul hby).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ by simp [deltaPFluxX_apply])
  have h3 : HasDerivAt (fun ξ ↦ deltaPFluxX (γ ξ) 3) _ s :=
    ((hdp.mul hbx).mul hbz).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ by simp [deltaPFluxX_apply])
  have h5 : HasDerivAt (fun ξ ↦ deltaPFluxX (γ ξ) 5) _ s :=
    ((hdp.mul hbx).mul hbv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ by simp [deltaPFluxX_apply])
  have hb6 := magX_eq_unit hbn
  have hb7 := magY_eq_unit hbn
  have hb8 := magZ_eq_unit hbn
  have hvel : velSq U = vx U ^ 2 + vy U ^ 2 + vz U ^ 2 := by
    rw [velSq_apply, vx_apply, vy_apply, vz_apply]
  have hbv_eq : vDotUnitB U = vx U * unitBX U + vy U * unitBY U + vz U * unitBZ U := by
    rw [vDotUnitB_apply, vx_apply, vy_apply, vz_apply]
  have hU : γ s = U := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1.deriv, ncMatX_mulVec_one]
    simp only [Pi.pow_apply, hU]
    dsimp only [dpp, dbx, dby, dbz, dvx, dvy, dvz]
    rw [ncGamma_apply, hb6, hb7, hb8, hvel]
    field_simp [hρ, hbn]
    ring
  · rw [h2.deriv, ncMatX_mulVec_two]
    simp only [Pi.mul_apply, hU]
    dsimp only [dpp, dbx, dby, dbz, dvx, dvy, dvz]
    rw [ncGamma_apply, ncGamma_apply, hb6, hb7, hb8, hvel]
    field_simp [hρ, hbn]
    ring
  · rw [h3.deriv, ncMatX_mulVec_three]
    simp only [Pi.mul_apply, hU]
    dsimp only [dpp, dbx, dby, dbz, dvx, dvy, dvz]
    rw [ncGamma_apply, ncGamma_apply, hb6, hb7, hb8, hvel]
    field_simp [hρ, hbn]
    ring
  · rw [h5.deriv, ncMatX_mulVec_five]
    simp only [Pi.mul_apply, hU]
    dsimp only [dpp, dbx, dby, dbz, dvx, dvy, dvz]
    rw [ncTheta1X_apply, ncTheta2X_apply, ncTheta3X_apply, ncGamma_apply, ncGamma_apply,
      ncGamma_apply, hb6, hb7, hb8, hvel, hbv_eq]
    field_simp [hρ, hbn]
    ring

/-- Componentwise derivatives of `deltaPFluxX (γ ·)` recover rows of `ncMatX` (`L441, L1362`). -/
theorem hasDerivAt_deltaPFluxX_comp {γ : ℝ → Fin 10 → ℝ} {γ' : Fin 10 → ℝ} {s : ℝ}
    (hγ : HasDerivAt γ γ' s) (hρ : γ s 0 ≠ 0) (hB : 0 < magSq (γ s)) :
    (∀ i : Fin 10, (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5 →
      deriv (fun ξ ↦ deltaPFluxX (γ ξ) i) s = (ncMatX (γ s) *ᵥ γ') i) ∧
      (i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 5 → deriv (fun ξ ↦ deltaPFluxX (γ ξ) i) s = 0)) ∧
      DifferentiableAt ℝ (fun ξ ↦ deltaPFluxX (γ ξ)) s := by
  obtain ⟨d1, d2, d3, d5⟩ := deriv_deltaPFluxX_1235 hγ hρ hB
  have hdp := ((hasFDerivAt_deltaP hρ).comp_hasDerivAt s hγ).differentiableAt
  have hbx := ((hasFDerivAt_unitBX hB).comp_hasDerivAt s hγ).differentiableAt
  have hby := ((hasFDerivAt_unitBY hB).comp_hasDerivAt s hγ).differentiableAt
  have hbz := ((hasFDerivAt_unitBZ hB).comp_hasDerivAt s hγ).differentiableAt
  have hvx := ((hasFDerivAt_vx hρ).comp_hasDerivAt s hγ).differentiableAt
  have hvy := ((hasFDerivAt_vy hρ).comp_hasDerivAt s hγ).differentiableAt
  have hvz := ((hasFDerivAt_vz hρ).comp_hasDerivAt s hγ).differentiableAt
  have hbv : DifferentiableAt ℝ (fun ξ ↦ vDotUnitB (γ ξ)) s :=
    (((hvx.mul hbx).add (hvy.mul hby)).add (hvz.mul hbz)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ by simp [vDotUnitB_apply])
  have hdiff : DifferentiableAt ℝ (fun ξ ↦ deltaPFluxX (γ ξ)) s := by
    rw [differentiableAt_pi]
    intro i
    fin_cases i <;> simp only [deltaPFluxX_apply]
    · exact differentiableAt_const _
    · exact hdp.mul (hbx.pow 2)
    · exact (hdp.mul hbx).mul hby
    · exact (hdp.mul hbx).mul hbz
    · exact differentiableAt_const _
    · exact (hdp.mul hbx).mul hbv
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact differentiableAt_const _
  refine ⟨fun i ↦ ?_, hdiff⟩
  fin_cases i
  · exact ⟨fun h ↦ by simp at h, fun _ ↦ by simp [deltaPFluxX_apply]⟩
  · exact ⟨fun _ ↦ d1, fun h ↦ by simp at h⟩
  · exact ⟨fun _ ↦ d2, fun h ↦ by simp at h⟩
  · exact ⟨fun _ ↦ d3, fun h ↦ by simp at h⟩
  · exact ⟨fun h ↦ by simp at h, fun _ ↦ by simp [deltaPFluxX_apply]⟩
  · exact ⟨fun _ ↦ d5, fun h ↦ by simp at h⟩
  · exact ⟨fun h ↦ by simp at h, fun _ ↦ by simp [deltaPFluxX_apply]⟩
  · exact ⟨fun h ↦ by simp at h, fun _ ↦ by simp [deltaPFluxX_apply]⟩
  · exact ⟨fun h ↦ by simp at h, fun _ ↦ by simp [deltaPFluxX_apply]⟩
  · exact ⟨fun h ↦ by simp at h, fun _ ↦ by simp [deltaPFluxX_apply]⟩

private lemma deriv_deltaPFluxY_1235 {γ : ℝ → Fin 10 → ℝ} {γ' : Fin 10 → ℝ} {s : ℝ}
    (hγ : HasDerivAt γ γ' s) (hρ : γ s 0 ≠ 0) (hB : 0 < magSq (γ s)) :
    deriv (fun η ↦ deltaPFluxY (γ η) 1) s = (ncMatY (γ s) *ᵥ γ') 1 ∧
      deriv (fun η ↦ deltaPFluxY (γ η) 2) s = (ncMatY (γ s) *ᵥ γ') 2 ∧
      deriv (fun η ↦ deltaPFluxY (γ η) 3) s = (ncMatY (γ s) *ᵥ γ') 3 ∧
      deriv (fun η ↦ deltaPFluxY (γ η) 5) s = (ncMatY (γ s) *ᵥ γ') 5 := by
  set U := γ s
  have hbn : magNorm U ≠ 0 := by
    rw [magNorm_apply, ← magSq_apply]
    exact (Real.sqrt_pos.mpr hB).ne'
  set dpp := γ' 4 - ((velSq U / 2) * γ' 0 - vx U * γ' 1 - vy U * γ' 2 - vz U * γ' 3 -
    (1 / 2 : ℝ) * γ' 4 + γ' 5 - U 6 * γ' 6 - U 7 * γ' 7 - U 8 * γ' 8 - U 9 * γ' 9)
  set dbx := ((1 - unitBX U ^ 2) / magNorm U) * γ' 6 -
    (unitBX U * unitBY U / magNorm U) * γ' 7 - (unitBX U * unitBZ U / magNorm U) * γ' 8
  set dby := -((unitBX U * unitBY U / magNorm U) * γ' 6) +
    ((1 - unitBY U ^ 2) / magNorm U) * γ' 7 - (unitBY U * unitBZ U / magNorm U) * γ' 8
  set dbz := -((unitBX U * unitBZ U / magNorm U) * γ' 6) -
    (unitBY U * unitBZ U / magNorm U) * γ' 7 + ((1 - unitBZ U ^ 2) / magNorm U) * γ' 8
  set dvx := (1 / U 0) * γ' 1 - (vx U / U 0) * γ' 0
  set dvy := (1 / U 0) * γ' 2 - (vy U / U 0) * γ' 0
  set dvz := (1 / U 0) * γ' 3 - (vz U / U 0) * γ' 0
  have hdp : HasDerivAt (fun η ↦ deltaP (γ η)) dpp s := by
    refine ((hasFDerivAt_deltaP hρ).comp_hasDerivAt s hγ).congr_deriv ?_
    rw [sub_apply, projCLM_apply, dotProductCLM_pPerpGrad]
  have hbx : HasDerivAt (fun η ↦ unitBX (γ η)) dbx s := by
    refine ((hasFDerivAt_unitBX hB).comp_hasDerivAt s hγ).congr_deriv ?_
    simp [dbx]
  have hby : HasDerivAt (fun η ↦ unitBY (γ η)) dby s := by
    refine ((hasFDerivAt_unitBY hB).comp_hasDerivAt s hγ).congr_deriv ?_
    simp [dby]
  have hbz : HasDerivAt (fun η ↦ unitBZ (γ η)) dbz s := by
    refine ((hasFDerivAt_unitBZ hB).comp_hasDerivAt s hγ).congr_deriv ?_
    simp [dbz]
  have hvx : HasDerivAt (fun η ↦ vx (γ η)) dvx s := by
    refine ((hasFDerivAt_vx hρ).comp_hasDerivAt s hγ).congr_deriv ?_
    simp [dvx]
  have hvy : HasDerivAt (fun η ↦ vy (γ η)) dvy s := by
    refine ((hasFDerivAt_vy hρ).comp_hasDerivAt s hγ).congr_deriv ?_
    simp [dvy]
  have hvz : HasDerivAt (fun η ↦ vz (γ η)) dvz s := by
    refine ((hasFDerivAt_vz hρ).comp_hasDerivAt s hγ).congr_deriv ?_
    simp [dvz]
  have hbv : HasDerivAt (fun η ↦ vDotUnitB (γ η))
      (dvx * unitBX U + vx U * dbx + (dvy * unitBY U + vy U * dby) +
        (dvz * unitBZ U + vz U * dbz)) s := by
    refine (((hvx.mul hbx).add (hvy.mul hby)).add (hvz.mul hbz)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun η ↦ ?_)
    simp [vDotUnitB_apply, add_assoc]
  have h1 : HasDerivAt (fun η ↦ deltaPFluxY (γ η) 1) _ s :=
    ((hdp.mul hbx).mul hby).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun η ↦ by simp [deltaPFluxY_apply])
  have h2 : HasDerivAt (fun η ↦ deltaPFluxY (γ η) 2) _ s :=
    (hdp.mul (hby.pow 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun η ↦ by simp [deltaPFluxY_apply])
  have h3 : HasDerivAt (fun η ↦ deltaPFluxY (γ η) 3) _ s :=
    ((hdp.mul hby).mul hbz).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun η ↦ by simp [deltaPFluxY_apply])
  have h5 : HasDerivAt (fun η ↦ deltaPFluxY (γ η) 5) _ s :=
    ((hdp.mul hby).mul hbv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun η ↦ by simp [deltaPFluxY_apply])
  have hb6 := magX_eq_unit hbn
  have hb7 := magY_eq_unit hbn
  have hb8 := magZ_eq_unit hbn
  have hvel : velSq U = vx U ^ 2 + vy U ^ 2 + vz U ^ 2 := by
    rw [velSq_apply, vx_apply, vy_apply, vz_apply]
  have hbv_eq : vDotUnitB U = vx U * unitBX U + vy U * unitBY U + vz U * unitBZ U := by
    rw [vDotUnitB_apply, vx_apply, vy_apply, vz_apply]
  have hU : γ s = U := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1.deriv, ncMatY_mulVec_one]
    simp only [Pi.mul_apply, hU]
    dsimp only [dpp, dbx, dby, dbz, dvx, dvy, dvz]
    rw [ncGamma_apply, ncGamma_apply, hb6, hb7, hb8, hvel]
    field_simp [hρ, hbn]
    ring
  · rw [h2.deriv, ncMatY_mulVec_two]
    simp only [Pi.pow_apply, hU]
    dsimp only [dpp, dbx, dby, dbz, dvx, dvy, dvz]
    rw [ncGamma_apply, hb6, hb7, hb8, hvel]
    field_simp [hρ, hbn]
    ring
  · rw [h3.deriv, ncMatY_mulVec_three]
    simp only [Pi.mul_apply, hU]
    dsimp only [dpp, dbx, dby, dbz, dvx, dvy, dvz]
    rw [ncGamma_apply, ncGamma_apply, hb6, hb7, hb8, hvel]
    field_simp [hρ, hbn]
    ring
  · rw [h5.deriv, ncMatY_mulVec_five]
    simp only [Pi.mul_apply, hU]
    dsimp only [dpp, dbx, dby, dbz, dvx, dvy, dvz]
    rw [ncTheta1Y_apply, ncTheta2Y_apply, ncTheta3Y_apply, ncGamma_apply, ncGamma_apply,
      ncGamma_apply, hb6, hb7, hb8, hvel, hbv_eq]
    field_simp [hρ, hbn]
    ring

/-- Componentwise derivatives of `deltaPFluxY (γ ·)` recover rows of `ncMatY` (`L441, L1375`). -/
theorem hasDerivAt_deltaPFluxY_comp {γ : ℝ → Fin 10 → ℝ} {γ' : Fin 10 → ℝ} {s : ℝ}
    (hγ : HasDerivAt γ γ' s) (hρ : γ s 0 ≠ 0) (hB : 0 < magSq (γ s)) :
    (∀ i : Fin 10, (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5 →
      deriv (fun η ↦ deltaPFluxY (γ η) i) s = (ncMatY (γ s) *ᵥ γ') i) ∧
      (i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 5 → deriv (fun η ↦ deltaPFluxY (γ η) i) s = 0)) ∧
      DifferentiableAt ℝ (fun η ↦ deltaPFluxY (γ η)) s := by
  obtain ⟨d1, d2, d3, d5⟩ := deriv_deltaPFluxY_1235 hγ hρ hB
  have hdp := ((hasFDerivAt_deltaP hρ).comp_hasDerivAt s hγ).differentiableAt
  have hbx := ((hasFDerivAt_unitBX hB).comp_hasDerivAt s hγ).differentiableAt
  have hby := ((hasFDerivAt_unitBY hB).comp_hasDerivAt s hγ).differentiableAt
  have hbz := ((hasFDerivAt_unitBZ hB).comp_hasDerivAt s hγ).differentiableAt
  have hvx := ((hasFDerivAt_vx hρ).comp_hasDerivAt s hγ).differentiableAt
  have hvy := ((hasFDerivAt_vy hρ).comp_hasDerivAt s hγ).differentiableAt
  have hvz := ((hasFDerivAt_vz hρ).comp_hasDerivAt s hγ).differentiableAt
  have hbv : DifferentiableAt ℝ (fun η ↦ vDotUnitB (γ η)) s :=
    (((hvx.mul hbx).add (hvy.mul hby)).add (hvz.mul hbz)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun η ↦ by simp [vDotUnitB_apply])
  have hdiff : DifferentiableAt ℝ (fun η ↦ deltaPFluxY (γ η)) s := by
    rw [differentiableAt_pi]
    intro i
    fin_cases i <;> simp only [deltaPFluxY_apply]
    · exact differentiableAt_const _
    · exact (hdp.mul hbx).mul hby
    · exact hdp.mul (hby.pow 2)
    · exact (hdp.mul hby).mul hbz
    · exact differentiableAt_const _
    · exact (hdp.mul hby).mul hbv
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact differentiableAt_const _
  refine ⟨fun i ↦ ?_, hdiff⟩
  fin_cases i
  · exact ⟨fun h ↦ by simp at h, fun _ ↦ by simp [deltaPFluxY_apply]⟩
  · exact ⟨fun _ ↦ d1, fun h ↦ by simp at h⟩
  · exact ⟨fun _ ↦ d2, fun h ↦ by simp at h⟩
  · exact ⟨fun _ ↦ d3, fun h ↦ by simp at h⟩
  · exact ⟨fun h ↦ by simp at h, fun _ ↦ by simp [deltaPFluxY_apply]⟩
  · exact ⟨fun _ ↦ d5, fun h ↦ by simp at h⟩
  · exact ⟨fun h ↦ by simp at h, fun _ ↦ by simp [deltaPFluxY_apply]⟩
  · exact ⟨fun h ↦ by simp at h, fun _ ↦ by simp [deltaPFluxY_apply]⟩
  · exact ⟨fun h ↦ by simp at h, fun _ ↦ by simp [deltaPFluxY_apply]⟩
  · exact ⟨fun h ↦ by simp at h, fun _ ↦ by simp [deltaPFluxY_apply]⟩

/-- Matrix chain-rule equivalence `C_x ∂_x U + C_y ∂_y U = η_{NC}` (`L439-441`). -/
theorem ncMatX_mulVec_add_ncMatY_mulVec_eq_ncEtaNC {U : ℝ → ℝ → Fin 10 → ℝ} {x y : ℝ}
    (hx : DifferentiableAt ℝ (fun ξ ↦ U ξ y) x)
    (hy : DifferentiableAt ℝ (fun η ↦ U x η) y)
    (hρ : U x y 0 ≠ 0) (hB : 0 < magSq (U x y)) :
    ncMatX (U x y) *ᵥ deriv (fun ξ ↦ U ξ y) x + ncMatY (U x y) *ᵥ deriv (fun η ↦ U x η) y =
      ncEtaNC U x y := by
  have hx' := hx.hasDerivAt
  have hy' := hy.hasDerivAt
  have hdpx := (hasDerivAt_deltaPFluxX_comp hx' hρ hB).1
  have hdpy := (hasDerivAt_deltaPFluxY_comp hy' hρ hB).1
  have hvxx : deriv (vx ∘ fun ξ ↦ U ξ y) x =
      ((1 / U x y 0) • projCLM 1 - (vx (U x y) / U x y 0) • projCLM 0)
        (deriv (fun ξ ↦ U ξ y) x) :=
    ((hasFDerivAt_vx hρ).comp_hasDerivAt x hx').deriv
  have hvyx : deriv (vy ∘ fun ξ ↦ U ξ y) x =
      ((1 / U x y 0) • projCLM 2 - (vy (U x y) / U x y 0) • projCLM 0)
        (deriv (fun ξ ↦ U ξ y) x) :=
    ((hasFDerivAt_vy hρ).comp_hasDerivAt x hx').deriv
  have hvzx : deriv (vz ∘ fun ξ ↦ U ξ y) x =
      ((1 / U x y 0) • projCLM 3 - (vz (U x y) / U x y 0) • projCLM 0)
        (deriv (fun ξ ↦ U ξ y) x) :=
    ((hasFDerivAt_vz hρ).comp_hasDerivAt x hx').deriv
  have hvxy : deriv (vx ∘ fun η ↦ U x η) y =
      ((1 / U x y 0) • projCLM 1 - (vx (U x y) / U x y 0) • projCLM 0)
        (deriv (fun η ↦ U x η) y) :=
    ((hasFDerivAt_vx hρ).comp_hasDerivAt y hy').deriv
  have hvyy : deriv (vy ∘ fun η ↦ U x η) y =
      ((1 / U x y 0) • projCLM 2 - (vy (U x y) / U x y 0) • projCLM 0)
        (deriv (fun η ↦ U x η) y) :=
    ((hasFDerivAt_vy hρ).comp_hasDerivAt y hy').deriv
  have hvzy : deriv (vz ∘ fun η ↦ U x η) y =
      ((1 / U x y 0) • projCLM 3 - (vz (U x y) / U x y 0) • projCLM 0)
        (deriv (fun η ↦ U x η) y) :=
    ((hasFDerivAt_vz hρ).comp_hasDerivAt y hy').deriv
  ext i
  fin_cases i
  · simp [ncEtaNC_apply, Matrix.mulVec, dotProduct,
      (ncMatX_row_zero (U x y) _).1, (ncMatY_row_zero (U x y) _).1]
  · change (ncMatX (U x y) *ᵥ deriv (fun ξ ↦ U ξ y) x) 1 +
        (ncMatY (U x y) *ᵥ deriv (fun η ↦ U x η) y) 1 = _
    rw [ncEtaNC_apply, ← (hdpx 1).1 (by simp), ← (hdpy 1).1 (by simp)]
    rfl
  · change (ncMatX (U x y) *ᵥ deriv (fun ξ ↦ U ξ y) x) 2 +
        (ncMatY (U x y) *ᵥ deriv (fun η ↦ U x η) y) 2 = _
    rw [ncEtaNC_apply, ← (hdpx 2).1 (by simp), ← (hdpy 2).1 (by simp)]
    rfl
  · change (ncMatX (U x y) *ᵥ deriv (fun ξ ↦ U ξ y) x) 3 +
        (ncMatY (U x y) *ᵥ deriv (fun η ↦ U x η) y) 3 = _
    rw [ncEtaNC_apply, ← (hdpx 3).1 (by simp), ← (hdpy 3).1 (by simp)]
    rfl
  · change (ncMatX (U x y) *ᵥ deriv (fun ξ ↦ U ξ y) x) 4 +
        (ncMatY (U x y) *ᵥ deriv (fun η ↦ U x η) y) 4 = ncEtaNC U x y 4
    rw [ncEtaNC_apply, ncEtaCgl_apply]
    rw [ncMatX_mulVec_four, ncMatY_mulVec_four,
      ← Function.comp_def vx (fun ξ ↦ U ξ y), hvxx,
      ← Function.comp_def vy (fun ξ ↦ U ξ y), hvyx,
      ← Function.comp_def vz (fun ξ ↦ U ξ y), hvzx,
      ← Function.comp_def vx (fun η ↦ U x η), hvxy,
      ← Function.comp_def vy (fun η ↦ U x η), hvyy,
      ← Function.comp_def vz (fun η ↦ U x η), hvzy]
    simp only [fin10_val_4, sub_apply, smul_apply, projCLM_apply, smul_eq_mul]
    ring
  · change (ncMatX (U x y) *ᵥ deriv (fun ξ ↦ U ξ y) x) 5 +
        (ncMatY (U x y) *ᵥ deriv (fun η ↦ U x η) y) 5 = _
    rw [ncEtaNC_apply, ← (hdpx 5).1 (by simp), ← (hdpy 5).1 (by simp)]
    rfl
  · simp [ncEtaNC_apply, Matrix.mulVec, dotProduct,
      (ncMatX_row_zero (U x y) _).2.1, (ncMatY_row_zero (U x y) _).2.1]
  · simp [ncEtaNC_apply, Matrix.mulVec, dotProduct,
      (ncMatX_row_zero (U x y) _).2.2.1, (ncMatY_row_zero (U x y) _).2.2.1]
  · simp [ncEtaNC_apply, Matrix.mulVec, dotProduct,
      (ncMatX_row_zero (U x y) _).2.2.2.1, (ncMatY_row_zero (U x y) _).2.2.2.1]
  · simp [ncEtaNC_apply, Matrix.mulVec, dotProduct,
      (ncMatX_row_zero (U x y) _).2.2.2.2, (ncMatY_row_zero (U x y) _).2.2.2.2]

/-- Pointwise orthogonality `V(U)^T η_{NC} = 0` (`cas-sc-main.tex:439`). -/
theorem entropyVar_dot_ncEtaNC {U : ℝ → ℝ → Fin 10 → ℝ} {x y : ℝ}
    (hU : IsPositiveState (U x y)) (hB : 0 < magSq (U x y))
    (hx : DifferentiableAt ℝ (fun ξ ↦ U ξ y) x)
    (hy : DifferentiableAt ℝ (fun η ↦ U x η) y) :
    entropyVar (U x y) ⬝ᵥ ncEtaNC U x y = 0 := by
  have hρ : U x y 0 ≠ 0 := (isPositiveState_iff.mp hU).1.ne'
  rw [← ncMatX_mulVec_add_ncMatY_mulVec_eq_ncEtaNC hx hy hρ hB, dotProduct_add,
    Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
    entropyVar_vecMul_ncMatX hU hB, entropyVar_vecMul_ncMatY hU hB,
    zero_dotProduct, zero_dotProduct, add_zero]

/-- Flux decomposition `f_{cgl,x} + f_{glm,x} = f_x + deltaPFluxX`. -/
theorem fluxCglX_add_fluxGlmX_eq (ch : ℝ) (U : Fin 10 → ℝ) :
    fluxCglX U + fluxGlmX ch U = fluxX ch U + deltaPFluxX U := by
  ext i
  fin_cases i <;> simp [fluxCglX_apply, fluxGlmX_apply, fluxX_def]
  ring

/-- Flux decomposition `f_{cgl,y} + f_{glm,y} = f_y + deltaPFluxY`. -/
theorem fluxCglY_add_fluxGlmY_eq (ch : ℝ) (U : Fin 10 → ℝ) :
    fluxCglY U + fluxGlmY ch U = fluxY ch U + deltaPFluxY U := by
  ext i
  fin_cases i <;> simp [fluxCglY_apply, fluxGlmY_apply, fluxY_def]
  ring

/-- Smooth solution predicate for conservative GLM-CGL PDE `\eqref{eq:glm_cgl_con}` (`L289`). -/
def SatisfiesGlmCglCon (ch : ℝ) (U : ℝ → ℝ → ℝ → Fin 10 → ℝ) (t x y : ℝ) : Prop :=
  deriv (fun τ ↦ U τ x y) t +
    deriv (fun ξ ↦ fluxCglX (U t ξ y) + fluxGlmX ch (U t ξ y)) x +
    deriv (fun η ↦ fluxCglY (U t x η) + fluxGlmY ch (U t x η)) y +
    etaGlm (U t) x y = ncEtaCgl (U t) x y

theorem satisfiesGlmCglCon_def (ch : ℝ) (U : ℝ → ℝ → ℝ → Fin 10 → ℝ) (t x y : ℝ) :
    SatisfiesGlmCglCon ch U t x y =
      (deriv (fun τ ↦ U τ x y) t +
        deriv (fun ξ ↦ fluxCglX (U t ξ y) + fluxGlmX ch (U t ξ y)) x +
        deriv (fun η ↦ fluxCglY (U t x η) + fluxGlmY ch (U t x η)) y +
        etaGlm (U t) x y = ncEtaCgl (U t) x y) := by rfl

theorem satisfiesGlmCglCon_iff (ch : ℝ) (U : ℝ → ℝ → ℝ → Fin 10 → ℝ) (t x y : ℝ) :
    SatisfiesGlmCglCon ch U t x y ↔
      deriv (fun τ ↦ U τ x y) t +
        deriv (fun ξ ↦ fluxCglX (U t ξ y) + fluxGlmX ch (U t ξ y)) x +
        deriv (fun η ↦ fluxCglY (U t x η) + fluxGlmY ch (U t x η)) y +
        etaGlm (U t) x y = ncEtaCgl (U t) x y := by exact Iff.rfl

/-- Smooth solution predicate for reformulated non-conservative GLM-CGL PDE
`\eqref{eq:glm_cgl_ref_noncons}` (`L441`). -/
def SatisfiesGlmCglRefNoncons (ch : ℝ) (U : ℝ → ℝ → ℝ → Fin 10 → ℝ) (t x y : ℝ) : Prop :=
  deriv (fun τ ↦ U τ x y) t +
    deriv (fun ξ ↦ fluxX ch (U t ξ y)) x +
    deriv (fun η ↦ fluxY ch (U t x η)) y +
    etaGlm (U t) x y +
    (ncMatX (U t x y) *ᵥ deriv (fun ξ ↦ U t ξ y) x +
      ncMatY (U t x y) *ᵥ deriv (fun η ↦ U t x η) y) = 0

theorem satisfiesGlmCglRefNoncons_def (ch : ℝ) (U : ℝ → ℝ → ℝ → Fin 10 → ℝ) (t x y : ℝ) :
    SatisfiesGlmCglRefNoncons ch U t x y =
      (deriv (fun τ ↦ U τ x y) t +
        deriv (fun ξ ↦ fluxX ch (U t ξ y)) x +
        deriv (fun η ↦ fluxY ch (U t x η)) y +
        etaGlm (U t) x y +
        (ncMatX (U t x y) *ᵥ deriv (fun ξ ↦ U t ξ y) x +
          ncMatY (U t x y) *ᵥ deriv (fun η ↦ U t x η) y) = 0) := by rfl

theorem satisfiesGlmCglRefNoncons_iff (ch : ℝ) (U : ℝ → ℝ → ℝ → Fin 10 → ℝ) (t x y : ℝ) :
    SatisfiesGlmCglRefNoncons ch U t x y ↔
      deriv (fun τ ↦ U τ x y) t +
        deriv (fun ξ ↦ fluxX ch (U t ξ y)) x +
        deriv (fun η ↦ fluxY ch (U t x η)) y +
        etaGlm (U t) x y +
        (ncMatX (U t x y) *ᵥ deriv (fun ξ ↦ U t ξ y) x +
          ncMatY (U t x y) *ᵥ deriv (fun η ↦ U t x η) y) = 0 := by exact Iff.rfl

end NonConservativeEquivalence

section FluxFDerivs

private lemma hasFDerivAt_vx_mul_proj {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) (k : Fin 10) :
    HasFDerivAt (fun V ↦ vx V * V k)
      (vx U • projCLM k + U k • ((1 / U 0) • projCLM 1 - (vx U / U 0) • projCLM 0)) U :=
  (hasFDerivAt_vx hρ).mul (hasFDerivAt_proj k U)

private lemma hasFDerivAt_vy_mul_proj {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) (k : Fin 10) :
    HasFDerivAt (fun V ↦ vy V * V k)
      (vy U • projCLM k + U k • ((1 / U 0) • projCLM 2 - (vy U / U 0) • projCLM 0)) U :=
  (hasFDerivAt_vy hρ).mul (hasFDerivAt_proj k U)

private lemma hasFDerivAt_vz_mul_proj {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) (k : Fin 10) :
    HasFDerivAt (fun V ↦ vz V * V k)
      (vz U • projCLM k + U k • ((1 / U 0) • projCLM 3 - (vz U / U 0) • projCLM 0)) U :=
  (hasFDerivAt_vz hρ).mul (hasFDerivAt_proj k U)

private lemma hasFDerivAt_cglEnergy (U : Fin 10 → ℝ) :
    HasFDerivAt cglEnergy (projCLM 5 - U 9 • projCLM 9) U := by
  have h := (hasFDerivAt_proj 5 U).sub (((hasFDerivAt_proj 9 U).pow 2).const_mul (1 / 2 : ℝ))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
  · simp [cglEnergy_eq]
  · ext v; simp; ring

private lemma hasFDerivAt_vDotB {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) :
    HasFDerivAt vDotB
      (U 6 • ((1 / U 0) • projCLM 1 - (vx U / U 0) • projCLM 0) + vx U • projCLM 6 +
        U 7 • ((1 / U 0) • projCLM 2 - (vy U / U 0) • projCLM 0) + vy U • projCLM 7 +
        U 8 • ((1 / U 0) • projCLM 3 - (vz U / U 0) • projCLM 0) + vz U • projCLM 8) U := by
  have hsum := (((hasFDerivAt_vx_mul_proj hρ 6).add
    (hasFDerivAt_vy_mul_proj hρ 7)).add (hasFDerivAt_vz_mul_proj hρ 8))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
  · simp [vDotB_apply]
  · ext v; simp; ring

/-- Explicit linear Jacobian operator for `fluxX ch` at `U`. -/
noncomputable def fluxXDerivCLM (ch : ℝ) (U : Fin 10 → ℝ) :
    (Fin 10 → ℝ) →L[ℝ] (Fin 10 → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin 10 ↦
    let dvx : (Fin 10 → ℝ) →L[ℝ] ℝ := (1 / U 0) • projCLM 1 - (vx U / U 0) • projCLM 0
    let dvy : (Fin 10 → ℝ) →L[ℝ] ℝ := (1 / U 0) • projCLM 2 - (vy U / U 0) • projCLM 0
    let dvz : (Fin 10 → ℝ) →L[ℝ] ℝ := (1 / U 0) • projCLM 3 - (vz U / U 0) • projCLM 0
    let dpp : (Fin 10 → ℝ) →L[ℝ] ℝ := dotProductCLM (pPerpGrad U)
    let dmag : (Fin 10 → ℝ) →L[ℝ] ℝ :=
      (2 * U 6) • projCLM 6 + (2 * U 7) • projCLM 7 + (2 * U 8) • projCLM 8
    match i.1 with
    | 0 => projCLM 1
    | 1 => vx U • projCLM 1 + U 1 • dvx + dpp - (2 * U 6) • projCLM 6 + (1 / 2 : ℝ) • dmag
    | 2 => vy U • projCLM 1 + U 1 • dvy - (U 7 • projCLM 6 + U 6 • projCLM 7)
    | 3 => vz U • projCLM 1 + U 1 • dvz - (U 8 • projCLM 6 + U 6 • projCLM 8)
    | 4 => vx U • projCLM 4 + U 4 • dvx
    | 5 => (cglEnergy U + pPerp U + magSq U / 2) • dvx +
        vx U • (projCLM 5 - U 9 • projCLM 9 + dpp + (1 / 2 : ℝ) • dmag) -
        (vDotB U • projCLM 6 + U 6 • (U 6 • dvx + vx U • projCLM 6 +
          U 7 • dvy + vy U • projCLM 7 + U 8 • dvz + vz U • projCLM 8)) +
        (ch * U 6) • projCLM 9 + (ch * U 9) • projCLM 6
    | 6 => ch • projCLM 9
    | 7 => vx U • projCLM 7 + U 7 • dvx - (vy U • projCLM 6 + U 6 • dvy)
    | 8 => vx U • projCLM 8 + U 8 • dvx - (vz U • projCLM 6 + U 6 • dvz)
    | _ => ch • projCLM 6

/-- Component evaluation formula for `fluxXDerivCLM`. -/
@[simp] theorem fluxXDerivCLM_apply (ch : ℝ) (U v : Fin 10 → ℝ) (i : Fin 10) :
    fluxXDerivCLM ch U v i =
      let dvx := (v 1 - vx U * v 0) / U 0
      let dvy := (v 2 - vy U * v 0) / U 0
      let dvz := (v 3 - vz U * v 0) / U 0
      match i.1 with
      | 0 => v 1
      | 1 => v 1 * vx U + U 1 * dvx + pPerpGrad U ⬝ᵥ v - U 6 * v 6 + U 7 * v 7 + U 8 * v 8
      | 2 => v 1 * vy U + U 1 * dvy - U 7 * v 6 - U 6 * v 7
      | 3 => v 1 * vz U + U 1 * dvz - U 8 * v 6 - U 6 * v 8
      | 4 => vx U * v 4 + U 4 * dvx
      | 5 => dvx * (cglEnergy U + pPerp U + magSq U / 2) +
          vx U * (v 5 - U 9 * v 9 + pPerpGrad U ⬝ᵥ v +
            (U 6 * v 6 + U 7 * v 7 + U 8 * v 8)) - v 6 * vDotB U -
          U 6 * (dvx * U 6 + vx U * v 6 + dvy * U 7 + vy U * v 7 + dvz * U 8 + vz U * v 8) +
          ch * (v 9 * U 6 + U 9 * v 6)
      | 6 => ch * v 9
      | 7 => dvx * U 7 + vx U * v 7 - (dvy * U 6 + vy U * v 6)
      | 8 => dvx * U 8 + vx U * v 8 - (dvz * U 6 + vz U * v 6)
      | _ => ch * v 6 := by
  dsimp only [fluxXDerivCLM, ContinuousLinearMap.pi_apply]
  fin_cases i <;>
    simp only [Fin.isValue, add_apply, sub_apply, smul_apply, smul_eq_mul,
      projCLM_apply, dotProductCLM_apply] <;> ring

/-- Fréchet derivative of `fluxX ch` at any state with `U 0 ≠ 0`. -/
theorem hasFDerivAt_fluxX (ch : ℝ) {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) :
    HasFDerivAt (fluxX ch) (fluxXDerivCLM ch U) U := by
  have hpos0 : ∀ᶠ V : Fin 10 → ℝ in 𝓝 U, V 0 ≠ 0 :=
    (continuousAt_apply 0 U).eventually_ne hρ
  dsimp only [fluxXDerivCLM]
  change HasFDerivAt (fun V i ↦ fluxX ch V i) _ U
  rw [hasFDerivAt_pi]
  intro i
  fin_cases i
  · refine (hasFDerivAt_proj 1 U).congr_of_eventuallyEq ?_
    filter_upwards [hpos0] with V hV0
    simp [fluxX_zero, vx_apply, mul_div_cancel₀ _ hV0]
  · have hprod := hasFDerivAt_vx_mul_proj hρ 1
    have hsum := (((hprod.add (hasFDerivAt_pPerp hρ)).sub
      ((hasFDerivAt_proj 6 U).pow 2)).add ((hasFDerivAt_magSq U).const_mul (1 / 2 : ℝ)))
    refine (hsum.congr_of_eventuallyEq ?_).congr_fderiv ?_
    · filter_upwards [hpos0] with V hV0
      rw [show (⟨1, by decide⟩ : Fin 10) = 1 from rfl, fluxX_one]
      simp only [Pi.add_apply, Pi.sub_apply, vx_apply, magSq_apply]
      field_simp [hV0]
      ring
    · ext v; simp
  · have hprod := hasFDerivAt_vy_mul_proj hρ 1
    have hmag := ((hasFDerivAt_proj 6 U).mul (hasFDerivAt_proj 7 U))
    refine ((hprod.sub hmag).congr_of_eventuallyEq ?_).congr_fderiv ?_
    · filter_upwards [hpos0] with V hV0
      rw [show (⟨2, by decide⟩ : Fin 10) = 2 from rfl, fluxX_two]
      simp only [Pi.sub_apply, Pi.mul_apply, vx_apply, vy_apply]
      field_simp [hV0]
    · ext v; simp; ring
  · have hprod := hasFDerivAt_vz_mul_proj hρ 1
    have hmag := ((hasFDerivAt_proj 6 U).mul (hasFDerivAt_proj 8 U))
    refine ((hprod.sub hmag).congr_of_eventuallyEq ?_).congr_fderiv ?_
    · filter_upwards [hpos0] with V hV0
      rw [show (⟨3, by decide⟩ : Fin 10) = 3 from rfl, fluxX_three]
      simp only [Pi.sub_apply, Pi.mul_apply, vx_apply, vz_apply]
      field_simp [hV0]
    · ext v; simp; ring
  · refine ((hasFDerivAt_vx_mul_proj hρ 4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · rw [show (⟨4, by decide⟩ : Fin 10) = 4 from rfl, fluxX_four]; ring
    · ext v; simp
  · have hesum := ((hasFDerivAt_cglEnergy U).add (hasFDerivAt_pPerp hρ)).add
      ((hasFDerivAt_magSq U).const_mul (1 / 2 : ℝ))
    have ht1 := (hasFDerivAt_vx hρ).mul hesum
    have ht2 := (hasFDerivAt_proj 6 U).mul (hasFDerivAt_vDotB hρ)
    have ht3 := (((hasFDerivAt_proj 9 U).mul (hasFDerivAt_proj 6 U)).const_mul ch)
    refine (((ht1.sub ht2).add ht3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · simp [fluxX_five]; ring
    · ext v; simp; ring
  · refine (((hasFDerivAt_proj 9 U).const_mul ch).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · simp [fluxX_six]
    · ext v; simp
  · refine (((hasFDerivAt_vx_mul_proj hρ 7).sub
      (hasFDerivAt_vy_mul_proj hρ 6)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · simp [fluxX_seven]
    · ext v; simp
  · refine (((hasFDerivAt_vx_mul_proj hρ 8).sub
      (hasFDerivAt_vz_mul_proj hρ 6)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · simp [fluxX_eight]
    · ext v; simp
  · refine (((hasFDerivAt_proj 6 U).const_mul ch).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · simp [fluxX_nine]
    · ext v; simp

/-- Differentiability of `fluxX ch` wherever `U 0 ≠ 0`. -/
theorem differentiableAt_fluxX (ch : ℝ) {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) :
    DifferentiableAt ℝ (fluxX ch) U :=
  (hasFDerivAt_fluxX ch hρ).differentiableAt

/-- Fréchet derivative equality for `fluxX ch` whenever `U 0 ≠ 0`. -/
theorem fderiv_fluxX_eq (ch : ℝ) {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) :
    fderiv ℝ (fluxX ch) U = fluxXDerivCLM ch U :=
  (hasFDerivAt_fluxX ch hρ).fderiv

/-- Componentwise Fréchet derivative of `fluxX ch` whenever `U 0 ≠ 0`. -/
theorem fderiv_fluxX_apply (ch : ℝ) {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) (v : Fin 10 → ℝ)
    (i : Fin 10) :
    (fderiv ℝ (fluxX ch) U) v i = fluxXDerivCLM ch U v i := by
  rw [fderiv_fluxX_eq ch hρ]

/-- Explicit linear Jacobian operator for `fluxY ch` at `U`. -/
noncomputable def fluxYDerivCLM (ch : ℝ) (U : Fin 10 → ℝ) :
    (Fin 10 → ℝ) →L[ℝ] (Fin 10 → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin 10 ↦
    let dvx : (Fin 10 → ℝ) →L[ℝ] ℝ := (1 / U 0) • projCLM 1 - (vx U / U 0) • projCLM 0
    let dvy : (Fin 10 → ℝ) →L[ℝ] ℝ := (1 / U 0) • projCLM 2 - (vy U / U 0) • projCLM 0
    let dvz : (Fin 10 → ℝ) →L[ℝ] ℝ := (1 / U 0) • projCLM 3 - (vz U / U 0) • projCLM 0
    let dpp : (Fin 10 → ℝ) →L[ℝ] ℝ := dotProductCLM (pPerpGrad U)
    let dmag : (Fin 10 → ℝ) →L[ℝ] ℝ :=
      (2 * U 6) • projCLM 6 + (2 * U 7) • projCLM 7 + (2 * U 8) • projCLM 8
    match i.1 with
    | 0 => projCLM 2
    | 1 => vx U • projCLM 2 + U 2 • dvx - (U 7 • projCLM 6 + U 6 • projCLM 7)
    | 2 => vy U • projCLM 2 + U 2 • dvy + dpp - (2 * U 7) • projCLM 7 + (1 / 2 : ℝ) • dmag
    | 3 => vz U • projCLM 2 + U 2 • dvz - (U 8 • projCLM 7 + U 7 • projCLM 8)
    | 4 => vy U • projCLM 4 + U 4 • dvy
    | 5 => (cglEnergy U + pPerp U + magSq U / 2) • dvy +
        vy U • (projCLM 5 - U 9 • projCLM 9 + dpp + (1 / 2 : ℝ) • dmag) -
        (vDotB U • projCLM 7 + U 7 • (U 6 • dvx + vx U • projCLM 6 +
          U 7 • dvy + vy U • projCLM 7 + U 8 • dvz + vz U • projCLM 8)) +
        (ch * U 7) • projCLM 9 + (ch * U 9) • projCLM 7
    | 6 => vy U • projCLM 6 + U 6 • dvy - (vx U • projCLM 7 + U 7 • dvx)
    | 7 => ch • projCLM 9
    | 8 => vy U • projCLM 8 + U 8 • dvy - (vz U • projCLM 7 + U 7 • dvz)
    | _ => ch • projCLM 7

/-- Component evaluation formula for `fluxYDerivCLM`. -/
@[simp] theorem fluxYDerivCLM_apply (ch : ℝ) (U v : Fin 10 → ℝ) (i : Fin 10) :
    fluxYDerivCLM ch U v i =
      let dvx := (v 1 - vx U * v 0) / U 0
      let dvy := (v 2 - vy U * v 0) / U 0
      let dvz := (v 3 - vz U * v 0) / U 0
      match i.1 with
      | 0 => v 2
      | 1 => v 2 * vx U + U 2 * dvx - U 7 * v 6 - U 6 * v 7
      | 2 => v 2 * vy U + U 2 * dvy + pPerpGrad U ⬝ᵥ v - U 7 * v 7 + U 6 * v 6 + U 8 * v 8
      | 3 => v 2 * vz U + U 2 * dvz - U 8 * v 7 - U 7 * v 8
      | 4 => vy U * v 4 + U 4 * dvy
      | 5 => dvy * (cglEnergy U + pPerp U + magSq U / 2) +
          vy U * (v 5 - U 9 * v 9 + pPerpGrad U ⬝ᵥ v +
            (U 6 * v 6 + U 7 * v 7 + U 8 * v 8)) - v 7 * vDotB U -
          U 7 * (dvx * U 6 + vx U * v 6 + dvy * U 7 + vy U * v 7 + dvz * U 8 + vz U * v 8) +
          ch * (v 9 * U 7 + U 9 * v 7)
      | 6 => dvy * U 6 + vy U * v 6 - (dvx * U 7 + vx U * v 7)
      | 7 => ch * v 9
      | 8 => dvy * U 8 + vy U * v 8 - (dvz * U 7 + vz U * v 7)
      | _ => ch * v 7 := by
  dsimp only [fluxYDerivCLM, ContinuousLinearMap.pi_apply]
  fin_cases i <;>
    simp only [Fin.isValue, add_apply, sub_apply, smul_apply, smul_eq_mul,
      projCLM_apply, dotProductCLM_apply] <;> ring

/-- Fréchet derivative of `fluxY ch` at any state with `U 0 ≠ 0`. -/
theorem hasFDerivAt_fluxY (ch : ℝ) {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) :
    HasFDerivAt (fluxY ch) (fluxYDerivCLM ch U) U := by
  have hpos0 : ∀ᶠ V : Fin 10 → ℝ in 𝓝 U, V 0 ≠ 0 :=
    (continuousAt_apply 0 U).eventually_ne hρ
  dsimp only [fluxYDerivCLM]
  change HasFDerivAt (fun V i ↦ fluxY ch V i) _ U
  rw [hasFDerivAt_pi]
  intro i
  fin_cases i
  · refine (hasFDerivAt_proj 2 U).congr_of_eventuallyEq ?_
    filter_upwards [hpos0] with V hV0
    simp [fluxY_zero, vy_apply, mul_div_cancel₀ _ hV0]
  · have hprod := hasFDerivAt_vx_mul_proj hρ 2
    have hmag := ((hasFDerivAt_proj 6 U).mul (hasFDerivAt_proj 7 U))
    refine ((hprod.sub hmag).congr_of_eventuallyEq ?_).congr_fderiv ?_
    · filter_upwards [hpos0] with V hV0
      rw [show (⟨1, by decide⟩ : Fin 10) = 1 from rfl, fluxY_one]
      simp only [Pi.sub_apply, Pi.mul_apply, vx_apply, vy_apply]
      field_simp [hV0]
    · ext v; simp; ring
  · have hprod := hasFDerivAt_vy_mul_proj hρ 2
    have hsum := (((hprod.add (hasFDerivAt_pPerp hρ)).sub
      ((hasFDerivAt_proj 7 U).pow 2)).add ((hasFDerivAt_magSq U).const_mul (1 / 2 : ℝ)))
    refine (hsum.congr_of_eventuallyEq ?_).congr_fderiv ?_
    · filter_upwards [hpos0] with V hV0
      rw [show (⟨2, by decide⟩ : Fin 10) = 2 from rfl, fluxY_two]
      simp only [Pi.add_apply, Pi.sub_apply, vy_apply, magSq_apply]
      field_simp [hV0]
      ring
    · ext v; simp
  · have hprod := hasFDerivAt_vz_mul_proj hρ 2
    have hmag := ((hasFDerivAt_proj 7 U).mul (hasFDerivAt_proj 8 U))
    refine ((hprod.sub hmag).congr_of_eventuallyEq ?_).congr_fderiv ?_
    · filter_upwards [hpos0] with V hV0
      rw [show (⟨3, by decide⟩ : Fin 10) = 3 from rfl, fluxY_three]
      simp only [Pi.sub_apply, Pi.mul_apply, vy_apply, vz_apply]
      field_simp [hV0]
    · ext v; simp; ring
  · refine ((hasFDerivAt_vy_mul_proj hρ 4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · rw [show (⟨4, by decide⟩ : Fin 10) = 4 from rfl, fluxY_four]; ring
    · ext v; simp
  · have hesum := ((hasFDerivAt_cglEnergy U).add (hasFDerivAt_pPerp hρ)).add
      ((hasFDerivAt_magSq U).const_mul (1 / 2 : ℝ))
    have ht1 := (hasFDerivAt_vy hρ).mul hesum
    have ht2 := (hasFDerivAt_proj 7 U).mul (hasFDerivAt_vDotB hρ)
    have ht3 := (((hasFDerivAt_proj 9 U).mul (hasFDerivAt_proj 7 U)).const_mul ch)
    refine (((ht1.sub ht2).add ht3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · simp [fluxY_five]; ring
    · ext v; simp; ring
  · refine (((hasFDerivAt_vy_mul_proj hρ 6).sub
      (hasFDerivAt_vx_mul_proj hρ 7)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · simp [fluxY_six]
    · ext v; simp
  · refine (((hasFDerivAt_proj 9 U).const_mul ch).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · simp [fluxY_seven]
    · ext v; simp
  · refine (((hasFDerivAt_vy_mul_proj hρ 8).sub
      (hasFDerivAt_vz_mul_proj hρ 7)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · simp [fluxY_eight]
    · ext v; simp
  · refine (((hasFDerivAt_proj 7 U).const_mul ch).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · simp [fluxY_nine]
    · ext v; simp

/-- Differentiability of `fluxY ch` wherever `U 0 ≠ 0`. -/
theorem differentiableAt_fluxY (ch : ℝ) {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) :
    DifferentiableAt ℝ (fluxY ch) U :=
  (hasFDerivAt_fluxY ch hρ).differentiableAt

/-- Fréchet derivative equality for `fluxY ch` whenever `U 0 ≠ 0`. -/
theorem fderiv_fluxY_eq (ch : ℝ) {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) :
    fderiv ℝ (fluxY ch) U = fluxYDerivCLM ch U :=
  (hasFDerivAt_fluxY ch hρ).fderiv

/-- Componentwise Fréchet derivative of `fluxY ch` whenever `U 0 ≠ 0`. -/
theorem fderiv_fluxY_apply (ch : ℝ) {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) (v : Fin 10 → ℝ)
    (i : Fin 10) :
    (fderiv ℝ (fluxY ch) U) v i = fluxYDerivCLM ch U v i := by
  rw [fderiv_fluxY_eq ch hρ]

/-- Smooth-solution equivalence between conservative `\eqref{eq:glm_cgl_con}` and Appendix B
non-conservative `\eqref{eq:glm_cgl_ref_noncons}` (`L289-441`). -/
theorem satisfiesGlmCglCon_iff_refNoncons {ch : ℝ} {U : ℝ → ℝ → ℝ → Fin 10 → ℝ} {t x y : ℝ}
    (hx : DifferentiableAt ℝ (fun ξ ↦ U t ξ y) x)
    (hy : DifferentiableAt ℝ (fun η ↦ U t x η) y)
    (hρ : U t x y 0 ≠ 0) (hB : 0 < magSq (U t x y)) :
    SatisfiesGlmCglCon ch U t x y ↔ SatisfiesGlmCglRefNoncons ch U t x y := by
  have hx' := hx.hasDerivAt
  have hy' := hy.hasDerivAt
  have hfx := (hasFDerivAt_fluxX ch hρ).comp_hasDerivAt x hx'
  have hfy := (hasFDerivAt_fluxY ch hρ).comp_hasDerivAt y hy'
  have hdx := (hasDerivAt_deltaPFluxX_comp hx' hρ hB).2
  have hdy := (hasDerivAt_deltaPFluxY_comp hy' hρ hB).2
  have hfxEq :
      deriv (fun ξ ↦ fluxCglX (U t ξ y) + fluxGlmX ch (U t ξ y)) x =
        deriv (fun ξ ↦ fluxX ch (U t ξ y)) x + deriv (fun ξ ↦ deltaPFluxX (U t ξ y)) x := by
    rw [show (fun ξ ↦ fluxCglX (U t ξ y) + fluxGlmX ch (U t ξ y)) =
        (fun ξ ↦ fluxX ch (U t ξ y) + deltaPFluxX (U t ξ y)) from
      funext fun ξ ↦ fluxCglX_add_fluxGlmX_eq ch (U t ξ y)]
    exact deriv_add hfx.differentiableAt hdx
  have hfyEq :
      deriv (fun η ↦ fluxCglY (U t x η) + fluxGlmY ch (U t x η)) y =
        deriv (fun η ↦ fluxY ch (U t x η)) y + deriv (fun η ↦ deltaPFluxY (U t x η)) y := by
    rw [show (fun η ↦ fluxCglY (U t x η) + fluxGlmY ch (U t x η)) =
        (fun η ↦ fluxY ch (U t x η) + deltaPFluxY (U t x η)) from
      funext fun η ↦ fluxCglY_add_fluxGlmY_eq ch (U t x η)]
    exact deriv_add hfy.differentiableAt hdy
  have hnc := ncMatX_mulVec_add_ncMatY_mulVec_eq_ncEtaNC hx hy hρ hB
  have hdXcomp : ∀ i : Fin 10,
      deriv (fun ξ ↦ deltaPFluxX (U t ξ y)) x i = deriv (fun ξ ↦ deltaPFluxX (U t ξ y) i) x := by
    intro i
    have h := ((hasFDerivAt_proj i _).comp_hasDerivAt x hdx.hasDerivAt).deriv
    rw [projCLM_apply] at h
    exact h.symm
  have hdYcomp : ∀ i : Fin 10,
      deriv (fun η ↦ deltaPFluxY (U t x η)) y i = deriv (fun η ↦ deltaPFluxY (U t x η) i) y := by
    intro i
    have h := ((hasFDerivAt_proj i _).comp_hasDerivAt y hdy.hasDerivAt).deriv
    rw [projCLM_apply] at h
    exact h.symm
  rw [satisfiesGlmCglCon_iff, satisfiesGlmCglRefNoncons_iff, hfxEq, hfyEq, hnc]
  have hdiff_eq :
      deriv (fun ξ ↦ deltaPFluxX (U t ξ y)) x + deriv (fun η ↦ deltaPFluxY (U t x η)) y -
          ncEtaCgl (U t) x y = ncEtaNC (U t) x y := by
    ext i
    rw [Pi.sub_apply, Pi.add_apply, hdXcomp i, hdYcomp i]
    fin_cases i <;>
      simp [deltaPFluxX_apply, deltaPFluxY_apply, ncEtaCgl_apply, ncEtaNC_apply]
  have hsplit :
      deriv (fun τ ↦ U τ x y) t +
          (deriv (fun ξ ↦ fluxX ch (U t ξ y)) x + deriv (fun ξ ↦ deltaPFluxX (U t ξ y)) x) +
          (deriv (fun η ↦ fluxY ch (U t x η)) y + deriv (fun η ↦ deltaPFluxY (U t x η)) y) +
          etaGlm (U t) x y - ncEtaCgl (U t) x y =
        deriv (fun τ ↦ U τ x y) t + deriv (fun ξ ↦ fluxX ch (U t ξ y)) x +
          deriv (fun η ↦ fluxY ch (U t x η)) y + etaGlm (U t) x y +
          (deriv (fun ξ ↦ deltaPFluxX (U t ξ y)) x + deriv (fun η ↦ deltaPFluxY (U t x η)) y -
            ncEtaCgl (U t) x y) := by abel
  constructor <;> intro h
  · rw [← hdiff_eq, ← hsplit, sub_eq_zero]
    exact h
  · rw [← sub_eq_zero, hsplit, hdiff_eq]
    exact h

end FluxFDerivs

end Papers.arxiv_2602_20757
