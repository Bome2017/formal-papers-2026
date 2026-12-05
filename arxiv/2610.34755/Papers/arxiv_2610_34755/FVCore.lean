module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jielin Yang, "A High-Order
   Geometric-Compatible DGSEM with Subcell Limiting for the GPR System", arXiv:2610.34755,
   https://arxiv.org/abs/2610.34755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2610_34755.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# First-Order Geometric-Compatible Finite-Volume Core (`GC-FV`)

This module formalizes Section 3.1.4 and Section 3.2 of `arXiv:2610.34755`, together with the
equal-state diagonal regularity proof (Appendix B.4), in Lean under standard Lean axioms:
* the straight-path DLM baseline fluctuations `baselineFluctAMinus`, `baselineFluctAPlus`,
  `baselineFluctJMinus`, `baselineFluctJPlus`, the DLM straight-path integral identity
  `dlmStraightPathJumpA_eq`, Remark 3.1 (`avgFluctA`, `avgFluctA_diff_eq`), and the cubic baseline
  determinant defect `baselineDetCandL - baselineDetCandR = (1/2) \overline v_n d_{\Delta A}`;
* the minimum-change determinant companion projection (`projResidualL`, `projResidualR`,
  `gcFluctAMinus`, `gcFluctAPlus`, `lem_G_core_companion`) satisfying Tadmor's two-state
  companion identity and smooth equal-state regularity (`O(\tau^2)` bounds and zero diagonal
  derivative);
* the projected Lax–Friedrichs distortion dissipation (`rawLFDistortionMinus`,
  `rawLFDistortionPlus`, `projLFDistortionMinus`, `projLFDistortionPlus`, `lem_G_PLF`)
  preserving determinant-tangent modes while delivering exact density LF dissipation
  `\mp \ell_f \Delta \rho`.

## Main declarations

* `Papers.arxiv_2610_34755.dlmStraightPathJumpA_eq`,
  `Papers.arxiv_2610_34755.baselineFluctAMinus`,
  `Papers.arxiv_2610_34755.baselineFluctAPlus`,
  `Papers.arxiv_2610_34755.avgFluctA_diff_eq`,
  `Papers.arxiv_2610_34755.baselineFluctJ_add`,
  `Papers.arxiv_2610_34755.baselineDetDefect_eq`: straight-path DLM integral derivation,
  endpoint vs. average allocation, and cubic baseline determinant defect.
* `Papers.arxiv_2610_34755.gcFluctAMinus`, `Papers.arxiv_2610_34755.gcFluctAPlus`,
  `Papers.arxiv_2610_34755.lem_G_core_companion`,
  `Papers.arxiv_2610_34755.gcFluctA_smooth_equal_state_regularity`: minimum-change companion
  distortion pair, uniqueness, fixed-normal exchange symmetry, and smooth equal-state regularity.
* `Papers.arxiv_2610_34755.projLFDistortionMinus`,
  `Papers.arxiv_2610_34755.projLFDistortionPlus`,
  `Papers.arxiv_2610_34755.lem_G_PLF`: projected LF distortion correction and exact mode split.

## Source correspondence

* Section 3.1.4 (`\label{eq:G-DLM-fluctuation-sum}`–`\label{lem:G-core-companion}`),
  Remark 3.1,
  Section 3.2 (`\label{sec:dissipative-FV}`–`\label{lem:G-PLF}`), and Appendix B.4.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_34755

open Matrix

/-! ### 1. Straight-Path Baseline and Minimum-Change Companion Pair -/

section CoreCompanion

/-- Arithmetic average `(a_L + a_R) / 2` of two real numbers. -/
noncomputable def arithAvg (aL aR : ℝ) : ℝ := (1 / 2 : ℝ) * (aL + aR)

/-- Definitional equation for `arithAvg`. -/
theorem arithAvg_def (aL aR : ℝ) : arithAvg aL aR = (1 / 2 : ℝ) * (aL + aR) := rfl

/-- Symmetric arithmetic average of a real vector/matrix/state via `(1/2) • (xL + xR)`. -/
noncomputable def stateAvg {E : Type*} [Add E] [SMul ℝ E] (xL xR : E) : E :=
  (1 / 2 : ℝ) • (xL + xR)

/-- Definitional equation for `stateAvg`. -/
theorem stateAvg_def {E : Type*} [Add E] [SMul ℝ E] (xL xR : E) :
    stateAvg xL xR = (1 / 2 : ℝ) • (xL + xR) := rfl

/-- Normal material velocity `v_n = v(U) ⬝ᵥ n`. -/
noncomputable def normalVel (ρ₀ : ℝ) (U : ReducedGPRState) (n : Fin 3 → ℝ) : ℝ :=
  recoveredVelocity ρ₀ U ⬝ᵥ n

/-- Definitional equation for `normalVel`. -/
theorem normalVel_def (ρ₀ : ℝ) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    normalVel ρ₀ U n = recoveredVelocity ρ₀ U ⬝ᵥ n := rfl

@[simp, grind =]
theorem normalVel_neg_normal (ρ₀ : ℝ) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    normalVel ρ₀ U (-n) = -normalVel ρ₀ U n := by
  simp [normalVel, dotProduct_neg]

/-- Arithmetic-mean normal velocity `\overline v_n = \frac{1}{2}(v_{n,L} + v_{n,R})`. -/
noncomputable def avgNormalVel (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) : ℝ :=
  arithAvg (normalVel ρ₀ UL n) (normalVel ρ₀ UR n)

/-- Definitional equation for `avgNormalVel`. -/
theorem avgNormalVel_def (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    avgNormalVel ρ₀ UL UR n = arithAvg (normalVel ρ₀ UL n) (normalVel ρ₀ UR n) := rfl

/-- Normal velocity jump `Δ v_n = v_{n,R} - v_{n,L}`. -/
noncomputable def jumpNormalVel (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) : ℝ :=
  normalVel ρ₀ UR n - normalVel ρ₀ UL n

/-- Definitional equation for `jumpNormalVel`. -/
theorem jumpNormalVel_def (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    jumpNormalVel ρ₀ UL UR n = normalVel ρ₀ UR n - normalVel ρ₀ UL n := rfl

theorem avgNormalVel_swap (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    avgNormalVel ρ₀ UR UL n = avgNormalVel ρ₀ UL UR n := by
  simp [avgNormalVel, arithAvg, add_comm]

@[simp]
theorem avgNormalVel_neg_normal (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    avgNormalVel ρ₀ UL UR (-n) = -avgNormalVel ρ₀ UL UR n := by
  simp [avgNormalVel, arithAvg]; ring

theorem jumpNormalVel_swap (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    jumpNormalVel ρ₀ UR UL n = -jumpNormalVel ρ₀ UL UR n := by
  simp [jumpNormalVel]

@[simp]
theorem jumpNormalVel_neg_normal (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    jumpNormalVel ρ₀ UL UR (-n) = -jumpNormalVel ρ₀ UL UR n := by
  simp [jumpNormalVel]; ring

/-- Straight-path DLM generalized jump for distortion:
`\mathcal{J}_A^{\mathrm{lin}} = \overline v_n Δ A + (A_c Δ v) ⊗ n`. -/
noncomputable def straightPathJumpA (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let vL := recoveredVelocity ρ₀ UL
  let vR := recoveredVelocity ρ₀ UR
  let dA := UR.A - UL.A
  let Ac := (1 / 2 : ℝ) • (UL.A + UR.A)
  avgNormalVel ρ₀ UL UR n • dA + vecOuter (Ac *ᵥ (vR - vL)) n

/-- Definitional equation for `straightPathJumpA`. -/
theorem straightPathJumpA_def (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    straightPathJumpA ρ₀ UL UR n =
      avgNormalVel ρ₀ UL UR n • (UR.A - UL.A) +
        vecOuter (((1 / 2 : ℝ) • (UL.A + UR.A)) *ᵥ
          (recoveredVelocity ρ₀ UR - recoveredVelocity ρ₀ UL)) n := rfl

private theorem integral_unit_affine (c₀ c₁ : ℝ) :
    ∫ s in (0 : ℝ)..1, (c₀ + c₁ * s) = c₀ + c₁ / 2 := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ c₀ * t + (c₁ / 2) * (t * t)) (c₀ + c₁ * s) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ ↦ c₀ * t) (c₀ * 1) s := (hasDerivAt_id s).const_mul c₀
    have h2 : HasDerivAt (fun t : ℝ ↦ (c₁ / 2) * (t * t)) ((c₁ / 2) * (1 * s + s * 1)) s :=
      ((hasDerivAt_id s).mul (hasDerivAt_id s)).const_mul (c₁ / 2)
    convert h1.fun_add h2 using 1
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ c₀ + c₁ * s) MeasureTheory.volume 0 1 :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

/-- **Straight-path Dal Maso–LeFloch–Murat integral derivation**: along
`\Phi_A^{\rm lin}(s) = A_L + s (A_R - A_L)` and `\Phi_v^{\rm lin}(s) = v_L + s (v_R - v_L)`,
both the conservative-plus-path-integral formula
`f_A(A_R, v_R; n) - f_A(A_L, v_L; n) + \int_0^1 B_n(\Phi_v(s))(A_R - A_L) \, ds` and the direct
quasilinear path integral
`\int_0^1 [(\Phi_v(s) \cdot n)(A_R - A_L) + (\Phi_A(s)(v_R - v_L)) \otimes n] \, ds`
evaluate entrywise to `straightPathJumpA ρ₀ UL UR n`. -/
theorem dlmStraightPathJumpA_eq (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ)
    (i k : Fin 3) :
    let vL := recoveredVelocity ρ₀ UL
    let vR := recoveredVelocity ρ₀ UR
    let dA := UR.A - UL.A
    let dv := vR - vL
    normalDistortionFlux UR.A vR n i k - normalDistortionFlux UL.A vL n i k +
        (∫ s in (0 : ℝ)..1, normalNonconsOp (vL + s • dv) n dA i k) =
      straightPathJumpA ρ₀ UL UR n i k ∧
    (∫ s in (0 : ℝ)..1,
        (((vL + s • dv) ⬝ᵥ n) * dA i k + vecOuter ((UL.A + s • dA) *ᵥ dv) n i k)) =
      straightPathJumpA ρ₀ UL UR n i k := by
  intro vL vR dA dv
  constructor
  · have haff : (fun s : ℝ ↦ normalNonconsOp (vL + s • dv) n dA i k) =
        fun s : ℝ ↦ ((vL ⬝ᵥ n) * dA i k - (dA *ᵥ vL) i * n k) +
          ((dv ⬝ᵥ n) * dA i k - (dA *ᵥ dv) i * n k) * s := by
      ext s
      simp only [normalNonconsOp_apply, add_dotProduct, smul_dotProduct, smul_eq_mul,
        Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply]
      ring
    rw [haff, integral_unit_affine]
    simp only [normalDistortionFlux_apply, straightPathJumpA, avgNormalVel, arithAvg, normalVel,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecOuter_apply, Matrix.mulVec, dotProduct,
      Matrix.sub_apply, Pi.sub_apply, Fin.sum_univ_three, vL, vR, dA, dv]
    ring
  · have haff : (fun s : ℝ ↦
        ((vL + s • dv) ⬝ᵥ n) * dA i k + vecOuter ((UL.A + s • dA) *ᵥ dv) n i k) =
        fun s : ℝ ↦ ((vL ⬝ᵥ n) * dA i k + (UL.A *ᵥ dv) i * n k) +
          ((dv ⬝ᵥ n) * dA i k + (dA *ᵥ dv) i * n k) * s := by
      ext s
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, vecOuter_apply,
        Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply]
      ring
    rw [haff, integral_unit_affine]
    simp only [straightPathJumpA, avgNormalVel, arithAvg, normalVel, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, vecOuter_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply,
      Pi.sub_apply, Fin.sum_univ_three, vL, vR, dA, dv]
    ring

/-- Left endpoint allocation of the straight-path DLM baseline for distortion:
`\mathcal{H}_{A,0}^- = \frac{1}{2} \overline v_n Δ A + \frac{1}{2} (A_L Δ v) ⊗ n`. -/
noncomputable def baselineFluctAMinus (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let dA := UR.A - UL.A
  let dv := recoveredVelocity ρ₀ UR - recoveredVelocity ρ₀ UL
  ((1 / 2 : ℝ) * avgNormalVel ρ₀ UL UR n) • dA + (1 / 2 : ℝ) • vecOuter (UL.A *ᵥ dv) n

/-- Definitional equation for `baselineFluctAMinus`. -/
theorem baselineFluctAMinus_def (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    baselineFluctAMinus ρ₀ UL UR n =
      ((1 / 2 : ℝ) * avgNormalVel ρ₀ UL UR n) • (UR.A - UL.A) +
        (1 / 2 : ℝ) • vecOuter (UL.A *ᵥ (recoveredVelocity ρ₀ UR - recoveredVelocity ρ₀ UL)) n :=
  rfl

/-- Right endpoint allocation of the straight-path DLM baseline for distortion:
`\mathcal{H}_{A,0}^+ = \frac{1}{2} \overline v_n Δ A + \frac{1}{2} (A_R Δ v) ⊗ n`. -/
noncomputable def baselineFluctAPlus (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let dA := UR.A - UL.A
  let dv := recoveredVelocity ρ₀ UR - recoveredVelocity ρ₀ UL
  ((1 / 2 : ℝ) * avgNormalVel ρ₀ UL UR n) • dA + (1 / 2 : ℝ) • vecOuter (UR.A *ᵥ dv) n

/-- Definitional equation for `baselineFluctAPlus`. -/
theorem baselineFluctAPlus_def (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    baselineFluctAPlus ρ₀ UL UR n =
      ((1 / 2 : ℝ) * avgNormalVel ρ₀ UL UR n) • (UR.A - UL.A) +
        (1 / 2 : ℝ) • vecOuter (UR.A *ᵥ (recoveredVelocity ρ₀ UR - recoveredVelocity ρ₀ UL)) n :=
  rfl

/-- Standard half-split average allocation `\mathcal{H}_{A,\mathrm{avg}}^\mp = \frac{1}{2}
\mathcal{J}_A^{\mathrm{lin}}` of the straight-path DLM distortion jump. -/
noncomputable def avgFluctA (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • straightPathJumpA ρ₀ UL UR n

/-- Definitional equation for `avgFluctA`. -/
theorem avgFluctA_def (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    avgFluctA ρ₀ UL UR n = (1 / 2 : ℝ) • straightPathJumpA ρ₀ UL UR n := rfl

/-- **Endpoint versus average allocation**: the endpoint pair `\mathcal{H}_{A,0}^\mp` differs from
the standard half-split `\mathcal{H}_{A,\mathrm{avg}} = \frac{1}{2} \mathcal{J}_A^{\mathrm{lin}}`
by `\mp \frac{1}{4} (Δ A \, Δ v) \otimes n`, and both choices share the same DLM sum. -/
theorem avgFluctA_diff_eq (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    let dA := UR.A - UL.A
    let dv := recoveredVelocity ρ₀ UR - recoveredVelocity ρ₀ UL
    baselineFluctAMinus ρ₀ UL UR n - avgFluctA ρ₀ UL UR n =
      (-(1 / 4 : ℝ)) • vecOuter (dA *ᵥ dv) n ∧
    baselineFluctAPlus ρ₀ UL UR n - avgFluctA ρ₀ UL UR n =
      (1 / 4 : ℝ) • vecOuter (dA *ᵥ dv) n ∧
    avgFluctA ρ₀ UL UR n + avgFluctA ρ₀ UL UR n = straightPathJumpA ρ₀ UL UR n := by
  intro dA dv
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [baselineFluctAMinus, avgFluctA, straightPathJumpA, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecOuter_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, dA, dv]
    ring
  · ext i j
    simp only [baselineFluctAPlus, avgFluctA, straightPathJumpA, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecOuter_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, dA, dv]
    ring
  · ext i j
    simp only [avgFluctA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- The straight-path endpoint allocations sum to the straight-path DLM generalized jump
`\mathcal{J}_A^{\mathrm{lin}}` (path-sum consistency of the baseline). -/
theorem baselineFluctA_add (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    baselineFluctAMinus ρ₀ UL UR n + baselineFluctAPlus ρ₀ UL UR n =
      straightPathJumpA ρ₀ UL UR n := by
  ext i j
  simp only [baselineFluctAMinus, baselineFluctAPlus, straightPathJumpA, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, vecOuter_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply]
  simp only [Fin.sum_univ_three]
  ring

/-- Fixed-normal exchange symmetry
`\mathcal{H}_{A,0}^-(U_R, U_L; n) = -\mathcal{H}_{A,0}^+(U_L, U_R; n)`. -/
theorem baselineFluctAMinus_swap (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    baselineFluctAMinus ρ₀ UR UL n = -baselineFluctAPlus ρ₀ UL UR n := by
  ext i j
  simp only [baselineFluctAMinus, baselineFluctAPlus, Matrix.neg_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, vecOuter_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply,
    Pi.sub_apply, avgNormalVel_swap]
  simp only [Fin.sum_univ_three]
  ring

/-- Oddness in the normal vector
`\mathcal{H}_{A,0}^-(U_L, U_R; -n) = -\mathcal{H}_{A,0}^-(U_L, U_R; n)`. -/
theorem baselineFluctAMinus_neg_normal (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    baselineFluctAMinus ρ₀ UL UR (-n) = -baselineFluctAMinus ρ₀ UL UR n := by
  ext i j
  simp only [baselineFluctAMinus, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, vecOuter_apply, Pi.neg_apply, avgNormalVel_neg_normal]
  ring

/-- Oddness in the normal vector
`\mathcal{H}_{A,0}^+(U_L, U_R; -n) = -\mathcal{H}_{A,0}^+(U_L, U_R; n)`. -/
theorem baselineFluctAPlus_neg_normal (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    baselineFluctAPlus ρ₀ UL UR (-n) = -baselineFluctAPlus ρ₀ UL UR n := by
  ext i j
  simp only [baselineFluctAPlus, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, vecOuter_apply, Pi.neg_apply, avgNormalVel_neg_normal]
  ring

/-- Straight-path left baseline fluctuation for thermal impulse `J`:
`\mathcal{H}_{J,0}^- = \frac{1}{2} \overline v_n Δ J + \frac{1}{2} (J_L \cdot Δ v + Δ T) n`. -/
noncomputable def baselineFluctJMinus (C : GPRClosure) (UL UR : ReducedGPRState)
    (n : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let dJ := UR.J - UL.J
  let dv := recoveredVelocity C.ρ₀ UR - recoveredVelocity C.ρ₀ UL
  let dT := C.temperature UR - C.temperature UL
  ((1 / 2 : ℝ) * avgNormalVel C.ρ₀ UL UR n) • dJ +
    ((1 / 2 : ℝ) * (UL.J ⬝ᵥ dv + dT)) • n

/-- Definitional equation for `baselineFluctJMinus`. -/
theorem baselineFluctJMinus_def (C : GPRClosure) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    baselineFluctJMinus C UL UR n =
      ((1 / 2 : ℝ) * avgNormalVel C.ρ₀ UL UR n) • (UR.J - UL.J) +
        ((1 / 2 : ℝ) *
          (UL.J ⬝ᵥ (recoveredVelocity C.ρ₀ UR - recoveredVelocity C.ρ₀ UL) +
            (C.temperature UR - C.temperature UL))) • n := rfl

/-- Straight-path right baseline fluctuation for thermal impulse `J`:
`\mathcal{H}_{J,0}^+ = \frac{1}{2} \overline v_n Δ J + \frac{1}{2} (J_R \cdot Δ v + Δ T) n`. -/
noncomputable def baselineFluctJPlus (C : GPRClosure) (UL UR : ReducedGPRState)
    (n : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let dJ := UR.J - UL.J
  let dv := recoveredVelocity C.ρ₀ UR - recoveredVelocity C.ρ₀ UL
  let dT := C.temperature UR - C.temperature UL
  ((1 / 2 : ℝ) * avgNormalVel C.ρ₀ UL UR n) • dJ +
    ((1 / 2 : ℝ) * (UR.J ⬝ᵥ dv + dT)) • n

/-- Definitional equation for `baselineFluctJPlus`. -/
theorem baselineFluctJPlus_def (C : GPRClosure) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    baselineFluctJPlus C UL UR n =
      ((1 / 2 : ℝ) * avgNormalVel C.ρ₀ UL UR n) • (UR.J - UL.J) +
        ((1 / 2 : ℝ) *
          (UR.J ⬝ᵥ (recoveredVelocity C.ρ₀ UR - recoveredVelocity C.ρ₀ UL) +
            (C.temperature UR - C.temperature UL))) • n := rfl

/-- Straight-path sum `\mathcal{H}_{J,0}^- + \mathcal{H}_{J,0}^+ = \overline v_n Δ J +
(\overline J \cdot Δ v + Δ T) n`. -/
theorem baselineFluctJ_add (C : GPRClosure) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    baselineFluctJMinus C UL UR n + baselineFluctJPlus C UL UR n =
      avgNormalVel C.ρ₀ UL UR n • (UR.J - UL.J) +
        ((((1 / 2 : ℝ) • (UL.J + UR.J)) ⬝ᵥ
          (recoveredVelocity C.ρ₀ UR - recoveredVelocity C.ρ₀ UL)) +
            (C.temperature UR - C.temperature UL)) • n := by
  ext i
  simp only [baselineFluctJMinus, baselineFluctJPlus, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    dotProduct, Fin.sum_univ_three]
  ring

/-- Fixed-normal exchange symmetry
`\mathcal{H}_{J,0}^-(U_R, U_L; n) = -\mathcal{H}_{J,0}^+(U_L, U_R; n)`. -/
theorem baselineFluctJMinus_swap (C : GPRClosure) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    baselineFluctJMinus C UR UL n = -baselineFluctJPlus C UL UR n := by
  ext i
  simp only [baselineFluctJMinus, baselineFluctJPlus, Pi.neg_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Pi.sub_apply, dotProduct, avgNormalVel_swap]
  simp only [Fin.sum_univ_three]
  ring

/-- Oddness in normal `\mathcal{H}_{J,0}^-(U_L, U_R; -n) = -\mathcal{H}_{J,0}^-(U_L, U_R; n)`. -/
theorem baselineFluctJMinus_neg_normal (C : GPRClosure) (UL UR : ReducedGPRState)
    (n : Fin 3 → ℝ) :
    baselineFluctJMinus C UL UR (-n) = -baselineFluctJMinus C UL UR n := by
  ext i
  simp only [baselineFluctJMinus, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    avgNormalVel_neg_normal]
  ring

/-- Oddness in normal `\mathcal{H}_{J,0}^+(U_L, U_R; -n) = -\mathcal{H}_{J,0}^+(U_L, U_R; n)`. -/
theorem baselineFluctJPlus_neg_normal (C : GPRClosure) (UL UR : ReducedGPRState)
    (n : Fin 3 → ℝ) :
    baselineFluctJPlus C UL UR (-n) = -baselineFluctJPlus C UL UR n := by
  ext i
  simp only [baselineFluctJPlus, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    avgNormalVel_neg_normal]
  ring

/-- Arithmetic central determinant flux `h_G^t = F_\rho^0 / \rho_0 = \frac{1}{2}(h_L + h_R)`. -/
noncomputable def targetDetFlux (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) : ℝ :=
  arithAvg (physDetFlux UL.A (recoveredVelocity ρ₀ UL) n)
    (physDetFlux UR.A (recoveredVelocity ρ₀ UR) n)

/-- Definitional equation for `targetDetFlux`. -/
theorem targetDetFlux_def (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    targetDetFlux ρ₀ UL UR n =
      arithAvg (physDetFlux UL.A (recoveredVelocity ρ₀ UL) n)
        (physDetFlux UR.A (recoveredVelocity ρ₀ UR) n) := rfl

/-- Arithmetic central mass flux `F_\rho^0 = \frac{1}{2}(\rho_L v_{n,L} + \rho_R v_{n,R})`. -/
noncomputable def centralMassFlux (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) : ℝ :=
  arithAvg (physMassFlux ρ₀ UL n) (physMassFlux ρ₀ UR n)

/-- Definitional equation for `centralMassFlux`. -/
theorem centralMassFlux_def (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    centralMassFlux ρ₀ UL UR n = arithAvg (physMassFlux ρ₀ UL n) (physMassFlux ρ₀ UR n) := rfl

/-- Exact relation `F_\rho^0 = \rho_0 h_G^t`. -/
theorem centralMassFlux_eq_rho0_mul_targetDetFlux (ρ₀ : ℝ) (UL UR : ReducedGPRState)
    (n : Fin 3 → ℝ) :
    centralMassFlux ρ₀ UL UR n = ρ₀ * targetDetFlux ρ₀ UL UR n := by
  simp only [centralMassFlux, targetDetFlux, arithAvg, physMassFlux_eq_rho0_mul_physDetFlux]
  ring

theorem targetDetFlux_swap (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    targetDetFlux ρ₀ UR UL n = targetDetFlux ρ₀ UL UR n := by
  simp [targetDetFlux, arithAvg, add_comm]

@[simp]
theorem targetDetFlux_neg_normal (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    targetDetFlux ρ₀ UL UR (-n) = -targetDetFlux ρ₀ UL UR n := by
  simp [targetDetFlux, arithAvg, physDetFlux_def, dotProduct_neg]; ring

/-- Left endpoint candidate determinant flux `h_{0,L} = h_L + w_L : \mathcal{H}_{A,0}^-`. -/
noncomputable def baselineDetCandL (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) : ℝ :=
  physDetFlux UL.A (recoveredVelocity ρ₀ UL) n +
    frobeniusInner UL.A.cofactor (baselineFluctAMinus ρ₀ UL UR n)

/-- Definitional equation for `baselineDetCandL`. -/
theorem baselineDetCandL_def (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    baselineDetCandL ρ₀ UL UR n =
      physDetFlux UL.A (recoveredVelocity ρ₀ UL) n +
        frobeniusInner UL.A.cofactor (baselineFluctAMinus ρ₀ UL UR n) := rfl

/-- Right endpoint candidate determinant flux `h_{0,R} = h_R - w_R : \mathcal{H}_{A,0}^+`. -/
noncomputable def baselineDetCandR (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) : ℝ :=
  physDetFlux UR.A (recoveredVelocity ρ₀ UR) n -
    frobeniusInner UR.A.cofactor (baselineFluctAPlus ρ₀ UL UR n)

/-- Definitional equation for `baselineDetCandR`. -/
theorem baselineDetCandR_def (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    baselineDetCandR ρ₀ UL UR n =
      physDetFlux UR.A (recoveredVelocity ρ₀ UR) n -
        frobeniusInner UR.A.cofactor (baselineFluctAPlus ρ₀ UL UR n) := rfl

/-- Exact closed-form evaluation of `h_{0,L}`. -/
theorem baselineDetCandL_eq (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    baselineDetCandL ρ₀ UL UR n =
      (1 / 2 : ℝ) * (physDetFlux UL.A (recoveredVelocity ρ₀ UL) n +
        physDetFlux UR.A (recoveredVelocity ρ₀ UR) n) -
        (1 / 4 : ℝ) * jumpNormalVel ρ₀ UL UR n * (UR.A.det - UL.A.det) -
        (1 / 4 : ℝ) * avgNormalVel ρ₀ UL UR n *
          (quadJumpPoly UL.A UR.A - cubicJumpPoly UL.A UR.A) := by
  have hdv : frobeniusInner UL.A.cofactor
      (vecOuter (UL.A *ᵥ (recoveredVelocity ρ₀ UR - recoveredVelocity ρ₀ UL)) n) =
      UL.A.det * ((recoveredVelocity ρ₀ UR - recoveredVelocity ρ₀ UL) ⬝ᵥ n) := by
    simpa [normalDistortionFlux_def] using
      frobeniusInner_cofactor_normalDistortionFlux UL.A
        (recoveredVelocity ρ₀ UR - recoveredVelocity ρ₀ UL) n
  have hdot : (recoveredVelocity ρ₀ UR - recoveredVelocity ρ₀ UL) ⬝ᵥ n =
      jumpNormalVel ρ₀ UL UR n := by
    simp [jumpNormalVel, normalVel, sub_dotProduct]
  have hdA := frobeniusInner_cofactor_left_sub UL.A UR.A
  rw [baselineDetCandL, baselineFluctAMinus, frobeniusInner_add_right, frobeniusInner_smul_right,
    frobeniusInner_smul_right, hdv, hdot, hdA, physDetFlux_def, physDetFlux_def]
  simp only [avgNormalVel, jumpNormalVel, normalVel, arithAvg]
  ring

/-- Exact closed-form evaluation of `h_{0,R}`. -/
theorem baselineDetCandR_eq (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    baselineDetCandR ρ₀ UL UR n =
      (1 / 2 : ℝ) * (physDetFlux UL.A (recoveredVelocity ρ₀ UL) n +
        physDetFlux UR.A (recoveredVelocity ρ₀ UR) n) -
        (1 / 4 : ℝ) * jumpNormalVel ρ₀ UL UR n * (UR.A.det - UL.A.det) -
        (1 / 4 : ℝ) * avgNormalVel ρ₀ UL UR n *
          (quadJumpPoly UL.A UR.A + cubicJumpPoly UL.A UR.A) := by
  have hdv : frobeniusInner UR.A.cofactor
      (vecOuter (UR.A *ᵥ (recoveredVelocity ρ₀ UR - recoveredVelocity ρ₀ UL)) n) =
      UR.A.det * ((recoveredVelocity ρ₀ UR - recoveredVelocity ρ₀ UL) ⬝ᵥ n) := by
    simpa [normalDistortionFlux_def] using
      frobeniusInner_cofactor_normalDistortionFlux UR.A
        (recoveredVelocity ρ₀ UR - recoveredVelocity ρ₀ UL) n
  have hdot : (recoveredVelocity ρ₀ UR - recoveredVelocity ρ₀ UL) ⬝ᵥ n =
      jumpNormalVel ρ₀ UL UR n := by
    simp [jumpNormalVel, normalVel, sub_dotProduct]
  have hdA := frobeniusInner_cofactor_right_sub UL.A UR.A
  rw [baselineDetCandR, baselineFluctAPlus, frobeniusInner_add_right, frobeniusInner_smul_right,
    frobeniusInner_smul_right, hdv, hdot, hdA, physDetFlux_def, physDetFlux_def]
  simp only [avgNormalVel, jumpNormalVel, normalVel, arithAvg]
  ring

/-- **Cubic baseline determinant defect**:
`h_{0,L} - h_{0,R} = \frac{1}{2} \overline v_n d_{\Delta A}`. -/
theorem baselineDetDefect_eq (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    baselineDetCandL ρ₀ UL UR n - baselineDetCandR ρ₀ UL UR n =
      (1 / 2 : ℝ) * avgNormalVel ρ₀ UL UR n * cubicJumpPoly UL.A UR.A := by
  rw [baselineDetCandL_eq, baselineDetCandR_eq]
  ring

/-- Left projection residual `R_L^G = h_G^t - h_{0,L}`. -/
noncomputable def projResidualL (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) : ℝ :=
  targetDetFlux ρ₀ UL UR n - baselineDetCandL ρ₀ UL UR n

/-- Definitional equation for `projResidualL`. -/
theorem projResidualL_def (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    projResidualL ρ₀ UL UR n = targetDetFlux ρ₀ UL UR n - baselineDetCandL ρ₀ UL UR n := rfl

/-- Right projection residual `R_R^G = h_{0,R} - h_G^t`. -/
noncomputable def projResidualR (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) : ℝ :=
  baselineDetCandR ρ₀ UL UR n - targetDetFlux ρ₀ UL UR n

/-- Definitional equation for `projResidualR`. -/
theorem projResidualR_def (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    projResidualR ρ₀ UL UR n = baselineDetCandR ρ₀ UL UR n - targetDetFlux ρ₀ UL UR n := rfl

/-- Closed form of the left projection residual:
`R_L^G = \frac{1}{4} Δ g \, Δ v_n + \frac{1}{4} \overline v_n (a_{\Delta A} - d_{\Delta A})`. -/
theorem projResidualL_eq (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    projResidualL ρ₀ UL UR n =
      (1 / 4 : ℝ) * (UR.A.det - UL.A.det) * jumpNormalVel ρ₀ UL UR n +
        (1 / 4 : ℝ) * avgNormalVel ρ₀ UL UR n *
          (quadJumpPoly UL.A UR.A - cubicJumpPoly UL.A UR.A) := by
  rw [projResidualL, baselineDetCandL_eq]
  simp only [targetDetFlux, arithAvg]
  ring

/-- Closed form of the right projection residual:
`R_R^G = -\frac{1}{4} Δ g \, Δ v_n - \frac{1}{4} \overline v_n (a_{\Delta A} + d_{\Delta A})`. -/
theorem projResidualR_eq (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    projResidualR ρ₀ UL UR n =
      -(1 / 4 : ℝ) * (UR.A.det - UL.A.det) * jumpNormalVel ρ₀ UL UR n -
        (1 / 4 : ℝ) * avgNormalVel ρ₀ UL UR n *
          (quadJumpPoly UL.A UR.A + cubicJumpPoly UL.A UR.A) := by
  rw [projResidualR, baselineDetCandR_eq]
  simp only [targetDetFlux, arithAvg]
  ring

/-- Exchange symmetry `R_L^G(U_R, U_L; n) = -R_R^G(U_L, U_R; n)`. -/
@[simp]
theorem projResidualL_swap (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    projResidualL ρ₀ UR UL n = -projResidualR ρ₀ UL UR n := by
  rw [projResidualL_eq, projResidualR_eq, jumpNormalVel_swap, avgNormalVel_swap,
    quadJumpPoly_swap, cubicJumpPoly_swap]
  ring

/-- Normal oddness `R_L^G(U_L, U_R; -n) = -R_L^G(U_L, U_R; n)`. -/
theorem projResidualL_neg_normal (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    projResidualL ρ₀ UL UR (-n) = -projResidualL ρ₀ UL UR n := by
  rw [projResidualL_eq, projResidualL_eq, jumpNormalVel_neg_normal, avgNormalVel_neg_normal]
  ring

/-- Normal oddness `R_R^G(U_L, U_R; -n) = -R_R^G(U_L, U_R; n)`. -/
@[simp]
theorem projResidualR_neg_normal (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    projResidualR ρ₀ UL UR (-n) = -projResidualR ρ₀ UL UR n := by
  rw [projResidualR_eq, projResidualR_eq, jumpNormalVel_neg_normal, avgNormalVel_neg_normal]
  ring

/-- Minimum-change nondissipative GC-FV left distortion fluctuation
`\mathcal{H}_A^{-,G} = \mathcal{H}_{A,0}^- + R_L^G P_L`. -/
noncomputable def gcFluctAMinus (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  baselineFluctAMinus ρ₀ UL UR n + projResidualL ρ₀ UL UR n • cofactorProjector UL.A

/-- Definitional equation for `gcFluctAMinus`. -/
theorem gcFluctAMinus_def (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    gcFluctAMinus ρ₀ UL UR n =
      baselineFluctAMinus ρ₀ UL UR n + projResidualL ρ₀ UL UR n • cofactorProjector UL.A := rfl

/-- Minimum-change nondissipative GC-FV right distortion fluctuation
`\mathcal{H}_A^{+,G} = \mathcal{H}_{A,0}^+ + R_R^G P_R`. -/
noncomputable def gcFluctAPlus (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  baselineFluctAPlus ρ₀ UL UR n + projResidualR ρ₀ UL UR n • cofactorProjector UR.A

/-- Definitional equation for `gcFluctAPlus`. -/
theorem gcFluctAPlus_def (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    gcFluctAPlus ρ₀ UL UR n =
      baselineFluctAPlus ρ₀ UL UR n + projResidualR ρ₀ UL UR n • cofactorProjector UR.A := rfl

/-- Fixed-normal exchange symmetry
`\mathcal{H}_A^{-,G}(U_R, U_L; n) = -\mathcal{H}_A^{+,G}(U_L, U_R; n)`. -/
theorem gcFluctAMinus_swap (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    gcFluctAMinus ρ₀ UR UL n = -gcFluctAPlus ρ₀ UL UR n := by
  rw [gcFluctAMinus, gcFluctAPlus, baselineFluctAMinus_swap, projResidualL_swap, neg_smul, neg_add]

/-- Oddness in normal
`\mathcal{H}_A^{-,G}(U_L, U_R; -n) = -\mathcal{H}_A^{-,G}(U_L, U_R; n)`. -/
theorem gcFluctAMinus_neg_normal (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    gcFluctAMinus ρ₀ UL UR (-n) = -gcFluctAMinus ρ₀ UL UR n := by
  rw [gcFluctAMinus, gcFluctAMinus, baselineFluctAMinus_neg_normal, projResidualL_neg_normal,
    neg_smul, neg_add]

/-- Oddness in normal
`\mathcal{H}_A^{+,G}(U_L, U_R; -n) = -\mathcal{H}_A^{+,G}(U_L, U_R; n)`. -/
theorem gcFluctAPlus_neg_normal (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    gcFluctAPlus ρ₀ UL UR (-n) = -gcFluctAPlus ρ₀ UL UR n := by
  rw [gcFluctAPlus, gcFluctAPlus, baselineFluctAPlus_neg_normal, projResidualR_neg_normal,
    neg_smul, neg_add]

/-- Face orientation identity
`\mathcal{H}_A^{-,G}(U_R, U_L; -n) = \mathcal{H}_A^{+,G}(U_L, U_R; n)`. -/
theorem gcFluctAMinus_swap_neg_normal (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    gcFluctAMinus ρ₀ UR UL (-n) = gcFluctAPlus ρ₀ UL UR n := by
  rw [gcFluctAMinus_neg_normal, gcFluctAMinus_swap, neg_neg]

/-- **Minimum-change determinant companion pair** (algebraic identities and unique constrained
optimality): for `g_L > 0` and `g_R > 0`:
1. `(\mathcal{H}_A^{-,G}, \mathcal{H}_A^{+,G})` is the unique minimizer of
   `\frac{1}{2}(‖\mathcal{H}^- - \mathcal{H}_{A,0}^-‖_F^2 +
   ‖\mathcal{H}^+ - \mathcal{H}_{A,0}^+‖_F^2)`
   subject to `w_L : \mathcal{H}^- = h_G^t - h_L` and `w_R : \mathcal{H}^+ = h_R - h_G^t`.
2. Both endpoints reconstruct `h_G^t`:
   `h_L + w_L : \mathcal{H}_A^{-,G} = h_R - w_R : \mathcal{H}_A^{+,G} = h_G^t`.
3. Tadmor's two-state companion identity holds:
   `w_L : \mathcal{H}_A^{-,G} + w_R : \mathcal{H}_A^{+,G} = h_R - h_L`.
4. Fixed-normal exchange symmetry holds:
   `\mathcal{H}_A^{-,G}(U_R, U_L; n) = -\mathcal{H}_A^{+,G}(U_L, U_R; n)`. -/
theorem lem_G_core_companion {ρ₀ : ℝ} {UL UR : ReducedGPRState}
    (hgL : 0 < UL.A.det) (hgR : 0 < UR.A.det) (n : Fin 3 → ℝ) :
    let hL := physDetFlux UL.A (recoveredVelocity ρ₀ UL) n
    let hR := physDetFlux UR.A (recoveredVelocity ρ₀ UR) n
    let ht := targetDetFlux ρ₀ UL UR n
    let HM := gcFluctAMinus ρ₀ UL UR n
    let HP := gcFluctAPlus ρ₀ UL UR n
    let H0M := baselineFluctAMinus ρ₀ UL UR n
    let H0P := baselineFluctAPlus ρ₀ UL UR n
    (hL + frobeniusInner UL.A.cofactor HM = ht ∧
      hR - frobeniusInner UR.A.cofactor HP = ht) ∧
    (frobeniusInner UL.A.cofactor HM + frobeniusInner UR.A.cofactor HP = hR - hL) ∧
    (gcFluctAMinus ρ₀ UR UL n = -HP) ∧
    (∀ XMinus XPlus : Matrix (Fin 3) (Fin 3) ℝ,
      frobeniusInner UL.A.cofactor XMinus = ht - hL →
      frobeniusInner UR.A.cofactor XPlus = hR - ht →
      (1 / 2 : ℝ) * (frobeniusNormSq (HM - H0M) + frobeniusNormSq (HP - H0P)) ≤
          (1 / 2 : ℝ) * (frobeniusNormSq (XMinus - H0M) + frobeniusNormSq (XPlus - H0P)) ∧
        ((1 / 2 : ℝ) * (frobeniusNormSq (XMinus - H0M) + frobeniusNormSq (XPlus - H0P)) =
            (1 / 2 : ℝ) * (frobeniusNormSq (HM - H0M) + frobeniusNormSq (HP - H0P)) →
          XMinus = HM ∧ XPlus = HP)) := by
  intro hL hR ht HM HP H0M H0P
  have hcL : UL.A.cofactor ≠ 0 := cofactor_ne_zero_of_det_ne_zero hgL.ne'
  have hcR : UR.A.cofactor ≠ 0 := cofactor_ne_zero_of_det_ne_zero hgR.ne'
  have hMinL : HM = frobeniusMinProj UL.A.cofactor H0M (ht - hL) := by
    rw [frobeniusMinProj_cofactor_eq]
    change H0M + projResidualL ρ₀ UL UR n • cofactorProjector UL.A =
      H0M + ((ht - hL) - frobeniusInner UL.A.cofactor H0M) • cofactorProjector UL.A
    have hres : projResidualL ρ₀ UL UR n = (ht - hL) - frobeniusInner UL.A.cofactor H0M := by
      simp [projResidualL, baselineDetCandL, ht, hL, H0M]; ring
    rw [hres]
  have hMinR : HP = frobeniusMinProj UR.A.cofactor H0P (hR - ht) := by
    rw [frobeniusMinProj_cofactor_eq]
    change H0P + projResidualR ρ₀ UL UR n • cofactorProjector UR.A =
      H0P + ((hR - ht) - frobeniusInner UR.A.cofactor H0P) • cofactorProjector UR.A
    have hres : projResidualR ρ₀ UL UR n = (hR - ht) - frobeniusInner UR.A.cofactor H0P := by
      simp [projResidualR, baselineDetCandR, ht, hR, H0P]; ring
    rw [hres]
  have hOptL := frobeniusMinProj_unique_minimizer hcL H0M (ht - hL)
  have hOptR := frobeniusMinProj_unique_minimizer hcR H0P (hR - ht)
  rw [← hMinL] at hOptL
  rw [← hMinR] at hOptR
  have hrecL : hL + frobeniusInner UL.A.cofactor HM = ht := by linarith [hOptL.1]
  have hrecR : hR - frobeniusInner UR.A.cofactor HP = ht := by linarith [hOptR.1]
  have hTad : frobeniusInner UL.A.cofactor HM + frobeniusInner UR.A.cofactor HP = hR - hL := by
    linarith [hOptL.1, hOptR.1]
  refine ⟨⟨hrecL, hrecR⟩, hTad, gcFluctAMinus_swap ρ₀ UL UR n, fun XMinus XPlus hXM hXP ↦ ?_⟩
  rcases hOptL.2 XMinus hXM with ⟨hleL, heqL⟩
  rcases hOptR.2 XPlus hXP with ⟨hleR, heqR⟩
  refine ⟨by linarith, fun hsum ↦ ?_⟩
  have hL0 : (1 / 2 : ℝ) * frobeniusNormSq (XMinus - H0M) =
      (1 / 2 : ℝ) * frobeniusNormSq (HM - H0M) := by linarith
  have hR0 : (1 / 2 : ℝ) * frobeniusNormSq (XPlus - H0P) =
      (1 / 2 : ℝ) * frobeniusNormSq (HP - H0P) := by linarith
  exact ⟨heqL.mp hL0, heqR.mp hR0⟩

/-- Continuity of the `3 × 3` cofactor map. -/
theorem continuous_cofactor3 :
    Continuous (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A.cofactor) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hadj : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, A.cofactor i j =
      (Matrix.of ![![A 1 1 * A 2 2 - A 1 2 * A 2 1, -(A 0 1 * A 2 2) + A 0 2 * A 2 1,
          A 0 1 * A 1 2 - A 0 2 * A 1 1],
        ![-(A 1 0 * A 2 2) + A 1 2 * A 2 0, A 0 0 * A 2 2 - A 0 2 * A 2 0,
          -(A 0 0 * A 1 2) + A 0 2 * A 1 0],
        ![A 1 0 * A 2 1 - A 1 1 * A 2 0, -(A 0 0 * A 2 1) + A 0 1 * A 2 0,
          A 0 0 * A 1 1 - A 0 1 * A 1 0]]) j i := fun A ↦ by
    change A.adjugate j i = _
    rw [Matrix.adjugate_fin_three]
  simp_rw [hadj]
  fin_cases j <;> fin_cases i <;> simp only [Matrix.of_apply] <;> fun_prop

/-- **Smooth equal-state regularity of the companion projection**: on any state `U` with
`ρ₀ ≠ 0` and `\det U.A ≠ 0`, along every direction `τ ↦ (U, U + τ • V)`:
1. Every entry of both endpoint corrections `R_L^G(U, U + τ V) P_L(U)` and
   `R_R^G(U, U + τ V) P_R(U + τ V)` has zero derivative at `τ = 0` (`HasDerivAt ... 0 0`), hence
   vanishes at second order as `τ → 0` independently of `V` and leaves the diagonal value and
   first diagonal linearization unchanged.
2. On every closed interval `|τ| ≤ r₀` where `|g(τ)| ≥ δ₀ > 0`, `|R_L^G| ≤ C₀ τ^2` and
   `|R_R^G| ≤ C₀ τ^2` explicitly. -/
theorem gcFluctA_smooth_equal_state_regularity {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0)
    {U V : ReducedGPRState} (hg : U.A.det ≠ 0) (n : Fin 3 → ℝ) :
    (∀ i j : Fin 3,
      HasDerivAt (fun τ : ℝ ↦ (projResidualL ρ₀ U (U + τ • V) n • cofactorProjector U.A) i j)
        0 0) ∧
    (∀ i j : Fin 3,
      HasDerivAt
        (fun τ : ℝ ↦ (projResidualR ρ₀ U (U + τ • V) n • cofactorProjector (U + τ • V).A) i j)
        0 0) ∧
    ∀ r₀ δ₀ : ℝ, 0 < r₀ → 0 < δ₀ →
      (∀ τ : ℝ, |τ| ≤ r₀ → δ₀ ≤ |(U.A + τ • V.A).det|) →
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ τ : ℝ, |τ| ≤ r₀ →
        |projResidualL ρ₀ U (U + τ • V) n| ≤ C₀ * τ ^ 2 ∧
        |projResidualR ρ₀ U (U + τ • V) n| ≤ C₀ * τ ^ 2 := by
  let g : ℝ → ℝ := fun τ ↦ (U.A + τ • V.A).det
  let vn : ℝ → ℝ := fun τ ↦ normalVel ρ₀ (U + τ • V) n
  let aτ : ℝ → ℝ := fun τ ↦ quadJumpPoly U.A (U.A + τ • V.A)
  let dτ : ℝ → ℝ := fun τ ↦ cubicJumpPoly U.A (U.A + τ • V.A)
  have hg_diff : DifferentiableAt ℝ g 0 := by
    have h_entry : ∀ i j : Fin 3,
        HasDerivAt (fun τ : ℝ ↦ (U.A + τ • V.A) i j) (V.A i j) 0 := by
      intro i j
      have h1 : HasDerivAt (fun τ : ℝ ↦ U.A i j + τ * V.A i j) (0 + 1 * V.A i j) 0 :=
        (hasDerivAt_const (0 : ℝ) (U.A i j)).fun_add
          ((hasDerivAt_id (0 : ℝ)).mul_const (V.A i j))
      simpa using h1
    exact (hasDerivAt_det h_entry).differentiableAt
  have hg_poly : ∃ p₁ p₂ p₃ : ℝ, ∀ τ : ℝ, g τ - U.A.det = p₁ * τ + p₂ * τ ^ 2 + p₃ * τ ^ 3 := by
    refine ⟨frobeniusInner U.A.cofactor V.A,
      (1 / 2 : ℝ) * frobeniusInner (tensorCross U.A V.A) V.A,
      V.A.det, fun τ ↦ ?_⟩
    have hp := det_sub_eq_polarization U.A (U.A + τ • V.A)
    have hdiff : (U.A + τ • V.A) - U.A = τ • V.A := by ext i j; simp
    have havg : (1 / 2 : ℝ) • (U.A + (U.A + τ • V.A)) = U.A + (τ / 2 : ℝ) • V.A := by
      ext i j; simp; ring
    rw [cubicJumpPoly_def, hdiff] at hp
    have hd : (τ • V.A).det = τ ^ 3 * V.A.det := by
      rw [Matrix.det_smul, Fintype.card_fin]
    have havg_mul : frobeniusInner ((1 / 2 : ℝ) • (U.A + (U.A + τ • V.A))).cofactor (τ • V.A) =
        τ * frobeniusInner U.A.cofactor V.A +
          (τ ^ 2 / 2 : ℝ) * frobeniusInner (tensorCross U.A V.A) V.A +
          (3 * τ ^ 3 / 4 : ℝ) * V.A.det := by
      rw [havg, cofactor_eq_half_tensorCross, tensorCross_add_left, tensorCross_add_right,
        tensorCross_add_right, tensorCross_smul_left, tensorCross_smul_right,
        tensorCross_smul_left, tensorCross_smul_right,
        frobeniusInner_smul_left, frobeniusInner_smul_right,
        frobeniusInner_add_left, frobeniusInner_add_left, frobeniusInner_add_left,
        frobeniusInner_smul_left, frobeniusInner_smul_left, frobeniusInner_smul_left,
        frobeniusInner_smul_left]
      have hc1 : frobeniusInner (tensorCross U.A U.A) V.A =
          2 * frobeniusInner U.A.cofactor V.A := by
        rw [cofactor_eq_half_tensorCross, frobeniusInner_smul_left]; ring
      have hc2 : frobeniusInner (tensorCross V.A U.A) V.A =
          frobeniusInner (tensorCross U.A V.A) V.A := by rw [tensorCross_comm]
      have hc3 : frobeniusInner (tensorCross V.A V.A) V.A = 6 * V.A.det := by
        rw [det_eq_one_sixth_tensorCross]; ring
      rw [hc1, hc2, hc3]
      ring
    rw [hd, havg_mul] at hp
    change g τ - U.A.det = _
    dsimp [g]
    rw [hp]
    ring
  rcases hg_poly with ⟨p₁, p₂, p₃, hg_poly⟩
  have hvn_form : ∀ τ : ℝ, vn τ = (ρ₀ * g τ)⁻¹ * (U.Y.m ⬝ᵥ n + τ * (V.Y.m ⬝ᵥ n)) := by
    intro τ
    simp only [vn, normalVel, recoveredVelocity_def, recoveredDensity_def, ReducedGPRState.add_A,
      ReducedGPRState.smul_A, ReducedGPRState.add_Y, ReducedGPRState.smul_Y,
      ConsBlock.add_m, ConsBlock.smul_m, smul_dotProduct, smul_eq_mul, add_dotProduct, g]
  have hvn_diff : HasDerivAt vn (deriv vn 0) 0 := by
    have hρ0 : ρ₀ * g 0 ≠ 0 := by
      have : g 0 = U.A.det := by simp [g]
      rw [this]; exact mul_ne_zero hρ₀ hg
    have hd_num : HasDerivAt (fun τ : ℝ ↦ U.Y.m ⬝ᵥ n + τ * (V.Y.m ⬝ᵥ n)) (V.Y.m ⬝ᵥ n) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ U.Y.m ⬝ᵥ n + τ * (V.Y.m ⬝ᵥ n)) (0 + 1 * (V.Y.m ⬝ᵥ n)) 0 :=
        (hasDerivAt_const (0 : ℝ) (U.Y.m ⬝ᵥ n)).fun_add
          ((hasDerivAt_id (0 : ℝ)).mul_const (V.Y.m ⬝ᵥ n))
      simpa using h1
    have hd_inv : HasDerivAt (fun τ : ℝ ↦ (ρ₀ * g τ)⁻¹)
        (-(deriv (fun τ : ℝ ↦ ρ₀ * g τ) 0) / (ρ₀ * g 0) ^ 2) 0 := by
      have hd_den : HasDerivAt (fun τ : ℝ ↦ ρ₀ * g τ) (deriv (fun τ : ℝ ↦ ρ₀ * g τ) 0) 0 :=
        (hg_diff.const_mul ρ₀).hasDerivAt
      exact hd_den.inv hρ0
    have hd_prod := hd_inv.mul hd_num
    have hfn : vn = fun τ : ℝ ↦ (ρ₀ * g τ)⁻¹ * (U.Y.m ⬝ᵥ n + τ * (V.Y.m ⬝ᵥ n)) :=
      funext hvn_form
    rw [hfn]
    exact hd_prod.differentiableAt.hasDerivAt
  have ha_eq : ∀ τ : ℝ,
      aτ τ = τ ^ 2 * frobeniusInner (tensorCross (U.A + (τ / 2 : ℝ) • V.A) V.A) V.A := by
    intro τ
    have hdiff : (U.A + τ • V.A) - U.A = τ • V.A := by ext i j; simp
    have havg : (1 / 2 : ℝ) • (U.A + (U.A + τ • V.A)) = U.A + (τ / 2 : ℝ) • V.A := by
      ext i j; simp; ring
    have hsub : (U.A + τ • V.A).cofactor - U.A.cofactor =
        tensorCross (U.A + (τ / 2 : ℝ) • V.A) (τ • V.A) := by
      have hs := cofactor_sub_eq_tensorCross U.A (U.A + τ • V.A)
      rw [havg, hdiff] at hs
      exact hs
    change frobeniusInner ((U.A + τ • V.A).cofactor - U.A.cofactor) ((U.A + τ • V.A) - U.A) = _
    rw [hsub, hdiff, tensorCross_smul_right, frobeniusInner_smul_left, frobeniusInner_smul_right]
    ring
  have hd_eq : ∀ τ : ℝ, dτ τ = τ ^ 3 * V.A.det := by
    intro τ
    have hdiff : (U.A + τ • V.A) - U.A = τ • V.A := by ext i j; simp
    change ((U.A + τ • V.A) - U.A).det = _
    rw [hdiff, Matrix.det_smul, Fintype.card_fin]
  have ha_poly : ∃ q₂ q₃ : ℝ, ∀ τ : ℝ, aτ τ = q₂ * τ ^ 2 + q₃ * τ ^ 3 := by
    refine ⟨frobeniusInner (tensorCross U.A V.A) V.A,
      (1 / 2 : ℝ) * frobeniusInner (tensorCross V.A V.A) V.A, fun τ ↦ ?_⟩
    rw [ha_eq, tensorCross_add_left, tensorCross_smul_left, frobeniusInner_add_left,
      frobeniusInner_smul_left]
    ring
  rcases ha_poly with ⟨q₂, q₃, ha_poly⟩
  have hresL_eq : ∀ τ : ℝ, projResidualL ρ₀ U (U + τ • V) n =
      (1 / 4 : ℝ) * (g τ - U.A.det) * (vn τ - vn 0) +
        (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (vn 0 + vn τ)) * (aτ τ - dτ τ) := by
    intro τ
    rw [projResidualL_eq]
    have h0 : normalVel ρ₀ U n = vn 0 := by simp [vn, zero_smul, add_zero]
    change (1 / 4 : ℝ) * ((U.A + τ • V.A).det - U.A.det) * (vn τ - normalVel ρ₀ U n) +
        (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (normalVel ρ₀ U n + vn τ)) * (aτ τ - dτ τ) = _
    rw [h0]
  have hresR_eq : ∀ τ : ℝ, projResidualR ρ₀ U (U + τ • V) n =
      -(1 / 4 : ℝ) * (g τ - U.A.det) * (vn τ - vn 0) -
        (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (vn 0 + vn τ)) * (aτ τ - (-dτ τ)) := by
    intro τ
    rw [projResidualR_eq]
    have h0 : normalVel ρ₀ U n = vn 0 := by simp [vn, zero_smul, add_zero]
    change -(1 / 4 : ℝ) * ((U.A + τ • V.A).det - U.A.det) * (vn τ - normalVel ρ₀ U n) -
        (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (normalVel ρ₀ U n + vn τ)) * (aτ τ + dτ τ) = _
    rw [h0]; ring
  have hg0 : g 0 - U.A.det = 0 := by simp [g]
  have hdg : HasDerivAt (fun τ : ℝ ↦ g τ - U.A.det) (deriv g 0) 0 := by
    simpa using (hg_diff.hasDerivAt.sub_const U.A.det)
  have hdvn : HasDerivAt (fun τ : ℝ ↦ vn τ - vn 0) (deriv vn 0) 0 :=
    hvn_diff.sub_const (vn 0)
  have hsq0 : HasDerivAt (fun τ : ℝ ↦ τ * τ) 0 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).fun_mul (hasDerivAt_id' (0 : ℝ))
  have hcube0 : HasDerivAt (fun τ : ℝ ↦ τ * τ * τ) 0 0 := by
    simpa using hsq0.fun_mul (hasDerivAt_id' (0 : ℝ))
  have hda : HasDerivAt aτ 0 0 := by
    have hfn : aτ = fun τ : ℝ ↦ q₂ * (τ * τ) + q₃ * (τ * τ * τ) := by
      ext τ; rw [ha_poly]; ring
    rw [hfn]
    convert (hsq0.const_mul q₂).fun_add (hcube0.const_mul q₃) using 1
    ring
  have hdd : HasDerivAt dτ 0 0 := by
    have hfn : dτ = fun τ : ℝ ↦ (τ * τ * τ) * V.A.det := by
      ext τ; rw [hd_eq]; ring
    rw [hfn]
    simpa using hcube0.mul_const V.A.det
  have hd_resL : HasDerivAt (fun τ : ℝ ↦ projResidualL ρ₀ U (U + τ • V) n) 0 0 := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ (1 / 4 : ℝ) * (g τ - U.A.det) * (vn τ - vn 0)) 0 0 := by
      have hm : HasDerivAt (fun τ : ℝ ↦ ((1 / 4 : ℝ) * (g τ - U.A.det)) * (vn τ - vn 0))
          (((1 / 4 : ℝ) * deriv g 0) * (vn 0 - vn 0) +
            ((1 / 4 : ℝ) * (g 0 - U.A.det)) * deriv vn 0) 0 :=
        (hdg.const_mul (1 / 4 : ℝ)).mul hdvn
      convert hm using 1
      · simp [hg0]
    have h2 : HasDerivAt
        (fun τ : ℝ ↦ (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (vn 0 + vn τ)) * (aτ τ - dτ τ)) 0 0 := by
      have hva : HasDerivAt (fun τ : ℝ ↦ (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (vn 0 + vn τ)))
          ((1 / 4 : ℝ) * ((1 / 2 : ℝ) * deriv vn 0)) 0 := by
        have hadd : HasDerivAt (fun τ : ℝ ↦ vn 0 + vn τ) (0 + deriv vn 0) 0 :=
          (hasDerivAt_const (0 : ℝ) (vn 0)).fun_add hvn_diff
        simpa using (hadd.const_mul (1 / 2 : ℝ)).const_mul (1 / 4 : ℝ)
      have ha0 : aτ 0 = 0 := by rw [ha_poly]; simp
      have hd0 : dτ 0 = 0 := by rw [hd_eq]; simp
      have hm := hva.mul (hda.sub hdd)
      convert hm using 1
      · simp [ha0, hd0]
    have hfn : (fun τ : ℝ ↦ projResidualL ρ₀ U (U + τ • V) n) =
        fun τ : ℝ ↦ (1 / 4 : ℝ) * (g τ - U.A.det) * (vn τ - vn 0) +
          (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (vn 0 + vn τ)) * (aτ τ - dτ τ) := funext hresL_eq
    rw [hfn]
    convert h1.fun_add h2 using 1
    simp
  have hd_resR : HasDerivAt (fun τ : ℝ ↦ projResidualR ρ₀ U (U + τ • V) n) 0 0 := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ -(1 / 4 : ℝ) * (g τ - U.A.det) * (vn τ - vn 0)) 0 0 := by
      have hm := (hdg.const_mul (-(1 / 4 : ℝ))).mul hdvn
      convert hm using 1
      · simp [hg0]
    have h2 : HasDerivAt
        (fun τ : ℝ ↦ (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (vn 0 + vn τ)) * (aτ τ - (-dτ τ))) 0 0 := by
      have hva : HasDerivAt (fun τ : ℝ ↦ (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (vn 0 + vn τ)))
          ((1 / 4 : ℝ) * ((1 / 2 : ℝ) * deriv vn 0)) 0 := by
        have hadd : HasDerivAt (fun τ : ℝ ↦ vn 0 + vn τ) (0 + deriv vn 0) 0 :=
          (hasDerivAt_const (0 : ℝ) (vn 0)).fun_add hvn_diff
        simpa using (hadd.const_mul (1 / 2 : ℝ)).const_mul (1 / 4 : ℝ)
      have ha0 : aτ 0 = 0 := by rw [ha_poly]; simp
      have hd0 : dτ 0 = 0 := by rw [hd_eq]; simp
      have hm := hva.mul (hda.sub hdd.neg)
      convert hm using 1
      · simp [ha0, hd0]
    have hfn : (fun τ : ℝ ↦ projResidualR ρ₀ U (U + τ • V) n) =
        fun τ : ℝ ↦ -(1 / 4 : ℝ) * (g τ - U.A.det) * (vn τ - vn 0) -
          (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (vn 0 + vn τ)) * (aτ τ - (-dτ τ)) := funext hresR_eq
    rw [hfn]
    convert h1.sub h2 using 1
    simp
  have hP_cont : ∀ i j : Fin 3,
      ContinuousAt (fun τ : ℝ ↦ cofactorProjector (U + τ • V).A i j) 0 := by
    have hA_cont : Continuous (fun τ : ℝ ↦ (U + τ • V).A) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      change Continuous (fun τ : ℝ ↦ U.A i j + τ * V.A i j)
      exact continuous_const.add (continuous_id.mul continuous_const)
    have hcof_cont : Continuous (fun τ : ℝ ↦ (U + τ • V).A.cofactor) :=
      continuous_cofactor3.comp hA_cont
    have hnorm_cont : Continuous (fun τ : ℝ ↦ frobeniusNormSq (U + τ • V).A.cofactor) := by
      simp_rw [frobeniusNormSq_def, frobeniusInner_def, Fin.sum_univ_three]
      have hce : ∀ i j : Fin 3, Continuous (fun τ : ℝ ↦ (U + τ • V).A.cofactor i j) := fun i j ↦
        (continuous_apply j).comp ((continuous_apply i).comp hcof_cont)
      fun_prop
    have hnorm0 : frobeniusNormSq (U + (0 : ℝ) • V).A.cofactor ≠ 0 := by
      simp only [zero_smul, add_zero]
      exact ((frobeniusNormSq_pos_iff U.A.cofactor).mpr (cofactor_ne_zero_of_det_ne_zero hg)).ne'
    have hinv_cont : ContinuousAt (fun τ : ℝ ↦ (frobeniusNormSq (U + τ • V).A.cofactor)⁻¹) 0 :=
      hnorm_cont.continuousAt.inv₀ hnorm0
    intro i j
    have hc_at : ContinuousAt (fun τ : ℝ ↦ (U + τ • V).A.cofactor i j) 0 :=
      ((continuous_apply j).comp ((continuous_apply i).comp hcof_cont)).continuousAt
    exact hinv_cont.mul hc_at
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simpa [Matrix.smul_apply, smul_eq_mul] using hd_resL.mul_const (cofactorProjector U.A i j)
  · have hresR0 : projResidualR ρ₀ U U n = 0 := by
      simpa [hg0, ha_poly, hd_eq] using hresR_eq 0
    intro i j
    rw [hasDerivAt_iff_tendsto_slope_zero] at hd_resR ⊢
    have hslope : (fun t : ℝ ↦ t⁻¹ • ((projResidualR ρ₀ U (U + (0 + t) • V) n •
        cofactorProjector (U + (0 + t) • V).A) i j -
        (projResidualR ρ₀ U (U + (0 : ℝ) • V) n • cofactorProjector (U + (0 : ℝ) • V).A) i j)) =
        fun t : ℝ ↦ (t⁻¹ * projResidualR ρ₀ U (U + t • V) n) *
          cofactorProjector (U + t • V).A i j := by
      ext t
      simp [hresR0, mul_assoc]
    rw [hslope]
    have hscal : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * projResidualR ρ₀ U (U + t • V) n)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      simpa [hresR0, sub_zero, smul_eq_mul] using hd_resR
    simpa using hscal.mul (hP_cont i j).continuousWithinAt
  · intro r₀ δ₀ hr₀ hδ₀ hdet_bd
    have hvn_diff_eq : ∀ τ : ℝ, |τ| ≤ r₀ →
        |vn τ - vn 0| ≤
          (|V.Y.m ⬝ᵥ n| / (|ρ₀| * δ₀) +
            |U.Y.m ⬝ᵥ n| * (|p₁| + |p₂| * r₀ + |p₃| * r₀ ^ 2) /
              (|ρ₀| * δ₀ * |U.A.det|)) * |τ| := by
      intro τ hτ
      have hgτ_ne : ρ₀ * g τ ≠ 0 := by
        have hpos : 0 < |(U.A + τ • V.A).det| := lt_of_lt_of_le hδ₀ (hdet_bd τ hτ)
        exact mul_ne_zero hρ₀ (abs_pos.mp hpos)
      have hg0_ne : ρ₀ * U.A.det ≠ 0 := mul_ne_zero hρ₀ hg
      have hg_ne : g τ ≠ 0 := right_ne_zero_of_mul hgτ_ne
      have hsub : vn τ - vn 0 =
          (τ * (V.Y.m ⬝ᵥ n)) / (ρ₀ * g τ) -
            (U.Y.m ⬝ᵥ n) * (g τ - U.A.det) / (ρ₀ * g τ * U.A.det) := by
        rw [hvn_form τ, hvn_form 0]
        have hg0eq : g 0 = U.A.det := by simp [g]
        rw [hg0eq, zero_mul, add_zero]
        field_simp [hρ₀, hg, hg_ne]
        ring
      have h1_le : |τ * (V.Y.m ⬝ᵥ n) / (ρ₀ * g τ)| ≤
          (|V.Y.m ⬝ᵥ n| / (|ρ₀| * δ₀)) * |τ| := by
        rw [abs_div, abs_mul, abs_mul]
        have hden : |ρ₀| * δ₀ ≤ |ρ₀| * |g τ| :=
          mul_le_mul_of_nonneg_left (hdet_bd τ hτ) (abs_nonneg _)
        have hden_pos : 0 < |ρ₀| * δ₀ := mul_pos (abs_pos.mpr hρ₀) hδ₀
        calc
          |τ| * |V.Y.m ⬝ᵥ n| / (|ρ₀| * |g τ|)
            ≤ |τ| * |V.Y.m ⬝ᵥ n| / (|ρ₀| * δ₀) :=
              div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hden_pos hden
          _ = (|V.Y.m ⬝ᵥ n| / (|ρ₀| * δ₀)) * |τ| := by ring
      have hg_sub_le : |g τ - U.A.det| ≤ (|p₁| + |p₂| * r₀ + |p₃| * r₀ ^ 2) * |τ| := by
        rw [hg_poly]
        have h1 : |p₁ * τ| = |p₁| * |τ| := abs_mul _ _
        have h2 : |p₂ * τ ^ 2| ≤ |p₂| * r₀ * |τ| := by
          rw [abs_mul, sq, abs_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hτ (abs_nonneg _)) (abs_nonneg _)
        have h3 : |p₃ * τ ^ 3| ≤ |p₃| * r₀ ^ 2 * |τ| := by
          have hpow : |τ ^ 3| = |τ| ^ 2 * |τ| := by rw [abs_pow, pow_succ]
          rw [abs_mul, hpow, ← mul_assoc]
          have hsq : |τ| ^ 2 ≤ r₀ ^ 2 := by
            have : |τ| * |τ| ≤ r₀ * r₀ := mul_le_mul hτ hτ (abs_nonneg _) hr₀.le
            simpa [sq] using this
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq (abs_nonneg _)) (abs_nonneg _)
        calc
          |p₁ * τ + p₂ * τ ^ 2 + p₃ * τ ^ 3|
            ≤ |p₁ * τ + p₂ * τ ^ 2| + |p₃ * τ ^ 3| := abs_add_le _ _
          _ ≤ (|p₁ * τ| + |p₂ * τ ^ 2|) + |p₃ * τ ^ 3| :=
              add_le_add (abs_add_le _ _) le_rfl
          _ ≤ (|p₁| * |τ| + |p₂| * r₀ * |τ|) + |p₃| * r₀ ^ 2 * |τ| := by linarith
          _ = (|p₁| + |p₂| * r₀ + |p₃| * r₀ ^ 2) * |τ| := by ring
      have h2_le : |(U.Y.m ⬝ᵥ n) * (g τ - U.A.det) / (ρ₀ * g τ * U.A.det)| ≤
          (|U.Y.m ⬝ᵥ n| * (|p₁| + |p₂| * r₀ + |p₃| * r₀ ^ 2) /
            (|ρ₀| * δ₀ * |U.A.det|)) * |τ| := by
        rw [abs_div, abs_mul, abs_mul, abs_mul]
        have hden : |ρ₀| * δ₀ * |U.A.det| ≤ |ρ₀| * |g τ| * |U.A.det| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hdet_bd τ hτ) (abs_nonneg _)) (abs_nonneg _)
        have hden_pos : 0 < |ρ₀| * δ₀ * |U.A.det| :=
          mul_pos (mul_pos (abs_pos.mpr hρ₀) hδ₀) (abs_pos.mpr hg)
        calc
          |U.Y.m ⬝ᵥ n| * |g τ - U.A.det| / (|ρ₀| * |g τ| * |U.A.det|)
            ≤ |U.Y.m ⬝ᵥ n| * ((|p₁| + |p₂| * r₀ + |p₃| * r₀ ^ 2) * |τ|) /
                (|ρ₀| * δ₀ * |U.A.det|) := by
              refine (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                hden_pos hden).trans ?_
              refine div_le_div_of_nonneg_right ?_ hden_pos.le
              exact mul_le_mul_of_nonneg_left hg_sub_le (abs_nonneg _)
          _ = (|U.Y.m ⬝ᵥ n| * (|p₁| + |p₂| * r₀ + |p₃| * r₀ ^ 2) /
                (|ρ₀| * δ₀ * |U.A.det|)) * |τ| := by ring
      rw [hsub]
      calc
        |_ - _| ≤ |τ * (V.Y.m ⬝ᵥ n) / (ρ₀ * g τ)| +
            |(U.Y.m ⬝ᵥ n) * (g τ - U.A.det) / (ρ₀ * g τ * U.A.det)| := abs_sub _ _
        _ ≤ (|V.Y.m ⬝ᵥ n| / (|ρ₀| * δ₀)) * |τ| +
            (|U.Y.m ⬝ᵥ n| * (|p₁| + |p₂| * r₀ + |p₃| * r₀ ^ 2) /
              (|ρ₀| * δ₀ * |U.A.det|)) * |τ| := add_le_add h1_le h2_le
        _ = (|V.Y.m ⬝ᵥ n| / (|ρ₀| * δ₀) +
            |U.Y.m ⬝ᵥ n| * (|p₁| + |p₂| * r₀ + |p₃| * r₀ ^ 2) /
              (|ρ₀| * δ₀ * |U.A.det|)) * |τ| := by ring
    let Cg : ℝ := |p₁| + |p₂| * r₀ + |p₃| * r₀ ^ 2
    let Cv : ℝ := |V.Y.m ⬝ᵥ n| / (|ρ₀| * δ₀) +
      |U.Y.m ⬝ᵥ n| * Cg / (|ρ₀| * δ₀ * |U.A.det|)
    let Vmax : ℝ := |normalVel ρ₀ U n| + Cv * r₀ / 2
    let C₀ : ℝ := (1 / 4 : ℝ) * Cg * Cv +
      (1 / 4 : ℝ) * Vmax * (|q₂| + (|q₃| + |V.A.det|) * r₀)
    refine ⟨C₀, ?_, fun τ hτ ↦ ?_⟩
    · have hCg : 0 ≤ Cg := by positivity
      have hCv : 0 ≤ Cv := by positivity
      have hVmax : 0 ≤ Vmax := by positivity
      positivity
    · have hg_sub : |g τ - U.A.det| ≤ Cg * |τ| := by
        rw [hg_poly]
        have h1 : |p₁ * τ| = |p₁| * |τ| := abs_mul _ _
        have h2 : |p₂ * τ ^ 2| ≤ |p₂| * r₀ * |τ| := by
          rw [abs_mul, sq, abs_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hτ (abs_nonneg _)) (abs_nonneg _)
        have h3 : |p₃ * τ ^ 3| ≤ |p₃| * r₀ ^ 2 * |τ| := by
          have hpow : |τ ^ 3| = |τ| ^ 2 * |τ| := by rw [abs_pow, pow_succ]
          rw [abs_mul, hpow, ← mul_assoc]
          have hsq : |τ| ^ 2 ≤ r₀ ^ 2 := by
            have : |τ| * |τ| ≤ r₀ * r₀ := mul_le_mul hτ hτ (abs_nonneg _) hr₀.le
            simpa [sq] using this
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq (abs_nonneg _)) (abs_nonneg _)
        calc
          |p₁ * τ + p₂ * τ ^ 2 + p₃ * τ ^ 3|
            ≤ |p₁ * τ + p₂ * τ ^ 2| + |p₃ * τ ^ 3| := abs_add_le _ _
          _ ≤ (|p₁ * τ| + |p₂ * τ ^ 2|) + |p₃ * τ ^ 3| :=
              add_le_add (abs_add_le _ _) le_rfl
          _ ≤ (|p₁| * |τ| + |p₂| * r₀ * |τ|) + |p₃| * r₀ ^ 2 * |τ| := by linarith
          _ = Cg * |τ| := by ring
      have hv_sub : |vn τ - vn 0| ≤ Cv * |τ| := hvn_diff_eq τ hτ
      have hv_avg : |(1 / 2 : ℝ) * (vn 0 + vn τ)| ≤ Vmax := by
        have h0 : vn 0 = normalVel ρ₀ U n := by simp [vn, zero_smul, add_zero]
        have hsplit : (1 / 2 : ℝ) * (vn 0 + vn τ) = vn 0 + (1 / 2 : ℝ) * (vn τ - vn 0) := by ring
        rw [hsplit]
        calc
          |vn 0 + (1 / 2 : ℝ) * (vn τ - vn 0)|
            ≤ |vn 0| + |(1 / 2 : ℝ) * (vn τ - vn 0)| := abs_add_le _ _
          _ = |normalVel ρ₀ U n| + (1 / 2 : ℝ) * |vn τ - vn 0| := by
              have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
              rw [h0, abs_mul, hhalf]
          _ ≤ |normalVel ρ₀ U n| + (1 / 2 : ℝ) * (Cv * |τ|) := by linarith
          _ ≤ |normalVel ρ₀ U n| + (1 / 2 : ℝ) * (Cv * r₀) := by
              have hCv : 0 ≤ Cv := by positivity
              nlinarith
          _ = Vmax := by ring
      have had_sub : |aτ τ - dτ τ| ≤ (|q₂| + (|q₃| + |V.A.det|) * r₀) * τ ^ 2 := by
        rw [ha_poly, hd_eq]
        have h1 : |q₂ * τ ^ 2| ≤ |q₂| * τ ^ 2 := by rw [abs_mul, abs_sq]
        have h2 : |(q₃ - V.A.det) * τ ^ 3| ≤ (|q₃| + |V.A.det|) * r₀ * τ ^ 2 := by
          have hpow : |τ ^ 3| = τ ^ 2 * |τ| := by rw [abs_pow, pow_succ, sq_abs]
          rw [abs_mul, hpow, ← mul_assoc]
          have hcoeff : |q₃ - V.A.det| ≤ |q₃| + |V.A.det| := abs_sub _ _
          have hmul1 : |q₃ - V.A.det| * |τ| ≤ (|q₃| + |V.A.det|) * r₀ :=
            mul_le_mul hcoeff hτ (abs_nonneg _) (by positivity)
          calc
            |q₃ - V.A.det| * τ ^ 2 * |τ| = |q₃ - V.A.det| * |τ| * τ ^ 2 := by ring
            _ ≤ (|q₃| + |V.A.det|) * r₀ * τ ^ 2 :=
                mul_le_mul_of_nonneg_right hmul1 (sq_nonneg _)
        calc
          |q₂ * τ ^ 2 + q₃ * τ ^ 3 - τ ^ 3 * V.A.det|
            = |q₂ * τ ^ 2 + (q₃ - V.A.det) * τ ^ 3| := by ring_nf
          _ ≤ |q₂ * τ ^ 2| + |(q₃ - V.A.det) * τ ^ 3| := abs_add_le _ _
          _ ≤ |q₂| * τ ^ 2 + (|q₃| + |V.A.det|) * r₀ * τ ^ 2 := add_le_add h1 h2
          _ = (|q₂| + (|q₃| + |V.A.det|) * r₀) * τ ^ 2 := by ring
      have had_add : |aτ τ + dτ τ| ≤ (|q₂| + (|q₃| + |V.A.det|) * r₀) * τ ^ 2 := by
        rw [ha_poly, hd_eq]
        have h1 : |q₂ * τ ^ 2| ≤ |q₂| * τ ^ 2 := by rw [abs_mul, abs_sq]
        have h2 : |(q₃ + V.A.det) * τ ^ 3| ≤ (|q₃| + |V.A.det|) * r₀ * τ ^ 2 := by
          have hpow : |τ ^ 3| = τ ^ 2 * |τ| := by rw [abs_pow, pow_succ, sq_abs]
          rw [abs_mul, hpow, ← mul_assoc]
          have hcoeff : |q₃ + V.A.det| ≤ |q₃| + |V.A.det| := abs_add_le _ _
          have hmul1 : |q₃ + V.A.det| * |τ| ≤ (|q₃| + |V.A.det|) * r₀ :=
            mul_le_mul hcoeff hτ (abs_nonneg _) (by positivity)
          calc
            |q₃ + V.A.det| * τ ^ 2 * |τ| = |q₃ + V.A.det| * |τ| * τ ^ 2 := by ring
            _ ≤ (|q₃| + |V.A.det|) * r₀ * τ ^ 2 :=
                mul_le_mul_of_nonneg_right hmul1 (sq_nonneg _)
        calc
          |q₂ * τ ^ 2 + q₃ * τ ^ 3 + τ ^ 3 * V.A.det|
            = |q₂ * τ ^ 2 + (q₃ + V.A.det) * τ ^ 3| := by ring_nf
          _ ≤ |q₂ * τ ^ 2| + |(q₃ + V.A.det) * τ ^ 3| := abs_add_le _ _
          _ ≤ |q₂| * τ ^ 2 + (|q₃| + |V.A.det|) * r₀ * τ ^ 2 := add_le_add h1 h2
          _ = (|q₂| + (|q₃| + |V.A.det|) * r₀) * τ ^ 2 := by ring
      have hCg : 0 ≤ Cg := by positivity
      have hCv : 0 ≤ Cv := by positivity
      have hVmax : 0 ≤ Vmax := by positivity
      have hterm1 : |(1 / 4 : ℝ) * (g τ - U.A.det) * (vn τ - vn 0)| ≤
          (1 / 4 : ℝ) * Cg * Cv * τ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
        calc
          (1 / 4 : ℝ) * |g τ - U.A.det| * |vn τ - vn 0|
            ≤ (1 / 4 : ℝ) * (Cg * |τ|) * (Cv * |τ|) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hg_sub (by norm_num))
                hv_sub (abs_nonneg _) (by positivity)
          _ = (1 / 4 : ℝ) * Cg * Cv * τ ^ 2 := by
              calc
                (1 / 4 : ℝ) * (Cg * |τ|) * (Cv * |τ|)
                  = (1 / 4 : ℝ) * Cg * Cv * (|τ| * |τ|) := by ring
                _ = (1 / 4 : ℝ) * Cg * Cv * τ ^ 2 := by rw [← sq, sq_abs]
      have hterm2L : |(1 / 4 : ℝ) * ((1 / 2 : ℝ) * (vn 0 + vn τ)) * (aτ τ - dτ τ)| ≤
          (1 / 4 : ℝ) * Vmax * (|q₂| + (|q₃| + |V.A.det|) * r₀) * τ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
        calc
          (1 / 4 : ℝ) * |(1 / 2 : ℝ) * (vn 0 + vn τ)| * |aτ τ - dτ τ|
            ≤ (1 / 4 : ℝ) * Vmax * ((|q₂| + (|q₃| + |V.A.det|) * r₀) * τ ^ 2) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hv_avg (by norm_num))
                had_sub (abs_nonneg _) (by positivity)
          _ = (1 / 4 : ℝ) * Vmax * (|q₂| + (|q₃| + |V.A.det|) * r₀) * τ ^ 2 := by ring
      have hterm2R : |(1 / 4 : ℝ) * ((1 / 2 : ℝ) * (vn 0 + vn τ)) * (aτ τ + dτ τ)| ≤
          (1 / 4 : ℝ) * Vmax * (|q₂| + (|q₃| + |V.A.det|) * r₀) * τ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
        calc
          (1 / 4 : ℝ) * |(1 / 2 : ℝ) * (vn 0 + vn τ)| * |aτ τ + dτ τ|
            ≤ (1 / 4 : ℝ) * Vmax * ((|q₂| + (|q₃| + |V.A.det|) * r₀) * τ ^ 2) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hv_avg (by norm_num))
                had_add (abs_nonneg _) (by positivity)
          _ = (1 / 4 : ℝ) * Vmax * (|q₂| + (|q₃| + |V.A.det|) * r₀) * τ ^ 2 := by ring
      constructor
      · rw [hresL_eq]
        calc
          |_ + _| ≤ |(1 / 4 : ℝ) * (g τ - U.A.det) * (vn τ - vn 0)| +
              |(1 / 4 : ℝ) * ((1 / 2 : ℝ) * (vn 0 + vn τ)) * (aτ τ - dτ τ)| := abs_add_le _ _
          _ ≤ (1 / 4 : ℝ) * Cg * Cv * τ ^ 2 +
              (1 / 4 : ℝ) * Vmax * (|q₂| + (|q₃| + |V.A.det|) * r₀) * τ ^ 2 :=
              add_le_add hterm1 hterm2L
          _ = C₀ * τ ^ 2 := by simp only [C₀]; ring
      · rw [hresR_eq]
        have heq : aτ τ - (-dτ τ) = aτ τ + dτ τ := by ring
        rw [heq]
        have hneg : |-(1 / 4 : ℝ) * (g τ - U.A.det) * (vn τ - vn 0)| =
            |(1 / 4 : ℝ) * (g τ - U.A.det) * (vn τ - vn 0)| := by
          have : -(1 / 4 : ℝ) * (g τ - U.A.det) * (vn τ - vn 0) =
              -((1 / 4 : ℝ) * (g τ - U.A.det) * (vn τ - vn 0)) := by ring
          rw [this, abs_neg]
        calc
          |_ - _| ≤ |-(1 / 4 : ℝ) * (g τ - U.A.det) * (vn τ - vn 0)| +
              |(1 / 4 : ℝ) * ((1 / 2 : ℝ) * (vn 0 + vn τ)) * (aτ τ + dτ τ)| := abs_sub _ _
          _ = |(1 / 4 : ℝ) * (g τ - U.A.det) * (vn τ - vn 0)| +
              |(1 / 4 : ℝ) * ((1 / 2 : ℝ) * (vn 0 + vn τ)) * (aτ τ + dτ τ)| := by rw [hneg]
          _ ≤ (1 / 4 : ℝ) * Cg * Cv * τ ^ 2 +
              (1 / 4 : ℝ) * Vmax * (|q₂| + (|q₃| + |V.A.det|) * r₀) * τ ^ 2 :=
              add_le_add hterm1 hterm2R
          _ = C₀ * τ ^ 2 := by simp only [C₀]; ring

end CoreCompanion

/-! ### 2. Projected Lax–Friedrichs Correction and Exact Density LF -/

section ProjectedLF

/-- Raw Lax–Friedrichs left distortion increment `D_{A,\mathrm{raw}}^- = -\ell_f Δ A`. -/
def rawLFDistortionMinus (lf : ℝ) (UL UR : ReducedGPRState) : Matrix (Fin 3) (Fin 3) ℝ :=
  (-lf) • (UR.A - UL.A)

/-- Definitional equation for `rawLFDistortionMinus`. -/
theorem rawLFDistortionMinus_def (lf : ℝ) (UL UR : ReducedGPRState) :
    rawLFDistortionMinus lf UL UR = (-lf) • (UR.A - UL.A) := rfl

/-- Raw Lax–Friedrichs right distortion increment `D_{A,\mathrm{raw}}^+ = +\ell_f Δ A`. -/
def rawLFDistortionPlus (lf : ℝ) (UL UR : ReducedGPRState) : Matrix (Fin 3) (Fin 3) ℝ :=
  lf • (UR.A - UL.A)

/-- Definitional equation for `rawLFDistortionPlus`. -/
theorem rawLFDistortionPlus_def (lf : ℝ) (UL UR : ReducedGPRState) :
    rawLFDistortionPlus lf UL UR = lf • (UR.A - UL.A) := rfl

/-- Left LF projection scalar `γ_L = Δ g - w_L : Δ A = \frac{1}{2}(a_{\Delta A} - d_{\Delta A})`. -/
noncomputable def lfProjGammaL (AL AR : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (quadJumpPoly AL AR - cubicJumpPoly AL AR)

/-- Definitional equation for `lfProjGammaL`. -/
theorem lfProjGammaL_def (AL AR : Matrix (Fin 3) (Fin 3) ℝ) :
    lfProjGammaL AL AR = (1 / 2 : ℝ) * (quadJumpPoly AL AR - cubicJumpPoly AL AR) := rfl

/-- Right LF projection scalar
`γ_R = Δ g - w_R : Δ A = -\frac{1}{2}(a_{\Delta A} + d_{\Delta A})`. -/
noncomputable def lfProjGammaR (AL AR : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (quadJumpPoly AL AR + cubicJumpPoly AL AR)

/-- Definitional equation for `lfProjGammaR`. -/
theorem lfProjGammaR_def (AL AR : Matrix (Fin 3) (Fin 3) ℝ) :
    lfProjGammaR AL AR = -(1 / 2 : ℝ) * (quadJumpPoly AL AR + cubicJumpPoly AL AR) := rfl

/-- Algebraic equivalence `γ_L = Δ g - w_L : Δ A`. -/
theorem lfProjGammaL_eq (AL AR : Matrix (Fin 3) (Fin 3) ℝ) :
    lfProjGammaL AL AR = (AR.det - AL.det) - frobeniusInner AL.cofactor (AR - AL) := by
  rw [lfProjGammaL, frobeniusInner_cofactor_left_sub]
  ring

/-- Algebraic equivalence `γ_R = Δ g - w_R : Δ A`. -/
theorem lfProjGammaR_eq (AL AR : Matrix (Fin 3) (Fin 3) ℝ) :
    lfProjGammaR AL AR = (AR.det - AL.det) - frobeniusInner AR.cofactor (AR - AL) := by
  rw [lfProjGammaR, frobeniusInner_cofactor_right_sub]
  ring

@[simp]
theorem lfProjGammaL_swap (AL AR : Matrix (Fin 3) (Fin 3) ℝ) :
    lfProjGammaL AR AL = -lfProjGammaR AL AR := by
  rw [lfProjGammaL, lfProjGammaR, quadJumpPoly_swap, cubicJumpPoly_swap]
  ring

/-- Projected Lax–Friedrichs left distortion increment
`D_A^- = -\ell_f (Δ A + γ_L P_L)`. -/
noncomputable def projLFDistortionMinus (lf : ℝ) (UL UR : ReducedGPRState) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (-lf) • ((UR.A - UL.A) + lfProjGammaL UL.A UR.A • cofactorProjector UL.A)

/-- Definitional equation for `projLFDistortionMinus`. -/
theorem projLFDistortionMinus_def (lf : ℝ) (UL UR : ReducedGPRState) :
    projLFDistortionMinus lf UL UR =
      (-lf) • ((UR.A - UL.A) + lfProjGammaL UL.A UR.A • cofactorProjector UL.A) := rfl

/-- Projected Lax–Friedrichs right distortion increment
`D_A^+ = +\ell_f (Δ A + γ_R P_R)`. -/
noncomputable def projLFDistortionPlus (lf : ℝ) (UL UR : ReducedGPRState) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  lf • ((UR.A - UL.A) + lfProjGammaR UL.A UR.A • cofactorProjector UR.A)

/-- Definitional equation for `projLFDistortionPlus`. -/
theorem projLFDistortionPlus_def (lf : ℝ) (UL UR : ReducedGPRState) :
    projLFDistortionPlus lf UL UR =
      lf • ((UR.A - UL.A) + lfProjGammaR UL.A UR.A • cofactorProjector UR.A) := rfl

/-- Cofactor rank-1 projection operator `\Pi_a(X) = (w_a : X) P_a`. -/
noncomputable def cofactorRankOneProj (A X : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  frobeniusInner A.cofactor X • cofactorProjector A

/-- Definitional equation for `cofactorRankOneProj`. -/
theorem cofactorRankOneProj_def (A X : Matrix (Fin 3) (Fin 3) ℝ) :
    cofactorRankOneProj A X = frobeniusInner A.cofactor X • cofactorProjector A := rfl

/-- Determinant-tangent kernel `\mathcal{N}_a = \{X \mid w_a : X = 0\}`. -/
def detNeutralSpace (A : Matrix (Fin 3) (Fin 3) ℝ) : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {X | frobeniusInner A.cofactor X = 0}

/-- Membership in `detNeutralSpace A`. -/
@[simp]
theorem mem_detNeutralSpace_iff (A X : Matrix (Fin 3) (Fin 3) ℝ) :
    X ∈ detNeutralSpace A ↔ frobeniusInner A.cofactor X = 0 := Iff.rfl

theorem sub_cofactorRankOneProj_mem_detNeutralSpace {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.det ≠ 0) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    X - cofactorRankOneProj A X ∈ detNeutralSpace A := by
  rw [detNeutralSpace, Set.mem_ofPred_eq, cofactorRankOneProj, frobeniusInner_sub_right,
    frobeniusInner_smul_right, frobeniusInner_cofactor_cofactorProjector hA, mul_one, sub_self]

/-- **Projected LF correction and exact density LF**: for `g_L > 0` and `g_R > 0`:
1. `(D_A^-, D_A^+)` is the unique minimizer of
   `\frac{1}{2}(‖D^- + \ell_f Δ A‖_F^2 + ‖D^+ - \ell_f Δ A‖_F^2)` subject to
   `w_L : D^- = -\ell_f Δ g` and `w_R : D^+ = +\ell_f Δ g`.
2. Endpoint contractions: `w_L : D_A^- = -\ell_f Δ g` and `w_R : D_A^+ = +\ell_f Δ g`.
3. Mode decomposition: `Δ A + γ_a P_a = (I - \Pi_a) Δ A + Δ g \, P_a`.
4. Orientation symmetry (for symmetric `lf`): `D_A^-(U_R, U_L) = D_A^+(U_L, U_R)`. -/
theorem lem_G_PLF {lf : ℝ} {UL UR : ReducedGPRState}
    (hgL : 0 < UL.A.det) (hgR : 0 < UR.A.det) :
    let dA := UR.A - UL.A
    let dg := UR.A.det - UL.A.det
    let DM := projLFDistortionMinus lf UL UR
    let DP := projLFDistortionPlus lf UL UR
    let rawM := rawLFDistortionMinus lf UL UR
    let rawP := rawLFDistortionPlus lf UL UR
    (frobeniusInner UL.A.cofactor DM = -lf * dg ∧
      frobeniusInner UR.A.cofactor DP = lf * dg) ∧
    (dA + lfProjGammaL UL.A UR.A • cofactorProjector UL.A =
      (dA - cofactorRankOneProj UL.A dA) + dg • cofactorProjector UL.A ∧
     dA + lfProjGammaR UL.A UR.A • cofactorProjector UR.A =
      (dA - cofactorRankOneProj UR.A dA) + dg • cofactorProjector UR.A) ∧
    (projLFDistortionMinus lf UR UL = DP) ∧
    (∀ DMinus DPlus : Matrix (Fin 3) (Fin 3) ℝ,
      frobeniusInner UL.A.cofactor DMinus = -lf * dg →
      frobeniusInner UR.A.cofactor DPlus = lf * dg →
      (1 / 2 : ℝ) * (frobeniusNormSq (DM - rawM) + frobeniusNormSq (DP - rawP)) ≤
          (1 / 2 : ℝ) * (frobeniusNormSq (DMinus - rawM) + frobeniusNormSq (DPlus - rawP)) ∧
        ((1 / 2 : ℝ) * (frobeniusNormSq (DMinus - rawM) + frobeniusNormSq (DPlus - rawP)) =
            (1 / 2 : ℝ) * (frobeniusNormSq (DM - rawM) + frobeniusNormSq (DP - rawP)) →
          DMinus = DM ∧ DPlus = DP)) := by
  intro dA dg DM DP rawM rawP
  have hcL : UL.A.cofactor ≠ 0 := cofactor_ne_zero_of_det_ne_zero hgL.ne'
  have hcR : UR.A.cofactor ≠ 0 := cofactor_ne_zero_of_det_ne_zero hgR.ne'
  have hMinL : DM = frobeniusMinProj UL.A.cofactor rawM (-lf * dg) := by
    rw [frobeniusMinProj_cofactor_eq]
    have hcoeff : (-lf * dg - frobeniusInner UL.A.cofactor rawM) =
        (-lf) * lfProjGammaL UL.A UR.A := by
      rw [lfProjGammaL_eq]
      simp [rawM, rawLFDistortionMinus, frobeniusInner_smul_right, dg]
      ring
    rw [hcoeff]
    change (-lf) • ((UR.A - UL.A) + lfProjGammaL UL.A UR.A • cofactorProjector UL.A) =
      (-lf) • (UR.A - UL.A) + ((-lf) * lfProjGammaL UL.A UR.A) • cofactorProjector UL.A
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hMinR : DP = frobeniusMinProj UR.A.cofactor rawP (lf * dg) := by
    rw [frobeniusMinProj_cofactor_eq]
    have hcoeff : (lf * dg - frobeniusInner UR.A.cofactor rawP) =
        lf * lfProjGammaR UL.A UR.A := by
      rw [lfProjGammaR_eq]
      simp [rawP, rawLFDistortionPlus, frobeniusInner_smul_right, dg]
      ring
    rw [hcoeff]
    change lf • ((UR.A - UL.A) + lfProjGammaR UL.A UR.A • cofactorProjector UR.A) =
      lf • (UR.A - UL.A) + (lf * lfProjGammaR UL.A UR.A) • cofactorProjector UR.A
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hOptL := frobeniusMinProj_unique_minimizer hcL rawM (-lf * dg)
  have hOptR := frobeniusMinProj_unique_minimizer hcR rawP (lf * dg)
  rw [← hMinL] at hOptL
  rw [← hMinR] at hOptR
  have hsplitL : dA + lfProjGammaL UL.A UR.A • cofactorProjector UL.A =
      (dA - cofactorRankOneProj UL.A dA) + dg • cofactorProjector UL.A := by
    rw [lfProjGammaL_eq, cofactorRankOneProj]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, dA, dg]
    ring
  have hsplitR : dA + lfProjGammaR UL.A UR.A • cofactorProjector UR.A =
      (dA - cofactorRankOneProj UR.A dA) + dg • cofactorProjector UR.A := by
    rw [lfProjGammaR_eq, cofactorRankOneProj]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, dA, dg]
    ring
  have horient : projLFDistortionMinus lf UR UL = DP := by
    change (-lf) • ((UL.A - UR.A) + lfProjGammaL UR.A UL.A • cofactorProjector UR.A) =
      lf • ((UR.A - UL.A) + lfProjGammaR UL.A UR.A • cofactorProjector UR.A)
    rw [lfProjGammaL_swap]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  refine ⟨⟨hOptL.1, hOptR.1⟩, ⟨hsplitL, hsplitR⟩, horient, fun DMinus DPlus hDM hDP ↦ ?_⟩
  rcases hOptL.2 DMinus hDM with ⟨hleL, heqL⟩
  rcases hOptR.2 DPlus hDP with ⟨hleR, heqR⟩
  refine ⟨by linarith, fun hsum ↦ ?_⟩
  have hL0 : (1 / 2 : ℝ) * frobeniusNormSq (DMinus - rawM) =
      (1 / 2 : ℝ) * frobeniusNormSq (DM - rawM) := by linarith
  have hR0 : (1 / 2 : ℝ) * frobeniusNormSq (DPlus - rawP) =
      (1 / 2 : ℝ) * frobeniusNormSq (DP - rawP) := by linarith
  exact ⟨heqL.mp hL0, heqR.mp hR0⟩

end ProjectedLF

end Papers.arxiv_2610_34755
