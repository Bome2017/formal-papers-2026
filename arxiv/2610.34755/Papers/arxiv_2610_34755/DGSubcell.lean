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

public import Papers.arxiv_2610_34755.SubcellAlgebra

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Distortion Subcell Projection, Equivalence of `GC-DG`, and Low-Order Subcell `GC-FV`

This module formalizes the raw and projected distortion subcell fluctuations, the complete
subcell equivalence of high-order `GC-DG`, the low-order subcell `GC-FV` scheme, and single-element
subcell mass telescoping in Lean under standard Lean axioms:
* raw unprojected RRG distortion subcell fluctuations (`rawFluctAPlus1D`..`rawSubcellFluctAMinusY`),
  exact equivalence of `rawDistortionSubcellRHS` with the straight-path baseline
  `baselineDistortionDGSEMRHS`, and a concrete admissible counterexample
  (`rawFluctAMinus1D_companion_contraction_counterexample`) showing that raw RRG distortion
  fluctuations violate the discrete companion density contraction without projection;
* projected distortion subcell fluctuations (`projSubcellFluctAMinusX`..`projSubcellFluctAPlusY`),
  high-order subcell operator (`gcdgSubcellSpatialOp`, `gcdgSubcellRHS`), distortion block
  equivalence (`lem_GC_DG_A_subcell_equivalence`), and complete subcell equivalence and nodal
  density companion law (`thm_GC_DG_subcell_equivalence`);
* low-order subcell `GC-FV` fluxes and fluctuations (`lowSubcellFluxYX`..`lowSubcellFluctJPlusY`),
  spatial and semidiscrete operators (`gcfvLowSubcellSpatialOp`, `gcfvLowSubcellRHS`), nodal
  density companion law (`gcfvLowSubcell_density`), boundary agreement, constant-state preservation,
  and general single-element subcell mass balance (`subcellDensityResidual_element_mass_balance`).

## Main declarations

* `Papers.arxiv_2610_34755.rawDistortionSubcellRHS`,
  `Papers.arxiv_2610_34755.baselineDistortionDGSEMRHS`,
  `Papers.arxiv_2610_34755.rawDistortionSubcellRHS_eq_baselineDistortionDGSEMRHS`,
  `Papers.arxiv_2610_34755.rawFluctAMinus1D_companion_contraction_counterexample`.
* `Papers.arxiv_2610_34755.gcdgSubcellSpatialOp`, `Papers.arxiv_2610_34755.gcdgSubcellRHS`,
  `Papers.arxiv_2610_34755.lem_GC_DG_A_subcell_equivalence`,
  `Papers.arxiv_2610_34755.thm_GC_DG_subcell_equivalence`.
* `Papers.arxiv_2610_34755.gcfvLowSubcellSpatialOp`,
  `Papers.arxiv_2610_34755.gcfvLowSubcellRHS`, `Papers.arxiv_2610_34755.gcfvLowSubcell_density`,
  `Papers.arxiv_2610_34755.subcellDensityResidual_element_mass_balance`.

## Source correspondence

* Sections 4.3.2–4.4 and single-element mass telescoping of Section 4.5 in `arXiv:2610.34755`
  (`\label{sec:GC-DG-subcell-equivalent}`, `\eqref{eq:GC-DG-A-RRG-data}`–
  `\eqref{eq:GC-DG-A-raw-staggered}`, `\eqref{eq:GC-DG-subcell-opt-right}`–
  `\eqref{eq:GC-DG-subcell-form}`, Lemma 4.2 `\label{lem:GC-DG-A-subcell-equivalence}`,
  Theorem 4.3 `\label{thm:GC-DG-subcell-equivalence}`, `\eqref{eq:GC-DG-nodal-mass}`,
  `\eqref{eq:GC-FV-low-subcell-Y-flux}`–
  `\eqref{eq:GC-FV-low-subcell-density}`, `\eqref{eq:global-DG-element-mass}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_34755

open Matrix NumericalAnalysis.DiscontinuousGalerkin NumericalAnalysis.SummationByParts

local notation "NodalField" => fun N ↦ Fin (N + 1) → Fin (N + 1) → ReducedGPRState
local notation "SubLFX" => fun N ↦ Fin N → Fin (N + 1) → ℝ
local notation "SubLFY" => fun N ↦ Fin (N + 1) → Fin N → ℝ
local notation "Mat3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Vec3" => Fin 3 → ℝ

/-! ### 1. Raw RRG Distortion Subcell Fluctuations and Obstruction -/

section RawDistortionSubcell

private theorem smul_two_sbpStiffness_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : ℝ) {N : ℕ} (hN : 1 ≤ N) (k : Fin (N + 1)) (g : Fin (N + 1) → E) :
    (lam / gllRefWeights N k) • ((2 : ℝ) • ∑ m : Fin (N + 1), sbpStiffness N k m • g m) =
      (2 * lam) • ∑ m : Fin (N + 1), gllDiffMatrix N k m • g m := by
  have hω : gllRefWeights N k ≠ 0 := (gllRefWeights_pos hN k).ne'
  rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sbpStiffness_apply, smul_smul, smul_smul, smul_smul]; congr 1; field_simp [hω]

/-- Raw unprojected 1D left-interface (`k - 1/2`) RRG distortion fluctuation. -/
noncomputable def rawFluctAPlus1D (C : GPRClosure) (N : ℕ) (lfL lfR : ℝ) (uL uR : ReducedGPRState)
    (n : Vec3) (u : Fin (N + 1) → ReducedGPRState) (k : Fin (N + 1)) : Mat3 :=
  rrgFluctPlus N (fun V ↦ normalDistortionFlux V.A (recoveredVelocity C.ρ₀ V) n)
    (fun UL UR ↦ twoPtFluxA C.ρ₀ UL UR n) (fun V ↦ locOpA V n) (twoPtSymVel C.ρ₀)
    (gcfvFluctMinus C lfL (u 0) uL (-n)).A (gcfvFluctMinus C lfR (u (Fin.last N)) uR n).A u k

/-- Definitional equation for `rawFluctAPlus1D`. -/
theorem rawFluctAPlus1D_def (C : GPRClosure) (N : ℕ) (lfL lfR : ℝ) (uL uR : ReducedGPRState)
    (n : Vec3) (u : Fin (N + 1) → ReducedGPRState) (k : Fin (N + 1)) :
    rawFluctAPlus1D C N lfL lfR uL uR n u k =
      rrgFluctPlus N (fun V ↦ normalDistortionFlux V.A (recoveredVelocity C.ρ₀ V) n)
        (fun UL UR ↦ twoPtFluxA C.ρ₀ UL UR n) (fun V ↦ locOpA V n) (twoPtSymVel C.ρ₀)
        (gcfvFluctMinus C lfL (u 0) uL (-n)).A (gcfvFluctMinus C lfR (u (Fin.last N)) uR n).A
        u k := rfl

/-- Raw unprojected 1D right-interface (`k + 1/2`) RRG distortion fluctuation. -/
noncomputable def rawFluctAMinus1D (C : GPRClosure) (N : ℕ) (lfL lfR : ℝ) (uL uR : ReducedGPRState)
    (n : Vec3) (u : Fin (N + 1) → ReducedGPRState) (k : Fin (N + 1)) : Mat3 :=
  rrgFluctMinus N (fun V ↦ normalDistortionFlux V.A (recoveredVelocity C.ρ₀ V) n)
    (fun UL UR ↦ twoPtFluxA C.ρ₀ UL UR n) (fun V ↦ locOpA V n) (twoPtSymVel C.ρ₀)
    (gcfvFluctMinus C lfL (u 0) uL (-n)).A (gcfvFluctMinus C lfR (u (Fin.last N)) uR n).A u k

/-- Definitional equation for `rawFluctAMinus1D`. -/
theorem rawFluctAMinus1D_def (C : GPRClosure) (N : ℕ) (lfL lfR : ℝ) (uL uR : ReducedGPRState)
    (n : Vec3) (u : Fin (N + 1) → ReducedGPRState) (k : Fin (N + 1)) :
    rawFluctAMinus1D C N lfL lfR uL uR n u k =
      rrgFluctMinus N (fun V ↦ normalDistortionFlux V.A (recoveredVelocity C.ρ₀ V) n)
        (fun UL UR ↦ twoPtFluxA C.ρ₀ UL UR n) (fun V ↦ locOpA V n) (twoPtSymVel C.ρ₀)
        (gcfvFluctMinus C lfL (u 0) uL (-n)).A (gcfvFluctMinus C lfR (u (Fin.last N)) uR n).A
        u k := rfl

/-- Raw `x`-direction left-interface (`i - 1/2`) distortion fluctuation. -/
noncomputable def rawSubcellFluctAPlusX (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) : Mat3 :=
  rawFluctAPlus1D C N (tr.lfLeft j) (tr.lfRight j) (tr.uLeft j) (tr.uRight j)
    cartesianBasisVec1 (U · j) i

/-- Definitional equation for `rawSubcellFluctAPlusX`. -/
theorem rawSubcellFluctAPlusX_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) :
    rawSubcellFluctAPlusX C N tr U i j =
      rawFluctAPlus1D C N (tr.lfLeft j) (tr.lfRight j) (tr.uLeft j) (tr.uRight j)
        cartesianBasisVec1 (U · j) i := rfl

/-- Raw `x`-direction right-interface (`i + 1/2`) distortion fluctuation. -/
noncomputable def rawSubcellFluctAMinusX (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) : Mat3 :=
  rawFluctAMinus1D C N (tr.lfLeft j) (tr.lfRight j) (tr.uLeft j) (tr.uRight j)
    cartesianBasisVec1 (U · j) i

/-- Definitional equation for `rawSubcellFluctAMinusX`. -/
theorem rawSubcellFluctAMinusX_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) :
    rawSubcellFluctAMinusX C N tr U i j =
      rawFluctAMinus1D C N (tr.lfLeft j) (tr.lfRight j) (tr.uLeft j) (tr.uRight j)
        cartesianBasisVec1 (U · j) i := rfl

/-- Raw `y`-direction bottom-interface (`j - 1/2`) distortion fluctuation. -/
noncomputable def rawSubcellFluctAPlusY (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) : Mat3 :=
  rawFluctAPlus1D C N (tr.lfBottom i) (tr.lfTop i) (tr.uBottom i) (tr.uTop i)
    cartesianBasisVec2 (U i) j

/-- Definitional equation for `rawSubcellFluctAPlusY`. -/
theorem rawSubcellFluctAPlusY_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) :
    rawSubcellFluctAPlusY C N tr U i j =
      rawFluctAPlus1D C N (tr.lfBottom i) (tr.lfTop i) (tr.uBottom i) (tr.uTop i)
        cartesianBasisVec2 (U i) j := rfl

/-- Raw `y`-direction top-interface (`j + 1/2`) distortion fluctuation. -/
noncomputable def rawSubcellFluctAMinusY (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) : Mat3 :=
  rawFluctAMinus1D C N (tr.lfBottom i) (tr.lfTop i) (tr.uBottom i) (tr.uTop i)
    cartesianBasisVec2 (U i) j

/-- Definitional equation for `rawSubcellFluctAMinusY`. -/
theorem rawSubcellFluctAMinusY_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) :
    rawSubcellFluctAMinusY C N tr U i j =
      rawFluctAMinus1D C N (tr.lfBottom i) (tr.lfTop i) (tr.uBottom i) (tr.uTop i)
        cartesianBasisVec2 (U i) j := rfl

/-- Raw two-dimensional RRG subcell distortion right-hand side formed from the unprojected
fluctuations `rawSubcellFluctAPlusX/MinusX` and `rawSubcellFluctAPlusY/MinusY`. -/
noncomputable def rawDistortionSubcellRHS (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : NodalField N) (i j : Fin (N + 1)) : Mat3 :=
  -(K.lambdaX / gllRefWeights N i) • (rawSubcellFluctAPlusX C N tr U i j +
      rawSubcellFluctAMinusX C N tr U i j) - (K.lambdaY / gllRefWeights N j) •
      (rawSubcellFluctAPlusY C N tr U i j + rawSubcellFluctAMinusY C N tr U i j) + C.sourceA (U i j)

/-- Definitional equation for `rawDistortionSubcellRHS`. -/
theorem rawDistortionSubcellRHS_def (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : NodalField N) (i j : Fin (N + 1)) :
    rawDistortionSubcellRHS C K N tr U i j =
      -(K.lambdaX / gllRefWeights N i) • (rawSubcellFluctAPlusX C N tr U i j +
          rawSubcellFluctAMinusX C N tr U i j) - (K.lambdaY / gllRefWeights N j) •
          (rawSubcellFluctAPlusY C N tr U i j + rawSubcellFluctAMinusY C N tr U i j) +
        C.sourceA (U i j) := rfl

/-- Strong-form DGSEM distortion right-hand side obtained from the unprojected straight-path DLM
volume fluctuation `baselineFluctAMinus`, boundary `GC-FV` simultaneous approximation terms, and
`C.sourceA`. -/
noncomputable def baselineDistortionDGSEMRHS (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : NodalField N) (i j : Fin (N + 1)) : Mat3 :=
  -((2 * K.lambdaX) • (∑ m : Fin (N + 1),
        gllDiffMatrix N i m • baselineFluctAMinus C.ρ₀ (U i j) (U m j) cartesianBasisVec1) +
    (2 * K.lambdaY) • (∑ m : Fin (N + 1),
        gllDiffMatrix N j m • baselineFluctAMinus C.ρ₀ (U i j) (U i m) cartesianBasisVec2) +
    (K.lambdaX / gllRefWeights N i) •
      ((if i = 0 then
          (gcfvFluctMinus C (tr.lfLeft j) (U 0 j) (tr.uLeft j) (-cartesianBasisVec1)).A
        else 0) +
       (if i = Fin.last N then
          (gcfvFluctMinus C (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j) cartesianBasisVec1).A
        else 0)) +
    (K.lambdaY / gllRefWeights N j) •
      ((if j = 0 then
          (gcfvFluctMinus C (tr.lfBottom i) (U i 0) (tr.uBottom i) (-cartesianBasisVec2)).A
        else 0) +
       (if j = Fin.last N then
          (gcfvFluctMinus C (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) cartesianBasisVec2).A
        else 0))) + C.sourceA (U i j)

/-- Definitional equation for `baselineDistortionDGSEMRHS`. -/
theorem baselineDistortionDGSEMRHS_def (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : NodalField N) (i j : Fin (N + 1)) :
    baselineDistortionDGSEMRHS C K N tr U i j =
      -((2 * K.lambdaX) • (∑ m : Fin (N + 1),
            gllDiffMatrix N i m • baselineFluctAMinus C.ρ₀ (U i j) (U m j) cartesianBasisVec1) +
        (2 * K.lambdaY) • (∑ m : Fin (N + 1),
            gllDiffMatrix N j m • baselineFluctAMinus C.ρ₀ (U i j) (U i m) cartesianBasisVec2) +
        (K.lambdaX / gllRefWeights N i) •
          ((if i = 0 then
              (gcfvFluctMinus C (tr.lfLeft j) (U 0 j) (tr.uLeft j) (-cartesianBasisVec1)).A
            else 0) +
           (if i = Fin.last N then
              (gcfvFluctMinus C (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j)
                cartesianBasisVec1).A
            else 0)) +
        (K.lambdaY / gllRefWeights N j) •
          ((if j = 0 then
              (gcfvFluctMinus C (tr.lfBottom i) (U i 0) (tr.uBottom i) (-cartesianBasisVec2)).A
            else 0) +
           (if j = Fin.last N then
              (gcfvFluctMinus C (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) cartesianBasisVec2).A
            else 0))) + C.sourceA (U i j) := rfl

/-- Exact equivalence between the unprojected RRG subcell distortion right-hand side
`rawDistortionSubcellRHS` and the strong-form straight-path baseline `baselineDistortionDGSEMRHS`
for every polynomial degree `1 ≤ N`. -/
theorem rawDistortionSubcellRHS_eq_baselineDistortionDGSEMRHS (C : GPRClosure)
    (K : CartesianElement2D) {N : ℕ} (hN : 1 ≤ N) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) :
    rawDistortionSubcellRHS C K N tr U i j = baselineDistortionDGSEMRHS C K N tr U i j := by
  have h1d : ∀ lfL lfR uL uR (n : Vec3) (u : Fin (N + 1) → ReducedGPRState) k,
      rawFluctAPlus1D C N lfL lfR uL uR n u k + rawFluctAMinus1D C N lfL lfR uL uR n u k =
        (2 : ℝ) • (∑ m : Fin (N + 1), sbpStiffness N k m • baselineFluctAMinus C.ρ₀ (u k) (u m) n) +
          (if k = 0 then (gcfvFluctMinus C lfL (u 0) uL (-n)).A else 0) +
          (if k = Fin.last N then (gcfvFluctMinus C lfR (u (Fin.last N)) uR n).A else 0) :=
    fun lfL lfR uL uR n u k ↦ rrgFluctPlus_add_rrgFluctMinus_eq hN
      (fun a b ↦ (rem_G_endpoint_subcell C a b n).2.1)
      (fun a b ↦ (rem_G_endpoint_subcell C a b n).1.2.1)
      (fun a b ↦ (rem_G_endpoint_subcell C a b n).2.2.1)
      (fun a ↦ (rem_G_endpoint_subcell C a a n).2.2.2) _ _ u k
  rw [rawDistortionSubcellRHS_def, rawSubcellFluctAPlusX_def, rawSubcellFluctAMinusX_def,
    rawSubcellFluctAPlusY_def, rawSubcellFluctAMinusY_def,
    h1d _ _ _ _ cartesianBasisVec1 (U · j) i, h1d _ _ _ _ cartesianBasisVec2 (U i) j,
    baselineDistortionDGSEMRHS_def]
  have hvolX := smul_two_sbpStiffness_eq K.lambdaX hN i
    (fun m ↦ baselineFluctAMinus C.ρ₀ (U i j) (U m j) cartesianBasisVec1)
  have hvolY := smul_two_sbpStiffness_eq K.lambdaY hN j
    (fun m ↦ baselineFluctAMinus C.ρ₀ (U i j) (U i m) cartesianBasisVec2)
  simp only [neg_smul, smul_add, hvolX, hvolY]; abel

/-- Concrete admissible counterexample (`N = 1`, `ρ₀ = 1`) demonstrating that the unprojected RRG
subcell distortion fluctuation `rawFluctAMinus1D` violates the one-sided discrete companion density
contraction whenever `cubicJumpPoly` and `avgNormalVel` are nonzero. -/
theorem rawFluctAMinus1D_companion_contraction_counterexample :
    ∃ (C : GPRClosure) (u : Fin 2 → ReducedGPRState),
      IsIsochoricSource C.sourceA ∧
      C.ρ₀ = 1 ∧
      C.IsAdmissible (u 0) ∧ C.IsAdmissible (u 1) ∧
      0 < (u 0).A.det ∧ 0 < (u 1).A.det ∧
      cubicJumpPoly (u 0).A (u 1).A ≠ 0 ∧
      avgNormalVel C.ρ₀ (u 0) (u 1) cartesianBasisVec1 ≠ 0 ∧
      C.ρ₀ * frobeniusInner (u 0).A.cofactor
          (rawFluctAMinus1D C 1 0 0 (u 0) (u 1) cartesianBasisVec1 u 0) ≠
        consPrefixFlux 1 (fun UL UR ↦ centralMassFlux C.ρ₀ UL UR cartesianBasisVec1)
          (gcfvDensityFlux C.ρ₀ 0 (u 0) (u 0) cartesianBasisVec1)
          (gcfvDensityFlux C.ρ₀ 0 (u 1) (u 1) cartesianBasisVec1) u 1 -
          physMassFlux C.ρ₀ (u 0) cartesianBasisVec1 := by
  let P : StiffenedGasEOS :=
    { ρ₀ := 1, T₀ := 1, c_v := 1, γ := 7 / 5, p_inf := 0, c_s := 1, c_h := 1, τ₁ := 1, τ₂ := 1 }
  let C : GPRClosure := stiffenedGasGPRClosure P
  let u₀ : ReducedGPRState := ⟨⟨0, 1⟩, 1, 0⟩
  let u₁ : ReducedGPRState := ⟨⟨![8, 0, 0], 12⟩, (2 : ℝ) • 1, 0⟩
  let u : Fin 2 → ReducedGPRState := ![u₀, u₁]
  refine ⟨C, u, isIsochoricSource_stiffenedGasGPRClosure P, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have heq := (isAdmissible_stiffenedGas_equilibrium P zero_lt_one zero_lt_one zero_lt_one).1
    convert heq using 1; dsimp [u, u₀, P]; congr 2; norm_num
  · have hdet1 : u₁.A.det = 8 := by
      change ((2 : ℝ) • (1 : Mat3)).det = 8
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]; norm_num
    have hρ1 : recoveredDensity 1 u₁ = 8 := by rw [recoveredDensity_def, hdet1]; norm_num
    have hv1 : recoveredVelocity 1 u₁ = ![1, 0, 0] := by
      rw [recoveredVelocity_def, hρ1]; ext r; fin_cases r <;> norm_num [u₁]
    have hdev1 : distortionDev u₁.A = 0 := by
      change distortionDev ((2 : ℝ) • (1 : Mat3)) = 0
      rw [distortionDev_def, distortionMetric_def, Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, Elasticity.deviatoric_smul,
        Elasticity.deviatoric_one, smul_zero]
    have hpsi1 : shearInvariant u₁.A = 0 := by rw [shearInvariant_def, hdev1, frobeniusNormSq_zero]
    have hnh1 : nonHydroSpecificEnergy ![1, 0, 0] 1 1 u₁.A u₁.J = 1 / 2 := by
      rw [nonHydroSpecificEnergy_def, hpsi1]
      simp [u₁, dotProduct, Fin.sum_univ_three]
    have hT1 : C.temperature u₁ = 1 := by
      dsimp [C, P]
      rw [hdet1, hv1, hnh1]
      dsimp [u₁]; norm_num
    change C.IsAdmissible u₁
    rw [GPRClosure.isAdmissible_iff]
    exact ⟨zero_lt_one, by linarith [hdet1], by linarith [hT1]⟩
  · change 0 < (1 : Mat3).det; rw [Matrix.det_one]; exact zero_lt_one
  · change 0 < ((2 : ℝ) • (1 : Mat3)).det
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]; norm_num
  · change cubicJumpPoly (1 : Mat3) ((2 : ℝ) • (1 : Mat3)) ≠ 0
    rw [cubicJumpPoly_def, show (2 : ℝ) • (1 : Mat3) - 1 = (1 : Mat3) by ext r s; simp; ring,
      Matrix.det_one]
    exact one_ne_zero
  · have hdet0 : u₀.A.det = 1 := Matrix.det_one
    have hdet1 : u₁.A.det = 8 := by
      change ((2 : ℝ) • (1 : Mat3)).det = 8
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]; norm_num
    change avgNormalVel 1 u₀ u₁ cartesianBasisVec1 ≠ 0
    rw [avgNormalVel_def, arithAvg_def, normalVel_def, normalVel_def, recoveredVelocity_def,
      recoveredVelocity_def, recoveredDensity_def, recoveredDensity_def, hdet0, hdet1]
    simp [u₀, u₁, dotProduct, Fin.sum_univ_three]
  · let n := cartesianBasisVec1
    have hQ00 : sbpStiffness 1 0 0 = -(1 / 2 : ℝ) := by
      have hsbp := congr_fun (congr_fun (sbp_identities_gll (by decide : 1 ≤ 1)).1 0) 0
      simp only [Matrix.add_apply, Matrix.transpose_apply] at hsbp
      have hB00 : sbpBoundaryOp (1 + 1) 0 0 = -1 :=
        sbpBoundaryOp_apply_zero_zero (by decide : 2 ≤ 1 + 1)
      linarith
    have hQ01 : sbpStiffness 1 0 1 = 1 / 2 := by
      have hrow := sum_sbpStiffness_row 1 0
      rw [Fin.sum_univ_two, hQ00] at hrow; linarith
    have hrawP : rawFluctAPlus1D C 1 0 0 (u 0) (u 1) n u 0 = 0 := by
      rw [rawFluctAPlus1D_def, rrgFluctPlus_zero, gcfvFluctMinus_self]; rfl
    have hraw_sum : rawFluctAPlus1D C 1 0 0 (u 0) (u 1) n u 0 +
        rawFluctAMinus1D C 1 0 0 (u 0) (u 1) n u 0 =
        (2 : ℝ) • (∑ m : Fin 2, sbpStiffness 1 0 m • baselineFluctAMinus C.ρ₀ (u 0) (u m) n) +
          (if (0 : Fin 2) = 0 then (gcfvFluctMinus C 0 (u 0) (u 0) (-n)).A else 0) +
          (if (0 : Fin 2) = Fin.last 1 then (gcfvFluctMinus C 0 (u 1) (u 1) n).A else 0) :=
      rrgFluctPlus_add_rrgFluctMinus_eq (by decide : 1 ≤ 1)
        (fun a b ↦ (rem_G_endpoint_subcell C a b n).2.1)
        (fun a b ↦ (rem_G_endpoint_subcell C a b n).1.2.1)
        (fun a b ↦ (rem_G_endpoint_subcell C a b n).2.2.1)
        (fun a ↦ (rem_G_endpoint_subcell C a a n).2.2.2)
        (gcfvFluctMinus C 0 (u 0) (u 0) (-n)).A (gcfvFluctMinus C 0 (u 1) (u 1) n).A u 0
    have h0_ne_last : (0 : Fin 2) ≠ Fin.last 1 := by decide
    rw [hrawP, zero_add, Fin.sum_univ_two, baselineFluctAMinus_self, smul_zero, zero_add,
      hQ01, smul_smul, gcfvFluctMinus_self] at hraw_sum
    simp only [h0_ne_last, ↓reduceIte] at hraw_sum
    have hrawM : rawFluctAMinus1D C 1 0 0 (u 0) (u 1) n u 0 =
        baselineFluctAMinus 1 u₀ u₁ n := by
      simpa [C, P, u] using hraw_sum
    have hpre_sub := (consPrefixFlux_sub_eq (by decide : 1 ≤ 1)
      (f := fun V ↦ physMassFlux C.ρ₀ V n) (fStar := fun a b ↦ centralMassFlux C.ρ₀ a b n)
      (fun a b ↦ centralMassFlux_swap C.ρ₀ b a n) (fun a ↦ centralMassFlux_self C.ρ₀ a n)
      (gcfvDensityFlux C.ρ₀ 0 (u 0) (u 0) n) (gcfvDensityFlux C.ρ₀ 0 (u 1) (u 1) n) u 0).2
    have hcast0 : (Fin.castSucc (0 : Fin 2) : Fin 3) = 0 := rfl
    have hsucc0 : (Fin.succ (0 : Fin 2) : Fin 3) = 1 := rfl
    rw [hcast0, hsucc0, consPrefixFlux_zero, consResidual1D_def,
      Fin.sum_univ_two, hQ00, hQ01, centralMassFlux_self] at hpre_sub
    simp only [h0_ne_last, ↓reduceIte, gcfvDensityFlux_self, sub_self, smul_eq_mul] at hpre_sub
    have hRHS : consPrefixFlux 1 (fun UL UR ↦ centralMassFlux C.ρ₀ UL UR n)
          (gcfvDensityFlux C.ρ₀ 0 (u 0) (u 0) n) (gcfvDensityFlux C.ρ₀ 0 (u 1) (u 1) n) u 1 -
          physMassFlux C.ρ₀ (u 0) n = centralMassFlux 1 u₀ u₁ n - physMassFlux 1 u₀ n := by
      rw [gcfvDensityFlux_self, gcfvDensityFlux_self]
      dsimp [C, P, u] at hpre_sub ⊢
      linarith
    rw [hrawM, hRHS]
    change 1 * frobeniusInner u₀.A.cofactor (baselineFluctAMinus 1 u₀ u₁ n) ≠
      centralMassFlux 1 u₀ u₁ n - physMassFlux 1 u₀ n
    have hdet0 : u₀.A.det = 1 := Matrix.det_one
    have hdet1 : u₁.A.det = 8 := by
      change ((2 : ℝ) • (1 : Mat3)).det = 8
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]; norm_num
    have hdA : u₁.A - u₀.A = u₀.A := by
      change (2 : ℝ) • (1 : Mat3) - 1 = 1; ext r s; simp; ring
    have hv0 : recoveredVelocity 1 u₀ = 0 := by simp [recoveredVelocity_def, u₀]
    have hv1 : recoveredVelocity 1 u₁ = ![1, 0, 0] := by
      rw [recoveredVelocity_def, recoveredDensity_def, hdet1]
      ext r; fin_cases r <;> norm_num [u₁]
    have hvn : avgNormalVel 1 u₀ u₁ n = 1 / 2 := by
      rw [avgNormalVel_def, arithAvg_def, normalVel_def, normalVel_def, hv0, hv1]
      simp [n, dotProduct, Fin.sum_univ_three]
    have hLHS : 1 * frobeniusInner u₀.A.cofactor (baselineFluctAMinus 1 u₀ u₁ n) = 5 / 4 := by
      rw [one_mul, baselineFluctAMinus_def, hdA, hvn, hv0, hv1, sub_zero,
        frobeniusInner_add_right, frobeniusInner_smul_right, frobeniusInner_smul_right,
        frobeniusInner_cofactor_self, frobeniusInner_cofactor_mulVec_vecOuter, hdet0]
      simp [n, dotProduct, Fin.sum_univ_three]; norm_num
    have hRHS_val : centralMassFlux 1 u₀ u₁ n - physMassFlux 1 u₀ n = 4 := by
      rw [centralMassFlux_def, arithAvg_def, physMassFlux_def, physMassFlux_def,
        recoveredDensity_def, recoveredDensity_def, hdet0, hdet1, hv0, hv1]
      simp [n, dotProduct, Fin.sum_univ_three]; norm_num
    rw [hLHS, hRHS_val]; norm_num

end RawDistortionSubcell

/-! ### 2. Projected Distortion Subcell Form and Subcell Equivalence -/

section ProjectedDistortionSubcell

/-- General 1D projected right-interface (`k + 1/2`) distortion fluctuation. -/
noncomputable def projFluctAMinus1D (C : GPRClosure) (N : ℕ) (lfL lfR : ℝ) (uL uR : ReducedGPRState)
    (n : Vec3) (u : Fin (N + 1) → ReducedGPRState) (k : Fin (N + 1)) : Mat3 :=
  let rawM := rawFluctAMinus1D C N lfL lfR uL uR n u k
  let hSub := consPrefixFlux N (fun UL UR ↦ centralMassFlux C.ρ₀ UL UR n)
    (gcfvDensityFlux C.ρ₀ lfL uL (u 0) n) (gcfvDensityFlux C.ρ₀ lfR (u (Fin.last N)) uR n)
    u (Fin.succ k) / C.ρ₀
  rawM + (hSub - physDetFlux (u k).A (recoveredVelocity C.ρ₀ (u k)) n -
    frobeniusInner (u k).A.cofactor rawM) • cofactorProjector (u k).A

/-- Definitional equation for `projFluctAMinus1D`. -/
theorem projFluctAMinus1D_def (C : GPRClosure) (N : ℕ) (lfL lfR : ℝ) (uL uR : ReducedGPRState)
    (n : Vec3) (u : Fin (N + 1) → ReducedGPRState) (k : Fin (N + 1)) :
    projFluctAMinus1D C N lfL lfR uL uR n u k =
      let rawM := rawFluctAMinus1D C N lfL lfR uL uR n u k
      let hSub := consPrefixFlux N (fun UL UR ↦ centralMassFlux C.ρ₀ UL UR n)
        (gcfvDensityFlux C.ρ₀ lfL uL (u 0) n) (gcfvDensityFlux C.ρ₀ lfR (u (Fin.last N)) uR n)
        u (Fin.succ k) / C.ρ₀
      rawM + (hSub - physDetFlux (u k).A (recoveredVelocity C.ρ₀ (u k)) n -
        frobeniusInner (u k).A.cofactor rawM) • cofactorProjector (u k).A := rfl

/-- General 1D projected left-interface (`k - 1/2`) distortion fluctuation. -/
noncomputable def projFluctAPlus1D (C : GPRClosure) (N : ℕ) (lfL lfR : ℝ) (uL uR : ReducedGPRState)
    (n : Vec3) (u : Fin (N + 1) → ReducedGPRState) (k : Fin (N + 1)) : Mat3 :=
  let rawP := rawFluctAPlus1D C N lfL lfR uL uR n u k
  let hSub := consPrefixFlux N (fun UL UR ↦ centralMassFlux C.ρ₀ UL UR n)
    (gcfvDensityFlux C.ρ₀ lfL uL (u 0) n) (gcfvDensityFlux C.ρ₀ lfR (u (Fin.last N)) uR n)
    u (Fin.castSucc k) / C.ρ₀
  rawP + (physDetFlux (u k).A (recoveredVelocity C.ρ₀ (u k)) n - hSub -
    frobeniusInner (u k).A.cofactor rawP) • cofactorProjector (u k).A

/-- Definitional equation for `projFluctAPlus1D`. -/
theorem projFluctAPlus1D_def (C : GPRClosure) (N : ℕ) (lfL lfR : ℝ) (uL uR : ReducedGPRState)
    (n : Vec3) (u : Fin (N + 1) → ReducedGPRState) (k : Fin (N + 1)) :
    projFluctAPlus1D C N lfL lfR uL uR n u k =
      let rawP := rawFluctAPlus1D C N lfL lfR uL uR n u k
      let hSub := consPrefixFlux N (fun UL UR ↦ centralMassFlux C.ρ₀ UL UR n)
        (gcfvDensityFlux C.ρ₀ lfL uL (u 0) n) (gcfvDensityFlux C.ρ₀ lfR (u (Fin.last N)) uR n)
        u (Fin.castSucc k) / C.ρ₀
      rawP + (physDetFlux (u k).A (recoveredVelocity C.ρ₀ (u k)) n - hSub -
        frobeniusInner (u k).A.cofactor rawP) • cofactorProjector (u k).A := rfl

/-- Unique Frobenius optimality and exact density contraction of `projFluctAMinus1D` and
`projFluctAPlus1D`. -/
theorem projFluctA1D_opt_and_contraction {C : GPRClosure} (hρ₀ : C.ρ₀ ≠ 0) (N : ℕ) (lfL lfR : ℝ)
    (uL uR : ReducedGPRState) (n : Vec3) (u : Fin (N + 1) → ReducedGPRState)
    (k : Fin (N + 1)) (hk : (u k).A.det ≠ 0) :
    let rawM := rawFluctAMinus1D C N lfL lfR uL uR n u k
    let rawP := rawFluctAPlus1D C N lfL lfR uL uR n u k
    let tildeM := projFluctAMinus1D C N lfL lfR uL uR n u k
    let tildeP := projFluctAPlus1D C N lfL lfR uL uR n u k
    let FR := consPrefixFlux N (fun UL UR ↦ centralMassFlux C.ρ₀ UL UR n)
      (gcfvDensityFlux C.ρ₀ lfL uL (u 0) n) (gcfvDensityFlux C.ρ₀ lfR (u (Fin.last N)) uR n)
      u (Fin.succ k)
    let FL := consPrefixFlux N (fun UL UR ↦ centralMassFlux C.ρ₀ UL UR n)
      (gcfvDensityFlux C.ρ₀ lfL uL (u 0) n) (gcfvDensityFlux C.ρ₀ lfR (u (Fin.last N)) uR n)
      u (Fin.castSucc k)
    let fk := physMassFlux C.ρ₀ (u k) n
    C.ρ₀ * frobeniusInner (u k).A.cofactor tildeM = FR - fk ∧
    C.ρ₀ * frobeniusInner (u k).A.cofactor tildeP = fk - FL ∧
    (∀ X : Mat3, C.ρ₀ * frobeniusInner (u k).A.cofactor X = FR - fk →
      (1 / 2 : ℝ) * frobeniusNormSq (tildeM - rawM) ≤ (1 / 2 : ℝ) * frobeniusNormSq (X - rawM) ∧
        ((1 / 2 : ℝ) * frobeniusNormSq (X - rawM) =
          (1 / 2 : ℝ) * frobeniusNormSq (tildeM - rawM) ↔ X = tildeM)) ∧
    (∀ X : Mat3, C.ρ₀ * frobeniusInner (u k).A.cofactor X = fk - FL →
      (1 / 2 : ℝ) * frobeniusNormSq (tildeP - rawP) ≤ (1 / 2 : ℝ) * frobeniusNormSq (X - rawP) ∧
        ((1 / 2 : ℝ) * frobeniusNormSq (X - rawP) =
          (1 / 2 : ℝ) * frobeniusNormSq (tildeP - rawP) ↔ X = tildeP)) := by
  intro rawM rawP tildeM tildeP FR FL fk
  have hcof := cofactor_ne_zero_of_det_ne_zero hk
  let bM := FR / C.ρ₀ - physDetFlux (u k).A (recoveredVelocity C.ρ₀ (u k)) n
  let bP := physDetFlux (u k).A (recoveredVelocity C.ρ₀ (u k)) n - FL / C.ρ₀
  have hM_eq : tildeM = frobeniusMinProj (u k).A.cofactor rawM bM := by
    rw [frobeniusMinProj_cofactor_eq]; rfl
  have hP_eq : tildeP = frobeniusMinProj (u k).A.cofactor rawP bP := by
    rw [frobeniusMinProj_cofactor_eq]; rfl
  have hOptM := frobeniusMinProj_unique_minimizer hcof rawM bM
  have hOptP := frobeniusMinProj_unique_minimizer hcof rawP bP
  rw [← hM_eq] at hOptM; rw [← hP_eq] at hOptP
  have hfk := physMassFlux_eq_rho0_mul_physDetFlux C.ρ₀ (u k) n
  have hbM : C.ρ₀ * bM = FR - fk := by dsimp only [bM]; rw [mul_sub, mul_div_cancel₀ _ hρ₀, ← hfk]
  have hbP : C.ρ₀ * bP = fk - FL := by dsimp only [bP]; rw [mul_sub, mul_div_cancel₀ _ hρ₀, ← hfk]
  exact ⟨by rw [hOptM.1, hbM], by rw [hOptP.1, hbP],
    fun X hX ↦ hOptM.2 X (mul_left_cancel₀ hρ₀ (by rw [hX, hbM])),
    fun X hX ↦ hOptP.2 X (mul_left_cancel₀ hρ₀ (by rw [hX, hbP]))⟩

/-- Boundary preservation of `projFluctAPlus1D` at `k = 0`. -/
theorem projFluctAPlus1D_zero {C : GPRClosure} (hρ₀ : C.ρ₀ ≠ 0) (N : ℕ) (lfL lfR : ℝ)
    (uExtL uExtR : ReducedGPRState) (n : Vec3) (u : Fin (N + 1) → ReducedGPRState)
    (h0 : (u 0).A.det ≠ 0) :
    projFluctAPlus1D C N lfL lfR uExtL uExtR n u 0 =
      (gcfvFluctMinus C lfL (u 0) uExtL (-n)).A := by
  have hraw : rawFluctAPlus1D C N lfL lfR uExtL uExtR n u 0 =
      (gcfvFluctMinus C lfL (u 0) uExtL (-n)).A := by rw [rawFluctAPlus1D, rrgFluctPlus_zero]
  have hface := gcdg_face_density_contraction C lfL uExtL h0 (-n)
  rw [gcfvDensityFlux_neg_normal_eq, physMassFlux_neg_normal,
    physMassFlux_eq_rho0_mul_physDetFlux] at hface
  rw [projFluctAPlus1D, hraw, Fin.castSucc_zero, consPrefixFlux_zero]
  rw [show physDetFlux (u 0).A (recoveredVelocity C.ρ₀ (u 0)) n -
      gcfvDensityFlux C.ρ₀ lfL uExtL (u 0) n / C.ρ₀ -
      frobeniusInner (u 0).A.cofactor (gcfvFluctMinus C lfL (u 0) uExtL (-n)).A = 0 by
    apply mul_left_cancel₀ hρ₀; rw [mul_zero, mul_sub, mul_sub, mul_div_cancel₀ _ hρ₀]; linarith,
    zero_smul, add_zero]

/-- Boundary preservation of `projFluctAMinus1D` at `k = Fin.last N`. -/
theorem projFluctAMinus1D_last {C : GPRClosure} (hρ₀ : C.ρ₀ ≠ 0) (N : ℕ) (lfL lfR : ℝ)
    (uExtL uExtR : ReducedGPRState) (n : Vec3) (u : Fin (N + 1) → ReducedGPRState)
    (hlast : (u (Fin.last N)).A.det ≠ 0) :
    projFluctAMinus1D C N lfL lfR uExtL uExtR n u (Fin.last N) =
      (gcfvFluctMinus C lfR (u (Fin.last N)) uExtR n).A := by
  have hraw : rawFluctAMinus1D C N lfL lfR uExtL uExtR n u (Fin.last N) =
      (gcfvFluctMinus C lfR (u (Fin.last N)) uExtR n).A := by
    rw [rawFluctAMinus1D, rrgFluctMinus_last]
  have hface := gcdg_face_density_contraction C lfR uExtR hlast n
  rw [physMassFlux_eq_rho0_mul_physDetFlux] at hface
  rw [projFluctAMinus1D, hraw,
    show (Fin.succ (Fin.last N) : Fin (N + 2)) = Fin.last (N + 1) by ext; simp, consPrefixFlux_last]
  rw [show gcfvDensityFlux C.ρ₀ lfR (u (Fin.last N)) uExtR n / C.ρ₀ -
      physDetFlux (u (Fin.last N)).A (recoveredVelocity C.ρ₀ (u (Fin.last N))) n -
      frobeniusInner (u (Fin.last N)).A.cofactor
        (gcfvFluctMinus C lfR (u (Fin.last N)) uExtR n).A = 0 by
    apply mul_left_cancel₀ hρ₀; rw [mul_zero, mul_sub, mul_sub, mul_div_cancel₀ _ hρ₀]; linarith,
    zero_smul, add_zero]

/-- **1D directional equivalence of projected distortion subcell fluctuations**: for `1 ≤ N`,
`C.ρ₀ ≠ 0`, and `(u k).A.det ≠ 0`, the projected subcell pair sums to the strong-form `GC-DG`
directional distortion residual because the cofactor projection commutes with the receiving-node
SBP lift. -/
theorem projFluctA1D_sum_eq_dg {C : GPRClosure} {N : ℕ} (hN : 1 ≤ N) (hρ₀ : C.ρ₀ ≠ 0)
    (lfL lfR : ℝ) (uExtL uExtR : ReducedGPRState) (n : Vec3)
    (u : Fin (N + 1) → ReducedGPRState) (k : Fin (N + 1)) (hk : (u k).A.det ≠ 0) :
    projFluctAPlus1D C N lfL lfR uExtL uExtR n u k +
        projFluctAMinus1D C N lfL lfR uExtL uExtR n u k =
      (2 : ℝ) • (∑ m : Fin (N + 1), sbpStiffness N k m • gcFluctAMinus C.ρ₀ (u k) (u m) n) +
        (if k = 0 then (gcfvFluctMinus C lfL (u 0) uExtL (-n)).A else 0) +
        (if k = Fin.last N then (gcfvFluctMinus C lfR (u (Fin.last N)) uExtR n).A else 0) := by
  let fL := gcfvDensityFlux C.ρ₀ lfL uExtL (u 0) n
  let fR := gcfvDensityFlux C.ρ₀ lfR (u (Fin.last N)) uExtR n
  let pre := consPrefixFlux N (fun a b ↦ centralMassFlux C.ρ₀ a b n) fL fR u
  let rawRes := rawFluctAPlus1D C N lfL lfR uExtL uExtR n u k +
    rawFluctAMinus1D C N lfL lfR uExtL uExtR n u k
  let dgRes := (2 : ℝ) •
    (∑ m : Fin (N + 1), sbpStiffness N k m • gcFluctAMinus C.ρ₀ (u k) (u m) n) +
    (if k = 0 then (gcfvFluctMinus C lfL (u 0) uExtL (-n)).A else 0) +
    (if k = Fin.last N then (gcfvFluctMinus C lfR (u (Fin.last N)) uExtR n).A else 0)
  let Rg := (pre (Fin.succ k) - pre (Fin.castSucc k)) / C.ρ₀
  have hproj_sum : projFluctAPlus1D C N lfL lfR uExtL uExtR n u k +
      projFluctAMinus1D C N lfL lfR uExtL uExtR n u k =
      rawRes + (Rg - frobeniusInner (u k).A.cofactor rawRes) • cofactorProjector (u k).A := by
    rw [projFluctAPlus1D, projFluctAMinus1D]; dsimp [rawRes, Rg, pre, fL, fR]
    rw [frobeniusInner_add_right]
    ext r s; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sub_div]; ring
  have hraw_eq : rawRes =
      (2 : ℝ) • (∑ m : Fin (N + 1), sbpStiffness N k m • baselineFluctAMinus C.ρ₀ (u k) (u m) n) +
        (if k = 0 then (gcfvFluctMinus C lfL (u 0) uExtL (-n)).A else 0) +
        (if k = Fin.last N then (gcfvFluctMinus C lfR (u (Fin.last N)) uExtR n).A else 0) :=
    rrgFluctPlus_add_rrgFluctMinus_eq hN (fun a b ↦ (rem_G_endpoint_subcell C a b n).2.1)
      (fun a b ↦ (rem_G_endpoint_subcell C a b n).1.2.1)
      (fun a b ↦ (rem_G_endpoint_subcell C a b n).2.2.1)
      (fun a ↦ (rem_G_endpoint_subcell C a a n).2.2.2)
      (gcfvFluctMinus C lfL (u 0) uExtL (-n)).A
      (gcfvFluctMinus C lfR (u (Fin.last N)) uExtR n).A u k
  let Ck : ℝ := 2 * ∑ m : Fin (N + 1), sbpStiffness N k m * projResidualL C.ρ₀ (u k) (u m) n
  have hdg_decomp : dgRes = rawRes + Ck • cofactorProjector (u k).A := by
    dsimp [dgRes, Ck]; rw [hraw_eq]
    rw [show (2 : ℝ) • (∑ m : Fin (N + 1), sbpStiffness N k m • gcFluctAMinus C.ρ₀ (u k) (u m) n) =
        (2 : ℝ) • (∑ m : Fin (N + 1), sbpStiffness N k m • baselineFluctAMinus C.ρ₀ (u k) (u m) n) +
          (2 * ∑ m : Fin (N + 1), sbpStiffness N k m * projResidualL C.ρ₀ (u k) (u m) n) •
            cofactorProjector (u k).A by
      simp_rw [gcFluctAMinus_def, smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul]
      rw [smul_add, smul_smul]]; abel
  have hdg_contr : C.ρ₀ * frobeniusInner (u k).A.cofactor dgRes = C.ρ₀ * Rg := by
    have htele := (consPrefixFlux_sub_eq hN (f := fun V ↦ physMassFlux C.ρ₀ V n)
      (fStar := fun a b ↦ centralMassFlux C.ρ₀ a b n)
      (fun a b ↦ centralMassFlux_swap C.ρ₀ b a n) (fun a ↦ centralMassFlux_self C.ρ₀ a n)
      fL fR u k).2
    rw [show C.ρ₀ * Rg = consResidual1D N (fun V ↦ physMassFlux C.ρ₀ V n)
        (fun a b ↦ centralMassFlux C.ρ₀ a b n) fL fR u k by
          dsimp [Rg, pre]; rw [mul_div_cancel₀ _ hρ₀, htele],
      consResidual1D_def]
    dsimp [dgRes]
    rw [frobeniusInner_add_right, frobeniusInner_add_right, frobeniusInner_smul_right,
      frobeniusInner_sum_right]
    have hvol : C.ρ₀ * (2 * ∑ m : Fin (N + 1),
          frobeniusInner (u k).A.cofactor (sbpStiffness N k m • gcFluctAMinus C.ρ₀ (u k) (u m) n)) =
        2 * ∑ m : Fin (N + 1), sbpStiffness N k m * centralMassFlux C.ρ₀ (u k) (u m) n := by
      simp_rw [frobeniusInner_smul_right]
      rw [show C.ρ₀ * (2 * ∑ m : Fin (N + 1), sbpStiffness N k m *
            frobeniusInner (u k).A.cofactor (gcFluctAMinus C.ρ₀ (u k) (u m) n)) =
          2 * ∑ m : Fin (N + 1), sbpStiffness N k m *
            (C.ρ₀ * frobeniusInner (u k).A.cofactor (gcFluctAMinus C.ρ₀ (u k) (u m) n)) by
        rw [← mul_assoc, mul_comm C.ρ₀ 2, mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      simp_rw [gcdg_volume_density_contraction C.ρ₀ _ hk n, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, sum_sbpStiffness_row N k, zero_mul, sub_zero]
    have hL : C.ρ₀ * frobeniusInner (u k).A.cofactor
        (if k = 0 then (gcfvFluctMinus C lfL (u 0) uExtL (-n)).A else 0) =
        -(if k = 0 then fL - physMassFlux C.ρ₀ (u 0) n else 0) := by
      split_ifs with hk0
      · subst hk0; dsimp [fL]; rw [gcdg_face_density_contraction C lfL uExtL hk (-n),
          gcfvDensityFlux_neg_normal_eq, physMassFlux_neg_normal]; ring
      · simp
    have hR : C.ρ₀ * frobeniusInner (u k).A.cofactor
        (if k = Fin.last N then (gcfvFluctMinus C lfR (u (Fin.last N)) uExtR n).A else 0) =
        if k = Fin.last N then fR - physMassFlux C.ρ₀ (u (Fin.last N)) n else 0 := by
      split_ifs with hkN
      · subst hkN; exact gcdg_face_density_contraction C lfR uExtR hk n
      · simp
    linear_combination hvol + hL + hR
  have hCk : Ck = Rg - frobeniusInner (u k).A.cofactor rawRes := by
    have h1 := mul_left_cancel₀ hρ₀ hdg_contr
    rw [hdg_decomp, frobeniusInner_add_right, frobeniusInner_smul_right,
      frobeniusInner_cofactor_cofactorProjector hk, mul_one] at h1; linarith
  rw [hproj_sum, ← hCk, ← hdg_decomp]

/-- Projected `x`-direction right-interface (`i + 1/2`) distortion fluctuation. -/
noncomputable def projSubcellFluctAMinusX (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) : Mat3 :=
  projFluctAMinus1D C N (tr.lfLeft j) (tr.lfRight j) (tr.uLeft j) (tr.uRight j)
    cartesianBasisVec1 (U · j) i

/-- Definitional equation for `projSubcellFluctAMinusX`. -/
theorem projSubcellFluctAMinusX_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) :
    projSubcellFluctAMinusX C N tr U i j =
      projFluctAMinus1D C N (tr.lfLeft j) (tr.lfRight j) (tr.uLeft j) (tr.uRight j)
        cartesianBasisVec1 (U · j) i := rfl

/-- Projected `x`-direction left-interface (`i - 1/2`) distortion fluctuation. -/
noncomputable def projSubcellFluctAPlusX (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) : Mat3 :=
  projFluctAPlus1D C N (tr.lfLeft j) (tr.lfRight j) (tr.uLeft j) (tr.uRight j)
    cartesianBasisVec1 (U · j) i

/-- Definitional equation for `projSubcellFluctAPlusX`. -/
theorem projSubcellFluctAPlusX_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) :
    projSubcellFluctAPlusX C N tr U i j =
      projFluctAPlus1D C N (tr.lfLeft j) (tr.lfRight j) (tr.uLeft j) (tr.uRight j)
        cartesianBasisVec1 (U · j) i := rfl

/-- Projected `y`-direction top-interface (`j + 1/2`) distortion fluctuation. -/
noncomputable def projSubcellFluctAMinusY (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) : Mat3 :=
  projFluctAMinus1D C N (tr.lfBottom i) (tr.lfTop i) (tr.uBottom i) (tr.uTop i)
    cartesianBasisVec2 (U i) j

/-- Definitional equation for `projSubcellFluctAMinusY`. -/
theorem projSubcellFluctAMinusY_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) :
    projSubcellFluctAMinusY C N tr U i j =
      projFluctAMinus1D C N (tr.lfBottom i) (tr.lfTop i) (tr.uBottom i) (tr.uTop i)
        cartesianBasisVec2 (U i) j := rfl

/-- Projected `y`-direction bottom-interface (`j - 1/2`) distortion fluctuation. -/
noncomputable def projSubcellFluctAPlusY (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) : Mat3 :=
  projFluctAPlus1D C N (tr.lfBottom i) (tr.lfTop i) (tr.uBottom i) (tr.uTop i)
    cartesianBasisVec2 (U i) j

/-- Definitional equation for `projSubcellFluctAPlusY`. -/
theorem projSubcellFluctAPlusY_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) :
    projSubcellFluctAPlusY C N tr U i j =
      projFluctAPlus1D C N (tr.lfBottom i) (tr.lfTop i) (tr.uBottom i) (tr.uTop i)
        cartesianBasisVec2 (U i) j := rfl

/-- Exact one-sided density contractions of the 2D high-order projected distortion fluctuations. -/
theorem projSubcellFluctA_contractions {C : GPRClosure} (hρ₀ : C.ρ₀ ≠ 0) (N : ℕ)
    (tr : ElementFaceTraces N) (U : NodalField N) (i j : Fin (N + 1)) (hdet : (U i j).A.det ≠ 0) :
    C.ρ₀ * frobeniusInner (U i j).A.cofactor (projSubcellFluctAMinusX C N tr U i j) =
        consSubcellFluxRhoX C.ρ₀ N tr U (Fin.succ i) j -
          physMassFlux C.ρ₀ (U i j) cartesianBasisVec1 ∧
      C.ρ₀ * frobeniusInner (U i j).A.cofactor (projSubcellFluctAPlusX C N tr U i j) =
        physMassFlux C.ρ₀ (U i j) cartesianBasisVec1 -
          consSubcellFluxRhoX C.ρ₀ N tr U (Fin.castSucc i) j ∧
      C.ρ₀ * frobeniusInner (U i j).A.cofactor (projSubcellFluctAMinusY C N tr U i j) =
        consSubcellFluxRhoY C.ρ₀ N tr U i (Fin.succ j) -
          physMassFlux C.ρ₀ (U i j) cartesianBasisVec2 ∧
      C.ρ₀ * frobeniusInner (U i j).A.cofactor (projSubcellFluctAPlusY C N tr U i j) =
        physMassFlux C.ρ₀ (U i j) cartesianBasisVec2 -
          consSubcellFluxRhoY C.ρ₀ N tr U i (Fin.castSucc j) := by
  have hx := projFluctA1D_opt_and_contraction hρ₀ N (tr.lfLeft j) (tr.lfRight j)
    (tr.uLeft j) (tr.uRight j) cartesianBasisVec1 (U · j) i hdet
  have hy := projFluctA1D_opt_and_contraction hρ₀ N (tr.lfBottom i) (tr.lfTop i)
    (tr.uBottom i) (tr.uTop i) cartesianBasisVec2 (U i) j hdet
  exact ⟨hx.1, hx.2.1, hy.1, hy.2.1⟩

/-- High-order subcell spatial operator `\mathcal{L}_K^H` on element `K`. -/
noncomputable def gcdgSubcellSpatialOp (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : NodalField N) (i j : Fin (N + 1)) : ReducedGPRState :=
  { Y := -(K.lambdaX / gllRefWeights N i) • (consSubcellFluxYX C N tr U (Fin.succ i) j -
      consSubcellFluxYX C N tr U (Fin.castSucc i) j) - (K.lambdaY / gllRefWeights N j) •
      (consSubcellFluxYY C N tr U i (Fin.succ j) - consSubcellFluxYY C N tr U i (Fin.castSucc j))
    A := -(K.lambdaX / gllRefWeights N i) • (projSubcellFluctAPlusX C N tr U i j +
      projSubcellFluctAMinusX C N tr U i j) - (K.lambdaY / gllRefWeights N j) •
      (projSubcellFluctAPlusY C N tr U i j + projSubcellFluctAMinusY C N tr U i j)
    J := -(K.lambdaX / gllRefWeights N i) • (subcellFluctJPlusX C N tr U i j +
      subcellFluctJMinusX C N tr U i j) - (K.lambdaY / gllRefWeights N j) •
      (subcellFluctJPlusY C N tr U i j + subcellFluctJMinusY C N tr U i j) }

/-- Definitional equation for `gcdgSubcellSpatialOp`. -/
theorem gcdgSubcellSpatialOp_def (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : NodalField N) (i j : Fin (N + 1)) :
    gcdgSubcellSpatialOp C K N tr U i j =
      { Y := -(K.lambdaX / gllRefWeights N i) • (consSubcellFluxYX C N tr U (Fin.succ i) j -
          consSubcellFluxYX C N tr U (Fin.castSucc i) j) - (K.lambdaY / gllRefWeights N j) •
          (consSubcellFluxYY C N tr U i (Fin.succ j) -
            consSubcellFluxYY C N tr U i (Fin.castSucc j))
        A := -(K.lambdaX / gllRefWeights N i) • (projSubcellFluctAPlusX C N tr U i j +
          projSubcellFluctAMinusX C N tr U i j) - (K.lambdaY / gllRefWeights N j) •
          (projSubcellFluctAPlusY C N tr U i j + projSubcellFluctAMinusY C N tr U i j)
        J := -(K.lambdaX / gllRefWeights N i) • (subcellFluctJPlusX C N tr U i j +
          subcellFluctJMinusX C N tr U i j) - (K.lambdaY / gllRefWeights N j) •
          (subcellFluctJPlusY C N tr U i j + subcellFluctJMinusY C N tr U i j) } := rfl

/-- Complete semidiscrete right-hand side `\mathcal{L}_K^H U + S_U(U)`. -/
noncomputable def gcdgSubcellRHS (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : NodalField N) (i j : Fin (N + 1)) : ReducedGPRState :=
  gcdgSubcellSpatialOp C K N tr U i j + C.sourceU (U i j)

/-- Definitional equation for `gcdgSubcellRHS`. -/
theorem gcdgSubcellRHS_def (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : NodalField N) (i j : Fin (N + 1)) :
    gcdgSubcellRHS C K N tr U i j = gcdgSubcellSpatialOp C K N tr U i j + C.sourceU (U i j) := rfl

/-- High-order subcell nodal density residual `(\mathcal{D}_{\rho,K}^H U)_{ij}`. -/
noncomputable def gcdgHighDensityResidual (ρ₀ : ℝ) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : NodalField N) (i j : Fin (N + 1)) : ℝ :=
  -(K.lambdaX / gllRefWeights N i) * (consSubcellFluxRhoX ρ₀ N tr U (Fin.succ i) j -
      consSubcellFluxRhoX ρ₀ N tr U (Fin.castSucc i) j) - (K.lambdaY / gllRefWeights N j) *
      (consSubcellFluxRhoY ρ₀ N tr U i (Fin.succ j) -
        consSubcellFluxRhoY ρ₀ N tr U i (Fin.castSucc j))

/-- Definitional equation for `gcdgHighDensityResidual`. -/
theorem gcdgHighDensityResidual_def (ρ₀ : ℝ) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : NodalField N) (i j : Fin (N + 1)) :
    gcdgHighDensityResidual ρ₀ K N tr U i j =
      -(K.lambdaX / gllRefWeights N i) * (consSubcellFluxRhoX ρ₀ N tr U (Fin.succ i) j -
          consSubcellFluxRhoX ρ₀ N tr U (Fin.castSucc i) j) - (K.lambdaY / gllRefWeights N j) *
          (consSubcellFluxRhoY ρ₀ N tr U i (Fin.succ j) -
            consSubcellFluxRhoY ρ₀ N tr U i (Fin.castSucc j)) := rfl

/-- **Equivalence of the geometric-compatible distortion subcell form**: for `1 ≤ N`, `C.ρ₀ ≠ 0`,
and `(U i j).A.det ≠ 0`, the distortion block of `gcdgSubcellSpatialOp` and `gcdgSubcellRHS`
coincides nodewise with that of `gcdgSpatialOp` and `gcdgRHS`. -/
theorem lem_GC_DG_A_subcell_equivalence {C : GPRClosure} (K : CartesianElement2D) {N : ℕ}
    (hN : 1 ≤ N) (hρ₀ : C.ρ₀ ≠ 0) (tr : ElementFaceTraces N) (U : NodalField N)
    (i j : Fin (N + 1)) (hdet : (U i j).A.det ≠ 0) :
    (gcdgSubcellSpatialOp C K N tr U i j).A = (gcdgSpatialOp C K N tr U i j).A ∧
    (gcdgSubcellRHS C K N tr U i j).A = (gcdgRHS C K N tr U i j).A := by
  have hx := projFluctA1D_sum_eq_dg hN hρ₀ (tr.lfLeft j) (tr.lfRight j)
    (tr.uLeft j) (tr.uRight j) cartesianBasisVec1 (U · j) i hdet
  have hy := projFluctA1D_sum_eq_dg hN hρ₀ (tr.lfBottom i) (tr.lfTop i)
    (tr.uBottom i) (tr.uTop i) cartesianBasisVec2 (U i) j hdet
  have hsp : (gcdgSubcellSpatialOp C K N tr U i j).A = (gcdgSpatialOp C K N tr U i j).A := by
    rw [gcdgSubcellSpatialOp_def, projSubcellFluctAPlusX, projSubcellFluctAMinusX,
      projSubcellFluctAPlusY, projSubcellFluctAMinusY, hx, hy, gcdgSpatialOp_def]
    simp only [ReducedGPRState.neg_A, ReducedGPRState.add_A, ReducedGPRState.smul_A,
      ReducedGPRState.sum_A, gcVolumePairMinus_def]
    have hvolX := smul_two_sbpStiffness_eq K.lambdaX hN i
      (fun m ↦ gcFluctAMinus C.ρ₀ (U i j) (U m j) cartesianBasisVec1)
    have hvolY := smul_two_sbpStiffness_eq K.lambdaY hN j
      (fun m ↦ gcFluctAMinus C.ρ₀ (U i j) (U i m) cartesianBasisVec2)
    have hif : ∀ (p : Prop) [Decidable p] (x : ReducedGPRState),
        (if p then x else 0).A = if p then x.A else 0 := fun _ _ _ ↦ by split_ifs <;> rfl
    simp_rw [hif]; simp only [neg_smul, smul_add, hvolX, hvolY]; abel
  exact ⟨hsp, by rw [gcdgSubcellRHS_def, gcdgRHS_def, ReducedGPRState.add_A, ReducedGPRState.add_A,
    hsp]⟩

/-- Exact cofactor contraction `C.ρ₀ * w_{ij} : (\mathcal{L}_{K,A}^H U)_{ij} =
(\mathcal{D}_{\rho,K}^H U)_{ij}`. -/
theorem gcdgSubcellSpatialOp_A_contraction {C : GPRClosure} (hρ₀ : C.ρ₀ ≠ 0)
    (K : CartesianElement2D) (N : ℕ) (tr : ElementFaceTraces N) (U : NodalField N)
    (i j : Fin (N + 1)) (hdet : (U i j).A.det ≠ 0) :
    C.ρ₀ * frobeniusInner (U i j).A.cofactor (gcdgSubcellSpatialOp C K N tr U i j).A =
      gcdgHighDensityResidual C.ρ₀ K N tr U i j := by
  rcases projSubcellFluctA_contractions hρ₀ N tr U i j hdet with ⟨hMx, hPx, hMy, hPy⟩
  rw [gcdgSubcellSpatialOp_def, gcdgHighDensityResidual_def]; dsimp only
  rw [frobeniusInner_sub_right, frobeniusInner_smul_right, frobeniusInner_smul_right,
    frobeniusInner_add_right, frobeniusInner_add_right]
  linear_combination -(K.lambdaX / gllRefWeights N i) * (hPx + hMx) -
    (K.lambdaY / gllRefWeights N j) * (hPy + hMy)

/-- **Equivalence and companion law of the complete subcell form**: for `1 ≤ N` and `C.ρ₀ ≠ 0`,
`gcdgSubcellSpatialOp` and `gcdgSubcellRHS` agree identically with `gcdgSpatialOp` and `gcdgRHS`
whenever `(U i j).A.det ≠ 0`, and under an isochoric source induce the nodal subcell density law
`gcdgHighDensityResidual`. -/
theorem thm_GC_DG_subcell_equivalence {C : GPRClosure} (K : CartesianElement2D) {N : ℕ}
    (hN : 1 ≤ N) (hρ₀ : C.ρ₀ ≠ 0) :
    (∀ (tr : ElementFaceTraces N) (U : NodalField N) (i j : Fin (N + 1)), (U i j).A.det ≠ 0 →
      gcdgSubcellSpatialOp C K N tr U i j = gcdgSpatialOp C K N tr U i j ∧
      gcdgSubcellRHS C K N tr U i j = gcdgRHS C K N tr U i j) ∧
    (∀ (tr : ℝ → ElementFaceTraces N) (U : ℝ → NodalField N) {t : ℝ} (i j : Fin (N + 1)),
      IsIsochoricSource C.sourceA → (U t i j).A.det ≠ 0 →
      (∀ r s : Fin 3, HasDerivAt (fun τ ↦ (U τ i j).A r s)
        ((gcdgSubcellRHS C K N (tr t) (U t) i j).A r s) t) →
      HasDerivAt (fun τ ↦ recoveredDensity C.ρ₀ (U τ i j))
        (gcdgHighDensityResidual C.ρ₀ K N (tr t) (U t) i j) t ∧
      gcdgHighDensityResidual C.ρ₀ K N (tr t) (U t) i j =
        gcdgDensitySpatialOp C.ρ₀ K N (tr t) (U t) i j) := by
  refine ⟨fun tr U i j hdet ↦ ?_, fun tr U t i j hiso hdet hA_deriv ↦ ?_⟩
  · have hA := (lem_GC_DG_A_subcell_equivalence K hN hρ₀ tr U i j hdet).1
    have hJ := gcdgSpatialOp_J_eq_subcell C K hN tr U i j
    have hY : (gcdgSubcellSpatialOp C K N tr U i j).Y = (gcdgSpatialOp C K N tr U i j).Y := by
      have hY_rhs := gcdgRHS_Y_eq_subcell C K hN tr U i j
      rw [gcdgRHS_def, GPRClosure.sourceU_def, ReducedGPRState.add_Y, add_zero] at hY_rhs
      rw [gcdgSubcellSpatialOp_def, hY_rhs]
    have hsp : gcdgSubcellSpatialOp C K N tr U i j = gcdgSpatialOp C K N tr U i j := by
      ext r s
      · exact congrFun (congrArg ConsBlock.m hY) r
      · exact congrArg ConsBlock.totalEnergy hY
      · exact congrFun (congrFun hA r) s
      · rw [gcdgSubcellSpatialOp_def, ← hJ]
    exact ⟨hsp, by rw [gcdgSubcellRHS_def, gcdgRHS_def, hsp]⟩
  · have hcontr_rhs : C.ρ₀ * frobeniusInner (U t i j).A.cofactor
          (gcdgSubcellRHS C K N (tr t) (U t) i j).A =
        gcdgHighDensityResidual C.ρ₀ K N (tr t) (U t) i j := by
      rw [gcdgSubcellRHS_def, ReducedGPRState.add_A, GPRClosure.sourceU_A,
        frobeniusInner_add_right, hiso (U t i j), add_zero]
      exact gcdgSubcellSpatialOp_A_contraction hρ₀ K N (tr t) (U t) i j hdet
    have hmul := (hasDerivAt_det hA_deriv).const_mul C.ρ₀
    rw [hcontr_rhs] at hmul
    exact ⟨hmul, (gcdgDensitySpatialOp_eq_subcell C.ρ₀ K hN (tr t) (U t) i j).symm⟩

/-- Constant-state vanishing of `gcdgSubcellSpatialOp`. -/
theorem gcdgSubcellSpatialOp_const {C : GPRClosure} (K : CartesianElement2D) {N : ℕ}
    (hN : 1 ≤ N) (hρ₀ : C.ρ₀ ≠ 0) (tr : ElementFaceTraces N) (U : NodalField N)
    (U₀ : ReducedGPRState) (hdet : U₀.A.det ≠ 0) (hU : ∀ p q, U p q = U₀)
    (hL : ∀ q, tr.uLeft q = U₀) (hR : ∀ q, tr.uRight q = U₀) (hB : ∀ p, tr.uBottom p = U₀)
    (hT : ∀ p, tr.uTop p = U₀) (i j : Fin (N + 1)) : gcdgSubcellSpatialOp C K N tr U i j = 0 := by
  rw [((thm_GC_DG_subcell_equivalence K hN hρ₀).1 tr U i j (by rw [hU i j]; exact hdet)).1,
    gcdgSpatialOp_const_state C K N tr U U₀ hU hL hR hB hT i j]

/-- Constant-state preservation of `gcdgSubcellRHS` when `C.sourceU U₀ = 0`. -/
theorem gcdgSubcellRHS_const {C : GPRClosure} (K : CartesianElement2D) {N : ℕ}
    (hN : 1 ≤ N) (hρ₀ : C.ρ₀ ≠ 0) (tr : ElementFaceTraces N) (U : NodalField N)
    (U₀ : ReducedGPRState) (hdet : U₀.A.det ≠ 0) (hU : ∀ p q, U p q = U₀)
    (hL : ∀ q, tr.uLeft q = U₀) (hR : ∀ q, tr.uRight q = U₀) (hB : ∀ p, tr.uBottom p = U₀)
    (hT : ∀ p, tr.uTop p = U₀) (hsrc : C.sourceU U₀ = 0) (i j : Fin (N + 1)) :
    gcdgSubcellRHS C K N tr U i j = 0 := by
  rw [gcdgSubcellRHS_def, gcdgSubcellSpatialOp_const K hN hρ₀ tr U U₀ hdet hU hL hR hB hT i j,
    hU i j, hsrc, add_zero]

end ProjectedDistortionSubcell

/-! ### 4. Low-Order Subcell `GC-FV` Scheme -/

section LowOrderSubcellGCFV

/-- General 1D low-order subcell interface flux on `Fin (N + 2)`. -/
noncomputable def lowFlux1D {E : Type*} (F : ℝ → ReducedGPRState → ReducedGPRState → E) (N : ℕ)
    (lfL lfR : ℝ) (lfSub : Fin N → ℝ) (uL uR : ReducedGPRState) (u : Fin (N + 1) → ReducedGPRState)
    (r : Fin (N + 2)) : E :=
  if h0 : r = 0 then F lfL uL (u 0)
  else if hlast : r = Fin.last (N + 1) then F lfR (u (Fin.last N)) uR
  else
    have hrPos : 0 < r.1 := Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext h)
    have hrN : r.1 < N + 1 := lt_of_le_of_ne (Nat.le_of_lt_succ r.2) fun h ↦ hlast (Fin.ext h)
    F (lfSub ⟨r.1 - 1, by omega⟩) (u ⟨r.1 - 1, by omega⟩) (u ⟨r.1, hrN⟩)

/-- Definitional equation for `lowFlux1D`. -/
theorem lowFlux1D_def {E : Type*} (F : ℝ → ReducedGPRState → ReducedGPRState → E) (N : ℕ)
    (lfL lfR : ℝ) (lfSub : Fin N → ℝ) (uL uR : ReducedGPRState) (u : Fin (N + 1) → ReducedGPRState)
    (r : Fin (N + 2)) :
    lowFlux1D F N lfL lfR lfSub uL uR u r =
      if h0 : r = 0 then F lfL uL (u 0)
      else if hlast : r = Fin.last (N + 1) then F lfR (u (Fin.last N)) uR
      else
        have hrPos : 0 < r.1 := Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext h)
        have hrN : r.1 < N + 1 := lt_of_le_of_ne (Nat.le_of_lt_succ r.2) fun h ↦ hlast (Fin.ext h)
        F (lfSub ⟨r.1 - 1, by omega⟩) (u ⟨r.1 - 1, by omega⟩) (u ⟨r.1, hrN⟩) := rfl

/-- General 1D low-order right-interface (`k + 1/2`) state fluctuation. -/
noncomputable def lowFluctStateMinus1D (C : GPRClosure) (N : ℕ) (lfR : ℝ) (lfSub : Fin N → ℝ)
    (uR : ReducedGPRState) (n : Vec3) (u : Fin (N + 1) → ReducedGPRState) (k : Fin (N + 1)) :
    ReducedGPRState :=
  if hk : k = Fin.last N then gcfvFluctMinus C lfR (u (Fin.last N)) uR n
  else
    have hkN : k.1 < N := lt_of_le_of_ne (Nat.le_of_lt_succ k.2) fun h ↦ hk (Fin.ext h)
    gcfvFluctMinus C (lfSub ⟨k.1, hkN⟩) (u k) (u ⟨k.1 + 1, by omega⟩) n

/-- Definitional equation for `lowFluctStateMinus1D`. -/
theorem lowFluctStateMinus1D_def (C : GPRClosure) (N : ℕ) (lfR : ℝ) (lfSub : Fin N → ℝ)
    (uR : ReducedGPRState) (n : Vec3) (u : Fin (N + 1) → ReducedGPRState) (k : Fin (N + 1)) :
    lowFluctStateMinus1D C N lfR lfSub uR n u k =
      if hk : k = Fin.last N then gcfvFluctMinus C lfR (u (Fin.last N)) uR n
      else
        have hkN : k.1 < N := lt_of_le_of_ne (Nat.le_of_lt_succ k.2) fun h ↦ hk (Fin.ext h)
        gcfvFluctMinus C (lfSub ⟨k.1, hkN⟩) (u k) (u ⟨k.1 + 1, by omega⟩) n := rfl

/-- General 1D low-order left-interface (`k - 1/2`) state fluctuation. -/
noncomputable def lowFluctStatePlus1D (C : GPRClosure) (N : ℕ) (lfL : ℝ) (lfSub : Fin N → ℝ)
    (uL : ReducedGPRState) (n : Vec3) (u : Fin (N + 1) → ReducedGPRState) (k : Fin (N + 1)) :
    ReducedGPRState :=
  if hk : k = 0 then gcfvFluctMinus C lfL (u 0) uL (-n)
  else
    have hkPos : 0 < k.1 := Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h)
    gcfvFluctPlus C (lfSub ⟨k.1 - 1, by omega⟩) (u ⟨k.1 - 1, by omega⟩) (u k) n

/-- Definitional equation for `lowFluctStatePlus1D`. -/
theorem lowFluctStatePlus1D_def (C : GPRClosure) (N : ℕ) (lfL : ℝ) (lfSub : Fin N → ℝ)
    (uL : ReducedGPRState) (n : Vec3) (u : Fin (N + 1) → ReducedGPRState) (k : Fin (N + 1)) :
    lowFluctStatePlus1D C N lfL lfSub uL n u k =
      if hk : k = 0 then gcfvFluctMinus C lfL (u 0) uL (-n)
      else
        have hkPos : 0 < k.1 := Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h)
        gcfvFluctPlus C (lfSub ⟨k.1 - 1, by omega⟩) (u ⟨k.1 - 1, by omega⟩) (u k) n := rfl

private theorem lowFlux1D_castSucc_ne {E : Type*} (F : ℝ → ReducedGPRState → ReducedGPRState → E)
    {N : ℕ} (lfL lfR : ℝ) (lfSub : Fin N → ℝ) (uL uR : ReducedGPRState)
    (u : Fin (N + 1) → ReducedGPRState) {k : Fin (N + 1)} (hk0 : k ≠ 0) :
    lowFlux1D F N lfL lfR lfSub uL uR u (Fin.castSucc k) =
      have hkPos : 0 < k.1 := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
      F (lfSub ⟨k.1 - 1, by omega⟩) (u ⟨k.1 - 1, by omega⟩) (u k) := by
  have hkPos : 0 < k.1 := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
  have hc0 : (Fin.castSucc k : Fin (N + 2)) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  have hcN : (Fin.castSucc k : Fin (N + 2)) ≠ Fin.last (N + 1) := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  simp only [lowFlux1D, hc0, hcN, ↓reduceDIte, Fin.val_castSucc]

private theorem lowFlux1D_succ_ne {E : Type*} (F : ℝ → ReducedGPRState → ReducedGPRState → E)
    {N : ℕ} (lfL lfR : ℝ) (lfSub : Fin N → ℝ) (uL uR : ReducedGPRState)
    (u : Fin (N + 1) → ReducedGPRState) {k : Fin (N + 1)} (hkN : k ≠ Fin.last N) :
    lowFlux1D F N lfL lfR lfSub uL uR u (Fin.succ k) =
      have hkLt : k.1 < N := lt_of_le_of_ne (Nat.le_of_lt_succ k.2) fun h ↦ hkN (Fin.ext h)
      F (lfSub ⟨k.1, hkLt⟩) (u k) (u ⟨k.1 + 1, by omega⟩) := by
  have hkLt : k.1 < N := lt_of_le_of_ne (Nat.le_of_lt_succ k.2) fun h ↦ hkN (Fin.ext h)
  have hsN : (Fin.succ k : Fin (N + 2)) ≠ Fin.last (N + 1) := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  simp only [lowFlux1D, Fin.succ_ne_zero k, hsN, ↓reduceDIte, Fin.val_succ, Nat.add_sub_cancel]

private theorem lowFlux1D_succ_last {E : Type*} (F : ℝ → ReducedGPRState → ReducedGPRState → E)
    (N : ℕ) (lfL lfR : ℝ) (lfSub : Fin N → ℝ) (uL uR : ReducedGPRState)
    (u : Fin (N + 1) → ReducedGPRState) :
    lowFlux1D F N lfL lfR lfSub uL uR u (Fin.succ (Fin.last N)) = F lfR (u (Fin.last N)) uR := by
  have hs : (Fin.succ (Fin.last N) : Fin (N + 2)) = Fin.last (N + 1) := by ext; simp
  have hne : (Fin.last (N + 1) : Fin (N + 2)) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  simp only [lowFlux1D, hs, hne, ↓reduceDIte]

private theorem lowFluctState1D_Y_sum (C : GPRClosure) {N : ℕ} (lfL lfR : ℝ) (lfSub : Fin N → ℝ)
    (uL uR : ReducedGPRState) (n : Vec3) (u : Fin (N + 1) → ReducedGPRState) (k : Fin (N + 1)) :
    (lowFluctStatePlus1D C N lfL lfSub uL n u k).Y +
        (lowFluctStateMinus1D C N lfR lfSub uR n u k).Y =
      lowFlux1D (fun lf a b ↦ gcfvYFlux C lf a b n) N lfL lfR lfSub uL uR u (Fin.succ k) -
        lowFlux1D (fun lf a b ↦ gcfvYFlux C lf a b n) N lfL lfR lfSub uL uR u (Fin.castSucc k) := by
  have hP : (lowFluctStatePlus1D C N lfL lfSub uL n u k).Y = C.physFluxY (u k) n -
      lowFlux1D (fun lf a b ↦ gcfvYFlux C lf a b n) N lfL lfR lfSub uL uR u (Fin.castSucc k) := by
    by_cases hk0 : k = 0
    · subst hk0; simp only [lowFluctStatePlus1D, lowFlux1D, Fin.castSucc_zero, ↓reduceDIte]
      rw [gcfvFluctMinus_Y_eq, gcfvYFlux_neg_normal_eq, GPRClosure.physFluxY_neg_normal]; abel
    · rw [lowFlux1D_castSucc_ne _ lfL lfR lfSub uL uR u hk0]
      simp only [lowFluctStatePlus1D, hk0, ↓reduceDIte]; exact gcfvFluctPlus_Y_eq C _ _ _ n
  have hM : (lowFluctStateMinus1D C N lfR lfSub uR n u k).Y =
      lowFlux1D (fun lf a b ↦ gcfvYFlux C lf a b n) N lfL lfR lfSub uL uR u (Fin.succ k) -
        C.physFluxY (u k) n := by
    by_cases hkN : k = Fin.last N
    · subst hkN; rw [lowFlux1D_succ_last]; simp only [lowFluctStateMinus1D, ↓reduceDIte]
      exact gcfvFluctMinus_Y_eq C _ _ _ n
    · rw [lowFlux1D_succ_ne _ lfL lfR lfSub uL uR u hkN]
      simp only [lowFluctStateMinus1D, hkN, ↓reduceDIte]; exact gcfvFluctMinus_Y_eq C _ _ _ n
  rw [hP, hM]; abel

private theorem lowFluctState1D_A_contractions (C : GPRClosure) {N : ℕ} (lfL lfR : ℝ)
    (lfSub : Fin N → ℝ) (uL uR : ReducedGPRState) (n : Vec3) (u : Fin (N + 1) → ReducedGPRState)
    (k : Fin (N + 1)) (hk : (u k).A.det ≠ 0) :
    C.ρ₀ * frobeniusInner (u k).A.cofactor (lowFluctStateMinus1D C N lfR lfSub uR n u k).A =
        lowFlux1D (fun lf a b ↦ gcfvDensityFlux C.ρ₀ lf a b n) N lfL lfR lfSub uL uR u (Fin.succ k)
          - physMassFlux C.ρ₀ (u k) n ∧
      C.ρ₀ * frobeniusInner (u k).A.cofactor (lowFluctStatePlus1D C N lfL lfSub uL n u k).A =
        physMassFlux C.ρ₀ (u k) n - lowFlux1D (fun lf a b ↦ gcfvDensityFlux C.ρ₀ lf a b n) N lfL lfR
          lfSub uL uR u (Fin.castSucc k) := by
  constructor
  · by_cases hkN : k = Fin.last N
    · subst hkN; rw [lowFlux1D_succ_last]; simp only [lowFluctStateMinus1D, ↓reduceDIte]
      exact gcdg_face_density_contraction C lfR uR hk n
    · rw [lowFlux1D_succ_ne _ lfL lfR lfSub uL uR u hkN]
      simp only [lowFluctStateMinus1D, hkN, ↓reduceDIte]
      exact gcdg_face_density_contraction C _ _ hk n
  · by_cases hk0 : k = 0
    · subst hk0; simp only [lowFluctStatePlus1D, lowFlux1D, Fin.castSucc_zero, ↓reduceDIte]
      rw [gcdg_face_density_contraction C lfL uL hk (-n), gcfvDensityFlux_neg_normal_eq,
        physMassFlux_neg_normal]; ring
    · have hkPos : 0 < k.1 := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
      rw [lowFlux1D_castSucc_ne _ lfL lfR lfSub uL uR u hk0]
      simp only [lowFluctStatePlus1D, hk0, ↓reduceDIte]
      rw [← (lem_app_GC_exchange_orientation C _ (u ⟨k.1 - 1, by omega⟩) (u k) n).2,
        gcdg_face_density_contraction C _ _ hk (-n), gcfvDensityFlux_neg_normal_eq,
        physMassFlux_neg_normal]; ring

/-- Low-order `x`-direction subcell `Y`-flux. -/
noncomputable def lowSubcellFluxYX (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX : SubLFX N) (U : NodalField N) (r : Fin (N + 2)) (j : Fin (N + 1)) : ConsBlock :=
  lowFlux1D (fun lf a b ↦ gcfvYFlux C lf a b cartesianBasisVec1) N (tr.lfLeft j) (tr.lfRight j)
    (lfSubX · j) (tr.uLeft j) (tr.uRight j) (U · j) r

/-- Definitional equation for `lowSubcellFluxYX`. -/
theorem lowSubcellFluxYX_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX : SubLFX N) (U : NodalField N) (r : Fin (N + 2)) (j : Fin (N + 1)) :
    lowSubcellFluxYX C N tr lfSubX U r j =
      lowFlux1D (fun lf a b ↦ gcfvYFlux C lf a b cartesianBasisVec1) N (tr.lfLeft j) (tr.lfRight j)
        (lfSubX · j) (tr.uLeft j) (tr.uRight j) (U · j) r := rfl

/-- Low-order `y`-direction subcell `Y`-flux. -/
noncomputable def lowSubcellFluxYY (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY : SubLFY N) (U : NodalField N) (i : Fin (N + 1)) (r : Fin (N + 2)) : ConsBlock :=
  lowFlux1D (fun lf a b ↦ gcfvYFlux C lf a b cartesianBasisVec2) N (tr.lfBottom i) (tr.lfTop i)
    (lfSubY i) (tr.uBottom i) (tr.uTop i) (U i) r

/-- Definitional equation for `lowSubcellFluxYY`. -/
theorem lowSubcellFluxYY_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY : SubLFY N) (U : NodalField N) (i : Fin (N + 1)) (r : Fin (N + 2)) :
    lowSubcellFluxYY C N tr lfSubY U i r =
      lowFlux1D (fun lf a b ↦ gcfvYFlux C lf a b cartesianBasisVec2) N (tr.lfBottom i) (tr.lfTop i)
        (lfSubY i) (tr.uBottom i) (tr.uTop i) (U i) r := rfl

/-- Low-order `x`-direction subcell density flux. -/
noncomputable def lowSubcellFluxRhoX (ρ₀ : ℝ) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX : SubLFX N) (U : NodalField N) (r : Fin (N + 2)) (j : Fin (N + 1)) : ℝ :=
  lowFlux1D (fun lf a b ↦ gcfvDensityFlux ρ₀ lf a b cartesianBasisVec1) N (tr.lfLeft j)
    (tr.lfRight j) (lfSubX · j) (tr.uLeft j) (tr.uRight j) (U · j) r

/-- Definitional equation for `lowSubcellFluxRhoX`. -/
theorem lowSubcellFluxRhoX_def (ρ₀ : ℝ) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX : SubLFX N) (U : NodalField N) (r : Fin (N + 2)) (j : Fin (N + 1)) :
    lowSubcellFluxRhoX ρ₀ N tr lfSubX U r j =
      lowFlux1D (fun lf a b ↦ gcfvDensityFlux ρ₀ lf a b cartesianBasisVec1) N (tr.lfLeft j)
        (tr.lfRight j) (lfSubX · j) (tr.uLeft j) (tr.uRight j) (U · j) r := rfl

/-- Low-order `y`-direction subcell density flux. -/
noncomputable def lowSubcellFluxRhoY (ρ₀ : ℝ) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY : SubLFY N) (U : NodalField N) (i : Fin (N + 1)) (r : Fin (N + 2)) : ℝ :=
  lowFlux1D (fun lf a b ↦ gcfvDensityFlux ρ₀ lf a b cartesianBasisVec2) N (tr.lfBottom i)
    (tr.lfTop i) (lfSubY i) (tr.uBottom i) (tr.uTop i) (U i) r

/-- Definitional equation for `lowSubcellFluxRhoY`. -/
theorem lowSubcellFluxRhoY_def (ρ₀ : ℝ) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY : SubLFY N) (U : NodalField N) (i : Fin (N + 1)) (r : Fin (N + 2)) :
    lowSubcellFluxRhoY ρ₀ N tr lfSubY U i r =
      lowFlux1D (fun lf a b ↦ gcfvDensityFlux ρ₀ lf a b cartesianBasisVec2) N (tr.lfBottom i)
        (tr.lfTop i) (lfSubY i) (tr.uBottom i) (tr.uTop i) (U i) r := rfl

/-- Low-order `x`-direction right-interface (`i + 1/2`) distortion fluctuation. -/
noncomputable def lowSubcellFluctAMinusX (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX : SubLFX N) (U : NodalField N) (i j : Fin (N + 1)) : Mat3 :=
  (lowFluctStateMinus1D C N (tr.lfRight j) (lfSubX · j) (tr.uRight j)
    cartesianBasisVec1 (U · j) i).A

/-- Definitional equation for `lowSubcellFluctAMinusX`. -/
theorem lowSubcellFluctAMinusX_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX : SubLFX N) (U : NodalField N) (i j : Fin (N + 1)) :
    lowSubcellFluctAMinusX C N tr lfSubX U i j =
      (lowFluctStateMinus1D C N (tr.lfRight j) (lfSubX · j) (tr.uRight j)
        cartesianBasisVec1 (U · j) i).A := rfl

/-- Low-order `x`-direction left-interface (`i - 1/2`) distortion fluctuation. -/
noncomputable def lowSubcellFluctAPlusX (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX : SubLFX N) (U : NodalField N) (i j : Fin (N + 1)) : Mat3 :=
  (lowFluctStatePlus1D C N (tr.lfLeft j) (lfSubX · j) (tr.uLeft j) cartesianBasisVec1 (U · j) i).A

/-- Definitional equation for `lowSubcellFluctAPlusX`. -/
theorem lowSubcellFluctAPlusX_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX : SubLFX N) (U : NodalField N) (i j : Fin (N + 1)) :
    lowSubcellFluctAPlusX C N tr lfSubX U i j =
      (lowFluctStatePlus1D C N (tr.lfLeft j) (lfSubX · j) (tr.uLeft j)
        cartesianBasisVec1 (U · j) i).A := rfl

/-- Low-order `y`-direction top-interface (`j + 1/2`) distortion fluctuation. -/
noncomputable def lowSubcellFluctAMinusY (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY : SubLFY N) (U : NodalField N) (i j : Fin (N + 1)) : Mat3 :=
  (lowFluctStateMinus1D C N (tr.lfTop i) (lfSubY i) (tr.uTop i) cartesianBasisVec2 (U i) j).A

/-- Definitional equation for `lowSubcellFluctAMinusY`. -/
theorem lowSubcellFluctAMinusY_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY : SubLFY N) (U : NodalField N) (i j : Fin (N + 1)) :
    lowSubcellFluctAMinusY C N tr lfSubY U i j =
      (lowFluctStateMinus1D C N (tr.lfTop i) (lfSubY i) (tr.uTop i)
        cartesianBasisVec2 (U i) j).A := rfl

/-- Low-order `y`-direction bottom-interface (`j - 1/2`) distortion fluctuation. -/
noncomputable def lowSubcellFluctAPlusY (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY : SubLFY N) (U : NodalField N) (i j : Fin (N + 1)) : Mat3 :=
  (lowFluctStatePlus1D C N (tr.lfBottom i) (lfSubY i) (tr.uBottom i) cartesianBasisVec2 (U i) j).A

/-- Definitional equation for `lowSubcellFluctAPlusY`. -/
theorem lowSubcellFluctAPlusY_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY : SubLFY N) (U : NodalField N) (i j : Fin (N + 1)) :
    lowSubcellFluctAPlusY C N tr lfSubY U i j =
      (lowFluctStatePlus1D C N (tr.lfBottom i) (lfSubY i) (tr.uBottom i)
        cartesianBasisVec2 (U i) j).A := rfl

/-- Low-order `x`-direction right-interface (`i + 1/2`) thermal-impulse fluctuation. -/
noncomputable def lowSubcellFluctJMinusX (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX : SubLFX N) (U : NodalField N) (i j : Fin (N + 1)) : Vec3 :=
  (lowFluctStateMinus1D C N (tr.lfRight j) (lfSubX · j) (tr.uRight j)
    cartesianBasisVec1 (U · j) i).J

/-- Definitional equation for `lowSubcellFluctJMinusX`. -/
theorem lowSubcellFluctJMinusX_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX : SubLFX N) (U : NodalField N) (i j : Fin (N + 1)) :
    lowSubcellFluctJMinusX C N tr lfSubX U i j =
      (lowFluctStateMinus1D C N (tr.lfRight j) (lfSubX · j) (tr.uRight j)
        cartesianBasisVec1 (U · j) i).J := rfl

/-- Low-order `x`-direction left-interface (`i - 1/2`) thermal-impulse fluctuation. -/
noncomputable def lowSubcellFluctJPlusX (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX : SubLFX N) (U : NodalField N) (i j : Fin (N + 1)) : Vec3 :=
  (lowFluctStatePlus1D C N (tr.lfLeft j) (lfSubX · j) (tr.uLeft j) cartesianBasisVec1 (U · j) i).J

/-- Definitional equation for `lowSubcellFluctJPlusX`. -/
theorem lowSubcellFluctJPlusX_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX : SubLFX N) (U : NodalField N) (i j : Fin (N + 1)) :
    lowSubcellFluctJPlusX C N tr lfSubX U i j =
      (lowFluctStatePlus1D C N (tr.lfLeft j) (lfSubX · j) (tr.uLeft j)
        cartesianBasisVec1 (U · j) i).J := rfl

/-- Low-order `y`-direction top-interface (`j + 1/2`) thermal-impulse fluctuation. -/
noncomputable def lowSubcellFluctJMinusY (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY : SubLFY N) (U : NodalField N) (i j : Fin (N + 1)) : Vec3 :=
  (lowFluctStateMinus1D C N (tr.lfTop i) (lfSubY i) (tr.uTop i) cartesianBasisVec2 (U i) j).J

/-- Definitional equation for `lowSubcellFluctJMinusY`. -/
theorem lowSubcellFluctJMinusY_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY : SubLFY N) (U : NodalField N) (i j : Fin (N + 1)) :
    lowSubcellFluctJMinusY C N tr lfSubY U i j =
      (lowFluctStateMinus1D C N (tr.lfTop i) (lfSubY i) (tr.uTop i)
        cartesianBasisVec2 (U i) j).J := rfl

/-- Low-order `y`-direction bottom-interface (`j - 1/2`) thermal-impulse fluctuation. -/
noncomputable def lowSubcellFluctJPlusY (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY : SubLFY N) (U : NodalField N) (i j : Fin (N + 1)) : Vec3 :=
  (lowFluctStatePlus1D C N (tr.lfBottom i) (lfSubY i) (tr.uBottom i) cartesianBasisVec2 (U i) j).J

/-- Definitional equation for `lowSubcellFluctJPlusY`. -/
theorem lowSubcellFluctJPlusY_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY : SubLFY N) (U : NodalField N) (i j : Fin (N + 1)) :
    lowSubcellFluctJPlusY C N tr lfSubY U i j =
      (lowFluctStatePlus1D C N (tr.lfBottom i) (lfSubY i) (tr.uBottom i)
        cartesianBasisVec2 (U i) j).J := rfl

/-- Boundary agreement between low-order and high-order conservative and density subcell fluxes at
all four element faces (`0` and `Fin.last (N + 1)`). -/
theorem low_high_boundary_flux_eq (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX : SubLFX N) (lfSubY : SubLFY N) (U : NodalField N) (i j : Fin (N + 1)) :
    let e1 := cartesianBasisVec1; let e2 := cartesianBasisVec2
    (lowSubcellFluxYX C N tr lfSubX U 0 j = gcfvYFlux C (tr.lfLeft j) (tr.uLeft j) (U 0 j) e1 ∧
      consSubcellFluxYX C N tr U 0 j = gcfvYFlux C (tr.lfLeft j) (tr.uLeft j) (U 0 j) e1) ∧
    (lowSubcellFluxYX C N tr lfSubX U (Fin.last (N + 1)) j =
        gcfvYFlux C (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j) e1 ∧
      consSubcellFluxYX C N tr U (Fin.last (N + 1)) j =
        gcfvYFlux C (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j) e1) ∧
    (lowSubcellFluxYY C N tr lfSubY U i 0 =
        gcfvYFlux C (tr.lfBottom i) (tr.uBottom i) (U i 0) e2 ∧
      consSubcellFluxYY C N tr U i 0 = gcfvYFlux C (tr.lfBottom i) (tr.uBottom i) (U i 0) e2) ∧
    (lowSubcellFluxYY C N tr lfSubY U i (Fin.last (N + 1)) =
        gcfvYFlux C (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) e2 ∧
      consSubcellFluxYY C N tr U i (Fin.last (N + 1)) =
        gcfvYFlux C (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) e2) ∧
    (lowSubcellFluxRhoX C.ρ₀ N tr lfSubX U 0 j =
        gcfvDensityFlux C.ρ₀ (tr.lfLeft j) (tr.uLeft j) (U 0 j) e1 ∧
      consSubcellFluxRhoX C.ρ₀ N tr U 0 j =
        gcfvDensityFlux C.ρ₀ (tr.lfLeft j) (tr.uLeft j) (U 0 j) e1) ∧
    (lowSubcellFluxRhoX C.ρ₀ N tr lfSubX U (Fin.last (N + 1)) j =
        gcfvDensityFlux C.ρ₀ (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j) e1 ∧
      consSubcellFluxRhoX C.ρ₀ N tr U (Fin.last (N + 1)) j =
        gcfvDensityFlux C.ρ₀ (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j) e1) ∧
    (lowSubcellFluxRhoY C.ρ₀ N tr lfSubY U i 0 =
        gcfvDensityFlux C.ρ₀ (tr.lfBottom i) (tr.uBottom i) (U i 0) e2 ∧
      consSubcellFluxRhoY C.ρ₀ N tr U i 0 =
        gcfvDensityFlux C.ρ₀ (tr.lfBottom i) (tr.uBottom i) (U i 0) e2) ∧
    (lowSubcellFluxRhoY C.ρ₀ N tr lfSubY U i (Fin.last (N + 1)) =
        gcfvDensityFlux C.ρ₀ (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) e2 ∧
      consSubcellFluxRhoY C.ρ₀ N tr U i (Fin.last (N + 1)) =
        gcfvDensityFlux C.ρ₀ (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) e2) := by
  have hne : (Fin.last (N + 1) : Fin (N + 2)) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  simp [lowSubcellFluxYX_def, lowSubcellFluxYY_def, lowSubcellFluxRhoX_def, lowSubcellFluxRhoY_def,
    lowFlux1D, consSubcellFluxYX_def, consSubcellFluxYY_def, consSubcellFluxRhoX_def,
    consSubcellFluxRhoY_def, hne]

/-- Exact one-sided density contractions of the 2D low-order subcell distortion fluctuations. -/
theorem lowSubcellFluctA_contractions (C : GPRClosure) {N : ℕ} (tr : ElementFaceTraces N)
    (lfSubX : SubLFX N) (lfSubY : SubLFY N) (U : NodalField N) (i j : Fin (N + 1))
    (hdet : (U i j).A.det ≠ 0) :
    C.ρ₀ * frobeniusInner (U i j).A.cofactor (lowSubcellFluctAMinusX C N tr lfSubX U i j) =
        lowSubcellFluxRhoX C.ρ₀ N tr lfSubX U (Fin.succ i) j -
          physMassFlux C.ρ₀ (U i j) cartesianBasisVec1 ∧
      C.ρ₀ * frobeniusInner (U i j).A.cofactor (lowSubcellFluctAPlusX C N tr lfSubX U i j) =
        physMassFlux C.ρ₀ (U i j) cartesianBasisVec1 -
          lowSubcellFluxRhoX C.ρ₀ N tr lfSubX U (Fin.castSucc i) j ∧
      C.ρ₀ * frobeniusInner (U i j).A.cofactor (lowSubcellFluctAMinusY C N tr lfSubY U i j) =
        lowSubcellFluxRhoY C.ρ₀ N tr lfSubY U i (Fin.succ j) -
          physMassFlux C.ρ₀ (U i j) cartesianBasisVec2 ∧
      C.ρ₀ * frobeniusInner (U i j).A.cofactor (lowSubcellFluctAPlusY C N tr lfSubY U i j) =
        physMassFlux C.ρ₀ (U i j) cartesianBasisVec2 -
          lowSubcellFluxRhoY C.ρ₀ N tr lfSubY U i (Fin.castSucc j) :=
  let hx := lowFluctState1D_A_contractions C (tr.lfLeft j) (tr.lfRight j)
    (lfSubX · j) (tr.uLeft j) (tr.uRight j) cartesianBasisVec1 (U · j) i hdet
  let hy := lowFluctState1D_A_contractions C (tr.lfBottom i) (tr.lfTop i)
    (lfSubY i) (tr.uBottom i) (tr.uTop i) cartesianBasisVec2 (U i) j hdet
  ⟨hx.1, hx.2, hy.1, hy.2⟩

/-- Low-order subcell `GC-FV` spatial operator `\mathcal{L}_K^L` on element `K`. -/
noncomputable def gcfvLowSubcellSpatialOp (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (lfSubX : SubLFX N) (lfSubY : SubLFY N) (U : NodalField N)
    (i j : Fin (N + 1)) : ReducedGPRState :=
  { Y := -(K.lambdaX / gllRefWeights N i) • (lowSubcellFluxYX C N tr lfSubX U (Fin.succ i) j -
      lowSubcellFluxYX C N tr lfSubX U (Fin.castSucc i) j) - (K.lambdaY / gllRefWeights N j) •
      (lowSubcellFluxYY C N tr lfSubY U i (Fin.succ j) -
        lowSubcellFluxYY C N tr lfSubY U i (Fin.castSucc j))
    A := -(K.lambdaX / gllRefWeights N i) • (lowSubcellFluctAPlusX C N tr lfSubX U i j +
      lowSubcellFluctAMinusX C N tr lfSubX U i j) - (K.lambdaY / gllRefWeights N j) •
      (lowSubcellFluctAPlusY C N tr lfSubY U i j + lowSubcellFluctAMinusY C N tr lfSubY U i j)
    J := -(K.lambdaX / gllRefWeights N i) • (lowSubcellFluctJPlusX C N tr lfSubX U i j +
      lowSubcellFluctJMinusX C N tr lfSubX U i j) - (K.lambdaY / gllRefWeights N j) •
      (lowSubcellFluctJPlusY C N tr lfSubY U i j + lowSubcellFluctJMinusY C N tr lfSubY U i j) }

/-- Definitional equation for `gcfvLowSubcellSpatialOp`. -/
theorem gcfvLowSubcellSpatialOp_def (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (lfSubX : SubLFX N) (lfSubY : SubLFY N) (U : NodalField N)
    (i j : Fin (N + 1)) :
    gcfvLowSubcellSpatialOp C K N tr lfSubX lfSubY U i j =
      { Y := -(K.lambdaX / gllRefWeights N i) • (lowSubcellFluxYX C N tr lfSubX U (Fin.succ i) j -
          lowSubcellFluxYX C N tr lfSubX U (Fin.castSucc i) j) - (K.lambdaY / gllRefWeights N j) •
          (lowSubcellFluxYY C N tr lfSubY U i (Fin.succ j) -
            lowSubcellFluxYY C N tr lfSubY U i (Fin.castSucc j))
        A := -(K.lambdaX / gllRefWeights N i) • (lowSubcellFluctAPlusX C N tr lfSubX U i j +
          lowSubcellFluctAMinusX C N tr lfSubX U i j) - (K.lambdaY / gllRefWeights N j) •
          (lowSubcellFluctAPlusY C N tr lfSubY U i j + lowSubcellFluctAMinusY C N tr lfSubY U i j)
        J := -(K.lambdaX / gllRefWeights N i) • (lowSubcellFluctJPlusX C N tr lfSubX U i j +
          lowSubcellFluctJMinusX C N tr lfSubX U i j) - (K.lambdaY / gllRefWeights N j) •
          (lowSubcellFluctJPlusY C N tr lfSubY U i j +
            lowSubcellFluctJMinusY C N tr lfSubY U i j) } := rfl

/-- Complete semidiscrete right-hand side `\mathcal{L}_K^L U + S_U(U)`. -/
noncomputable def gcfvLowSubcellRHS (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (lfSubX : SubLFX N) (lfSubY : SubLFY N) (U : NodalField N)
    (i j : Fin (N + 1)) : ReducedGPRState :=
  gcfvLowSubcellSpatialOp C K N tr lfSubX lfSubY U i j + C.sourceU (U i j)

/-- Definitional equation for `gcfvLowSubcellRHS`. -/
theorem gcfvLowSubcellRHS_def (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (lfSubX : SubLFX N) (lfSubY : SubLFY N) (U : NodalField N)
    (i j : Fin (N + 1)) :
    gcfvLowSubcellRHS C K N tr lfSubX lfSubY U i j =
      gcfvLowSubcellSpatialOp C K N tr lfSubX lfSubY U i j + C.sourceU (U i j) := rfl

/-- Low-order subcell nodal density residual `(\mathcal{D}_{\rho,K}^L U)_{ij}`. -/
noncomputable def gcfvLowDensityResidual (ρ₀ : ℝ) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (lfSubX : SubLFX N) (lfSubY : SubLFY N) (U : NodalField N)
    (i j : Fin (N + 1)) : ℝ :=
  -(K.lambdaX / gllRefWeights N i) * (lowSubcellFluxRhoX ρ₀ N tr lfSubX U (Fin.succ i) j -
      lowSubcellFluxRhoX ρ₀ N tr lfSubX U (Fin.castSucc i) j) - (K.lambdaY / gllRefWeights N j) *
      (lowSubcellFluxRhoY ρ₀ N tr lfSubY U i (Fin.succ j) -
        lowSubcellFluxRhoY ρ₀ N tr lfSubY U i (Fin.castSucc j))

/-- Definitional equation for `gcfvLowDensityResidual`. -/
theorem gcfvLowDensityResidual_def (ρ₀ : ℝ) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (lfSubX : SubLFX N) (lfSubY : SubLFY N) (U : NodalField N)
    (i j : Fin (N + 1)) :
    gcfvLowDensityResidual ρ₀ K N tr lfSubX lfSubY U i j =
      -(K.lambdaX / gllRefWeights N i) * (lowSubcellFluxRhoX ρ₀ N tr lfSubX U (Fin.succ i) j -
          lowSubcellFluxRhoX ρ₀ N tr lfSubX U (Fin.castSucc i) j) -
        (K.lambdaY / gllRefWeights N j) * (lowSubcellFluxRhoY ρ₀ N tr lfSubY U i (Fin.succ j) -
          lowSubcellFluxRhoY ρ₀ N tr lfSubY U i (Fin.castSucc j)) := rfl

/-- Exact cofactor contraction `C.ρ₀ * w_{ij} : (\mathcal{L}_{K,A}^L U)_{ij} =
(\mathcal{D}_{\rho,K}^L U)_{ij}`. -/
theorem gcfvLowSubcellSpatialOp_A_contraction (C : GPRClosure) (K : CartesianElement2D) {N : ℕ}
    (tr : ElementFaceTraces N) (lfSubX : SubLFX N) (lfSubY : SubLFY N) (U : NodalField N)
    (i j : Fin (N + 1)) (hdet : (U i j).A.det ≠ 0) :
    C.ρ₀ * frobeniusInner (U i j).A.cofactor
        (gcfvLowSubcellSpatialOp C K N tr lfSubX lfSubY U i j).A =
      gcfvLowDensityResidual C.ρ₀ K N tr lfSubX lfSubY U i j := by
  rcases lowSubcellFluctA_contractions C tr lfSubX lfSubY U i j hdet with ⟨hMx, hPx, hMy, hPy⟩
  rw [gcfvLowSubcellSpatialOp_def, gcfvLowDensityResidual_def]; dsimp only
  rw [frobeniusInner_sub_right, frobeniusInner_smul_right, frobeniusInner_smul_right,
    frobeniusInner_add_right, frobeniusInner_add_right]
  linear_combination -(K.lambdaX / gllRefWeights N i) * (hPx + hMx) -
    (K.lambdaY / gllRefWeights N j) * (hPy + hMy)

/-- **Low-order subcell `GC-FV` nodal density companion law**: under an isochoric source and
`(U t i j).A.det ≠ 0`, evolving `U` by `gcfvLowSubcellRHS` induces the exact conservative subcell
density residual `gcfvLowDensityResidual`. -/
theorem gcfvLowSubcell_density {C : GPRClosure} (hiso : IsIsochoricSource C.sourceA)
    (K : CartesianElement2D) {N : ℕ} (tr : ℝ → ElementFaceTraces N)
    (lfSubX : ℝ → SubLFX N) (lfSubY : ℝ → SubLFY N) (U : ℝ → NodalField N) {t : ℝ}
    (i j : Fin (N + 1)) (hdet : (U t i j).A.det ≠ 0)
    (hA_deriv : ∀ r s : Fin 3, HasDerivAt (fun τ ↦ (U τ i j).A r s)
      ((gcfvLowSubcellRHS C K N (tr t) (lfSubX t) (lfSubY t) (U t) i j).A r s) t) :
    HasDerivAt (fun τ ↦ recoveredDensity C.ρ₀ (U τ i j))
      (gcfvLowDensityResidual C.ρ₀ K N (tr t) (lfSubX t) (lfSubY t) (U t) i j) t ∧
    C.ρ₀ * frobeniusInner (U t i j).A.cofactor
        (gcfvLowSubcellRHS C K N (tr t) (lfSubX t) (lfSubY t) (U t) i j).A =
      gcfvLowDensityResidual C.ρ₀ K N (tr t) (lfSubX t) (lfSubY t) (U t) i j := by
  have hrhs : C.ρ₀ * frobeniusInner (U t i j).A.cofactor
        (gcfvLowSubcellRHS C K N (tr t) (lfSubX t) (lfSubY t) (U t) i j).A =
      gcfvLowDensityResidual C.ρ₀ K N (tr t) (lfSubX t) (lfSubY t) (U t) i j := by
    rw [gcfvLowSubcellRHS_def, ReducedGPRState.add_A, GPRClosure.sourceU_A,
      frobeniusInner_add_right, hiso (U t i j), add_zero]
    exact gcfvLowSubcellSpatialOp_A_contraction C K (tr t) (lfSubX t) (lfSubY t) (U t) i j hdet
  have hmul := (hasDerivAt_det hA_deriv).const_mul C.ρ₀; rw [hrhs] at hmul; exact ⟨hmul, hrhs⟩

/-- Constant-state vanishing of `gcfvLowSubcellSpatialOp`. -/
theorem gcfvLowSubcellSpatialOp_const (C : GPRClosure) (K : CartesianElement2D) {N : ℕ}
    (tr : ElementFaceTraces N) (lfSubX : SubLFX N) (lfSubY : SubLFY N) (U : NodalField N)
    (U₀ : ReducedGPRState) (hU : ∀ p q, U p q = U₀) (hL : ∀ q, tr.uLeft q = U₀)
    (hR : ∀ q, tr.uRight q = U₀) (hB : ∀ p, tr.uBottom p = U₀) (hT : ∀ p, tr.uTop p = U₀)
    (i j : Fin (N + 1)) : gcfvLowSubcellSpatialOp C K N tr lfSubX lfSubY U i j = 0 := by
  have hM : ∀ lfR lfS uR n (u : Fin (N + 1) → ReducedGPRState) k,
      (∀ p, u p = U₀) → uR = U₀ → lowFluctStateMinus1D C N lfR lfS uR n u k = 0 := fun _ _ _ _ _ _
    hu huR ↦ by simp only [lowFluctStateMinus1D]; split_ifs <;> simp [hu, huR]
  have hP : ∀ lfL lfS uL n (u : Fin (N + 1) → ReducedGPRState) k,
      (∀ p, u p = U₀) → uL = U₀ → lowFluctStatePlus1D C N lfL lfS uL n u k = 0 := fun _ _ _ _ _ _
    hu huL ↦ by simp only [lowFluctStatePlus1D]; split_ifs <;> simp [hu, huL]
  have hYX := lowFluctState1D_Y_sum C (tr.lfLeft j) (tr.lfRight j) (lfSubX · j)
    (tr.uLeft j) (tr.uRight j) cartesianBasisVec1 (U · j) i
  have hYY := lowFluctState1D_Y_sum C (tr.lfBottom i) (tr.lfTop i) (lfSubY i)
    (tr.uBottom i) (tr.uTop i) cartesianBasisVec2 (U i) j
  have hMx := hM (tr.lfRight j) (lfSubX · j) (tr.uRight j) cartesianBasisVec1 (U · j) i
    (fun p ↦ hU p j) (hR j)
  have hPx := hP (tr.lfLeft j) (lfSubX · j) (tr.uLeft j) cartesianBasisVec1 (U · j) i
    (fun p ↦ hU p j) (hL j)
  have hMy := hM (tr.lfTop i) (lfSubY i) (tr.uTop i) cartesianBasisVec2 (U i) j (hU i) (hT i)
  have hPy := hP (tr.lfBottom i) (lfSubY i) (tr.uBottom i) cartesianBasisVec2 (U i) j (hU i) (hB i)
  rw [hPx, hMx, ReducedGPRState.zero_Y, add_zero] at hYX
  rw [hPy, hMy, ReducedGPRState.zero_Y, add_zero] at hYY
  simp only [gcfvLowSubcellSpatialOp_def, lowSubcellFluxYX_def, lowSubcellFluxYY_def, ← hYX, ← hYY,
    lowSubcellFluctAMinusX, lowSubcellFluctAPlusX, lowSubcellFluctAMinusY, lowSubcellFluctAPlusY,
    lowSubcellFluctJMinusX, lowSubcellFluctJPlusX, lowSubcellFluctJMinusY, lowSubcellFluctJPlusY,
    hMx, hPx, hMy, hPy, ReducedGPRState.zero_A, ReducedGPRState.zero_J, add_zero, smul_zero,
    sub_self]; rfl

/-- Constant-state preservation of `gcfvLowSubcellRHS` when `C.sourceU U₀ = 0`. -/
theorem gcfvLowSubcellRHS_const (C : GPRClosure) (K : CartesianElement2D) {N : ℕ}
    (tr : ElementFaceTraces N) (lfSubX : SubLFX N) (lfSubY : SubLFY N) (U : NodalField N)
    (U₀ : ReducedGPRState) (hU : ∀ p q, U p q = U₀) (hL : ∀ q, tr.uLeft q = U₀)
    (hR : ∀ q, tr.uRight q = U₀) (hB : ∀ p, tr.uBottom p = U₀) (hT : ∀ p, tr.uTop p = U₀)
    (hsrc : C.sourceU U₀ = 0) (i j : Fin (N + 1)) :
    gcfvLowSubcellRHS C K N tr lfSubX lfSubY U i j = 0 := by
  rw [gcfvLowSubcellRHS_def,
    gcfvLowSubcellSpatialOp_const C K tr lfSubX lfSubY U U₀ hU hL hR hB hT i j,
    hU i j, hsrc, add_zero]

end LowOrderSubcellGCFV

/-! ### 5. Single-Element Subcell Mass Balance -/

section ElementSubcellMassBalance

private theorem fin_sum_succ_sub_castSucc (n : ℕ) (g : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (g (Fin.succ i) - g (Fin.castSucc i))) = g (Fin.last n) - g 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have hprev := ih (fun i : Fin (m + 1) ↦ g (Fin.castSucc i))
      simp_rw [show ∀ i : Fin m, Fin.castSucc (Fin.succ i) = Fin.succ (Fin.castSucc i) from
        fun _ ↦ by ext; simp] at hprev
      rw [Fin.castSucc_zero] at hprev
      rw [hprev, show Fin.succ (Fin.last m) = Fin.last (m + 1) by ext; simp]; ring

/-- **General single-element subcell mass balance**: summing any subcell density residual built from
interface fluxes `Fx`, `Fy` agreeing with `gcfvDensityFlux` on the four element faces against
`K.subcellMass N i j` yields `-elementOutwardMassFlux ρ₀ K N tr U`. -/
theorem subcellDensityResidual_element_mass_balance (ρ₀ : ℝ) {K : CartesianElement2D}
    (hhx : K.hx ≠ 0) (hhy : K.hy ≠ 0) {N : ℕ} (hN : 1 ≤ N) (tr : ElementFaceTraces N)
    (U : NodalField N) (Fx : Fin (N + 2) → Fin (N + 1) → ℝ) (Fy : Fin (N + 1) → Fin (N + 2) → ℝ)
    (hFx0 : ∀ j, Fx 0 j = gcfvDensityFlux ρ₀ (tr.lfLeft j) (tr.uLeft j) (U 0 j) cartesianBasisVec1)
    (hFxN : ∀ j, Fx (Fin.last (N + 1)) j =
      gcfvDensityFlux ρ₀ (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j) cartesianBasisVec1)
    (hFy0 : ∀ i, Fy i 0 =
      gcfvDensityFlux ρ₀ (tr.lfBottom i) (tr.uBottom i) (U i 0) cartesianBasisVec2)
    (hFyN : ∀ i, Fy i (Fin.last (N + 1)) =
      gcfvDensityFlux ρ₀ (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) cartesianBasisVec2) :
    (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), K.subcellMass N i j *
        (-(K.lambdaX / gllRefWeights N i) * (Fx (Fin.succ i) j - Fx (Fin.castSucc i) j) -
          (K.lambdaY / gllRefWeights N j) * (Fy i (Fin.succ j) - Fy i (Fin.castSucc j)))) =
      -elementOutwardMassFlux ρ₀ K N tr U := by
  have h1d : ∀ (lam fJ : ℝ) (F : Fin (N + 2) → Fin (N + 1) → ℝ), K.jac * lam = fJ →
      (∑ p : Fin (N + 1), ∑ q : Fin (N + 1), K.jac * gllRefWeights N p * gllRefWeights N q *
        ((lam / gllRefWeights N p) * (F (Fin.succ p) q - F (Fin.castSucc p) q))) =
      fJ * ∑ q : Fin (N + 1), gllRefWeights N q * (F (Fin.last (N + 1)) q - F 0 q) := by
    intro lam fJ F hJ
    have hpt : ∀ p q : Fin (N + 1), K.jac * gllRefWeights N p * gllRefWeights N q *
        ((lam / gllRefWeights N p) * (F (Fin.succ p) q - F (Fin.castSucc p) q)) =
        fJ * gllRefWeights N q * (F (Fin.succ p) q - F (Fin.castSucc p) q) := fun p q ↦ by
      rw [← hJ]; have hω := (gllRefWeights_pos hN p).ne'; field_simp [hω]
    simp_rw [hpt]; rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.mul_sum, fin_sum_succ_sub_castSucc (N + 1) (F · q)]; ring
  have hx_sum := h1d K.lambdaX K.faceJacX Fx (K.jac_mul_lambdaX hhx)
  have hy_sum := h1d K.lambdaY K.faceJacY (fun r i ↦ Fy i r) (K.jac_mul_lambdaY hhy)
  have hsplit : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), K.subcellMass N i j *
        (-(K.lambdaX / gllRefWeights N i) * (Fx (Fin.succ i) j - Fx (Fin.castSucc i) j) -
          (K.lambdaY / gllRefWeights N j) * (Fy i (Fin.succ j) - Fy i (Fin.castSucc j)))) =
      -((∑ i : Fin (N + 1), ∑ j : Fin (N + 1), K.jac * gllRefWeights N i * gllRefWeights N j *
          ((K.lambdaX / gllRefWeights N i) * (Fx (Fin.succ i) j - Fx (Fin.castSucc i) j))) +
        (∑ j : Fin (N + 1), ∑ i : Fin (N + 1), K.jac * gllRefWeights N j * gllRefWeights N i *
          ((K.lambdaY / gllRefWeights N j) * (Fy i (Fin.succ j) - Fy i (Fin.castSucc j))))) := by
    rw [Finset.sum_comm (f := fun j i ↦ K.jac * gllRefWeights N j * gllRefWeights N i *
      ((K.lambdaY / gllRefWeights N j) * (Fy i (Fin.succ j) - Fy i (Fin.castSucc j))))]
    simp_rw [CartesianElement2D.subcellMass_def, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, hx_sum, hy_sum, elementOutwardMassFlux_def,
    show (Finset.univ : Finset RectFace2D) = {.left, .right, .bottom, .top} from rfl]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton, CartesianElement2D.faceJac_def,
    RectFace2D.outwardNormal_def, nodalFaceTrace_def, ElementFaceTraces.extState_def,
    ElementFaceTraces.faceLF_def, hFx0, hFxN, hFy0, hFyN, gcfvDensityFlux_neg_normal_eq,
    mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]; ring

end ElementSubcellMassBalance

end Papers.arxiv_2610_34755
