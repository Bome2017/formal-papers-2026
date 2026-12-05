module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, "Local Second-Order
   Bounds for Aggregation-Order Variation in Density Fusion", arXiv:2608.01420,
   https://arxiv.org/abs/2608.01420. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Tree.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2608_01420.PosteriorContrasts
public import Papers.arxiv_2608_01420.TreeExpansion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Corrected Local Charts and Affine Normal Forms

Formalizes Section 7 (`\label{sec:normalform}`, lines 544–590) and Appendix D (lines 1344–1467)
of Ratan Bahadur Thapa, "Local Second-Order Bounds for Aggregation-Order Variation in Density
Fusion" (`arXiv:2608.01420`).

## Main declarations

- `CarriedCoeffState`, `correctedMerge`, `correctedMerge_assoc`, `evalCorrectedTree`,
  `thm_normalform`: carried second-order states `(G, H, B)`, associative weighted-average merge,
  and tree-independent root normal form.
- `affineNormalFormMerge`, `rotationCoboundary`, `affineNormalForm_sub_eq_rotationCoboundary`:
  affine normal form update and elementary rotation coboundary `δβ`.
- `betaF`, `evalAffineTree`, `rotationCoboundary_betaF_eq_rotationCurvature`: explicit bridge
  identifying the uncorrected square-root chart `secondOrderMerge`/`rotationCurvature` with
  `affineNormalFormMerge (betaF μ f p)` and `rotationCoboundary (betaF μ f p)`.
- `evalCorrectedTree_pInfBounded`, `evalCorrectedTree_integral_zero`,
  `correctedChartDensity_probDensity`: chart regularity and small-`ε` density validity of
  `p + ε H + ε^2 B`.
- `HasLocalMergeRemainder`, `evalRealizedTree_sub_chart_le`, `rem_corrected_operator`,
  `evalRealizedTree_sub_chart_le_of_chart`, `rem_corrected_operator_of_chart`: conditional
  `O(|ε|^3)` remainder propagation scoped to generated merges and invariant local charts
  (Remark 13).
- `threeStateCarriedLeaves`, `threeState_corrected_vs_coboundary`: non-degenerate three-state
  instantiation contrasting corrected tree-independence with nonzero `δβ_f`.

## Source correspondence

- `\label{thm:normalform}` (lines 548–573, 1349–1404): `CarriedCoeffState`, `correctedMerge`,
  `correctedMerge_assoc`, `evalCorrectedTree`, `thm_normalform`.
- Affine normal form & `β_f` bridge (lines 555, 1407–1466): `affineNormalFormMerge`,
  `rotationCoboundary`, `affineNormalForm_sub_eq_rotationCoboundary`, `betaF`,
  `rotationCoboundary_betaF_eq_rotationCurvature`, `correctedChartDensity_probDensity`.
- Remark 13 (lines 581–588, 1466): `HasLocalMergeRemainder`, `evalRealizedTree_sub_chart_le`,
  `rem_corrected_operator`, `evalRealizedTree_sub_chart_le_of_chart`,
  `rem_corrected_operator_of_chart`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_01420

open Filter MeasureTheory Set
open scoped Topology BinaryTree

public section

/-- A carried coefficient state `(G, H, B)` consisting of a strictly positive transformed weight
`G > 0`, a first-order density coefficient `H : Ω → ℝ`, and a second-order density coefficient
`B : Ω → ℝ`. -/
@[ext]
structure CarriedCoeffState (Ω : Type*) where
  /-- Transformed positive weight `G > 0`. -/
  G : ℝ
  /-- First-order density coefficient `H`. -/
  H : Ω → ℝ
  /-- Second-order density coefficient `B`. -/
  B : Ω → ℝ
  /-- Positivity of the transformed weight. -/
  hG : 0 < G

/-- The corrected binary merge of two carried coefficient states, replacing the non-averaging
second-order term by the `G`-weighted average. -/
@[expose] noncomputable def correctedMerge {Ω : Type*} (sA sB : CarriedCoeffState Ω) :
    CarriedCoeffState Ω where
  G := sA.G + sB.G
  H := fun ω ↦ (sA.G * sA.H ω + sB.G * sB.H ω) / (sA.G + sB.G)
  B := fun ω ↦ (sA.G * sA.B ω + sB.G * sB.B ω) / (sA.G + sB.G)
  hG := add_pos sA.hG sB.hG

/-- Definitional equation for `correctedMerge`. -/
theorem correctedMerge_def {Ω : Type*} :
    (correctedMerge : CarriedCoeffState Ω → CarriedCoeffState Ω → CarriedCoeffState Ω) =
      fun sA sB ↦
        { G := sA.G + sB.G
          H := fun ω ↦ (sA.G * sA.H ω + sB.G * sB.H ω) / (sA.G + sB.G)
          B := fun ω ↦ (sA.G * sA.B ω + sB.G * sB.B ω) / (sA.G + sB.G)
          hG := add_pos sA.hG sB.hG } :=
  rfl

/-- Weight component of `correctedMerge`. -/
@[simp]
theorem correctedMerge_G {Ω : Type*} (sA sB : CarriedCoeffState Ω) :
    (correctedMerge sA sB).G = sA.G + sB.G :=
  rfl

/-- First-order coefficient of `correctedMerge`. -/
@[simp]
theorem correctedMerge_H {Ω : Type*} (sA sB : CarriedCoeffState Ω) (ω : Ω) :
    (correctedMerge sA sB).H ω = (sA.G * sA.H ω + sB.G * sB.H ω) / (sA.G + sB.G) :=
  rfl

/-- Second-order coefficient of `correctedMerge`. -/
@[simp]
theorem correctedMerge_B {Ω : Type*} (sA sB : CarriedCoeffState Ω) (ω : Ω) :
    (correctedMerge sA sB).B ω = (sA.G * sA.B ω + sB.G * sB.B ω) / (sA.G + sB.G) :=
  rfl

/-- Associativity of `correctedMerge` on carried coefficient states. -/
theorem correctedMerge_assoc {Ω : Type*} (sA sB sC : CarriedCoeffState Ω) :
    correctedMerge (correctedMerge sA sB) sC = correctedMerge sA (correctedMerge sB sC) := by
  have hAB : sA.G + sB.G ≠ 0 := ne_of_gt (add_pos sA.hG sB.hG)
  have hBC : sB.G + sC.G ≠ 0 := ne_of_gt (add_pos sB.hG sC.hG)
  have hABC : sA.G + sB.G + sC.G ≠ 0 := ne_of_gt (add_pos (add_pos sA.hG sB.hG) sC.hG)
  have hABC' : sA.G + (sB.G + sC.G) ≠ 0 := by rwa [← add_assoc]
  ext ω
  · exact add_assoc sA.G sB.G sC.G
  · simp only [correctedMerge_G, correctedMerge_H]
    field_simp [hAB, hBC, hABC, hABC']
    ring
  · simp only [correctedMerge_G, correctedMerge_B]
    field_simp [hAB, hBC, hABC, hABC']
    ring

/-- The corrected merge preserves zero-mass first-order coefficients. -/
theorem integral_correctedMerge_H_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {sA sB : CarriedCoeffState Ω}
    (hIntA : MeasureTheory.Integrable sA.H μ) (hIntB : MeasureTheory.Integrable sB.H μ)
    (hZeroA : ∫ ω, sA.H ω ∂μ = 0) (hZeroB : ∫ ω, sB.H ω ∂μ = 0) :
    ∫ ω, (correctedMerge sA sB).H ω ∂μ = 0 := by
  have hEq : (fun ω ↦ (correctedMerge sA sB).H ω) =
      fun ω ↦ (sA.G * sA.H ω + sB.G * sB.H ω) / (sA.G + sB.G) := rfl
  rw [hEq, MeasureTheory.integral_div,
    MeasureTheory.integral_add (hIntA.const_mul sA.G) (hIntB.const_mul sB.G),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hZeroA, hZeroB]
  simp

/-- The corrected merge preserves zero-mass second-order coefficients. -/
theorem integral_correctedMerge_B_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {sA sB : CarriedCoeffState Ω}
    (hIntA : MeasureTheory.Integrable sA.B μ) (hIntB : MeasureTheory.Integrable sB.B μ)
    (hZeroA : ∫ ω, sA.B ω ∂μ = 0) (hZeroB : ∫ ω, sB.B ω ∂μ = 0) :
    ∫ ω, (correctedMerge sA sB).B ω ∂μ = 0 := by
  have hEq : (fun ω ↦ (correctedMerge sA sB).B ω) =
      fun ω ↦ (sA.G * sA.B ω + sB.G * sB.B ω) / (sA.G + sB.G) := rfl
  rw [hEq, MeasureTheory.integral_div,
    MeasureTheory.integral_add (hIntA.const_mul sA.G) (hIntB.const_mul sB.G),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hZeroA, hZeroB]
  simp

/-- Recursive evaluation of `correctedMerge` over an ordered binary tree with leaf states indexed
by `Fin T.numLeaves`. -/
@[expose] noncomputable def evalCorrectedTree {Ω : Type*} :
    (T : BinaryTree Unit) → (Fin T.numLeaves → CarriedCoeffState Ω) → CarriedCoeffState Ω
  | .nil, leaves => leaves ⟨0, Nat.zero_lt_succ 0⟩
  | .node () l r, leaves =>
      correctedMerge
        (evalCorrectedTree l (fun i ↦ leaves (Fin.castAdd r.numLeaves i)))
        (evalCorrectedTree r (fun j ↦ leaves (Fin.natAdd l.numLeaves j)))

/-- Evaluation of `evalCorrectedTree` on a single leaf. -/
@[simp]
theorem evalCorrectedTree_nil {Ω : Type*} (leaves : Fin 1 → CarriedCoeffState Ω) :
    evalCorrectedTree .nil leaves = leaves 0 :=
  rfl

/-- Evaluation of `evalCorrectedTree` at an internal binary node. -/
@[simp]
theorem evalCorrectedTree_node {Ω : Type*} (l r : BinaryTree Unit)
    (leaves : Fin (l.numLeaves + r.numLeaves) → CarriedCoeffState Ω) :
    evalCorrectedTree (.node () l r) leaves =
      correctedMerge
        (evalCorrectedTree l (fun i ↦ leaves (Fin.castAdd r.numLeaves i)))
        (evalCorrectedTree r (fun j ↦ leaves (Fin.natAdd l.numLeaves j))) :=
  rfl

/-- Helper proving the root formula for `evalCorrectedTree` via an explicit leaf count `n`. -/
private theorem evalCorrectedTree_aux {Ω : Type*} :
    ∀ (T : BinaryTree Unit) {n : ℕ} (hn : T.numLeaves = n)
      (leaves : Fin n → CarriedCoeffState Ω),
      0 < ∑ i, (leaves i).G ∧
        (evalCorrectedTree T (fun i ↦ leaves (i.cast hn))).G = ∑ i, (leaves i).G ∧
        (∀ ω, (evalCorrectedTree T (fun i ↦ leaves (i.cast hn))).H ω =
          (∑ i, (leaves i).G * (leaves i).H ω) / (∑ i, (leaves i).G)) ∧
        (∀ ω, (evalCorrectedTree T (fun i ↦ leaves (i.cast hn))).B ω =
          (∑ i, (leaves i).G * (leaves i).B ω) / (∑ i, (leaves i).G))
  | .nil, n, hn, leaves => by
      obtain rfl : n = 1 := hn.symm.trans BinaryTree.numLeaves.eq_1
      have hGpos : 0 < (leaves 0).G := (leaves 0).hG
      have hGne : (leaves 0).G ≠ 0 := ne_of_gt hGpos
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using hGpos
      · simp
      · intro ω
        simp [mul_div_cancel_left₀ _ hGne]
      · intro ω
        simp [mul_div_cancel_left₀ _ hGne]
  | .node () l r, n, hn, leaves => by
      obtain rfl : n = l.numLeaves + r.numLeaves :=
        hn.symm.trans (BinaryTree.numLeaves.eq_2 () l r)
      have hTree : evalCorrectedTree (.node () l r) (fun i ↦ leaves (i.cast hn)) =
          evalCorrectedTree (.node () l r) leaves := rfl
      let leavesL := fun i ↦ leaves (Fin.castAdd r.numLeaves i)
      let leavesR := fun j ↦ leaves (Fin.natAdd l.numLeaves j)
      obtain ⟨hGLpos, hGL, hHL, hBL⟩ := evalCorrectedTree_aux l rfl leavesL
      obtain ⟨hGRpos, hGR, hHR, hBR⟩ := evalCorrectedTree_aux r rfl leavesR
      simp only [Fin.cast_refl, id_eq] at hGL hHL hBL hGR hHR hBR
      have hGLne : ∑ i, (leavesL i).G ≠ 0 := ne_of_gt hGLpos
      have hGRne : ∑ j, (leavesR j).G ≠ 0 := ne_of_gt hGRpos
      have hSumG : ∑ i, (leaves i).G = (∑ i, (leavesL i).G) + ∑ j, (leavesR j).G :=
        Fin.sum_univ_add fun i ↦ (leaves i).G
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hSumG]
        exact add_pos hGLpos hGRpos
      · rw [hTree]
        simp only [evalCorrectedTree_node, correctedMerge_G, hSumG]
        exact congrArg₂ (· + ·) hGL hGR
      · intro ω
        have hSumH : ∑ i, (leaves i).G * (leaves i).H ω =
            (∑ i, (leavesL i).G * (leavesL i).H ω) + ∑ j, (leavesR j).G * (leavesR j).H ω :=
          Fin.sum_univ_add fun i ↦ (leaves i).G * (leaves i).H ω
        rw [hTree]
        simp only [evalCorrectedTree_node, correctedMerge_H]
        rw [hGL, hGR, hHL ω, hHR ω, hSumG, hSumH, mul_div_cancel₀ _ hGLne,
          mul_div_cancel₀ _ hGRne]
      · intro ω
        have hSumB : ∑ i, (leaves i).G * (leaves i).B ω =
            (∑ i, (leavesL i).G * (leavesL i).B ω) + ∑ j, (leavesR j).G * (leavesR j).B ω :=
          Fin.sum_univ_add fun i ↦ (leaves i).G * (leaves i).B ω
        rw [hTree]
        simp only [evalCorrectedTree_node, correctedMerge_B]
        rw [hGL, hGR, hBL ω, hBR ω, hSumG, hSumB, mul_div_cancel₀ _ hGLne,
          mul_div_cancel₀ _ hGRne]

/-- The root weight of `evalCorrectedTree` is the sum of the leaf weights. -/
@[simp]
theorem evalCorrectedTree_G {Ω : Type*} (T : BinaryTree Unit)
    (leaves : Fin T.numLeaves → CarriedCoeffState Ω) :
    (evalCorrectedTree T leaves).G = ∑ i, (leaves i).G :=
  (evalCorrectedTree_aux T rfl leaves).2.1

/-- The root first-order coefficient of `evalCorrectedTree` is the `G`-weighted average of the
leaf first-order coefficients. -/
@[simp]
theorem evalCorrectedTree_H {Ω : Type*} (T : BinaryTree Unit)
    (leaves : Fin T.numLeaves → CarriedCoeffState Ω) :
    (evalCorrectedTree T leaves).H =
      fun ω ↦ (∑ i, (leaves i).G * (leaves i).H ω) / (∑ i, (leaves i).G) :=
  funext (evalCorrectedTree_aux T rfl leaves).2.2.1

/-- The root second-order coefficient of `evalCorrectedTree` is the `G`-weighted average of the
leaf second-order coefficients. -/
@[simp]
theorem evalCorrectedTree_B {Ω : Type*} (T : BinaryTree Unit)
    (leaves : Fin T.numLeaves → CarriedCoeffState Ω) :
    (evalCorrectedTree T leaves).B =
      fun ω ↦ (∑ i, (leaves i).G * (leaves i).B ω) / (∑ i, (leaves i).G) :=
  funext (evalCorrectedTree_aux T rfl leaves).2.2.2

/-- Normal form of the corrected merge over any ordered binary tree: the root state has weight
`∑ i, G_i` and `G`-weighted average first- and second-order coefficients. -/
theorem thm_normalform {Ω : Type*} (T : BinaryTree Unit)
    (leaves : Fin T.numLeaves → CarriedCoeffState Ω) :
    (evalCorrectedTree T leaves).G = ∑ i, (leaves i).G ∧
      (evalCorrectedTree T leaves).H =
        (fun ω ↦ (∑ i, (leaves i).G * (leaves i).H ω) / (∑ i, (leaves i).G)) ∧
      (evalCorrectedTree T leaves).B =
        (fun ω ↦ (∑ i, (leaves i).G * (leaves i).B ω) / (∑ i, (leaves i).G)) :=
  ⟨evalCorrectedTree_G T leaves, evalCorrectedTree_H T leaves, evalCorrectedTree_B T leaves⟩

/-- Tree-independence of the corrected root state: any two ordered binary trees with the same
number of leaves and matching ordered leaf states evaluate to the exact same root state. -/
theorem evalCorrectedTree_eq_of_numLeaves_eq {Ω : Type*} {T₁ T₂ : BinaryTree Unit}
    (h : T₁.numLeaves = T₂.numLeaves) (leaves₁ : Fin T₁.numLeaves → CarriedCoeffState Ω)
    (leaves₂ : Fin T₂.numLeaves → CarriedCoeffState Ω)
    (hleaves : ∀ i : Fin T₁.numLeaves, leaves₁ i = leaves₂ (i.cast h)) :
    evalCorrectedTree T₁ leaves₁ = evalCorrectedTree T₂ leaves₂ := by
  have hG : ∑ i, (leaves₁ i).G = ∑ i, (leaves₂ i).G := by
    rw [← Fin.sum_congr' (fun i ↦ (leaves₂ i).G) h]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg CarriedCoeffState.G (hleaves i)
  have hH : ∀ ω, ∑ i, (leaves₁ i).G * (leaves₁ i).H ω = ∑ i, (leaves₂ i).G * (leaves₂ i).H ω := by
    intro ω
    rw [← Fin.sum_congr' (fun i ↦ (leaves₂ i).G * (leaves₂ i).H ω) h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hleaves i]
  have hB : ∀ ω, ∑ i, (leaves₁ i).G * (leaves₁ i).B ω = ∑ i, (leaves₂ i).G * (leaves₂ i).B ω := by
    intro ω
    rw [← Fin.sum_congr' (fun i ↦ (leaves₂ i).G * (leaves₂ i).B ω) h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hleaves i]
  ext ω
  · simp [hG]
  · simp [hG, hH ω]
  · simp [hG, hB ω]

/-- Second-order affine normal form update with binary non-averaging offset `β(A, B)`. -/
@[expose] noncomputable def affineNormalFormMerge {Ω : Type*}
    (β : CarriedCoeffState Ω → CarriedCoeffState Ω → Ω → ℝ)
    (sA sB : CarriedCoeffState Ω) : CarriedCoeffState Ω where
  G := sA.G + sB.G
  H := fun ω ↦ (sA.G * sA.H ω + sB.G * sB.H ω) / (sA.G + sB.G)
  B := fun ω ↦ (sA.G * sA.B ω + sB.G * sB.B ω) / (sA.G + sB.G) + β sA sB ω
  hG := add_pos sA.hG sB.hG

/-- Weight component of `affineNormalFormMerge`. -/
@[simp]
theorem affineNormalFormMerge_G {Ω : Type*}
    (β : CarriedCoeffState Ω → CarriedCoeffState Ω → Ω → ℝ)
    (sA sB : CarriedCoeffState Ω) :
    (affineNormalFormMerge β sA sB).G = sA.G + sB.G :=
  rfl

/-- Second-order component of `affineNormalFormMerge`. -/
@[simp]
theorem affineNormalFormMerge_B {Ω : Type*}
    (β : CarriedCoeffState Ω → CarriedCoeffState Ω → Ω → ℝ)
    (sA sB : CarriedCoeffState Ω) (ω : Ω) :
    (affineNormalFormMerge β sA sB).B ω =
      (sA.G * sA.B ω + sB.G * sB.B ω) / (sA.G + sB.G) + β sA sB ω :=
  rfl

/-- Setting the offset `β = 0` recovers `correctedMerge`. -/
@[simp]
theorem affineNormalFormMerge_zero {Ω : Type*} (sA sB : CarriedCoeffState Ω) :
    affineNormalFormMerge (fun _ _ _ ↦ 0) sA sB = correctedMerge sA sB := by
  ext ω
  · rfl
  · rfl
  · simp

/-- Elementary rotation coboundary `(δβ)(A, B, C)` measuring the associativity defect of a
second-order affine normal form with offset `β`. -/
@[expose] noncomputable def rotationCoboundary {Ω : Type*}
    (β : CarriedCoeffState Ω → CarriedCoeffState Ω → Ω → ℝ)
    (sA sB sC : CarriedCoeffState Ω) (ω : Ω) : ℝ :=
  (sA.G + sB.G) / (sA.G + sB.G + sC.G) * β sA sB ω +
    β (affineNormalFormMerge β sA sB) sC ω -
    (sB.G + sC.G) / (sA.G + sB.G + sC.G) * β sB sC ω -
    β sA (affineNormalFormMerge β sB sC) ω

/-- Definitional equation for `rotationCoboundary`. -/
theorem rotationCoboundary_def {Ω : Type*} :
    (rotationCoboundary :
        (CarriedCoeffState Ω → CarriedCoeffState Ω → Ω → ℝ) →
          CarriedCoeffState Ω → CarriedCoeffState Ω → CarriedCoeffState Ω → Ω → ℝ) =
      fun β sA sB sC ω ↦
        (sA.G + sB.G) / (sA.G + sB.G + sC.G) * β sA sB ω +
          β (affineNormalFormMerge β sA sB) sC ω -
          (sB.G + sC.G) / (sA.G + sB.G + sC.G) * β sB sC ω -
          β sA (affineNormalFormMerge β sB sC) ω :=
  rfl

/-- Difference between the left-bracketed `(AB)C` and right-bracketed `A(BC)` second-order
coefficients under `affineNormalFormMerge` equals the elementary rotation coboundary `δβ`. -/
theorem affineNormalForm_sub_eq_rotationCoboundary {Ω : Type*}
    (β : CarriedCoeffState Ω → CarriedCoeffState Ω → Ω → ℝ)
    (sA sB sC : CarriedCoeffState Ω) (ω : Ω) :
    (affineNormalFormMerge β (affineNormalFormMerge β sA sB) sC).B ω -
      (affineNormalFormMerge β sA (affineNormalFormMerge β sB sC)).B ω =
    rotationCoboundary β sA sB sC ω := by
  have hAB : sA.G + sB.G ≠ 0 := ne_of_gt (add_pos sA.hG sB.hG)
  have hBC : sB.G + sC.G ≠ 0 := ne_of_gt (add_pos sB.hG sC.hG)
  have hABC : sA.G + sB.G + sC.G ≠ 0 := ne_of_gt (add_pos (add_pos sA.hG sB.hG) sC.hG)
  have hABC' : sA.G + (sB.G + sC.G) ≠ 0 := by rwa [← add_assoc]
  simp only [affineNormalFormMerge_G, affineNormalFormMerge_B, rotationCoboundary]
  field_simp [hAB, hBC, hABC, hABC']
  ring

/-- Second-order local chart density representation `p + ε H + ε ^ 2 B` associated with a
carried coefficient state `(G, H, B)`. -/
@[expose] noncomputable def correctedChartDensity {Ω : Type*} (p : Ω → ℝ) (ε : ℝ)
    (s : CarriedCoeffState Ω) : Ω → ℝ :=
  fun ω ↦ p ω + ε * s.H ω + ε ^ 2 * s.B ω

/-- Definitional equation for `correctedChartDensity`. -/
theorem correctedChartDensity_def {Ω : Type*} :
    (correctedChartDensity : (Ω → ℝ) → ℝ → CarriedCoeffState Ω → Ω → ℝ) =
      fun p ε s ω ↦ p ω + ε * s.H ω + ε ^ 2 * s.B ω :=
  rfl

/-- Pointwise evaluation of `correctedChartDensity`. -/
@[simp]
theorem correctedChartDensity_apply {Ω : Type*} (p : Ω → ℝ) (ε : ℝ) (s : CarriedCoeffState Ω)
    (ω : Ω) :
    correctedChartDensity p ε s ω = p ω + ε * s.H ω + ε ^ 2 * s.B ω :=
  rfl

/-- The second-order chart density of `correctedMerge sA sB` is the `G`-weighted average of the
chart densities of `sA` and `sB`. -/
theorem correctedChartDensity_correctedMerge {Ω : Type*} (p : Ω → ℝ) (ε : ℝ)
    (sA sB : CarriedCoeffState Ω) :
    correctedChartDensity p ε (correctedMerge sA sB) =
      (sA.G / (sA.G + sB.G)) • correctedChartDensity p ε sA +
        (sB.G / (sA.G + sB.G)) • correctedChartDensity p ε sB := by
  have hAB : sA.G + sB.G ≠ 0 := ne_of_gt (add_pos sA.hG sB.hG)
  funext ω
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, correctedChartDensity_apply,
    correctedMerge_H, correctedMerge_B]
  field_simp [hAB]
  ring

/-- Nonexpansiveness of positive weighted averaging in any real normed vector space. -/
theorem weightedAvg_nonexpansive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G_A G_B : ℝ} (hA : 0 < G_A) (hB : 0 < G_B) (u v : E) :
    ‖(G_A / (G_A + G_B)) • u + (G_B / (G_A + G_B)) • v‖ ≤
      (G_A / (G_A + G_B)) * ‖u‖ + (G_B / (G_A + G_B)) * ‖v‖ := by
  have hAB : 0 < G_A + G_B := add_pos hA hB
  have hwA : 0 ≤ G_A / (G_A + G_B) := div_nonneg (le_of_lt hA) (le_of_lt hAB)
  have hwB : 0 ≤ G_B / (G_A + G_B) := div_nonneg (le_of_lt hB) (le_of_lt hAB)
  calc
    ‖(G_A / (G_A + G_B)) • u + (G_B / (G_A + G_B)) • v‖
        ≤ ‖(G_A / (G_A + G_B)) • u‖ + ‖(G_B / (G_A + G_B)) • v‖ := norm_add_le _ _
    _ = ‖G_A / (G_A + G_B)‖ * ‖u‖ + ‖G_B / (G_A + G_B)‖ * ‖v‖ := by
        rw [norm_smul, norm_smul]
    _ = (G_A / (G_A + G_B)) * ‖u‖ + (G_B / (G_A + G_B)) * ‖v‖ := by
        rw [Real.norm_of_nonneg hwA, Real.norm_of_nonneg hwB]

/-- Recursive evaluation of a concrete finite-`ε` binary fusion operator `M₀` over an ordered
binary tree starting from leaf chart densities. -/
@[expose] noncomputable def evalRealizedTree {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (chart : (Ω → ℝ) →ₗ[ℝ] E) (p : Ω → ℝ)
    (M₀ : ℝ → CarriedCoeffState Ω → E → CarriedCoeffState Ω → E → E) (ε : ℝ) :
    (T : BinaryTree Unit) → (Fin T.numLeaves → CarriedCoeffState Ω) → E
  | .nil, leaves => chart (correctedChartDensity p ε (leaves ⟨0, Nat.zero_lt_succ 0⟩))
  | .node () l r, leaves =>
      let leavesL := fun i ↦ leaves (Fin.castAdd r.numLeaves i)
      let leavesR := fun j ↦ leaves (Fin.natAdd l.numLeaves j)
      M₀ ε (evalCorrectedTree l leavesL) (evalRealizedTree chart p M₀ ε l leavesL)
        (evalCorrectedTree r leavesR) (evalRealizedTree chart p M₀ ε r leavesR)

/-- Evaluation of `evalRealizedTree` at a single leaf. -/
@[simp]
theorem evalRealizedTree_nil {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (chart : (Ω → ℝ) →ₗ[ℝ] E) (p : Ω → ℝ)
    (M₀ : ℝ → CarriedCoeffState Ω → E → CarriedCoeffState Ω → E → E) (ε : ℝ)
    (leaves : Fin 1 → CarriedCoeffState Ω) :
    evalRealizedTree chart p M₀ ε .nil leaves = chart (correctedChartDensity p ε (leaves 0)) :=
  rfl

/-- Evaluation of `evalRealizedTree` at an internal binary node. -/
@[simp]
theorem evalRealizedTree_node {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (chart : (Ω → ℝ) →ₗ[ℝ] E) (p : Ω → ℝ)
    (M₀ : ℝ → CarriedCoeffState Ω → E → CarriedCoeffState Ω → E → E) (ε : ℝ)
    (l r : BinaryTree Unit) (leaves : Fin (l.numLeaves + r.numLeaves) → CarriedCoeffState Ω) :
    evalRealizedTree chart p M₀ ε (.node () l r) leaves =
      M₀ ε (evalCorrectedTree l (fun i ↦ leaves (Fin.castAdd r.numLeaves i)))
        (evalRealizedTree chart p M₀ ε l (fun i ↦ leaves (Fin.castAdd r.numLeaves i)))
        (evalCorrectedTree r (fun j ↦ leaves (Fin.natAdd l.numLeaves j)))
        (evalRealizedTree chart p M₀ ε r (fun j ↦ leaves (Fin.natAdd l.numLeaves j))) :=
  rfl

/-- Local `O(|ε| ^ 3)` binary merge remainder hypothesis at every generated internal merge of an
ordered binary tree `T` starting from leaf states `leaves` (`main.tex` lines 582–586, 1466). -/
def HasLocalMergeRemainder {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (chart : (Ω → ℝ) →ₗ[ℝ] E) (p : Ω → ℝ)
    (M₀ : ℝ → CarriedCoeffState Ω → E → CarriedCoeffState Ω → E → E) (ε C : ℝ) :
    (T : BinaryTree Unit) → (Fin T.numLeaves → CarriedCoeffState Ω) → Prop
  | .nil, _ => True
  | .node () l r, leaves =>
      let leavesL := fun i ↦ leaves (Fin.castAdd r.numLeaves i)
      let leavesR := fun j ↦ leaves (Fin.natAdd l.numLeaves j)
      let sA := evalCorrectedTree l leavesL
      let sB := evalCorrectedTree r leavesR
      let uL := evalRealizedTree chart p M₀ ε l leavesL
      let vR := evalRealizedTree chart p M₀ ε r leavesR
      HasLocalMergeRemainder chart p M₀ ε C l leavesL ∧
        HasLocalMergeRemainder chart p M₀ ε C r leavesR ∧
        ‖M₀ ε sA uL sB vR -
          ((sA.G / (sA.G + sB.G)) • uL + (sB.G / (sA.G + sB.G)) • vR)‖ ≤ C * |ε| ^ 3

@[simp]
theorem hasLocalMergeRemainder_nil {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (chart : (Ω → ℝ) →ₗ[ℝ] E) (p : Ω → ℝ)
    (M₀ : ℝ → CarriedCoeffState Ω → E → CarriedCoeffState Ω → E → E) (ε C : ℝ)
    (leaves : Fin 1 → CarriedCoeffState Ω) :
    HasLocalMergeRemainder chart p M₀ ε C .nil leaves :=
  trivial

@[simp]
theorem hasLocalMergeRemainder_node {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (chart : (Ω → ℝ) →ₗ[ℝ] E) (p : Ω → ℝ)
    (M₀ : ℝ → CarriedCoeffState Ω → E → CarriedCoeffState Ω → E → E) (ε C : ℝ)
    (l r : BinaryTree Unit) (leaves : Fin (l.numLeaves + r.numLeaves) → CarriedCoeffState Ω) :
    HasLocalMergeRemainder chart p M₀ ε C (.node () l r) leaves ↔
      let leavesL := fun i ↦ leaves (Fin.castAdd r.numLeaves i)
      let leavesR := fun j ↦ leaves (Fin.natAdd l.numLeaves j)
      let sA := evalCorrectedTree l leavesL
      let sB := evalCorrectedTree r leavesR
      let uL := evalRealizedTree chart p M₀ ε l leavesL
      let vR := evalRealizedTree chart p M₀ ε r leavesR
      HasLocalMergeRemainder chart p M₀ ε C l leavesL ∧
        HasLocalMergeRemainder chart p M₀ ε C r leavesR ∧
        ‖M₀ ε sA uL sB vR -
          ((sA.G / (sA.G + sB.G)) • uL + (sB.G / (sA.G + sB.G)) • vR)‖ ≤ C * |ε| ^ 3 :=
  Iff.rfl

/-- Inductive propagation of the `O(|ε| ^ 3)` local merge remainder through a binary tree. -/
theorem evalRealizedTree_sub_chart_le {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (chart : (Ω → ℝ) →ₗ[ℝ] E) (p : Ω → ℝ)
    (M₀ : ℝ → CarriedCoeffState Ω → E → CarriedCoeffState Ω → E → E) (ε C : ℝ)
    (T : BinaryTree Unit) (leaves : Fin T.numLeaves → CarriedCoeffState Ω)
    (hRem : HasLocalMergeRemainder chart p M₀ ε C T leaves) :
    ‖evalRealizedTree chart p M₀ ε T leaves -
        chart (correctedChartDensity p ε (evalCorrectedTree T leaves))‖ ≤
      (T.numLeaves - 1 : ℕ) * C * |ε| ^ 3 := by
  induction T with
  | nil =>
      change ‖chart (correctedChartDensity p ε (leaves ⟨0, Nat.zero_lt_one⟩)) -
          chart (correctedChartDensity p ε (leaves ⟨0, Nat.zero_lt_one⟩))‖ ≤
        ((1 - 1 : ℕ) : ℝ) * C * |ε| ^ 3
      simp
  | node u l r ihL ihR =>
      cases u
      let leavesL := fun i ↦ leaves (Fin.castAdd r.numLeaves i)
      let leavesR := fun j ↦ leaves (Fin.natAdd l.numLeaves j)
      set sA := evalCorrectedTree l leavesL
      set sB := evalCorrectedTree r leavesR
      set uL := evalRealizedTree chart p M₀ ε l leavesL
      set vR := evalRealizedTree chart p M₀ ε r leavesR
      set cA := chart (correctedChartDensity p ε sA)
      set cB := chart (correctedChartDensity p ε sB)
      set wA := sA.G / (sA.G + sB.G)
      set wB := sB.G / (sA.G + sB.G)
      obtain ⟨hRemL, hRemR, hStep⟩ :=
        (hasLocalMergeRemainder_node chart p M₀ ε C l r leaves).mp hRem
      have hChartMerge : chart (correctedChartDensity p ε (correctedMerge sA sB)) =
          wA • cA + wB • cB := by
        rw [correctedChartDensity_correctedMerge, map_add, map_smul, map_smul]
      have hDecomp : M₀ ε sA uL sB vR - chart (correctedChartDensity p ε (correctedMerge sA sB)) =
          (M₀ ε sA uL sB vR - (wA • uL + wB • vR)) + (wA • (uL - cA) + wB • (vR - cB)) := by
        rw [hChartMerge, smul_sub, smul_sub]
        abel
      have hwA_le : wA ≤ 1 := by
        rw [div_le_one (add_pos sA.hG sB.hG)]
        linarith [sB.hG]
      have hwB_le : wB ≤ 1 := by
        rw [div_le_one (add_pos sA.hG sB.hG)]
        linarith [sA.hG]
      have hAvg := weightedAvg_nonexpansive sA.hG sB.hG (uL - cA) (vR - cB)
      have hL : wA * ‖uL - cA‖ ≤ (l.numLeaves - 1 : ℕ) * C * |ε| ^ 3 := by
        calc
          wA * ‖uL - cA‖ ≤ 1 * ((l.numLeaves - 1 : ℕ) * C * |ε| ^ 3) :=
            mul_le_mul hwA_le (ihL leavesL hRemL) (norm_nonneg _) zero_le_one
          _ = (l.numLeaves - 1 : ℕ) * C * |ε| ^ 3 := one_mul _
      have hR : wB * ‖vR - cB‖ ≤ (r.numLeaves - 1 : ℕ) * C * |ε| ^ 3 := by
        calc
          wB * ‖vR - cB‖ ≤ 1 * ((r.numLeaves - 1 : ℕ) * C * |ε| ^ 3) :=
            mul_le_mul hwB_le (ihR leavesR hRemR) (norm_nonneg _) zero_le_one
          _ = (r.numLeaves - 1 : ℕ) * C * |ε| ^ 3 := one_mul _
      have hCount : (1 : ℝ) + (l.numLeaves - 1 : ℕ) + (r.numLeaves - 1 : ℕ) =
          ((l.numLeaves + r.numLeaves - 1 : ℕ) : ℝ) := by
        have hl : 1 ≤ l.numLeaves := l.numLeaves_pos
        have hr : 1 ≤ r.numLeaves := r.numLeaves_pos
        have hNat : 1 + (l.numLeaves - 1) + (r.numLeaves - 1) = l.numLeaves + r.numLeaves - 1 := by
          omega
        exact_mod_cast hNat
      change ‖M₀ ε sA uL sB vR - chart (correctedChartDensity p ε (correctedMerge sA sB))‖ ≤
        ((l.numLeaves + r.numLeaves - 1 : ℕ) : ℝ) * C * |ε| ^ 3
      rw [hDecomp]
      calc
        ‖(M₀ ε sA uL sB vR - (wA • uL + wB • vR)) + (wA • (uL - cA) + wB • (vR - cB))‖
            ≤ ‖M₀ ε sA uL sB vR - (wA • uL + wB • vR)‖ +
                ‖wA • (uL - cA) + wB • (vR - cB)‖ := norm_add_le _ _
        _ ≤ C * |ε| ^ 3 + (wA * ‖uL - cA‖ + wB * ‖vR - cB‖) := add_le_add hStep hAvg
        _ ≤ C * |ε| ^ 3 +
              ((l.numLeaves - 1 : ℕ) * C * |ε| ^ 3 + (r.numLeaves - 1 : ℕ) * C * |ε| ^ 3) :=
            add_le_add le_rfl (add_le_add hL hR)
        _ = (1 + (l.numLeaves - 1 : ℕ) + (r.numLeaves - 1 : ℕ)) * C * |ε| ^ 3 := by ring
        _ = ((l.numLeaves + r.numLeaves - 1 : ℕ) : ℝ) * C * |ε| ^ 3 := by rw [hCount]

/-- Any two ordered binary trees with the same ordered leaves whose generated merges satisfy
`HasLocalMergeRemainder` produce finite-`ε` corrected realizations differing by at most
`2 * (T.numLeaves - 1) * C * |ε| ^ 3`. -/
theorem rem_corrected_operator {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (chart : (Ω → ℝ) →ₗ[ℝ] E) (p : Ω → ℝ)
    (M₀ : ℝ → CarriedCoeffState Ω → E → CarriedCoeffState Ω → E → E) (ε C : ℝ)
    {T T' : BinaryTree Unit} (hLeaves : T.numLeaves = T'.numLeaves)
    (leaves : Fin T.numLeaves → CarriedCoeffState Ω)
    (leaves' : Fin T'.numLeaves → CarriedCoeffState Ω)
    (hEq : ∀ i : Fin T.numLeaves, leaves i = leaves' (i.cast hLeaves))
    (hRem : HasLocalMergeRemainder chart p M₀ ε C T leaves)
    (hRem' : HasLocalMergeRemainder chart p M₀ ε C T' leaves') :
    ‖evalRealizedTree chart p M₀ ε T leaves - evalRealizedTree chart p M₀ ε T' leaves'‖ ≤
      2 * (T.numLeaves - 1 : ℕ) * C * |ε| ^ 3 := by
  have hCommon : chart (correctedChartDensity p ε (evalCorrectedTree T leaves)) =
      chart (correctedChartDensity p ε (evalCorrectedTree T' leaves')) := by
    rw [evalCorrectedTree_eq_of_numLeaves_eq hLeaves leaves leaves' hEq]
  set c := chart (correctedChartDensity p ε (evalCorrectedTree T leaves))
  have hBound1 := evalRealizedTree_sub_chart_le chart p M₀ ε C T leaves hRem
  have hBound2 : ‖evalRealizedTree chart p M₀ ε T' leaves' - c‖ ≤
      (T.numLeaves - 1 : ℕ) * C * |ε| ^ 3 := by
    rw [hCommon, hLeaves]
    exact evalRealizedTree_sub_chart_le chart p M₀ ε C T' leaves' hRem'
  calc
    ‖evalRealizedTree chart p M₀ ε T leaves - evalRealizedTree chart p M₀ ε T' leaves'‖
        = ‖(evalRealizedTree chart p M₀ ε T leaves - c) -
              (evalRealizedTree chart p M₀ ε T' leaves' - c)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖evalRealizedTree chart p M₀ ε T leaves - c‖ +
          ‖evalRealizedTree chart p M₀ ε T' leaves' - c‖ := norm_sub_le _ _
    _ ≤ (T.numLeaves - 1 : ℕ) * C * |ε| ^ 3 + (T.numLeaves - 1 : ℕ) * C * |ε| ^ 3 :=
        add_le_add hBound1 hBound2
    _ = 2 * (T.numLeaves - 1 : ℕ) * C * |ε| ^ 3 := by ring

/-- Realized outputs remain inside an invariant local chart subset `S : Set E` and satisfy
`HasLocalMergeRemainder` whenever the leaf chart densities lie in `S` and `M₀ ε` maps `S × S`
back into `S` with `O(|ε| ^ 3)` binary remainder. -/
theorem evalRealizedTree_mem_and_hasLocalMergeRemainder_of_chart {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (chart : (Ω → ℝ) →ₗ[ℝ] E) (p : Ω → ℝ)
    (M₀ : ℝ → CarriedCoeffState Ω → E → CarriedCoeffState Ω → E → E) (ε C : ℝ)
    (S : Set E)
    (hRem : ∀ (sA sB : CarriedCoeffState Ω) (u v : E), u ∈ S → v ∈ S →
      M₀ ε sA u sB v ∈ S ∧
      ‖M₀ ε sA u sB v - ((sA.G / (sA.G + sB.G)) • u + (sB.G / (sA.G + sB.G)) • v)‖ ≤
        C * |ε| ^ 3) :
    ∀ (T : BinaryTree Unit) (leaves : Fin T.numLeaves → CarriedCoeffState Ω),
      (∀ i, chart (correctedChartDensity p ε (leaves i)) ∈ S) →
      evalRealizedTree chart p M₀ ε T leaves ∈ S ∧
        HasLocalMergeRemainder chart p M₀ ε C T leaves
  | .nil, leaves, hS => ⟨hS ⟨0, Nat.zero_lt_one⟩, trivial⟩
  | .node () l r, leaves, hS => by
      obtain ⟨huL, hremL⟩ := evalRealizedTree_mem_and_hasLocalMergeRemainder_of_chart
        chart p M₀ ε C S hRem l _ fun i ↦ hS _
      obtain ⟨hvR, hremR⟩ := evalRealizedTree_mem_and_hasLocalMergeRemainder_of_chart
        chart p M₀ ε C S hRem r _ fun j ↦ hS _
      obtain ⟨hM_in, hM_le⟩ := hRem _ _ _ _ huL hvR
      exact ⟨hM_in, hremL, hremR, hM_le⟩

/-- Invariant-chart version of `evalRealizedTree_sub_chart_le` scoped to `S : Set E`. -/
theorem evalRealizedTree_sub_chart_le_of_chart {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (chart : (Ω → ℝ) →ₗ[ℝ] E) (p : Ω → ℝ)
    (M₀ : ℝ → CarriedCoeffState Ω → E → CarriedCoeffState Ω → E → E) (ε C : ℝ)
    (S : Set E)
    (hRem : ∀ (sA sB : CarriedCoeffState Ω) (u v : E), u ∈ S → v ∈ S →
      M₀ ε sA u sB v ∈ S ∧
      ‖M₀ ε sA u sB v - ((sA.G / (sA.G + sB.G)) • u + (sB.G / (sA.G + sB.G)) • v)‖ ≤
        C * |ε| ^ 3)
    (T : BinaryTree Unit) (leaves : Fin T.numLeaves → CarriedCoeffState Ω)
    (hLeavesS : ∀ i, chart (correctedChartDensity p ε (leaves i)) ∈ S) :
    ‖evalRealizedTree chart p M₀ ε T leaves -
        chart (correctedChartDensity p ε (evalCorrectedTree T leaves))‖ ≤
      (T.numLeaves - 1 : ℕ) * C * |ε| ^ 3 :=
  evalRealizedTree_sub_chart_le chart p M₀ ε C T leaves
    (evalRealizedTree_mem_and_hasLocalMergeRemainder_of_chart
      chart p M₀ ε C S hRem T leaves hLeavesS).2

/-- Invariant-chart version of `rem_corrected_operator` scoped to `S : Set E`. -/
theorem rem_corrected_operator_of_chart {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (chart : (Ω → ℝ) →ₗ[ℝ] E) (p : Ω → ℝ)
    (M₀ : ℝ → CarriedCoeffState Ω → E → CarriedCoeffState Ω → E → E) (ε C : ℝ)
    (S : Set E)
    (hRem : ∀ (sA sB : CarriedCoeffState Ω) (u v : E), u ∈ S → v ∈ S →
      M₀ ε sA u sB v ∈ S ∧
      ‖M₀ ε sA u sB v - ((sA.G / (sA.G + sB.G)) • u + (sB.G / (sA.G + sB.G)) • v)‖ ≤
        C * |ε| ^ 3)
    {T T' : BinaryTree Unit} (hLeaves : T.numLeaves = T'.numLeaves)
    (leaves : Fin T.numLeaves → CarriedCoeffState Ω)
    (leaves' : Fin T'.numLeaves → CarriedCoeffState Ω)
    (hEq : ∀ i : Fin T.numLeaves, leaves i = leaves' (i.cast hLeaves))
    (hLeavesS : ∀ i, chart (correctedChartDensity p ε (leaves i)) ∈ S) :
    ‖evalRealizedTree chart p M₀ ε T leaves - evalRealizedTree chart p M₀ ε T' leaves'‖ ≤
      2 * (T.numLeaves - 1 : ℕ) * C * |ε| ^ 3 := by
  have hLeavesS' : ∀ j, chart (correctedChartDensity p ε (leaves' j)) ∈ S := by
    intro j
    let i : Fin T.numLeaves := j.cast hLeaves.symm
    have hij : leaves i = leaves' j := by
      have hc : i.cast hLeaves = j := Fin.ext rfl
      simpa [hc] using hEq i
    rw [← hij]
    exact hLeavesS i
  exact rem_corrected_operator chart p M₀ ε C hLeaves leaves leaves' hEq
    (evalRealizedTree_mem_and_hasLocalMergeRemainder_of_chart
      chart p M₀ ε C S hRem T leaves hLeavesS).2
    (evalRealizedTree_mem_and_hasLocalMergeRemainder_of_chart
      chart p M₀ ε C S hRem T' leaves' hLeavesS').2

/-! ### Uncorrected `β_f` Bridge to `TreeExpansion` (Lines 555, 1442–1466) -/

/-- Non-averaging second-order offset
`β_f(A, B) = τ(G_A^2, G_B^2; H_A/p, H_B/p)(H_B - H_A)` in the uncorrected square-root
chart (`main.tex` lines 555, 1446–1451). -/
@[expose] noncomputable def betaF {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    (sA sB : CarriedCoeffState Ω) (ω : Ω) : ℝ :=
  tauCoeff μ f p (sA.G ^ 2) (sB.G ^ 2) sA.H sB.H * (sB.H ω - sA.H ω)

@[simp]
theorem betaF_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    (sA sB : CarriedCoeffState Ω) (ω : Ω) :
    betaF μ f p sA sB ω =
      tauCoeff μ f p (sA.G ^ 2) (sB.G ^ 2) sA.H sB.H * (sB.H ω - sA.H ω) :=
  rfl

/-- The first-order component of `affineNormalFormMerge` agrees with `firstOrderMerge` for the
squared weights `sA.G^2, sB.G^2`. -/
theorem affineNormalFormMerge_H_eq_firstOrderMerge {Ω : Type*}
    (β : CarriedCoeffState Ω → CarriedCoeffState Ω → Ω → ℝ)
    (sA sB : CarriedCoeffState Ω) :
    (affineNormalFormMerge β sA sB).H =
      firstOrderMerge (sA.G ^ 2) (sB.G ^ 2) sA.H sB.H := by
  ext ω
  change (sA.G * sA.H ω + sB.G * sB.H ω) / (sA.G + sB.G) = _
  rw [firstOrderMerge_apply, one_sub_leadingRoot (sq_pos_of_pos sA.hG) (sq_pos_of_pos sB.hG),
    leadingRoot_sq_weights sA.hG sB.hG,
    Real.sqrt_sq (le_of_lt sA.hG), Real.sqrt_sq (le_of_lt sB.hG)]
  have hden : sA.G + sB.G ≠ 0 := ne_of_gt (add_pos sA.hG sB.hG)
  field_simp [hden]

/-- Under `β = betaF μ f p`, `affineNormalFormMerge` reproduces `secondOrderMerge` from
`LocalBalancing.lean` (`main.tex` lines 555, 1446–1451). -/
theorem affineNormalFormMerge_betaF_B_eq_secondOrderMerge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ) (sA sB : CarriedCoeffState Ω) :
    (affineNormalFormMerge (betaF μ f p) sA sB).B =
      secondOrderMerge μ f p (sA.G ^ 2) (sB.G ^ 2) sA.H sB.H sA.B sB.B := by
  ext ω
  rw [affineNormalFormMerge_B, betaF_apply, secondOrderMerge_apply,
    one_sub_leadingRoot (sq_pos_of_pos sA.hG) (sq_pos_of_pos sB.hG),
    leadingRoot_sq_weights sA.hG sB.hG,
    Real.sqrt_sq (le_of_lt sA.hG), Real.sqrt_sq (le_of_lt sB.hG)]
  have hden : sA.G + sB.G ≠ 0 := ne_of_gt (add_pos sA.hG sB.hG)
  field_simp [hden]

/-- Subtracting the non-averaging term `betaF` from `secondOrderMerge` yields the corrected
weighted-average update `correctedMerge` (`main.tex` line 1452). -/
theorem secondOrderMerge_sub_betaF_eq_correctedMerge_B {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ) (sA sB : CarriedCoeffState Ω) (ω : Ω) :
    secondOrderMerge μ f p (sA.G ^ 2) (sB.G ^ 2) sA.H sB.H sA.B sB.B ω -
        betaF μ f p sA sB ω =
      (correctedMerge sA sB).B ω := by
  rw [← affineNormalFormMerge_betaF_B_eq_secondOrderMerge, affineNormalFormMerge_B,
    correctedMerge_B]
  ring

/-- Recursive tree evaluation of `affineNormalFormMerge β` over an ordered binary tree. -/
@[expose] noncomputable def evalAffineTree {Ω : Type*}
    (β : CarriedCoeffState Ω → CarriedCoeffState Ω → Ω → ℝ) :
    (T : BinaryTree Unit) → (Fin T.numLeaves → CarriedCoeffState Ω) → CarriedCoeffState Ω
  | .nil, leaves => leaves ⟨0, Nat.zero_lt_succ 0⟩
  | .node () l r, leaves =>
      affineNormalFormMerge β
        (evalAffineTree β l (fun i ↦ leaves (Fin.castAdd r.numLeaves i)))
        (evalAffineTree β r (fun j ↦ leaves (Fin.natAdd l.numLeaves j)))

@[simp]
theorem evalAffineTree_nil {Ω : Type*}
    (β : CarriedCoeffState Ω → CarriedCoeffState Ω → Ω → ℝ)
    (leaves : Fin 1 → CarriedCoeffState Ω) :
    evalAffineTree β .nil leaves = leaves 0 := rfl

@[simp]
theorem evalAffineTree_node {Ω : Type*}
    (β : CarriedCoeffState Ω → CarriedCoeffState Ω → Ω → ℝ)
    (l r : BinaryTree Unit) (leaves : Fin (l.numLeaves + r.numLeaves) → CarriedCoeffState Ω) :
    evalAffineTree β (.node () l r) leaves =
      affineNormalFormMerge β
        (evalAffineTree β l (fun i ↦ leaves (Fin.castAdd r.numLeaves i)))
        (evalAffineTree β r (fun j ↦ leaves (Fin.natAdd l.numLeaves j))) := rfl

/-- `evalAffineTree` with zero offset agrees with `evalCorrectedTree`. -/
theorem evalAffineTree_zero_eq_evalCorrectedTree {Ω : Type*} :
    ∀ (T : BinaryTree Unit) (leaves : Fin T.numLeaves → CarriedCoeffState Ω),
      evalAffineTree (fun _ _ _ ↦ 0) T leaves = evalCorrectedTree T leaves
  | .nil, _ => rfl
  | .node () l r, leaves => by
      dsimp only [evalAffineTree, evalCorrectedTree]
      rw [evalAffineTree_zero_eq_evalCorrectedTree l _,
        evalAffineTree_zero_eq_evalCorrectedTree r _,
        affineNormalFormMerge_zero]

/-- Root weight of `evalAffineTree` equals `subtreeMass`. -/
theorem evalAffineTree_G {Ω : Type*}
    (β : CarriedCoeffState Ω → CarriedCoeffState Ω → Ω → ℝ) :
    ∀ (T : BinaryTree Unit) (leaves : Fin T.numLeaves → CarriedCoeffState Ω),
      (evalAffineTree β T leaves).G = subtreeMass T (fun i ↦ (leaves i).G)
  | .nil, _ => rfl
  | .node () l r, leaves => by
      dsimp only [evalAffineTree, subtreeMass]
      rw [affineNormalFormMerge_G, evalAffineTree_G β l _, evalAffineTree_G β r _]

/-- Root first-order coefficient of `evalAffineTree` equals `subtreeFirstCoeff`. -/
theorem evalAffineTree_H {Ω : Type*}
    (β : CarriedCoeffState Ω → CarriedCoeffState Ω → Ω → ℝ) :
    ∀ (T : BinaryTree Unit) (leaves : Fin T.numLeaves → CarriedCoeffState Ω),
      (evalAffineTree β T leaves).H =
        subtreeFirstCoeff T (fun i ↦ (leaves i).G) (fun i ↦ (leaves i).H)
  | .nil, _ => rfl
  | .node () l r, leaves => by
      dsimp only [evalAffineTree, subtreeFirstCoeff]
      rw [affineNormalFormMerge_H_eq_firstOrderMerge,
        evalAffineTree_G β l _, evalAffineTree_G β r _,
        evalAffineTree_H β l _, evalAffineTree_H β r _]

/-- Root second-order coefficient of `evalAffineTree (betaF μ f p)` equals
`subtreeSecondCoeff μ f p`. -/
theorem evalAffineTree_betaF_B {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ) :
    ∀ (T : BinaryTree Unit) (leaves : Fin T.numLeaves → CarriedCoeffState Ω),
      (evalAffineTree (betaF μ f p) T leaves).B =
        subtreeSecondCoeff μ f p T (fun i ↦ (leaves i).G) (fun i ↦ (leaves i).H)
          (fun i ↦ (leaves i).B)
  | .nil, _ => rfl
  | .node () l r, leaves => by
      dsimp only [evalAffineTree, subtreeSecondCoeff]
      rw [affineNormalFormMerge_betaF_B_eq_secondOrderMerge,
        evalAffineTree_G (betaF μ f p) l _, evalAffineTree_G (betaF μ f p) r _,
        evalAffineTree_H (betaF μ f p) l _, evalAffineTree_H (betaF μ f p) r _,
        evalAffineTree_betaF_B μ f p l _, evalAffineTree_betaF_B μ f p r _]

/-- For any three adjacent subtrees `A, B, C` with subtree carried states `sA, sB, sC`, the
elementary rotation coboundary `δβ_f(sA, sB, sC)` equals `rotationCurvature μ f p A B C`
(`main.tex` lines 1432–1453). -/
theorem rotationCoboundary_betaF_eq_rotationCurvature {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    (A B C : BinaryTree Unit) {n : ℕ}
    (hnL : ((A △ B) △ C).numLeaves = n) (hnR : (A △ (B △ C)).numLeaves = n)
    (leaves : Fin n → CarriedCoeffState Ω) (ω : Ω) :
    let leavesA := fun i ↦
      leaves (Fin.cast hnL (Fin.castAdd C.numLeaves (Fin.castAdd B.numLeaves i)))
    let leavesB := fun j ↦
      leaves (Fin.cast hnL (Fin.castAdd C.numLeaves (Fin.natAdd A.numLeaves j)))
    let leavesC := fun k ↦
      leaves (Fin.cast hnL (Fin.natAdd (A △ B).numLeaves k))
    let sA := evalAffineTree (betaF μ f p) A leavesA
    let sB := evalAffineTree (betaF μ f p) B leavesB
    let sC := evalAffineTree (betaF μ f p) C leavesC
    rotationCoboundary (betaF μ f p) sA sB sC ω =
      rotationCurvature μ f p A B C hnL hnR
        (fun i ↦ (leaves i).G) (fun i ↦ (leaves i).H) (fun i ↦ (leaves i).B) ω := by
  intro leavesA leavesB leavesC sA sB sC
  rw [← affineNormalForm_sub_eq_rotationCoboundary (betaF μ f p) sA sB sC ω]
  have hL : affineNormalFormMerge (betaF μ f p) (affineNormalFormMerge (betaF μ f p) sA sB) sC =
      evalAffineTree (betaF μ f p) ((A △ B) △ C) (fun i ↦ leaves (Fin.cast hnL i)) := rfl
  have hR_leavesB :
      evalAffineTree (betaF μ f p) B (fun j ↦ leaves
        (Fin.cast hnR (Fin.natAdd A.numLeaves (Fin.castAdd C.numLeaves j)))) = sB := by
    dsimp only [sB, leavesB]
    refine congrArg (evalAffineTree (betaF μ f p) B) (funext fun j ↦ congrArg leaves (Fin.ext ?_))
    rfl
  have hR_leavesC :
      evalAffineTree (betaF μ f p) C (fun k ↦ leaves
        (Fin.cast hnR (Fin.natAdd A.numLeaves (Fin.natAdd B.numLeaves k)))) = sC := by
    dsimp only [sC, leavesC]
    refine congrArg (evalAffineTree (betaF μ f p) C) (funext fun k ↦ congrArg leaves (Fin.ext ?_))
    change A.numLeaves + (B.numLeaves + k.val) = (A.numLeaves + B.numLeaves) + k.val
    omega
  have hR_leavesA :
      evalAffineTree (betaF μ f p) A
        (fun i ↦ leaves (Fin.cast hnR (Fin.castAdd (B △ C).numLeaves i))) = sA := by
    dsimp only [sA, leavesA]
    refine congrArg (evalAffineTree (betaF μ f p) A) (funext fun i ↦ congrArg leaves (Fin.ext ?_))
    rfl
  have hR : affineNormalFormMerge (betaF μ f p) sA (affineNormalFormMerge (betaF μ f p) sB sC) =
      evalAffineTree (betaF μ f p) (A △ (B △ C)) (fun i ↦ leaves (Fin.cast hnR i)) := by
    dsimp only [evalAffineTree]
    rw [hR_leavesA, hR_leavesB, hR_leavesC]
  rw [hL, hR, evalAffineTree_betaF_B, evalAffineTree_betaF_B]
  rfl

/-- Three-leaf specialization (`A = B = C = .nil`) of
`rotationCoboundary_betaF_eq_rotationCurvature`. -/
theorem rotationCoboundary_betaF_nil_eq_rotationCurvature {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ) (sA sB sC : CarriedCoeffState Ω) (ω : Ω) :
    let leaves : Fin 3 → CarriedCoeffState Ω := ![sA, sB, sC]
    rotationCoboundary (betaF μ f p) sA sB sC ω =
      rotationCurvature μ f p .nil .nil .nil rfl rfl
        (fun i ↦ (leaves i).G) (fun i ↦ (leaves i).H) (fun i ↦ (leaves i).B) ω := by
  intro leaves
  exact rotationCoboundary_betaF_eq_rotationCurvature μ f p .nil .nil .nil rfl rfl leaves ω

/-! ### Chart Regularity and Density Validity (`main.tex` lines 548–549, 1466) -/

/-- Bounded `p`-ratios propagate through `correctedMerge`. -/
theorem correctedMerge_pInfBounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : Ω → ℝ} (hp : ProbDensity μ p) {sA sB : CarriedCoeffState Ω}
    (hHA : PInfBounded μ p sA.H) (hHB : PInfBounded μ p sB.H)
    (hBA : PInfBounded μ p sA.B) (hBB : PInfBounded μ p sB.B) :
    PInfBounded μ p (correctedMerge sA sB).H ∧ PInfBounded μ p (correctedMerge sA sB).B := by
  have hH_eq : (correctedMerge sA sB).H =
      fun ω ↦ (sA.G / (sA.G + sB.G)) * sA.H ω + (sB.G / (sA.G + sB.G)) * sB.H ω := by
    ext ω; rw [correctedMerge_H]; ring
  have hB_eq : (correctedMerge sA sB).B =
      fun ω ↦ (sA.G / (sA.G + sB.G)) * sA.B ω + (sB.G / (sA.G + sB.G)) * sB.B ω := by
    ext ω; rw [correctedMerge_B]; ring
  rw [hH_eq, hB_eq]
  exact ⟨(hHA.smul hp _).add hp (hHB.smul hp _), (hBA.smul hp _).add hp (hBB.smul hp _)⟩

/-- Bounded `p`-ratios propagate through `evalCorrectedTree`. -/
theorem evalCorrectedTree_pInfBounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : Ω → ℝ} (hp : ProbDensity μ p) :
    ∀ (T : BinaryTree Unit) (leaves : Fin T.numLeaves → CarriedCoeffState Ω),
      (∀ i, PInfBounded μ p (leaves i).H) → (∀ i, PInfBounded μ p (leaves i).B) →
      PInfBounded μ p (evalCorrectedTree T leaves).H ∧
        PInfBounded μ p (evalCorrectedTree T leaves).B
  | .nil, _, hH, hB => ⟨hH ⟨0, Nat.zero_lt_succ 0⟩, hB ⟨0, Nat.zero_lt_succ 0⟩⟩
  | .node () l r, leaves, hH, hB => by
      obtain ⟨hHL, hBL⟩ := evalCorrectedTree_pInfBounded hp l _
        (fun i ↦ hH _) (fun i ↦ hB _)
      obtain ⟨hHR, hBR⟩ := evalCorrectedTree_pInfBounded hp r _
        (fun j ↦ hH _) (fun j ↦ hB _)
      dsimp only [evalCorrectedTree]
      exact correctedMerge_pInfBounded hp hHL hHR hBL hBR

/-- Zero-mass preservation across `evalCorrectedTree`. -/
theorem evalCorrectedTree_integral_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : Ω → ℝ} (hp : ProbDensity μ p) :
    ∀ (T : BinaryTree Unit) (leaves : Fin T.numLeaves → CarriedCoeffState Ω),
      (∀ i, PInfBounded μ p (leaves i).H) → (∀ i, PInfBounded μ p (leaves i).B) →
      (∀ i, ∫ ω, (leaves i).H ω ∂μ = 0) → (∀ i, ∫ ω, (leaves i).B ω ∂μ = 0) →
      (∫ ω, (evalCorrectedTree T leaves).H ω ∂μ = 0) ∧
        (∫ ω, (evalCorrectedTree T leaves).B ω ∂μ = 0)
  | .nil, _, _, _, hH0, hB0 => ⟨hH0 ⟨0, Nat.zero_lt_succ 0⟩, hB0 ⟨0, Nat.zero_lt_succ 0⟩⟩
  | .node () l r, leaves, hH, hB, hH0, hB0 => by
      obtain ⟨hHL_b, hBL_b⟩ := evalCorrectedTree_pInfBounded hp l _
        (fun i ↦ hH _) (fun i ↦ hB _)
      obtain ⟨hHR_b, hBR_b⟩ := evalCorrectedTree_pInfBounded hp r _
        (fun j ↦ hH _) (fun j ↦ hB _)
      obtain ⟨hHL_0, hBL_0⟩ := evalCorrectedTree_integral_zero hp l _
        (fun i ↦ hH _) (fun i ↦ hB _) (fun i ↦ hH0 _) (fun i ↦ hB0 _)
      obtain ⟨hHR_0, hBR_0⟩ := evalCorrectedTree_integral_zero hp r _
        (fun j ↦ hH _) (fun j ↦ hB _) (fun j ↦ hH0 _) (fun j ↦ hB0 _)
      dsimp only [evalCorrectedTree]
      exact ⟨integral_correctedMerge_H_eq_zero (hHL_b.integrable hp) (hHR_b.integrable hp)
          hHL_0 hHR_0,
        integral_correctedMerge_B_eq_zero (hBL_b.integrable hp) (hBR_b.integrable hp)
          hBL_0 hBR_0⟩

/-- A chart-admissible `CarriedCoeffState` induces a `LocalChartPerturbation` via
`correctedChartDensity p ε s = p + ε s.H + ε^2 s.B`. -/
theorem correctedChartDensity_localChartPerturbation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : Ω → ℝ} (hp : ProbDensity μ p) (s : CarriedCoeffState Ω)
    (hH_b : PInfBounded μ p s.H) (hB_b : PInfBounded μ p s.B)
    (hH_0 : ∫ ω, s.H ω ∂μ = 0) (hB_0 : ∫ ω, s.B ω ∂μ = 0) :
    LocalChartPerturbation μ p s.H s.B (fun ε ↦ correctedChartDensity p ε s) := by
  have hp' := (probDensity_iff μ p).mp hp
  have hH' := (pInfBounded_iff μ p s.H).mp hH_b
  have hB' := (pInfBounded_iff μ p s.B).mp hB_b
  rw [localChartPerturbation_iff, pInfLittleO2_iff]
  have hrem0 : ∀ ε ω, correctedChartDensity p ε s ω - (p ω + ε * s.H ω + ε ^ 2 * s.B ω) = 0 :=
    fun ε ω ↦ by simp [correctedChartDensity_apply]
  refine ⟨hH_b, hB_b, hH_0, hB_0,
    fun ε ↦ (hp'.1.add (measurable_const.mul hH'.1)).add (measurable_const.mul hB'.1),
    Filter.Eventually.of_forall fun ε ↦ ?_, ?_⟩
  · simp_rw [hrem0]; exact PInfBounded.zero μ p
  · have hnorm0 : (fun ε : ℝ ↦ pInfNorm μ p (fun ω ↦
        correctedChartDensity p ε s ω - (p ω + ε * s.H ω + ε ^ 2 * s.B ω))) = fun _ ↦ 0 := by
      ext ε; simp_rw [hrem0]; rw [pInfNorm_def]; simp
    rw [hnorm0]; exact Asymptotics.isLittleO_zero _ _

/-- For a chart-admissible state `s` (`H/p, B/p ∈ L^∞`, `∫ H = ∫ B = 0`), `p + ε H + ε^2 B` is
a genuine strictly positive probability density for all sufficiently small `|ε|` (`main.tex` lines
548–549, 1466). -/
theorem correctedChartDensity_probDensity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : Ω → ℝ} (hp : ProbDensity μ p) (s : CarriedCoeffState Ω)
    (hH_b : PInfBounded μ p s.H) (hB_b : PInfBounded μ p s.B)
    (hH_0 : ∫ ω, s.H ω ∂μ = 0) (hB_0 : ∫ ω, s.B ω ∂μ = 0) :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      Measurable (correctedChartDensity p ε s) ∧
        (∀ᵐ ω ∂μ, 0 < correctedChartDensity p ε s ω) ∧
        Integrable (correctedChartDensity p ε s) μ ∧
        ∫ ω, correctedChartDensity p ε s ω ∂μ = 1 := by
  have hp' := (probDensity_iff μ p).mp hp
  have hH' := (pInfBounded_iff μ p s.H).mp hH_b
  have hB' := (pInfBounded_iff μ p s.B).mp hB_b
  set M := pInfNorm μ p s.H + pInfNorm μ p s.B + 1
  have hM : 0 < M := by linarith [pInfNorm_nonneg μ p s.H, pInfNorm_nonneg μ p s.B]
  have hε_small : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| ≤ min 1 (1 / (2 * M)) := by
    have h := Metric.ball_mem_nhds (0 : ℝ)
      (lt_min zero_lt_one (div_pos one_pos (mul_pos two_pos hM)))
    filter_upwards [h] with ε hε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
    exact le_of_lt hε
  filter_upwards [hε_small] with ε hε
  have hε1 : |ε| ≤ 1 := hε.trans (min_le_left _ _)
  have hεM : M * |ε| ≤ 1 / 2 := by
    calc M * |ε| ≤ M * (1 / (2 * M)) :=
          mul_le_mul_of_nonneg_left (hε.trans (min_le_right _ _)) (le_of_lt hM)
      _ = 1 / 2 := by field_simp [ne_of_gt hM]
  have hmeas : Measurable (correctedChartDensity p ε s) :=
    (hp'.1.add (measurable_const.mul hH'.1)).add (measurable_const.mul hB'.1)
  have hint : Integrable (correctedChartDensity p ε s) μ :=
    (hp'.2.2.1.add ((hH_b.integrable hp).const_mul ε)).add ((hB_b.integrable hp).const_mul (ε ^ 2))
  have hint1 : ∫ ω, correctedChartDensity p ε s ω ∂μ = 1 := by
    have hfn : ∀ ω, correctedChartDensity p ε s ω = (p ω + ε * s.H ω) + ε ^ 2 * s.B ω :=
      fun _ ↦ rfl
    simp_rw [hfn]
    rw [integral_add (hp'.2.2.1.fun_add ((hH_b.integrable hp).const_mul ε))
        ((hB_b.integrable hp).const_mul (ε ^ 2)),
      integral_add hp'.2.2.1 ((hH_b.integrable hp).const_mul ε),
      integral_const_mul, integral_const_mul, hp'.2.2.2, hH_0, hB_0]
    ring
  have hpos : ∀ᵐ ω ∂μ, 0 < correctedChartDensity p ε s ω := by
    filter_upwards [hH_b.ae_le hp, hB_b.ae_le hp] with ω hωH hωB
    have hpω : 0 < p ω := hp'.2.1 ω
    have hε2 : ε ^ 2 ≤ |ε| := by
      rw [← sq_abs]; nlinarith [abs_nonneg ε]
    have hdev : |ε * s.H ω + ε ^ 2 * s.B ω| ≤ (1 / 2) * p ω := by
      calc |ε * s.H ω + ε ^ 2 * s.B ω|
          ≤ |ε * s.H ω| + |ε ^ 2 * s.B ω| := abs_add_le _ _
        _ = |ε| * |s.H ω| + ε ^ 2 * |s.B ω| := by
            rw [abs_mul, abs_mul, abs_pow, sq_abs]
        _ ≤ |ε| * (pInfNorm μ p s.H * p ω) + |ε| * (pInfNorm μ p s.B * p ω) := by
            refine add_le_add (mul_le_mul_of_nonneg_left hωH (abs_nonneg ε)) ?_
            exact mul_le_mul hε2 hωB (abs_nonneg _) (abs_nonneg ε)
        _ ≤ M * |ε| * p ω := by
            have hle : (pInfNorm μ p s.H + pInfNorm μ p s.B) ≤ M := by dsimp [M]; linarith
            nlinarith [abs_nonneg ε, hpω]
        _ ≤ (1 / 2) * p ω := mul_le_mul_of_nonneg_right hεM (le_of_lt hpω)
    have hneg := (abs_le.mp hdev).1
    rw [correctedChartDensity_apply]
    linarith
  exact ⟨hmeas, hpos, hint, hint1⟩

/-- When `f'''(1) = 0`, the uncorrected tree second-order coefficient agrees with
`evalCorrectedTree` on all leaf states. -/
theorem evalCorrectedTree_eq_subtreeSecondCoeff_of_thirdDeriv_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f : ℝ → ℝ} (hf3 : thirdDerivAtOne f = 0) (p : Ω → ℝ)
    (T : BinaryTree Unit) (leaves : Fin T.numLeaves → CarriedCoeffState Ω) (ω : Ω) :
    (evalCorrectedTree T leaves).B ω =
      subtreeSecondCoeff μ f p T (fun i ↦ (leaves i).G) (fun i ↦ (leaves i).H)
        (fun i ↦ (leaves i).B) ω := by
  rw [evalCorrectedTree_B]
  exact (subtreeSecondCoeff_eq_weighted_avg_of_thirdDeriv_zero μ hf3 p T
    (fun i ↦ (leaves i).hG) _ _ ω).symm

/-! ### Non-Degenerate Three-State Witness Instantiation -/

/-- Three-state leaf `CarriedCoeffState`s `(1, h_i, 0)` from Section 6. -/
@[expose] noncomputable def threeStateCarriedLeaves (α : ℝ) :
    Fin 3 → CarriedCoeffState (Fin 3) := fun i ↦
  { G := threeStateWeights i
    H := threeStateDir α i
    B := threeStateZeroSecond i
    hG := zero_lt_one }

/-- On `threeStateCarriedLeaves α`, the corrected root state is identically zero at second order
and independent of the tree bracketing, whereas `rotationCoboundary (betaF ...)` equals the
nonzero three-state curvature `-(3 α^2 / 4) (f'''(1) / f''(1)) (1, 0, -1)`. -/
theorem threeState_corrected_vs_coboundary {f : ℝ → ℝ} (hf2 : secondDerivAtOne f ≠ 0)
    {α : ℝ} (hα : α ≠ 0) (hf3 : thirdDerivAtOne f ≠ 0) :
    let leaves := threeStateCarriedLeaves α
    (evalCorrectedTree treeLeft3.1 leaves).B = (fun _ ↦ 0) ∧
      (evalCorrectedTree treeRight3.1 leaves).B = (fun _ ↦ 0) ∧
      (∀ ω : Fin 3, rotationCoboundary (betaF Measure.count f threeStateRef)
          (leaves 0) (leaves 1) (leaves 2) ω =
        -(3 * α ^ 2 / 4) * (thirdDerivAtOne f / secondDerivAtOne f) *
          threeStateContrast ω) ∧
      rotationCoboundary (betaF Measure.count f threeStateRef) (leaves 0) (leaves 1) (leaves 2) ≠
        0 := by
  intro leaves
  have hB0 : ∀ (T : BinaryTree Unit) (hT : T.numLeaves = 3) (ω : Fin 3),
      (evalCorrectedTree T (fun i ↦ leaves (Fin.cast hT i))).B ω = 0 := by
    intro T hT ω
    rw [evalCorrectedTree_B]
    have hz : ∀ i, (leaves (Fin.cast hT i)).B ω = 0 := fun _ ↦ rfl
    simp [hz]
  have hcurv : ∀ ω : Fin 3,
      rotationCoboundary (betaF Measure.count f threeStateRef) (leaves 0) (leaves 1) (leaves 2) ω =
        -(3 * α ^ 2 / 4) * (thirdDerivAtOne f / secondDerivAtOne f) * threeStateContrast ω := by
    intro ω
    rw [rotationCoboundary_betaF_nil_eq_rotationCurvature]
    have heq : rotationCurvature Measure.count f threeStateRef .nil .nil .nil rfl rfl
        (fun i ↦ (![leaves 0, leaves 1, leaves 2] i).G)
        (fun i ↦ (![leaves 0, leaves 1, leaves 2] i).H)
        (fun i ↦ (![leaves 0, leaves 1, leaves 2] i).B) ω =
        rotationCurvature Measure.count f threeStateRef .nil .nil .nil rfl rfl
          threeStateWeights (threeStateDir α) threeStateZeroSecond ω := by
      congr 1
      · funext i; fin_cases i <;> rfl
      · funext i; fin_cases i <;> rfl
      · funext i; fin_cases i <;> rfl
    rw [heq]
    exact threeStateRotationCurvature_eq hf2 hα ω
  refine ⟨funext (hB0 treeLeft3.1 treeLeft3.2), funext (hB0 treeRight3.1 treeRight3.2),
    hcurv, fun hzero ↦ ?_⟩
  have h0 := congrFun hzero 0
  rw [hcurv 0] at h0
  have hne : -(3 * α ^ 2 / 4) * (thirdDerivAtOne f / secondDerivAtOne f) ≠ 0 := by
    have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
    exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) (div_ne_zero hf3 hf2)
  exact hne (by simpa [threeStateContrast_apply] using h0)

end

end Papers.arxiv_2608_01420
