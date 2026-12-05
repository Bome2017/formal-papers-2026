module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Murari, Erik Jansson, Chris Budd OBE,
   and Carola-Bibiane Schönlieb, "Learning piecewise-smooth dynamical systems", arXiv:2608.19785,
   https://arxiv.org/abs/2608.19785. Original paper copyright (c) 2026 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.JumpRelu
public import Mathlib.Algebra.Module.Submodule.Defs
public import Papers.arxiv_2608_19785.PiecewiseSystems

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Geometry-Preserving Neural Architecture, Cell Indicators, and Vector Space Closure

Formalizes Section 4.2 (`lem:closure-basic`, `def:FP`, `prop:no-new-jumps`, `prop:FP-linear`,
time-independent and extended Fourier time-feature remarks) and Appendix B of Davide Murari, Erik
Jansson, Chris Budd OBE, and Carola-Bibiane Schönlieb, *Learning piecewise-smooth dynamical
systems* (`arXiv:2608.19785`, dated `2026-08-20`), including exact open-cell indicator
`JumpANN` networks on all of `ℝ^d` under `IsPartitionCover`.

## Main declarations

- **Closure lemma (`lem:closure-basic`)**:
  `Papers.arxiv_2608_19785.closure_basic_jumpANN`,
  `Papers.arxiv_2608_19785.closure_basic_reluANN`.
- **Polyhedral switching stack and cell indicators**:
  `Papers.arxiv_2608_19785.totalDim`,
  `Papers.arxiv_2608_19785.cellIndexEquiv`,
  `Papers.arxiv_2608_19785.stackedMatrix`,
  `Papers.arxiv_2608_19785.stackedRhs`,
  `Papers.arxiv_2608_19785.stackedMargin`,
  `Papers.arxiv_2608_19785.switchingCode`,
  `Papers.arxiv_2608_19785.switchingSet`,
  `Papers.arxiv_2608_19785.blockProj`,
  `Papers.arxiv_2608_19785.cellIndicatorANN`,
  `Papers.arxiv_2608_19785.realize_cellIndicatorANN_switchingCode`,
  `Papers.arxiv_2608_19785.realize_cellIndicatorANN_eq_closure_indicator`,
  `Papers.arxiv_2608_19785.exactCellIndicatorANN`,
  `Papers.arxiv_2608_19785.realize_exactCellIndicatorANN_switchingCode`,
  `Papers.arxiv_2608_19785.eventuallyEq_switchingCode_of_notMem`,
  `Papers.arxiv_2608_19785.isLocallyConstant_switchingCode`.
- **Geometry-preserving class (`def:FP`, `prop:no-new-jumps`, `prop:FP-linear`)**:
  `Papers.arxiv_2608_19785.IsGeomPreserving`,
  `Papers.arxiv_2608_19785.evalGeomPreserving`,
  `Papers.arxiv_2608_19785.geomPreservingSubmodule`,
  `Papers.arxiv_2608_19785.isGeomPreserving_continuousOn`,
  `Papers.arxiv_2608_19785.isGeomPreserving_timeIndep`,
  `Papers.arxiv_2608_19785.fourierTimeFeatures`,
  `Papers.arxiv_2608_19785.extendedFeatureMap_continuousOn`,
  `Papers.arxiv_2608_19785.fourierFeatureMap_continuousOn`.

## Source correspondence

From `arXiv:2608.19785` (`arXiv:2608.19785`, dated `2026-08-20`):
- `\label{eq:heaviJump-note}`, `\label{lem:closure-basic}`
  (`mainArxiv.tex:648-672`, `appendix.tex:57-59`): `closure_basic_jumpANN`,
  `closure_basic_reluANN` (built on `PaperLib.NumericalAnalysis.NeuralNetwork.JumpRelu` and
  `Operations`).
- Stacked margin and switching code (`mainArxiv.tex:675-693`): `totalDim`, `stackedMatrix`,
  `stackedRhs`, `stackedMargin`, `switchingCode`, `switchingSet`,
  `isLocallyConstant_switchingCode`.
- `\label{def:FP}` (`mainArxiv.tex:694-708`): `IsGeomPreserving`, `evalGeomPreserving`.
- Time-independent remark (`mainArxiv.tex:709-711`): `isGeomPreserving_timeIndep`.
- `\label{prop:no-new-jumps}` (`mainArxiv.tex:712-717`): `isGeomPreserving_continuousOn`.
- `\label{prop:FP-linear}` (`mainArxiv.tex:719-722`, `appendix.tex:61-69`):
  `geomPreservingSubmodule`.
- Cell indicator networks (`mainArxiv.tex:784-788`): `blockProj`, `cellIndicatorANN`,
  `realize_cellIndicatorANN_switchingCode`, `exactCellIndicatorANN`,
  `realize_exactCellIndicatorANN_switchingCode`.
- Extended continuous time-feature spaces remark (`mainArxiv.tex:834-862`):
  `fourierTimeFeatures`, `extendedFeatureMap_continuousOn`, `fourierFeatureMap_continuousOn`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_19785

open Filter MeasureTheory NeuralNetwork Set
open scoped Topology

/-! ### 1. Basic Closure Properties (`lem:closure-basic`) -/

section ClosureBasic

/-- **Closure under scalar multiplication, linear combinations, and parallel concatenation for
jump-ReLU networks** (`lem:closure-basic`, `mainArxiv.tex:670-672`, `appendix.tex:57-59`). -/
theorem closure_basic_jumpANN {d₁ d₂ : ℕ} :
    (∀ (r : ℝ) (Φ : JumpANN) (hin : Φ.inDim = d₁) (hout : Φ.outDim = d₂),
      ∃ (Ψ : JumpANN) (hin' : Ψ.inDim = d₁) (hout' : Ψ.outDim = d₂),
        ∀ x, Ψ.realizeAt hin' hout' x = r • Φ.realizeAt hin hout x) ∧
    (∀ {n : ℕ} (c : Fin n → ℝ) (Φ : Fin n → JumpANN)
      (hin : ∀ k, (Φ k).inDim = d₁) (hout : ∀ k, (Φ k).outDim = d₂),
      ∃ (Ψ : JumpANN) (hin' : Ψ.inDim = d₁) (hout' : Ψ.outDim = d₂),
        ∀ x, Ψ.realizeAt hin' hout' x = ∑ k, c k • (Φ k).realizeAt (hin k) (hout k) x) ∧
    (∀ {d₁' d₂' : ℕ} (Φ₁ Φ₂ : JumpANN) (hin₁ : Φ₁.inDim = d₁) (hout₁ : Φ₁.outDim = d₂)
      (hin₂ : Φ₂.inDim = d₁') (hout₂ : Φ₂.outDim = d₂'),
      ∃ (Ψ : JumpANN) (hin' : Ψ.inDim = d₁ + d₁') (hout' : Ψ.outDim = d₂ + d₂'),
        ∀ x₁ x₂, Ψ.realizeAt hin' hout' (Fin.append x₁ x₂) =
          Fin.append (Φ₁.realizeAt hin₁ hout₁ x₁) (Φ₂.realizeAt hin₂ hout₂ x₂)) := by
  refine ⟨fun r Φ hin hout ↦ ⟨JumpANN.scalarMul r Φ, hin, hout, fun x ↦
      JumpANN.realizeAt_scalarMul r Φ hin hout x⟩,
    fun c Φ hin hout ↦ ⟨JumpANN.linearComb d₂ d₁ c Φ hin hout, rfl, rfl, fun x ↦
      JumpANN.realize_linearComb d₂ d₁ c Φ hin hout x⟩,
    fun Φ₁ Φ₂ hin₁ hout₁ hin₂ hout₂ ↦ ?_⟩
  subst hin₁; subst hout₁; subst hin₂; subst hout₂
  exact ⟨Φ₁.parallel₂ Φ₂, rfl, rfl, fun x₁ x₂ ↦ JumpANN.realize_parallel₂ Φ₁ Φ₂ x₁ x₂⟩

/-- **Closure under scalar multiplication, linear combinations, and parallel concatenation for
standard ReLU networks** (`lem:closure-basic`, `mainArxiv.tex:670-672`, `appendix.tex:57-59`). -/
theorem closure_basic_reluANN {d₁ d₂ : ℕ} :
    (∀ (r : ℝ) (Φ : ANN) (hin : Φ.inDim = d₁) (hout : Φ.outDim = d₂),
      ∃ (Ψ : ANN) (hin' : Ψ.inDim = d₁) (hout' : Ψ.outDim = d₂),
        ∀ x, Ψ.realizeAt relu hin' hout' x = r • Φ.realizeAt relu hin hout x) ∧
    (∀ {n : ℕ} (c : Fin n → ℝ) (Φ : Fin n → ANN)
      (hin : ∀ k, (Φ k).inDim = d₁) (hout : ∀ k, (Φ k).outDim = d₂),
      ∃ (Ψ : ANN) (hin' : Ψ.inDim = d₁) (hout' : Ψ.outDim = d₂),
        ∀ x, Ψ.realizeAt relu hin' hout' x = ∑ k, c k • (Φ k).realizeAt relu (hin k) (hout k) x) ∧
    (∀ {d₁' d₂' : ℕ} (Φ₁ Φ₂ : ANN) (hin₁ : Φ₁.inDim = d₁) (hout₁ : Φ₁.outDim = d₂)
      (hin₂ : Φ₂.inDim = d₁') (hout₂ : Φ₂.outDim = d₂'),
      ∃ (Ψ : ANN) (hin' : Ψ.inDim = d₁ + d₁') (hout' : Ψ.outDim = d₂ + d₂'),
        ∀ x₁ x₂, Ψ.realizeAt relu hin' hout' (Fin.append x₁ x₂) =
          Fin.append (Φ₁.realizeAt relu hin₁ hout₁ x₁) (Φ₂.realizeAt relu hin₂ hout₂ x₂)) := by
  refine ⟨fun r Φ hin hout ↦ ⟨ANN.scalarMul r Φ, hin, hout, fun x ↦
      ANN.realizeAt_scalarMul r Φ relu hin hout x⟩,
    fun c Φ hin hout ↦ ⟨ANN.linearCombRelu d₂ d₁ c Φ hin hout, rfl, rfl, fun x ↦
      ANN.realize_linearCombRelu d₂ d₁ c Φ hin hout x⟩,
    fun Φ₁ Φ₂ hin₁ hout₁ hin₂ hout₂ ↦ ?_⟩
  subst hin₁; subst hout₁; subst hin₂; subst hout₂
  exact ⟨Φ₁.parallel₂Relu Φ₂, rfl, rfl, fun x₁ x₂ ↦ ANN.realize_parallel₂Relu Φ₁ Φ₂ x₁ x₂⟩

end ClosureBasic

/-! ### 2. Polyhedral Switching Stack and Cell Indicator Networks -/

section SwitchingStack

/-- Total number of linear inequality constraints `d_P = ∑ k, m_k` of a polyhedral partition. -/
def totalDim {d K : ℕ} (P : PolyhedralPartition d K) : ℕ :=
  ∑ k : Fin K, (P.cells k).numConstraints

/-- Equivalence between `(k : Fin K) × Fin (P.cells k).numConstraints` and `Fin (totalDim P)`. -/
noncomputable def cellIndexEquiv {d K : ℕ} (P : PolyhedralPartition d K) :
    ((k : Fin K) × Fin (P.cells k).numConstraints) ≃ Fin (totalDim P) :=
  Fintype.equivFinOfCardEq (by simp [totalDim])

/-- Vertically stacked constraint matrix `A_P ∈ ℝ^{d_P × d}` (`mainArxiv.tex:679`). -/
noncomputable def stackedMatrix {d K : ℕ} (P : PolyhedralPartition d K) :
    Matrix (Fin (totalDim P)) (Fin d) ℝ :=
  Matrix.of fun ℓ j ↦
    let kr := (cellIndexEquiv P).symm ℓ
    (P.cells kr.1).coeffMatrix kr.2 j

/-- Vertically stacked right-hand side vector `b_P ∈ ℝ^{d_P}` (`mainArxiv.tex:681`). -/
noncomputable def stackedRhs {d K : ℕ} (P : PolyhedralPartition d K) : Fin (totalDim P) → ℝ :=
  fun ℓ ↦
    let kr := (cellIndexEquiv P).symm ℓ
    (P.cells kr.1).rhs kr.2

/-- Stacked affine margin map `T_P(x) = b_P - A_P x ∈ ℝ^{d_P}` (`mainArxiv.tex:683`). -/
noncomputable def stackedMargin {d K : ℕ} (P : PolyhedralPartition d K) (x : Fin d → ℝ) :
    Fin (totalDim P) → ℝ :=
  stackedRhs P - (stackedMatrix P).mulVec x

lemma stackedMargin_def {d K : ℕ} (P : PolyhedralPartition d K) (x : Fin d → ℝ) :
    stackedMargin P x = stackedRhs P - (stackedMatrix P).mulVec x := rfl

lemma stackedMargin_apply_equiv {d K : ℕ} (P : PolyhedralPartition d K) (x : Fin d → ℝ)
    (k : Fin K) (r : Fin (P.cells k).numConstraints) :
    stackedMargin P x (cellIndexEquiv P ⟨k, r⟩) =
      (P.cells k).rhs r - (P.cells k).coeffMatrix.mulVec x r := by
  simp only [stackedMargin_def, stackedRhs, stackedMatrix, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Pi.sub_apply]
  generalize h : (cellIndexEquiv P).symm (cellIndexEquiv P ⟨k, r⟩) = kr
  rw [Equiv.symm_apply_apply] at h
  subst h
  rfl

/-- Each coordinate of `stackedMargin P` is continuous on `Fin d → ℝ`. -/
theorem continuous_stackedMargin {d K : ℕ} (P : PolyhedralPartition d K) :
    Continuous (stackedMargin P) := by
  refine continuous_pi fun ℓ ↦ ?_
  change Continuous fun x : Fin d → ℝ ↦
    stackedRhs P ℓ - ∑ j : Fin d, stackedMatrix P ℓ j * x j
  fun_prop

/-- Binary switching code `z_P(x) = H(T_P(x)) ∈ {0, 1}^{d_P}` (`mainArxiv.tex:685`). -/
noncomputable def switchingCode {d K : ℕ} (P : PolyhedralPartition d K) (x : Fin d → ℝ) :
    Fin (totalDim P) → ℝ :=
  multidimAct heaviside (stackedMargin P x)

lemma switchingCode_def {d K : ℕ} (P : PolyhedralPartition d K) (x : Fin d → ℝ) :
    switchingCode P x = multidimAct heaviside (stackedMargin P x) := rfl

@[simp, grind =]
lemma switchingCode_apply {d K : ℕ} (P : PolyhedralPartition d K) (x : Fin d → ℝ)
    (ℓ : Fin (totalDim P)) :
    switchingCode P x ℓ = heaviside (stackedMargin P x ℓ) := rfl

/-- Every entry of `switchingCode P x` belongs to `{0, 1}`. -/
lemma switchingCode_eq_zero_or_one {d K : ℕ} (P : PolyhedralPartition d K) (x : Fin d → ℝ)
    (ℓ : Fin (totalDim P)) :
    switchingCode P x ℓ = 0 ∨ switchingCode P x ℓ = 1 :=
  heaviside_eq_zero_or_one _

/-- Prescribed switching set `Γ_P = ⋃ ℓ, {x | (T_P(x))_ℓ = 0}` (`mainArxiv.tex:687-690`). -/
def switchingSet {d K : ℕ} (P : PolyhedralPartition d K) : Set (Fin d → ℝ) :=
  {x | ∃ ℓ : Fin (totalDim P), stackedMargin P x ℓ = 0}

@[simp, grind =]
lemma mem_switchingSet_iff {d K : ℕ} {P : PolyhedralPartition d K} {x : Fin d → ℝ} :
    x ∈ switchingSet P ↔ ∃ ℓ : Fin (totalDim P), stackedMargin P x ℓ = 0 := Iff.rfl

/-- Cell membership in terms of `stackedMargin P x`: `x ∈ P_k` iff every constraint margin of
cell `k` is strictly positive. -/
theorem mem_cell_iff_forall_stackedMargin_pos {d K : ℕ} (P : PolyhedralPartition d K) (k : Fin K)
    (x : Fin d → ℝ) :
    x ∈ (P.cells k).region ↔
      ∀ r : Fin (P.cells k).numConstraints,
        0 < stackedMargin P x (cellIndexEquiv P ⟨k, r⟩) := by
  rw [PolyhedralCell.mem_region_iff]
  refine forall_congr' fun r ↦ ?_
  rw [stackedMargin_apply_equiv, sub_pos]

/-- Away from `Γ_P`, `z_P` is locally equal to its value at `x₀` (`mainArxiv.tex:692`). -/
theorem eventuallyEq_switchingCode_of_notMem {d K : ℕ} (P : PolyhedralPartition d K)
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∉ switchingSet P) :
    switchingCode P =ᶠ[nhds x₀] fun _ ↦ switchingCode P x₀ := by
  have hne : ∀ ℓ : Fin (totalDim P), stackedMargin P x₀ ℓ ≠ 0 := by
    intro ℓ h0
    exact hx₀ ⟨ℓ, h0⟩
  have heach : ∀ ℓ : Fin (totalDim P),
      ∀ᶠ x in nhds x₀, switchingCode P x ℓ = switchingCode P x₀ ℓ := by
    intro ℓ
    have hcont : ContinuousAt (fun x ↦ stackedMargin P x ℓ) x₀ :=
      ((continuous_apply ℓ).comp (continuous_stackedMargin P)).continuousAt
    exact (eventuallyEq_const_heaviside_of_ne_zero (hne ℓ)).comp_tendsto hcont.tendsto
  have hall : ∀ᶠ x in nhds x₀, ∀ ℓ : Fin (totalDim P),
      switchingCode P x ℓ = switchingCode P x₀ ℓ :=
    Filter.eventually_all.mpr heach
  filter_upwards [hall] with x hx
  exact funext hx

/-- `switchingCode P` restricts to a locally constant map on `(switchingSet P)ᶜ`. -/
theorem isLocallyConstant_switchingCode {d K : ℕ} (P : PolyhedralPartition d K) :
    IsLocallyConstant (fun x : {x : Fin d → ℝ | x ∉ switchingSet P} ↦ switchingCode P x.1) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  rw [nhds_subtype]
  exact (eventuallyEq_switchingCode_of_notMem P x.2).comap Subtype.val

/-- Coordinate block projection matrix `Π_k : ℝ^{d_P} → ℝ^{m_k}` (`mainArxiv.tex:784-786`). -/
noncomputable def blockProj {d K : ℕ} (P : PolyhedralPartition d K) (k : Fin K) :
    Matrix (Fin (P.cells k).numConstraints) (Fin (totalDim P)) ℝ :=
  Matrix.of fun r ℓ ↦ if ℓ = cellIndexEquiv P ⟨k, r⟩ then 1 else 0

/-- Action of the block projection matrix `Π_k`: extracts cell `k`'s entries from `v`. -/
@[simp, grind =]
theorem blockProj_mulVec {d K : ℕ} (P : PolyhedralPartition d K) (k : Fin K)
    (v : Fin (totalDim P) → ℝ) (r : Fin (P.cells k).numConstraints) :
    (blockProj P k).mulVec v r = v (cellIndexEquiv P ⟨k, r⟩) := by
  simp [blockProj, Matrix.mulVec, dotProduct]

/-- Identity `Π_k T_P(x) = b_k - A_k x` (`mainArxiv.tex:786`). -/
theorem blockProj_mulVec_stackedMargin {d K : ℕ} (P : PolyhedralPartition d K) (k : Fin K)
    (x : Fin d → ℝ) :
    (blockProj P k).mulVec (stackedMargin P x) =
      (P.cells k).rhs - (P.cells k).coeffMatrix.mulVec x := by
  ext r
  rw [blockProj_mulVec, stackedMargin_apply_equiv, Pi.sub_apply]

/-- Indicator jump-ReLU network `χ_k(z) = H(1_{m_k}^T Π_k z - m_k + 1/2) ∈ F_{ReLU_J}^{d_P, 1}`
(`mainArxiv.tex:788`). -/
noncomputable def cellIndicatorANN {d K : ℕ} (P : PolyhedralPartition d K) (k : Fin K) :
    JumpANN :=
  let W : Matrix (Fin 1) (Fin (totalDim P)) ℝ :=
    Matrix.of fun _ ℓ ↦ ∑ r : Fin (P.cells k).numConstraints, blockProj P k r ℓ
  let B : Fin 1 → ℝ := fun _ ↦ -((P.cells k).numConstraints : ℝ) + 1 / 2
  (JumpANN.heavisideANN 1).comp (JumpANN.affineANN W B)
    ((JumpANN.inDim_heavisideANN 1).trans (JumpANN.outDim_affineANN W B).symm)

@[simp, grind =]
lemma inDim_cellIndicatorANN {d K : ℕ} (P : PolyhedralPartition d K) (k : Fin K) :
    (cellIndicatorANN P k).inDim = totalDim P := rfl

@[simp, grind =]
lemma outDim_cellIndicatorANN {d K : ℕ} (P : PolyhedralPartition d K) (k : Fin K) :
    (cellIndicatorANN P k).outDim = 1 := rfl

/-- Realization formula for `cellIndicatorANN P k`. -/
theorem realize_cellIndicatorANN_apply {d K : ℕ} (P : PolyhedralPartition d K) (k : Fin K)
    (z : Fin (totalDim P) → ℝ) :
    (cellIndicatorANN P k).realizeAt (inDim_cellIndicatorANN P k)
        (outDim_cellIndicatorANN P k) z 0 =
      heaviside
        ((∑ r : Fin (P.cells k).numConstraints, (blockProj P k).mulVec z r) -
          ((P.cells k).numConstraints : ℝ) + 1 / 2) := by
  dsimp only [cellIndicatorANN]
  rw [JumpANN.realizeAt_comp _ _ _ (JumpANN.inDim_affineANN _ _) (JumpANN.outDim_affineANN _ _)
    (JumpANN.inDim_heavisideANN 1) (JumpANN.outDim_heavisideANN 1)]
  have h1 : (JumpANN.heavisideANN 1).realizeAt (JumpANN.inDim_heavisideANN 1)
      (JumpANN.outDim_heavisideANN 1) = (JumpANN.heavisideANN 1).realize := rfl
  have h2 : (JumpANN.affineANN (Matrix.of fun (_ : Fin 1) (ℓ : Fin (totalDim P)) ↦
        ∑ r : Fin (P.cells k).numConstraints, blockProj P k r ℓ)
      (fun _ ↦ -((P.cells k).numConstraints : ℝ) + 1 / 2)).realizeAt
        (JumpANN.inDim_affineANN _ _) (JumpANN.outDim_affineANN _ _) z =
      (JumpANN.affineANN (Matrix.of fun (_ : Fin 1) (ℓ : Fin (totalDim P)) ↦
        ∑ r : Fin (P.cells k).numConstraints, blockProj P k r ℓ)
      (fun _ ↦ -((P.cells k).numConstraints : ℝ) + 1 / 2)).realize z := rfl
  rw [h1, h2]
  simp only [JumpANN.realize_heavisideANN, JumpANN.realize_affineANN, multidimAct_apply,
    Pi.add_apply]
  congr 1
  have hdot : (Matrix.of fun (_ : Fin 1) (ℓ : Fin (totalDim P)) ↦
        ∑ r : Fin (P.cells k).numConstraints, blockProj P k r ℓ).mulVec z 0 =
      ∑ r : Fin (P.cells k).numConstraints, (blockProj P k).mulVec z r := by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    calc ∑ ℓ : Fin (totalDim P),
          (∑ r : Fin (P.cells k).numConstraints, blockProj P k r ℓ) * z ℓ
        = ∑ ℓ : Fin (totalDim P),
            ∑ r : Fin (P.cells k).numConstraints, blockProj P k r ℓ * z ℓ := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_mul _ _ _
      _ = ∑ r : Fin (P.cells k).numConstraints,
            ∑ ℓ : Fin (totalDim P), blockProj P k r ℓ * z ℓ := Finset.sum_comm
  rw [hdot]
  ring

/-- Off `Γ_P`, `cellIndicatorANN P k` evaluated on `z_P(x)` equals the indicator `1_{P_k}(x)`
(`mainArxiv.tex:788`). -/
theorem realize_cellIndicatorANN_switchingCode {d K : ℕ} (P : PolyhedralPartition d K) (k : Fin K)
    {x : Fin d → ℝ} (hx : x ∉ switchingSet P) :
    (cellIndicatorANN P k).realizeAt (inDim_cellIndicatorANN P k)
        (outDim_cellIndicatorANN P k) (switchingCode P x) 0 =
      (P.cells k).region.indicator (fun _ ↦ (1 : ℝ)) x := by
  classical
  rw [realize_cellIndicatorANN_apply]
  simp_rw [blockProj_mulVec, switchingCode_apply]
  by_cases hmem : x ∈ (P.cells k).region
  · rw [Set.indicator_apply]
    simp only [hmem, ↓reduceIte]
    have hpos := (mem_cell_iff_forall_stackedMargin_pos P k x).mp hmem
    have hsum : (∑ r : Fin (P.cells k).numConstraints,
        heaviside (stackedMargin P x (cellIndexEquiv P ⟨k, r⟩))) =
        ((P.cells k).numConstraints : ℝ) := by
      have h1 : ∀ r : Fin (P.cells k).numConstraints,
          heaviside (stackedMargin P x (cellIndexEquiv P ⟨k, r⟩)) = 1 :=
        fun r ↦ heaviside_of_nonneg (hpos r).le
      simp [h1]
    rw [hsum, sub_self, zero_add]
    exact heaviside_of_nonneg (by norm_num)
  · rw [Set.indicator_apply]
    simp only [hmem, ↓reduceIte]
    have hnot : ∃ r₀ : Fin (P.cells k).numConstraints,
        stackedMargin P x (cellIndexEquiv P ⟨k, r₀⟩) ≤ 0 := by
      rw [mem_cell_iff_forall_stackedMargin_pos] at hmem
      push Not at hmem
      exact hmem
    obtain ⟨r₀, hr₀⟩ := hnot
    have hne : stackedMargin P x (cellIndexEquiv P ⟨k, r₀⟩) ≠ 0 :=
      fun h0 ↦ hx ⟨cellIndexEquiv P ⟨k, r₀⟩, h0⟩
    have hr₀_neg : stackedMargin P x (cellIndexEquiv P ⟨k, r₀⟩) < 0 :=
      lt_of_le_of_ne hr₀ hne
    have hzero : heaviside (stackedMargin P x (cellIndexEquiv P ⟨k, r₀⟩)) = 0 :=
      heaviside_of_neg hr₀_neg
    have hle_sum :
        (∑ r : Fin (P.cells k).numConstraints,
          heaviside (stackedMargin P x (cellIndexEquiv P ⟨k, r⟩))) ≤
          ((P.cells k).numConstraints : ℝ) - 1 := by
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (P.cells k).numConstraints))
        (fun r ↦ heaviside (stackedMargin P x (cellIndexEquiv P ⟨k, r⟩))) (Finset.mem_univ r₀)
      have hrest : (∑ r ∈ Finset.univ.erase r₀,
          heaviside (stackedMargin P x (cellIndexEquiv P ⟨k, r⟩))) ≤
          (((Finset.univ.erase r₀).card : ℕ) : ℝ) := by
        calc ∑ r ∈ Finset.univ.erase r₀,
              heaviside (stackedMargin P x (cellIndexEquiv P ⟨k, r⟩))
            ≤ ∑ _r ∈ Finset.univ.erase r₀, (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ heaviside_le_one _
          _ = (((Finset.univ.erase r₀).card : ℕ) : ℝ) := by simp
      have hcard : (Finset.univ.erase r₀).card + 1 = (P.cells k).numConstraints := by
        simpa [Finset.card_fin] using Finset.card_erase_add_one (Finset.mem_univ r₀)
      have hcard_r : (((Finset.univ.erase r₀).card : ℕ) : ℝ) =
          ((P.cells k).numConstraints : ℝ) - 1 := by
        have : ((Finset.univ.erase r₀).card : ℝ) + 1 = ((P.cells k).numConstraints : ℝ) := by
          exact_mod_cast hcard
        linarith
      linarith [hsplit, hzero, hrest, hcard_r]
    exact heaviside_of_neg (by linarith)

/-- Everywhere on `ℝ^d`, for any nonempty cell `P_k`, `cellIndicatorANN P k` evaluated on
`z_P(x)` equals the indicator of the closed cell `closure P_k`. -/
theorem realize_cellIndicatorANN_eq_closure_indicator {d K : ℕ} (P : PolyhedralPartition d K)
    (k : Fin K) (hne : (P.cells k).region.Nonempty) (x : Fin d → ℝ) :
    (cellIndicatorANN P k).realizeAt (inDim_cellIndicatorANN P k)
        (outDim_cellIndicatorANN P k) (switchingCode P x) 0 =
      (closure (P.cells k).region).indicator (fun _ ↦ (1 : ℝ)) x := by
  classical
  rw [realize_cellIndicatorANN_apply]
  simp_rw [blockProj_mulVec, switchingCode_apply]
  by_cases hmem : x ∈ closure (P.cells k).region
  · rw [Set.indicator_apply]
    simp only [hmem, ↓reduceIte]
    have hle := (PolyhedralCell.mem_closure_region_iff hne).mp hmem
    have hsum : (∑ r : Fin (P.cells k).numConstraints,
        heaviside (stackedMargin P x (cellIndexEquiv P ⟨k, r⟩))) =
        ((P.cells k).numConstraints : ℝ) := by
      have h1 : ∀ r : Fin (P.cells k).numConstraints,
          heaviside (stackedMargin P x (cellIndexEquiv P ⟨k, r⟩)) = 1 := fun r ↦ by
        rw [stackedMargin_apply_equiv]
        exact heaviside_of_nonneg (sub_nonneg.mpr (hle r))
      simp [h1]
    rw [hsum, sub_self, zero_add]
    exact heaviside_of_nonneg (by norm_num)
  · rw [Set.indicator_apply]
    simp only [hmem, ↓reduceIte]
    have hnot : ∃ r₀ : Fin (P.cells k).numConstraints,
        (P.cells k).rhs r₀ < (P.cells k).coeffMatrix.mulVec x r₀ := by
      rw [PolyhedralCell.mem_closure_region_iff hne] at hmem
      push Not at hmem
      exact hmem
    obtain ⟨r₀, hr₀⟩ := hnot
    have hr₀_neg : stackedMargin P x (cellIndexEquiv P ⟨k, r₀⟩) < 0 := by
      rw [stackedMargin_apply_equiv]
      linarith
    have hzero : heaviside (stackedMargin P x (cellIndexEquiv P ⟨k, r₀⟩)) = 0 :=
      heaviside_of_neg hr₀_neg
    have hle_sum :
        (∑ r : Fin (P.cells k).numConstraints,
          heaviside (stackedMargin P x (cellIndexEquiv P ⟨k, r⟩))) ≤
          ((P.cells k).numConstraints : ℝ) - 1 := by
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (P.cells k).numConstraints))
        (fun r ↦ heaviside (stackedMargin P x (cellIndexEquiv P ⟨k, r⟩))) (Finset.mem_univ r₀)
      have hrest : (∑ r ∈ Finset.univ.erase r₀,
          heaviside (stackedMargin P x (cellIndexEquiv P ⟨k, r⟩))) ≤
          (((Finset.univ.erase r₀).card : ℕ) : ℝ) := by
        calc ∑ r ∈ Finset.univ.erase r₀,
              heaviside (stackedMargin P x (cellIndexEquiv P ⟨k, r⟩))
            ≤ ∑ _r ∈ Finset.univ.erase r₀, (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ heaviside_le_one _
          _ = (((Finset.univ.erase r₀).card : ℕ) : ℝ) := by simp
      have hcard : (Finset.univ.erase r₀).card + 1 = (P.cells k).numConstraints := by
        simpa [Finset.card_fin] using Finset.card_erase_add_one (Finset.mem_univ r₀)
      have hcard_r : (((Finset.univ.erase r₀).card : ℕ) : ℝ) =
          ((P.cells k).numConstraints : ℝ) - 1 := by
        have : ((Finset.univ.erase r₀).card : ℝ) + 1 = ((P.cells k).numConstraints : ℝ) := by
          exact_mod_cast hcard
        linarith
      linarith [hsplit, hzero, hrest, hcard_r]
    exact heaviside_of_neg (by linarith)

private lemma exists_two_closures_of_not_mem_iUnion {d K : ℕ} {P : PolyhedralPartition d K}
    (hP : IsPartitionCover P) {x : Fin d → ℝ}
    (hx : x ∉ ⋃ k : Fin K, (P.cells k).region) :
    ∃ j₁ j₂ : Fin K, j₁ ≠ j₂ ∧
      x ∈ closure (P.cells j₁).region ∧ x ∈ closure (P.cells j₂).region := by
  have hcov : x ∈ ⋃ k : Fin K, closure (P.cells k).region := by rw [hP.2]; trivial
  obtain ⟨j₁, hj₁⟩ := Set.mem_iUnion.mp hcov
  have hne₁ : (P.cells j₁).region.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, closure_empty] at hj₁
    exact hj₁
  have hx_not₁ : x ∉ (P.cells j₁).region := fun h ↦ hx (Set.mem_iUnion.mpr ⟨j₁, h⟩)
  rw [PolyhedralCell.mem_region_iff] at hx_not₁
  push Not at hx_not₁
  obtain ⟨r, hr⟩ := hx_not₁
  let a : Fin d → ℝ := fun i ↦ (P.cells j₁).coeffMatrix r i
  have ha_pos : 0 < a ⬝ᵥ a := by
    obtain ⟨z₀, hz₀⟩ := hne₁
    have hlt : a ⬝ᵥ z₀ < a ⬝ᵥ x :=
      lt_of_lt_of_le (PolyhedralCell.mem_region_iff.mp hz₀ r) hr
    have ha_ne : a ≠ 0 := fun h0 ↦ by simp [h0] at hlt
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha_ne
    have hterm : 0 < a i₀ * a i₀ := mul_self_pos.mpr hi₀
    have hsum_le : a i₀ * a i₀ ≤ ∑ i : Fin d, a i * a i :=
      Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (a i)) (Finset.mem_univ i₀)
    exact lt_of_lt_of_le hterm hsum_le
  let seq : ℕ → Fin d → ℝ := fun n ↦ x + ((1 : ℝ) / ((n : ℝ) + 1)) • a
  have hseq_tendsto : Tendsto seq atTop (nhds x) := by
    have hzero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using tendsto_const_nhds.add (hzero.smul_const a)
  have hseq_not₁ : ∀ n : ℕ, seq n ∉ closure (P.cells j₁).region := fun n hmem ↦ by
    have hle := (PolyhedralCell.mem_closure_region_iff hne₁).mp hmem r
    have hmul : (P.cells j₁).coeffMatrix.mulVec (seq n) r =
        a ⬝ᵥ x + ((1 : ℝ) / ((n : ℝ) + 1)) * (a ⬝ᵥ a) := by
      simp only [seq, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      rfl
    have hpos_step : 0 < ((1 : ℝ) / ((n : ℝ) + 1)) * (a ⬝ᵥ a) := by positivity
    have hge : (P.cells j₁).rhs r ≤ a ⬝ᵥ x := hr
    linarith
  have hex_freq : ∃ j₂ : Fin K, ∃ᶠ n in atTop, seq n ∈ closure (P.cells j₂).region := by
    by_contra hall
    push Not at hall
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr hall)
    have hmemN : seq N ∈ ⋃ k : Fin K, closure (P.cells k).region := by rw [hP.2]; trivial
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmemN
    exact hN N le_rfl k hk
  obtain ⟨j₂, hfreq⟩ := hex_freq
  have hne_j : j₁ ≠ j₂ := by
    rintro rfl
    obtain ⟨n, hn⟩ := hfreq.exists
    exact hseq_not₁ n hn
  have hj₂ : x ∈ closure (P.cells j₂).region :=
    isClosed_closure.mem_of_frequently_of_tendsto hfreq hseq_tendsto
  exact ⟨j₁, j₂, hne_j, hj₁, hj₂⟩

/-- Exact open-cell indicator `JumpANN` for cell `k` of a polyhedral partition `P`: for every
`P` satisfying `IsPartitionCover P`, evaluates to `1_{P_k}(x)` at **every** `x : Fin d → ℝ`,
including points on the switching boundary `Γ_P`. -/
noncomputable def exactCellIndicatorANN {d K : ℕ} (P : PolyhedralPartition d K) (k : Fin K) :
    JumpANN := by
  classical
  exact if (P.cells k).region.Nonempty then
    let c : Fin K → ℝ := fun j ↦ if j ≠ k ∧ (P.cells j).region.Nonempty then -1 else 0
    let comb : JumpANN :=
      JumpANN.linearComb 1 (totalDim P) c (cellIndicatorANN P)
        (fun j ↦ inDim_cellIndicatorANN P j) (fun j ↦ outDim_cellIndicatorANN P j)
    let shifted : JumpANN :=
      (JumpANN.vectorANN ![(1 / 2 : ℝ)]).comp comb
        ((JumpANN.inDim_vectorANN _).trans (JumpANN.outDim_linearComb _ _ _ _ _ _).symm)
    (JumpANN.heavisideANN 1).comp shifted
      ((JumpANN.inDim_heavisideANN 1).trans
        ((JumpANN.outDim_comp _ _ _).trans (JumpANN.outDim_vectorANN _)).symm)
  else
    JumpANN.affineANN (0 : Matrix (Fin 1) (Fin (totalDim P)) ℝ) 0

@[simp, grind =]
lemma inDim_exactCellIndicatorANN {d K : ℕ} (P : PolyhedralPartition d K) (k : Fin K) :
    (exactCellIndicatorANN P k).inDim = totalDim P := by
  classical
  unfold exactCellIndicatorANN
  split_ifs
  · exact (JumpANN.inDim_comp _ _ _).trans
      ((JumpANN.inDim_comp _ _ _).trans (JumpANN.inDim_linearComb _ _ _ _ _ _))
  · exact JumpANN.inDim_affineANN _ _

@[simp, grind =]
lemma outDim_exactCellIndicatorANN {d K : ℕ} (P : PolyhedralPartition d K) (k : Fin K) :
    (exactCellIndicatorANN P k).outDim = 1 := by
  classical
  unfold exactCellIndicatorANN
  split_ifs
  · exact (JumpANN.outDim_comp _ _ _).trans (JumpANN.outDim_heavisideANN 1)
  · exact JumpANN.outDim_affineANN _ _

private lemma realizeAt_eq_of_eq {Φ Ψ : JumpANN} {m n : ℕ} (h : Φ = Ψ)
    (hi₁ : Φ.inDim = m) (ho₁ : Φ.outDim = n) (hi₂ : Ψ.inDim = m) (ho₂ : Ψ.outDim = n)
    (v : Fin m → ℝ) :
    Φ.realizeAt hi₁ ho₁ v = Ψ.realizeAt hi₂ ho₂ v := by
  subst h; rfl

/-- Under `IsPartitionCover P`, `exactCellIndicatorANN P k` evaluated on `z_P(x)` equals
`1_{P_k}(x)` at **every** point `x : Fin d → ℝ`, including points on `Γ_P`. -/
theorem realize_exactCellIndicatorANN_switchingCode {d K : ℕ} {P : PolyhedralPartition d K}
    (hP : IsPartitionCover P) (k : Fin K) (x : Fin d → ℝ) :
    (exactCellIndicatorANN P k).realizeAt (inDim_exactCellIndicatorANN P k)
        (outDim_exactCellIndicatorANN P k) (switchingCode P x) 0 =
      (P.cells k).region.indicator (fun _ ↦ (1 : ℝ)) x := by
  classical
  by_cases hne : (P.cells k).region.Nonempty
  · let c : Fin K → ℝ := fun j ↦ if j ≠ k ∧ (P.cells j).region.Nonempty then -1 else 0
    let comb : JumpANN :=
      JumpANN.linearComb 1 (totalDim P) c (cellIndicatorANN P)
        (fun j ↦ inDim_cellIndicatorANN P j) (fun j ↦ outDim_cellIndicatorANN P j)
    have hcomb_in : comb.inDim = totalDim P := JumpANN.inDim_linearComb _ _ _ _ _ _
    have hcomb_out : comb.outDim = 1 := JumpANN.outDim_linearComb _ _ _ _ _ _
    have hvec_in : (JumpANN.vectorANN ![(1 / 2 : ℝ)]).inDim = 1 := JumpANN.inDim_vectorANN _
    have hvec_out : (JumpANN.vectorANN ![(1 / 2 : ℝ)]).outDim = 1 := JumpANN.outDim_vectorANN _
    let shifted : JumpANN :=
      (JumpANN.vectorANN ![(1 / 2 : ℝ)]).comp comb (hvec_in.trans hcomb_out.symm)
    have hshifted_in : shifted.inDim = totalDim P := (JumpANN.inDim_comp _ _ _).trans hcomb_in
    have hshifted_out : shifted.outDim = 1 := (JumpANN.outDim_comp _ _ _).trans hvec_out
    have hheav_in : (JumpANN.heavisideANN 1).inDim = 1 := JumpANN.inDim_heavisideANN 1
    have hheav_out : (JumpANN.heavisideANN 1).outDim = 1 := JumpANN.outDim_heavisideANN 1
    let full : JumpANN := (JumpANN.heavisideANN 1).comp shifted (hheav_in.trans hshifted_out.symm)
    have hfull_in : full.inDim = totalDim P := (JumpANN.inDim_comp _ _ _).trans hshifted_in
    have hfull_out : full.outDim = 1 := (JumpANN.outDim_comp _ _ _).trans hheav_out
    have hdef : exactCellIndicatorANN P k = full := by
      unfold exactCellIndicatorANN
      simp only [hne, ↓reduceIte]
      rfl
    have heval :
        (exactCellIndicatorANN P k).realizeAt (inDim_exactCellIndicatorANN P k)
            (outDim_exactCellIndicatorANN P k) (switchingCode P x) 0 =
          heaviside
            ((∑ j : Fin K,
                c j * (cellIndicatorANN P j).realizeAt (inDim_cellIndicatorANN P j)
                  (outDim_cellIndicatorANN P j) (switchingCode P x) 0) + 1 / 2) := by
      have h1 : (exactCellIndicatorANN P k).realizeAt (inDim_exactCellIndicatorANN P k)
            (outDim_exactCellIndicatorANN P k) (switchingCode P x) 0 =
          full.realizeAt hfull_in hfull_out (switchingCode P x) 0 :=
        congrFun (realizeAt_eq_of_eq hdef _ _ hfull_in hfull_out (switchingCode P x)) 0
      rw [h1]
      dsimp only [full]
      rw [JumpANN.realizeAt_comp _ _ _ hshifted_in hshifted_out hheav_in hheav_out]
      have hheav : ∀ v : Fin 1 → ℝ,
          (JumpANN.heavisideANN 1).realizeAt hheav_in hheav_out v 0 = heaviside (v 0) := fun v ↦ by
        simp [JumpANN.realize_heavisideANN, multidimAct_apply]
      rw [hheav]
      congr 1
      dsimp only [shifted]
      rw [JumpANN.realizeAt_comp _ _ _ hcomb_in hcomb_out hvec_in hvec_out]
      have hvec : ∀ v : Fin 1 → ℝ,
          (JumpANN.vectorANN ![(1 / 2 : ℝ)]).realizeAt hvec_in hvec_out v 0 = v 0 + 1 / 2 :=
        fun v ↦ by simp [JumpANN.realize_vectorANN]
      rw [hvec]
      congr 1
      have hcomb_eval : comb.realizeAt hcomb_in hcomb_out (switchingCode P x) =
          comb.realize (switchingCode P x) :=
        JumpANN.realizeAt_rfl comb (switchingCode P x)
      rw [hcomb_eval]
      dsimp only [comb]
      rw [JumpANN.realize_linearComb, Finset.sum_apply]
      simp [Pi.smul_apply, smul_eq_mul]
    rw [heval]
    have hterm_eq : ∀ j : Fin K,
        c j * (cellIndicatorANN P j).realizeAt (inDim_cellIndicatorANN P j)
            (outDim_cellIndicatorANN P j) (switchingCode P x) 0 =
          if j ≠ k ∧ (P.cells j).region.Nonempty then
            -(closure (P.cells j).region).indicator (fun _ ↦ (1 : ℝ)) x
          else 0 := fun j ↦ by
      dsimp only [c]
      split_ifs with hj
      · rw [realize_cellIndicatorANN_eq_closure_indicator P j hj.2 x]; ring
      · rw [zero_mul]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm_eq j]
    by_cases hmem : x ∈ (P.cells k).region
    · rw [Set.indicator_of_mem hmem]
      have hzero : ∀ j : Fin K,
          (if j ≠ k ∧ (P.cells j).region.Nonempty then
            -(closure (P.cells j).region).indicator (fun _ ↦ (1 : ℝ)) x
          else 0) = 0 := fun j ↦ by
        split_ifs with hj
        · have hdisj : Disjoint (P.cells k).region (closure (P.cells j).region) :=
            (hP.1 hj.1.symm).closure_right (P.cells k).isOpen_region
          have hnot : x ∉ closure (P.cells j).region := Set.disjoint_left.mp hdisj hmem
          rw [Set.indicator_of_notMem hnot, neg_zero]
        · rfl
      rw [Finset.sum_eq_zero fun j _ ↦ hzero j, zero_add]
      exact heaviside_of_nonneg (by norm_num)
    · rw [Set.indicator_of_notMem hmem]
      have hex_other : ∃ j₀ : Fin K, j₀ ≠ k ∧ (P.cells j₀).region.Nonempty ∧
          x ∈ closure (P.cells j₀).region := by
        by_cases hu : x ∈ ⋃ j : Fin K, (P.cells j).region
        · obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hu
          exact ⟨j₀, fun h ↦ hmem (h ▸ hj₀), ⟨x, hj₀⟩, subset_closure hj₀⟩
        · obtain ⟨j₁, j₂, hne12, h1, h2⟩ := exists_two_closures_of_not_mem_iUnion hP hu
          by_cases h1k : j₁ = k
          · have h2k : j₂ ≠ k := fun h ↦ hne12 (h1k.trans h.symm)
            have hne₂ : (P.cells j₂).region.Nonempty := by
              by_contra hemp
              rw [Set.not_nonempty_iff_eq_empty] at hemp
              rw [hemp, closure_empty] at h2; exact h2
            exact ⟨j₂, h2k, hne₂, h2⟩
          · have hne₁ : (P.cells j₁).region.Nonempty := by
              by_contra hemp
              rw [Set.not_nonempty_iff_eq_empty] at hemp
              rw [hemp, closure_empty] at h1; exact h1
            exact ⟨j₁, h1k, hne₁, h1⟩
      obtain ⟨j₀, hj₀_ne, hj₀_nonempty, hj₀_mem⟩ := hex_other
      have hnonpos : ∀ j : Fin K,
          (if j ≠ k ∧ (P.cells j).region.Nonempty then
            -(closure (P.cells j).region).indicator (fun _ ↦ (1 : ℝ)) x
          else 0) ≤ 0 := fun j ↦ by
        split_ifs
        · rw [Set.indicator_apply]
          split_ifs <;> norm_num
        · exact le_rfl
      have hj₀_val :
          (if j₀ ≠ k ∧ (P.cells j₀).region.Nonempty then
            -(closure (P.cells j₀).region).indicator (fun _ ↦ (1 : ℝ)) x
          else 0) = -1 := by
        simp [hj₀_ne, hj₀_nonempty, Set.indicator_of_mem hj₀_mem]
      have hsum_le :
          (∑ j : Fin K, if j ≠ k ∧ (P.cells j).region.Nonempty then
            -(closure (P.cells j).region).indicator (fun _ ↦ (1 : ℝ)) x
          else 0) ≤ -1 := by
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin K))
          (fun j ↦ if j ≠ k ∧ (P.cells j).region.Nonempty then
            -(closure (P.cells j).region).indicator (fun _ ↦ (1 : ℝ)) x
          else 0) (Finset.mem_univ j₀)
        have hrest :
            (∑ j ∈ Finset.univ.erase j₀, if j ≠ k ∧ (P.cells j).region.Nonempty then
              -(closure (P.cells j).region).indicator (fun _ ↦ (1 : ℝ)) x
            else 0) ≤ 0 := Finset.sum_nonpos fun j _ ↦ hnonpos j
        linarith
      exact heaviside_of_neg (by linarith)
  · have hemp : (P.cells k).region = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hemp, Set.indicator_empty]
    have hdef : exactCellIndicatorANN P k =
        JumpANN.affineANN (0 : Matrix (Fin 1) (Fin (totalDim P)) ℝ) 0 := by
      unfold exactCellIndicatorANN; simp only [hne, ↓reduceIte]
    have h1 : (exactCellIndicatorANN P k).realizeAt (inDim_exactCellIndicatorANN P k)
          (outDim_exactCellIndicatorANN P k) (switchingCode P x) 0 =
        (JumpANN.affineANN (0 : Matrix (Fin 1) (Fin (totalDim P)) ℝ) 0).realizeAt
          (JumpANN.inDim_affineANN _ _) (JumpANN.outDim_affineANN _ _) (switchingCode P x) 0 :=
      congrFun (realizeAt_eq_of_eq hdef _ _ (JumpANN.inDim_affineANN _ _)
        (JumpANN.outDim_affineANN _ _) (switchingCode P x)) 0
    rw [h1]
    simp [JumpANN.realize_affineANN]

end SwitchingStack

/-! ### 3. Geometry-Preserving Class `F_P^d`, Continuity, and Linearity -/

section GeometryPreservingClass

private def selectMatrix {m n : ℕ} (idx : Fin m → Fin n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j = idx i then 1 else 0

private lemma selectMatrix_mulVec {m n : ℕ} (idx : Fin m → Fin n) (v : Fin n → ℝ) :
    (selectMatrix idx).mulVec v = fun i ↦ v (idx i) := by
  ext i
  simp [selectMatrix, Matrix.mulVec, dotProduct]

private lemma append_apply_lt {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) {k : ℕ}
    (hk : k < m) :
    Fin.append u v ⟨k, by omega⟩ = u ⟨k, hk⟩ := by
  change Fin.append u v (Fin.castAdd n ⟨k, hk⟩) = u ⟨k, hk⟩
  exact Fin.append_left u v ⟨k, hk⟩

private lemma append_apply_ge {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) {k : ℕ}
    (hge : m ≤ k) (hlt : k < m + n) :
    Fin.append u v ⟨k, hlt⟩ = v ⟨k - m, by omega⟩ := by
  have hcast : (⟨k, hlt⟩ : Fin (m + n)) = Fin.natAdd m ⟨k - m, by omega⟩ := by
    ext; simp [Fin.natAdd]; omega
  rw [hcast]
  exact Fin.append_right u v ⟨k - m, by omega⟩

private lemma append_cast_lt {m n k : ℕ} (hk : k = m + n) (u : Fin m → ℝ) (v : Fin n → ℝ)
    (i : Fin k) (hi : i.val < m) :
    Fin.append u v (i.cast hk) = u ⟨i.val, hi⟩ := by
  change Fin.append u v (Fin.castAdd n ⟨i.val, hi⟩) = u ⟨i.val, hi⟩
  exact Fin.append_left u v ⟨i.val, hi⟩

private lemma append_cast_ge {m n k : ℕ} (hk : k = m + n) (u : Fin m → ℝ) (v : Fin n → ℝ)
    (i : Fin k) (hge : m ≤ i.val) (_hlt : i.val < m + n) :
    Fin.append u v (i.cast hk) = v ⟨i.val - m, by omega⟩ := by
  have h : i.cast hk = Fin.natAdd m ⟨i.val - m, by omega⟩ := by
    ext; simp [Fin.natAdd]; omega
  rw [h]
  exact Fin.append_right u v ⟨i.val - m, by omega⟩

private lemma continuous_append {α : Type*} [TopologicalSpace α] {m n : ℕ}
    {f : α → Fin m → ℝ} {g : α → Fin n → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ Fin.append (f x) (g x)) := by
  refine continuous_pi fun i ↦ Fin.addCases (m := m) (n := n) (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp only [Fin.append_left]; exact (continuous_apply j).comp hf
  · simp only [Fin.append_right]; exact (continuous_apply j).comp hg

/-- Membership in the geometry-preserving neural class `F_P^d` (`def:FP`, `mainArxiv.tex:694-708`):
maps `(x, t) ↦ Ψ(x, t, Φ(z_P(x)))` with `Φ ∈ F_{ReLU_J}^{d_P, d_1}` and
`Ψ ∈ F_{ReLU}^{d + 1 + d_1, d}`. -/
def IsGeomPreserving {d K : ℕ} (P : PolyhedralPartition d K)
    (f : (Fin d → ℝ) × ℝ → (Fin d → ℝ)) : Prop :=
  ∃ (d₁ : ℕ) (Φ : JumpANN) (Ψ : ANN)
    (hinΦ : Φ.inDim = totalDim P) (houtΦ : Φ.outDim = d₁)
    (hinΨ : Ψ.inDim = d + 1 + d₁) (houtΨ : Ψ.outDim = d),
    ∀ x t, f (x, t) =
      Ψ.realizeAt relu hinΨ houtΨ
        (Fin.append (Fin.append x ![t])
          (Φ.realizeAt hinΦ houtΦ (switchingCode P x)))

lemma isGeomPreserving_iff {d K : ℕ} (P : PolyhedralPartition d K)
    (f : (Fin d → ℝ) × ℝ → (Fin d → ℝ)) :
    IsGeomPreserving P f ↔
      ∃ (d₁ : ℕ) (Φ : JumpANN) (Ψ : ANN)
        (hinΦ : Φ.inDim = totalDim P) (houtΦ : Φ.outDim = d₁)
        (hinΨ : Ψ.inDim = d + 1 + d₁) (houtΨ : Ψ.outDim = d),
        ∀ x t, f (x, t) =
          Ψ.realizeAt relu hinΨ houtΨ
            (Fin.append (Fin.append x ![t])
              (Φ.realizeAt hinΦ houtΦ (switchingCode P x))) := Iff.rfl

/-- Clean realization constructor packaging `(d₁, Φ, Ψ)` into `((Fin d → ℝ) × ℝ → Fin d → ℝ)`. -/
noncomputable def evalGeomPreserving {d K : ℕ} (P : PolyhedralPartition d K)
    {d₁ : ℕ} (Φ : JumpANN) (Ψ : ANN)
    (hinΦ : Φ.inDim = totalDim P) (houtΦ : Φ.outDim = d₁)
    (hinΨ : Ψ.inDim = d + 1 + d₁) (houtΨ : Ψ.outDim = d)
    (p : (Fin d → ℝ) × ℝ) : Fin d → ℝ :=
  Ψ.realizeAt relu hinΨ houtΨ
    (Fin.append (Fin.append p.1 ![p.2]) (Φ.realizeAt hinΦ houtΦ (switchingCode P p.1)))

lemma evalGeomPreserving_isGeomPreserving {d K d₁ : ℕ} (P : PolyhedralPartition d K)
    (Φ : JumpANN) (Ψ : ANN)
    (hinΦ : Φ.inDim = totalDim P) (houtΦ : Φ.outDim = d₁)
    (hinΨ : Ψ.inDim = d + 1 + d₁) (houtΨ : Ψ.outDim = d) :
    IsGeomPreserving P (evalGeomPreserving P Φ Ψ hinΦ houtΦ hinΨ houtΨ) :=
  ⟨d₁, Φ, Ψ, hinΦ, houtΦ, hinΨ, houtΨ, fun _ _ ↦ rfl⟩

/-- **No new jumps** (`prop:no-new-jumps`, `mainArxiv.tex:712-717`): every map in `F_P^d` is
continuous on `(ℝ^d \ Γ_P) × ℝ`. -/
theorem isGeomPreserving_continuousOn {d K : ℕ} {P : PolyhedralPartition d K}
    {f : (Fin d → ℝ) × ℝ → (Fin d → ℝ)} (hf : IsGeomPreserving P f) :
    ContinuousOn f ((switchingSet P)ᶜ ×ˢ Set.univ) := by
  obtain ⟨d₁, Φ, Ψ, hinΦ, houtΦ, hinΨ, houtΨ, hrep⟩ := hf
  intro ⟨x₀, t₀⟩ hx₀
  have hnot : x₀ ∉ switchingSet P := hx₀.1
  have hcode : switchingCode P =ᶠ[nhds x₀] fun _ ↦ switchingCode P x₀ :=
    eventuallyEq_switchingCode_of_notMem P hnot
  let c₀ : Fin d₁ → ℝ := Φ.realizeAt hinΦ houtΦ (switchingCode P x₀)
  let g : (Fin d → ℝ) × ℝ → (Fin d → ℝ) := fun p ↦
    Ψ.realizeAt relu hinΨ houtΨ (Fin.append (Fin.append p.1 ![p.2]) c₀)
  have hg_cont : Continuous g := by
    have hin_cont : Continuous (fun p : (Fin d → ℝ) × ℝ ↦
        Fin.append (Fin.append p.1 ![p.2]) c₀) :=
      continuous_append
        (continuous_append continuous_fst
          (continuous_pi fun i ↦ by fin_cases i; exact continuous_snd))
        continuous_const
    exact (Ψ.continuous_realizeAt continuous_relu hinΨ houtΨ).comp hin_cont
  have heq : f =ᶠ[nhds (x₀, t₀)] g := by
    have hprod : (fun p : (Fin d → ℝ) × ℝ ↦ switchingCode P p.1) =ᶠ[nhds (x₀, t₀)]
        fun _ ↦ switchingCode P x₀ :=
      hcode.comp_tendsto continuous_fst.continuousAt.tendsto
    filter_upwards [hprod] with p hp
    rw [hrep p.1 p.2, hp]
  exact (hg_cont.continuousAt.congr heq.symm).continuousWithinAt

/-- Time-independent remark (`mainArxiv.tex:709-711`): every time-independent map
`x ↦ Ψ(x, Φ(z_P(x)))` with `Φ ∈ F_{ReLU_J}^{d_P, d_1}` and `Ψ ∈ F_{ReLU}^{d + d_1, d}` belongs
to `F_P^d`. -/
theorem isGeomPreserving_timeIndep {d K d₁ : ℕ} (P : PolyhedralPartition d K)
    (Φ : JumpANN) (Ψ : ANN)
    (hinΦ : Φ.inDim = totalDim P) (houtΦ : Φ.outDim = d₁)
    (hinΨ : Ψ.inDim = d + d₁) (houtΨ : Ψ.outDim = d) :
    IsGeomPreserving P (fun p : (Fin d → ℝ) × ℝ ↦
      Ψ.realizeAt relu hinΨ houtΨ
        (Fin.append p.1 (Φ.realizeAt hinΦ houtΦ (switchingCode P p.1)))) := by
  let idx : Fin Ψ.inDim → Fin (d + 1 + d₁) := fun i ↦
    if hi : i.val < d then ⟨i.val, by omega⟩ else ⟨i.val + 1, by have := i.isLt; omega⟩
  let Ψ' : ANN := Ψ.comp (ANN.matrixANN (selectMatrix idx)) (ANN.outDim_matrixANN _).symm
  have hinΨ' : Ψ'.inDim = d + 1 + d₁ :=
    (ANN.inDim_comp _ _ _).trans (ANN.inDim_matrixANN _)
  have houtΨ' : Ψ'.outDim = d := (ANN.outDim_comp _ _ _).trans houtΨ
  refine ⟨d₁, Φ, Ψ', hinΦ, houtΦ, hinΨ', houtΨ', fun x t ↦ ?_⟩
  let v : Fin d₁ → ℝ := Φ.realizeAt hinΦ houtΦ (switchingCode P x)
  have hsel : (selectMatrix idx).mulVec (Fin.append (Fin.append x ![t]) v) =
      castVec hinΨ (Fin.append x v) := by
    rw [selectMatrix_mulVec]
    ext i
    simp only [castVec_apply, idx]
    by_cases hi : i.val < d
    · simp only [hi, ↓reduceDIte]
      rw [append_cast_lt hinΨ x v i hi, append_apply_lt _ v (by omega), append_apply_lt x ![t] hi]
    · simp only [hi, ↓reduceDIte]
      have hlt : i.val < d + d₁ := hinΨ ▸ i.isLt
      rw [append_cast_ge hinΨ x v i (by omega) hlt,
        append_apply_ge _ v (by omega) (by omega)]
      congr 1; ext; simp
  dsimp only [Ψ']
  rw [ANN.realizeAt_comp Ψ (ANN.matrixANN (selectMatrix idx)) (ANN.outDim_matrixANN _).symm
    relu (ANN.inDim_matrixANN _) ((ANN.outDim_matrixANN _).trans hinΨ) hinΨ houtΨ
    (Fin.append (Fin.append x ![t]) v)]
  have hmat : (ANN.matrixANN (selectMatrix idx)).realizeAt relu
      (ANN.inDim_matrixANN (selectMatrix idx))
      ((ANN.outDim_matrixANN (selectMatrix idx)).trans hinΨ)
      (Fin.append (Fin.append x ![t]) v) = Fin.append x v := by
    rw [ANN.realizeAt_def]
    change castVec _ ((ANN.matrixANN (selectMatrix idx)).realize relu
      (Fin.append (Fin.append x ![t]) v)) = Fin.append x v
    rw [ANN.realize_matrixANN, hsel]
    ext i; rfl
  rw [hmat]

/-- Extended continuous time-feature remark (`mainArxiv.tex:834-862`): replacing raw time `t`
with any continuous feature map `φ : ℝ → Fin k → ℝ` preserves continuity on `(ℝ^d \ Γ_P) × ℝ`. -/
theorem extendedFeatureMap_continuousOn {d K k d₁ : ℕ} (P : PolyhedralPartition d K)
    {φ : ℝ → Fin k → ℝ} (hφ : Continuous φ)
    (Φ : JumpANN) (Ψ : ANN)
    (hinΦ : Φ.inDim = totalDim P) (houtΦ : Φ.outDim = d₁)
    (hinΨ : Ψ.inDim = d + k + d₁) (houtΨ : Ψ.outDim = d) :
    ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦
      Ψ.realizeAt relu hinΨ houtΨ
        (Fin.append (Fin.append p.1 (φ p.2)) (Φ.realizeAt hinΦ houtΦ (switchingCode P p.1))))
      ((switchingSet P)ᶜ ×ˢ Set.univ) := by
  intro ⟨x₀, t₀⟩ hx₀
  have hcode : switchingCode P =ᶠ[nhds x₀] fun _ ↦ switchingCode P x₀ :=
    eventuallyEq_switchingCode_of_notMem P hx₀.1
  let c₀ : Fin d₁ → ℝ := Φ.realizeAt hinΦ houtΦ (switchingCode P x₀)
  let g : (Fin d → ℝ) × ℝ → Fin d → ℝ := fun p ↦
    Ψ.realizeAt relu hinΨ houtΨ (Fin.append (Fin.append p.1 (φ p.2)) c₀)
  have hg_cont : Continuous g := by
    have hin_cont : Continuous (fun p : (Fin d → ℝ) × ℝ ↦
        Fin.append (Fin.append p.1 (φ p.2)) c₀) :=
      continuous_append (continuous_append continuous_fst (hφ.comp continuous_snd))
        continuous_const
    exact (Ψ.continuous_realizeAt continuous_relu hinΨ houtΨ).comp hin_cont
  have heq : (fun p : (Fin d → ℝ) × ℝ ↦
      Ψ.realizeAt relu hinΨ houtΨ
        (Fin.append (Fin.append p.1 (φ p.2))
          (Φ.realizeAt hinΦ houtΦ (switchingCode P p.1)))) =ᶠ[nhds (x₀, t₀)]
      g := by
    filter_upwards [hcode.comp_tendsto continuous_fst.continuousAt.tendsto] with p hp
    dsimp only [Function.comp_apply] at hp
    dsimp only [g]
    rw [hp]
  exact (hg_cont.continuousAt.congr heq.symm).continuousWithinAt

/-- Fourier time-feature map `φ(t) = [cos(ω_1 t + θ_1), sin(ω_1 t + θ_1), ..., cos(ω_k t + θ_k),
sin(ω_k t + θ_k)] ∈ ℝ^{2k}` (`mainArxiv.tex:849-858`). -/
noncomputable def fourierTimeFeatures {k : ℕ} (ω θ : Fin k → ℝ) (t : ℝ) : Fin (2 * k) → ℝ :=
  fun i ↦
    let idx : Fin k := ⟨i.val / 2, by omega⟩
    if i.val % 2 = 0 then Real.cos (ω idx * t + θ idx) else Real.sin (ω idx * t + θ idx)

/-- Every Fourier time-feature map `fourierTimeFeatures ω θ` is continuous on `ℝ`. -/
theorem continuous_fourierTimeFeatures {k : ℕ} (ω θ : Fin k → ℝ) :
    Continuous (fourierTimeFeatures ω θ) := by
  refine continuous_pi fun i ↦ ?_
  dsimp only [fourierTimeFeatures]
  split_ifs <;> fun_prop

/-- Periodically forced Fourier-feature geometry-preserving networks (`mainArxiv.tex:838-861`)
remain continuous on `(ℝ^d \ Γ_P) × ℝ`. -/
theorem fourierFeatureMap_continuousOn {d K k d₁ : ℕ} (P : PolyhedralPartition d K)
    (ω θ : Fin k → ℝ) (Φ : JumpANN) (Ψ : ANN)
    (hinΦ : Φ.inDim = totalDim P) (houtΦ : Φ.outDim = d₁)
    (hinΨ : Ψ.inDim = d + 2 * k + d₁) (houtΨ : Ψ.outDim = d) :
    ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦
      Ψ.realizeAt relu hinΨ houtΨ
        (Fin.append (Fin.append p.1 (fourierTimeFeatures ω θ p.2))
          (Φ.realizeAt hinΦ houtΦ (switchingCode P p.1))))
      ((switchingSet P)ᶜ ×ˢ Set.univ) :=
  extendedFeatureMap_continuousOn P (continuous_fourierTimeFeatures ω θ) Φ Ψ hinΦ houtΦ hinΨ houtΨ

/-- Zero vector field belongs to `F_P^d` (`prop:FP-linear`). -/
theorem isGeomPreserving_zero {d K : ℕ} (P : PolyhedralPartition d K) :
    IsGeomPreserving P (0 : (Fin d → ℝ) × ℝ → (Fin d → ℝ)) := by
  let Φ : JumpANN := JumpANN.affineANN (0 : Matrix (Fin 1) (Fin (totalDim P)) ℝ) 0
  let Ψ : ANN := ANN.affineANN (0 : Matrix (Fin d) (Fin (d + 1 + 1)) ℝ) 0
  refine ⟨1, Φ, Ψ, JumpANN.inDim_affineANN _ 0, JumpANN.outDim_affineANN _ 0,
    ANN.inDim_affineANN _ 0, ANN.outDim_affineANN _ 0, fun x t ↦ ?_⟩
  rw [Pi.zero_apply]
  dsimp only [Ψ]
  rw [ANN.realizeAt_def]
  change 0 = castVec (ANN.outDim_affineANN _ 0).symm
    ((ANN.affineANN (0 : Matrix (Fin d) (Fin (d + 1 + 1)) ℝ) (0 : Fin d → ℝ)).realize relu
      (Fin.append (Fin.append x ![t])
        (Φ.realizeAt (JumpANN.inDim_affineANN _ 0) (JumpANN.outDim_affineANN _ 0)
          (switchingCode P x))))
  rw [ANN.realize_affineANN, Matrix.zero_mulVec, zero_add]
  ext i; rfl

private lemma realizeAt_addRelu_eq (Φ₁ Φ₂ : ANN) {m n : ℕ}
    (hin₁ : Φ₁.inDim = m) (hin₂ : Φ₂.inDim = m)
    (hout₁ : Φ₁.outDim = n) (hout₂ : Φ₂.outDim = n) (x : Fin m → ℝ) :
    (Φ₁.addRelu Φ₂ (hin₁.trans hin₂.symm) (hout₁.trans hout₂.symm)).realizeAt
        relu ((ANN.inDim_addRelu Φ₁ Φ₂ (hin₁.trans hin₂.symm)
          (hout₁.trans hout₂.symm)).trans hin₁)
        ((ANN.outDim_addRelu Φ₁ Φ₂ (hin₁.trans hin₂.symm)
          (hout₁.trans hout₂.symm)).trans hout₁) x =
      Φ₁.realizeAt relu hin₁ hout₁ x + Φ₂.realizeAt relu hin₂ hout₂ x := by
  rw [ANN.realizeAt_def]
  have hcast : castVec ((ANN.inDim_addRelu Φ₁ Φ₂ (hin₁.trans hin₂.symm)
      (hout₁.trans hout₂.symm)).trans hin₁) x = castVec hin₁ x := by
    ext i; rfl
  rw [hcast, ANN.realize_addRelu, ANN.realizeAt_def, ANN.realizeAt_def]
  ext i; rfl

private lemma realizeAt_parallelPair_eq (Φ₁ Φ₂ : JumpANN) {d m₁ m₂ : ℕ}
    (hin₁ : Φ₁.inDim = d) (hin₂ : Φ₂.inDim = d)
    (hout₁ : Φ₁.outDim = m₁) (hout₂ : Φ₂.outDim = m₂) (x : Fin d → ℝ) :
    (Φ₁.parallelPair Φ₂ (hin₁.trans hin₂.symm)).realizeAt
        hin₁ (congrArg₂ (· + ·) hout₁ hout₂) x =
      Fin.append (Φ₁.realizeAt hin₁ hout₁ x) (Φ₂.realizeAt hin₂ hout₂ x) := by
  subst hout₁; subst hout₂
  exact JumpANN.realizeAt_parallelPair Φ₁ Φ₂ hin₁ hin₂ x

/-- `F_P^d` is closed under pointwise addition (`prop:FP-linear`). -/
theorem isGeomPreserving_add {d K : ℕ} (P : PolyhedralPartition d K)
    {f g : (Fin d → ℝ) × ℝ → (Fin d → ℝ)}
    (hf : IsGeomPreserving P f) (hg : IsGeomPreserving P g) :
    IsGeomPreserving P (f + g) := by
  obtain ⟨df, Φf, Ψf, hinΦf, houtΦf, hinΨf, houtΨf, hrepf⟩ := hf
  obtain ⟨dg, Φg, Ψg, hinΦg, houtΦg, hinΨg, houtΨg, hrepg⟩ := hg
  let Φ : JumpANN := Φf.parallelPair Φg (hinΦf.trans hinΦg.symm)
  have hinΦ : Φ.inDim = totalDim P := hinΦf
  have houtΦ : Φ.outDim = df + dg := congrArg₂ (· + ·) houtΦf houtΦg
  let idxF : Fin Ψf.inDim → Fin (d + 1 + (df + dg)) :=
    fun i ↦ ⟨i.val, by have := i.isLt; omega⟩
  let idxG : Fin Ψg.inDim → Fin (d + 1 + (df + dg)) := fun i ↦
    if hi : i.val < d + 1 then ⟨i.val, by omega⟩ else ⟨i.val + df, by have := i.isLt; omega⟩
  let Ψf' : ANN := Ψf.comp (ANN.matrixANN (selectMatrix idxF)) (ANN.outDim_matrixANN _).symm
  let Ψg' : ANN := Ψg.comp (ANN.matrixANN (selectMatrix idxG)) (ANN.outDim_matrixANN _).symm
  have hinΨf' : Ψf'.inDim = d + 1 + (df + dg) :=
    (ANN.inDim_comp _ _ _).trans (ANN.inDim_matrixANN _)
  have hinΨg' : Ψg'.inDim = d + 1 + (df + dg) :=
    (ANN.inDim_comp _ _ _).trans (ANN.inDim_matrixANN _)
  have houtΨf' : Ψf'.outDim = d := (ANN.outDim_comp _ _ _).trans houtΨf
  have houtΨg' : Ψg'.outDim = d := (ANN.outDim_comp _ _ _).trans houtΨg
  let Ψ : ANN := Ψf'.addRelu Ψg' (hinΨf'.trans hinΨg'.symm) (houtΨf'.trans houtΨg'.symm)
  have hinΨ : Ψ.inDim = d + 1 + (df + dg) := (ANN.inDim_addRelu _ _ _ _).trans hinΨf'
  have houtΨ : Ψ.outDim = d := (ANN.outDim_addRelu _ _ _ _).trans houtΨf'
  refine ⟨df + dg, Φ, Ψ, hinΦ, houtΦ, hinΨ, houtΨ, fun x t ↦ ?_⟩
  let uf := Φf.realizeAt hinΦf houtΦf (switchingCode P x)
  let vg := Φg.realizeAt hinΦg houtΦg (switchingCode P x)
  have hΦ : Φ.realizeAt hinΦ houtΦ (switchingCode P x) = Fin.append uf vg :=
    realizeAt_parallelPair_eq Φf Φg hinΦf hinΦg houtΦf houtΦg (switchingCode P x)
  have hselF : (selectMatrix idxF).mulVec (Fin.append (Fin.append x ![t]) (Fin.append uf vg)) =
      castVec hinΨf (Fin.append (Fin.append x ![t]) uf) := by
    rw [selectMatrix_mulVec]; ext i; simp only [castVec_apply, idxF]
    by_cases hi : i.val < d + 1
    · rw [append_cast_lt hinΨf (Fin.append x ![t]) uf i hi,
        append_apply_lt _ (Fin.append uf vg) hi]
    · have hlt : i.val < d + 1 + df := hinΨf ▸ i.isLt
      rw [append_cast_ge hinΨf (Fin.append x ![t]) uf i (by omega) hlt,
        append_apply_ge _ (Fin.append uf vg) (by omega) (by omega),
        append_apply_lt uf vg (by omega)]
  have hselG : (selectMatrix idxG).mulVec (Fin.append (Fin.append x ![t]) (Fin.append uf vg)) =
      castVec hinΨg (Fin.append (Fin.append x ![t]) vg) := by
    rw [selectMatrix_mulVec]; ext i; simp only [castVec_apply, idxG]
    by_cases hi : i.val < d + 1
    · simp only [hi, ↓reduceDIte]
      rw [append_cast_lt hinΨg (Fin.append x ![t]) vg i hi,
        append_apply_lt _ (Fin.append uf vg) hi]
    · simp only [hi, ↓reduceDIte]
      have hlt : i.val < d + 1 + dg := hinΨg ▸ i.isLt
      rw [append_cast_ge hinΨg (Fin.append x ![t]) vg i (by omega) hlt,
        append_apply_ge _ (Fin.append uf vg) (by omega) (by omega),
        append_apply_ge uf vg (by omega) (by omega)]
      congr 1; ext; simp; omega
  rw [Pi.add_apply, hrepf x t, hrepg x t, hΦ]; symm; dsimp only [Ψ]
  rw [realizeAt_addRelu_eq Ψf' Ψg' hinΨf' hinΨg' houtΨf' houtΨg']
  congr 1
  · dsimp only [Ψf']
    rw [ANN.realizeAt_comp Ψf (ANN.matrixANN (selectMatrix idxF)) (ANN.outDim_matrixANN _).symm
      relu (ANN.inDim_matrixANN _) ((ANN.outDim_matrixANN _).trans hinΨf) hinΨf houtΨf
      (Fin.append (Fin.append x ![t]) (Fin.append uf vg))]
    have hmatF : (ANN.matrixANN (selectMatrix idxF)).realizeAt relu
        (ANN.inDim_matrixANN (selectMatrix idxF))
        ((ANN.outDim_matrixANN (selectMatrix idxF)).trans hinΨf)
        (Fin.append (Fin.append x ![t]) (Fin.append uf vg)) =
        Fin.append (Fin.append x ![t]) uf := by
      rw [ANN.realizeAt_def]
      change castVec _ ((ANN.matrixANN (selectMatrix idxF)).realize relu
        (Fin.append (Fin.append x ![t]) (Fin.append uf vg))) =
        Fin.append (Fin.append x ![t]) uf
      rw [ANN.realize_matrixANN, hselF]; ext i; rfl
    rw [hmatF]
  · dsimp only [Ψg']
    rw [ANN.realizeAt_comp Ψg (ANN.matrixANN (selectMatrix idxG)) (ANN.outDim_matrixANN _).symm
      relu (ANN.inDim_matrixANN _) ((ANN.outDim_matrixANN _).trans hinΨg) hinΨg houtΨg
      (Fin.append (Fin.append x ![t]) (Fin.append uf vg))]
    have hmatG : (ANN.matrixANN (selectMatrix idxG)).realizeAt relu
        (ANN.inDim_matrixANN (selectMatrix idxG))
        ((ANN.outDim_matrixANN (selectMatrix idxG)).trans hinΨg)
        (Fin.append (Fin.append x ![t]) (Fin.append uf vg)) =
        Fin.append (Fin.append x ![t]) vg := by
      rw [ANN.realizeAt_def]
      change castVec _ ((ANN.matrixANN (selectMatrix idxG)).realize relu
        (Fin.append (Fin.append x ![t]) (Fin.append uf vg))) =
        Fin.append (Fin.append x ![t]) vg
      rw [ANN.realize_matrixANN, hselG]; ext i; rfl
    rw [hmatG]

/-- `F_P^d` is closed under scalar multiplication (`prop:FP-linear`). -/
theorem isGeomPreserving_smul {d K : ℕ} (P : PolyhedralPartition d K) (r : ℝ)
    {f : (Fin d → ℝ) × ℝ → (Fin d → ℝ)} (hf : IsGeomPreserving P f) :
    IsGeomPreserving P (r • f) := by
  obtain ⟨d₁, Φ, Ψ, hinΦ, houtΦ, hinΨ, houtΨ, hrep⟩ := hf
  let Ψ' : ANN := ANN.scalarMul r Ψ
  refine ⟨d₁, Φ, Ψ', hinΦ, houtΦ, hinΨ, houtΨ, fun x t ↦ ?_⟩
  rw [Pi.smul_apply, hrep x t, ANN.realizeAt_scalarMul]

/-- **Vector space structure on `F_P^d`** (`prop:FP-linear`, `mainArxiv.tex:719-722`,
`appendix.tex:61-69`), bundled as a real `Submodule` of `(Fin d → ℝ) × ℝ → (Fin d → ℝ)`. -/
def geomPreservingSubmodule {d K : ℕ} (P : PolyhedralPartition d K) :
    Submodule ℝ ((Fin d → ℝ) × ℝ → (Fin d → ℝ)) where
  carrier := {f | IsGeomPreserving P f}
  zero_mem' := isGeomPreserving_zero P
  add_mem' := fun hf hg ↦ isGeomPreserving_add P hf hg
  smul_mem' := fun r _ hf ↦ isGeomPreserving_smul P r hf

/-- Membership characterization for `geomPreservingSubmodule P`. -/
@[simp, grind =]
theorem mem_geomPreservingSubmodule_iff {d K : ℕ} (P : PolyhedralPartition d K)
    {f : (Fin d → ℝ) × ℝ → (Fin d → ℝ)} :
    f ∈ geomPreservingSubmodule P ↔ IsGeomPreserving P f := Iff.rfl

end GeometryPreservingClass

end Papers.arxiv_2608_19785
