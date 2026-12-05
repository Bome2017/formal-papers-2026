module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Schröeder, Yair Censor, Philipp Süss,
   Karl-Heinz Küfer, "Multi-Criteria Inverse Robustness in Radiotherapy Planning Using
   Semidefinite Programming", arXiv:2601.17750 (v1), https://arxiv.org/abs/2601.17750. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2601_17750.IntervalMatrix
public import Papers.arxiv_2601_17750.Scalarization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Radiotherapy Case Formulation, Relative Dose Uncertainty, and Fluence Variable Elimination

This module formalizes under standard Lean axioms the radiotherapy treatment-planning
constructions, relative dose-influence uncertainty analysis, nonnegative-fluence variable
elimination, uncertainty-volume distortion bounds, and clinical multi-structure benchmarks from
Section 5 of `arXiv:2601.17750v1`:

- **Two-sided dose-bound conversion and linear mean-dose objectives**: block-row conversion
  `imrtTwoSidedCenter D = Matrix.fromRows D (-D)` and
  `imrtTwoSidedRhs bUb bLb = Sum.elim bUb (-bLb)` translating two-sided voxel dose bounds
  `bLb ≤ D *ᵥ x ≤ bUb` into canonical one-sided linear inequalities `A_c *ᵥ x ≤ b_c`, structure
  mean-dose row `structureMeanRow D vox`, exact mean-dose evaluation `structureMeanRow_dotProduct`,
  dose-bound preservation on nonempty structures, and the two-criterion
  target-versus-healthy-tissue objective matrix `ptvSkinObjMatrix`.
- **Relative dose-influence uncertainty discrepancy and sharp entrywise-magnitude repair**:
  comparison between the literal scalar multiple `imrtTwoSidedLiteralOffset relErr D = relErr • A_c`
  and the entrywise-magnitude offset `imrtTwoSidedOffset relErr D = relErr • |A_c|`, an explicit
  radiotherapy counterexample on positive dose-influence data with PTV bounds `[40, 50]` Gy and
  fluence bounds `[0, 50]` showing that `imrtTwoSidedLiteralOffset (2 / 100) D` inverts interval
  matrix bounds to the empty set and admits a nominal boundary plan `x = ![40]` violating `-2%`
  dose-influence robustness, and the sharp equivalence proving that `imrtTwoSidedOffset` yields a
  nonempty interval matrix and characterizes worst-case feasibility across all perturbed
  dose-influence matrices `D_tilde ∈ [(1 - r * relErr) • D, (1 + r * relErr) • D]`.
- **Nonnegative-fluence variable elimination (`x_- = 0`)**: the reduced `(n + 1)`-variable
  inverse-robust QCQP (`nonnegIRQCQPFeasibleSet`, `nonnegIRQCQPObj`), objective-preserving
  embedding `(x, r) ↦ (x, 0, r)` and difference projection `(xPos, xNeg, r) ↦ (xPos - xNeg, r)`
  under `0 ≤ ℓ` and `0 ≤ A_δ`, and exact invariance of both `Multiobjective.paretoFront` and
  `Multiobjective.weakParetoFront`.
- **Dimension reduction and high-dimensional volume distortion**: dimension arithmetic reducing the
  homogenized split QCQP from `2n + 2` (`1848` at `n = 923`) to `n + 2` (`925` at `n = 923`), the
  monomial volume utility `volumeUtility p r = r ^ p`, strict-monotonicity invariance of Pareto and
  weak Pareto efficiency for `p ≠ 0`, and the numerical volume-distortion inequality
  `(99 / 100 : ℝ) ^ (925 * 30813) < 1 / 100` (`28502025` uncertain matrix entries).
- **Multi-structure clinical radiotherapy benchmark**: a concrete two-voxel (PTV `[40, 50]` Gy and
  spinal-cord organ at risk `[0, 20]` Gy), two-beamlet (`0 < D` entrywise), two-criterion
  (`ptvSkinObjMatrix`) instance under `2%` dose-influence uncertainty with nonempty interior
  feasibility at `r = 1` and three explicit strictly Pareto-efficient plans spanning both the
  target-versus-organ-at-risk trade-off and the nominal-versus-robust breathing-room shift.

## Main declarations

- `Papers.arxiv_2601_17750.imrtTwoSidedCenter`,
  `Papers.arxiv_2601_17750.imrtTwoSidedRhs`,
  `Papers.arxiv_2601_17750.imrtTwoSidedCenter_mulVec_le_iff`,
  `Papers.arxiv_2601_17750.structureMeanRow`,
  `Papers.arxiv_2601_17750.structureMeanRow_dotProduct`,
  `Papers.arxiv_2601_17750.ptvSkinObjMatrix`,
  `Papers.arxiv_2601_17750.ptvSkinObjMatrix_mulVec_zero`,
  `Papers.arxiv_2601_17750.ptvSkinObjMatrix_mulVec_one`.
- `Papers.arxiv_2601_17750.imrtTwoSidedLiteralOffset`,
  `Papers.arxiv_2601_17750.imrtTwoSidedOffset`,
  `Papers.arxiv_2601_17750.literalOffset_counterexample_empty_interval`,
  `Papers.arxiv_2601_17750.literalOffset_counterexample_violates_robustness`,
  `Papers.arxiv_2601_17750.imrtTwoSidedOffset_nonneg`,
  `Papers.arxiv_2601_17750.imrtTwoSidedOffset_intervalMatrix_nonempty`,
  `Papers.arxiv_2601_17750.upperMatR_imrtTwoSidedOffset_mulVec_le_iff`.
- `Papers.arxiv_2601_17750.nonnegIRQCQPFeasibleSet`,
  `Papers.arxiv_2601_17750.nonnegIRQCQPObj`,
  `Papers.arxiv_2601_17750.mem_irQCQPFeasibleSet_zero_iff`,
  `Papers.arxiv_2601_17750.sub_mem_nonnegIRQCQPFeasibleSet`,
  `Papers.arxiv_2601_17750.paretoFront_nonnegIRQCQP_eq`,
  `Papers.arxiv_2601_17750.weakParetoFront_nonnegIRQCQP_eq`.
- `Papers.arxiv_2601_17750.volumeUtility`,
  `Papers.arxiv_2601_17750.isEfficient_volumeUtility_iff`,
  `Papers.arxiv_2601_17750.liverCase_dimensions`,
  `Papers.arxiv_2601_17750.liverCase_volume_distortion`.
- `Papers.arxiv_2601_17750.LiverStructure`,
  `Papers.arxiv_2601_17750.liverDoseLb`,
  `Papers.arxiv_2601_17750.liverDoseUb`,
  `Papers.arxiv_2601_17750.liverDoseLb_le_liverDoseUb`,
  `Papers.arxiv_2601_17750.heartMean_dose_mem_Icc_iff`,
  `Papers.arxiv_2601_17750.heartMean_le_of_voxel_bounds`,
  `Papers.arxiv_2601_17750.not_heartMean_mem_Icc_of_voxel_bounds`,
  `Papers.arxiv_2601_17750.clinicalDoseMatrix`,
  `Papers.arxiv_2601_17750.clinicalBenchmark_nonempty_r_one`,
  `Papers.arxiv_2601_17750.clinicalBenchmark_strictlyEfficient_minOAR`,
  `Papers.arxiv_2601_17750.clinicalBenchmark_strictlyEfficient_maxPTVRobust`,
  `Papers.arxiv_2601_17750.clinicalBenchmark_strictlyEfficient_nominalMaxPTV`,
  `Papers.arxiv_2601_17750.clinicalBenchmark_nominalMaxPTV_infeasible_pos_rob`.

## Source correspondence

Anchored to `IntervalMatricesInRadiotherapyPlanning.tex`
(`arXiv:2601.17750v1`, `\section{Comparison with Established Methods}`, `\label{compmeth}`,
`\label{tab:dosebounds}`):

- Two-sided dose-bound conversion (eqs. 40–41, lines 643–656): `imrtTwoSidedCenter`,
  `imrtTwoSidedRhs`, `imrtTwoSidedCenter_mulVec_le_iff`,
  `mem_mcLPFeasibleSet_imrtTwoSided_iff`.
- Linear structure mean-dose objectives (eqs. 44–45, lines 665–677): `structureMeanRow`,
  `structureMeanRow_dotProduct`, `le_structureMeanRow_dotProduct`,
  `structureMeanRow_dotProduct_le`, `ptvSkinObjMatrix`, `ptvSkinObjMatrix_mulVec_zero`,
  `ptvSkinObjMatrix_mulVec_one`.
- Relative `2%` dose-influence uncertainty and entrywise-magnitude offset (eqs. 42–43,
  lines 657–664): `imrtTwoSidedLiteralOffset`, `imrtTwoSidedOffset`,
  `literalOffset_counterexample_empty_interval`,
  `literalOffset_counterexample_violates_robustness`, `imrtTwoSidedOffset_nonneg`,
  `imrtTwoSidedOffset_intervalMatrix_nonempty`, `upperMatR_imrtTwoSidedOffset_mulVec_le_iff`,
  `mem_irQCQPFeasibleSet_imrtTwoSidedOffset_iff`.
- Nonnegative-fluence variable elimination `x_- = 0` and dimension reduction (lines 681–683):
  `nonnegIRQCQPFeasibleSet`, `nonnegIRQCQPObj`, `mem_irQCQPFeasibleSet_zero_iff`,
  `irQCQPObj_zero`, `sub_mem_nonnegIRQCQPFeasibleSet`, `paretoFront_nonnegIRQCQP_eq`,
  `weakParetoFront_nonnegIRQCQP_eq`, `homogenizedSplitVarCard_eq`,
  `homogenizedReducedVarCard_eq`, `liverCase_dimensions`.
- Uncertainty-set dimension `p = 925 * 30813 = 28502025` and `r^p` volume distortion
  (lines 764–766): `volumeUtility`, `isEfficient_volumeUtility_iff`,
  `isWeaklyEfficient_volumeUtility_iff`, `liverCase_volume_distortion`.
- Liver-case Table 1 (`\label{tab:dosebounds}`, lines 626–641) and multi-structure clinical
  radiotherapy benchmark (lines 742–743): `LiverStructure`, `liverDoseLb`, `liverDoseUb`,
  `liverDoseLb_le_liverDoseUb`, `heartMean_dose_mem_Icc_iff`, `heartMean_le_of_voxel_bounds`,
  `not_heartMean_mem_Icc_of_voxel_bounds`, `clinicalDoseMatrix`, `clinicalDoseLb`, `clinicalDoseUb`,
  `clinicalObjMatrix`, `clinicalBenchmark_nonempty_r_one`,
  `clinicalBenchmark_strictlyEfficient_minOAR`,
  `clinicalBenchmark_strictlyEfficient_maxPTVRobust`,
  `clinicalBenchmark_strictlyEfficient_nominalMaxPTV`,
  `clinicalBenchmark_nominalMaxPTV_infeasible_pos_rob`,
  `clinicalBenchmark_paretoFront_witnesses`.

## Formalization Notes

In `arXiv:2601.17750v1`, Section 5, equation (42) (line 659), the `2%` dose-influence offset
matrix for the stacked two-sided constraint matrix `A_c = Matrix.fromRows D (-D)` is written as
`A_δ = 0.02 · A_c`. Because the lower-bound block `-D` of `A_c` has negative entries whenever `D`
has positive dose-influence entries, multiplying `A_c` directly by `0.02` produces negative offset
entries on `-D`. This violates the interval-matrix nonnegativity requirement `0 ≤ A_δ` (`A_lo ≤
A_hi`), makes the resulting interval matrix `intervalMatrix (A_c - r • A_δ) (A_c + r • A_δ)` empty
for `r > 0`, and subtracts `0.02 · r · (D *ᵥ x)` on the lower-bound rows of the QCQP (relaxing
rather than tightening the prescribed lower dose bound `bLb ≤ D_tilde *ᵥ x`, as witnessed on PTV
bounds `[40, 50]` Gy at `x = ![40]` by `literalOffset_counterexample_empty_interval` and
`literalOffset_counterexample_violates_robustness`). Replacing `A_c` by its entrywise absolute
value (`A_δ = relErr • |A_c|`, formalized as `imrtTwoSidedOffset`) restores `0 ≤ A_δ` and yields
the exact `± r · relErr` relative dose-influence robustness characterization
(`upperMatR_imrtTwoSidedOffset_mulVec_le_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2601_17750

open scoped Matrix

/-! ### Two-sided dose-bound conversion and linear mean-dose objectives -/

section TwoSidedAndMeanDose

/-- Stacked nominal constraint matrix `Matrix.fromRows D (-D)` converting two-sided voxel dose
bounds `bLb ≤ D *ᵥ x ≤ bUb` into one-sided linear inequalities `A_c *ᵥ x ≤ b_c`. -/
def imrtTwoSidedCenter {m n : Type*} (D : Matrix m n ℝ) : Matrix (m ⊕ m) n ℝ :=
  Matrix.fromRows D (-D)

theorem imrtTwoSidedCenter_def {m n : Type*} (D : Matrix m n ℝ) :
    imrtTwoSidedCenter D = Matrix.fromRows D (-D) :=
  rfl

@[simp, grind =]
theorem imrtTwoSidedCenter_apply_inl {m n : Type*} (D : Matrix m n ℝ) (i : m) (j : n) :
    imrtTwoSidedCenter D (Sum.inl i) j = D i j :=
  rfl

@[simp, grind =]
theorem imrtTwoSidedCenter_apply_inr {m n : Type*} (D : Matrix m n ℝ) (i : m) (j : n) :
    imrtTwoSidedCenter D (Sum.inr i) j = -D i j :=
  rfl

/-- Matrix-vector product of `imrtTwoSidedCenter D` with a fluence vector `x`, splitting into the
upper-bound block `D *ᵥ x` and negated lower-bound block `-(D *ᵥ x)`. -/
theorem imrtTwoSidedCenter_mulVec {m n : Type*} [Fintype n] (D : Matrix m n ℝ) (x : n → ℝ) :
    imrtTwoSidedCenter D *ᵥ x = Sum.elim (D *ᵥ x) (-(D *ᵥ x)) := by
  rw [imrtTwoSidedCenter_def, Matrix.fromRows_mulVec, Matrix.neg_mulVec]

/-- Stacked right-hand side vector `Sum.elim bUb (-bLb)` pairing upper dose bounds `bUb` on the
first block with negated lower dose bounds `-bLb` on the second block. -/
def imrtTwoSidedRhs {m : Type*} (bUb bLb : m → ℝ) : m ⊕ m → ℝ :=
  Sum.elim bUb (-bLb)

theorem imrtTwoSidedRhs_def {m : Type*} (bUb bLb : m → ℝ) :
    imrtTwoSidedRhs bUb bLb = Sum.elim bUb (-bLb) :=
  rfl

@[simp, grind =]
theorem imrtTwoSidedRhs_inl {m : Type*} (bUb bLb : m → ℝ) (i : m) :
    imrtTwoSidedRhs bUb bLb (Sum.inl i) = bUb i :=
  rfl

@[simp, grind =]
theorem imrtTwoSidedRhs_inr {m : Type*} (bUb bLb : m → ℝ) (i : m) :
    imrtTwoSidedRhs bUb bLb (Sum.inr i) = -bLb i :=
  rfl

/-- **Two-sided nominal dose-bound equivalence**: the stacked one-sided inequality
`imrtTwoSidedCenter D *ᵥ x ≤ imrtTwoSidedRhs bUb bLb` holds if and only if `x` satisfies both the
lower voxel dose bound `bLb ≤ D *ᵥ x` and the upper voxel dose bound `D *ᵥ x ≤ bUb`. -/
theorem imrtTwoSidedCenter_mulVec_le_iff {m n : Type*} [Fintype n] {D : Matrix m n ℝ}
    {bUb bLb : m → ℝ} {x : n → ℝ} :
    imrtTwoSidedCenter D *ᵥ x ≤ imrtTwoSidedRhs bUb bLb ↔ bLb ≤ D *ᵥ x ∧ D *ᵥ x ≤ bUb := by
  rw [imrtTwoSidedCenter_mulVec]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i ↦ h (Sum.inl i)⟩
    have hi := h (Sum.inr i)
    simp only [Sum.elim_inr, imrtTwoSidedRhs_inr, Pi.neg_apply] at hi
    linarith
  · rintro ⟨hlb, hub⟩ (i | i)
    · exact hub i
    · simp only [Sum.elim_inr, imrtTwoSidedRhs_inr, Pi.neg_apply]
      exact neg_le_neg (hlb i)

/-- Equivalence between membership in `mcLPUnboundedFeasibleSet` for the stacked two-sided system
and the two-sided dose inequality `bLb ≤ D *ᵥ x ≤ bUb`. -/
theorem mem_mcLPUnboundedFeasibleSet_imrtTwoSided_iff {m n : Type*} [Fintype n]
    {D : Matrix m n ℝ} {bUb bLb : m → ℝ} {x : n → ℝ} :
    x ∈ mcLPUnboundedFeasibleSet (imrtTwoSidedCenter D) (imrtTwoSidedRhs bUb bLb) ↔
      bLb ≤ D *ᵥ x ∧ D *ᵥ x ≤ bUb := by
  rw [mem_mcLPUnboundedFeasibleSet_iff, imrtTwoSidedCenter_mulVec_le_iff]

/-- Equivalence between membership in `mcLPFeasibleSet` for the stacked two-sided system and the
two-sided voxel dose bounds `bLb ≤ D *ᵥ x ≤ bUb` together with fluence box bounds `ℓ ≤ x ≤ u`. -/
theorem mem_mcLPFeasibleSet_imrtTwoSided_iff {m n : Type*} [Fintype n] {D : Matrix m n ℝ}
    {bUb bLb : m → ℝ} {ℓ u x : n → ℝ} :
    x ∈ mcLPFeasibleSet (imrtTwoSidedCenter D) (imrtTwoSidedRhs bUb bLb) ℓ u ↔
      (bLb ≤ D *ᵥ x ∧ D *ᵥ x ≤ bUb) ∧ ℓ ≤ x ∧ x ≤ u := by
  rw [mem_mcLPFeasibleSet_iff, imrtTwoSidedCenter_mulVec_le_iff]

/-- Linear mean-dose row vector `j ↦ (∑ i ∈ vox, D i j) / vox.card` averaging the rows of a
dose-influence matrix `D` over a finite voxel set `vox : Finset m` of an anatomical structure. -/
noncomputable def structureMeanRow {m n : Type*} (D : Matrix m n ℝ) (vox : Finset m) : n → ℝ :=
  fun j ↦ (∑ i ∈ vox, D i j) / (vox.card : ℝ)

theorem structureMeanRow_def {m n : Type*} (D : Matrix m n ℝ) (vox : Finset m) :
    structureMeanRow D vox = fun j ↦ (∑ i ∈ vox, D i j) / (vox.card : ℝ) :=
  rfl

@[simp, grind =]
theorem structureMeanRow_apply {m n : Type*} (D : Matrix m n ℝ) (vox : Finset m) (j : n) :
    structureMeanRow D vox j = (∑ i ∈ vox, D i j) / (vox.card : ℝ) :=
  rfl

/-- Each row `q` of `clusterMatrix D cluster` coincides with `structureMeanRow D (cluster q)`. -/
theorem clusterMatrix_row_eq_structureMeanRow {m n K : Type*} (D : Matrix m n ℝ)
    (cluster : K → Finset m) (q : K) :
    clusterMatrix D cluster q = structureMeanRow D (cluster q) := by
  ext j
  rw [clusterMatrix_apply, structureMeanRow_apply]

@[simp]
theorem structureMeanRow_empty {m n : Type*} (D : Matrix m n ℝ) :
    structureMeanRow D ∅ = 0 := by
  ext j
  simp [structureMeanRow_apply]

@[simp]
theorem structureMeanRow_singleton {m n : Type*} (D : Matrix m n ℝ) (i : m) :
    structureMeanRow D {i} = D i := by
  ext j
  simp [structureMeanRow_apply]

/-- When `D` has nonnegative entries, `structureMeanRow D vox` is coordinatewise nonnegative. -/
theorem structureMeanRow_nonneg {m n : Type*} {D : Matrix m n ℝ} (hD : 0 ≤ D)
    (vox : Finset m) : 0 ≤ structureMeanRow D vox := fun j ↦
  div_nonneg (Finset.sum_nonneg fun i _ ↦ hD i j) (Nat.cast_nonneg _)

/-- **Mean-dose dot-product identity**: taking the inner product of `structureMeanRow D vox` with
fluence vector `x` computes the arithmetic mean of the voxel doses `(D *ᵥ x) i` over `i ∈ vox`. -/
theorem structureMeanRow_dotProduct {m n : Type*} [Fintype n] (D : Matrix m n ℝ)
    (vox : Finset m) (x : n → ℝ) :
    structureMeanRow D vox ⬝ᵥ x = (∑ i ∈ vox, (D *ᵥ x) i) / (vox.card : ℝ) := by
  simp only [dotProduct, Matrix.mulVec, structureMeanRow_apply, div_mul_eq_mul_div,
    ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- On a nonempty structure voxel set `vox`, a uniform lower voxel dose bound `c ≤ (D *ᵥ x) i` for
all `i ∈ vox` implies `c ≤ structureMeanRow D vox ⬝ᵥ x`. -/
theorem le_structureMeanRow_dotProduct {m n : Type*} [Fintype n] {D : Matrix m n ℝ}
    {vox : Finset m} {x : n → ℝ} {c : ℝ} (hne : vox.Nonempty)
    (hlb : ∀ i ∈ vox, c ≤ (D *ᵥ x) i) :
    c ≤ structureMeanRow D vox ⬝ᵥ x := by
  have hpos : (0 : ℝ) < (vox.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  rw [structureMeanRow_dotProduct, le_div_iff₀ hpos]
  calc
    c * (vox.card : ℝ) = ∑ _i ∈ vox, c := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ vox, (D *ᵥ x) i := Finset.sum_le_sum hlb

/-- On a nonempty structure voxel set `vox`, a uniform upper voxel dose bound `(D *ᵥ x) i ≤ c` for
all `i ∈ vox` implies `structureMeanRow D vox ⬝ᵥ x ≤ c`. -/
theorem structureMeanRow_dotProduct_le {m n : Type*} [Fintype n] {D : Matrix m n ℝ}
    {vox : Finset m} {x : n → ℝ} {c : ℝ} (hne : vox.Nonempty)
    (hub : ∀ i ∈ vox, (D *ᵥ x) i ≤ c) :
    structureMeanRow D vox ⬝ᵥ x ≤ c := by
  have hpos : (0 : ℝ) < (vox.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  rw [structureMeanRow_dotProduct, div_le_iff₀ hpos]
  calc
    ∑ i ∈ vox, (D *ᵥ x) i ≤ ∑ _i ∈ vox, c := Finset.sum_le_sum hub
    _ = c * (vox.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Combined lower and upper dose-bound preservation for `structureMeanRow D vox ⬝ᵥ x` on a
nonempty structure voxel set `vox`. -/
theorem structureMeanRow_dotProduct_mem_Icc {m n : Type*} [Fintype n] {D : Matrix m n ℝ}
    {vox : Finset m} {x : n → ℝ} {cLb cUb : ℝ} (hne : vox.Nonempty)
    (hb : ∀ i ∈ vox, cLb ≤ (D *ᵥ x) i ∧ (D *ᵥ x) i ≤ cUb) :
    structureMeanRow D vox ⬝ᵥ x ∈ Set.Icc cLb cUb :=
  ⟨le_structureMeanRow_dotProduct hne fun i hi ↦ (hb i hi).1,
    structureMeanRow_dotProduct_le hne fun i hi ↦ (hb i hi).2⟩

/-- Six anatomical structures and mean-dose entries from the MatRad liver-case dose-bound table:
`PTV/CTV/GTV`, `Spinal Chord`, `Heart`, `Heart (mean)`, `Liver-CTV`, and `Others`. -/
inductive LiverStructure : Type
  | ptv
  | spinalCord
  | heart
  | heartMean
  | liverCtv
  | others
  deriving DecidableEq

instance : Fintype LiverStructure :=
  Fintype.ofList [.ptv, .spinalCord, .heart, .heartMean, .liverCtv, .others] fun s ↦ by
    cases s <;> simp

/-- Prescribed lower dose bounds (in Gy) for each liver-case structure (`40` Gy on `PTV/CTV/GTV`
and `0` Gy on all organs at risk and mean-dose entries). -/
def liverDoseLb : LiverStructure → ℝ
  | .ptv => 40
  | .spinalCord => 0
  | .heart => 0
  | .heartMean => 0
  | .liverCtv => 0
  | .others => 0

/-- Prescribed upper dose bounds (in Gy) for each liver-case structure (`50, 20, 40, 10, 50, 45`
Gy across `PTV/CTV/GTV`, `Spinal Chord`, `Heart`, `Heart (mean)`, `Liver-CTV`, and `Others`). -/
def liverDoseUb : LiverStructure → ℝ
  | .ptv => 50
  | .spinalCord => 20
  | .heart => 40
  | .heartMean => 10
  | .liverCtv => 50
  | .others => 45

/-- Every prescribed lower dose bound in the six-structure liver-case table is less than or equal
to the corresponding upper dose bound (`liverDoseLb ≤ liverDoseUb`). -/
theorem liverDoseLb_le_liverDoseUb : liverDoseLb ≤ liverDoseUb := by
  intro s
  cases s <;> norm_num [liverDoseLb, liverDoseUb]

/-- Linear mean-dose interval characterization for `Heart (mean)`:
`structureMeanRow D voxHeart ⬝ᵥ x` lies in `[liverDoseLb .heartMean, liverDoseUb .heartMean]`
if and only if
`0 ≤ structureMeanRow D voxHeart ⬝ᵥ x ∧ structureMeanRow D voxHeart ⬝ᵥ x ≤ 10`. -/
theorem heartMean_dose_mem_Icc_iff {m n : Type*} [Fintype n] (D : Matrix m n ℝ)
    (voxHeart : Finset m) (x : n → ℝ) :
    structureMeanRow D voxHeart ⬝ᵥ x ∈
        Set.Icc (liverDoseLb .heartMean) (liverDoseUb .heartMean) ↔
      0 ≤ structureMeanRow D voxHeart ⬝ᵥ x ∧ structureMeanRow D voxHeart ⬝ᵥ x ≤ 10 := by
  simp [Set.mem_Icc, liverDoseLb, liverDoseUb]

/-- Voxel-wise heart dose bounds `[0, 40]` Gy on a nonempty heart voxel set `voxHeart` imply only
that the heart mean dose lies in `[0, 40]` Gy (`[liverDoseLb .heart, liverDoseUb .heart]`). -/
theorem heartMean_le_of_voxel_bounds {m n : Type*} [Fintype n] {D : Matrix m n ℝ}
    {voxHeart : Finset m} {x : n → ℝ} (hne : voxHeart.Nonempty)
    (hb : ∀ i ∈ voxHeart,
      (D *ᵥ x) i ∈ Set.Icc (liverDoseLb .heart) (liverDoseUb .heart)) :
    structureMeanRow D voxHeart ⬝ᵥ x ∈
      Set.Icc (liverDoseLb .heart) (liverDoseUb .heart) :=
  structureMeanRow_dotProduct_mem_Icc hne hb

/-- Voxel-wise heart bounds `[0, 40]` Gy do not imply the `Heart (mean)` bound `[0, 10]` Gy:
for two heart voxels with dose-influence matrix `!![25; 5]` and unit fluence `![1]`, both voxel
doses (`25` Gy and `5` Gy) satisfy `[0, 40]` Gy while the mean dose is `15` Gy `> 10` Gy,
explaining why the linear `Heart (mean)` row is an independent constraint. -/
theorem not_heartMean_mem_Icc_of_voxel_bounds :
    ∃ (D : Matrix (Fin 2) (Fin 1) ℝ) (x : Fin 1 → ℝ),
      (∀ i, (D *ᵥ x) i ∈ Set.Icc (liverDoseLb .heart) (liverDoseUb .heart)) ∧
      structureMeanRow D Finset.univ ⬝ᵥ x ∉
        Set.Icc (liverDoseLb .heartMean) (liverDoseUb .heartMean) := by
  refine ⟨!![25; 5], ![1], fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [liverDoseLb, liverDoseUb, Matrix.mulVec, dotProduct]
  · simp only [Set.mem_Icc, liverDoseLb, liverDoseUb, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, structureMeanRow_apply, Finset.card_univ,
      Fintype.card_fin, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num

/-- Two-criterion linear objective matrix `Matrix.of ![-structureMeanRow D voxPTV,
structureMeanRow D voxSkin]` combining negated target mean dose (criterion `0`, so minimization
maximizes target mean dose) with healthy-tissue mean dose (criterion `1`, minimized). -/
noncomputable def ptvSkinObjMatrix {m n : Type*} (D : Matrix m n ℝ)
    (voxPTV voxSkin : Finset m) : Matrix (Fin 2) n ℝ :=
  Matrix.of ![-structureMeanRow D voxPTV, structureMeanRow D voxSkin]

theorem ptvSkinObjMatrix_def {m n : Type*} (D : Matrix m n ℝ) (voxPTV voxSkin : Finset m) :
    ptvSkinObjMatrix D voxPTV voxSkin =
      Matrix.of ![-structureMeanRow D voxPTV, structureMeanRow D voxSkin] :=
  rfl

@[simp, grind =]
theorem ptvSkinObjMatrix_apply_zero {m n : Type*} (D : Matrix m n ℝ)
    (voxPTV voxSkin : Finset m) (j : n) :
    ptvSkinObjMatrix D voxPTV voxSkin 0 j = -structureMeanRow D voxPTV j :=
  rfl

@[simp, grind =]
theorem ptvSkinObjMatrix_apply_one {m n : Type*} (D : Matrix m n ℝ)
    (voxPTV voxSkin : Finset m) (j : n) :
    ptvSkinObjMatrix D voxPTV voxSkin 1 j = structureMeanRow D voxSkin j :=
  rfl

/-- Evaluating the first component of `ptvSkinObjMatrix D voxPTV voxSkin *ᵥ x` yields the negated
mean dose `-(structureMeanRow D voxPTV ⬝ᵥ x)` on `voxPTV`. -/
@[simp]
theorem ptvSkinObjMatrix_mulVec_zero {m n : Type*} [Fintype n] (D : Matrix m n ℝ)
    (voxPTV voxSkin : Finset m) (x : n → ℝ) :
    (ptvSkinObjMatrix D voxPTV voxSkin *ᵥ x) 0 = -(structureMeanRow D voxPTV ⬝ᵥ x) := by
  change (-structureMeanRow D voxPTV) ⬝ᵥ x = -(structureMeanRow D voxPTV ⬝ᵥ x)
  exact neg_dotProduct (structureMeanRow D voxPTV) x

/-- Evaluating the second component of `ptvSkinObjMatrix D voxPTV voxSkin *ᵥ x` yields the mean
dose `structureMeanRow D voxSkin ⬝ᵥ x` on `voxSkin`. -/
@[simp]
theorem ptvSkinObjMatrix_mulVec_one {m n : Type*} [Fintype n] (D : Matrix m n ℝ)
    (voxPTV voxSkin : Finset m) (x : n → ℝ) :
    (ptvSkinObjMatrix D voxPTV voxSkin *ᵥ x) 1 = structureMeanRow D voxSkin ⬝ᵥ x :=
  rfl

/-- Full vector evaluation of `ptvSkinObjMatrix D voxPTV voxSkin *ᵥ x` on `Fin 2`. -/
theorem ptvSkinObjMatrix_mulVec {m n : Type*} [Fintype n] (D : Matrix m n ℝ)
    (voxPTV voxSkin : Finset m) (x : n → ℝ) :
    ptvSkinObjMatrix D voxPTV voxSkin *ᵥ x =
      ![-(structureMeanRow D voxPTV ⬝ᵥ x), structureMeanRow D voxSkin ⬝ᵥ x] := by
  ext i
  fin_cases i
  · exact ptvSkinObjMatrix_mulVec_zero D voxPTV voxSkin x
  · exact ptvSkinObjMatrix_mulVec_one D voxPTV voxSkin x

end TwoSidedAndMeanDose

/-! ### Statement discrepancy and sharp repair for relative dose-influence uncertainty -/

section RelativeDoseUncertainty

/-- Literal signed scalar multiple `relErr • imrtTwoSidedCenter D`, which negates the offset on
the lower-bound block `-D` whenever `D` has positive entries. -/
def imrtTwoSidedLiteralOffset {m n : Type*} (relErr : ℝ) (D : Matrix m n ℝ) :
    Matrix (m ⊕ m) n ℝ :=
  relErr • imrtTwoSidedCenter D

theorem imrtTwoSidedLiteralOffset_def {m n : Type*} (relErr : ℝ) (D : Matrix m n ℝ) :
    imrtTwoSidedLiteralOffset relErr D = relErr • imrtTwoSidedCenter D :=
  rfl

@[simp, grind =]
theorem imrtTwoSidedLiteralOffset_apply_inl {m n : Type*} (relErr : ℝ) (D : Matrix m n ℝ)
    (i : m) (j : n) :
    imrtTwoSidedLiteralOffset relErr D (Sum.inl i) j = relErr * D i j :=
  rfl

@[simp, grind =]
theorem imrtTwoSidedLiteralOffset_apply_inr {m n : Type*} (relErr : ℝ) (D : Matrix m n ℝ)
    (i : m) (j : n) :
    imrtTwoSidedLiteralOffset relErr D (Sum.inr i) j = relErr * -D i j :=
  rfl

/-- Repaired entrywise-magnitude relative offset matrix
`Matrix.fromRows (relErr • |D|) (relErr • |D|)` (`= relErr • |imrtTwoSidedCenter D|`), assigning
nonnegative radius `relErr * |D i j|` to both the upper-bound and lower-bound blocks. -/
def imrtTwoSidedOffset {m n : Type*} (relErr : ℝ) (D : Matrix m n ℝ) :
    Matrix (m ⊕ m) n ℝ :=
  Matrix.fromRows (relErr • Matrix.of fun i j ↦ |D i j|)
    (relErr • Matrix.of fun i j ↦ |D i j|)

theorem imrtTwoSidedOffset_def {m n : Type*} (relErr : ℝ) (D : Matrix m n ℝ) :
    imrtTwoSidedOffset relErr D =
      Matrix.fromRows (relErr • Matrix.of fun i j ↦ |D i j|)
        (relErr • Matrix.of fun i j ↦ |D i j|) :=
  rfl

@[simp, grind =]
theorem imrtTwoSidedOffset_apply_inl {m n : Type*} (relErr : ℝ) (D : Matrix m n ℝ)
    (i : m) (j : n) :
    imrtTwoSidedOffset relErr D (Sum.inl i) j = relErr * |D i j| :=
  rfl

@[simp, grind =]
theorem imrtTwoSidedOffset_apply_inr {m n : Type*} (relErr : ℝ) (D : Matrix m n ℝ)
    (i : m) (j : n) :
    imrtTwoSidedOffset relErr D (Sum.inr i) j = relErr * |D i j| :=
  rfl

/-- `imrtTwoSidedOffset relErr D` equals `relErr` times the entrywise absolute value of
`imrtTwoSidedCenter D`. -/
theorem imrtTwoSidedOffset_eq_smul_abs {m n : Type*} (relErr : ℝ) (D : Matrix m n ℝ) :
    imrtTwoSidedOffset relErr D =
      relErr • Matrix.of fun k j ↦ |imrtTwoSidedCenter D k j| := by
  ext (i | i) j <;> simp [abs_neg]

/-- When the dose-influence matrix `D` is entrywise nonnegative (`0 ≤ D`),
`imrtTwoSidedOffset relErr D` simplifies to `Matrix.fromRows (relErr • D) (relErr • D)`. -/
theorem imrtTwoSidedOffset_of_nonneg {m n : Type*} (relErr : ℝ) {D : Matrix m n ℝ}
    (hD : 0 ≤ D) :
    imrtTwoSidedOffset relErr D = Matrix.fromRows (relErr • D) (relErr • D) := by
  ext (i | i) j <;> simp [abs_of_nonneg (hD i j)]

/-- Whenever `D i₀ j₀ > 0`, `relErr > 0`, and `r > 0`, the literal offset
`imrtTwoSidedLiteralOffset relErr D` inverts the interval matrix bounds at `(Sum.inr i₀, j₀)`,
causing `intervalMatrix (lowerMatR ...) (upperMatR ...)` to be empty. -/
theorem intervalMatrix_imrtTwoSidedLiteralOffset_eq_empty_of_pos {m n : Type*}
    {D : Matrix m n ℝ} {relErr r : ℝ} {i₀ : m} {j₀ : n}
    (hD : 0 < D i₀ j₀) (hrel : 0 < relErr) (hr : 0 < r) :
    ¬ (lowerMatR (imrtTwoSidedCenter D) (imrtTwoSidedLiteralOffset relErr D) r ≤
        upperMatR (imrtTwoSidedCenter D) (imrtTwoSidedLiteralOffset relErr D) r) ∧
      intervalMatrix
        (lowerMatR (imrtTwoSidedCenter D) (imrtTwoSidedLiteralOffset relErr D) r)
        (upperMatR (imrtTwoSidedCenter D) (imrtTwoSidedLiteralOffset relErr D) r) = ∅ := by
  have hnot_le :
      ¬ (lowerMatR (imrtTwoSidedCenter D) (imrtTwoSidedLiteralOffset relErr D) r ≤
          upperMatR (imrtTwoSidedCenter D) (imrtTwoSidedLiteralOffset relErr D) r) := by
    rw [matrix_le_iff]
    intro hle
    have hij := hle (Sum.inr i₀) j₀
    simp only [lowerMatR_apply, upperMatR_apply, imrtTwoSidedCenter_apply_inr,
      imrtTwoSidedLiteralOffset_apply_inr] at hij
    have hprod : 0 < r * (relErr * D i₀ j₀) := mul_pos hr (mul_pos hrel hD)
    linarith
  refine ⟨hnot_le, Set.not_nonempty_iff_eq_empty.mp ?_⟩
  rw [intervalMatrix_nonempty_iff]
  exact hnot_le

/-- **Concrete radiotherapy counterexample (part 1 — inverted interval bounds and empty uncertainty
set)**: for the positive `1 × 1` dose-influence matrix `D = Matrix.of ![![1]]` (`0 < D 0 0`) and
`2%` relative error `relErr = 2 / 100` at robustness level `r = 1`, the literal offset
`imrtTwoSidedLiteralOffset (2 / 100) D` violates `lowerMatR ≤ upperMatR` and yields an empty
interval matrix. -/
theorem literalOffset_counterexample_empty_interval :
    let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    0 < D 0 0 ∧
      ¬ (lowerMatR (imrtTwoSidedCenter D) (imrtTwoSidedLiteralOffset (2 / 100) D) 1 ≤
          upperMatR (imrtTwoSidedCenter D) (imrtTwoSidedLiteralOffset (2 / 100) D) 1) ∧
      intervalMatrix
        (lowerMatR (imrtTwoSidedCenter D) (imrtTwoSidedLiteralOffset (2 / 100) D) 1)
        (upperMatR (imrtTwoSidedCenter D) (imrtTwoSidedLiteralOffset (2 / 100) D) 1) = ∅ := by
  dsimp only
  have hpos : (0 : ℝ) < (Matrix.of ![![(1 : ℝ)]] : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by norm_num
  have hemp := intervalMatrix_imrtTwoSidedLiteralOffset_eq_empty_of_pos hpos
    (by norm_num : (0 : ℝ) < 2 / 100) zero_lt_one
  exact ⟨hpos, hemp.1, hemp.2⟩

/-- **Concrete radiotherapy counterexample (part 2 — false `r = 1` QCQP feasibility violating `-2%`
dose robustness)**: for `D = Matrix.of ![![1]]`, PTV dose bounds `bLb = ![40]` and `bUb = ![50]`,
fluence bounds `ℓ = ![0]` and `u = ![50]`, and nominal boundary fluence `x = ![40]` (`0 ≤ x ≤ 50`
and `40 ≤ D *ᵥ x ≤ 50`), the triple `(x, 0, 1)` belongs to `irQCQPFeasibleSet` under
`imrtTwoSidedLiteralOffset (2 / 100) D`, yet the `-2%` perturbed matrix
`D_pert = (1 - 2 / 100) • D` belongs to `intervalMatrix ((1 - 2 / 100) • D) ((1 + 2 / 100) • D)`
and violates the lower PTV bound `bLb ≤ D_pert *ᵥ x` (`39.2 < 40`), while the repaired offset
`imrtTwoSidedOffset (2 / 100) D` rejects `(x, 0, 1)`. -/
theorem literalOffset_counterexample_violates_robustness :
    let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let bLb : Fin 1 → ℝ := ![40]
    let bUb : Fin 1 → ℝ := ![50]
    let ℓ : Fin 1 → ℝ := ![0]
    let u : Fin 1 → ℝ := ![50]
    let x : Fin 1 → ℝ := ![40]
    let D_pert : Matrix (Fin 1) (Fin 1) ℝ := ((1 - 2 / 100 : ℝ) • D)
    0 ≤ x ∧ x ≤ u ∧ bLb ≤ D *ᵥ x ∧ D *ᵥ x ≤ bUb ∧
      (x, (0 : Fin 1 → ℝ), (1 : ℝ)) ∈
        irQCQPFeasibleSet (imrtTwoSidedCenter D) (imrtTwoSidedLiteralOffset (2 / 100) D)
          (imrtTwoSidedRhs bUb bLb) 0 ℓ u ∧
      D_pert ∈ intervalMatrix ((1 - 2 / 100 : ℝ) • D) ((1 + 2 / 100 : ℝ) • D) ∧
      ¬ (bLb ≤ D_pert *ᵥ x) ∧
      (x, (0 : Fin 1 → ℝ), (1 : ℝ)) ∉
        irQCQPFeasibleSet (imrtTwoSidedCenter D) (imrtTwoSidedOffset (2 / 100) D)
          (imrtTwoSidedRhs bUb bLb) 0 ℓ u := by
  dsimp only
  refine ⟨fun i ↦ by fin_cases i; norm_num,
    fun i ↦ by fin_cases i; norm_num,
    fun i ↦ by fin_cases i; simp [Matrix.mulVec, dotProduct],
    fun i ↦ by fin_cases i; simp [Matrix.mulVec, dotProduct]; norm_num,
    ?_, ?_, ?_, ?_⟩
  · rw [mem_irQCQPFeasibleSet_iff]
    refine ⟨fun i ↦ by fin_cases i; norm_num,
      fun i ↦ by fin_cases i; norm_num,
      ⟨zero_le_one, le_rfl⟩,
      ?_,
      fun i ↦ by fin_cases i; norm_num,
      fun i ↦ by fin_cases i; norm_num⟩
    rintro (i | i) <;> fin_cases i <;>
      · simp only [imrtTwoSidedCenter_def, imrtTwoSidedLiteralOffset_def, imrtTwoSidedRhs_def,
          Matrix.fromRows_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.mulVec_zero,
          smul_zero, sub_zero, add_zero, one_smul, Pi.sub_apply, Pi.add_apply, Pi.zero_apply,
          Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, Pi.neg_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul]
        norm_num
  · rw [mem_intervalMatrix_iff]
    refine ⟨le_rfl, fun i j ↦ ?_⟩
    fin_cases i; fin_cases j
    norm_num [Matrix.of_apply]
  · intro hle
    have h0 := hle 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, smul_eq_mul] at h0
    norm_num at h0
  · rw [mem_irQCQPFeasibleSet_iff]
    intro hmem
    have hinr := hmem.2.2.2.1 (Sum.inr 0)
    simp only [imrtTwoSidedCenter_def, imrtTwoSidedOffset_def, imrtTwoSidedRhs_def,
      Matrix.fromRows_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.mulVec_zero,
      smul_zero, sub_zero, add_zero, one_smul, Pi.sub_apply, Pi.add_apply, Pi.zero_apply,
      Sum.elim_inr, Pi.smul_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul] at hinr
    norm_num at hinr

/-- For any nonnegative relative error `0 ≤ relErr` and any matrix `D : Matrix m n ℝ`, the
entrywise-magnitude offset `imrtTwoSidedOffset relErr D` is entrywise nonnegative. -/
theorem imrtTwoSidedOffset_nonneg {m n : Type*} {relErr : ℝ} (hrel : 0 ≤ relErr)
    (D : Matrix m n ℝ) : 0 ≤ imrtTwoSidedOffset relErr D := by
  rintro (i | i) j <;> exact mul_nonneg hrel (abs_nonneg (D i j))

/-- For `0 ≤ relErr` and `0 ≤ r`, the scaled interval matrix built from `imrtTwoSidedCenter D` and
`imrtTwoSidedOffset relErr D` satisfies `lowerMatR ≤ upperMatR` and is nonempty. -/
theorem imrtTwoSidedOffset_intervalMatrix_nonempty {m n : Type*} {relErr r : ℝ}
    (hrel : 0 ≤ relErr) (hr : 0 ≤ r) (D : Matrix m n ℝ) :
    lowerMatR (imrtTwoSidedCenter D) (imrtTwoSidedOffset relErr D) r ≤
        upperMatR (imrtTwoSidedCenter D) (imrtTwoSidedOffset relErr D) r ∧
      (intervalMatrix
        (lowerMatR (imrtTwoSidedCenter D) (imrtTwoSidedOffset relErr D) r)
        (upperMatR (imrtTwoSidedCenter D) (imrtTwoSidedOffset relErr D) r)).Nonempty := by
  have hle :
      lowerMatR (imrtTwoSidedCenter D) (imrtTwoSidedOffset relErr D) r ≤
        upperMatR (imrtTwoSidedCenter D) (imrtTwoSidedOffset relErr D) r :=
    lowerMatR_le_upperMatR hr (imrtTwoSidedOffset_nonneg hrel D)
  exact ⟨hle, intervalMatrix_nonempty_iff.mpr hle⟩

/-- Explicit block decomposition of
`upperMatR (imrtTwoSidedCenter D) (imrtTwoSidedOffset relErr D) r` when `0 ≤ D`: the upper row
block is `(1 + r * relErr) • D` and the lower row block is `-((1 - r * relErr) • D)`. -/
theorem upperMatR_imrtTwoSidedOffset_of_nonneg {m n : Type*} {D : Matrix m n ℝ}
    (hD : 0 ≤ D) (relErr r : ℝ) :
    upperMatR (imrtTwoSidedCenter D) (imrtTwoSidedOffset relErr D) r =
      Matrix.fromRows ((1 + r * relErr) • D) (-((1 - r * relErr) • D)) := by
  ext (i | i) j
  · simp only [upperMatR_apply, imrtTwoSidedCenter_apply_inl, imrtTwoSidedOffset_apply_inl,
      abs_of_nonneg (hD i j), Matrix.fromRows_apply_inl, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [upperMatR_apply, imrtTwoSidedCenter_apply_inr, imrtTwoSidedOffset_apply_inr,
      abs_of_nonneg (hD i j), Matrix.fromRows_apply_inr, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring

/-- **Sharp relative dose-influence robustness characterization**: for any entrywise nonnegative
dose-influence matrix `0 ≤ D`, relative error `0 ≤ relErr`, robustness scaling `0 ≤ r`, and
nonnegative fluence vector `0 ≤ x`, the stacked robust upper inequality
`upperMatR (imrtTwoSidedCenter D) (imrtTwoSidedOffset relErr D) r *ᵥ x ≤ imrtTwoSidedRhs bUb bLb`
holds if and only if every perturbed dose-influence matrix
`D_tilde ∈ intervalMatrix ((1 - r * relErr) • D) ((1 + r * relErr) • D)` satisfies the two-sided
dose bounds `bLb ≤ D_tilde *ᵥ x ∧ D_tilde *ᵥ x ≤ bUb`. -/
theorem upperMatR_imrtTwoSidedOffset_mulVec_le_iff {m n : Type*} [Fintype n]
    {D : Matrix m n ℝ} {relErr r : ℝ} {x : n → ℝ} (bUb bLb : m → ℝ)
    (hD : 0 ≤ D) (hrel : 0 ≤ relErr) (hr : 0 ≤ r) (hx : 0 ≤ x) :
    upperMatR (imrtTwoSidedCenter D) (imrtTwoSidedOffset relErr D) r *ᵥ x ≤
        imrtTwoSidedRhs bUb bLb ↔
      ∀ D_tilde ∈ intervalMatrix ((1 - r * relErr) • D) ((1 + r * relErr) • D),
        bLb ≤ D_tilde *ᵥ x ∧ D_tilde *ᵥ x ≤ bUb := by
  rw [upperMatR_imrtTwoSidedOffset_of_nonneg hD relErr r, Matrix.fromRows_mulVec,
    Matrix.neg_mulVec]
  have hD_le : ((1 - r * relErr) • D) ≤ ((1 + r * relErr) • D) := fun i j ↦ by
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hnn : 0 ≤ r * relErr * D i j := mul_nonneg (mul_nonneg hr hrel) (hD i j)
    linarith
  constructor
  · intro h D_tilde hmem
    rw [mem_intervalMatrix_iff] at hmem
    rcases hmem with ⟨hlo, hhi⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hinr := h (Sum.inr i)
      simp only [Sum.elim_inr, imrtTwoSidedRhs_inr, Pi.neg_apply] at hinr
      have hblb : bLb i ≤ (((1 - r * relErr) • D) *ᵥ x) i := by linarith
      refine hblb.trans ?_
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hlo i j) (hx j)
    · have hinl : (((1 + r * relErr) • D) *ᵥ x) i ≤ bUb i := h (Sum.inl i)
      refine (?_ : (D_tilde *ᵥ x) i ≤ (((1 + r * relErr) • D) *ᵥ x) i).trans hinl
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hhi i j) (hx j)
  · intro hall
    have hlo_mem := (endpoints_mem_intervalMatrix hD_le).1
    have hhi_mem := (endpoints_mem_intervalMatrix hD_le).2
    rintro (i | i)
    · exact (hall _ hhi_mem).2 i
    · simp only [Sum.elim_inr, imrtTwoSidedRhs_inr, Pi.neg_apply]
      exact neg_le_neg ((hall _ hlo_mem).1 i)

/-- **QCQP feasibility characterization under `imrtTwoSidedOffset`**: for `0 ≤ D` and
`0 ≤ relErr`, a nonnegative-fluence triple `(x, 0, r)` belongs to
`irQCQPFeasibleSet (imrtTwoSidedCenter D) (imrtTwoSidedOffset relErr D) (imrtTwoSidedRhs bUb bLb)
0 ℓ u` if and only if `0 ≤ x`, `r ∈ [0, 1]`, `ℓ ≤ x ≤ u`, and `bLb ≤ D_tilde *ᵥ x ≤ bUb` holds for
every `D_tilde ∈ intervalMatrix ((1 - r * relErr) • D) ((1 + r * relErr) • D)`. -/
theorem mem_irQCQPFeasibleSet_imrtTwoSidedOffset_iff {m n : Type*} [Fintype n]
    {D : Matrix m n ℝ} {relErr : ℝ} {bUb bLb : m → ℝ} {ℓ u x : n → ℝ} {r : ℝ}
    (hD : 0 ≤ D) (hrel : 0 ≤ relErr) :
    (x, (0 : n → ℝ), r) ∈
        irQCQPFeasibleSet (imrtTwoSidedCenter D) (imrtTwoSidedOffset relErr D)
          (imrtTwoSidedRhs bUb bLb) 0 ℓ u ↔
      0 ≤ x ∧ r ∈ Set.Icc (0 : ℝ) 1 ∧ ℓ ≤ x ∧ x ≤ u ∧
        ∀ D_tilde ∈ intervalMatrix ((1 - r * relErr) • D) ((1 + r * relErr) • D),
          bLb ≤ D_tilde *ᵥ x ∧ D_tilde *ᵥ x ≤ bUb := by
  rw [mem_irQCQPFeasibleSet_iff_mem_robLPFeasibleSet, mem_robLPFeasibleSet_iff, lowerVecR_def]
  simp only [Matrix.mulVec_zero, sub_zero, smul_zero, le_refl, true_and]
  constructor
  · rintro ⟨hr, hx, hcon, hℓ, hu⟩
    exact ⟨hx, hr, hℓ, hu,
      (upperMatR_imrtTwoSidedOffset_mulVec_le_iff bUb bLb hD hrel hr.1 hx).mp hcon⟩
  · rintro ⟨hx, hr, hℓ, hu, hall⟩
    exact ⟨hr, hx,
      (upperMatR_imrtTwoSidedOffset_mulVec_le_iff bUb bLb hD hrel hr.1 hx).mpr hall, hℓ, hu⟩

end RelativeDoseUncertainty

/-! ### Nonnegative-fluence variable elimination (`x_- = 0`) -/

section VariableElimination

/-- Reduced inverse-robust QCQP feasible set over nonnegative-fluence pairs `(x, r) : (n → ℝ) × ℝ`
obtained by eliminating the negative-part variable `xNeg = 0`. -/
def nonnegIRQCQPFeasibleSet {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) : Set ((n → ℝ) × ℝ) :=
  {xr | 0 ≤ xr.1 ∧ xr.2 ∈ Set.Icc (0 : ℝ) 1 ∧
    A_c *ᵥ xr.1 + xr.2 • (A_δ *ᵥ xr.1) + xr.2 • b_δ - b_c ≤ 0 ∧
    ℓ ≤ xr.1 ∧ xr.1 ≤ u}

theorem nonnegIRQCQPFeasibleSet_def {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) :
    nonnegIRQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u =
      {xr | 0 ≤ xr.1 ∧ xr.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        A_c *ᵥ xr.1 + xr.2 • (A_δ *ᵥ xr.1) + xr.2 • b_δ - b_c ≤ 0 ∧
        ℓ ≤ xr.1 ∧ xr.1 ≤ u} :=
  rfl

@[simp, grind =]
theorem mem_nonnegIRQCQPFeasibleSet_iff {m n : Type*} [Fintype n] {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} {xr : (n → ℝ) × ℝ} :
    xr ∈ nonnegIRQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u ↔
      0 ≤ xr.1 ∧ xr.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        A_c *ᵥ xr.1 + xr.2 • (A_δ *ᵥ xr.1) + xr.2 • b_δ - b_c ≤ 0 ∧
        ℓ ≤ xr.1 ∧ xr.1 ≤ u :=
  Iff.rfl

/-- Multi-criteria objective vector `(G *ᵥ xr.1, -xr.2)` of the reduced nonnegative-fluence
inverse-robust QCQP indexed by `k ⊕ Unit`. -/
def nonnegIRQCQPObj {k n : Type*} [Fintype n] (G : Matrix k n ℝ) (xr : (n → ℝ) × ℝ) :
    k ⊕ Unit → ℝ :=
  Sum.elim (G *ᵥ xr.1) (fun _ ↦ -xr.2)

theorem nonnegIRQCQPObj_def {k n : Type*} [Fintype n] (G : Matrix k n ℝ)
    (xr : (n → ℝ) × ℝ) :
    nonnegIRQCQPObj G xr = Sum.elim (G *ᵥ xr.1) (fun _ ↦ -xr.2) :=
  rfl

@[simp, grind =]
theorem nonnegIRQCQPObj_inl {k n : Type*} [Fintype n] (G : Matrix k n ℝ)
    (xr : (n → ℝ) × ℝ) (i : k) :
    nonnegIRQCQPObj G xr (Sum.inl i) = (G *ᵥ xr.1) i :=
  rfl

@[simp, grind =]
theorem nonnegIRQCQPObj_inr {k n : Type*} [Fintype n] (G : Matrix k n ℝ)
    (xr : (n → ℝ) × ℝ) (u : Unit) :
    nonnegIRQCQPObj G xr (Sum.inr u) = -xr.2 :=
  rfl

/-- Reformulation of `nonnegIRQCQPFeasibleSet` at fixed robustness level `r` in terms of
`upperMatR A_c A_δ r *ᵥ x ≤ lowerVecR b_c b_δ r`. -/
theorem mem_nonnegIRQCQPFeasibleSet_iff_upperMatR_le {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u x : n → ℝ} {r : ℝ} :
    (x, r) ∈ nonnegIRQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u ↔
      0 ≤ x ∧ r ∈ Set.Icc (0 : ℝ) 1 ∧
        upperMatR A_c A_δ r *ᵥ x ≤ lowerVecR b_c b_δ r ∧ ℓ ≤ x ∧ x ≤ u := by
  rw [mem_nonnegIRQCQPFeasibleSet_iff, upperMatR_def, lowerVecR_def, Matrix.add_mulVec,
    Matrix.smul_mulVec]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  simp only [Pi.le_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  exact forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Zero-negative-part embedding equivalence**: `(x, 0, r)` belongs to `irQCQPFeasibleSet` if and
only if `(x, r)` belongs to `nonnegIRQCQPFeasibleSet`. -/
theorem mem_irQCQPFeasibleSet_zero_iff {m n : Type*} [Fintype n] {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} {ℓ u x : n → ℝ} {r : ℝ} :
    (x, (0 : n → ℝ), r) ∈ irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u ↔
      (x, r) ∈ nonnegIRQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u := by
  rw [mem_irQCQPFeasibleSet_iff, mem_nonnegIRQCQPFeasibleSet_iff]
  simp only [Matrix.mulVec_zero, smul_zero, sub_zero, add_zero, le_refl, true_and]

/-- **Objective preservation under the zero-negative-part embedding `(x, r) ↦ (x, 0, r)`**. -/
@[simp]
theorem irQCQPObj_zero {k n : Type*} [Fintype n] (G : Matrix k n ℝ) (x : n → ℝ) (r : ℝ) :
    irQCQPObj G (x, 0, r) = nonnegIRQCQPObj G (x, r) := by
  ext (i | u)
  · simp [irQCQPObj_inl, nonnegIRQCQPObj_inl]
  · simp [irQCQPObj_inr, nonnegIRQCQPObj_inr]

/-- **Objective preservation under difference projection `p ↦ (p.1 - p.2.1, p.2.2)`**. -/
@[simp]
theorem nonnegIRQCQPObj_sub {k n : Type*} [Fintype n] (G : Matrix k n ℝ)
    (p : (n → ℝ) × (n → ℝ) × ℝ) :
    nonnegIRQCQPObj G (p.1 - p.2.1, p.2.2) = irQCQPObj G p := by
  ext (i | u)
  · rfl
  · rfl

/-- Collapsing `(xPos, xNeg, r)` to `(xPos - xNeg, 0, r)` preserves `irQCQPObj G` identically. -/
theorem irQCQPObj_sub_zero_eq {k n : Type*} [Fintype n] (G : Matrix k n ℝ)
    (p : (n → ℝ) × (n → ℝ) × ℝ) :
    irQCQPObj G (p.1 - p.2.1, 0, p.2.2) = irQCQPObj G p := by
  rw [irQCQPObj_zero, nonnegIRQCQPObj_sub]

/-- **Difference-projection feasibility (`x_- = 0` variable elimination)**: when `0 ≤ ℓ` and
`0 ≤ A_δ`, for every split triple `p = (xPos, xNeg, r)` feasible in `irQCQPFeasibleSet`, the
collapsed pair `(p.1 - p.2.1, p.2.2)` is feasible in `nonnegIRQCQPFeasibleSet` (and hence
`(p.1 - p.2.1, 0, p.2.2)` is feasible in `irQCQPFeasibleSet` with the exact same objective
vector). -/
theorem sub_mem_nonnegIRQCQPFeasibleSet {m n : Type*} [Fintype n] {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} {p : (n → ℝ) × (n → ℝ) × ℝ}
    (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A_δ) (hp : p ∈ irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) :
    (p.1 - p.2.1, p.2.2) ∈ nonnegIRQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u := by
  rw [mem_irQCQPFeasibleSet_iff] at hp
  rcases hp with ⟨_, hxNeg, hr, hcon, hlo, hhi⟩
  rw [mem_nonnegIRQCQPFeasibleSet_iff]
  refine ⟨hℓ.trans hlo, hr, fun i ↦ ?_, hlo, hhi⟩
  have hAn_nonneg : 0 ≤ (A_δ *ᵥ p.2.1) i :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hxNeg j)
  have hrAn_nonneg : 0 ≤ p.2.2 * (A_δ *ᵥ p.2.1) i := mul_nonneg hr.1 hAn_nonneg
  have hci := hcon i
  simp only [Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul] at hci ⊢
  linarith

/-- Corollary of `sub_mem_nonnegIRQCQPFeasibleSet`: under `0 ≤ ℓ` and `0 ≤ A_δ`, every
`p ∈ irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u` projects to `(p.1 - p.2.1, 0, p.2.2)` inside
`irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u`. -/
theorem sub_zero_mem_irQCQPFeasibleSet {m n : Type*} [Fintype n] {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} {p : (n → ℝ) × (n → ℝ) × ℝ}
    (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A_δ) (hp : p ∈ irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) :
    (p.1 - p.2.1, 0, p.2.2) ∈ irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u :=
  mem_irQCQPFeasibleSet_zero_iff.mpr (sub_mem_nonnegIRQCQPFeasibleSet hℓ hA hp)

/-- Under `0 ≤ ℓ` and `0 ≤ A_δ`, the feasible objective image of the reduced nonnegative-fluence
QCQP coincides with the feasible objective image of the full split inverse-robust QCQP. -/
theorem image_nonnegIRQCQPObj_eq_image_irQCQPObj {k m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} (G : Matrix k n ℝ)
    (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A_δ) :
    nonnegIRQCQPObj G '' nonnegIRQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u =
      irQCQPObj G '' irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u := by
  ext y
  constructor
  · rintro ⟨⟨x, r⟩, hxr, rfl⟩
    exact ⟨(x, 0, r), mem_irQCQPFeasibleSet_zero_iff.mpr hxr, irQCQPObj_zero G x r⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1 - p.2.1, p.2.2), sub_mem_nonnegIRQCQPFeasibleSet hℓ hA hp,
      nonnegIRQCQPObj_sub G p⟩

/-- Under `0 ≤ ℓ` and `0 ≤ A_δ`, `(x, r)` is Pareto efficient for `nonnegIRQCQPObj G` on
`nonnegIRQCQPFeasibleSet` if and only if `(x, 0, r)` is Pareto efficient for `irQCQPObj G` on
`irQCQPFeasibleSet`. -/
theorem isEfficient_nonnegIRQCQP_iff_zero {k m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} (G : Matrix k n ℝ)
    (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A_δ) {x : n → ℝ} {r : ℝ} :
    Multiobjective.IsEfficient (nonnegIRQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u)
        (nonnegIRQCQPObj G) (x, r) ↔
      Multiobjective.IsEfficient (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u)
        (irQCQPObj G) (x, 0, r) := by
  rw [Multiobjective.isEfficient_iff, Multiobjective.isEfficient_iff,
    mem_irQCQPFeasibleSet_zero_iff, irQCQPObj_zero]
  refine and_congr_right fun _ ↦ ⟨fun h p hp hlt ↦ ?_, fun h xr hxr hlt ↦ ?_⟩
  · rw [← nonnegIRQCQPObj_sub G p] at hlt
    exact h (p.1 - p.2.1, p.2.2) (sub_mem_nonnegIRQCQPFeasibleSet hℓ hA hp) hlt
  · refine h (xr.1, 0, xr.2) (mem_irQCQPFeasibleSet_zero_iff.mpr hxr) ?_
    simpa only [irQCQPObj_zero] using hlt

/-- Under `0 ≤ ℓ` and `0 ≤ A_δ`, `(x, r)` is weakly Pareto efficient for `nonnegIRQCQPObj G` on
`nonnegIRQCQPFeasibleSet` if and only if `(x, 0, r)` is weakly Pareto efficient for `irQCQPObj G`
on `irQCQPFeasibleSet`. -/
theorem isWeaklyEfficient_nonnegIRQCQP_iff_zero {k m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} (G : Matrix k n ℝ)
    (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A_δ) {x : n → ℝ} {r : ℝ} :
    Multiobjective.IsWeaklyEfficient (nonnegIRQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u)
        (nonnegIRQCQPObj G) (x, r) ↔
      Multiobjective.IsWeaklyEfficient (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u)
        (irQCQPObj G) (x, 0, r) := by
  rw [Multiobjective.isWeaklyEfficient_iff, Multiobjective.isWeaklyEfficient_iff,
    mem_irQCQPFeasibleSet_zero_iff, irQCQPObj_zero]
  refine and_congr_right fun _ ↦ ⟨fun h p hp hdom ↦ ?_, fun h xr hxr hdom ↦ ?_⟩
  · rw [← nonnegIRQCQPObj_sub G p] at hdom
    exact h (p.1 - p.2.1, p.2.2) (sub_mem_nonnegIRQCQPFeasibleSet hℓ hA hp) hdom
  · refine h (xr.1, 0, xr.2) (mem_irQCQPFeasibleSet_zero_iff.mpr hxr) ?_
    simpa only [irQCQPObj_zero] using hdom

/-- **Exact Pareto-front invariance under `x_- = 0` variable elimination**: when `0 ≤ ℓ` and
`0 ≤ A_δ`, eliminating `xNeg` leaves `Multiobjective.paretoFront` unchanged. -/
theorem paretoFront_nonnegIRQCQP_eq {k m n : Type*} [Fintype n] {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} (G : Matrix k n ℝ) (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A_δ) :
    Multiobjective.paretoFront (nonnegIRQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u)
        (nonnegIRQCQPObj G) =
      Multiobjective.paretoFront (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G) := by
  ext y
  rw [Multiobjective.mem_paretoFront_iff, Multiobjective.mem_paretoFront_iff]
  constructor
  · rintro ⟨⟨x, r⟩, heff, rfl⟩
    exact ⟨(x, 0, r), (isEfficient_nonnegIRQCQP_iff_zero G hℓ hA).mp heff, irQCQPObj_zero G x r⟩
  · rintro ⟨p, heff, rfl⟩
    rw [Multiobjective.isEfficient_iff] at heff
    refine ⟨(p.1 - p.2.1, p.2.2), ?_, nonnegIRQCQPObj_sub G p⟩
    rw [Multiobjective.isEfficient_iff, nonnegIRQCQPObj_sub]
    refine ⟨sub_mem_nonnegIRQCQPFeasibleSet hℓ hA heff.1, fun xr hxr hlt ↦ ?_⟩
    refine heff.2 (xr.1, 0, xr.2) (mem_irQCQPFeasibleSet_zero_iff.mpr hxr) ?_
    simpa only [irQCQPObj_zero] using hlt

/-- **Exact weak-Pareto-front invariance under `x_- = 0` variable elimination**: when `0 ≤ ℓ` and
`0 ≤ A_δ`, eliminating `xNeg` leaves `Multiobjective.weakParetoFront` unchanged. -/
theorem weakParetoFront_nonnegIRQCQP_eq {k m n : Type*} [Fintype n] {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} (G : Matrix k n ℝ) (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A_δ) :
    Multiobjective.weakParetoFront (nonnegIRQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u)
        (nonnegIRQCQPObj G) =
      Multiobjective.weakParetoFront (irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u) (irQCQPObj G) := by
  ext y
  rw [Multiobjective.mem_weakParetoFront_iff, Multiobjective.mem_weakParetoFront_iff]
  constructor
  · rintro ⟨⟨x, r⟩, heff, rfl⟩
    exact ⟨(x, 0, r), (isWeaklyEfficient_nonnegIRQCQP_iff_zero G hℓ hA).mp heff,
      irQCQPObj_zero G x r⟩
  · rintro ⟨p, heff, rfl⟩
    rw [Multiobjective.isWeaklyEfficient_iff] at heff
    refine ⟨(p.1 - p.2.1, p.2.2), ?_, nonnegIRQCQPObj_sub G p⟩
    rw [Multiobjective.isWeaklyEfficient_iff, nonnegIRQCQPObj_sub]
    refine ⟨sub_mem_nonnegIRQCQPFeasibleSet hℓ hA heff.1, fun xr hxr hdom ↦ ?_⟩
    refine heff.2 (xr.1, 0, xr.2) (mem_irQCQPFeasibleSet_zero_iff.mpr hxr) ?_
    simpa only [irQCQPObj_zero] using hdom

end VariableElimination

/-! ### Dimension reduction and high-dimensional uncertainty-volume distortion -/

section DimensionAndVolumeDistortion

/-- Index type `(n ⊕ n) ⊕ Unit ⊕ Unit` for the homogenized split QCQP decision vector
`(xPos, xNeg, r, x₀)` before eliminating `xNeg = 0`. -/
abbrev HomogenizedSplitVarIdx (n : Type*) : Type _ :=
  (n ⊕ n) ⊕ Unit ⊕ Unit

/-- Index type `n ⊕ Unit ⊕ Unit` for the homogenized reduced QCQP decision vector `(x, r, x₀)`
after eliminating `xNeg = 0`. -/
abbrev HomogenizedReducedVarIdx (n : Type*) : Type _ :=
  n ⊕ Unit ⊕ Unit

/-- Variable count `2 * Fintype.card n + 2` of the homogenized split QCQP over `n` beamlets. -/
theorem homogenizedSplitVarCard_eq (n : Type*) [Fintype n] :
    Fintype.card (HomogenizedSplitVarIdx n) = 2 * Fintype.card n + 2 := by
  simp only [HomogenizedSplitVarIdx, Fintype.card_sum, Fintype.card_unique]
  ring

/-- Variable count `Fintype.card n + 2` of the homogenized reduced QCQP over `n` beamlets after
eliminating `xNeg = 0`. -/
theorem homogenizedReducedVarCard_eq (n : Type*) [Fintype n] :
    Fintype.card (HomogenizedReducedVarIdx n) = Fintype.card n + 2 := by
  simp only [HomogenizedReducedVarIdx, Fintype.card_sum, Fintype.card_unique]

/-- Monomial volume utility `volumeUtility p r = r ^ p` measuring the relative `p`-dimensional
hyper-rectangle volume of the scaled interval uncertainty set at robustness level `r`. -/
def volumeUtility (p : ℕ) (r : ℝ) : ℝ :=
  r ^ p

theorem volumeUtility_def (p : ℕ) (r : ℝ) :
    volumeUtility p r = r ^ p :=
  rfl

@[simp, grind =]
theorem volumeUtility_apply (p : ℕ) (r : ℝ) :
    volumeUtility p r = r ^ p :=
  rfl

/-- For `r ∈ [0, 1]`, `volumeUtility p r` lies in `[0, 1]`. -/
theorem volumeUtility_mem_Icc {p : ℕ} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    volumeUtility p r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pow_nonneg hr.1 p, pow_le_one₀ hr.1 hr.2⟩

/-- Strict monotonicity of `volumeUtility p` on `[0, ∞)` whenever `p ≠ 0`. -/
theorem strictMonoOn_volumeUtility {p : ℕ} (hp : p ≠ 0) :
    StrictMonoOn (volumeUtility p) (Set.Ici (0 : ℝ)) :=
  fun _ ha _ _ hab ↦ pow_lt_pow_left₀ hab ha hp

/-- Multi-criteria objective `(G *ᵥ xr.1, -volumeUtility p xr.2)` replacing the linear robustness
utility `r` in `nonnegIRQCQPObj` by the `p`-dimensional volume utility `r ^ p`. -/
def nonnegIRQCQPVolumeObj {k n : Type*} [Fintype n] (G : Matrix k n ℝ) (p : ℕ)
    (xr : (n → ℝ) × ℝ) : k ⊕ Unit → ℝ :=
  Sum.elim (G *ᵥ xr.1) (fun _ ↦ -volumeUtility p xr.2)

theorem nonnegIRQCQPVolumeObj_def {k n : Type*} [Fintype n] (G : Matrix k n ℝ) (p : ℕ)
    (xr : (n → ℝ) × ℝ) :
    nonnegIRQCQPVolumeObj G p xr = Sum.elim (G *ᵥ xr.1) (fun _ ↦ -volumeUtility p xr.2) :=
  rfl

/-- Order-equivalence helper on feasible pairs `(x, r)` with `0 ≤ r`: for `p ≠ 0`, componentwise
`≤` under `nonnegIRQCQPVolumeObj G p` coincides with componentwise `≤` under
`nonnegIRQCQPObj G`. -/
private lemma nonnegIRQCQPVolumeObj_le_iff {k n : Type*} [Fintype n] (G : Matrix k n ℝ)
    {p : ℕ} (hp : p ≠ 0) {xr₁ xr₂ : (n → ℝ) × ℝ} (hr₁ : 0 ≤ xr₁.2) (hr₂ : 0 ≤ xr₂.2) :
    nonnegIRQCQPVolumeObj G p xr₁ ≤ nonnegIRQCQPVolumeObj G p xr₂ ↔
      nonnegIRQCQPObj G xr₁ ≤ nonnegIRQCQPObj G xr₂ := by
  simp only [Pi.le_def, Sum.forall, nonnegIRQCQPVolumeObj_def, nonnegIRQCQPObj_def, Sum.elim_inl,
    Sum.elim_inr, volumeUtility_apply, neg_le_neg_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ pow_le_pow_iff_left₀ hr₂ hr₁ hp

/-- **Exact Pareto-efficiency invariance under `r ^ p` volume utility (`p ≠ 0`)**: although
`r ↦ r ^ p` nonlinearly compresses intermediate robustness levels toward `0`, Pareto efficiency on
`nonnegIRQCQPFeasibleSet` is identical for `nonnegIRQCQPVolumeObj G p` and `nonnegIRQCQPObj G`. -/
theorem isEfficient_volumeUtility_iff {k m n : Type*} [Fintype n] {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} (G : Matrix k n ℝ) {p : ℕ} (hp : p ≠ 0)
    {xrStar : (n → ℝ) × ℝ} :
    Multiobjective.IsEfficient (nonnegIRQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u)
        (nonnegIRQCQPVolumeObj G p) xrStar ↔
      Multiobjective.IsEfficient (nonnegIRQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u)
        (nonnegIRQCQPObj G) xrStar := by
  rw [Multiobjective.isEfficient_iff_eq_of_le, Multiobjective.isEfficient_iff_eq_of_le]
  refine and_congr_right fun hxStar ↦ forall₂_congr fun xr hxr ↦ ?_
  have hrS : 0 ≤ xrStar.2 := hxStar.2.1.1
  have hr : 0 ≤ xr.2 := hxr.2.1.1
  rw [le_antisymm_iff, nonnegIRQCQPVolumeObj_le_iff G hp hr hrS,
    nonnegIRQCQPVolumeObj_le_iff G hp hrS hr, ← le_antisymm_iff]

/-- **Exact weak-Pareto-efficiency invariance under `r ^ p` volume utility (`p ≠ 0`)**. -/
theorem isWeaklyEfficient_volumeUtility_iff {k m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} (G : Matrix k n ℝ) {p : ℕ}
    (hp : p ≠ 0) {xrStar : (n → ℝ) × ℝ} :
    Multiobjective.IsWeaklyEfficient (nonnegIRQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u)
        (nonnegIRQCQPVolumeObj G p) xrStar ↔
      Multiobjective.IsWeaklyEfficient (nonnegIRQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u)
        (nonnegIRQCQPObj G) xrStar := by
  rw [Multiobjective.isWeaklyEfficient_iff, Multiobjective.isWeaklyEfficient_iff]
  refine and_congr_right fun hxStar ↦ forall₂_congr fun xr hxr ↦ not_congr ?_
  have hrS : 0 ≤ xrStar.2 := hxStar.2.1.1
  have hr : 0 ≤ xr.2 := hxr.2.1.1
  simp only [Multiobjective.stronglyDominates_iff, Sum.forall, nonnegIRQCQPVolumeObj_def,
    nonnegIRQCQPObj_def, Sum.elim_inl, Sum.elim_inr, volumeUtility_apply, neg_lt_neg_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ pow_lt_pow_iff_left₀ hrS hr hp

/-- **Liver-case SDP dimension reduction**: for `923` beamlets and `30813` clustered constraints,
eliminating `xNeg = 0` reduces the homogenized QCQP dimension from `1848` (`2 * 923 + 2`) to `925`
(`923 + 2`), shrinking the square SDP matrix entry count by nearly a factor of four
(`3 * 925 ^ 2 < 1848 ^ 2 < 4 * 925 ^ 2`), with uncertainty dimension `925 * 30813 = 28502025`. -/
theorem liverCase_dimensions :
    Fintype.card (HomogenizedSplitVarIdx (Fin 923)) = 1848 ∧
      Fintype.card (HomogenizedReducedVarIdx (Fin 923)) = 925 ∧
      2 * 923 + 2 = 1848 ∧
      923 + 2 = 925 ∧
      3 * 925 ^ 2 < 1848 ^ 2 ∧
      1848 ^ 2 < 4 * 925 ^ 2 ∧
      925 * 30813 = 28502025 := by
  rw [homogenizedSplitVarCard_eq, homogenizedReducedVarCard_eq, Fintype.card_fin]
  norm_num

/-- **High-dimensional uncertainty-volume distortion bound**: for the liver-case uncertainty
dimension `p = 925 * 30813 = 28502025`, even at `r = 99 / 100` (`99%` of each parameter's maximum
deviation), the relative hyper-rectangle volume `volumeUtility p (99 / 100) = (99 / 100) ^ p` is
strictly less than `1 / 100` (`1%`). -/
theorem liverCase_volume_distortion :
    volumeUtility (925 * 30813) (99 / 100 : ℝ) < 1 / 100 ∧
      (99 / 100 : ℝ) ^ 28502025 < 1 / 100 := by
  have h25 : (99 / 100 : ℝ) ^ 25 < 4 / 5 := by norm_num
  have h525 : (99 / 100 : ℝ) ^ 525 < 1 / 100 := by
    have hpow : ((99 / 100 : ℝ) ^ 25) ^ 21 < (4 / 5 : ℝ) ^ 21 :=
      pow_lt_pow_left₀ h25 (by positivity) (by decide)
    have h45 : (4 / 5 : ℝ) ^ 21 < 1 / 100 := by norm_num
    rw [← pow_mul] at hpow
    exact hpow.trans h45
  have hmono : (99 / 100 : ℝ) ^ 28502025 ≤ (99 / 100 : ℝ) ^ 525 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
  have hbound : (99 / 100 : ℝ) ^ 28502025 < 1 / 100 := hmono.trans_lt h525
  have hp : 925 * 30813 = 28502025 := by norm_num
  rw [volumeUtility_apply, hp]
  exact ⟨hbound, hbound⟩

end DimensionAndVolumeDistortion

/-! ### Multi-structure clinical radiotherapy benchmark (`Fin 2` voxels, `Fin 2` beamlets) -/

section ClinicalBenchmark

/-- Strictly positive `2 × 2` clinical dose-influence matrix `Matrix.of ![![2, 1], ![1 / 2, 1]]`:
voxel `0` models the planning target volume (PTV) and voxel `1` models a spinal-cord organ at risk
(OAR), with beamlet `0` delivering higher target-to-OAR ratio (`2` vs `1 / 2` Gy/unit) and beamlet
`1` delivering uniform `1` Gy/unit to both structures. -/
noncomputable def clinicalDoseMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, 1], ![1 / 2, 1]]

/-- Clinical lower voxel dose bounds `![40, 0]` (in Gy): `40` Gy minimum on PTV (voxel `0`) and
`0` Gy minimum on the spinal-cord OAR (voxel `1`). -/
def clinicalDoseLb : Fin 2 → ℝ :=
  ![40, 0]

/-- Clinical upper voxel dose bounds `![50, 20]` (in Gy): `50` Gy maximum on PTV (voxel `0`) and
`20` Gy maximum on the spinal-cord OAR (voxel `1`). -/
def clinicalDoseUb : Fin 2 → ℝ :=
  ![50, 20]

/-- Clinical lower beamlet fluence bound `![0, 0]`. -/
def clinicalFluenceLb : Fin 2 → ℝ :=
  ![0, 0]

/-- Clinical upper beamlet fluence bound `![50, 50]`. -/
def clinicalFluenceUb : Fin 2 → ℝ :=
  ![50, 50]

/-- Clinical `2%` relative dose-influence uncertainty parameter `2 / 100`. -/
noncomputable def clinicalRelErr : ℝ :=
  2 / 100

/-- Clinical two-criterion objective matrix `ptvSkinObjMatrix clinicalDoseMatrix {0} {1}`
minimizing negated PTV mean dose (`-(2 * x₀ + x₁)`) and OAR mean dose (`(1 / 2) * x₀ + x₁`). -/
noncomputable def clinicalObjMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  ptvSkinObjMatrix clinicalDoseMatrix {0} {1}

/-- Abbreviation for the reduced nonnegative-fluence inverse-robust QCQP feasible set of the
two-structure clinical benchmark under `2%` entrywise-magnitude dose-influence uncertainty. -/
noncomputable abbrev clinicalNonnegFeasibleSet : Set ((Fin 2 → ℝ) × ℝ) :=
  nonnegIRQCQPFeasibleSet (imrtTwoSidedCenter clinicalDoseMatrix)
    (imrtTwoSidedOffset clinicalRelErr clinicalDoseMatrix)
    (imrtTwoSidedRhs clinicalDoseUb clinicalDoseLb) 0 clinicalFluenceLb clinicalFluenceUb

/-- Abbreviation for the full split inverse-robust QCQP feasible set of the two-structure clinical
benchmark under `2%` entrywise-magnitude dose-influence uncertainty. -/
noncomputable abbrev clinicalFullFeasibleSet : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) :=
  irQCQPFeasibleSet (imrtTwoSidedCenter clinicalDoseMatrix)
    (imrtTwoSidedOffset clinicalRelErr clinicalDoseMatrix)
    (imrtTwoSidedRhs clinicalDoseUb clinicalDoseLb) 0 clinicalFluenceLb clinicalFluenceUb

/-- Every entry of `clinicalDoseMatrix` is strictly positive (`0 < clinicalDoseMatrix i j`). -/
theorem clinicalDoseMatrix_pos (i j : Fin 2) : 0 < clinicalDoseMatrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num [clinicalDoseMatrix, Matrix.of_apply]

/-- `clinicalDoseMatrix` is entrywise nonnegative. -/
theorem clinicalDoseMatrix_nonneg : 0 ≤ clinicalDoseMatrix :=
  fun i j ↦ (clinicalDoseMatrix_pos i j).le

/-- Explicit coordinatewise characterization of `(x, r) ∈ clinicalNonnegFeasibleSet` in terms of
beamlet bounds `0 ≤ x₀, x₁ ≤ 50`, robustness level `r ∈ [0, 1]`, two-sided perturbed PTV bounds
`40 ≤ (1 - r / 50) * (2 * x₀ + x₁)` and `(1 + r / 50) * (2 * x₀ + x₁) ≤ 50`, and perturbed OAR
upper bound `(1 + r / 50) * ((1 / 2) * x₀ + x₁) ≤ 20`. -/
private lemma mem_clinicalNonnegFeasibleSet_iff {x : Fin 2 → ℝ} {r : ℝ} :
    (x, r) ∈ clinicalNonnegFeasibleSet ↔
      0 ≤ x 0 ∧ x 0 ≤ 50 ∧ 0 ≤ x 1 ∧ x 1 ≤ 50 ∧ 0 ≤ r ∧ r ≤ 1 ∧
        40 ≤ (1 - r / 50) * (2 * x 0 + x 1) ∧
        (1 + r / 50) * (2 * x 0 + x 1) ≤ 50 ∧
        (1 + r / 50) * ((1 / 2) * x 0 + x 1) ≤ 20 := by
  rw [clinicalNonnegFeasibleSet, mem_nonnegIRQCQPFeasibleSet_iff_upperMatR_le, lowerVecR_def,
    upperMatR_imrtTwoSidedOffset_of_nonneg clinicalDoseMatrix_nonneg, Matrix.fromRows_mulVec,
    Matrix.neg_mulVec]
  simp only [smul_zero, sub_zero, Set.mem_Icc, Pi.le_def, Sum.forall, Fin.forall_fin_two,
    Sum.elim_inl, Sum.elim_inr, imrtTwoSidedRhs_inl, imrtTwoSidedRhs_inr, Pi.neg_apply,
    Pi.zero_apply, clinicalDoseUb, clinicalDoseLb, clinicalFluenceLb, clinicalFluenceUb,
    clinicalRelErr, clinicalDoseMatrix, Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, smul_eq_mul]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, ⟨hr0, hr1⟩, ⟨⟨hub0, hub1⟩, ⟨hlb0, _⟩⟩, _, ⟨hu0, hu1⟩⟩
    refine ⟨hx0, hu0, hx1, hu1, hr0, hr1, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨hx0, hu0, hx1, hu1, hr0, hr1, hptv_lo, hptv_hi, hoar_hi⟩
    have hfactor : 0 ≤ 1 - r * (2 / 100) := by linarith
    have hoar_nn : 0 ≤ (1 / 2) * x 0 + 1 * x 1 := by linarith
    have hoar_lo : 0 ≤ (1 - r * (2 / 100)) * (1 / 2 * x 0 + 1 * x 1) :=
      mul_nonneg hfactor hoar_nn
    refine ⟨⟨hx0, hx1⟩, ⟨hr0, hr1⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨hx0, hx1⟩, ⟨hu0, hu1⟩⟩ <;> linarith

/-- Explicit evaluation of `clinicalObjMatrix *ᵥ x` on `Fin 2`. -/
@[simp]
theorem clinicalObjMatrix_mulVec (x : Fin 2 → ℝ) :
    clinicalObjMatrix *ᵥ x = ![-(2 * x 0 + x 1), (1 / 2) * x 0 + x 1] := by
  rw [clinicalObjMatrix, ptvSkinObjMatrix_mulVec, structureMeanRow_singleton,
    structureMeanRow_singleton]
  simp only [clinicalDoseMatrix, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]

/-- **Nonempty full-robustness feasibility (`r = 1`) with strictly positive beamlet intensities**:
the interior dual-beamlet plan `x = ![20, 4]` (`0 < x 0` and `0 < x 1`) satisfies `(x, 1) ∈
clinicalNonnegFeasibleSet`, `(x, 0, 1) ∈ clinicalFullFeasibleSet`, and two-sided dose bounds
`![40, 0] ≤ D_tilde *ᵥ x ≤ ![50, 20]` across all `±2%` perturbed matrices `D_tilde`. -/
theorem clinicalBenchmark_nonempty_r_one :
    let x : Fin 2 → ℝ := ![20, 4]
    0 < x 0 ∧ 0 < x 1 ∧
      (x, (1 : ℝ)) ∈ clinicalNonnegFeasibleSet ∧
      (x, (0 : Fin 2 → ℝ), (1 : ℝ)) ∈ clinicalFullFeasibleSet ∧
      ∀ D_tilde ∈ intervalMatrix ((1 - clinicalRelErr) • clinicalDoseMatrix)
          ((1 + clinicalRelErr) • clinicalDoseMatrix),
        clinicalDoseLb ≤ D_tilde *ᵥ x ∧ D_tilde *ᵥ x ≤ clinicalDoseUb := by
  dsimp only
  have hmem : ((![20, 4] : Fin 2 → ℝ), (1 : ℝ)) ∈ clinicalNonnegFeasibleSet := by
    rw [mem_clinicalNonnegFeasibleSet_iff]
    norm_num
  have hfull : ((![20, 4] : Fin 2 → ℝ), (0 : Fin 2 → ℝ), (1 : ℝ)) ∈ clinicalFullFeasibleSet :=
    mem_irQCQPFeasibleSet_zero_iff.mpr hmem
  have hrob := (mem_irQCQPFeasibleSet_imrtTwoSidedOffset_iff clinicalDoseMatrix_nonneg
    (by norm_num [clinicalRelErr] : 0 ≤ clinicalRelErr)).mp hfull
  simp only [one_mul] at hrob
  exact ⟨by norm_num, by norm_num, hmem, hfull, hrob.2.2.2.2⟩

/-- **Strict Pareto efficiency of the full-robustness minimum-OAR plan `(![1000 / 49, 0], 1)`**:
at `r = 1`, delivering `40` Gy worst-case lower PTV dose (`2000 / 49` Gy nominal PTV dose) purely
through the higher-selectivity beamlet `0` achieves the minimum possible OAR dose `500 / 49` Gy and
is strictly Pareto efficient on `clinicalNonnegFeasibleSet`. -/
theorem clinicalBenchmark_strictlyEfficient_minOAR :
    IsStrictlyEfficient clinicalNonnegFeasibleSet (nonnegIRQCQPObj clinicalObjMatrix)
      (![1000 / 49, 0], 1) := by
  have hfeas : ((![1000 / 49, 0] : Fin 2 → ℝ), (1 : ℝ)) ∈ clinicalNonnegFeasibleSet := by
    rw [mem_clinicalNonnegFeasibleSet_iff]
    norm_num
  refine isStrictlyEfficient_iff_eq_of_le.mpr ⟨hfeas, fun ⟨x, r⟩ hxr hle ↦ ?_⟩
  rw [mem_clinicalNonnegFeasibleSet_iff] at hxr
  rcases hxr with ⟨hx0, _, hx1, _, _, hr1, hptv_lo, _, _⟩
  have hle_oar := hle (Sum.inl 1)
  have hle_r := hle (Sum.inr ())
  simp only [nonnegIRQCQPObj_inl, nonnegIRQCQPObj_inr, clinicalObjMatrix_mulVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle_oar hle_r
  have hr_eq : r = 1 := by linarith
  rw [hr_eq] at hptv_lo
  have hx1_eq : x 1 = 0 := by linarith
  have hx0_eq : x 0 = 1000 / 49 := by linarith
  refine Prod.ext (funext fun j ↦ ?_) hr_eq
  fin_cases j <;> simp [hx0_eq, hx1_eq]

/-- **Strict Pareto efficiency of the full-robustness maximum-PTV plan `(![1250 / 51, 0], 1)`**:
at `r = 1`, backing off nominal PTV dose from `50` Gy to `2500 / 51` Gy saturates the `+2%`
perturbed PTV upper bound `50` Gy while minimizing OAR dose (`625 / 51` Gy) among all `r = 1`
maximum-target plans, yielding a second distinct strictly Pareto-efficient plan. -/
theorem clinicalBenchmark_strictlyEfficient_maxPTVRobust :
    IsStrictlyEfficient clinicalNonnegFeasibleSet (nonnegIRQCQPObj clinicalObjMatrix)
      (![1250 / 51, 0], 1) := by
  have hfeas : ((![1250 / 51, 0] : Fin 2 → ℝ), (1 : ℝ)) ∈ clinicalNonnegFeasibleSet := by
    rw [mem_clinicalNonnegFeasibleSet_iff]
    norm_num
  refine isStrictlyEfficient_iff_eq_of_le.mpr ⟨hfeas, fun ⟨x, r⟩ hxr hle ↦ ?_⟩
  rw [mem_clinicalNonnegFeasibleSet_iff] at hxr
  rcases hxr with ⟨hx0, _, hx1, _, _, hr1, _, hptv_hi, _⟩
  have hle_ptv := hle (Sum.inl 0)
  have hle_oar := hle (Sum.inl 1)
  have hle_r := hle (Sum.inr ())
  simp only [nonnegIRQCQPObj_inl, nonnegIRQCQPObj_inr, clinicalObjMatrix_mulVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle_ptv hle_oar hle_r
  have hr_eq : r = 1 := by linarith
  rw [hr_eq] at hptv_hi
  have hx1_eq : x 1 = 0 := by linarith
  have hx0_eq : x 0 = 1250 / 51 := by linarith
  refine Prod.ext (funext fun j ↦ ?_) hr_eq
  fin_cases j <;> simp [hx0_eq, hx1_eq]

/-- **Strict Pareto efficiency of the nominal maximum-PTV plan `(![25, 0], 0)`**: achieving the
full `50` Gy PTV upper bound nominally forces `r = 0` (leaving zero breathing room for positive
dose-influence perturbations) and yields a third strictly Pareto-efficient plan. -/
theorem clinicalBenchmark_strictlyEfficient_nominalMaxPTV :
    IsStrictlyEfficient clinicalNonnegFeasibleSet (nonnegIRQCQPObj clinicalObjMatrix)
      (![25, 0], 0) := by
  have hfeas : ((![25, 0] : Fin 2 → ℝ), (0 : ℝ)) ∈ clinicalNonnegFeasibleSet := by
    rw [mem_clinicalNonnegFeasibleSet_iff]
    norm_num
  refine isStrictlyEfficient_iff_eq_of_le.mpr ⟨hfeas, fun ⟨x, r⟩ hxr hle ↦ ?_⟩
  rw [mem_clinicalNonnegFeasibleSet_iff] at hxr
  rcases hxr with ⟨hx0, _, hx1, _, hr0, _, _, hptv_hi, _⟩
  have hle_ptv := hle (Sum.inl 0)
  have hle_oar := hle (Sum.inl 1)
  simp only [nonnegIRQCQPObj_inl, clinicalObjMatrix_mulVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle_ptv hle_oar
  have hptv_ge : 50 ≤ 2 * x 0 + x 1 := by linarith
  have hr_nonpos : r ≤ 0 := by nlinarith
  have hr_eq : r = 0 := le_antisymm hr_nonpos hr0
  rw [hr_eq] at hptv_hi
  have hx1_eq : x 1 = 0 := by linarith
  have hx0_eq : x 0 = 25 := by linarith
  refine Prod.ext (funext fun j ↦ ?_) hr_eq
  fin_cases j <;> simp [hx0_eq, hx1_eq]

/-- **Zero robustness breathing room at the nominal `50` Gy PTV upper boundary**: for every
positive robustness level `r > 0`, the nominal maximum-PTV plan `x = ![25, 0]` (delivering
`2 * 25 + 0 = 50` Gy nominally) violates the perturbed PTV upper bound `(1 + r / 50) * 50 ≤ 50`
and therefore lies outside `clinicalNonnegFeasibleSet`. -/
theorem clinicalBenchmark_nominalMaxPTV_infeasible_pos_rob {r : ℝ} (hr : 0 < r) :
    ((![25, 0] : Fin 2 → ℝ), r) ∉ clinicalNonnegFeasibleSet := by
  rw [mem_clinicalNonnegFeasibleSet_iff]
  rintro ⟨_, _, _, _, _, _, _, hptv_hi, _⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hptv_hi
  linarith

/-- **Combined Pareto-front transfer to the full split clinical QCQP**: the three strictly
Pareto-efficient clinical plans `(![1000 / 49, 0], 1)`, `(![1250 / 51, 0], 1)`, and
`(![25, 0], 0)` induce pairwise distinct Pareto-optimal objective vectors belonging simultaneously
to `Multiobjective.paretoFront clinicalNonnegFeasibleSet (nonnegIRQCQPObj clinicalObjMatrix)` and
`Multiobjective.paretoFront clinicalFullFeasibleSet (irQCQPObj clinicalObjMatrix)`. -/
theorem clinicalBenchmark_paretoFront_witnesses :
    let y₁ := nonnegIRQCQPObj clinicalObjMatrix (![1000 / 49, 0], 1)
    let y₂ := nonnegIRQCQPObj clinicalObjMatrix (![1250 / 51, 0], 1)
    let y₃ := nonnegIRQCQPObj clinicalObjMatrix (![25, 0], 0)
    y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
      Multiobjective.paretoFront clinicalNonnegFeasibleSet (nonnegIRQCQPObj clinicalObjMatrix) =
        Multiobjective.paretoFront clinicalFullFeasibleSet (irQCQPObj clinicalObjMatrix) ∧
      {y₁, y₂, y₃} ⊆
        Multiobjective.paretoFront clinicalFullFeasibleSet (irQCQPObj clinicalObjMatrix) := by
  dsimp only
  have hℓ : 0 ≤ clinicalFluenceLb := fun j ↦ by fin_cases j <;> norm_num [clinicalFluenceLb]
  have hA : 0 ≤ imrtTwoSidedOffset clinicalRelErr clinicalDoseMatrix :=
    imrtTwoSidedOffset_nonneg (by norm_num [clinicalRelErr]) clinicalDoseMatrix
  have hfront :
      Multiobjective.paretoFront clinicalNonnegFeasibleSet (nonnegIRQCQPObj clinicalObjMatrix) =
        Multiobjective.paretoFront clinicalFullFeasibleSet (irQCQPObj clinicalObjMatrix) :=
    paretoFront_nonnegIRQCQP_eq clinicalObjMatrix hℓ hA
  have hy₁ : nonnegIRQCQPObj clinicalObjMatrix (![1000 / 49, 0], 1) ∈
      Multiobjective.paretoFront clinicalFullFeasibleSet (irQCQPObj clinicalObjMatrix) := by
    rw [← hfront, Multiobjective.mem_paretoFront_iff]
    exact ⟨(![1000 / 49, 0], 1), clinicalBenchmark_strictlyEfficient_minOAR.isEfficient, rfl⟩
  have hy₂ : nonnegIRQCQPObj clinicalObjMatrix (![1250 / 51, 0], 1) ∈
      Multiobjective.paretoFront clinicalFullFeasibleSet (irQCQPObj clinicalObjMatrix) := by
    rw [← hfront, Multiobjective.mem_paretoFront_iff]
    exact ⟨(![1250 / 51, 0], 1),
      clinicalBenchmark_strictlyEfficient_maxPTVRobust.isEfficient, rfl⟩
  have hy₃ : nonnegIRQCQPObj clinicalObjMatrix (![25, 0], 0) ∈
      Multiobjective.paretoFront clinicalFullFeasibleSet (irQCQPObj clinicalObjMatrix) := by
    rw [← hfront, Multiobjective.mem_paretoFront_iff]
    exact ⟨(![25, 0], 0), clinicalBenchmark_strictlyEfficient_nominalMaxPTV.isEfficient, rfl⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, hfront, ?_⟩
  · have h0 := congr_fun h (Sum.inl 0)
    simp only [nonnegIRQCQPObj_inl, clinicalObjMatrix_mulVec, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0
    norm_num at h0
  · have hr := congr_fun h (Sum.inr ())
    simp only [nonnegIRQCQPObj_inr] at hr
    norm_num at hr
  · have hr := congr_fun h (Sum.inr ())
    simp only [nonnegIRQCQPObj_inr] at hr
    norm_num at hr
  · rintro y (rfl | rfl | rfl)
    · exact hy₁
    · exact hy₂
    · exact hy₃

end ClinicalBenchmark

end Papers.arxiv_2601_17750
