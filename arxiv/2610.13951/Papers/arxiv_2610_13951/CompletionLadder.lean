module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim V. Churilov, "Predictive Holonomy and
   Minimal Completion of Coarse Dynamics", arXiv:2610.13951 (v1),
   https://arxiv.org/abs/2610.13951v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13951.InformationGeometry
public import Papers.arxiv_2610_13951.MinimalCompletion

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Papers.arxiv_2610_13951.PositiveRealization

/-!
# Exact Curvature–Completion Ladder

Formalization in Lean under standard Lean axioms of Section 7 and Appendix C of Maxim V. Churilov,
*Predictive Holonomy and Minimal Completion of Coarse Dynamics* (`arXiv:2610.13951v1`),
constructing the exact finite-state Markov completion ladder at memory depths `0, 1, 2` with
linear closure ranks `1, 2, 3` and proving their short-time Kullback–Leibler predictive holonomy
scalings `(3 / 256) t^4 + O(t^5)`, `(1 / 6048) t^6 + O(t^7)`, and
`(1 / 2700000000) t^8 + O(t^9)`.

## Main declarations

* Depth `0`, rank `1` (`CoarseMarkovChain.depthZeroChain`):
  `depthZeroChain_memoryMoment_zero_mulVec`, `depthZeroChain_fisherNormSq`,
  `depthZeroChain_klDiv_isBigO`.
* Depth `1`, rank `2` (`CoarseMarkovChain.depthOneChain`):
  `CoarseMarkovChain.depthOneL`, `CoarseMarkovChain.depthOneC`, `CoarseMarkovChain.depthOneR`,
  `CoarseMarkovChain.depthOneChain`, `CoarseMarkovChain.effGenK_depthOneChain`,
  `CoarseMarkovChain.memoryMoment_zero_depthOneChain`,
  `CoarseMarkovChain.memoryMoment_one_depthOneChain`,
  `CoarseMarkovChain.memoryMoment_two_depthOneChain`,
  `depthOneChain_memoryDepth`, `depthOneChain_closureRank`,
  `depthOneChain_memoryMoment_one_mulVec`, `depthOneChain_fisherNormSq`,
  `depthOneChain_klDiv_isBigO`.
* Depth `2`, rank `3` (`CoarseMarkovChain.depthTwoChain`):
  `CoarseMarkovChain.depthTwoL`, `CoarseMarkovChain.depthTwoC`, `CoarseMarkovChain.depthTwoR`,
  `CoarseMarkovChain.depthTwoChain`, `CoarseMarkovChain.effGenK_depthTwoChain`,
  `CoarseMarkovChain.memoryMoment_zero_depthTwoChain`,
  `CoarseMarkovChain.memoryMoment_one_depthTwoChain`,
  `CoarseMarkovChain.memoryMoment_two_depthTwoChain`,
  `CoarseMarkovChain.memoryMoment_three_depthTwoChain`,
  `CoarseMarkovChain.memoryMoment_four_depthTwoChain`,
  `depthTwoChain_memoryDepth`, `depthTwoChain_closureRank`,
  `isEmpty_linearCompletion_depthTwoChain_of_card_lt_three`,
  `depthTwoChain_memoryMoment_two_mulVec`, `depthTwoChain_fisherNormSq`,
  `depthTwoChain_fisherNormSq_ne_appendix_display`,
  `depthTwoChain_klDiv_isBigO`.
* Combined two-coordinate classification witness: `completion_ladder_summary`.

## Source correspondence

`main.tex` (`arXiv:2610.13951v1`):
* Sec. 7.1 (lines 689–732): `depthZeroChain_memoryMoment_zero_mulVec`,
  `depthZeroChain_fisherNormSq`, `depthZeroChain_klDiv_isBigO`.
* Sec. 7.2 (lines 733–766): `CoarseMarkovChain.depthOneChain`, `depthOneChain_memoryDepth`,
  `depthOneChain_closureRank`, `depthOneChain_fisherNormSq`, `depthOneChain_klDiv_isBigO`.
* Sec. 7.3 & App. C (lines 767–823, 1040–1087):
  `CoarseMarkovChain.depthTwoChain`, `depthTwoChain_memoryDepth`, `depthTwoChain_closureRank`,
  `isEmpty_linearCompletion_depthTwoChain_of_card_lt_three`,
  `depthTwoChain_memoryMoment_two_mulVec`, `depthTwoChain_fisherNormSq`,
  `depthTwoChain_fisherNormSq_ne_appendix_display`, `depthTwoChain_klDiv_isBigO`,
  `completion_ladder_summary`.

## Formalization Notes

In Appendix C (`main.tex` lines 1076–1085, `arXiv:2610.13951v1`), for `q = (3/5, 2/5)ᵀ` and
`M₂ q = (1/3125)(1, -1)ᵀ`, the intermediate squared Fisher norm is displayed as `1 / 3,750,000`
(lines 1078 and 1082), whereas `(1 / 3125)^2 * (5/3 + 5/2) = 1 / 2,343,750`. Multiplying the
true squared Fisher norm `1 / 2,343,750` by `1 / (2 * (4!)^2) = 1 / 1152` yields
`1 / 2,700,000,000`, matching the asymptotic coefficient in `\label{eq:t8}` (lines 801 and 1084).
Here `depthTwoChain_fisherNormSq` proves the exact value `1 / 2343750`,
`depthTwoChain_fisherNormSq_ne_appendix_display` refutes the two intermediate displays in
Appendix C, and `depthTwoChain_klDiv_isBigO` proves `\label{eq:t8}`.
-/

open Asymptotics Filter InformationTheory MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator Nat Topology

public section

namespace Papers.arxiv_2610_13951

noncomputable section

/-! ### Shared ladder helpers -/

section LadderHelpers

private lemma isSimplexVec_fin2_and_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    IsSimplexVec ![a, b] ∧ ∀ i : Fin 2, 0 < ![a, b] i :=
  ⟨⟨fun i ↦ by fin_cases i <;> simp [ha.le, hb.le], by simp [Fin.sum_univ_two, hab]⟩,
    fun i ↦ by fin_cases i <;> simp [ha, hb]⟩

private lemma klDiv_isBigO_of_coeff_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : CoarseMarkovChain ι (Fin 2)) (d : ℕ) (hd : M.memoryDepth = (d : ℕ))
    {q : Fin 2 → ℝ} (hq : IsSimplexVec q) (hq_pos : ∀ i, 0 < q i)
    {c : ℝ} (hc : (1 / (2 * ((d + 2).factorial : ℝ) ^ 2)) *
      fisherNormSq q (M.memoryMoment d *ᵥ q) = c)
    {m n : ℕ} (hm : 2 * d + 4 = m) (hn : 2 * d + 5 = n) :
    (fun t : ℝ ↦
      (matrixPredictiveHolonomy klDiv (M.coarseProp t)
        (NormedSpace.exp (t • M.effGenK)) q).toReal - c * t ^ m) =O[𝓝[≥] (0 : ℝ)]
      fun t ↦ t ^ n := by
  have h := M.curvature_depth_law_klDiv hd hq hq_pos
  rw [hm, hn] at h
  refine h.congr' (Filter.Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
  rw [← hc]; ring

private lemma closureRank_eq_of_det_submatrix_blockHankel_ne_zero {n r : ℕ}
    (M : CoarseMarkovChain (Fin n) (Fin 2)) (hn : n - 2 = r)
    (hdet : ((M.blockHankel r r).submatrix (fun i : Fin r ↦ (i, (0 : Fin 2)))
      (fun j : Fin r ↦ (j, (0 : Fin 2)))).det ≠ 0) :
    M.closureRank = r := by
  have hupper : M.closureRank ≤ r := by
    refine M.closureRank_le_rank_projQ.trans ?_
    rw [M.rank_projQ_eq_card_sub, Fintype.card_fin, Fintype.card_fin, hn]
  let S : Matrix (Fin r) (Fin r) ℝ :=
    (M.blockHankel r r).submatrix (fun i : Fin r ↦ (i, (0 : Fin 2)))
      (fun j : Fin r ↦ (j, (0 : Fin 2)))
  have hunit : IsUnit S := S.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
  have hS_rank : S.rank = r := by simpa [Fintype.card_fin] using Matrix.rank_of_isUnit S hunit
  have hlower : r ≤ M.closureRank := by
    rw [← hS_rank]
    exact (Matrix.rank_submatrix_le (M.blockHankel r r) _ _).trans
      (M.rank_blockHankel_le_closureRank r r)
  exact le_antisymm hupper hlower

end LadderHelpers

/-! ### 1. Immediate return: depth `0`, closure rank `1` -/

section DepthZeroLadder

open CoarseMarkovChain

/-- Action of the zeroth memory moment of `depthZeroChain` on `q₀ = ![3 / 5, 2 / 5]`. -/
theorem depthZeroChain_memoryMoment_zero_mulVec :
    depthZeroChain.memoryMoment 0 *ᵥ ![3 / 5, 2 / 5] = ![3 / 20, -3 / 20] := by
  rw [memoryMoment_zero_depthZeroChain]
  ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Exact squared Fisher tangent norm `3 / 32` of `depthZeroChain.memoryMoment 0 *ᵥ q₀` at
`q₀ = ![3 / 5, 2 / 5]`. -/
theorem depthZeroChain_fisherNormSq :
    fisherNormSq (![3 / 5, 2 / 5])
      (depthZeroChain.memoryMoment 0 *ᵥ ![3 / 5, 2 / 5]) = 3 / 32 := by
  rw [depthZeroChain_memoryMoment_zero_mulVec, fisherNormSq_def, Fin.sum_univ_two]; norm_num

/-- Short-time Kullback–Leibler predictive holonomy expansion `(3 / 256) t^4 + O(t^5)` for
`depthZeroChain` at `q₀ = ![3 / 5, 2 / 5]`. -/
theorem depthZeroChain_klDiv_isBigO :
    (fun t : ℝ ↦
      (matrixPredictiveHolonomy InformationTheory.klDiv (depthZeroChain.coarseProp t)
        (NormedSpace.exp (t • depthZeroChain.effGenK)) ![3 / 5, 2 / 5]).toReal -
        (3 / 256) * t ^ 4) =O[𝓝[≥] (0 : ℝ)] fun t ↦ t ^ 5 := by
  obtain ⟨hq, hq_pos⟩ :=
    isSimplexVec_fin2_and_pos (3 / 5) (2 / 5) (by norm_num) (by norm_num) (by norm_num)
  exact klDiv_isBigO_of_coeff_eq depthZeroChain 0
    (by simpa using depthZeroChain_memoryDepth) hq hq_pos
    (by rw [depthZeroChain_fisherNormSq]; norm_num [Nat.factorial]) rfl rfl

end DepthZeroLadder

/-! ### 2. One hidden step: depth `1`, closure rank `2` -/

namespace CoarseMarkovChain

section DepthOneData

/-- Four-state microscopic generator `L₁` of the depth-`1` chain. -/
def depthOneL : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(-23 / 8 : ℝ), 7 / 8, 5 / 4, 3 / 4],
    ![9 / 8, -25 / 8, 3 / 4, 5 / 4],
    ![11 / 8, 13 / 8, -7 / 2, 1 / 2],
    ![3 / 8, 5 / 8, 3 / 2, -5 / 2]]

/-- Definitional expansion of `CoarseMarkovChain.depthOneL`. -/
theorem depthOneL_def :
    depthOneL = Matrix.of ![![(-23 / 8 : ℝ), 7 / 8, 5 / 4, 3 / 4],
      ![9 / 8, -25 / 8, 3 / 4, 5 / 4],
      ![11 / 8, 13 / 8, -7 / 2, 1 / 2],
      ![3 / 8, 5 / 8, 3 / 2, -5 / 2]] := by rfl

/-- Coarse encoder `C₁` partitioning `Fin 4` into `{0, 1}` and `{2, 3}`. -/
def depthOneC : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![(1 : ℝ), 1, 0, 0], ![0, 0, 1, 1]]

/-- Definitional expansion of `CoarseMarkovChain.depthOneC`. -/
theorem depthOneC_def :
    depthOneC = Matrix.of ![![(1 : ℝ), 1, 0, 0], ![0, 0, 1, 1]] := by rfl

/-- Uniform block preparation section `R₁` of the depth-`1` chain. -/
def depthOneR : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ), 0], ![1 / 2, 0], ![0, 1 / 2], ![0, 1 / 2]]

/-- Definitional expansion of `CoarseMarkovChain.depthOneR`. -/
theorem depthOneR_def :
    depthOneR = Matrix.of ![![(1 / 2 : ℝ), 0], ![1 / 2, 0], ![0, 1 / 2], ![0, 1 / 2]] := by rfl

/-- `depthOneL` is a column-Markov generator on `Fin 4`. -/
theorem isColMarkovGenerator_depthOneL : IsColMarkovGenerator depthOneL :=
  ⟨fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [depthOneL],
    fun j ↦ by fin_cases j <;> norm_num [depthOneL, Fin.sum_univ_four]⟩

/-- `depthOneC` is column-stochastic. -/
theorem isColStochastic_depthOneC : IsColStochastic depthOneC :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [depthOneC],
    fun j ↦ by fin_cases j <;> norm_num [depthOneC, Fin.sum_univ_two]⟩

/-- `depthOneR` is column-stochastic. -/
theorem isColStochastic_depthOneR : IsColStochastic depthOneR :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [depthOneR],
    fun j ↦ by fin_cases j <;> norm_num [depthOneR, Fin.sum_univ_four]⟩

/-- Section identity `depthOneC * depthOneR = 1`. -/
theorem mul_depthOneC_depthOneR : depthOneC * depthOneR = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, depthOneC, depthOneR, Fin.sum_univ_four]

/-- Concrete 4-to-2 `CoarseMarkovChain` with memory depth `1` and closure rank `2`. -/
def depthOneChain : CoarseMarkovChain (Fin 4) (Fin 2) where
  L := depthOneL; C := depthOneC; R := depthOneR
  isGenL := isColMarkovGenerator_depthOneL
  isStochC := isColStochastic_depthOneC
  isStochR := isColStochastic_depthOneR
  mulCR := mul_depthOneC_depthOneR

/-- Microscopic generator field of `CoarseMarkovChain.depthOneChain`. -/
@[simp, grind =] theorem depthOneChain_L : depthOneChain.L = depthOneL := by rfl
/-- Coarse encoder field of `CoarseMarkovChain.depthOneChain`. -/
@[simp, grind =] theorem depthOneChain_C : depthOneChain.C = depthOneC := by rfl
/-- Preparation section field of `CoarseMarkovChain.depthOneChain`. -/
@[simp, grind =] theorem depthOneChain_R : depthOneChain.R = depthOneR := by rfl

private lemma depthOneC_mul_depthOneL :
    depthOneC * depthOneL =
      Matrix.of ![![(-7 / 4 : ℝ), -9 / 4, 2, 2], ![7 / 4, 9 / 4, -2, -2]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, depthOneC, depthOneL, Fin.sum_univ_four]

/-- Exact effective generator `K₁ = Matrix.of ![![-2, 2], ![2, -2]]` of `depthOneChain`. -/
theorem effGenK_depthOneChain :
    depthOneChain.effGenK = Matrix.of ![![(-2 : ℝ), 2], ![2, -2]] := by
  rw [effGenK_def, depthOneChain_C, depthOneChain_L, depthOneChain_R, depthOneC_mul_depthOneL]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, depthOneR, Fin.sum_univ_four]

private lemma projQ_depthOneChain :
    depthOneChain.projQ =
      Matrix.of ![![(1 / 2 : ℝ), -1 / 2, 0, 0], ![-1 / 2, 1 / 2, 0, 0],
        ![0, 0, 1 / 2, -1 / 2], ![0, 0, -1 / 2, 1 / 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [projQ_apply, projP_apply, Matrix.mul_apply, depthOneR, depthOneC, Fin.sum_univ_two]

private lemma returnOpA_depthOneChain :
    depthOneChain.returnOpA =
      Matrix.of ![![(1 / 4 : ℝ), -1 / 4, 0, 0], ![-1 / 4, 1 / 4, 0, 0]] := by
  rw [returnOpA_def, depthOneChain_C, depthOneChain_L, depthOneC_mul_depthOneL, projQ_depthOneChain]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four]

private lemma projQ_mul_depthOneL :
    depthOneChain.projQ * depthOneL =
      Matrix.of ![![(-2 : ℝ), 2, 1 / 4, -1 / 4], ![2, -2, -1 / 4, 1 / 4],
        ![1 / 2, 1 / 2, -5 / 2, 3 / 2], ![-1 / 2, -1 / 2, 5 / 2, -3 / 2]] := by
  rw [projQ_depthOneChain]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, depthOneL, Fin.sum_univ_four]

private lemma hiddenGenH_depthOneChain :
    depthOneChain.hiddenGenH =
      Matrix.of ![![(-2 : ℝ), 2, 1 / 4, -1 / 4], ![2, -2, -1 / 4, 1 / 4],
        ![0, 0, -2, 2], ![0, 0, 2, -2]] := by
  rw [hiddenGenH_def, depthOneChain_L, projQ_mul_depthOneL, projQ_depthOneChain]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four]

private lemma exitOpB_depthOneChain :
    depthOneChain.exitOpB =
      Matrix.of ![![(0 : ℝ), 0], ![0, 0], ![1 / 2, -1 / 2], ![-1 / 2, 1 / 2]] := by
  rw [exitOpB_def, depthOneChain_L, depthOneChain_R, projQ_mul_depthOneL]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, depthOneR, Fin.sum_univ_four]

private lemma hiddenGenH_mul_exitOpB_depthOneChain :
    depthOneChain.hiddenGenH * depthOneChain.exitOpB =
      Matrix.of ![![(1 / 4 : ℝ), -1 / 4], ![-1 / 4, 1 / 4], ![-2, 2], ![2, -2]] := by
  rw [hiddenGenH_depthOneChain, exitOpB_depthOneChain]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four]

private lemma hiddenGenH_sq_mul_exitOpB_depthOneChain :
    depthOneChain.hiddenGenH ^ 2 * depthOneChain.exitOpB =
      Matrix.of ![![(-2 : ℝ), 2], ![2, -2], ![8, -8], ![-8, 8]] := by
  rw [sq, Matrix.mul_assoc, hiddenGenH_mul_exitOpB_depthOneChain, hiddenGenH_depthOneChain]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four]

/-- Vanishing zeroth memory moment `M₀^(1) = 0` of `depthOneChain`. -/
theorem memoryMoment_zero_depthOneChain : depthOneChain.memoryMoment 0 = 0 := by
  rw [memoryMoment_def, pow_zero, Matrix.mul_one, returnOpA_depthOneChain, exitOpB_depthOneChain]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four]

/-- Exact first memory moment `M₁^(1) = Matrix.of ![![1/8, -1/8], ![-1/8, 1/8]]` of
`depthOneChain`. -/
theorem memoryMoment_one_depthOneChain :
    depthOneChain.memoryMoment 1 = Matrix.of ![![(1 / 8 : ℝ), -1 / 8], ![-1 / 8, 1 / 8]] := by
  rw [memoryMoment_def, pow_one, Matrix.mul_assoc, hiddenGenH_mul_exitOpB_depthOneChain,
    returnOpA_depthOneChain]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four]

/-- Exact second memory moment `M₂^(1) = Matrix.of ![![-1, 1], ![1, -1]]` of `depthOneChain`. -/
theorem memoryMoment_two_depthOneChain :
    depthOneChain.memoryMoment 2 = Matrix.of ![![(-1 : ℝ), 1], ![1, -1]] := by
  rw [memoryMoment_def, Matrix.mul_assoc, hiddenGenH_sq_mul_exitOpB_depthOneChain,
    returnOpA_depthOneChain]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four]

end DepthOneData

end CoarseMarkovChain

section DepthOneLadder

open CoarseMarkovChain

/-- Exact memory depth `d_⋆ = 1` for `depthOneChain`. -/
theorem depthOneChain_memoryDepth : depthOneChain.memoryDepth = 1 := by
  refine (depthOneChain.memoryDepth_eq_coe_iff 1).mpr ⟨fun h0 ↦ ?_, fun k hk ↦ ?_⟩
  · have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0) h0
    rw [memoryMoment_one_depthOneChain] at h00; norm_num at h00
  · obtain rfl : k = 0 := by omega
    exact memoryMoment_zero_depthOneChain

/-- Exact linear closure rank `r_cl = 2` for `depthOneChain`. -/
theorem depthOneChain_closureRank : depthOneChain.closureRank = 2 := by
  refine closureRank_eq_of_det_submatrix_blockHankel_ne_zero depthOneChain rfl ?_
  have h0 : depthOneChain.returnOpA * depthOneChain.exitOpB = 0 := by
    rw [← memoryMoment_zero, memoryMoment_zero_depthOneChain]
  have hS : (depthOneChain.blockHankel 2 2).submatrix (fun i : Fin 2 ↦ (i, (0 : Fin 2)))
      (fun j : Fin 2 ↦ (j, (0 : Fin 2))) = Matrix.of ![![(0 : ℝ), 1 / 8], ![1 / 8, -1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [blockHankel_apply, h0, memoryMoment_one_depthOneChain, memoryMoment_two_depthOneChain]
  rw [hS, Matrix.det_fin_two_of]; norm_num

/-- Action of the first memory moment of `depthOneChain` on `q₁ = ![7 / 10, 3 / 10]`. -/
theorem depthOneChain_memoryMoment_one_mulVec :
    depthOneChain.memoryMoment 1 *ᵥ ![7 / 10, 3 / 10] = ![1 / 20, -1 / 20] := by
  rw [memoryMoment_one_depthOneChain]
  ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Exact squared Fisher tangent norm `1 / 84` of `depthOneChain.memoryMoment 1 *ᵥ q₁` at
`q₁ = ![7 / 10, 3 / 10]`. -/
theorem depthOneChain_fisherNormSq :
    fisherNormSq (![7 / 10, 3 / 10])
      (depthOneChain.memoryMoment 1 *ᵥ ![7 / 10, 3 / 10]) = 1 / 84 := by
  rw [depthOneChain_memoryMoment_one_mulVec, fisherNormSq_def, Fin.sum_univ_two]; norm_num

/-- Short-time Kullback–Leibler predictive holonomy expansion `(1 / 6048) t^6 + O(t^7)` for
`depthOneChain` at `q₁ = ![7 / 10, 3 / 10]`. -/
theorem depthOneChain_klDiv_isBigO :
    (fun t : ℝ ↦
      (matrixPredictiveHolonomy InformationTheory.klDiv (depthOneChain.coarseProp t)
        (NormedSpace.exp (t • depthOneChain.effGenK)) ![7 / 10, 3 / 10]).toReal -
        (1 / 6048) * t ^ 6) =O[𝓝[≥] (0 : ℝ)] fun t ↦ t ^ 7 := by
  obtain ⟨hq, hq_pos⟩ :=
    isSimplexVec_fin2_and_pos (7 / 10) (3 / 10) (by norm_num) (by norm_num) (by norm_num)
  exact klDiv_isBigO_of_coeff_eq depthOneChain 1
    (by simpa using depthOneChain_memoryDepth) hq hq_pos
    (by rw [depthOneChain_fisherNormSq]; norm_num [Nat.factorial]) rfl rfl

end DepthOneLadder

/-! ### 3. Two hidden steps: depth `2`, closure rank `3` -/

namespace CoarseMarkovChain

section DepthTwoData

/-- Five-state microscopic generator `L₂` of the depth-`2` chain. -/
def depthTwoL : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![(-52 / 15 : ℝ), 23 / 15, 23 / 15, 1 / 6, 1 / 10],
    ![19 / 15, -59 / 15, 16 / 15, 17 / 30, 1 / 2],
    ![6 / 5, 7 / 5, -18 / 5, 11 / 30, 3 / 10],
    ![17 / 30, 17 / 30, 11 / 30, -61 / 20, 41 / 20],
    ![13 / 30, 13 / 30, 19 / 30, 39 / 20, -59 / 20]]

/-- Definitional expansion of `CoarseMarkovChain.depthTwoL`. -/
theorem depthTwoL_def :
    depthTwoL = Matrix.of ![![(-52 / 15 : ℝ), 23 / 15, 23 / 15, 1 / 6, 1 / 10],
      ![19 / 15, -59 / 15, 16 / 15, 17 / 30, 1 / 2],
      ![6 / 5, 7 / 5, -18 / 5, 11 / 30, 3 / 10],
      ![17 / 30, 17 / 30, 11 / 30, -61 / 20, 41 / 20],
      ![13 / 30, 13 / 30, 19 / 30, 39 / 20, -59 / 20]] := by rfl

/-- Coarse encoder `C₂` partitioning `Fin 5` into `{0, 1, 2}` and `{3, 4}`. -/
def depthTwoC : Matrix (Fin 2) (Fin 5) ℝ :=
  Matrix.of ![![(1 : ℝ), 1, 1, 0, 0], ![0, 0, 0, 1, 1]]

/-- Definitional expansion of `CoarseMarkovChain.depthTwoC`. -/
theorem depthTwoC_def :
    depthTwoC = Matrix.of ![![(1 : ℝ), 1, 1, 0, 0], ![0, 0, 0, 1, 1]] := by rfl

/-- Uniform block preparation section `R₂` of the depth-`2` chain. -/
def depthTwoR : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 3 : ℝ), 0], ![1 / 3, 0], ![1 / 3, 0], ![0, 1 / 2], ![0, 1 / 2]]

/-- Definitional expansion of `CoarseMarkovChain.depthTwoR`. -/
theorem depthTwoR_def :
    depthTwoR =
      Matrix.of ![![(1 / 3 : ℝ), 0], ![1 / 3, 0], ![1 / 3, 0], ![0, 1 / 2], ![0, 1 / 2]] := by
  rfl

private lemma mul_fin5_eq {m n : Type*} (X : Matrix m (Fin 5) ℝ) (Y : Matrix (Fin 5) n ℝ)
    (Z : Matrix m n ℝ)
    (h : ∀ i j, X i 0 * Y 0 j + X i 1 * Y 1 j + X i 2 * Y 2 j + X i 3 * Y 3 j +
      X i 4 * Y 4 j = Z i j) : X * Y = Z := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five]; exact h i j

/-- `depthTwoL` is a column-Markov generator on `Fin 5`. -/
theorem isColMarkovGenerator_depthTwoL : IsColMarkovGenerator depthTwoL :=
  ⟨fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | contradiction | norm_num [depthTwoL],
    fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_five, depthTwoL]⟩

/-- `depthTwoC` is column-stochastic. -/
theorem isColStochastic_depthTwoC : IsColStochastic depthTwoC :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [depthTwoC],
    fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_two, depthTwoC]⟩

/-- `depthTwoR` is column-stochastic. -/
theorem isColStochastic_depthTwoR : IsColStochastic depthTwoR :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [depthTwoR],
    fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_five, depthTwoR]⟩

/-- Section identity `depthTwoC * depthTwoR = 1`. -/
theorem mul_depthTwoC_depthTwoR : depthTwoC * depthTwoR = 1 :=
  mul_fin5_eq _ _ _ fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [depthTwoC, depthTwoR]

/-- Concrete 5-to-2 `CoarseMarkovChain` with memory depth `2` and closure rank `3`. -/
def depthTwoChain : CoarseMarkovChain (Fin 5) (Fin 2) where
  L := depthTwoL; C := depthTwoC; R := depthTwoR
  isGenL := isColMarkovGenerator_depthTwoL
  isStochC := isColStochastic_depthTwoC
  isStochR := isColStochastic_depthTwoR
  mulCR := mul_depthTwoC_depthTwoR

/-- Microscopic generator field of `CoarseMarkovChain.depthTwoChain`. -/
@[simp, grind =] theorem depthTwoChain_L : depthTwoChain.L = depthTwoL := by rfl
/-- Coarse encoder field of `CoarseMarkovChain.depthTwoChain`. -/
@[simp, grind =] theorem depthTwoChain_C : depthTwoChain.C = depthTwoC := by rfl
/-- Preparation section field of `CoarseMarkovChain.depthTwoChain`. -/
@[simp, grind =] theorem depthTwoChain_R : depthTwoChain.R = depthTwoR := by rfl

private lemma depthTwoC_mul_depthTwoL :
    depthTwoC * depthTwoL =
      Matrix.of ![![(-1 : ℝ), -1, -1, 11 / 10, 9 / 10], ![1, 1, 1, -11 / 10, -9 / 10]] :=
  mul_fin5_eq _ _ _ fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [depthTwoC, depthTwoL]

/-- Exact effective generator `K₂ = Matrix.of ![![-1, 1], ![1, -1]]` of `depthTwoChain`. -/
theorem effGenK_depthTwoChain :
    depthTwoChain.effGenK = Matrix.of ![![(-1 : ℝ), 1], ![1, -1]] := by
  rw [effGenK_def, depthTwoChain_C, depthTwoChain_L, depthTwoChain_R, depthTwoC_mul_depthTwoL]
  exact mul_fin5_eq _ _ _ fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [depthTwoR]

private lemma projQ_depthTwoChain :
    depthTwoChain.projQ =
      Matrix.of ![![(2 / 3 : ℝ), -1 / 3, -1 / 3, 0, 0],
        ![-1 / 3, 2 / 3, -1 / 3, 0, 0],
        ![-1 / 3, -1 / 3, 2 / 3, 0, 0],
        ![0, 0, 0, 1 / 2, -1 / 2],
        ![0, 0, 0, -1 / 2, 1 / 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [projQ_apply, projP_apply, Matrix.mul_apply, Fin.sum_univ_two, depthTwoR, depthTwoC]

private lemma returnOpA_depthTwoChain :
    depthTwoChain.returnOpA =
      Matrix.of ![![(0 : ℝ), 0, 0, 1 / 10, -1 / 10], ![0, 0, 0, -1 / 10, 1 / 10]] := by
  rw [returnOpA_def, depthTwoChain_C, depthTwoChain_L, depthTwoC_mul_depthTwoL, projQ_depthTwoChain]
  exact mul_fin5_eq _ _ _ fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num

private lemma projQ_mul_depthTwoL :
    depthTwoChain.projQ * depthTwoL =
      Matrix.of ![![(-47 / 15 : ℝ), 28 / 15, 28 / 15, -1 / 5, -1 / 5],
        ![8 / 5, -18 / 5, 7 / 5, 1 / 5, 1 / 5],
        ![23 / 15, 26 / 15, -49 / 15, 0, 0],
        ![1 / 15, 1 / 15, -2 / 15, -5 / 2, 5 / 2],
        ![-1 / 15, -1 / 15, 2 / 15, 5 / 2, -5 / 2]] := by
  rw [projQ_depthTwoChain]
  exact mul_fin5_eq _ _ _ fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [depthTwoL]

private lemma hiddenGenH_depthTwoChain :
    depthTwoChain.hiddenGenH =
      Matrix.of ![![(-10 / 3 : ℝ), 5 / 3, 5 / 3, 0, 0],
        ![9 / 5, -17 / 5, 8 / 5, 0, 0],
        ![23 / 15, 26 / 15, -49 / 15, 0, 0],
        ![1 / 15, 1 / 15, -2 / 15, -5 / 2, 5 / 2],
        ![-1 / 15, -1 / 15, 2 / 15, 5 / 2, -5 / 2]] := by
  rw [hiddenGenH_def, depthTwoChain_L, projQ_mul_depthTwoL, projQ_depthTwoChain]
  exact mul_fin5_eq _ _ _ fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num

private lemma exitOpB_depthTwoChain :
    depthTwoChain.exitOpB =
      Matrix.of ![![(1 / 5 : ℝ), -1 / 5], ![-1 / 5, 1 / 5], ![0, 0], ![0, 0], ![0, 0]] := by
  rw [exitOpB_def, depthTwoChain_L, depthTwoChain_R, projQ_mul_depthTwoL]
  exact mul_fin5_eq _ _ _ fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [depthTwoR]

private lemma hiddenGenH_mul_exitOpB_depthTwoChain :
    depthTwoChain.hiddenGenH * depthTwoChain.exitOpB =
      Matrix.of ![![(-1 : ℝ), 1], ![26 / 25, -26 / 25], ![-1 / 25, 1 / 25], ![0, 0], ![0, 0]] := by
  rw [hiddenGenH_depthTwoChain, exitOpB_depthTwoChain]
  exact mul_fin5_eq _ _ _ fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num

private lemma hiddenGenH_sq_mul_exitOpB_depthTwoChain :
    depthTwoChain.hiddenGenH ^ 2 * depthTwoChain.exitOpB =
      Matrix.of ![![(5 : ℝ), -5], ![-27 / 5, 27 / 5], ![2 / 5, -2 / 5],
        ![1 / 125, -1 / 125], ![-1 / 125, 1 / 125]] := by
  rw [sq, Matrix.mul_assoc, hiddenGenH_mul_exitOpB_depthTwoChain, hiddenGenH_depthTwoChain]
  exact mul_fin5_eq _ _ _ fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num

private lemma hiddenGenH_pow_three_mul_exitOpB_depthTwoChain :
    depthTwoChain.hiddenGenH ^ 3 * depthTwoChain.exitOpB =
      Matrix.of ![![(-25 : ℝ), 25], ![28, -28], ![-3, 3],
        ![-3 / 25, 3 / 25], ![3 / 25, -3 / 25]] := by
  rw [pow_succ', Matrix.mul_assoc, hiddenGenH_sq_mul_exitOpB_depthTwoChain,
    hiddenGenH_depthTwoChain]
  exact mul_fin5_eq _ _ _ fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num

private lemma hiddenGenH_pow_four_mul_exitOpB_depthTwoChain :
    depthTwoChain.hiddenGenH ^ 4 * depthTwoChain.exitOpB =
      Matrix.of ![![(125 : ℝ), -125], ![-145, 145], ![20, -20],
        ![6 / 5, -6 / 5], ![-6 / 5, 6 / 5]] := by
  rw [pow_succ', Matrix.mul_assoc, hiddenGenH_pow_three_mul_exitOpB_depthTwoChain,
    hiddenGenH_depthTwoChain]
  exact mul_fin5_eq _ _ _ fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num

/-- Vanishing zeroth memory moment `M₀^(2) = 0` of `depthTwoChain`. -/
theorem memoryMoment_zero_depthTwoChain : depthTwoChain.memoryMoment 0 = 0 := by
  rw [memoryMoment_def, pow_zero, Matrix.mul_one, returnOpA_depthTwoChain, exitOpB_depthTwoChain]
  exact mul_fin5_eq _ _ _ fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num

/-- Vanishing first memory moment `M₁^(2) = 0` of `depthTwoChain`. -/
theorem memoryMoment_one_depthTwoChain : depthTwoChain.memoryMoment 1 = 0 := by
  rw [memoryMoment_def, pow_one, Matrix.mul_assoc, hiddenGenH_mul_exitOpB_depthTwoChain,
    returnOpA_depthTwoChain]
  exact mul_fin5_eq _ _ _ fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num

/-- Exact second memory moment `M₂^(2) = (1 / 625) • Matrix.of ![![1, -1], ![-1, 1]]` of
`depthTwoChain`. -/
theorem memoryMoment_two_depthTwoChain :
    depthTwoChain.memoryMoment 2 = (1 / 625 : ℝ) • Matrix.of ![![(1 : ℝ), -1], ![-1, 1]] := by
  rw [memoryMoment_def, Matrix.mul_assoc, hiddenGenH_sq_mul_exitOpB_depthTwoChain,
    returnOpA_depthTwoChain]
  exact mul_fin5_eq _ _ _ fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num

/-- Exact third memory moment `M₃^(2) = (-3 / 125) • Matrix.of ![![1, -1], ![-1, 1]]` of
`depthTwoChain`. -/
theorem memoryMoment_three_depthTwoChain :
    depthTwoChain.memoryMoment 3 = (-3 / 125 : ℝ) • Matrix.of ![![(1 : ℝ), -1], ![-1, 1]] := by
  rw [memoryMoment_def, Matrix.mul_assoc, hiddenGenH_pow_three_mul_exitOpB_depthTwoChain,
    returnOpA_depthTwoChain]
  exact mul_fin5_eq _ _ _ fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num

/-- Exact fourth memory moment `M₄^(2) = (6 / 25) • Matrix.of ![![1, -1], ![-1, 1]]` of
`depthTwoChain`. -/
theorem memoryMoment_four_depthTwoChain :
    depthTwoChain.memoryMoment 4 = (6 / 25 : ℝ) • Matrix.of ![![(1 : ℝ), -1], ![-1, 1]] := by
  rw [memoryMoment_def, Matrix.mul_assoc, hiddenGenH_pow_four_mul_exitOpB_depthTwoChain,
    returnOpA_depthTwoChain]
  exact mul_fin5_eq _ _ _ fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num

end DepthTwoData

end CoarseMarkovChain

section DepthTwoLadder

open CoarseMarkovChain

/-- Exact memory depth `d_⋆ = 2` for `depthTwoChain`. -/
theorem depthTwoChain_memoryDepth : depthTwoChain.memoryDepth = 2 := by
  refine (depthTwoChain.memoryDepth_eq_coe_iff 2).mpr ⟨fun h0 ↦ ?_, fun k hk ↦ ?_⟩
  · have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0) h0
    rw [memoryMoment_two_depthTwoChain] at h00; norm_num at h00
  · interval_cases k
    · exact memoryMoment_zero_depthTwoChain
    · exact memoryMoment_one_depthTwoChain

/-- Exact linear closure rank `r_cl = 3` for `depthTwoChain`. -/
theorem depthTwoChain_closureRank : depthTwoChain.closureRank = 3 := by
  refine closureRank_eq_of_det_submatrix_blockHankel_ne_zero depthTwoChain rfl ?_
  have h0 : depthTwoChain.returnOpA * depthTwoChain.exitOpB = 0 := by
    rw [← memoryMoment_zero, memoryMoment_zero_depthTwoChain]
  have hS : (depthTwoChain.blockHankel 3 3).submatrix (fun i : Fin 3 ↦ (i, (0 : Fin 2)))
      (fun j : Fin 3 ↦ (j, (0 : Fin 2))) =
      Matrix.of ![![(0 : ℝ), 0, 1 / 625], ![0, 1 / 625, -3 / 125],
        ![1 / 625, -3 / 125, 6 / 25]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [blockHankel_apply, h0, memoryMoment_one_depthTwoChain, memoryMoment_two_depthTwoChain,
        memoryMoment_three_depthTwoChain, memoryMoment_four_depthTwoChain]
  rw [hS, Matrix.det_fin_three]; norm_num

/-- Lower-rank exact linear completions of `depthTwoChain` do not exist: every exact linear
completion requires at least `3` auxiliary coordinates. -/
theorem isEmpty_linearCompletion_depthTwoChain_of_card_lt_three {κ : Type*} [Fintype κ]
    [DecidableEq κ] (hκ : Fintype.card κ < 3) :
    IsEmpty (LinearCompletion depthTwoChain κ) :=
  ⟨fun S ↦ by
    have hle := depthTwoChain.closureRank_le_card_of_linearCompletion S
    rw [depthTwoChain_closureRank] at hle
    omega⟩

/-- Action of the second memory moment of `depthTwoChain` on `q₂ = ![3 / 5, 2 / 5]`. -/
theorem depthTwoChain_memoryMoment_two_mulVec :
    depthTwoChain.memoryMoment 2 *ᵥ ![3 / 5, 2 / 5] = (1 / 3125 : ℝ) • ![(1 : ℝ), -1] := by
  rw [memoryMoment_two_depthTwoChain]
  ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Exact squared Fisher tangent norm `1 / 2343750` of `depthTwoChain.memoryMoment 2 *ᵥ q₂` at
`q₂ = ![3 / 5, 2 / 5]`. -/
theorem depthTwoChain_fisherNormSq :
    fisherNormSq (![3 / 5, 2 / 5])
      (depthTwoChain.memoryMoment 2 *ᵥ ![3 / 5, 2 / 5]) = 1 / 2343750 := by
  rw [depthTwoChain_memoryMoment_two_mulVec, fisherNormSq_def, Fin.sum_univ_two]; norm_num

/-- Disproof of the intermediate Appendix C display `1 / 3,750,000` (`main.tex` lines 1078 and
1082, `arXiv:2610.13951v1`) on `depthTwoChain` at `q₂ = ![3 / 5, 2 / 5]`, alongside verification
that the true squared Fisher norm `1 / 2,343,750` multiplied by `1 / (2 * (4!)^2)` equals the
headline coefficient `1 / 2,700,000,000` of `\label{eq:t8}`. -/
theorem depthTwoChain_fisherNormSq_ne_appendix_display :
    fisherNormSq (![3 / 5, 2 / 5])
        (depthTwoChain.memoryMoment 2 *ᵥ ![3 / 5, 2 / 5]) ≠ 1 / 3750000 ∧
      (1 / (2 * ((4 : ℕ).factorial : ℝ) ^ 2)) * (1 / 3750000 : ℝ) ≠ 1 / 2700000000 ∧
      (1 / (2 * ((4 : ℕ).factorial : ℝ) ^ 2)) *
        fisherNormSq (![3 / 5, 2 / 5])
          (depthTwoChain.memoryMoment 2 *ᵥ ![3 / 5, 2 / 5]) = 1 / 2700000000 := by
  rw [depthTwoChain_fisherNormSq]
  norm_num [Nat.factorial]

/-- Short-time Kullback–Leibler predictive holonomy expansion `(1 / 2700000000) t^8 + O(t^9)` for
`depthTwoChain` at `q₂ = ![3 / 5, 2 / 5]`. -/
theorem depthTwoChain_klDiv_isBigO :
    (fun t : ℝ ↦
      (matrixPredictiveHolonomy InformationTheory.klDiv (depthTwoChain.coarseProp t)
        (NormedSpace.exp (t • depthTwoChain.effGenK)) ![3 / 5, 2 / 5]).toReal -
        (1 / 2700000000) * t ^ 8) =O[𝓝[≥] (0 : ℝ)] fun t ↦ t ^ 9 := by
  obtain ⟨hq, hq_pos⟩ :=
    isSimplexVec_fin2_and_pos (3 / 5) (2 / 5) (by norm_num) (by norm_num) (by norm_num)
  exact klDiv_isBigO_of_coeff_eq depthTwoChain 2
    (by simpa using depthTwoChain_memoryDepth) hq hq_pos
    (by rw [depthTwoChain_fisherNormSq]; norm_num [Nat.factorial]) rfl rfl

end DepthTwoLadder

/-! ### 4. Combined curvature–completion ladder -/

section CompletionLadderSummary

open CoarseMarkovChain

/-- **Exact curvature–completion ladder**: the three concrete coarse Markov chains
`(depthZeroChain, depthOneChain, depthTwoChain)` realize `(memoryDepth, closureRank) = (0, 1)`,
`(1, 2)`, `(2, 3)` with short-time Kullback–Leibler predictive holonomy scalings
`(3 / 256) t^4 + O(t^5)`, `(1 / 6048) t^6 + O(t^7)`, and `(1 / 2700000000) t^8 + O(t^9)`. -/
theorem completion_ladder_summary :
    (depthZeroChain.memoryDepth = 0 ∧ depthZeroChain.closureRank = 1 ∧
      (fun t : ℝ ↦
        (matrixPredictiveHolonomy InformationTheory.klDiv (depthZeroChain.coarseProp t)
          (NormedSpace.exp (t • depthZeroChain.effGenK)) ![3 / 5, 2 / 5]).toReal -
          (3 / 256) * t ^ 4) =O[𝓝[≥] (0 : ℝ)] fun t ↦ t ^ 5) ∧
    (depthOneChain.memoryDepth = 1 ∧ depthOneChain.closureRank = 2 ∧
      (fun t : ℝ ↦
        (matrixPredictiveHolonomy InformationTheory.klDiv (depthOneChain.coarseProp t)
          (NormedSpace.exp (t • depthOneChain.effGenK)) ![7 / 10, 3 / 10]).toReal -
          (1 / 6048) * t ^ 6) =O[𝓝[≥] (0 : ℝ)] fun t ↦ t ^ 7) ∧
    (depthTwoChain.memoryDepth = 2 ∧ depthTwoChain.closureRank = 3 ∧
      (fun t : ℝ ↦
        (matrixPredictiveHolonomy InformationTheory.klDiv (depthTwoChain.coarseProp t)
          (NormedSpace.exp (t • depthTwoChain.effGenK)) ![3 / 5, 2 / 5]).toReal -
          (1 / 2700000000) * t ^ 8) =O[𝓝[≥] (0 : ℝ)] fun t ↦ t ^ 9) :=
  ⟨⟨depthZeroChain_memoryDepth, depthZeroChain_closureRank, depthZeroChain_klDiv_isBigO⟩,
   ⟨depthOneChain_memoryDepth, depthOneChain_closureRank, depthOneChain_klDiv_isBigO⟩,
   ⟨depthTwoChain_memoryDepth, depthTwoChain_closureRank, depthTwoChain_klDiv_isBigO⟩⟩

end CompletionLadderSummary

end

end Papers.arxiv_2610_13951
