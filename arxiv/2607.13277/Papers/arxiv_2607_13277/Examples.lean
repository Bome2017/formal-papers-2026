module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William Huang and Jose Israel Rodriguez, "Euclidean Distance Degrees in Macaulay2",
arXiv:2607.13277 (v1), https://arxiv.org/abs/2607.13277. Original paper copyright (c) 2026
William Huang and Jose Israel Rodriguez, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_2607_13277.Conormal
public import Papers.arxiv_2607_13277.Homotopy

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Concrete Models and Applications: Determinantal Varieties, PNNs, and Multiview Varieties

This module formalizes concrete varieties and parameterized models from Huang and Rodriguez
(2026), Sections 3 and 4 (`arXiv:2607.13277v1`):

- **Unit circle (`Subsection 3.3`)**: `circlePoly` (`x₀² + x₁² - 1`), proving that for every
  `u : Fin 2 → ℂ` with `u 0 ^ 2 + u 1 ^ 2 ≠ 0`, `unitEDCriticalSet circlePoly 1 u` consists of
  the two antipodal points `± u / r` (`r² = u₀² + u₁²`), so `unitEDDegree circlePoly 1 = 2`.
- **`3 × 2` rank-`≤ 1` matrices (`Subsection 3.3`)**: `rank1Mat3x2Minors` (`F`) and
  `rank1Mat3x2DropLastMinors` (`G`), proving `Ideal.span (Set.range G) ≤ Ideal.span (Set.range F)`
  and computing the exact `2`-point Eckart–Young unit ED critical set at `![3, 0, 0, 0, 4, 0]`.
- **Polynomial neural networks (`Subsection 4.1`)**: coordinate-wise power activation
  `pnnActivation`, multi-layer network evaluation `pnnEval`, polynomial map `pnnPolyMap`,
  `neurovariety`, and the `(3, 1, 1)` quadratic network formula `pnnEval_three_one_one_sq`.
- **Anchored multiview varieties (`Subsection 4.2`)**: camera arrangements
  `IsFullRankCameraArrangement`, homogeneous and affine multiview maps `multiviewHomogMap` and
  `multiviewAffineMap`, and `affineAnchoredMultiviewVariety`.

## Main declarations

- `Papers.arxiv_2607_13277.circlePoly`,
  `Papers.arxiv_2607_13277.hasConstantWeightedEDDegree_circlePoly`,
  `Papers.arxiv_2607_13277.unitEDDegree_circlePoly`.
- `Papers.arxiv_2607_13277.rank1Mat3x2Minors`,
  `Papers.arxiv_2607_13277.rank1Mat3x2DropLastMinors`,
  `Papers.arxiv_2607_13277.span_rank1Mat3x2DropLastMinors_le`,
  `Papers.arxiv_2607_13277.ncard_unitEDCriticalSet_rank1Mat3x2Minors_diag`.
- `Papers.arxiv_2607_13277.pnnActivation`, `Papers.arxiv_2607_13277.pnnEval`,
  `Papers.arxiv_2607_13277.pnnPolyMap`, `Papers.arxiv_2607_13277.neurovariety`,
  `Papers.arxiv_2607_13277.pnnEval_three_one_one_sq`.
- `Papers.arxiv_2607_13277.IsFullRankCameraArrangement`,
  `Papers.arxiv_2607_13277.multiviewHomogMap`,
  `Papers.arxiv_2607_13277.multiviewAffineMap`,
  `Papers.arxiv_2607_13277.affineAnchoredMultiviewVariety`.

## Source correspondence

Source: `main.tex` (`arXiv:2607.13277v1`).

- Subsection 3.3 (lines 274–298): `circlePoly`, `unitEDDegree_circlePoly`,
  `rank1Mat3x2Minors`, `rank1Mat3x2DropLastMinors`, `span_rank1Mat3x2DropLastMinors_le`,
  `ncard_unitEDCriticalSet_rank1Mat3x2Minors_diag`.
- Subsection 4.1 (lines 336–345): `pnnActivation`, `pnnEval`, `pnnPolyMap`, `neurovariety`,
  `pnnEval_three_one_one_sq`.
- Subsection 4.2 (lines 348–366), Eq. (15): `IsFullRankCameraArrangement`, `multiviewHomogMap`,
  `multiviewAffineMap`, `affineAnchoredMultiviewVariety`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_13277

open AlgebraicGeometry MvPolynomial
open scoped Matrix

/-! ### Part 1: Unit circle and `3 × 2` rank-`≤ 1` determinantal variety (Subsection 3.3) -/

section CircleAndRankOneMatrices

private lemma one_le_rank_ex {K m p : Type*} [Field K] [Fintype p] {A : Matrix m p K}
    {i : m} {j : p} (h : A i j ≠ 0) : 1 ≤ A.rank := by
  classical
  rw [Matrix.rank, Nat.one_le_iff_ne_zero, ← pos_iff_ne_zero, Module.finrank_pos_iff_exists_ne_zero]
  refine ⟨⟨A.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩, fun h0 ↦ h ?_⟩
  simpa using congrFun (congrArg Subtype.val h0) i

/-- Defining polynomial `![X 0 ^ 2 + X 1 ^ 2 - 1]` of the unit circle in `ℂ²`. -/
noncomputable def circlePoly : Fin 1 → MvPolynomial (Fin 2) ℂ := ![X 0 ^ 2 + X 1 ^ 2 - 1]
theorem circlePoly_def : circlePoly = ![X 0 ^ 2 + X 1 ^ 2 - 1] := rfl

private lemma exists_sq_eq_C (c : ℂ) : ∃ r : ℂ, r ^ 2 = c := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C c) <| by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2)]; norm_num
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hr; exact ⟨r, hr⟩

/-- Outside the isotropic cone `u 0 ^ 2 + u 1 ^ 2 = 0`, `unitEDCriticalSet circlePoly 1 u` is
finite of cardinality `2`. -/
theorem ncard_unitEDCriticalSet_circlePoly_of_ne_zero {u : Fin 2 → ℂ}
    (hu : u 0 ^ 2 + u 1 ^ 2 ≠ 0) :
    (unitEDCriticalSet circlePoly 1 u).Finite ∧
      (unitEDCriticalSet circlePoly 1 u).ncard = 2 := by
  obtain ⟨r, hr⟩ := exists_sq_eq_C (u 0 ^ 2 + u 1 ^ 2)
  have hr0 : r ≠ 0 := fun h0 ↦ hu (by simpa [h0] using hr.symm)
  let p₁ : Fin 2 → ℂ := ![u 0 / r, u 1 / r]
  let p₂ : Fin 2 → ℂ := ![-u 0 / r, -u 1 / r]
  have hne : p₁ ≠ p₂ := by
    intro heq
    have h0 : u 0 / r = -u 0 / r := congrFun heq 0
    have h1 : u 1 / r = -u 1 / r := congrFun heq 1
    have hu0 : u 0 = 0 := by
      have : (2 : ℂ) * u 0 = 0 := by
        have := congrArg (· * r) h0
        simp only [div_mul_cancel₀ _ hr0] at this; linear_combination this
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have hu1 : u 1 = 0 := by
      have : (2 : ℂ) * u 1 = 0 := by
        have := congrArg (· * r) h1
        simp only [div_mul_cancel₀ _ hr0] at this; linear_combination this
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    exact hu (by simp [hu0, hu1])
  have hjac (x : Fin 2 → ℂ) (hx : x 0 ^ 2 + x 1 ^ 2 = 1) :
      (TauCeti.jacobiMatrixAt circlePoly x).rank = 1 := by
    refine le_antisymm ?_ ?_
    · rw [← Matrix.rank_transpose]
      exact (TauCeti.jacobiMatrixAt circlePoly x)ᵀ.rank_le_card_width.trans_eq (Fintype.card_fin 1)
    · by_cases hx0 : x 0 = 0
      · have hx1 : x 1 ≠ 0 := fun h1 ↦ by simp [hx0, h1] at hx
        exact one_le_rank_ex (i := 0) (j := 1)
          (by simp [circlePoly_def, TauCeti.jacobiMatrixAt_apply, hx1])
      · exact one_le_rank_ex (i := 0) (j := 0)
          (by simp [circlePoly_def, TauCeti.jacobiMatrixAt_apply, hx0])
  have htan (x v : Fin 2 → ℂ) :
      v ∈ zariskiTangentSubspace circlePoly x ↔ x 0 * v 0 + x 1 * v 1 = 0 := by
    rw [mem_zariskiTangentSubspace_iff, funext_iff, Fin.forall_fin_one]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, TauCeti.jacobiMatrixAt_apply,
      circlePoly_def, Matrix.cons_val_zero, map_sub, map_add, pderiv_pow, pderiv_one, pderiv_X,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.zero_apply, Pi.single_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, map_zero, map_one, map_mul, map_ofNat, eval_X]
    exact ⟨fun h ↦ by linear_combination h / 2, fun h ↦ by linear_combination 2 * h⟩
  have hset : unitEDCriticalSet circlePoly 1 u = {p₁, p₂} := by
    ext x
    rw [unitEDCriticalSet_def, mem_weightedEDCriticalSet_iff, isWeightedEDCriticalPoint_iff,
      Set.mem_sdiff, mem_zeroLocus_jacobiSingularIdeal_iff, zeroLocus_span,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx0, -⟩, horth⟩
      have hcirc : x 0 ^ 2 + x 1 ^ 2 = 1 := by
        have h := hx0 _ ⟨0, rfl⟩
        simp only [circlePoly_def, Matrix.cons_val_zero, aeval_eq_eval, map_sub, map_add,
          map_pow, map_one, eval_X] at h; linear_combination h
      have hcol : x 0 * u 1 - x 1 * u 0 = 0 := by
        have hv := horth ![-x 1, x 0] (by rw [htan]; simp; ring)
        simp only [Fin.sum_univ_two, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hv
        linear_combination -hv / 2
      have hsq : (x 0 * u 0 + x 1 * u 1) ^ 2 = r ^ 2 := by
        rw [hr]
        linear_combination (u 0 ^ 2 + u 1 ^ 2) * hcirc - (x 0 * u 1 - x 1 * u 0) * hcol
      rcases mul_eq_zero.mp (by linear_combination hsq :
          (x 0 * u 0 + x 1 * u 1 - r) * (x 0 * u 0 + x 1 * u 1 + r) = 0) with hm | hp
      · left
        have hdot : x 0 * u 0 + x 1 * u 1 = r := sub_eq_zero.mp hm
        ext i; fin_cases i
        · change x 0 = u 0 / r; rw [eq_div_iff hr0]
          linear_combination u 0 * hcirc + x 1 * hcol - x 0 * hdot
        · change x 1 = u 1 / r; rw [eq_div_iff hr0]
          linear_combination u 1 * hcirc - x 0 * hcol - x 1 * hdot
      · right
        have hdot : x 0 * u 0 + x 1 * u 1 = -r := by linear_combination hp
        ext i; fin_cases i
        · change x 0 = -u 0 / r; rw [eq_div_iff hr0]
          linear_combination -u 0 * hcirc - x 1 * hcol + x 0 * hdot
        · change x 1 = -u 1 / r; rw [eq_div_iff hr0]
          linear_combination -u 1 * hcirc + x 0 * hcol + x 1 * hdot
    · rintro (rfl | rfl)
      · have hcirc : p₁ 0 ^ 2 + p₁ 1 ^ 2 = 1 := by
          simp only [p₁, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, ← add_div, ← hr]
          exact div_self (pow_ne_zero 2 hr0)
        refine ⟨⟨fun _ ⟨i, hi⟩ ↦ by fin_cases i; subst hi; simp [circlePoly_def, hcirc],
          fun ⟨_, hlt⟩ ↦ by rw [hjac p₁ hcirc] at hlt; omega⟩, fun v hv ↦ ?_⟩
        have hv0 := (htan p₁ v).mp hv
        simp only [Fin.sum_univ_two, Pi.one_apply, p₁, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hv0 ⊢
        have hdot : u 0 * v 0 + u 1 * v 1 = 0 := by
          have := congrArg (· * r) hv0
          simp only [add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hr0, zero_mul] at this
          exact this
        linear_combination 2 * hv0 - 2 * hdot
      · have hcirc : p₂ 0 ^ 2 + p₂ 1 ^ 2 = 1 := by
          simp only [p₂, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, neg_sq, ← add_div,
            ← hr]
          exact div_self (pow_ne_zero 2 hr0)
        refine ⟨⟨fun _ ⟨i, hi⟩ ↦ by fin_cases i; subst hi; simp [circlePoly_def, hcirc],
          fun ⟨_, hlt⟩ ↦ by rw [hjac p₂ hcirc] at hlt; omega⟩, fun v hv ↦ ?_⟩
        have hv0 := (htan p₂ v).mp hv
        simp only [Fin.sum_univ_two, Pi.one_apply, p₂, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hv0 ⊢
        have hdot : u 0 * v 0 + u 1 * v 1 = 0 := by
          have := congrArg (· * (-r)) hv0
          field_simp [hr0] at this
          linear_combination this
        linear_combination 2 * hv0 - 2 * hdot
  rw [hset]; exact ⟨by simp, Set.ncard_pair hne⟩

/-- `circlePoly` satisfies `HasConstantWeightedEDDegree circlePoly 1 1 2`. -/
theorem hasConstantWeightedEDDegree_circlePoly :
    HasConstantWeightedEDDegree circlePoly 1 1 2 := by
  refine ⟨X 0 ^ 2 + X 1 ^ 2, fun h0 ↦ by
    have := congrArg (eval ![1, 0]) h0; simp at this, fun u hu ↦ ?_⟩
  rw [weightedEDCriticalSet_one]; refine ncard_unitEDCriticalSet_circlePoly_of_ne_zero ?_
  simpa using hu

/-- The unit Euclidean distance degree of the circle `X 0 ^ 2 + X 1 ^ 2 - 1 = 0` over `ℂ` is `2`.
-/
theorem unitEDDegree_circlePoly : unitEDDegree circlePoly 1 = 2 :=
  hasConstantWeightedEDDegree_circlePoly.unitEDDegree_eq

/-- The three `2 × 2` minors of a generic `3 × 2` matrix with columns `(X 0, X 1, X 2)` and
`(X 3, X 4, X 5)`. -/
noncomputable def rank1Mat3x2Minors : Fin 3 → MvPolynomial (Fin 6) ℂ :=
  ![X 0 * X 4 - X 1 * X 3, X 0 * X 5 - X 2 * X 3, X 1 * X 5 - X 2 * X 4]
theorem rank1Mat3x2Minors_def : rank1Mat3x2Minors =
    ![X 0 * X 4 - X 1 * X 3, X 0 * X 5 - X 2 * X 3, X 1 * X 5 - X 2 * X 4] := rfl

/-- The complete-intersection subsystem `G` obtained by dropping the third minor of
`rank1Mat3x2Minors` (Subsection 3.3). -/
noncomputable def rank1Mat3x2DropLastMinors : Fin 2 → MvPolynomial (Fin 6) ℂ :=
  ![X 0 * X 4 - X 1 * X 3, X 0 * X 5 - X 2 * X 3]
theorem rank1Mat3x2DropLastMinors_def : rank1Mat3x2DropLastMinors =
    ![X 0 * X 4 - X 1 * X 3, X 0 * X 5 - X 2 * X 3] := rfl

/-- The ideal generated by `rank1Mat3x2DropLastMinors` is contained in that generated by
`rank1Mat3x2Minors`. -/
theorem span_rank1Mat3x2DropLastMinors_le :
    Ideal.span (Set.range rank1Mat3x2DropLastMinors) ≤
      Ideal.span (Set.range rank1Mat3x2Minors) := by
  rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
  · exact Ideal.subset_span ⟨0, rfl⟩
  · exact Ideal.subset_span ⟨1, rfl⟩

/-- The `3 × 2` rank-`≤ 1` variety is contained in the zero locus of `rank1Mat3x2DropLastMinors`.
-/
theorem zeroLocus_rank1Mat3x2Minors_subset :
    zeroLocus ℂ (Ideal.span (Set.range rank1Mat3x2Minors)) ⊆
      zeroLocus ℂ (Ideal.span (Set.range rank1Mat3x2DropLastMinors)) :=
  zeroLocus_anti_mono span_rank1Mat3x2DropLastMinors_le

/-- At the diagonal rank-`2` matrix `![3, 0, 0, 0, 4, 0]`, `unitEDCriticalSet rank1Mat3x2Minors 2`
is finite of cardinality `2` (the two rank-`1` Eckart–Young truncations `![3, 0, 0, 0, 0, 0]` and
`![0, 0, 0, 0, 4, 0]`). -/
theorem ncard_unitEDCriticalSet_rank1Mat3x2Minors_diag :
    (unitEDCriticalSet rank1Mat3x2Minors 2 ![3, 0, 0, 0, 4, 0]).Finite ∧
      (unitEDCriticalSet rank1Mat3x2Minors 2 ![3, 0, 0, 0, 4, 0]).ncard = 2 := by
  let u : Fin 6 → ℂ := ![3, 0, 0, 0, 4, 0]
  let p₁ : Fin 6 → ℂ := ![3, 0, 0, 0, 0, 0]
  let p₂ : Fin 6 → ℂ := ![0, 0, 0, 0, 4, 0]
  have hne : p₁ ≠ p₂ := fun h ↦ by have h0 := congrFun h 0; simp [p₁, p₂] at h0
  have hrk_p₁ : (TauCeti.jacobiMatrixAt rank1Mat3x2Minors p₁).rank = 2 := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.rank]
      have hle : LinearMap.range (TauCeti.jacobiMatrixAt rank1Mat3x2Minors p₁).mulVecLin ≤
          Submodule.span ℂ ({![3, 0, 0], ![0, 3, 0]} : Set (Fin 3 → ℂ)) := by
        rintro _ ⟨w, rfl⟩
        have heq : (TauCeti.jacobiMatrixAt rank1Mat3x2Minors p₁).mulVec w =
            w 4 • ![3, 0, 0] + w 5 • ![0, 3, 0] := by
          ext i; fin_cases i <;>
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, rank1Mat3x2Minors_def, p₁,
              TauCeti.jacobiMatrixAt_apply] <;> ring
        change (TauCeti.jacobiMatrixAt rank1Mat3x2Minors p₁).mulVec w ∈ _
        rw [heq]
        exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      exact (Submodule.finrank_mono hle).trans
        ((finrank_span_le_card ({![3, 0, 0], ![0, 3, 0]} : Set (Fin 3 → ℂ))).trans
          (by simp [Set.toFinset_insert]))
    · rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
      refine ⟨⟨![0, 1], by decide⟩, ⟨![4, 5], by decide⟩, ?_⟩
      rw [Matrix.det_fin_two]
      simp [rank1Mat3x2Minors_def, p₁, TauCeti.jacobiMatrixAt_apply]
  have hrk_p₂ : (TauCeti.jacobiMatrixAt rank1Mat3x2Minors p₂).rank = 2 := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.rank]
      have hle : LinearMap.range (TauCeti.jacobiMatrixAt rank1Mat3x2Minors p₂).mulVecLin ≤
          Submodule.span ℂ ({![4, 0, 0], ![0, 0, -4]} : Set (Fin 3 → ℂ)) := by
        rintro _ ⟨w, rfl⟩
        have heq : (TauCeti.jacobiMatrixAt rank1Mat3x2Minors p₂).mulVec w =
            w 0 • ![4, 0, 0] + w 2 • ![0, 0, -4] := by
          ext i; fin_cases i <;>
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, rank1Mat3x2Minors_def, p₂,
              TauCeti.jacobiMatrixAt_apply] <;> ring
        change (TauCeti.jacobiMatrixAt rank1Mat3x2Minors p₂).mulVec w ∈ _
        rw [heq]
        exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      exact (Submodule.finrank_mono hle).trans
        ((finrank_span_le_card ({![4, 0, 0], ![0, 0, -4]} : Set (Fin 3 → ℂ))).trans
          (by simp [Set.toFinset_insert]))
    · rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
      refine ⟨⟨![0, 2], by decide⟩, ⟨![0, 2], by decide⟩, ?_⟩
      rw [Matrix.det_fin_two]
      simp [rank1Mat3x2Minors_def, p₂, TauCeti.jacobiMatrixAt_apply]
  have htan (x v : Fin 6 → ℂ) : v ∈ zariskiTangentSubspace rank1Mat3x2Minors x ↔
      x 4 * v 0 - x 3 * v 1 - x 1 * v 3 + x 0 * v 4 = 0 ∧
        x 5 * v 0 - x 3 * v 2 - x 2 * v 3 + x 0 * v 5 = 0 ∧
        x 5 * v 1 - x 4 * v 2 - x 2 * v 4 + x 1 * v 5 = 0 := by
    have h3 : (∀ i : Fin 3,
        ((TauCeti.jacobiMatrixAt rank1Mat3x2Minors x).mulVec v) i = 0) ↔
        ((TauCeti.jacobiMatrixAt rank1Mat3x2Minors x).mulVec v) 0 = 0 ∧
          ((TauCeti.jacobiMatrixAt rank1Mat3x2Minors x).mulVec v) 1 = 0 ∧
          ((TauCeti.jacobiMatrixAt rank1Mat3x2Minors x).mulVec v) 2 = 0 :=
      ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
    rw [mem_zariskiTangentSubspace_iff, funext_iff]; simp only [Pi.zero_apply]; rw [h3]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, TauCeti.jacobiMatrixAt_apply,
      rank1Mat3x2Minors_def, Matrix.cons_val, map_sub, pderiv_mul, pderiv_X,
      Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, map_zero, map_one, map_mul, eval_X,
      mul_zero, zero_mul, add_zero, zero_add]
    refine and_congr ?_ (and_congr ?_ ?_) <;>
      exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  have hset : unitEDCriticalSet rank1Mat3x2Minors 2 u = {p₁, p₂} := by
    ext x
    rw [unitEDCriticalSet_def, mem_weightedEDCriticalSet_iff, isWeightedEDCriticalPoint_iff,
      Set.mem_sdiff, mem_zeroLocus_jacobiSingularIdeal_iff, zeroLocus_span,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx0, hnsing⟩, horth⟩
      have hm0 : x 0 * x 4 - x 1 * x 3 = 0 := by
        simpa [rank1Mat3x2Minors_def, aeval_eq_eval] using hx0 _ ⟨0, rfl⟩
      have hm1 : x 0 * x 5 - x 2 * x 3 = 0 := by
        simpa [rank1Mat3x2Minors_def, aeval_eq_eval] using hx0 _ ⟨1, rfl⟩
      have hm2 : x 1 * x 5 - x 2 * x 4 = 0 := by
        simpa [rank1Mat3x2Minors_def, aeval_eq_eval] using hx0 _ ⟨2, rfl⟩
      have hv_col1 : ![x 0, x 1, x 2, 0, 0, 0] ∈ zariskiTangentSubspace rank1Mat3x2Minors x := by
        rw [htan]; simp only [Matrix.cons_val]; refine ⟨?_, ?_, ?_⟩
        · linear_combination hm0
        · linear_combination hm1
        · linear_combination hm2
      have hv_col2 : ![0, 0, 0, x 3, x 4, x 5] ∈ zariskiTangentSubspace rank1Mat3x2Minors x := by
        rw [htan]; simp only [Matrix.cons_val]; refine ⟨?_, ?_, ?_⟩
        · linear_combination hm0
        · linear_combination hm1
        · linear_combination hm2
      have hv_c12 : ![0, 0, 0, x 0, x 1, x 2] ∈ zariskiTangentSubspace rank1Mat3x2Minors x := by
        rw [htan]; simp only [Matrix.cons_val]; refine ⟨by ring, by ring, by ring⟩
      have hv_c21 : ![x 3, x 4, x 5, 0, 0, 0] ∈ zariskiTangentSubspace rank1Mat3x2Minors x := by
        rw [htan]; simp only [Matrix.cons_val]; refine ⟨by ring, by ring, by ring⟩
      have hv_r2 : ![0, x 0, 0, 0, x 3, 0] ∈ zariskiTangentSubspace rank1Mat3x2Minors x := by
        rw [htan]; simp only [Matrix.cons_val]; refine ⟨by ring, by ring, ?_⟩
        linear_combination hm1
      have hv_r3 : ![0, 0, x 0, 0, 0, x 3] ∈ zariskiTangentSubspace rank1Mat3x2Minors x := by
        rw [htan]; simp only [Matrix.cons_val]; refine ⟨by ring, by ring, ?_⟩
        linear_combination -hm0
      have hc1 := horth _ hv_col1; have hc2 := horth _ hv_col2
      have hc12 := horth _ hv_c12; have hc21 := horth _ hv_c21
      have hr2 := horth _ hv_r2; have hr3 := horth _ hv_r3
      simp only [Fin.sum_univ_six, Pi.one_apply, u, Matrix.cons_val, mul_zero,
        add_zero, zero_add, sub_zero, mul_one] at hc1 hc2 hc12 hc21 hr2 hr3
      have hlin34 : 3 * x 3 = 4 * x 1 := by
        have h : (2 : ℂ) * (3 * x 3 - 4 * x 1) = 0 := by linear_combination hc12 - hc21
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left two_ne_zero)
      by_cases hx0_z : x 0 = 0
      · right
        have h1 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 0 := by
          have : (2 : ℂ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) = 0 := by
            rw [hx0_z] at hc1 ⊢; linear_combination hc1
          exact (mul_eq_zero.mp this).resolve_left two_ne_zero
        have hx1_sq : (4 : ℂ) * x 1 ^ 2 = 0 := by
          have h04 : x 0 * x 4 = 0 := by rw [hx0_z]; ring
          linear_combination -x 1 * hlin34 - 3 * hm0 + 3 * h04
        have hx1_z : x 1 = 0 := eq_zero_of_pow_eq_zero
          ((mul_eq_zero.mp hx1_sq).resolve_left (by norm_num))
        have hx2_sq : x 2 ^ 2 = 0 := by
          have h0sq : x 0 ^ 2 = 0 := by rw [hx0_z]; ring
          have h1sq : x 1 ^ 2 = 0 := by rw [hx1_z]; ring
          linear_combination h1 - h0sq - h1sq
        have hx2_z : x 2 = 0 := eq_zero_of_pow_eq_zero hx2_sq
        have hx3_z : x 3 = 0 := by
          have h : (3 : ℂ) * x 3 = 0 := by rw [hx1_z] at hlin34; linear_combination hlin34
          exact (mul_eq_zero.mp h).resolve_left (by norm_num)
        have hx5_z : x 5 = 0 := by
          have h := horth ![0, 0, 0, 0, 0, 1] (by rw [htan]; simp [hx0_z, hx1_z, hx2_z])
          simp only [Fin.sum_univ_six, Pi.one_apply, u, Matrix.cons_val, mul_zero,
            add_zero, zero_add, sub_zero, mul_one] at h
          exact (mul_eq_zero.mp h).resolve_left two_ne_zero
        have hx4_ne : x 4 ≠ 0 := fun hx4_z ↦ hnsing <| by
          refine ⟨hx0, ?_⟩
          have hJ0 : TauCeti.jacobiMatrixAt rank1Mat3x2Minors x = 0 := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [rank1Mat3x2Minors_def, TauCeti.jacobiMatrixAt_apply,
                hx0_z, hx1_z, hx2_z, hx3_z, hx4_z, hx5_z]
          rw [hJ0, Matrix.rank_zero]; norm_num
        have h2 : x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 = 4 * x 4 := by
          have : (2 : ℂ) * (x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 - 4 * x 4) = 0 := by
            linear_combination hc2
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left two_ne_zero)
        have hx4_eq : x 4 = 4 := by
          have h4sq : x 4 * (x 4 - 4) = 0 := by
            have h3sq : x 3 ^ 2 = 0 := by rw [hx3_z]; ring
            have h5sq : x 5 ^ 2 = 0 := by rw [hx5_z]; ring
            linear_combination h2 - h3sq - h5sq
          exact sub_eq_zero.mp ((mul_eq_zero.mp h4sq).resolve_left hx4_ne)
        ext i; fin_cases i <;> simp [p₂, hx0_z, hx1_z, hx2_z, hx3_z, hx4_eq, hx5_z]
      · left
        have hx3_z : x 3 = 0 := by
          by_contra hx3_ne
          have hr2' : x 0 * x 1 + (x 4 - 4) * x 3 = 0 :=
            (mul_eq_zero.mp (by linear_combination hr2 :
              (2 : ℂ) * (x 0 * x 1 + (x 4 - 4) * x 3) = 0)).resolve_left two_ne_zero
          have hr3' : x 0 * x 2 + x 5 * x 3 = 0 :=
            (mul_eq_zero.mp (by linear_combination hr3 :
              (2 : ℂ) * (x 0 * x 2 + x 5 * x 3) = 0)).resolve_left two_ne_zero
          have he1 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 3 * x 0 :=
            sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hc1 :
              (2 : ℂ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 3 * x 0) = 0)).resolve_left two_ne_zero)
          have h34 : 3 * x 0 ^ 2 + 3 * x 3 ^ 2 = 16 * x 0 := by
            have hmul : x 3 * (3 * x 0 ^ 2 + 3 * x 3 ^ 2 - 16 * x 0) = 0 := by
              linear_combination
                4 * x 0 * hr2' - 4 * x 3 * hm0 + (x 0 ^ 2 + x 3 ^ 2) * hlin34
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hx3_ne)
          have hx2_zero : x 2 = 0 := by
            have hprod : x 2 * (3 * x 0 ^ 2 + 3 * x 3 ^ 2) = 0 := by
              linear_combination 3 * x 0 * hr3' - 3 * x 3 * hm1
            rw [h34] at hprod
            have h16 : (16 : ℂ) * (x 2 * x 0) = 0 := by linear_combination hprod
            exact (mul_eq_zero.mp ((mul_eq_zero.mp h16).resolve_left (by norm_num))).resolve_right
              hx0_z
          have h7 : (7 : ℂ) * x 0 ^ 2 = 0 := by
            have h2sq : x 2 ^ 2 = 0 := by rw [hx2_zero]; ring
            linear_combination 16 * he1 - 3 * h34 - 16 * h2sq + (4 * x 1 + 3 * x 3) * hlin34
          exact hx0_z (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h7).resolve_left (by norm_num)))
        have hx1_z : x 1 = 0 := by
          have h : (4 : ℂ) * x 1 = 0 := by rw [hx3_z] at hlin34; linear_combination -hlin34
          exact (mul_eq_zero.mp h).resolve_left (by norm_num)
        have hx4_z : x 4 = 0 := by
          have h : x 0 * x 4 = 0 := by rw [hx3_z, hx1_z] at hm0; linear_combination hm0
          exact (mul_eq_zero.mp h).resolve_left hx0_z
        have h2 : x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 = 0 := by
          have : (2 : ℂ) * (x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2) = 0 := by
            rw [hx4_z] at hc2 ⊢; linear_combination hc2
          exact (mul_eq_zero.mp this).resolve_left two_ne_zero
        have hx5_sq : x 5 ^ 2 = 0 := by
          have h3sq : x 3 ^ 2 = 0 := by rw [hx3_z]; ring
          have h4sq : x 4 ^ 2 = 0 := by rw [hx4_z]; ring
          linear_combination h2 - h3sq - h4sq
        have hx5_z : x 5 = 0 := eq_zero_of_pow_eq_zero hx5_sq
        have hx2_z : x 2 = 0 := by
          have h := horth ![0, 0, 1, 0, 0, 0] (by rw [htan]; simp [hx3_z, hx4_z, hx5_z])
          simp only [Fin.sum_univ_six, Pi.one_apply, u, Matrix.cons_val, mul_zero,
            add_zero, zero_add, sub_zero, mul_one] at h
          exact (mul_eq_zero.mp h).resolve_left two_ne_zero
        have h1 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 3 * x 0 :=
          sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hc1 :
            (2 : ℂ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 3 * x 0) = 0)).resolve_left two_ne_zero)
        have hx0_eq : x 0 = 3 := by
          have h0sq : x 0 * (x 0 - 3) = 0 := by
            have h1sq : x 1 ^ 2 = 0 := by rw [hx1_z]; ring
            have h2sq : x 2 ^ 2 = 0 := by rw [hx2_z]; ring
            linear_combination h1 - h1sq - h2sq
          exact sub_eq_zero.mp ((mul_eq_zero.mp h0sq).resolve_left hx0_z)
        ext i; fin_cases i <;> simp [p₁, hx0_eq, hx1_z, hx2_z, hx3_z, hx4_z, hx5_z]
    · rintro (rfl | rfl)
      · refine ⟨⟨fun _ ⟨i, hi⟩ ↦ by fin_cases i <;> subst hi <;> simp [rank1Mat3x2Minors_def, p₁],
          fun ⟨_, hlt⟩ ↦ by rw [hrk_p₁] at hlt; omega⟩, fun v hv ↦ ?_⟩
        obtain ⟨h0, _, _⟩ := (htan p₁ v).mp hv
        simp only [p₁, Matrix.cons_val, zero_mul, zero_sub] at h0
        have hv4 : v 4 = 0 := by linear_combination h0 / 3
        simp only [Fin.sum_univ_six, Pi.one_apply, p₁, u, Matrix.cons_val, hv4]; ring
      · refine ⟨⟨fun _ ⟨i, hi⟩ ↦ by fin_cases i <;> subst hi <;> simp [rank1Mat3x2Minors_def, p₂],
          fun ⟨_, hlt⟩ ↦ by rw [hrk_p₂] at hlt; omega⟩, fun v hv ↦ ?_⟩
        obtain ⟨h0, _, _⟩ := (htan p₂ v).mp hv
        simp only [p₂, Matrix.cons_val, zero_mul, sub_zero, add_zero] at h0
        have hv0 : v 0 = 0 := by linear_combination h0 / 4
        simp only [Fin.sum_univ_six, Pi.one_apply, p₂, u, Matrix.cons_val, hv0]; ring
  rw [hset]; exact ⟨by simp, Set.ncard_pair hne⟩

end CircleAndRankOneMatrices

/-! ### Part 2: Polynomial neural networks and multiview varieties (Section 4) -/

section PolynomialNeuralNetworks
variable {R : Type*} [CommRing R]

/-- Coordinate-wise `r`-th power activation map `x ↦ (x₁^r, …, x_m^r)` (Subsection 4.1). -/
def pnnActivation (r m : ℕ) (x : Fin m → R) : Fin m → R := fun i ↦ x i ^ r
theorem pnnActivation_def (r m : ℕ) (x : Fin m → R) :
    pnnActivation r m x = fun i ↦ x i ^ r := rfl
@[simp, grind =] theorem pnnActivation_apply (r m : ℕ) (x : Fin m → R) (i : Fin m) :
    pnnActivation r m x i = x i ^ r := rfl

/-- Evaluation of an `L`-layer polynomial neural network with layer widths `d : Fin (L + 1) → ℕ`,
weight matrices `W`, and activation degree `r` on an input vector `x : Fin (d 0) → R` (Eq. (14)). -/
def pnnEval : ∀ {L : ℕ} (d : Fin (L + 1) → ℕ)
    (_W : (i : Fin L) → Matrix (Fin (d i.succ)) (Fin (d i.castSucc)) R) (_r : ℕ),
    (Fin (d 0) → R) → (Fin (d (Fin.last L)) → R)
  | 0, _, _, _, x => x
  | 1, _, W, _, x => (W 0).mulVec x
  | L + 2, d, W, r, x =>
      let prev := pnnEval (fun i ↦ d i.castSucc) (fun i ↦ W i.castSucc) r x
      (W (Fin.last (L + 1))).mulVec (pnnActivation r (d (Fin.last (L + 1)).castSucc) prev)

/-- Polynomial representation `p_{(d, r)} ∈ (MvPolynomial (Fin (d 0)) R)^{d_L}` of an `L`-layer
polynomial neural network (Subsection 4.1). -/
noncomputable def pnnPolyMap {L : ℕ} (d : Fin (L + 1) → ℕ)
    (W : (i : Fin L) → Matrix (Fin (d i.succ)) (Fin (d i.castSucc)) R) (r : ℕ) :
    Fin (d (Fin.last L)) → MvPolynomial (Fin (d 0)) R :=
  pnnEval d (fun i ↦ (W i).map C) r X

/-- Monomial-coefficient coordinates of `pnnPolyMap d W r` in
`Fin (d (Fin.last L)) × (Fin (d 0) →₀ ℕ) → R`. -/
noncomputable def pnnCoeffMap {L : ℕ} (d : Fin (L + 1) → ℕ)
    (W : (i : Fin L) → Matrix (Fin (d i.succ)) (Fin (d i.castSucc)) R) (r : ℕ) :
    Fin (d (Fin.last L)) × (Fin (d 0) →₀ ℕ) → R :=
  fun p ↦ (pnnPolyMap d W r p.1).coeff p.2

/-- The neurovariety over a field `K` associated with architecture `(d, r)`: the Zariski closure
of the image of `pnnCoeffMap d · r` in the space of polynomial-tuple coefficients
`Fin (d (Fin.last L)) × (Fin (d 0) →₀ ℕ) → K` (Subsection 4.1). -/
noncomputable def neurovariety (K : Type*) [Field K] {L : ℕ} (d : Fin (L + 1) → ℕ) (r : ℕ) :
    Set (Fin (d (Fin.last L)) × (Fin (d 0) →₀ ℕ) → K) :=
  zariskiClosure K (Set.range fun W ↦ pnnCoeffMap d W r)

/-- For the shallow architecture `d = ![3, 1, 1]` with quadratic activation `r = 2`,
`pnnEval` evaluates to `W₂ 0 0 * (W₁ 0 0 * x 0 + W₁ 0 1 * x 1 + W₁ 0 2 * x 2) ^ 2`. -/
theorem pnnEval_three_one_one_sq
    (W : (i : Fin 2) → Matrix (Fin (![3, 1, 1] i.succ)) (Fin (![3, 1, 1] i.castSucc)) R)
    (x : Fin 3 → R) :
    pnnEval ![3, 1, 1] W 2 x (0 : Fin 1) =
      W (1 : Fin 2) (0 : Fin 1) (0 : Fin 1) *
        (W (0 : Fin 2) (0 : Fin 1) (0 : Fin 3) * x 0 +
          W (0 : Fin 2) (0 : Fin 1) (1 : Fin 3) * x 1 +
          W (0 : Fin 2) (0 : Fin 1) (2 : Fin 3) * x 2) ^ 2 := by
  change ∑ j : Fin 1, W (1 : Fin 2) (0 : Fin 1) j *
      (∑ k : Fin 3, W (0 : Fin 2) j k * x k) ^ 2 = _
  rw [Fin.sum_univ_one, Fin.sum_univ_three]

end PolynomialNeuralNetworks

section MultiviewVarieties

/-- A camera arrangement `C = (C₁, …, Cₙ)` of `(h + 1) × (N + 1)` matrices is full-rank when
every camera matrix `C i` has rank `h + 1` (Subsection 4.2). -/
def IsFullRankCameraArrangement {K : Type*} [Field K] {n h N : ℕ}
    (C : Fin n → Matrix (Fin (h + 1)) (Fin (N + 1)) K) : Prop :=
  ∀ i : Fin n, (C i).rank = h + 1

/-- Homogeneous multiview map `X ↦ (C₁ X, …, Cₙ X)` associated with a camera arrangement `C`
(Eq. (15)). -/
def multiviewHomogMap {R : Type*} [CommRing R] {n h N : ℕ}
    (C : Fin n → Matrix (Fin (h + 1)) (Fin (N + 1)) R) (X : Fin (N + 1) → R) :
    Fin n → Fin (h + 1) → R :=
  fun i ↦ (C i).mulVec X

/-- Standard affine-chart multiview map `(Fin N → K) → (Fin n → Fin h → K)` sending `x` to the
dehomogenized camera projections of `Fin.cons 1 x`. -/
def multiviewAffineMap {K : Type*} [Field K] {n h N : ℕ}
    (C : Fin n → Matrix (Fin (h + 1)) (Fin (N + 1)) K) (x : Fin N → K) :
    Fin n → Fin h → K :=
  fun i j ↦
    let y := (C i).mulVec (Fin.cons (1 : K) x)
    y j.castSucc / y (Fin.last h)

/-- The affine multiview variety `(C □ Y)_Aff` anchored at `Y ⊆ Fin N → K`: the Zariski closure
of the image of `Y` under `Function.uncurry ∘ multiviewAffineMap C` in `Fin n × Fin h → K`
(Subsection 4.2). -/
def affineAnchoredMultiviewVariety {K : Type*} [Field K] {n h N : ℕ}
    (C : Fin n → Matrix (Fin (h + 1)) (Fin (N + 1)) K) (Y : Set (Fin N → K)) :
    Set (Fin n × Fin h → K) :=
  zariskiClosure K (Set.range fun y : Y ↦ Function.uncurry (multiviewAffineMap C y.1))

end MultiviewVarieties

end Papers.arxiv_2607_13277
