module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiongxin Yang, "$0/1$-Polytopes with
   Exponentially Small Edge Expansion", arXiv:2608.01870, https://arxiv.org/abs/2608.01870.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01870.BaseBlocks
public import PaperLib.Combinatorics.Optimization.IncidenceMatrix
public import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity

import Mathlib.Data.Fin.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Directed-Path Network Matrices, Total Unimodularity, and Inequality Description of `P_n`

This module formalizes Section 6 (, lines 915–955) of Xiongxin Yang,
*$0/1$-Polytopes with Exponentially Small Edge Expansion* (`arXiv:2608.01870`), establishing
total unimodularity of directed-path network matrices and deriving the sparse linear inequality
description of the polytope `P_n`:

1. **Directed-path network matrices and total unimodularity**:
   `pathNetworkEntry` and `IsPathNetworkMatrix` formalize integer matrices whose columns are
   signed incidence vectors of directed paths on an oriented path graph of `m` edges, and
   `IsPathNetworkMatrix.isTotallyUnimodular` proves that every such matrix is totally unimodular
   by factoring through the vertex-edge incidence matrix of the path.
2. **Constraint matrix `B_n` and coordinate bounds**:
   `constraintMatrixB n` encodes the `2n` coupling inequalities `x_{i,1} + x_{i,2} + t ≤ 2` and
   `y_{i,1} + y_{i,2} - t ≤ 1`. `isPathNetworkMatrix_constraintMatrixB` shows that
   `constraintMatrixB n` is a network matrix on a `2n`-edge path with `n` forward and `n` backward
   edges, yielding `isTotallyUnimodular_constraintMatrixB` and total unimodularity of the full
   `(10n + 2) × (4n + 1)` system (`isTotallyUnimodular_fullConstraintMatrix`).
3. **Integrality and `0/1` vertex characterization of `tuPolyhedron n`**:
   `tuPolyhedron n` defines the bounded linear inequality system in `ℝ^{4n+1}`. By Hoffman–Kruskal
   integrality (`tuPolyhedron_eq_integerHull`), `integerHull (tuPolyhedron n) = tuPolyhedron n`,
   and `tuPolyhedron_inter_intPoints_eq` shows that its integer points are precisely
   `tuVertexSet n = (C^n × D^n × {0}) ∪ (D^n × C^n × {1})`, giving
   `tuPolyhedron_eq_convexHull_tuVertexSet`.

## Main declarations

- `Papers.arxiv_2608_01870.pathNetworkEntry`,
  `Papers.arxiv_2608_01870.IsPathNetworkMatrix`,
  `Papers.arxiv_2608_01870.IsPathNetworkMatrix.isTotallyUnimodular`.
- `Papers.arxiv_2608_01870.constraintMatrixB`,
  `Papers.arxiv_2608_01870.isPathNetworkMatrix_constraintMatrixB`,
  `Papers.arxiv_2608_01870.isTotallyUnimodular_constraintMatrixB`,
  `Papers.arxiv_2608_01870.fullConstraintMatrix`,
  `Papers.arxiv_2608_01870.isTotallyUnimodular_fullConstraintMatrix`.
- `Papers.arxiv_2608_01870.tuPolyhedron`,
  `Papers.arxiv_2608_01870.tuPolyhedron_eq_integerHull`,
  `Papers.arxiv_2608_01870.tuVertexSet`,
  `Papers.arxiv_2608_01870.tuPolyhedron_inter_intPoints_eq`,
  `Papers.arxiv_2608_01870.tuPolyhedron_eq_convexHull_tuVertexSet`.

## Source correspondence

In `main.tex` (`arXiv:2608.01870`):
- Section 6 (, lines 918–943): `tuPolyhedron`,
  `constraintMatrixB` (`B_n`), `fullConstraintMatrix` (`10n + 2` inequalities),
  `isPathNetworkMatrix_constraintMatrixB`, `isTotallyUnimodular_constraintMatrixB`,
  `tuPolyhedron_eq_integerHull`, `tuPolyhedron_inter_intPoints_eq`, and
  `tuPolyhedron_eq_convexHull_tuVertexSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Finset Function
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_01870

/-! ### 1. Directed-Path Network Matrices and Total Unimodularity -/

section PathNetworkMatrix

/-- Signed incidence entry on edge `e : Fin m` of the directed path from `s` to `t` on a path graph
with vertices `Fin (m + 1)` and edge orientation `σ : Fin m → SignType` (`1` for forward
`e.castSucc → e.succ`, `-1` for backward `e.succ → e.castSucc`). -/
def pathNetworkEntry {m : ℕ} (σ : Fin m → SignType) (s t : Fin (m + 1)) (e : Fin m) : ℤ :=
  if s ≤ e.castSucc ∧ e.succ ≤ t then (σ e : ℤ)
  else if t ≤ e.castSucc ∧ e.succ ≤ s then -(σ e : ℤ)
  else 0

/-- Definitional expansion of `pathNetworkEntry`. -/
theorem pathNetworkEntry_def {m : ℕ} (σ : Fin m → SignType) (s t : Fin (m + 1)) (e : Fin m) :
    pathNetworkEntry σ s t e =
      if s ≤ e.castSucc ∧ e.succ ≤ t then (σ e : ℤ)
      else if t ≤ e.castSucc ∧ e.succ ≤ s then -(σ e : ℤ)
      else 0 := rfl

/-- An integer matrix `A : Matrix (Fin m) (Fin r) ℤ` is a *directed-path network matrix* if there
exist a nonzero edge orientation `σ : Fin m → SignType` of the `m`-edge path on `Fin (m + 1)` and
endpoint pairs `(s j, t j)` for each column `j : Fin r` such that column `j` is the signed
incidence vector of the directed path from `s j` to `t j`. -/
def IsPathNetworkMatrix {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℤ) : Prop :=
  ∃ (σ : Fin m → SignType) (s t : Fin r → Fin (m + 1)),
    (∀ e, σ e ≠ 0) ∧ ∀ e j, A e j = pathNetworkEntry σ (s j) (t j) e

/-- Definitional expansion of `IsPathNetworkMatrix`. -/
theorem isPathNetworkMatrix_def {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℤ) :
    IsPathNetworkMatrix A =
      ∃ (σ : Fin m → SignType) (s t : Fin r → Fin (m + 1)),
        (∀ e, σ e ≠ 0) ∧ ∀ e j, A e j = pathNetworkEntry σ (s j) (t j) e := rfl

private lemma signType_cast_mem_range (s : SignType) :
    (s : ℤ) ∈ Set.range SignType.cast :=
  ⟨s, rfl⟩

private lemma neg_signType_cast_mem_range (s : SignType) :
    -(s : ℤ) ∈ Set.range SignType.cast :=
  ⟨-s, by simp⟩

private lemma signType_sq_eq_one {s : SignType} (hs : s ≠ 0) :
    (s : ℤ) * (s : ℤ) = 1 := by
  cases s with
  | zero => exact False.elim (hs rfl)
  | neg => simp
  | pos => simp

/-- Full `(m + 1) × m` oriented vertex-edge incidence matrix of the `m`-edge path oriented by `σ`.
-/
private def pathFullIncMatrix {m : ℕ} (σ : Fin m → SignType) :
    Matrix (Fin (m + 1)) (Fin m) ℤ :=
  Matrix.of fun v e ↦
    (σ e : ℤ) * ((if v = e.succ then 1 else 0) - (if v = e.castSucc then 1 else 0))

/-- Lower `m × m` block of `pathFullIncMatrix σ` obtained by deleting vertex `0`. -/
private def pathLowerIncMatrix {m : ℕ} (σ : Fin m → SignType) :
    Matrix (Fin m) (Fin m) ℤ :=
  (pathFullIncMatrix σ).submatrix Fin.succ id

/-- `(m + 1) × r` vertex-endpoint incidence matrix with `+1` at `t j` and `-1` at `s j`. -/
private def endpointDiffMatrix {m r : ℕ} (s t : Fin r → Fin (m + 1)) :
    Matrix (Fin (m + 1)) (Fin r) ℤ :=
  Matrix.of fun v j ↦
    (Pi.single (M := fun _ ↦ ℤ) (t j) 1 v) - (Pi.single (M := fun _ ↦ ℤ) (s j) 1 v)

/-- Lower `m × r` block of `endpointDiffMatrix s t` obtained by deleting vertex `0`. -/
private def endpointLowerDiffMatrix {m r : ℕ} (s t : Fin r → Fin (m + 1)) :
    Matrix (Fin m) (Fin r) ℤ :=
  (endpointDiffMatrix s t).submatrix Fin.succ id

private lemma pathFullIncMatrix_mul_pathNetwork {m r : ℕ} {σ : Fin m → SignType}
    (hσ : ∀ e, σ e ≠ 0) (s t : Fin r → Fin (m + 1)) {A : Matrix (Fin m) (Fin r) ℤ}
    (hA : ∀ e j, A e j = pathNetworkEntry σ (s j) (t j) e) :
    pathFullIncMatrix σ * A = endpointDiffMatrix s t := by
  ext v j
  simp only [Matrix.mul_apply, pathFullIncMatrix, Matrix.of_apply, hA, pathNetworkEntry_def,
    endpointDiffMatrix]
  have hterm (e : Fin m) :
      (σ e : ℤ) * ((if v = e.succ then 1 else 0) - (if v = e.castSucc then 1 else 0)) *
        (if s j ≤ e.castSucc ∧ e.succ ≤ t j then (σ e : ℤ)
         else if t j ≤ e.castSucc ∧ e.succ ≤ s j then -(σ e : ℤ) else 0) =
      ((if v.1 = e.1 + 1 then (1 : ℤ) else 0) - (if v.1 = e.1 then 1 else 0)) *
        (if (s j).1 ≤ e.1 ∧ e.1 + 1 ≤ (t j).1 then 1
         else if (t j).1 ≤ e.1 ∧ e.1 + 1 ≤ (s j).1 then -1 else 0) := by
    have he1 : (v = e.succ) ↔ (v.1 = e.1 + 1) := Fin.ext_iff
    have he0 : (v = e.castSucc) ↔ (v.1 = e.1) := Fin.ext_iff
    have hs1 : (s j ≤ e.castSucc ∧ e.succ ≤ t j) ↔ ((s j).1 ≤ e.1 ∧ e.1 + 1 ≤ (t j).1) :=
      and_congr Fin.le_def Fin.le_def
    have hs2 : (t j ≤ e.castSucc ∧ e.succ ≤ s j) ↔ ((t j).1 ≤ e.1 ∧ e.1 + 1 ≤ (s j).1) :=
      and_congr Fin.le_def Fin.le_def
    simp only [he1, he0, hs1, hs2]
    cases hσe : σ e with
    | zero => exact False.elim (hσ e hσe)
    | pos => simp
    | neg => simp
  simp_rw [hterm]
  have hico (a b : ℕ) (hab : a ≤ b) (hb : b ≤ m) :
      (∑ e : Fin m, ((if v.1 = e.1 + 1 then (1 : ℤ) else 0) - (if v.1 = e.1 then 1 else 0)) *
        (if a ≤ e.1 ∧ e.1 + 1 ≤ b then 1 else 0)) =
      (if v.1 = b then 1 else 0) - (if v.1 = a then 1 else 0) := by
    induction b, hab using Nat.le_induction with
    | base =>
      simp only [sub_self]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hnot : ¬ (a ≤ e.1 ∧ e.1 + 1 ≤ a) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), mul_zero]
    | succ b hab ih =>
      let eb : Fin m := ⟨b, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ eb)]
      have heb_cond : a ≤ eb.1 ∧ eb.1 + 1 ≤ b + 1 := ⟨hab, le_rfl⟩
      have heb_term :
          ((if v.1 = eb.1 + 1 then (1 : ℤ) else 0) - (if v.1 = eb.1 then 1 else 0)) *
            (if a ≤ eb.1 ∧ eb.1 + 1 ≤ b + 1 then 1 else 0) =
          (if v.1 = b + 1 then 1 else 0) - (if v.1 = b then 1 else 0) := by
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h heb_cond)), mul_one]
      have herase :
          (∑ e ∈ Finset.univ.erase eb,
            ((if v.1 = e.1 + 1 then (1 : ℤ) else 0) - (if v.1 = e.1 then 1 else 0)) *
              (if a ≤ e.1 ∧ e.1 + 1 ≤ b + 1 then 1 else 0)) =
          ∑ e : Fin m,
            ((if v.1 = e.1 + 1 then (1 : ℤ) else 0) - (if v.1 = e.1 then 1 else 0)) *
              (if a ≤ e.1 ∧ e.1 + 1 ≤ b then 1 else 0) := by
        have heq_sub :
            (∑ e ∈ Finset.univ.erase eb,
              ((if v.1 = e.1 + 1 then (1 : ℤ) else 0) - (if v.1 = e.1 then 1 else 0)) *
                (if a ≤ e.1 ∧ e.1 + 1 ≤ b + 1 then 1 else 0)) =
            ∑ e ∈ Finset.univ.erase eb,
              ((if v.1 = e.1 + 1 then (1 : ℤ) else 0) - (if v.1 = e.1 then 1 else 0)) *
                (if a ≤ e.1 ∧ e.1 + 1 ≤ b then 1 else 0) := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have hne : e.1 ≠ b := fun h ↦ (Finset.mem_erase.mp he).1 (Fin.ext h)
          have hiff : (a ≤ e.1 ∧ e.1 + 1 ≤ b + 1) ↔ (a ≤ e.1 ∧ e.1 + 1 ≤ b) := by omega
          simp only [hiff]
        rw [heq_sub, ← Finset.add_sum_erase _ _ (Finset.mem_univ eb)]
        have hnot_b : ¬ (a ≤ eb.1 ∧ eb.1 + 1 ≤ b) := by dsimp [eb]; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot_b h)), mul_zero, zero_add]
      rw [heb_term, herase, ih (Nat.le_of_succ_le hb)]
      ring
  have hsingle (w : Fin (m + 1)) :
      (Pi.single (M := fun _ ↦ ℤ) w 1 v) = if v.1 = w.1 then 1 else 0 := by
    by_cases hvw : v = w
    · subst hvw; simp
    · have hne : v.1 ≠ w.1 := fun h ↦ hvw (Fin.ext h)
      rw [Pi.single_eq_of_ne hvw, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
  rw [hsingle (t j), hsingle (s j)]
  rcases le_or_gt (s j).1 (t j).1 with hst | hts
  · have hno : ∀ e : Fin m, ¬ ((t j).1 ≤ e.1 ∧ e.1 + 1 ≤ (s j).1) := fun e ↦ by omega
    simp only [hno, ↓reduceIte]
    exact hico (s j).1 (t j).1 hst (Nat.le_of_lt_succ (t j).2)
  · have hno : ∀ e : Fin m, ¬ ((s j).1 ≤ e.1 ∧ e.1 + 1 ≤ (t j).1) := fun e ↦ by omega
    simp only [hno, ↓reduceIte]
    have hneg_term :
        (∑ e : Fin m, ((if v.1 = e.1 + 1 then (1 : ℤ) else 0) - (if v.1 = e.1 then 1 else 0)) *
          (if (t j).1 ≤ e.1 ∧ e.1 + 1 ≤ (s j).1 then -1 else 0)) =
        -(∑ e : Fin m, ((if v.1 = e.1 + 1 then (1 : ℤ) else 0) - (if v.1 = e.1 then 1 else 0)) *
          (if (t j).1 ≤ e.1 ∧ e.1 + 1 ≤ (s j).1 then 1 else 0)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> ring
    rw [hneg_term, hico (t j).1 (s j).1 (Nat.le_of_lt hts) (Nat.le_of_lt_succ (s j).2)]
    ring

private lemma pathLowerIncMatrix_mul_eq {m r : ℕ} {σ : Fin m → SignType}
    (hσ : ∀ e, σ e ≠ 0) (s t : Fin r → Fin (m + 1)) {A : Matrix (Fin m) (Fin r) ℤ}
    (hA : ∀ e j, A e j = pathNetworkEntry σ (s j) (t j) e) :
    pathLowerIncMatrix σ * A = endpointLowerDiffMatrix s t := by
  ext i j
  exact congrFun (congrFun (pathFullIncMatrix_mul_pathNetwork hσ s t hA) i.succ) j

private lemma pathLowerIncMatrix_blockTriangular {m : ℕ} (σ : Fin m → SignType) :
    (pathLowerIncMatrix σ).BlockTriangular id := by
  intro i j hij
  have hlt : j.1 < i.1 := hij
  simp only [pathLowerIncMatrix, pathFullIncMatrix, Matrix.submatrix_apply, Matrix.of_apply, id_eq]
  have h1 : i.succ ≠ j.succ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  have h2 : i.succ ≠ j.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h)), sub_self, mul_zero]

private lemma pathLowerIncMatrix_diag {m : ℕ} (σ : Fin m → SignType) (i : Fin m) :
    pathLowerIncMatrix σ i i = (σ i : ℤ) := by
  simp only [pathLowerIncMatrix, pathFullIncMatrix, Matrix.submatrix_apply, Matrix.of_apply,
    id_eq, ↓reduceIte]
  have hne : i.succ ≠ i.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), sub_zero, mul_one]

private lemma det_pathLowerIncMatrix_mem_range {m : ℕ} (σ : Fin m → SignType) :
    (pathLowerIncMatrix σ).det ∈ Set.range SignType.cast := by
  rw [Matrix.det_of_isUpperTriangular (pathLowerIncMatrix_blockTriangular σ)]
  change _ ∈ MonoidHom.mrange SignType.castHom.toMonoidHom
  refine prod_mem fun i _ ↦ ?_
  rw [pathLowerIncMatrix_diag]
  exact ⟨σ i, rfl⟩

private lemma det_pathLowerIncMatrix_sq {m : ℕ} (σ : Fin m → SignType) (hσ : ∀ e, σ e ≠ 0) :
    (pathLowerIncMatrix σ).det * (pathLowerIncMatrix σ).det = 1 := by
  obtain ⟨s, hs⟩ := det_pathLowerIncMatrix_mem_range σ
  rw [← hs]
  refine signType_sq_eq_one fun hs0 ↦ ?_
  subst hs0
  simp only [SignType.coe_zero] at hs
  rw [Matrix.det_of_isUpperTriangular (pathLowerIncMatrix_blockTriangular σ)] at hs
  have hne0 : (∏ i : Fin m, pathLowerIncMatrix σ i i) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    rw [pathLowerIncMatrix_diag]
    cases hσi : σ i with
    | zero => exact False.elim (hσ i hσi)
    | neg => simp
    | pos => simp
  exact hne0 hs.symm

private lemma path_entry_eq_one_imp {m : ℕ} {i e : Fin m}
    (h : (if i.succ = e.succ then (1 : ℤ) else 0) - (if i.succ = e.castSucc then 1 else 0) = 1) :
    i = e := by
  by_cases hA : i.succ = e.succ
  · exact Fin.succ_injective _ hA
  · by_cases hB : i.succ = e.castSucc
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hA h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hB))] at h
      norm_num at h
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hA h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hB h))] at h
      norm_num at h

private lemma path_entry_eq_neg_one_imp {m : ℕ} {i e : Fin m}
    (h : (if i.succ = e.succ then (1 : ℤ) else 0) - (if i.succ = e.castSucc then 1 else 0) = -1) :
    i.1 + 1 = e.1 := by
  by_cases hB : i.succ = e.castSucc
  · have hv := congrArg Fin.val hB
    simpa using hv
  · by_cases hA : i.succ = e.succ
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hA)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hB h))] at h
      norm_num at h
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hA h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hB h))] at h
      norm_num at h

private lemma isTotallyUnimodular_fromCols_pathLower_endpointLower {m r : ℕ}
    (σ : Fin m → SignType) (s t : Fin r → Fin (m + 1)) :
    (Matrix.fromCols (pathLowerIncMatrix σ) (endpointLowerDiffMatrix s t)).IsTotallyUnimodular := by
  refine Matrix.isTotallyUnimodular_of_col_signed (fun i c ↦ ?_) (fun c i₁ i₂ h1 h2 ↦ ?_)
    (fun c i₁ i₂ h1 h2 ↦ ?_)
  · cases c with
    | inl e =>
      simp only [Matrix.fromCols_apply_inl, pathLowerIncMatrix, pathFullIncMatrix,
        Matrix.submatrix_apply, Matrix.of_apply, id_eq]
      by_cases h1 : i.succ = e.succ
      · have h2 : i.succ ≠ e.castSucc := fun h ↦ by
          have := congrArg Fin.val (h1.symm.trans h); simp at this
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h)), sub_zero, mul_one]
        exact signType_cast_mem_range (σ e)
      · by_cases h2 : i.succ = e.castSucc
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h h2)), zero_sub, mul_neg_one]
          exact neg_signType_cast_mem_range (σ e)
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h)), sub_self, mul_zero]
          exact ⟨0, rfl⟩
    | inr j =>
      simp only [Matrix.fromCols_apply_inr, endpointLowerDiffMatrix, endpointDiffMatrix,
        Matrix.submatrix_apply, Matrix.of_apply, id_eq]
      by_cases ht : i.succ = t j
      · by_cases hs : i.succ = s j
        · have hts : t j = s j := ht.symm.trans hs
          rw [ht, hts, Pi.single_eq_same, sub_self]
          exact ⟨0, rfl⟩
        · have hts : t j ≠ s j := fun h ↦ hs (ht.trans h)
          rw [ht, Pi.single_eq_same, Pi.single_eq_of_ne hts, sub_zero]
          exact ⟨1, rfl⟩
      · by_cases hs : i.succ = s j
        · rw [Pi.single_eq_of_ne ht, hs, Pi.single_eq_same, zero_sub]
          exact ⟨-1, rfl⟩
        · rw [Pi.single_eq_of_ne ht, Pi.single_eq_of_ne hs, sub_self]
          exact ⟨0, rfl⟩
  · cases c with
    | inl e =>
      simp only [Matrix.fromCols_apply_inl, pathLowerIncMatrix, pathFullIncMatrix,
        Matrix.submatrix_apply, Matrix.of_apply, id_eq] at h1 h2
      cases hσe : σ e with
      | zero => rw [hσe] at h1; simp at h1
      | pos =>
        rw [hσe] at h1 h2
        change 1 * _ = 1 at h1 h2
        rw [one_mul] at h1 h2
        exact (path_entry_eq_one_imp h1).trans (path_entry_eq_one_imp h2).symm
      | neg =>
        rw [hσe] at h1 h2
        change (-1) * _ = 1 at h1 h2
        rw [neg_one_mul, neg_eq_iff_eq_neg] at h1 h2
        have hv1 := path_entry_eq_neg_one_imp h1
        have hv2 := path_entry_eq_neg_one_imp h2
        exact Fin.ext (by omega)
    | inr j =>
      simp only [Matrix.fromCols_apply_inr, endpointLowerDiffMatrix, endpointDiffMatrix,
        Matrix.submatrix_apply, Matrix.of_apply, id_eq] at h1 h2
      have ht (i : Fin m)
          (hi : (Pi.single (M := fun _ ↦ ℤ) (t j) 1 i.succ) -
            (Pi.single (M := fun _ ↦ ℤ) (s j) 1 i.succ) = 1) :
          i.succ = t j := by
        by_contra hne
        rw [Pi.single_eq_of_ne hne, zero_sub] at hi
        by_cases hs : i.succ = s j
        · rw [hs, Pi.single_eq_same] at hi; norm_num at hi
        · rw [Pi.single_eq_of_ne hs] at hi; norm_num at hi
      exact Fin.succ_injective _ ((ht i₁ h1).trans (ht i₂ h2).symm)
  · cases c with
    | inl e =>
      simp only [Matrix.fromCols_apply_inl, pathLowerIncMatrix, pathFullIncMatrix,
        Matrix.submatrix_apply, Matrix.of_apply, id_eq] at h1 h2
      cases hσe : σ e with
      | zero => rw [hσe] at h1; simp at h1
      | neg =>
        rw [hσe] at h1 h2
        change (-1) * _ = -1 at h1 h2
        rw [neg_one_mul, neg_eq_iff_eq_neg, neg_neg] at h1 h2
        exact (path_entry_eq_one_imp h1).trans (path_entry_eq_one_imp h2).symm
      | pos =>
        rw [hσe] at h1 h2
        change 1 * _ = -1 at h1 h2
        rw [one_mul] at h1 h2
        have hv1 := path_entry_eq_neg_one_imp h1
        have hv2 := path_entry_eq_neg_one_imp h2
        exact Fin.ext (by omega)
    | inr j =>
      simp only [Matrix.fromCols_apply_inr, endpointLowerDiffMatrix, endpointDiffMatrix,
        Matrix.submatrix_apply, Matrix.of_apply, id_eq] at h1 h2
      have hs (i : Fin m)
          (hi : (Pi.single (M := fun _ ↦ ℤ) (t j) 1 i.succ) -
            (Pi.single (M := fun _ ↦ ℤ) (s j) 1 i.succ) = -1) :
          i.succ = s j := by
        by_contra hne
        rw [Pi.single_eq_of_ne hne, sub_zero] at hi
        by_cases ht : i.succ = t j
        · rw [ht, Pi.single_eq_same] at hi; norm_num at hi
        · rw [Pi.single_eq_of_ne ht] at hi; norm_num at hi
      exact Fin.succ_injective _ ((hs i₁ h1).trans (hs i₂ h2).symm)

/-- **Total unimodularity of directed-path network matrices** (,
lines 939–941): every integer matrix whose columns are signed incidence vectors of directed paths on
an oriented path graph is totally unimodular. -/
theorem IsPathNetworkMatrix.isTotallyUnimodular {m r : ℕ} {A : Matrix (Fin m) (Fin r) ℤ}
    (hA : IsPathNetworkMatrix A) :
    A.IsTotallyUnimodular := by
  classical
  obtain ⟨σ, s, t, hσ, hA_eq⟩ := hA
  let M₀ : Matrix (Fin m) (Fin m) ℤ := pathLowerIncMatrix σ
  let N₀ : Matrix (Fin m) (Fin r) ℤ := endpointLowerDiffMatrix s t
  let C : Matrix (Fin m) (Fin m ⊕ Fin r) ℤ := Matrix.fromCols M₀ N₀
  have hC_tu : C.IsTotallyUnimodular :=
    isTotallyUnimodular_fromCols_pathLower_endpointLower σ s t
  have hMA : M₀ * A = N₀ := pathLowerIncMatrix_mul_eq hσ s t hA_eq
  have hMC : M₀ * Matrix.fromCols (1 : Matrix (Fin m) (Fin m) ℤ) A = C := by
    ext i c
    cases c with
    | inl e =>
      simp only [Matrix.mul_apply, Matrix.fromCols_apply_inl, C, Matrix.one_apply]
      rw [Finset.sum_eq_single e]
      · simp
      · intro x _ hxe; simp [hxe]
      · intro he; exact False.elim (he (Finset.mem_univ e))
    | inr j =>
      exact congrFun (congrFun hMA i) j
  intro k f g hf hg
  have hkm : k ≤ m := by
    simpa using Fintype.card_le_of_injective f hf
  let S : Finset (Fin m) := Finset.univ.image f
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hSccard : (Finset.univ \ S).card = m - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
  let rem : Fin (m - k) ↪ Fin m :=
    ((Finset.univ \ S).orderIsoOfFin hSccard).toOrderEmbedding.toEmbedding.trans
      (Function.Embedding.subtype _)
  have hrem_notMem (q : Fin (m - k)) : rem q ∉ S := by
    have hm := ((Finset.univ \ S).orderIsoOfFin hSccard q).2
    exact (Finset.mem_sdiff.mp hm).2
  let eFun : Fin k ⊕ Fin (m - k) → Fin m := Sum.elim f rem
  have he_inj : Function.Injective eFun := by
    intro a b hab
    cases a with
    | inl p =>
      cases b with
      | inl p' => exact congrArg Sum.inl (hf hab)
      | inr q =>
        exfalso
        apply hrem_notMem q
        dsimp [eFun] at hab
        rw [← hab]
        exact Finset.mem_image_of_mem f (Finset.mem_univ p)
    | inr q =>
      cases b with
      | inl p =>
        exfalso
        apply hrem_notMem q
        dsimp [eFun] at hab
        rw [hab]
        exact Finset.mem_image_of_mem f (Finset.mem_univ p)
      | inr q' => exact congrArg Sum.inr (rem.injective hab)
  have he_bij : Function.Bijective eFun := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨he_inj, ?_⟩
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  let e : Fin k ⊕ Fin (m - k) ≃ Fin m := Equiv.ofBijective eFun he_bij
  let g' : Fin k ⊕ Fin (m - k) → Fin m ⊕ Fin r :=
    Sum.elim (Sum.inr ∘ g) (Sum.inl ∘ rem)
  have hblock :
      (Matrix.fromCols (1 : Matrix (Fin m) (Fin m) ℤ) A).submatrix e g' =
        Matrix.fromBlocks (A.submatrix f g) 0
          (Matrix.of fun q p ↦ A (rem q) (g p))
          (1 : Matrix (Fin (m - k)) (Fin (m - k)) ℤ) := by
    ext a b
    cases a with
    | inl p =>
      cases b with
      | inl p' => rfl
      | inr q' =>
        simp only [Matrix.submatrix_apply, Matrix.fromCols_apply_inl, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, Matrix.one_apply, e, Equiv.ofBijective_apply, eFun, Sum.elim_inl,
          g', Sum.elim_inr, Function.comp_apply, ite_eq_right_iff]
        intro heq
        exfalso
        apply hrem_notMem q'
        rw [← heq]
        exact Finset.mem_image_of_mem f (Finset.mem_univ p)
    | inr q =>
      cases b with
      | inl p' =>
        simp only [Matrix.submatrix_apply, Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₂₁,
          Matrix.of_apply, e, Equiv.ofBijective_apply, eFun, Sum.elim_inr, g', Sum.elim_inl,
          Function.comp_apply]
      | inr q' =>
        simp only [Matrix.submatrix_apply, Matrix.fromCols_apply_inl, Matrix.fromBlocks_apply₂₂,
          Matrix.one_apply, e, Equiv.ofBijective_apply, eFun, Sum.elim_inr, g', Sum.elim_inr,
          Function.comp_apply, rem.injective.eq_iff]
  have hdet_block :
      ((Matrix.fromCols (1 : Matrix (Fin m) (Fin m) ℤ) A).submatrix e g').det =
        (A.submatrix f g).det := by
    rw [hblock, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  have hmul_sub :
      (M₀.submatrix e e) * ((Matrix.fromCols (1 : Matrix (Fin m) (Fin m) ℤ) A).submatrix e g') =
        C.submatrix e g' := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    rw [Equiv.sum_comp e (fun y ↦ M₀ (e a) y *
      (Matrix.fromCols (1 : Matrix (Fin m) (Fin m) ℤ) A) y (g' b))]
    exact congrFun (congrFun hMC (e a)) (g' b)
  have hdet_prod :
      M₀.det * (A.submatrix f g).det = (C.submatrix e g').det := by
    rw [← hdet_block, ← Matrix.det_submatrix_equiv_self e M₀, ← Matrix.det_mul, hmul_sub]
  obtain ⟨sC, hsC⟩ :=
    (Matrix.isTotallyUnimodular_iff_fintype C).mp hC_tu (Fin k ⊕ Fin (m - k)) e g'
  have hM0_sq := det_pathLowerIncMatrix_sq σ hσ
  have hsub_eq : (A.submatrix f g).det = M₀.det * (C.submatrix e g').det := by
    calc (A.submatrix f g).det
        = 1 * (A.submatrix f g).det := (one_mul _).symm
      _ = (M₀.det * M₀.det) * (A.submatrix f g).det := by rw [hM0_sq]
      _ = M₀.det * (M₀.det * (A.submatrix f g).det) := by ring
      _ = M₀.det * (C.submatrix e g').det := by rw [hdet_prod]
  obtain ⟨sM, hsM⟩ := det_pathLowerIncMatrix_mem_range σ
  rw [hsub_eq, ← hsM, ← hsC]
  exact ⟨sM * sC, by simp⟩

end PathNetworkMatrix

/-! ### 2. Constraint Matrix `B_n` and Coordinate Bounds -/

section ConstraintMatrix

/-- The `2n × (4n + 1)` constraint matrix `B_n` from  in `ℝ^{4n+1}`:
- rows `0 ≤ r < n` (`x_{i,1} + x_{i,2} + t ≤ 2`) have `+1` in columns `2r`, `2r + 1`, and `4n`;
- rows `n ≤ r < 2n` (`y_{i,1} + y_{i,2} - t ≤ 1`) have `+1` in columns `2r`, `2r + 1` and `-1` in
  column `4n`. -/
def constraintMatrixB (n : ℕ) : Matrix (Fin (2 * n)) (Fin (4 * n + 1)) ℤ :=
  Matrix.of fun r c ↦
    if c.1 = 2 * r.1 ∨ c.1 = 2 * r.1 + 1 then 1
    else if c.1 = 4 * n then (if r.1 < n then 1 else -1)
    else 0

/-- Definitional expansion of `constraintMatrixB`. -/
theorem constraintMatrixB_def (n : ℕ) :
    constraintMatrixB n = Matrix.of fun r c ↦
      if c.1 = 2 * r.1 ∨ c.1 = 2 * r.1 + 1 then 1
      else if c.1 = 4 * n then (if r.1 < n then 1 else -1)
      else 0 := rfl

/-- Entrywise evaluation of `constraintMatrixB`. -/
@[simp, grind =]
theorem constraintMatrixB_apply (n : ℕ) (r : Fin (2 * n)) (c : Fin (4 * n + 1)) :
    constraintMatrixB n r c =
      if c.1 = 2 * r.1 ∨ c.1 = 2 * r.1 + 1 then 1
      else if c.1 = 4 * n then (if r.1 < n then 1 else -1)
      else 0 := rfl

/-- `constraintMatrixB n` is a directed-path network matrix on a path of `2n` edges whose first `n`
edges are oriented forward (`+1`) and whose last `n` edges are oriented backward (`-1`). -/
theorem isPathNetworkMatrix_constraintMatrixB (n : ℕ) :
    IsPathNetworkMatrix (constraintMatrixB n) := by
  let σ : Fin (2 * n) → SignType := fun e ↦ if e.1 < n then 1 else -1
  let s : Fin (4 * n + 1) → Fin (2 * n + 1) := fun c ↦
    if hc : c.1 < 4 * n then
      if c.1 / 2 < n then ⟨c.1 / 2, by omega⟩ else ⟨c.1 / 2 + 1, by omega⟩
    else ⟨0, by omega⟩
  let t : Fin (4 * n + 1) → Fin (2 * n + 1) := fun c ↦
    if hc : c.1 < 4 * n then
      if c.1 / 2 < n then ⟨c.1 / 2 + 1, by omega⟩ else ⟨c.1 / 2, by omega⟩
    else ⟨2 * n, by omega⟩
  refine ⟨σ, s, t, fun e ↦ ?_, fun e c ↦ ?_⟩
  · dsimp [σ]; split_ifs <;> decide
  · simp only [constraintMatrixB_apply, pathNetworkEntry_def, Fin.le_def, Fin.val_castSucc,
      Fin.val_succ]
    by_cases hc : c.1 < 4 * n
    · by_cases hhalf : c.1 / 2 < n
      · have hsc : (s c).1 = c.1 / 2 := by dsimp [s]; simp [hc, hhalf]
        have htc : (t c).1 = c.1 / 2 + 1 := by dsimp [t]; simp [hc, hhalf]
        rw [hsc, htc]
        by_cases he : c.1 / 2 = e.1
        · have he_lt : e.1 < n := by omega
          have hpair : c.1 = 2 * e.1 ∨ c.1 = 2 * e.1 + 1 := by omega
          have hc1 : c.1 / 2 ≤ e.1 ∧ e.1 + 1 ≤ c.1 / 2 + 1 := ⟨by omega, by omega⟩
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpair)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hc1))]
          dsimp [σ]
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h he_lt))]
          simp
        · have hnotp : ¬ (c.1 = 2 * e.1 ∨ c.1 = 2 * e.1 + 1) := by omega
          have hnot4n : c.1 ≠ 4 * n := by omega
          have hnot1 : ¬ (c.1 / 2 ≤ e.1 ∧ e.1 + 1 ≤ c.1 / 2 + 1) := by omega
          have hnot2 : ¬ (c.1 / 2 + 1 ≤ e.1 ∧ e.1 + 1 ≤ c.1 / 2) := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnotp h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot4n h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot1 h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot2 h))]
      · have hsc : (s c).1 = c.1 / 2 + 1 := by dsimp [s]; simp [hc, hhalf]
        have htc : (t c).1 = c.1 / 2 := by dsimp [t]; simp [hc, hhalf]
        rw [hsc, htc]
        by_cases he : c.1 / 2 = e.1
        · have he_nlt : ¬ e.1 < n := by omega
          have hpair : c.1 = 2 * e.1 ∨ c.1 = 2 * e.1 + 1 := by omega
          have hnot1 : ¬ (c.1 / 2 + 1 ≤ e.1 ∧ e.1 + 1 ≤ c.1 / 2) := by omega
          have hc2 : c.1 / 2 ≤ e.1 ∧ e.1 + 1 ≤ c.1 / 2 + 1 := ⟨by omega, by omega⟩
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpair)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot1 h)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hc2))]
          dsimp [σ]
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (he_nlt h))]
          simp
        · have hnotp : ¬ (c.1 = 2 * e.1 ∨ c.1 = 2 * e.1 + 1) := by omega
          have hnot4n : c.1 ≠ 4 * n := by omega
          have hnot1 : ¬ (c.1 / 2 + 1 ≤ e.1 ∧ e.1 + 1 ≤ c.1 / 2) := by omega
          have hnot2 : ¬ (c.1 / 2 ≤ e.1 ∧ e.1 + 1 ≤ c.1 / 2 + 1) := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnotp h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot4n h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot1 h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot2 h))]
    · have hsc : (s c).1 = 0 := by dsimp [s]; simp [hc]
      have htc : (t c).1 = 2 * n := by dsimp [t]; simp [hc]
      rw [hsc, htc]
      have hc4n : c.1 = 4 * n := by have := c.2; omega
      have hnotp : ¬ (c.1 = 2 * e.1 ∨ c.1 = 2 * e.1 + 1) := by have := e.2; omega
      have hrange : 0 ≤ e.1 ∧ e.1 + 1 ≤ 2 * n := ⟨Nat.zero_le _, e.2⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnotp h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hc4n)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hrange))]
      dsimp [σ]
      by_cases he : e.1 < n <;> simp [he]

/-- `constraintMatrixB n` is totally unimodular for every `n : ℕ`. -/
theorem isTotallyUnimodular_constraintMatrixB (n : ℕ) :
    (constraintMatrixB n).IsTotallyUnimodular :=
  (isPathNetworkMatrix_constraintMatrixB n).isTotallyUnimodular

/-- The full `(2n + (4n + 1) + (4n + 1)) × (4n + 1)` constraint matrix stacking `B_n` with the
upper and lower coordinate box bounds `I_{4n+1}` and `-I_{4n+1}` (`10n + 2` rows in total). -/
def fullConstraintMatrix (n : ℕ) :
    Matrix (Fin (2 * n) ⊕ (Fin (4 * n + 1) ⊕ Fin (4 * n + 1))) (Fin (4 * n + 1)) ℤ :=
  Matrix.fromRows (constraintMatrixB n)
    (Matrix.fromRows (1 : Matrix (Fin (4 * n + 1)) (Fin (4 * n + 1)) ℤ)
      (-(1 : Matrix (Fin (4 * n + 1)) (Fin (4 * n + 1)) ℤ)))

/-- Definitional expansion of `fullConstraintMatrix`. -/
theorem fullConstraintMatrix_def (n : ℕ) :
    fullConstraintMatrix n =
      Matrix.fromRows (constraintMatrixB n)
        (Matrix.fromRows (1 : Matrix (Fin (4 * n + 1)) (Fin (4 * n + 1)) ℤ)
          (-(1 : Matrix (Fin (4 * n + 1)) (Fin (4 * n + 1)) ℤ))) := rfl

/-- Including the `8n + 2` coordinate bounds preserves total unimodularity: the full
`(10n + 2) × (4n + 1)` constraint matrix is totally unimodular. -/
theorem isTotallyUnimodular_fullConstraintMatrix (n : ℕ) :
    (fullConstraintMatrix n).IsTotallyUnimodular := by
  have htwo := (isTotallyUnimodular_constraintMatrixB n).fromRows_twoSided
  have heq : fullConstraintMatrix n =
      (((constraintMatrixB n).fromRows (-constraintMatrixB n)).fromRows
        (Matrix.fromRows (1 : Matrix (Fin (4 * n + 1)) (Fin (4 * n + 1)) ℤ)
          (-(1 : Matrix (Fin (4 * n + 1)) (Fin (4 * n + 1)) ℤ)))).submatrix
        (Sum.map Sum.inl id) id := by
    ext i j
    rcases i with i | (i | i) <;> rfl
  rw [heq]
  exact htwo.submatrix (Sum.map Sum.inl id) id

end ConstraintMatrix

/-! ### 3. Linear Inequality Polyhedron  and `0/1` Solutions -/

section TuPolyhedron

/-- The sparse linear inequality polyhedron from  in `ℝ^{4n+1}`:
points `z = (x, y, t) ∈ [0, 1]^{4n+1}` satisfying `x_{i,1} + x_{i,2} + t ≤ 2` and
`y_{i,1} + y_{i,2} - t ≤ 1` for every `i : Fin n`. -/
def tuPolyhedron (n : ℕ) : Set (Fin (4 * n + 1) → ℝ) :=
  {z | (∀ k, 0 ≤ z k ∧ z k ≤ 1) ∧
    (∀ i : Fin n,
      z ⟨2 * i.1, by omega⟩ + z ⟨2 * i.1 + 1, by omega⟩ + z (Fin.last (4 * n)) ≤ 2) ∧
    (∀ i : Fin n,
      z ⟨2 * n + 2 * i.1, by omega⟩ + z ⟨2 * n + 2 * i.1 + 1, by omega⟩ -
        z (Fin.last (4 * n)) ≤ 1)}

/-- Definitional expansion of `tuPolyhedron`. -/
theorem tuPolyhedron_def (n : ℕ) :
    tuPolyhedron n =
      {z | (∀ k, 0 ≤ z k ∧ z k ≤ 1) ∧
        (∀ i : Fin n,
          z ⟨2 * i.1, by omega⟩ + z ⟨2 * i.1 + 1, by omega⟩ + z (Fin.last (4 * n)) ≤ 2) ∧
        (∀ i : Fin n,
          z ⟨2 * n + 2 * i.1, by omega⟩ + z ⟨2 * n + 2 * i.1 + 1, by omega⟩ -
            z (Fin.last (4 * n)) ≤ 1)} := rfl

/-- Membership characterization for `tuPolyhedron`. -/
@[simp, grind =]
theorem mem_tuPolyhedron_iff {n : ℕ} {z : Fin (4 * n + 1) → ℝ} :
    z ∈ tuPolyhedron n ↔
      (∀ k, 0 ≤ z k ∧ z k ≤ 1) ∧
      (∀ i : Fin n,
        z ⟨2 * i.1, by omega⟩ + z ⟨2 * i.1 + 1, by omega⟩ + z (Fin.last (4 * n)) ≤ 2) ∧
      (∀ i : Fin n,
        z ⟨2 * n + 2 * i.1, by omega⟩ + z ⟨2 * n + 2 * i.1 + 1, by omega⟩ -
          z (Fin.last (4 * n)) ≤ 1) := Iff.rfl

/-- Row-wise evaluation of `constraintMatrixB n` on a vector `z : Fin (4 * n + 1) → ℝ`. -/
theorem constraintMatrixB_mulVec_apply (n : ℕ) (z : Fin (4 * n + 1) → ℝ) (r : Fin (2 * n)) :
    ((constraintMatrixB n).map (Int.cast : ℤ → ℝ) *ᵥ z) r =
      z ⟨2 * r.1, by omega⟩ + z ⟨2 * r.1 + 1, by omega⟩ +
        (if r.1 < n then z (Fin.last (4 * n)) else -z (Fin.last (4 * n))) := by
  let c₁ : Fin (4 * n + 1) := ⟨2 * r.1, by omega⟩
  let c₂ : Fin (4 * n + 1) := ⟨2 * r.1 + 1, by omega⟩
  let c₃ : Fin (4 * n + 1) := Fin.last (4 * n)
  have h12 : c₁ ≠ c₂ := fun h ↦ by have := congrArg Fin.val h; simp [c₁, c₂] at this
  have h13 : c₁ ≠ c₃ := fun h ↦ by have := congrArg Fin.val h; simp [c₁, c₃] at this; omega
  have h23 : c₂ ≠ c₃ := fun h ↦ by have := congrArg Fin.val h; simp [c₂, c₃] at this; omega
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ c₂⟩),
    ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ c₃⟩⟩),
    Finset.sum_eq_zero]
  · have hc₁ : constraintMatrixB n r c₁ = 1 := by simp [c₁]
    have hc₂ : constraintMatrixB n r c₂ = 1 := by simp [c₂]
    have hc₃ : constraintMatrixB n r c₃ = if r.1 < n then 1 else -1 := by
      have hnot : ¬ ((4 * n : ℕ) = 2 * r.1 ∨ (4 * n : ℕ) = 2 * r.1 + 1) := by omega
      simp [c₃, hnot]
    rw [hc₁, hc₂, hc₃]
    split_ifs <;> simp <;> ring
  · intro c hc
    rcases Finset.mem_erase.mp hc with ⟨hc3, hc'⟩
    rcases Finset.mem_erase.mp hc' with ⟨hc2, hc''⟩
    have hc1 := (Finset.mem_erase.mp hc'').1
    have hne1 : c.1 ≠ 2 * r.1 := fun h ↦ hc1 (Fin.ext h)
    have hne2 : c.1 ≠ 2 * r.1 + 1 := fun h ↦ hc2 (Fin.ext h)
    have hne3 : c.1 ≠ 4 * n := fun h ↦ hc3 (Fin.ext h)
    simp [hne1, hne2, hne3]

private lemma tuPolyhedron_eq_box_inter (n : ℕ) :
    tuPolyhedron n =
      {z : Fin (4 * n + 1) → ℝ |
        (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ z ∧
        z ≤ (fun _ ↦ ((1 : ℤ) : ℝ)) ∧
        (fun r : Fin (2 * n) ↦ (((if r.1 < n then (0 : ℤ) else -1) : ℤ) : ℝ)) ≤
          (constraintMatrixB n).map (Int.cast : ℤ → ℝ) *ᵥ z ∧
        (constraintMatrixB n).map (Int.cast : ℤ → ℝ) *ᵥ z ≤
          (fun r : Fin (2 * n) ↦ (((if r.1 < n then (2 : ℤ) else 1) : ℤ) : ℝ))} := by
  ext z
  rw [mem_tuPolyhedron_iff, Set.mem_ofPred_eq]
  simp only [Pi.le_def, Int.cast_zero, Int.cast_one, constraintMatrixB_mulVec_apply]
  constructor
  · rintro ⟨hbox, hx, hy⟩
    refine ⟨fun k ↦ (hbox k).1, fun k ↦ (hbox k).2, fun r ↦ ?_, fun r ↦ ?_⟩
    · by_cases hr : r.1 < n
      · simp only [hr, ↓reduceIte, Int.cast_zero]
        have h0 := (hbox ⟨2 * r.1, by omega⟩).1
        have h1 := (hbox ⟨2 * r.1 + 1, by omega⟩).1
        have ht := (hbox (Fin.last (4 * n))).1
        linarith
      · simp only [hr, ↓reduceIte, Int.cast_neg, Int.cast_one]
        have h0 := (hbox ⟨2 * r.1, by omega⟩).1
        have h1 := (hbox ⟨2 * r.1 + 1, by omega⟩).1
        have ht := (hbox (Fin.last (4 * n))).2
        linarith
    · by_cases hr : r.1 < n
      · simp only [hr, ↓reduceIte, Int.cast_ofNat]
        exact hx ⟨r.1, hr⟩
      · simp only [hr, ↓reduceIte, Int.cast_one]
        have h := hy ⟨r.1 - n, by omega⟩
        have heq1 : (⟨2 * n + 2 * (r.1 - n), by omega⟩ : Fin (4 * n + 1)) =
            ⟨2 * r.1, by omega⟩ := Fin.ext (by dsimp; omega)
        have heq2 : (⟨2 * n + 2 * (r.1 - n) + 1, by omega⟩ : Fin (4 * n + 1)) =
            ⟨2 * r.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq1, heq2] at h
        linarith
  · rintro ⟨h0, h1, -, hub⟩
    refine ⟨fun k ↦ ⟨h0 k, h1 k⟩, fun i ↦ ?_, fun i ↦ ?_⟩
    · have h := hub ⟨i.1, by omega⟩
      simpa [i.2] using h
    · have h := hub ⟨n + i.1, by omega⟩
      have hnlt : ¬ (n + i.1 < n) := by omega
      simp only [hnlt, ↓reduceIte, Int.cast_one] at h
      have heq1 : (⟨2 * (n + i.1), by omega⟩ : Fin (4 * n + 1)) =
          ⟨2 * n + 2 * i.1, by omega⟩ := Fin.ext (by dsimp; omega)
      have heq2 : (⟨2 * (n + i.1) + 1, by omega⟩ : Fin (4 * n + 1)) =
          ⟨2 * n + 2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq1, heq2] at h
      linarith

/-- **Integrality of `tuPolyhedron n`** (, line 941): since
`constraintMatrixB n` is totally unimodular, `tuPolyhedron n` coincides with its integer hull. -/
theorem tuPolyhedron_eq_integerHull (n : ℕ) :
    integerHull (tuPolyhedron n) = tuPolyhedron n := by
  rw [tuPolyhedron_eq_box_inter n]
  exact (isTotallyUnimodular_constraintMatrixB n).integerHull_box_inter_eq
    (fun _ ↦ 0) (fun _ ↦ 1)
    (fun r ↦ if r.1 < n then 0 else -1) (fun r ↦ if r.1 < n then 2 else 1)

/-- The `i`-th first-group `2`-coordinate block `(z_{2i}, z_{2i+1}) ∈ ℝ²` of
`z : Fin (4n + 1) → ℝ`. -/
def tuFirstBlock {n : ℕ} (z : Fin (4 * n + 1) → ℝ) (i : Fin n) : Fin 2 → ℝ :=
  fun j ↦ z ⟨2 * i.1 + j.1, by omega⟩

/-- The `i`-th second-group `2`-coordinate block `(z_{2n+2i}, z_{2n+2i+1}) ∈ ℝ²` of
`z : Fin (4n + 1) → ℝ`. -/
def tuSecondBlock {n : ℕ} (z : Fin (4 * n + 1) → ℝ) (i : Fin n) : Fin 2 → ℝ :=
  fun j ↦ z ⟨2 * n + 2 * i.1 + j.1, by omega⟩

@[simp]
theorem tuFirstBlock_zero {n : ℕ} (z : Fin (4 * n + 1) → ℝ) (i : Fin n) :
    tuFirstBlock z i 0 = z ⟨2 * i.1, by omega⟩ := rfl

@[simp]
theorem tuFirstBlock_one {n : ℕ} (z : Fin (4 * n + 1) → ℝ) (i : Fin n) :
    tuFirstBlock z i 1 = z ⟨2 * i.1 + 1, by omega⟩ := rfl

@[simp]
theorem tuSecondBlock_zero {n : ℕ} (z : Fin (4 * n + 1) → ℝ) (i : Fin n) :
    tuSecondBlock z i 0 = z ⟨2 * n + 2 * i.1, by omega⟩ := rfl

@[simp]
theorem tuSecondBlock_one {n : ℕ} (z : Fin (4 * n + 1) → ℝ) (i : Fin n) :
    tuSecondBlock z i 1 = z ⟨2 * n + 2 * i.1 + 1, by omega⟩ := rfl

/-- The Boolean vertex set `(C^n × D^n × {0}) ∪ (D^n × C^n × {1}) ⊆ ℝ^{4n+1}` arising as the
`0/1` solutions of . -/
def tuVertexSet (n : ℕ) : Set (Fin (4 * n + 1) → ℝ) :=
  {z | (z (Fin.last (4 * n)) = 0 ∧
        (∀ i : Fin n, tuFirstBlock z i ∈ squareVertsC) ∧
        (∀ i : Fin n, tuSecondBlock z i ∈ simplexVertsD)) ∨
       (z (Fin.last (4 * n)) = 1 ∧
        (∀ i : Fin n, tuFirstBlock z i ∈ simplexVertsD) ∧
        (∀ i : Fin n, tuSecondBlock z i ∈ squareVertsC))}

/-- Definitional expansion of `tuVertexSet`. -/
theorem tuVertexSet_def (n : ℕ) :
    tuVertexSet n =
      {z | (z (Fin.last (4 * n)) = 0 ∧
            (∀ i : Fin n, tuFirstBlock z i ∈ squareVertsC) ∧
            (∀ i : Fin n, tuSecondBlock z i ∈ simplexVertsD)) ∨
           (z (Fin.last (4 * n)) = 1 ∧
            (∀ i : Fin n, tuFirstBlock z i ∈ simplexVertsD) ∧
            (∀ i : Fin n, tuSecondBlock z i ∈ squareVertsC))} := rfl

/-- Membership characterization for `tuVertexSet`. -/
@[simp, grind =]
theorem mem_tuVertexSet_iff {n : ℕ} {z : Fin (4 * n + 1) → ℝ} :
    z ∈ tuVertexSet n ↔
      (z (Fin.last (4 * n)) = 0 ∧
       (∀ i : Fin n, tuFirstBlock z i ∈ squareVertsC) ∧
       (∀ i : Fin n, tuSecondBlock z i ∈ simplexVertsD)) ∨
      (z (Fin.last (4 * n)) = 1 ∧
       (∀ i : Fin n, tuFirstBlock z i ∈ simplexVertsD) ∧
       (∀ i : Fin n, tuSecondBlock z i ∈ squareVertsC)) := Iff.rfl

private lemma mem_squareVertsC_of_zero_one {u : Fin 2 → ℝ}
    (h0 : u 0 = 0 ∨ u 0 = 1) (h1 : u 1 = 0 ∨ u 1 = 1) :
    u ∈ squareVertsC := by
  rw [squareVertsC_eq_booleanCube, mem_booleanCube_iff]
  intro j
  fin_cases j <;> assumption

private lemma mem_simplexVertsD_of_zero_one_sum_le_one {u : Fin 2 → ℝ}
    (h0 : u 0 = 0 ∨ u 0 = 1) (h1 : u 1 = 0 ∨ u 1 = 1) (hsum : u 0 + u 1 ≤ 1) :
    u ∈ simplexVertsD := by
  have hC := mem_squareVertsC_of_zero_one h0 h1
  rcases mem_squareVertsC_iff.mp hC with h | h | h | h
  · simp [h]
  · simp [h]
  · simp [h]
  · exfalso; rw [h] at hsum; norm_num at hsum

private lemma squareVertsC_bounds {u : Fin 2 → ℝ} (hu : u ∈ squareVertsC) :
    (u 0 = 0 ∨ u 0 = 1) ∧ (u 1 = 0 ∨ u 1 = 1) ∧ u 0 + u 1 ≤ 2 := by
  rcases mem_squareVertsC_iff.mp hu with rfl | rfl | rfl | rfl <;> simp; norm_num

private lemma simplexVertsD_bounds {u : Fin 2 → ℝ} (hu : u ∈ simplexVertsD) :
    (u 0 = 0 ∨ u 0 = 1) ∧ (u 1 = 0 ∨ u 1 = 1) ∧ u 0 + u 1 ≤ 1 := by
  rcases mem_simplexVertsD_iff.mp hu with rfl | rfl | rfl <;> simp

/-- **Exact `0/1` solution characterization of `tuPolyhedron n`** (,
line 942): the integer points of `tuPolyhedron n` are precisely `tuVertexSet n`. -/
theorem tuPolyhedron_inter_intPoints_eq (n : ℕ) :
    tuPolyhedron n ∩ intPoints (Fin (4 * n + 1)) = tuVertexSet n := by
  ext z
  simp only [Set.mem_inter_iff, mem_tuPolyhedron_iff, mem_intPoints_iff, mem_tuVertexSet_iff]
  constructor
  · rintro ⟨⟨hbox, hx, hy⟩, hint⟩
    have h01 (k : Fin (4 * n + 1)) : z k = 0 ∨ z k = 1 := by
      obtain ⟨m, hm⟩ := hint k
      obtain ⟨hlo, hhi⟩ := hbox k
      rw [← hm] at hlo hhi ⊢
      have hm0 : (0 : ℤ) ≤ m := by exact_mod_cast hlo
      have hm1 : m ≤ 1 := by exact_mod_cast hhi
      have hm_cases : m = 0 ∨ m = 1 := by omega
      rcases hm_cases with rfl | rfl <;> simp
    rcases h01 (Fin.last (4 * n)) with ht0 | ht1
    · refine Or.inl ⟨ht0, fun i ↦ ?_, fun i ↦ ?_⟩
      · exact mem_squareVertsC_of_zero_one (h01 _) (h01 _)
      · have hyi := hy i
        rw [ht0, sub_zero] at hyi
        exact mem_simplexVertsD_of_zero_one_sum_le_one (h01 _) (h01 _) hyi
    · refine Or.inr ⟨ht1, fun i ↦ ?_, fun i ↦ ?_⟩
      · have hxi := hx i
        rw [ht1] at hxi
        exact mem_simplexVertsD_of_zero_one_sum_le_one (h01 _) (h01 _)
          (by dsimp [tuFirstBlock]; linarith)
      · exact mem_squareVertsC_of_zero_one (h01 _) (h01 _)
  · intro hv
    have hcoord01 (k : Fin (4 * n + 1)) : z k = 0 ∨ z k = 1 := by
      by_cases hk1 : k.1 < 2 * n
      · let i : Fin n := ⟨k.1 / 2, by omega⟩
        have hiC : tuFirstBlock z i ∈ squareVertsC := by
          rcases hv with ⟨-, hC, -⟩ | ⟨-, hD, -⟩
          · exact hC i
          · exact simplexVertsD_subset_squareVertsC (hD i)
        obtain ⟨hb0, hb1, -⟩ := squareVertsC_bounds hiC
        by_cases hpar : k.1 % 2 = 0
        · have heq : k = ⟨2 * i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
          rw [heq]; exact hb0
        · have heq : k = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
          rw [heq]; exact hb1
      · by_cases hk2 : k.1 < 4 * n
        · let i : Fin n := ⟨(k.1 - 2 * n) / 2, by omega⟩
          have hiC : tuSecondBlock z i ∈ squareVertsC := by
            rcases hv with ⟨-, -, hD⟩ | ⟨-, -, hC⟩
            · exact simplexVertsD_subset_squareVertsC (hD i)
            · exact hC i
          obtain ⟨hb0, hb1, -⟩ := squareVertsC_bounds hiC
          by_cases hpar : k.1 % 2 = 0
          · have heq : k = ⟨2 * n + 2 * i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
            rw [heq]; exact hb0
          · have heq : k = ⟨2 * n + 2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
            rw [heq]; exact hb1
        · have heq : k = Fin.last (4 * n) := Fin.ext (by simp; omega)
          rw [heq]
          rcases hv with ⟨ht0, -, -⟩ | ⟨ht1, -, -⟩
          · exact Or.inl ht0
          · exact Or.inr ht1
    refine ⟨⟨fun k ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩, fun k ↦ ?_⟩
    · rcases hcoord01 k with hk0 | hk1
      · simp [hk0]
      · simp [hk1]
    · rcases hv with ⟨ht0, hC, -⟩ | ⟨ht1, hD, -⟩
      · obtain ⟨-, -, hsum⟩ := squareVertsC_bounds (hC i)
        simp only [tuFirstBlock_zero, tuFirstBlock_one] at hsum
        linarith
      · obtain ⟨-, -, hsum⟩ := simplexVertsD_bounds (hD i)
        simp only [tuFirstBlock_zero, tuFirstBlock_one] at hsum
        linarith
    · rcases hv with ⟨ht0, -, hD⟩ | ⟨ht1, -, hC⟩
      · obtain ⟨-, -, hsum⟩ := simplexVertsD_bounds (hD i)
        simp only [tuSecondBlock_zero, tuSecondBlock_one] at hsum
        linarith
      · obtain ⟨-, -, hsum⟩ := squareVertsC_bounds (hC i)
        simp only [tuSecondBlock_zero, tuSecondBlock_one] at hsum
        linarith
    · rcases hcoord01 k with h0 | h1
      · exact ⟨0, by simp [h0]⟩
      · exact ⟨1, by simp [h1]⟩

/-- **Sparse linear inequality description**: `tuPolyhedron n` equals
the convex hull of the Boolean vertex set `tuVertexSet n`. -/
theorem tuPolyhedron_eq_convexHull_tuVertexSet (n : ℕ) :
    tuPolyhedron n = convexHull ℝ (tuVertexSet n) := by
  rw [← tuPolyhedron_eq_integerHull n, integerHull_def, tuPolyhedron_inter_intPoints_eq n]

/-- Every point of `tuVertexSet n` lies in the `(4n + 1)`-dimensional Boolean hypercube. -/
theorem tuVertexSet_subset_booleanCube (n : ℕ) :
    tuVertexSet n ⊆ booleanCube (Fin (4 * n + 1)) := by
  intro z hz
  have hmem : z ∈ tuPolyhedron n ∩ intPoints (Fin (4 * n + 1)) := by
    rw [tuPolyhedron_inter_intPoints_eq n]
    exact hz
  rw [mem_booleanCube_iff]
  intro k
  obtain ⟨m, hm⟩ := mem_intPoints_iff.mp hmem.2 k
  obtain ⟨hlo, hhi⟩ := (mem_tuPolyhedron_iff.mp hmem.1).1 k
  rw [← hm] at hlo hhi ⊢
  have hm0 : (0 : ℤ) ≤ m := by exact_mod_cast hlo
  have hm1 : m ≤ 1 := by exact_mod_cast hhi
  have hm_cases : m = 0 ∨ m = 1 := by omega
  rcases hm_cases with rfl | rfl <;> simp

/-- `tuVertexSet n` is nonempty for every `n : ℕ` (containing `0`). -/
theorem nonempty_tuVertexSet (n : ℕ) : (tuVertexSet n).Nonempty := by
  refine ⟨0, mem_tuVertexSet_iff.mpr (Or.inl ⟨rfl, fun _ ↦ ?_, fun _ ↦ ?_⟩)⟩
  · exact mem_squareVertsC_iff.mpr (Or.inl rfl)
  · exact mem_simplexVertsD_iff.mpr (Or.inl rfl)

/-- `tuPolyhedron n` is a `0/1`-polytope for every `n : ℕ`. -/
theorem isZeroOnePolytope_tuPolyhedron (n : ℕ) :
    IsZeroOnePolytope (tuPolyhedron n) :=
  ⟨tuVertexSet n, nonempty_tuVertexSet n, tuVertexSet_subset_booleanCube n,
    tuPolyhedron_eq_convexHull_tuVertexSet n⟩

/-- `tuPolyhedron n` is a convex polytope for every `n : ℕ`. -/
theorem isPolytope_tuPolyhedron (n : ℕ) :
    Convex.IsPolytope (tuPolyhedron n) :=
  (isZeroOnePolytope_tuPolyhedron n).isPolytope

/-- The vertex set of `tuPolyhedron n` is precisely `tuVertexSet n`. -/
@[simp]
theorem vertexSet_tuPolyhedron (n : ℕ) :
    vertexSet (tuPolyhedron n) = tuVertexSet n := by
  rw [tuPolyhedron_eq_convexHull_tuVertexSet n]
  exact vertexSet_convexHull_of_subset_booleanCube (nonempty_tuVertexSet n)
    (tuVertexSet_subset_booleanCube n)

end TuPolyhedron

/-! ### 4. Concrete `n = 1` Verification Witness -/

section Witness

/-- Concrete `n = 1` witness on `Fin 5 → ℝ`: `(constraintMatrixB 1).IsTotallyUnimodular`, the
point `(1, 1, 1, 0, 0)` belongs to `tuPolyhedron 1`, and `(1, 1, 0, 0, 1) ∉ tuPolyhedron 1`. -/
theorem witness_tuPolyhedron_one :
    (constraintMatrixB 1).IsTotallyUnimodular ∧
      (fun k : Fin 5 ↦ if k.1 ≤ 2 then (1 : ℝ) else 0) ∈ tuPolyhedron 1 ∧
      (fun k : Fin 5 ↦ if k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 4 then (1 : ℝ) else 0) ∉ tuPolyhedron 1 := by
  refine ⟨isTotallyUnimodular_constraintMatrixB 1, ?_, ?_⟩
  · rw [mem_tuPolyhedron_iff]
    refine ⟨fun k ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases k <;> norm_num
    · fin_cases i; norm_num [Fin.last]
    · fin_cases i; norm_num [Fin.last]
  · rw [mem_tuPolyhedron_iff]
    rintro ⟨-, hx, -⟩
    have h0 := hx 0
    norm_num [Fin.last] at h0

end Witness

end Papers.arxiv_2608_01870
