module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicolas Bonneel, David Coeurjolly, and Victor Ostromoukhov, "Perfectly equidistributed
Quasi-Monte Carlo sequences from Artin-Schreier polynomials", arXiv:2607.15141 (v1),
https://arxiv.org/abs/2607.15141v1. Original paper copyright (c) 2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.DigitalNet
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.DigitalSequence
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

/-!
# Compound Matrices and Niederreiter's `(0, m, s)`-Net and `(0, s)`-Sequence Criteria

This module bridges the canonical QMC carriers from
`PaperLib.NumericalAnalysis.QuasiMonteCarlo.DigitalNet` and
`PaperLib.NumericalAnalysis.QuasiMonteCarlo.DigitalSequence` (`QMC.IsTMSNet`, `QMC.IsTSSequence`,
`QMC.IsDigitalTSSequence`, `QMC.digitalNetPoint`, `QMC.digitalSeqPoint`, `QMC.subMatrix`) to the
row-stacking compound matrix $\mathcal{K}_{\mathbf{d}}$ used in Sections 2, 4, 5, and 6 of Bonneel,
Coeurjolly, and Ostromoukhov (arXiv:2607.15141v1).

## Main declarations

* `Papers.arxiv_2607_15141.le_of_sum_eq`: bound `d i ≤ m` when `∑ i, d i = m`.
* `Papers.arxiv_2607_15141.compoundRowEquiv`, `Papers.arxiv_2607_15141.compoundMatrix`: the
  $m \times m$ compound matrix $\mathcal{K}_{\mathbf{d}}$ stacking the first `d i` rows of `M i`.
* `Papers.arxiv_2607_15141.compoundMatrix_mulVec_eq_zero_iff`,
  `Papers.arxiv_2607_15141.compoundMatrix_det_ne_zero_iff_forall_mulVec_eq_zero`,
  `Papers.arxiv_2607_15141.compoundMatrix_det_ne_zero_iff_linearIndependent_rows`: kernel and
  row linear-independence characterizations of $\det(\mathcal{K}_{\mathbf{d}}) \ne 0$.
* `Papers.arxiv_2607_15141.isLinearIndepRows_iff_compoundMatrix_det_ne_zero`,
  `Papers.arxiv_2607_15141.isTMSNet_zero_digitalNetPoint_iff_compoundMatrix_det_ne_zero`,
  `Papers.arxiv_2607_15141.isDigitalTSSequence_zero_iff_compoundMatrix_det_ne_zero`:
  Niederreiter's compound-determinant criteria for canonical `QMC.IsTMSNet b 0 m s` and
  `QMC.IsDigitalTSSequence b 0 s`.
* `Papers.arxiv_2607_15141.compoundMatrix_mul_right`,
  `Papers.arxiv_2607_15141.compoundMatrix_det_ne_zero_iff_of_mul_right`,
  `Papers.arxiv_2607_15141.compoundMatrix_diagonal_mul`,
  `Papers.arxiv_2607_15141.compoundMatrix_det_ne_zero_iff_of_diagonal_mul_left`,
  `Papers.arxiv_2607_15141.compoundMatrix_det_ne_zero_iff_of_diagonal_conj`,
  `Papers.arxiv_2607_15141.compoundMatrix_det_ne_zero_iff_of_diagonal_mul_diagonal_inv`:
  invariance of compound matrix non-singularity under common right-multiplication and common
  diagonal conjugation.

## Source correspondence

* Section 1 (Introduction, lines 180–185) and Section 2 (Background — Digital nets, lines 244–247):
  canonical `QMC.IsTMSNet`, `QMC.IsTSSequence`, `QMC.IsDigitalTSSequence`, `compoundMatrix`,
  `isTMSNet_zero_digitalNetPoint_iff_compoundMatrix_det_ne_zero`,
  `isDigitalTSSequence_zero_iff_compoundMatrix_det_ne_zero`.
* Section 4 (Characteristic matrices, lines 380–383) and Section 5 (lines 435–436, 556–562):
  `compoundMatrix_mulVec_eq_zero_iff`, `compoundMatrix_det_ne_zero_iff_forall_mulVec_eq_zero`,
  `compoundMatrix_mul_right`, `compoundMatrix_det_ne_zero_iff_of_mul_right`.
* Section 6 (Proof of Proposition 3, lines 696–701):
  `compoundMatrix_det_ne_zero_iff_of_diagonal_conj`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2607_15141

/-! ### 1. Compound Matrix $\mathcal{K}_{\mathbf{d}}$ -/

/-- If `∑ i : Fin s, d i = m`, each summand satisfies `d i ≤ m`. -/
theorem le_of_sum_eq {s m : ℕ} {d : Fin s → ℕ} (hsum : ∑ i : Fin s, d i = m) (i : Fin s) :
    d i ≤ m :=
  hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Equivalence between the dependent sum of selected row indices `(i : Fin s, r : Fin (d i))`
and `Fin m` when `∑ i : Fin s, d i = m`. -/
noncomputable def compoundRowEquiv {s m : ℕ} (d : Fin s → ℕ) (hsum : ∑ i : Fin s, d i = m) :
    (Σ i : Fin s, Fin (d i)) ≃ Fin m :=
  Fintype.equivOfCardEq (by simp [hsum])

/-- The `m × m` compound matrix $\mathcal{K}_{\mathbf{d}}$ formed by stacking the first `d i`
rows of each matrix `M i` for `i : Fin s`, where `∑ i : Fin s, d i = m`. -/
noncomputable def compoundMatrix {R : Type*} {s m : ℕ} (d : Fin s → ℕ)
    (hsum : ∑ i : Fin s, d i = m) (M : Fin s → Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun k j ↦
    let p := (compoundRowEquiv d hsum).symm k
    M p.1 (Fin.castLE (le_of_sum_eq hsum p.1) p.2) j

theorem compoundMatrix_def {R : Type*} {s m : ℕ} (d : Fin s → ℕ)
    (hsum : ∑ i : Fin s, d i = m) (M : Fin s → Matrix (Fin m) (Fin m) R) :
    compoundMatrix d hsum M =
      Matrix.of fun k j ↦
        let p := (compoundRowEquiv d hsum).symm k
        M p.1 (Fin.castLE (le_of_sum_eq hsum p.1) p.2) j := by
  rfl

theorem compoundMatrix_apply {R : Type*} {s m : ℕ} (d : Fin s → ℕ)
    (hsum : ∑ i : Fin s, d i = m) (M : Fin s → Matrix (Fin m) (Fin m) R) (k j : Fin m) :
    compoundMatrix d hsum M k j =
      M ((compoundRowEquiv d hsum).symm k).1
        (Fin.castLE (le_of_sum_eq hsum ((compoundRowEquiv d hsum).symm k).1)
          ((compoundRowEquiv d hsum).symm k).2) j := by
  rfl

@[simp, grind =]
theorem compoundMatrix_compoundRowEquiv_apply {R : Type*} {s m : ℕ} (d : Fin s → ℕ)
    (hsum : ∑ i : Fin s, d i = m) (M : Fin s → Matrix (Fin m) (Fin m) R)
    (i : Fin s) (r : Fin (d i)) (j : Fin m) :
    compoundMatrix d hsum M (compoundRowEquiv d hsum ⟨i, r⟩) j =
      M i (Fin.castLE (le_of_sum_eq hsum i) r) j := by
  rw [compoundMatrix_apply, Equiv.symm_apply_apply]

@[simp, grind =]
theorem compoundMatrix_mulVec_compoundRowEquiv {R : Type*} [NonUnitalNonAssocSemiring R]
    {s m : ℕ} (d : Fin s → ℕ) (hsum : ∑ i : Fin s, d i = m)
    (M : Fin s → Matrix (Fin m) (Fin m) R) (v : Fin m → R)
    (i : Fin s) (r : Fin (d i)) :
    (compoundMatrix d hsum M).mulVec v (compoundRowEquiv d hsum ⟨i, r⟩) =
      (M i).mulVec v (Fin.castLE (le_of_sum_eq hsum i) r) := by
  simp only [Matrix.mulVec, dotProduct, compoundMatrix_compoundRowEquiv_apply]

/-- A vector `v : Fin m → R` is annihilated by the compound matrix `compoundMatrix d hsum M`
if and only if for every `i : Fin s` and `r : Fin m` with `r < d i`, the `r`-th entry of
`(M i).mulVec v` vanishes. -/
theorem compoundMatrix_mulVec_eq_zero_iff {R : Type*} [CommRing R] {s m : ℕ} (d : Fin s → ℕ)
    (hsum : ∑ i : Fin s, d i = m) (M : Fin s → Matrix (Fin m) (Fin m) R)
    (v : Fin m → R) :
    (compoundMatrix d hsum M).mulVec v = 0 ↔
      ∀ (i : Fin s) (r : Fin m), (r : ℕ) < d i → (M i).mulVec v r = 0 := by
  rw [funext_iff, ← (compoundRowEquiv d hsum).forall_congr_right, Sigma.forall]
  refine forall_congr' fun i ↦ ⟨fun h r hr ↦ ?_, fun h r ↦ ?_⟩
  · simpa using h ⟨r, hr⟩
  · simpa using h (Fin.castLE (le_of_sum_eq hsum i) r) r.isLt

/-- Over an integral domain (such as a field `K`), the compound matrix `compoundMatrix d hsum M`
has non-zero determinant if and only if no non-zero vector `v : Fin m → K` has the first `d i`
entries of `(M i).mulVec v` equal to zero for all `i : Fin s`. -/
theorem compoundMatrix_det_ne_zero_iff_forall_mulVec_eq_zero {K : Type*} [CommRing K] [IsDomain K]
    {s m : ℕ} (d : Fin s → ℕ) (hsum : ∑ i : Fin s, d i = m)
    (M : Fin s → Matrix (Fin m) (Fin m) K) :
    (compoundMatrix d hsum M).det ≠ 0 ↔
      ∀ v : Fin m → K,
        (∀ (i : Fin s) (r : Fin m), (r : ℕ) < d i → (M i).mulVec v r = 0) → v = 0 := by
  rw [← Matrix.separatingRight_iff_det_ne_zero, Matrix.separatingRight_iff_forall_mulVec_eq_zero]
  refine forall_congr' fun v ↦ ?_
  rw [compoundMatrix_mulVec_eq_zero_iff]

/-! ### 2. Bridge to Canonical `QMC` Nets and Digital `(0, s)`-Sequences -/

private lemma det_ne_zero_iff_linearIndependent_rows {K : Type*} [CommRing K] [IsDomain K]
    {m : ℕ} (A : Matrix (Fin m) (Fin m) K) :
    A.det ≠ 0 ↔ LinearIndependent K A.row := by
  rw [← Matrix.det_transpose, ← Matrix.separatingRight_iff_det_ne_zero,
    Matrix.separatingRight_iff_forall_mulVec_eq_zero, Fintype.linearIndependent_iff]
  refine forall_congr' fun c ↦ ?_
  have hmul : Aᵀ.mulVec c = ∑ k : Fin m, c k • A.row k := by
    ext j
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [hmul, funext_iff, funext_iff]
  simp only [Pi.zero_apply]

/-- Over an integral domain `K`, `compoundMatrix d hsum M` has non-zero determinant if and only if
the stacked family of the first `d i` rows of `M i` is `K`-linearly independent. -/
theorem compoundMatrix_det_ne_zero_iff_linearIndependent_rows {K : Type*} [CommRing K] [IsDomain K]
    {s m : ℕ} (d : Fin s → ℕ) (hsum : ∑ i : Fin s, d i = m)
    (M : Fin s → Matrix (Fin m) (Fin m) K) :
    (compoundMatrix d hsum M).det ≠ 0 ↔
      LinearIndependent K
        (fun p : (j : Fin s) × Fin (d j) ↦
          fun r : Fin m ↦ M p.1 ⟨p.2.1, Nat.lt_of_lt_of_le p.2.2 (le_of_sum_eq hsum p.1)⟩ r) := by
  rw [det_ne_zero_iff_linearIndependent_rows]
  let e := compoundRowEquiv d hsum
  have hcomp :
      (fun p : (j : Fin s) × Fin (d j) ↦
        fun r : Fin m ↦ M p.1 ⟨p.2.1, Nat.lt_of_lt_of_le p.2.2 (le_of_sum_eq hsum p.1)⟩ r) =
      (compoundMatrix d hsum M).row ∘ e := by
    funext ⟨i, u⟩ r
    exact (compoundMatrix_compoundRowEquiv_apply d hsum M i u r).symm
  rw [hcomp]
  exact (linearIndependent_equiv e).symm

/-- Over an integral domain `K`, `QMC.IsLinearIndepRows M m` holds if and only if every `m × m`
compound matrix `compoundMatrix d hsum M` (`∑ i, d i = m`) has non-zero determinant. -/
theorem isLinearIndepRows_iff_compoundMatrix_det_ne_zero {K : Type*} [CommRing K] [IsDomain K]
    {s m : ℕ} (M : Fin s → Matrix (Fin m) (Fin m) K) :
    QMC.IsLinearIndepRows M m ↔
      ∀ (d : Fin s → ℕ) (hsum : ∑ i : Fin s, d i = m), (compoundMatrix d hsum M).det ≠ 0 := by
  rw [QMC.isLinearIndepRows_iff]
  refine forall_congr' fun d ↦ forall_congr' fun hsum ↦ ?_
  rw [compoundMatrix_det_ne_zero_iff_linearIndependent_rows d hsum M]
  exact ⟨fun ⟨_, hli⟩ ↦ hli, fun hli ↦ ⟨le_of_sum_eq hsum, hli⟩⟩

/-- **Niederreiter's `(0, m, s)`-Net Determinant Criterion**: for prime base `b` and `1 ≤ s`,
the canonical digital net `QMC.digitalNetPoint b m s M` is a `(0, m, s)`-net in base `b` if and
only if every `m × m` compound matrix `compoundMatrix d hsum M` (`∑ i, d i = m`) has non-zero
determinant in `ZMod b`. -/
theorem isTMSNet_zero_digitalNetPoint_iff_compoundMatrix_det_ne_zero
    {b s m : ℕ} [Fact b.Prime] (hs : 1 ≤ s) (M : Fin s → Matrix (Fin m) (Fin m) (ZMod b)) :
    QMC.IsTMSNet b 0 m s (QMC.digitalNetPoint b m s M) ↔
      ∀ (d : Fin s → ℕ) (hsum : ∑ i : Fin s, d i = m), (compoundMatrix d hsum M).det ≠ 0 := by
  rw [QMC.isTMSNet_digitalNetPoint_iff hs (Nat.zero_le m) M, Nat.sub_zero,
    ← QMC.isLinearIndepRows_iff_le_linearIndepParam hs M m,
    isLinearIndepRows_iff_compoundMatrix_det_ne_zero]

/-- For `m = 0` and `1 ≤ s`, any digital net over `ZMod b` (with prime `b`) forms a
`(0, 0, s)`-net. -/
theorem isTMSNet_zero_digitalNetPoint_zero {b s : ℕ} [Fact b.Prime] (hs : 1 ≤ s)
    (M : Fin s → Matrix (Fin 0) (Fin 0) (ZMod b)) :
    QMC.IsTMSNet b 0 0 s (QMC.digitalNetPoint b 0 s M) := by
  rw [isTMSNet_zero_digitalNetPoint_iff_compoundMatrix_det_ne_zero hs M]
  intro d hsum
  simp

/-- **Niederreiter's Digital `(0, s)`-Sequence Determinant Criterion**: for prime base `b`, `1 ≤ s`,
and a non-degenerate infinite generating matrix family `C : Fin s → ℕ → ℕ → ZMod b`, `C` generates
a canonical digital `(0, s)`-sequence (`QMC.IsDigitalTSSequence b 0 s C`, so every `b ^ m`-block
for all `k : ℕ` and `m ≥ 0` is a `(0, m, s)`-net) if and only if for every `m ≥ 1` and every
row-count partition `∑ i, d i = m`, the compound matrix of leading `m × m` submatrices
`QMC.subMatrix (C i) m` has non-zero determinant. -/
theorem isDigitalTSSequence_zero_iff_compoundMatrix_det_ne_zero
    {b s : ℕ} [Fact b.Prime] (hs : 1 ≤ s) {C : Fin s → ℕ → ℕ → ZMod b}
    (hnd : QMC.IsDigitalSeqNonDegenerate b s C) :
    QMC.IsDigitalTSSequence b 0 s C ↔
      ∀ m : ℕ, 1 ≤ m →
        ∀ (d : Fin s → ℕ) (hsum : ∑ i : Fin s, d i = m),
          (compoundMatrix d hsum fun i ↦ QMC.subMatrix (C i) m).det ≠ 0 := by
  rw [QMC.isDigitalTSSequence_iff_forall_isTMSNet_subMatrix]
  simp only [hnd, hs, true_and, Nat.zero_le, forall_const,
    isTMSNet_zero_digitalNetPoint_iff_compoundMatrix_det_ne_zero hs]
  refine ⟨fun h m _ d hsum ↦ h m d hsum, fun h m d hsum ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact h m hm d hsum

/-! ### 3. Invariance Under Common Right-Multiplication and Diagonal Conjugation -/

/-- Right-multiplying every matrix in a family `M` by a common `m × m` matrix `U` right-multiplies
their compound matrix by `U`. -/
@[simp]
theorem compoundMatrix_mul_right {R : Type*} [Semiring R] {s m : ℕ} (d : Fin s → ℕ)
    (hsum : ∑ i : Fin s, d i = m) (M : Fin s → Matrix (Fin m) (Fin m) R)
    (U : Matrix (Fin m) (Fin m) R) :
    compoundMatrix d hsum (fun i ↦ M i * U) = compoundMatrix d hsum M * U := by
  ext k j
  simp [compoundMatrix, Matrix.mul_apply]

/-- Over an integral domain `K`, right-multiplying every matrix `M i` by a common matrix `U` with
`U.det ≠ 0` preserves non-vanishing of the compound determinant. -/
theorem compoundMatrix_det_ne_zero_iff_of_mul_right {K : Type*} [CommRing K] [IsDomain K]
    {s m : ℕ} (d : Fin s → ℕ) (hsum : ∑ i : Fin s, d i = m)
    (M : Fin s → Matrix (Fin m) (Fin m) K) {U : Matrix (Fin m) (Fin m) K}
    (hU : U.det ≠ 0) :
    (compoundMatrix d hsum (fun i ↦ M i * U)).det ≠ 0 ↔ (compoundMatrix d hsum M).det ≠ 0 := by
  rw [compoundMatrix_mul_right, Matrix.det_mul, mul_ne_zero_iff_right hU]

/-- Left-multiplying every matrix `P i` by a common diagonal matrix `Matrix.diagonal δ` left-scales
the compound matrix by the corresponding diagonal matrix of selected row scalars. -/
theorem compoundMatrix_diagonal_mul {R : Type*} [Semiring R] {s m : ℕ} (d : Fin s → ℕ)
    (hsum : ∑ i : Fin s, d i = m) (δ : Fin m → R) (P : Fin s → Matrix (Fin m) (Fin m) R) :
    compoundMatrix d hsum (fun i ↦ Matrix.diagonal δ * P i) =
      Matrix.diagonal (fun k ↦
        let p := (compoundRowEquiv d hsum).symm k
        δ (Fin.castLE (le_of_sum_eq hsum p.1) p.2)) * compoundMatrix d hsum P := by
  ext k j
  simp [compoundMatrix, Matrix.diagonal_mul]

/-- Left-multiplying every matrix `P i` by a common diagonal matrix `Matrix.diagonal δ` with
non-zero diagonal entries `∀ r, δ r ≠ 0` preserves non-vanishing of the compound determinant. -/
theorem compoundMatrix_det_ne_zero_iff_of_diagonal_mul_left {K : Type*} [CommRing K] [IsDomain K]
    {s m : ℕ} (d : Fin s → ℕ) (hsum : ∑ i : Fin s, d i = m)
    {δ : Fin m → K} (hδ : ∀ r : Fin m, δ r ≠ 0)
    (P : Fin s → Matrix (Fin m) (Fin m) K) :
    (compoundMatrix d hsum (fun i ↦ Matrix.diagonal δ * P i)).det ≠ 0 ↔
      (compoundMatrix d hsum P).det ≠ 0 := by
  rw [compoundMatrix_diagonal_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : (∏ k : Fin m,
      δ (Fin.castLE (le_of_sum_eq hsum ((compoundRowEquiv d hsum).symm k).1)
        ((compoundRowEquiv d hsum).symm k).2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hδ _
  exact mul_ne_zero_iff_left hprod

/-- Conjugating every matrix `P i` by a common invertible diagonal matrix `Δ = Matrix.diagonal δ`
(with `∀ r, δ r ≠ 0`) preserves non-vanishing of the compound determinant. -/
theorem compoundMatrix_det_ne_zero_iff_of_diagonal_conj {K : Type*} [Field K]
    {s m : ℕ} (d : Fin s → ℕ) (hsum : ∑ i : Fin s, d i = m)
    {δ : Fin m → K} (hδ : ∀ r : Fin m, δ r ≠ 0)
    (P : Fin s → Matrix (Fin m) (Fin m) K) :
    (compoundMatrix d hsum
        (fun i ↦ Matrix.diagonal δ * P i * (Matrix.diagonal δ)⁻¹)).det ≠ 0 ↔
      (compoundMatrix d hsum P).det ≠ 0 := by
  have hdet_diag : (Matrix.diagonal δ).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hδ r
  have hdet_inv : (Matrix.diagonal δ)⁻¹.det ≠ 0 :=
    (Matrix.isUnit_nonsing_inv_det_iff.mpr hdet_diag.isUnit).ne_zero
  rw [compoundMatrix_det_ne_zero_iff_of_mul_right d hsum _ hdet_inv,
    compoundMatrix_det_ne_zero_iff_of_diagonal_mul_left d hsum hδ P]

/-- Conjugating every matrix `P i` by `Matrix.diagonal δ` on the left and
`Matrix.diagonal (fun r ↦ (δ r)⁻¹)` on the right (with `∀ r, δ r ≠ 0`) preserves non-vanishing
of the compound determinant. -/
theorem compoundMatrix_det_ne_zero_iff_of_diagonal_mul_diagonal_inv {K : Type*} [Field K]
    {s m : ℕ} (d : Fin s → ℕ) (hsum : ∑ i : Fin s, d i = m)
    {δ : Fin m → K} (hδ : ∀ r : Fin m, δ r ≠ 0)
    (P : Fin s → Matrix (Fin m) (Fin m) K) :
    (compoundMatrix d hsum
        (fun i ↦ Matrix.diagonal δ * P i * Matrix.diagonal (fun r ↦ (δ r)⁻¹))).det ≠ 0 ↔
      (compoundMatrix d hsum P).det ≠ 0 := by
  have hdet_inv : (Matrix.diagonal fun r : Fin m ↦ (δ r)⁻¹).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ inv_ne_zero (hδ r)
  rw [compoundMatrix_det_ne_zero_iff_of_mul_right d hsum _ hdet_inv,
    compoundMatrix_det_ne_zero_iff_of_diagonal_mul_left d hsum hδ P]

end Papers.arxiv_2607_15141
