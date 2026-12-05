module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bui Phuoc Minh, Songpon Sriwongsa, "Quantum
   fractional revival on zero-divisor graphs over $\mathbb{Z}_n$", arXiv:2605.00518,
   https://arxiv.org/abs/2605.00518. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.QuantumStateTransfer
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition

import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import Mathlib.Analysis.Matrix.Normed

/-!
# Equitable Partitions, Coarsest Equitable Partitions, and Quantum Walk Quotients

This module formalizes the equitable-partition and Perron–Frobenius spectral tools used in
Bui Phuoc Minh and Songpon Sriwongsa's *"Quantum fractional revival on zero-divisor graphs over
$\mathbb{Z}_n$"* (`arXiv:2605.00518v1`):

1. **Partition characteristic and projection matrices**: `partitionCharMatrix`,
   `normPartitionCharMatrix`, `partitionProjMatrix`, orthonormality
   `(normPartitionCharMatrix π)ᵀ * normPartitionCharMatrix π = 1`, symmetry, idempotence, and
   singleton-cell characterization.
2. **Equitable partition characterization (`\label{equitable_char}`)**: 4-way equivalence between
   equitable quotient matrices, `G.adjMatrix ℝ`-invariance of the column space of
   `normPartitionCharMatrix π`, intertwining `A * Ŝ = Ŝ * C`, and commutation of `A` with
   `partitionProjMatrix π`, together with `C = Matrix.symmetrizedEquitableQuotient π Q` and
   `C i j = Real.sqrt (Q i j * Q j i)`.
3. **Coarsest equitable partitions & Godsil's PST criterion**: `IsEquitableEquiv`, `cepSetoid`,
   `vertexCep`, and `HasPerfectStateTransferAt.vertexCep_eq`.
4. **Quotient PST reduction (`\label{pst-quotient}`)**: equality of continuous-time quantum walk
   amplitudes and PST between singleton cells and the quotient matrix `Q` (and
   `Matrix.symmetrizedEquitableQuotient π Q`).
5. **Orthogonality to quotient-free eigenvectors (`\label{equitable_parallel}`)**: every
   eigenvector of `A` for an eigenvalue not in the quotient spectrum sums to `0` on every cell of
   `π`, and `G.spectralProj θ *ᵥ m = 0` for every fiber-constant vector `m`.
6. **Perron–Frobenius vertex eigenvalue support**: on any connected finite simple graph, the
   Perron root `hA.isSymm.maxEigenvalue` lies in `G.eigenvalueSupport u` for every vertex `u`.

## Main declarations

- `partitionCharMatrix`, `normPartitionCharMatrix`, `partitionProjMatrix`,
  `normPartitionCharMatrix_transpose_mul_self`, `partitionProjMatrix_isSymm`,
  `partitionProjMatrix_mul_self`, `singleton_iff_partitionProjMatrix_mulVec_single`.
- `equitable_char`, `adjMatrix_mul_normPartitionCharMatrix_of_isEquitablePartition`,
  `eq_symmetrizedEquitableQuotient_of_mul_normPartitionCharMatrix`,
  `symmetrizedEquitableQuotient_apply_eq_sqrt_mul`,
  `exists_partitionChar_mul_norm_transpose_counterexample`.
- `IsEquitableEquiv`, `cepSetoid`, `isEquitableEquiv_cepSetoid`, `cepSetoid_refines`,
  `le_cepSetoid`, `vertexCep`, `hasPerfectStateTransferAt_vertexCep_eq`,
  `hasPerfectStateTransfer_vertexCep_eq`.
- `quantumWalk_neg_apply_eq_exp_quotient`, `quantumWalk_apply_eq_exp_quotient`,
  `quantumWalk_neg_apply_eq_exp_symmetrizedEquitableQuotient`,
  `hasPerfectStateTransferAt_iff_exp_quotient_norm_eq_one`,
  `hasPerfectStateTransfer_iff_exp_quotient_norm_eq_one`.
- `equitable_parallel`, `spectralProj_mulVec_eq_zero_of_const_fibers`.
- `maxEigenvalue_mem_eigenvalueSupport_of_connected`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.00518v1`):
- Lines 230–236: `partitionCharMatrix`, `normPartitionCharMatrix`, `partitionProjMatrix`,
  `normPartitionCharMatrix_transpose_mul_self`, `partitionProjMatrix_isSymm`,
  `partitionProjMatrix_mul_self`, `singleton_iff_partitionProjMatrix_mulVec_single`.
- Lemma 2.1 (`\label{equitable_char}`, line 238) and lines 250–256: `equitable_char`,
  `eq_symmetrizedEquitableQuotient_of_mul_normPartitionCharMatrix`,
  `symmetrizedEquitableQuotient_apply_eq_sqrt_mul`.
- Lines 220–222, 502–511: `IsEquitableEquiv`, `cepSetoid`, `vertexCep`,
  `hasPerfectStateTransferAt_vertexCep_eq`, `hasPerfectStateTransfer_vertexCep_eq`.
- Theorem 4.5 (`\label{pst-quotient}`, line 560): `quantumWalk_neg_apply_eq_exp_quotient`,
  `quantumWalk_apply_eq_exp_quotient`, `hasPerfectStateTransferAt_iff_exp_quotient_norm_eq_one`,
  `hasPerfectStateTransfer_iff_exp_quotient_norm_eq_one`.
- Lemma 5.1 (`\label{equitable_parallel}`, line 687): `equitable_parallel`,
  `spectralProj_mulVec_eq_zero_of_const_fibers`.
- Line 1014: `maxEigenvalue_mem_eigenvalueSupport_of_connected`.
-/

@[expose] public section

open scoped Matrix Polynomial Topology

namespace Papers.arxiv_2605_00518

/-! ### 1. Partition Characteristic and Projection Matrices -/

section PartitionMatrices

private noncomputable def fiberSqrt {V k : Type*} [Fintype V] [DecidableEq k]
    (π : V → k) (j : k) : ℝ :=
  Real.sqrt ((Finset.univ.filter (fun w : V ↦ π w = j)).card : ℝ)

private lemma fiberCard_pos {V k : Type*} [Fintype V] [DecidableEq k] (π : V → k) (u : V) :
    0 < (Finset.univ.filter (fun w : V ↦ π w = π u)).card :=
  Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩

private lemma fiberSqrt_pos_of_mem {V k : Type*} [Fintype V] [DecidableEq k] (π : V → k) (u : V) :
    0 < fiberSqrt π (π u) :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (fiberCard_pos π u))

private lemma fiberSqrt_pos_of_surj {V k : Type*} [Fintype V] [DecidableEq k]
    {π : V → k} (hπ : Function.Surjective π) (j : k) :
    0 < fiberSqrt π j :=
  let ⟨u, hu⟩ := hπ j
  hu ▸ fiberSqrt_pos_of_mem π u

/-- The characteristic matrix `S` of a partition `π : V → k`, with `S_{u, j} = 1` if `π u = j`
and `0` otherwise. -/
def partitionCharMatrix {V k : Type*} [DecidableEq k] (π : V → k) : Matrix V k ℝ :=
  Matrix.of fun u j ↦ if π u = j then 1 else 0

/-- Definitional unfolding of `partitionCharMatrix`. -/
theorem partitionCharMatrix_def {V k : Type*} [DecidableEq k] (π : V → k) :
    partitionCharMatrix π = Matrix.of fun u j ↦ if π u = j then 1 else 0 := rfl

@[simp, grind =]
theorem partitionCharMatrix_apply {V k : Type*} [DecidableEq k] (π : V → k) (u : V) (j : k) :
    partitionCharMatrix π u j = if π u = j then 1 else 0 := rfl

/-- The normalized characteristic matrix `Ŝ` of a partition `π : V → k`, obtained by scaling
each column `j` by `|π⁻¹(j)|⁻¹/²`. -/
noncomputable def normPartitionCharMatrix {V k : Type*} [Fintype V] [DecidableEq k]
    (π : V → k) : Matrix V k ℝ :=
  Matrix.of fun u j ↦
    if π u = j then 1 / Real.sqrt ((Finset.univ.filter (fun w ↦ π w = j)).card : ℝ) else 0

/-- Definitional unfolding of `normPartitionCharMatrix`. -/
theorem normPartitionCharMatrix_def {V k : Type*} [Fintype V] [DecidableEq k] (π : V → k) :
    normPartitionCharMatrix π =
      Matrix.of fun u j ↦
        if π u = j then
          1 / Real.sqrt ((Finset.univ.filter (fun w ↦ π w = j)).card : ℝ)
        else 0 := rfl

@[simp, grind =]
theorem normPartitionCharMatrix_apply {V k : Type*} [Fintype V] [DecidableEq k]
    (π : V → k) (u : V) (j : k) :
    normPartitionCharMatrix π u j =
      if π u = j then
        (Real.sqrt ((Finset.univ.filter (fun w ↦ π w = j)).card : ℝ))⁻¹
      else 0 := by
  simp [normPartitionCharMatrix_def]

/-- The orthogonal projection matrix `Ŝ Ŝᵀ` onto the column space of a partition `π : V → k`. -/
noncomputable def partitionProjMatrix {V k : Type*} [Fintype V] [Fintype k] [DecidableEq k]
    (π : V → k) : Matrix V V ℝ :=
  normPartitionCharMatrix π * (normPartitionCharMatrix π)ᵀ

/-- Definitional unfolding of `partitionProjMatrix`. -/
theorem partitionProjMatrix_def {V k : Type*} [Fintype V] [Fintype k] [DecidableEq k]
    (π : V → k) :
    partitionProjMatrix π = normPartitionCharMatrix π * (normPartitionCharMatrix π)ᵀ := rfl

@[simp, grind =]
theorem partitionProjMatrix_apply {V k : Type*} [Fintype V] [Fintype k] [DecidableEq k]
    (π : V → k) (u v : V) :
    partitionProjMatrix π u v =
      if π u = π v then ((Finset.univ.filter (fun w ↦ π w = π u)).card : ℝ)⁻¹ else 0 := by
  rw [partitionProjMatrix_def, Matrix.mul_apply, Finset.sum_eq_single (π u)]
  · by_cases huv : π u = π v
    · simp only [huv, ↓reduceIte, Matrix.transpose_apply, normPartitionCharMatrix_apply,
        ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    · have hvu : π v ≠ π u := Ne.symm huv
      simp [huv, hvu]
  · intro j _ hju
    simp [Ne.symm hju]
  · intro hmem; exact absurd (Finset.mem_univ (π u)) hmem

/-- For any surjective partition `π : V → k`, the columns of `normPartitionCharMatrix π` are
orthonormal: `Ŝᵀ * Ŝ = 1`. -/
theorem normPartitionCharMatrix_transpose_mul_self {V k : Type*} [Fintype V] [DecidableEq k]
    {π : V → k} (hπ : Function.Surjective π) :
    (normPartitionCharMatrix π)ᵀ * normPartitionCharMatrix π = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    have hpos : 0 < (Finset.univ.filter (fun w : V ↦ π w = i)).card :=
      let ⟨u, hu⟩ := hπ i
      hu ▸ fiberCard_pos π u
    have hsum :
        ∑ u : V, (normPartitionCharMatrix π)ᵀ i u * normPartitionCharMatrix π u i =
          ∑ u ∈ Finset.univ.filter (fun w : V ↦ π w = i),
            ((Finset.univ.filter (fun w : V ↦ π w = i)).card : ℝ)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : π u = i
      · simp [hu, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      · simp [hu]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne'),
      Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hij]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hu : π u = i
    · simp [hu, hij]
    · simp [hu]

/-- `partitionProjMatrix π` is symmetric. -/
theorem partitionProjMatrix_isSymm {V k : Type*} [Fintype V] [Fintype k] [DecidableEq k]
    (π : V → k) : (partitionProjMatrix π).IsSymm := by
  ext u v
  rw [Matrix.transpose_apply, partitionProjMatrix_apply, partitionProjMatrix_apply]
  by_cases huv : π u = π v
  · simp [huv]
  · simp [huv, Ne.symm huv]

/-- The transpose of `partitionProjMatrix π` equals `partitionProjMatrix π`. -/
@[simp, grind =]
theorem partitionProjMatrix_transpose {V k : Type*} [Fintype V] [Fintype k] [DecidableEq k]
    (π : V → k) : (partitionProjMatrix π)ᵀ = partitionProjMatrix π :=
  partitionProjMatrix_isSymm π

/-- `partitionProjMatrix π` is idempotent: `(Ŝ Ŝᵀ) * (Ŝ Ŝᵀ) = Ŝ Ŝᵀ`. -/
@[simp, grind =]
theorem partitionProjMatrix_mul_self {V k : Type*} [Fintype V] [Fintype k] [DecidableEq k]
    (π : V → k) : partitionProjMatrix π * partitionProjMatrix π = partitionProjMatrix π := by
  ext u v
  rw [Matrix.mul_apply, partitionProjMatrix_apply]
  by_cases huv : π u = π v
  · simp only [huv, ↓reduceIte]
    have hpos : (Finset.univ.filter (fun w : V ↦ π w = π u)).card ≠ 0 :=
      (fiberCard_pos π u).ne'
    have hsum :
        ∑ w : V, partitionProjMatrix π u w * partitionProjMatrix π w v =
          ∑ w ∈ Finset.univ.filter (fun w : V ↦ π w = π u),
            ((Finset.univ.filter (fun w : V ↦ π w = π u)).card : ℝ)⁻¹ *
              ((Finset.univ.filter (fun w : V ↦ π w = π u)).card : ℝ)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : π u = π w
      · simp [partitionProjMatrix_apply, hw, hw.symm.trans huv]
      · simp [hw, Ne.symm hw]
    rw [hsum, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hpos), huv]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hw : π u = π w
    · have hwv : π w ≠ π v := fun h ↦ huv (hw.trans h)
      simp [hw, hwv]
    · simp [hw]

/-- A vertex `u` forms a singleton cell in `π` if and only if `partitionProjMatrix π *ᵥ e_u = e_u`.
-/
theorem singleton_iff_partitionProjMatrix_mulVec_single {V k : Type*} [Fintype V] [DecidableEq V]
    [Fintype k] [DecidableEq k] (π : V → k) (u : V) :
    (∀ w : V, π w = π u → w = u) ↔ partitionProjMatrix π *ᵥ Pi.single u 1 = Pi.single u 1 := by
  constructor
  · intro hsing
    ext w
    rw [Matrix.mulVec_single_one, Matrix.col_apply, partitionProjMatrix_apply]
    by_cases hw : w = u
    · subst hw
      have hcard : (Finset.univ.filter (fun y : V ↦ π y = π w)).card = 1 := by
        rw [Finset.card_eq_one]
        exact ⟨w, Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩,
            fun y hy ↦ hsing y (Finset.mem_filter.mp hy).2⟩⟩
      simp [hcard]
    · have hne : π w ≠ π u := fun h ↦ hw (hsing w h)
      simp [hne, hw]
  · intro hmul w hw
    have hu := congrFun hmul u
    have hwu := congrFun hmul w
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, partitionProjMatrix_apply, ↓reduceIte,
      Pi.single_eq_same, inv_eq_one] at hu
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, partitionProjMatrix_apply, hw,
      ↓reduceIte, hu, inv_one] at hwu
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at hwu
    exact one_ne_zero hwu

/-- A vector `x : V → ℝ` lies in the column space of `normPartitionCharMatrix π` if and only if
`x` is constant on every fiber of `π`. -/
theorem mem_range_normPartitionCharMatrix_iff {V k : Type*} [Fintype V] [Fintype k]
    [DecidableEq k] (π : V → k) (x : V → ℝ) :
    x ∈ LinearMap.range (normPartitionCharMatrix π).mulVecLin ↔
      ∀ u v : V, π u = π v → x u = x v := by
  classical
  constructor
  · rintro ⟨y, rfl⟩ u v huv
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, normPartitionCharMatrix_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [huv]
  · intro hconst
    refine ⟨fun j ↦ if h : ∃ u : V, π u = j then fiberSqrt π j * x h.choose else 0, ?_⟩
    ext u
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, normPartitionCharMatrix_apply]
    rw [Finset.sum_eq_single (π u)]
    · have hex : ∃ w : V, π w = π u := ⟨u, rfl⟩
      have hpos : 0 < fiberSqrt π (π u) := fiberSqrt_pos_of_mem π u
      simp only [↓reduceIte, hex, ↓reduceDIte]
      rw [hconst hex.choose u hex.choose_spec, ← fiberSqrt, inv_mul_cancel_left₀ hpos.ne']
    · intro j _ hju
      simp [Ne.symm hju]
    · intro hmem; exact absurd (Finset.mem_univ (π u)) hmem

private lemma partitionProjMatrix_mul_normPartitionCharMatrix {V k : Type*} [Fintype V]
    [Fintype k] [DecidableEq k] {π : V → k} (hπ : Function.Surjective π) :
    partitionProjMatrix π * normPartitionCharMatrix π = normPartitionCharMatrix π := by
  rw [partitionProjMatrix_def, Matrix.mul_assoc, normPartitionCharMatrix_transpose_mul_self hπ,
    Matrix.mul_one]

private lemma partitionProjMatrix_mulVec_eq_self {V k : Type*} [Fintype V] [Fintype k]
    [DecidableEq k] {π : V → k} (hπ : Function.Surjective π) {x : V → ℝ}
    (hx : x ∈ LinearMap.range (normPartitionCharMatrix π).mulVecLin) :
    partitionProjMatrix π *ᵥ x = x := by
  obtain ⟨y, rfl⟩ := hx
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
    partitionProjMatrix_mul_normPartitionCharMatrix hπ]

private lemma partitionProjMatrix_mulVec_mem_range {V k : Type*} [Fintype V] [Fintype k]
    [DecidableEq k] (π : V → k) (x : V → ℝ) :
    partitionProjMatrix π *ᵥ x ∈ LinearMap.range (normPartitionCharMatrix π).mulVecLin :=
  ⟨(normPartitionCharMatrix π)ᵀ *ᵥ x, by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← partitionProjMatrix_def]⟩

end PartitionMatrices

/-! ### 2. Equitable Partition Characterization (`\label{equitable_char}`) -/

section EquitableChar

private lemma partitionCharMatrix_eq_norm_mul_diag {V k : Type*} [Fintype V] [Fintype k]
    [DecidableEq k] {π : V → k} (hπ : Function.Surjective π) :
    partitionCharMatrix π = normPartitionCharMatrix π * Matrix.diagonal (fiberSqrt π) := by
  ext u j
  rw [Matrix.mul_diagonal, partitionCharMatrix_apply, normPartitionCharMatrix_apply]
  by_cases hu : π u = j
  · simp only [hu, ↓reduceIte]
    exact (inv_mul_cancel₀ (fiberSqrt_pos_of_surj hπ j).ne').symm
  · simp [hu]

private lemma normPartitionCharMatrix_eq_char_mul_diag {V k : Type*} [Fintype V] [Fintype k]
    [DecidableEq k] (π : V → k) :
    normPartitionCharMatrix π =
      partitionCharMatrix π * Matrix.diagonal (fun j ↦ (fiberSqrt π j)⁻¹) := by
  ext u j
  rw [Matrix.mul_diagonal, normPartitionCharMatrix_apply, partitionCharMatrix_apply]
  by_cases hu : π u = j
  · simp [hu, fiberSqrt]
  · simp [hu]

/-- If `π` is an equitable partition for `G.adjMatrix ℝ` with quotient matrix `Q`, then
`G.adjMatrix ℝ * S = S * Q`. -/
theorem adjMatrix_mul_partitionCharMatrix_of_isEquitablePartition {V k : Type*} [Fintype V]
    [Fintype k] [DecidableEq k] {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → k}
    {Q : Matrix k k ℝ} (h : Matrix.IsEquitablePartition π Q (G.adjMatrix ℝ)) :
    G.adjMatrix ℝ * partitionCharMatrix π = partitionCharMatrix π * Q := by
  ext u j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL :
      ∑ w : V, G.adjMatrix ℝ u w * partitionCharMatrix π w j =
        ∑ w ∈ Finset.univ.filter (fun w ↦ π w = j), G.adjMatrix ℝ u w := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [partitionCharMatrix_apply]
  have hR : ∑ c : k, partitionCharMatrix π u c * Q c j = Q (π u) j := by
    rw [Finset.sum_eq_single (π u)]
    · simp
    · intro c _ hcu; simp [Ne.symm hcu]
    · intro hmem; exact absurd (Finset.mem_univ (π u)) hmem
  rw [hL, hR, h u j]

/-- If `π` is a surjective equitable partition for `G.adjMatrix ℝ` with quotient matrix `Q`, then
`G.adjMatrix ℝ * Ŝ = Ŝ * Matrix.symmetrizedEquitableQuotient π Q`. -/
theorem adjMatrix_mul_normPartitionCharMatrix_of_isEquitablePartition {V k : Type*} [Fintype V]
    [Fintype k] [DecidableEq k] {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → k}
    (hπ : Function.Surjective π) {Q : Matrix k k ℝ}
    (h : Matrix.IsEquitablePartition π Q (G.adjMatrix ℝ)) :
    G.adjMatrix ℝ * normPartitionCharMatrix π =
      normPartitionCharMatrix π * Matrix.symmetrizedEquitableQuotient π Q := by
  have hsym :
      Matrix.symmetrizedEquitableQuotient π Q =
        Matrix.diagonal (fiberSqrt π) * Q * Matrix.diagonal (fun j ↦ (fiberSqrt π j)⁻¹) := by
    ext i j
    simp [Matrix.symmetrizedEquitableQuotient_apply, fiberSqrt, div_eq_mul_inv]
  nth_rw 1 [normPartitionCharMatrix_eq_char_mul_diag]
  rw [← Matrix.mul_assoc, adjMatrix_mul_partitionCharMatrix_of_isEquitablePartition h,
    partitionCharMatrix_eq_norm_mul_diag hπ, hsym]
  simp only [Matrix.mul_assoc]

/-- Any matrix `C` satisfying `G.adjMatrix ℝ * Ŝ = Ŝ * C` coincides with
`Matrix.symmetrizedEquitableQuotient π Q` when `π` is surjective and equitable with quotient `Q`.
-/
theorem eq_symmetrizedEquitableQuotient_of_mul_normPartitionCharMatrix {V k : Type*} [Fintype V]
    [Fintype k] [DecidableEq k] {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → k}
    (hπ : Function.Surjective π) {Q C : Matrix k k ℝ}
    (h : Matrix.IsEquitablePartition π Q (G.adjMatrix ℝ))
    (hC : G.adjMatrix ℝ * normPartitionCharMatrix π = normPartitionCharMatrix π * C) :
    C = Matrix.symmetrizedEquitableQuotient π Q := by
  have hS := adjMatrix_mul_normPartitionCharMatrix_of_isEquitablePartition hπ h
  have hmul := congrArg ((normPartitionCharMatrix π)ᵀ * ·) (hC.symm.trans hS)
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, normPartitionCharMatrix_transpose_mul_self hπ,
    Matrix.one_mul, Matrix.one_mul] at hmul

/-- When `π` is surjective and equitable for `G.adjMatrix ℝ` with quotient matrix `Q`, the `(i, j)`
entry of `Matrix.symmetrizedEquitableQuotient π Q` equals `Real.sqrt (Q i j * Q j i)`. -/
theorem symmetrizedEquitableQuotient_apply_eq_sqrt_mul {V k : Type*} [Fintype V] [DecidableEq k]
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → k} (hπ : Function.Surjective π)
    {Q : Matrix k k ℝ} (h : Matrix.IsEquitablePartition π Q (G.adjMatrix ℝ)) (i j : k) :
    Matrix.symmetrizedEquitableQuotient π Q i j = Real.sqrt (Q i j * Q j i) := by
  have hbal :
      ((Finset.univ.filter (fun u : V ↦ π u = i)).card : ℝ) * Q i j =
        ((Finset.univ.filter (fun w : V ↦ π w = j)).card : ℝ) * Q j i := by
    have hsum : ∀ x y : k,
        ∑ u ∈ Finset.univ.filter (fun u : V ↦ π u = x),
            ∑ w ∈ Finset.univ.filter (fun w : V ↦ π w = y), G.adjMatrix ℝ u w =
          ((Finset.univ.filter (fun u : V ↦ π u = x)).card : ℝ) * Q x y := fun x y ↦ by
      rw [Finset.sum_congr rfl fun u hu ↦ by rw [h u y, (Finset.mem_filter.mp hu).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [← hsum i j, Finset.sum_comm (f := fun u w ↦ G.adjMatrix ℝ u w),
      Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦
        G.isSymm_adjMatrix.apply w u,
      hsum j i]
  have hQ_nn : 0 ≤ Q i j := by
    obtain ⟨u, hu⟩ := hπ i
    rw [← hu, ← h u j]
    refine Finset.sum_nonneg fun w _ ↦ ?_
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  have hsi : 0 < fiberSqrt π i := fiberSqrt_pos_of_surj hπ i
  have hsj : 0 < fiberSqrt π j := fiberSqrt_pos_of_surj hπ j
  have hnonneg : 0 ≤ Matrix.symmetrizedEquitableQuotient π Q i j := by
    rw [Matrix.symmetrizedEquitableQuotient_apply]
    exact div_nonneg (mul_nonneg hsi.le hQ_nn) hsj.le
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq] at *
  · symm
    rw [Matrix.symmetrizedEquitableQuotient_apply]
    have hsi_sq : fiberSqrt π i * fiberSqrt π i =
        ((Finset.univ.filter (fun w : V ↦ π w = i)).card : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hsj_sq : fiberSqrt π j * fiberSqrt π j =
        ((Finset.univ.filter (fun w : V ↦ π w = j)).card : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    change (fiberSqrt π i * Q i j / fiberSqrt π j) * (fiberSqrt π i * Q i j / fiberSqrt π j) =
      Q i j * Q j i
    rw [div_mul_div_comm, div_eq_iff (mul_pos hsj hsj).ne']
    calc
      fiberSqrt π i * Q i j * (fiberSqrt π i * Q i j)
          = ((fiberSqrt π i * fiberSqrt π i) * Q i j) * Q i j := by ring
      _ = ((fiberSqrt π j * fiberSqrt π j) * Q j i) * Q i j := by
          rw [hsi_sq, hsj_sq, hbal]
      _ = Q i j * Q j i * (fiberSqrt π j * fiberSqrt π j) := by ring
  · refine mul_nonneg hQ_nn ?_
    obtain ⟨w, hw⟩ := hπ j
    rw [← hw, ← h w i]
    refine Finset.sum_nonneg fun u _ ↦ ?_
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  · exact hnonneg

/-- **Equitable partition characterization** (`\label{equitable_char}`): for a finite simple graph
`G` and surjective partition `π : V → k`, equitability, `G.adjMatrix ℝ`-invariance of the column
space of `normPartitionCharMatrix π`, intertwining `A * Ŝ = Ŝ * C`, and commutation of `A` with
`partitionProjMatrix π` are all equivalent. -/
theorem equitable_char {V k : Type*} [Fintype V] [Fintype k] [DecidableEq k]
    (G : SimpleGraph V) [DecidableRel G.Adj] {π : V → k} (hπ : Function.Surjective π) :
    List.TFAE
      [∃ Q : Matrix k k ℝ, Matrix.IsEquitablePartition π Q (G.adjMatrix ℝ),
       ∀ x : V → ℝ, x ∈ LinearMap.range (normPartitionCharMatrix π).mulVecLin →
         G.adjMatrix ℝ *ᵥ x ∈ LinearMap.range (normPartitionCharMatrix π).mulVecLin,
       ∃ C : Matrix k k ℝ,
         G.adjMatrix ℝ * normPartitionCharMatrix π = normPartitionCharMatrix π * C,
       Commute (G.adjMatrix ℝ) (partitionProjMatrix π)] := by
  tfae_have 1 → 3 := fun ⟨Q, hQ⟩ ↦
    ⟨Matrix.symmetrizedEquitableQuotient π Q,
      adjMatrix_mul_normPartitionCharMatrix_of_isEquitablePartition hπ hQ⟩
  tfae_have 3 → 2 := by
    rintro ⟨C, hC⟩ x ⟨y, rfl⟩
    exact ⟨C *ᵥ y, by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← hC, ← Matrix.mulVec_mulVec]; rfl⟩
  tfae_have 2 → 4 := by
    classical
    intro hinv
    have hPAP :
        partitionProjMatrix π * (G.adjMatrix ℝ * partitionProjMatrix π) =
          G.adjMatrix ℝ * partitionProjMatrix π := by
      ext u v
      have hmem :
          G.adjMatrix ℝ *ᵥ (partitionProjMatrix π *ᵥ Pi.single v 1) ∈
            LinearMap.range (normPartitionCharMatrix π).mulVecLin :=
        hinv _ (partitionProjMatrix_mulVec_mem_range π (Pi.single v 1))
      have hfix := congrFun (partitionProjMatrix_mulVec_eq_self hπ hmem) u
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
        Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.col_apply,
        Matrix.mul_assoc] at hfix
      exact hfix
    have hAP :
        (G.adjMatrix ℝ * partitionProjMatrix π)ᵀ =
          partitionProjMatrix π * G.adjMatrix ℝ := by
      rw [Matrix.transpose_mul, partitionProjMatrix_transpose, G.transpose_adjMatrix]
    have hsym :
        (partitionProjMatrix π * (G.adjMatrix ℝ * partitionProjMatrix π))ᵀ =
          partitionProjMatrix π * (G.adjMatrix ℝ * partitionProjMatrix π) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, partitionProjMatrix_transpose,
        G.transpose_adjMatrix, Matrix.mul_assoc]
    have hPA : partitionProjMatrix π * G.adjMatrix ℝ = G.adjMatrix ℝ * partitionProjMatrix π := by
      rw [← hAP, ← hPAP, hsym]
    exact hPA.symm
  tfae_have 4 → 1 := by
    intro hcomm
    have hconst : ∀ b : k, ∀ u v : V, π u = π v →
        ∑ w ∈ Finset.univ.filter (fun w ↦ π w = b), G.adjMatrix ℝ u w =
          ∑ w ∈ Finset.univ.filter (fun w ↦ π w = b), G.adjMatrix ℝ v w := by
      intro b u v huv
      let χ : V → ℝ := fun w ↦ if π w = b then 1 else 0
      have hχ : χ ∈ LinearMap.range (normPartitionCharMatrix π).mulVecLin :=
        (mem_range_normPartitionCharMatrix_iff π χ).mpr fun x y hxy ↦ by simp [χ, hxy]
      have hPχ : partitionProjMatrix π *ᵥ χ = χ := partitionProjMatrix_mulVec_eq_self hπ hχ
      have hmem : G.adjMatrix ℝ *ᵥ χ ∈ LinearMap.range (normPartitionCharMatrix π).mulVecLin := by
        have hP : partitionProjMatrix π *ᵥ (G.adjMatrix ℝ *ᵥ χ) = G.adjMatrix ℝ *ᵥ χ := by
          rw [Matrix.mulVec_mulVec, ← hcomm.eq, ← Matrix.mulVec_mulVec, hPχ]
        rw [← hP]
        exact partitionProjMatrix_mulVec_mem_range π _
      have heq := (mem_range_normPartitionCharMatrix_iff π (G.adjMatrix ℝ *ᵥ χ)).mp hmem u v huv
      simp only [Matrix.mulVec, dotProduct, χ, mul_ite, mul_one, mul_zero] at heq
      simpa only [Finset.sum_filter] using heq
    refine ⟨Matrix.of fun a b ↦
      ∑ w ∈ Finset.univ.filter (fun w ↦ π w = b), G.adjMatrix ℝ (hπ a).choose w, fun u b ↦ ?_⟩
    exact hconst b u (hπ (π u)).choose (hπ (π u)).choose_spec.symm
  tfae_finish

/-- Equivalence between `∃ Q, IsEquitablePartition π Q (G.adjMatrix ℝ)` and column-space invariance
of `normPartitionCharMatrix π`. -/
theorem isEquitablePartition_iff_range_invariant {V k : Type*} [Fintype V] [Fintype k]
    [DecidableEq k] (G : SimpleGraph V) [DecidableRel G.Adj] {π : V → k}
    (hπ : Function.Surjective π) :
    (∃ Q : Matrix k k ℝ, Matrix.IsEquitablePartition π Q (G.adjMatrix ℝ)) ↔
      (∀ x : V → ℝ, x ∈ LinearMap.range (normPartitionCharMatrix π).mulVecLin →
        G.adjMatrix ℝ *ᵥ x ∈ LinearMap.range (normPartitionCharMatrix π).mulVecLin) :=
  (equitable_char G hπ).out 1 2

/-- Equivalence between `∃ Q, IsEquitablePartition π Q (G.adjMatrix ℝ)` and commutation of
`G.adjMatrix ℝ` with `partitionProjMatrix π`. -/
theorem isEquitablePartition_iff_commute_partitionProjMatrix {V k : Type*} [Fintype V]
    [Fintype k] [DecidableEq k] (G : SimpleGraph V) [DecidableRel G.Adj] {π : V → k}
    (hπ : Function.Surjective π) :
    (∃ Q : Matrix k k ℝ, Matrix.IsEquitablePartition π Q (G.adjMatrix ℝ)) ↔
      Commute (G.adjMatrix ℝ) (partitionProjMatrix π) :=
  (equitable_char G hπ).out 1 4

/-- Source erratum counterexample (`main.tex` lines 234, 246): on the connected path graph
`pathGraph 3` with equitable partition `![0, 1, 0]`, the unnormalized product
`partitionCharMatrix π * (normPartitionCharMatrix π)ᵀ` (`S * Ŝᵀ`) is neither idempotent nor
commutes with `(pathGraph 3).adjMatrix ℝ`. -/
theorem exists_partitionChar_mul_norm_transpose_counterexample :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (π : Fin 3 → Fin 2)
      (Q : Matrix (Fin 2) (Fin 2) ℝ),
      G.Connected ∧ Function.Surjective π ∧ Matrix.IsEquitablePartition π Q (G.adjMatrix ℝ) ∧
        let Pbad := partitionCharMatrix π * (normPartitionCharMatrix π)ᵀ
        Pbad * Pbad ≠ Pbad ∧ ¬ Commute (G.adjMatrix ℝ) Pbad := by
  let G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
  let π : Fin 3 → Fin 2 := ![0, 1, 0]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 2 else 0)
  let Pbad : Matrix (Fin 3) (Fin 3) ℝ := partitionCharMatrix π * (normPartitionCharMatrix π)ᵀ
  refine ⟨G, inferInstance, π, Q, SimpleGraph.connected_pathGraph_add_one 2,
    fun | 0 => ⟨0, rfl⟩ | 1 => ⟨1, rfl⟩, fun i b ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases b <;>
      · rw [Finset.sum_filter, Fin.sum_univ_three]
        simp [G, π, Q, SimpleGraph.pathGraph_adj, one_add_one_eq_two]
  · intro hidem
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) hidem
    have hc0 : (Finset.univ.filter (fun w : Fin 3 ↦ π w = 0)).card = 2 := by decide
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.transpose_apply,
      partitionCharMatrix_apply, normPartitionCharMatrix_apply, hc0] at h00
    simp only [π, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte,
      Fin.isValue, zero_ne_one, one_ne_zero, mul_zero, add_zero, zero_add,
      Nat.cast_ofNat] at h00
    ring_nf at h00
    have hsqrt : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
      rw [sq, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    rw [hsqrt] at h00
    have h1 : Real.sqrt 2 = 1 := by
      calc
        Real.sqrt 2 = ((Real.sqrt 2)⁻¹)⁻¹ := (inv_inv _).symm
        _ = ((2 : ℝ)⁻¹ * 2)⁻¹ := by rw [← h00]
        _ = 1 := by norm_num
    have h2 : (2 : ℝ) = 1 := by
      calc
        (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
        _ = 1 * 1 := by rw [h1]
        _ = 1 := one_mul 1
    norm_num at h2
  · intro hcomm
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) hcomm.eq
    have hc0 : (Finset.univ.filter (fun w : Fin 3 ↦ π w = 0)).card = 2 := by decide
    have hc1 : (Finset.univ.filter (fun w : Fin 3 ↦ π w = 1)).card = 1 := by decide
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.transpose_apply,
      SimpleGraph.adjMatrix_apply, partitionCharMatrix_apply, normPartitionCharMatrix_apply,
      hc0, hc1] at h01
    simp only [G, π, SimpleGraph.pathGraph_adj, Fin.isValue, Fin.val_zero, Fin.val_one,
      Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte,
      true_or, or_true, zero_ne_one, one_ne_zero, mul_zero, add_zero, zero_add, mul_one, one_mul,
      Nat.cast_one, Nat.cast_ofNat, Real.sqrt_one, inv_one] at h01
    ring_nf at h01
    have hsqrt : Real.sqrt 2 = 2 := by
      have hinv : (Real.sqrt 2)⁻¹ = 1 / 2 := by linarith
      calc
        Real.sqrt 2 = ((Real.sqrt 2)⁻¹)⁻¹ := (inv_inv _).symm
        _ = (1 / 2 : ℝ)⁻¹ := by rw [hinv]
        _ = 2 := by norm_num
    have h2 : (2 : ℝ) = 4 := by
      calc
        (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
        _ = 2 * 2 := by rw [hsqrt]
        _ = 4 := by norm_num
    norm_num at h2

end EquitableChar

/-! ### 3. Coarsest Equitable Partition (CEP) and Godsil's PST Criterion -/

section CoarsestEquitablePartition

/-- An equivalence relation `r` on `V` is **equitable** for `G` if the subspace of functions
constant on `r`-equivalence classes is invariant under `G.adjMatrix ℝ`. -/
def IsEquitableEquiv {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V → V → Prop) : Prop :=
  Equivalence r ∧
    ∀ f : V → ℝ, (∀ x y, r x y → f x = f y) →
      ∀ x y, r x y → (G.adjMatrix ℝ *ᵥ f) x = (G.adjMatrix ℝ *ᵥ f) y

theorem isEquitableEquiv_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V → V → Prop) :
    IsEquitableEquiv G r ↔
      Equivalence r ∧
        ∀ f : V → ℝ, (∀ x y, r x y → f x = f y) →
          ∀ x y, r x y → (G.adjMatrix ℝ *ᵥ f) x = (G.adjMatrix ℝ *ᵥ f) y := Iff.rfl

/-- For a surjective map `π : V → k`, its kernel relation `π x = π y` is an equitable equivalence
relation if and only if `π` admits an equitable quotient matrix for `G.adjMatrix ℝ`. -/
theorem isEquitableEquiv_kernel_iff {V k : Type*} [Fintype V] [DecidableEq k]
    (G : SimpleGraph V) [DecidableRel G.Adj] {π : V → k} (hπ : Function.Surjective π) :
    IsEquitableEquiv G (fun x y ↦ π x = π y) ↔
      ∃ Q : Matrix k k ℝ, Matrix.IsEquitablePartition π Q (G.adjMatrix ℝ) := by
  have : Fintype k := Fintype.ofSurjective π hπ
  rw [isEquitableEquiv_def, isEquitablePartition_iff_range_invariant G hπ]
  refine and_iff_right ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ |>.trans ?_
  constructor
  · intro h f hf
    exact (mem_range_normPartitionCharMatrix_iff π _).mpr
      (h f ((mem_range_normPartitionCharMatrix_iff π f).mp hf))
  · intro h f hf x y hxy
    exact (mem_range_normPartitionCharMatrix_iff π _).mp
      (h f ((mem_range_normPartitionCharMatrix_iff π f).mpr hf)) x y hxy

/-- The **coarsest equitable partition (CEP)** of `G` refining a partition `P : V → α`, defined as
the equivalence closure of the union of all equitable equivalence relations refining `P`. -/
def cepSetoid {V α : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : V → α) : Setoid V where
  r := Relation.EqvGen fun x y ↦
    ∃ r : V → V → Prop, IsEquitableEquiv G r ∧ (∀ a b, r a b → P a = P b) ∧ r x y
  iseqv := Relation.EqvGen.is_equivalence _

theorem cepSetoid_r_def {V α : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : V → α) (x y : V) :
    (cepSetoid G P).r x y ↔
      Relation.EqvGen (fun a b ↦
        ∃ r : V → V → Prop, IsEquitableEquiv G r ∧ (∀ u v, r u v → P u = P v) ∧ r a b) x y :=
  Iff.rfl

/-- The coarsest equitable partition `cepSetoid G P` is itself an equitable equivalence relation.
-/
theorem isEquitableEquiv_cepSetoid {V α : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : V → α) : IsEquitableEquiv G (cepSetoid G P).r := by
  refine ⟨(cepSetoid G P).iseqv, fun f hf x y hxy ↦ ?_⟩
  rw [cepSetoid_r_def] at hxy
  induction hxy with
  | rel a b hab =>
    rcases hab with ⟨r, hr, href, hrab⟩
    have hfr : ∀ u v, r u v → f u = f v := fun u v huv ↦
      hf u v ((cepSetoid_r_def G P u v).mpr (Relation.EqvGen.rel u v ⟨r, hr, href, huv⟩))
    exact hr.2 f hfr a b hrab
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- `cepSetoid G P` refines `P`. -/
theorem cepSetoid_refines {V α : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : V → α) ⦃x y : V⦄ (hxy : (cepSetoid G P).r x y) : P x = P y := by
  rw [cepSetoid_r_def] at hxy
  induction hxy with
  | rel a b hab =>
    rcases hab with ⟨r, _, href, hrab⟩
    exact href a b hrab
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- `cepSetoid G P` is the coarsest equitable equivalence relation refining `P`. -/
theorem le_cepSetoid {V α : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : V → α) {r : V → V → Prop} (hr : IsEquitableEquiv G r)
    (href : ∀ a b, r a b → P a = P b) ⦃x y : V⦄ (hxy : r x y) :
    (cepSetoid G P).r x y :=
  (cepSetoid_r_def G P x y).mpr (Relation.EqvGen.rel x y ⟨r, hr, href, hxy⟩)

/-- The vertex coarsest equitable partition `π_u` refining `{{u}, V \ {u}}`. -/
def vertexCep {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : Setoid V :=
  cepSetoid G (fun w : V ↦ decide (w = u))

theorem vertexCep_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    vertexCep G u = cepSetoid G (fun w : V ↦ decide (w = u)) := rfl

private lemma vertexCep_singleton {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u w : V) (hw : (vertexCep G u).r w u) : w = u := by
  have hdec := cepSetoid_refines G (fun x : V ↦ decide (x = u)) hw
  simpa using hdec

private lemma commute_quantumWalk_of_commute_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) {P : Matrix V V ℝ}
    (hcomm : Commute (G.adjMatrix ℝ) P) :
    Commute (G.quantumWalk t) (P.map Complex.ofRealHom) := by
  have hA : Commute (G.adjMatrix ℂ) (P.map Complex.ofRealHom) := by
    have hmap : G.adjMatrix ℂ = (G.adjMatrix ℝ).map Complex.ofRealHom := by
      ext i j; simp [SimpleGraph.adjMatrix_apply]
    rw [Commute, SemiconjBy, hmap, ← Matrix.map_mul, ← Matrix.map_mul, hcomm.eq]
  rw [G.quantumWalk_def]
  exact (hA.smul_left (Complex.I * (t : ℂ))).exp_left

private lemma vertexCep_le_of_hasPerfectStateTransferAt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {τ : ℝ}
    (h : G.HasPerfectStateTransferAt u v τ) ⦃x y : V⦄
    (hxy : (vertexCep G u).r x y) : (vertexCep G v).r x y := by
  classical
  let s : Setoid V := vertexCep G u
  let π : V → Quotient s := Quotient.mk s
  let P : Matrix V V ℝ := partitionProjMatrix π
  have heq : IsEquitableEquiv G s.r := isEquitableEquiv_cepSetoid G (fun w : V ↦ decide (w = u))
  have hcomm : Commute (G.adjMatrix ℝ) P := by
    have hinv : ∀ f : V → ℝ,
        f ∈ LinearMap.range (normPartitionCharMatrix π).mulVecLin →
          G.adjMatrix ℝ *ᵥ f ∈ LinearMap.range (normPartitionCharMatrix π).mulVecLin := by
      intro f hf
      rw [mem_range_normPartitionCharMatrix_iff] at hf ⊢
      intro a b hab
      exact heq.2 f (fun p q hpq ↦ hf p q (Quotient.sound hpq)) a b (Quotient.exact hab)
    exact ((equitable_char G Quotient.mk_surjective).out 2 4).mp hinv
  have hcommU : Commute (G.quantumWalk τ) (P.map Complex.ofRealHom) :=
    commute_quantumWalk_of_commute_adjMatrix G τ hcomm
  have hPu : P *ᵥ Pi.single u 1 = Pi.single u 1 :=
    (singleton_iff_partitionProjMatrix_mulVec_single π u).mp fun w hw ↦
      vertexCep_singleton G u w (Quotient.exact hw)
  have hPuc : P.map Complex.ofRealHom *ᵥ Pi.single u (1 : ℂ) = Pi.single u (1 : ℂ) := by
    ext w
    have hw := congrArg Complex.ofReal (congrFun hPu w)
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe]
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at hw
    rw [hw]
    by_cases hwu : w = u <;> simp [hwu]
  rw [G.hasPerfectStateTransferAt_def] at h
  obtain ⟨_, _, γ, hγ, hmul⟩ := h
  have hγ0 : γ ≠ 0 := fun h0 ↦ by simp [h0] at hγ
  have hPvc : P.map Complex.ofRealHom *ᵥ Pi.single v (1 : ℂ) = Pi.single v (1 : ℂ) := by
    have hcalc :
        P.map Complex.ofRealHom *ᵥ (γ • Pi.single v (1 : ℂ)) = γ • Pi.single v (1 : ℂ) := by
      rw [← hmul, Matrix.mulVec_mulVec, ← hcommU.eq, ← Matrix.mulVec_mulVec, hPuc]
    rw [Matrix.mulVec_smul] at hcalc
    exact smul_right_injective (V → ℂ) hγ0 hcalc
  have hPv : P *ᵥ Pi.single v 1 = Pi.single v 1 := by
    ext w
    have hw := congrArg Complex.re (congrFun hPvc w)
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe] at hw
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
    by_cases hwv : w = v
    · subst hwv
      simp only [Pi.single_eq_same, Complex.one_re] at hw ⊢
      exact hw
    · simp only [Pi.single_eq_of_ne hwv, Complex.zero_re] at hw ⊢
      exact hw
  have hvsing : ∀ w : V, s.r w v → w = v := fun w hw ↦
    (singleton_iff_partitionProjMatrix_mulVec_single π v).mpr hPv w (Quotient.sound hw)
  refine le_cepSetoid G (fun w : V ↦ decide (w = v)) heq ?_ hxy
  intro a b hab
  simp only [decide_eq_decide]
  exact ⟨fun ha ↦ hvsing b (heq.1.symm (ha ▸ hab)), fun hb ↦ hvsing a (hb ▸ hab)⟩

/-- **Godsil's CEP criterion for PST**: if `G` admits perfect state transfer between `u` and `v` at
time `τ`, then the vertex coarsest equitable partitions `vertexCep G u` and `vertexCep G v`
coincide. -/
theorem hasPerfectStateTransferAt_vertexCep_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {τ : ℝ}
    (h : G.HasPerfectStateTransferAt u v τ) : vertexCep G u = vertexCep G v :=
  Setoid.ext fun _ _ ↦
    ⟨fun hxy ↦ vertexCep_le_of_hasPerfectStateTransferAt h hxy,
      fun hxy ↦ vertexCep_le_of_hasPerfectStateTransferAt h.symm hxy⟩

/-- If `G` admits perfect state transfer between `u` and `v`, then
`vertexCep G u = vertexCep G v`. -/
theorem hasPerfectStateTransfer_vertexCep_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (h : G.HasPerfectStateTransfer u v) :
    vertexCep G u = vertexCep G v := by
  rw [G.hasPerfectStateTransfer_def] at h
  obtain ⟨_, hτ⟩ := h
  exact hasPerfectStateTransferAt_vertexCep_eq hτ

end CoarsestEquitablePartition

/-! ### 4. Quotient Reduction for Quantum Walks and PST (`\label{pst-quotient}`) -/

section PSTQuotient

private lemma adjMatrix_pow_mulVec_comp {V k : Type*} [Fintype V] [DecidableEq V]
    [Fintype k] [DecidableEq k] {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → k}
    {Q : Matrix k k ℝ} (h : Matrix.IsEquitablePartition π Q (G.adjMatrix ℝ)) (z : k → ℝ) :
    ∀ m : ℕ, (G.adjMatrix ℝ) ^ m *ᵥ (z ∘ π) = (Q ^ m *ᵥ z) ∘ π
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, adjMatrix_pow_mulVec_comp h _ m, h.mulVec_comp,
      Matrix.mulVec_mulVec, ← pow_succ']

private lemma adjMatrix_complex_pow_apply_eq {V k : Type*} [Fintype V] [DecidableEq V]
    [Fintype k] [DecidableEq k] {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → k}
    {Q : Matrix k k ℝ} (h : Matrix.IsEquitablePartition π Q (G.adjMatrix ℝ)) {u v : V}
    (hv : ∀ w, π w = π v → w = v) (m : ℕ) :
    ((G.adjMatrix ℂ) ^ m) u v = ((Q.map Complex.ofRealHom) ^ m) (π u) (π v) := by
  have hA1 : G.adjMatrix ℂ = (G.adjMatrix ℝ).map Complex.ofRealHom := by
    ext i j; simp [SimpleGraph.adjMatrix_apply]
  have hmapA : ∀ n : ℕ, (G.adjMatrix ℂ) ^ n = ((G.adjMatrix ℝ) ^ n).map Complex.ofRealHom := by
    intro n
    induction n with
    | zero => ext i j; by_cases hij : i = j <;> simp [hij]
    | succ n ih => rw [pow_succ, pow_succ, ih, hA1, ← Matrix.map_mul]
  have hmapQ : ∀ n : ℕ, (Q.map Complex.ofRealHom) ^ n = (Q ^ n).map Complex.ofRealHom := by
    intro n
    induction n with
    | zero => ext i j; by_cases hij : i = j <;> simp [hij]
    | succ n ih => rw [pow_succ, pow_succ, ih, ← Matrix.map_mul]
  have hreal : ((G.adjMatrix ℝ) ^ m) u v = (Q ^ m) (π u) (π v) := by
    have hcomp : (Pi.single (π v) (1 : ℝ)) ∘ π = Pi.single v 1 := by
      ext w
      by_cases hw : w = v
      · subst hw; simp
      · have hne : π w ≠ π v := fun heq ↦ hw (hv w heq)
        simp [hw, hne]
    have hm := congrFun (adjMatrix_pow_mulVec_comp h (Pi.single (π v) 1) m) u
    rw [hcomp, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hm
    exact hm
  rw [hmapA m, hmapQ m, Matrix.map_apply, Matrix.map_apply, hreal]

private lemma exp_smul_adjMatrix_apply_eq_quotient {V k : Type*} [Fintype V] [DecidableEq V]
    [Fintype k] [DecidableEq k] {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → k}
    {Q : Matrix k k ℝ} (h : Matrix.IsEquitablePartition π Q (G.adjMatrix ℝ)) {u v : V}
    (hv : ∀ w, π w = π v → w = v) (c : ℂ) :
    NormedSpace.exp (c • G.adjMatrix ℂ) u v =
      NormedSpace.exp (c • Q.map Complex.ofRealHom) (π u) (π v) := by
  open scoped Matrix.Norms.Operator in
  have hterm (m : ℕ) :
      ((m.factorial : ℚ)⁻¹ • (c • G.adjMatrix ℂ) ^ m) u v =
        ((m.factorial : ℚ)⁻¹ • (c • Q.map Complex.ofRealHom) ^ m) (π u) (π v) := by
    simp only [smul_pow, Matrix.smul_apply, smul_eq_mul, adjMatrix_complex_pow_apply_eq h hv m]
  have hsumL : Summable (fun m : ℕ ↦ (m.factorial : ℚ)⁻¹ • (c • G.adjMatrix ℂ) ^ m) :=
    NormedSpace.expSeries_summable' (𝕂 := ℚ) (c • G.adjMatrix ℂ)
  have hsumR :
      Summable (fun m : ℕ ↦ (m.factorial : ℚ)⁻¹ • (c • Q.map Complex.ofRealHom) ^ m) :=
    NormedSpace.expSeries_summable' (𝕂 := ℚ) (c • Q.map Complex.ofRealHom)
  rw [NormedSpace.exp_eq_tsum_rat, NormedSpace.exp_eq_tsum_rat]
  dsimp only
  have hL :
      HasSum (fun m : ℕ ↦ ((m.factorial : ℚ)⁻¹ • (c • G.adjMatrix ℂ) ^ m) u v)
        ((∑' m : ℕ, (m.factorial : ℚ)⁻¹ • (c • G.adjMatrix ℂ) ^ m) u v) :=
    hsumL.hasSum.map
      ({ toFun := fun M : Matrix V V ℂ ↦ M u v, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
        Matrix V V ℂ →+ ℂ)
      ((continuous_apply v).comp (continuous_apply u))
  have hR :
      HasSum (fun m : ℕ ↦ ((m.factorial : ℚ)⁻¹ • (c • Q.map Complex.ofRealHom) ^ m) (π u) (π v))
        ((∑' m : ℕ, (m.factorial : ℚ)⁻¹ • (c • Q.map Complex.ofRealHom) ^ m) (π u) (π v)) :=
    hsumR.hasSum.map
      ({ toFun := fun M : Matrix k k ℂ ↦ M (π u) (π v),
         map_zero' := rfl, map_add' := fun _ _ ↦ rfl } : Matrix k k ℂ →+ ℂ)
      ((continuous_apply (π v)).comp (continuous_apply (π u)))
  simp_rw [hterm] at hL
  exact hL.unique hR

/-- **Quotient formula for quantum walks** (time `+t`, `\label{pst-quotient}`): if `u` and `v` are
singleton cells of an equitable partition `π` with quotient `Q`, then
`G.quantumWalk t u v = NormedSpace.exp ((I * t) • Q) (π u) (π v)`. -/
theorem quantumWalk_apply_eq_exp_quotient {V k : Type*} [Fintype V] [DecidableEq V]
    [Fintype k] [DecidableEq k] {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → k}
    {Q : Matrix k k ℝ} (h : Matrix.IsEquitablePartition π Q (G.adjMatrix ℝ)) {u v : V}
    (_hu : ∀ w, π w = π u → w = u) (hv : ∀ w, π w = π v → w = v) (t : ℝ) :
    G.quantumWalk t u v =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • Q.map Complex.ofRealHom) (π u) (π v) := by
  rw [G.quantumWalk_def]
  exact exp_smul_adjMatrix_apply_eq_quotient h hv (Complex.I * (t : ℂ))

/-- **Quotient formula for quantum walks** (time `-t`, `\label{pst-quotient}`): if `u` and `v` are
singleton cells of an equitable partition `π` with quotient `Q`, then
`G.quantumWalk (-t) u v = NormedSpace.exp ((-I * t) • Q) (π u) (π v)`. -/
theorem quantumWalk_neg_apply_eq_exp_quotient {V k : Type*} [Fintype V] [DecidableEq V]
    [Fintype k] [DecidableEq k] {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → k}
    {Q : Matrix k k ℝ} (h : Matrix.IsEquitablePartition π Q (G.adjMatrix ℝ)) {u v : V}
    (_hu : ∀ w, π w = π u → w = u) (hv : ∀ w, π w = π v → w = v) (t : ℝ) :
    G.quantumWalk (-t) u v =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • Q.map Complex.ofRealHom) (π u) (π v) := by
  rw [G.quantumWalk_def, Complex.ofReal_neg, mul_neg, ← neg_mul]
  exact exp_smul_adjMatrix_apply_eq_quotient h hv (-Complex.I * (t : ℂ))

private lemma exp_smul_symmetrized_apply_eq {V k : Type*} [Fintype V] [Fintype k] [DecidableEq k]
    {π : V → k} (hπ : Function.Surjective π) (Q : Matrix k k ℝ) {u v : V}
    (hu : ∀ w, π w = π u → w = u) (hv : ∀ w, π w = π v → w = v) (c : ℂ) :
    NormedSpace.exp
        (c • (Matrix.symmetrizedEquitableQuotient π Q).map Complex.ofRealHom) (π u) (π v) =
      NormedSpace.exp (c • Q.map Complex.ofRealHom) (π u) (π v) := by
  let d : k → ℂ := fun a ↦ (fiberSqrt π a : ℂ)
  let D : Matrix k k ℂ := Matrix.diagonal d
  let Dinv : Matrix k k ℂ := Matrix.diagonal fun a ↦ (d a)⁻¹
  have hDinv : D * Dinv = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : d i ≠ 0 := Complex.ofReal_ne_zero.mpr (fiberSqrt_pos_of_surj hπ i).ne'
      simp [D, Dinv, mul_inv_cancel₀ hne]
    · simp [D, Dinv, hij]
  have hDinv2 : Dinv * D = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : d i ≠ 0 := Complex.ofReal_ne_zero.mpr (fiberSqrt_pos_of_surj hπ i).ne'
      simp [D, Dinv, inv_mul_cancel₀ hne]
    · simp [D, Dinv, hij]
  let U : (Matrix k k ℂ)ˣ := ⟨D, Dinv, hDinv, hDinv2⟩
  have hsim :
      c • (Matrix.symmetrizedEquitableQuotient π Q).map Complex.ofRealHom =
        (U : Matrix k k ℂ) * (c • Q.map Complex.ofRealHom) * (U⁻¹ : (Matrix k k ℂ)ˣ) := by
    ext i j
    simp [U, Matrix.symmetrizedEquitableQuotient_apply, fiberSqrt, d, D, Dinv, div_eq_mul_inv]
    ring
  have hdu : d (π u) = 1 := by
    have hcard : (Finset.univ.filter (fun w : V ↦ π w = π u)).card = 1 :=
      Finset.card_eq_one.mpr ⟨u, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩,
          fun w hw ↦ hu w (Finset.mem_filter.mp hw).2⟩⟩
    simp [d, fiberSqrt, hcard]
  have hdv : d (π v) = 1 := by
    have hcard : (Finset.univ.filter (fun w : V ↦ π w = π v)).card = 1 :=
      Finset.card_eq_one.mpr ⟨v, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩,
          fun w hw ↦ hv w (Finset.mem_filter.mp hw).2⟩⟩
    simp [d, fiberSqrt, hcard]
  rw [hsim, Matrix.exp_units_conj]
  simp [U, D, Dinv, hdu, hdv]

/-- **Symmetrized quotient formula for quantum walks** (`\label{pst-quotient}`): when `π` is
surjective and `u, v` are singleton cells, `G.quantumWalk (-t) u v` equals the `(π u, π v)` entry
of `exp ((-I * t) • symmetrizedEquitableQuotient π Q)`. -/
theorem quantumWalk_neg_apply_eq_exp_symmetrizedEquitableQuotient {V k : Type*} [Fintype V]
    [DecidableEq V] [Fintype k] [DecidableEq k] {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : V → k} (hπ : Function.Surjective π) {Q : Matrix k k ℝ}
    (h : Matrix.IsEquitablePartition π Q (G.adjMatrix ℝ)) {u v : V}
    (hu : ∀ w, π w = π u → w = u) (hv : ∀ w, π w = π v → w = v) (t : ℝ) :
    G.quantumWalk (-t) u v =
      NormedSpace.exp
        ((-Complex.I * (t : ℂ)) • (Matrix.symmetrizedEquitableQuotient π Q).map Complex.ofRealHom)
        (π u) (π v) := by
  rw [quantumWalk_neg_apply_eq_exp_quotient h hu hv t,
    exp_smul_symmetrized_apply_eq hπ Q hu hv (-Complex.I * (t : ℂ))]

/-- **Quotient PST criterion at time `τ`** (`\label{pst-quotient}`): if `u` and `v` are singleton
cells of an equitable partition `π` with quotient `Q`, then `G` admits PST from `u` to `v` at `τ`
iff `u ≠ v`, `0 < τ`, and `‖exp ((-I * τ) • Q) (π u) (π v)‖ = 1`. -/
theorem hasPerfectStateTransferAt_iff_exp_quotient_norm_eq_one {V k : Type*} [Fintype V]
    [DecidableEq V] [Fintype k] [DecidableEq k] {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : V → k} {Q : Matrix k k ℝ} (h : Matrix.IsEquitablePartition π Q (G.adjMatrix ℝ))
    {u v : V} (hu : ∀ w, π w = π u → w = u) (hv : ∀ w, π w = π v → w = v) (τ : ℝ) :
    G.HasPerfectStateTransferAt u v τ ↔
      u ≠ v ∧ 0 < τ ∧
        ‖NormedSpace.exp ((-Complex.I * (τ : ℂ)) • Q.map Complex.ofRealHom) (π u) (π v)‖ = 1 := by
  rw [G.hasPerfectStateTransferAt_iff_norm_eq_one,
    ← quantumWalk_neg_apply_eq_exp_quotient h hu hv τ]
  have hrev : G.quantumWalk (-τ) u v = star (G.quantumWalk τ u v) := by
    have hc := congrArg (fun M : Matrix V V ℂ ↦ M u v) (G.quantumWalk_conjTranspose τ)
    simpa [Matrix.conjTranspose_apply, G.quantumWalk_apply_comm τ v u] using hc.symm
  rw [hrev, norm_star]

/-- **Quotient PST criterion** (`\label{pst-quotient}`): existence of PST between singleton cells
`u` and `v` of an equitable partition `π` with quotient `Q`. -/
theorem hasPerfectStateTransfer_iff_exp_quotient_norm_eq_one {V k : Type*} [Fintype V]
    [DecidableEq V] [Fintype k] [DecidableEq k] {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : V → k} {Q : Matrix k k ℝ} (h : Matrix.IsEquitablePartition π Q (G.adjMatrix ℝ))
    {u v : V} (hu : ∀ w, π w = π u → w = u) (hv : ∀ w, π w = π v → w = v) :
    G.HasPerfectStateTransfer u v ↔
      u ≠ v ∧ ∃ τ : ℝ, 0 < τ ∧
        ‖NormedSpace.exp ((-Complex.I * (τ : ℂ)) • Q.map Complex.ofRealHom) (π u) (π v)‖ = 1 := by
  simp only [G.hasPerfectStateTransfer_def, hasPerfectStateTransferAt_iff_exp_quotient_norm_eq_one
    h hu hv]
  exact ⟨fun ⟨τ, hne, hτ, hn⟩ ↦ ⟨hne, τ, hτ, hn⟩, fun ⟨hne, τ, hτ, hn⟩ ↦ ⟨τ, hne, hτ, hn⟩⟩

end PSTQuotient

/-! ### 5. Quotient-Free Eigenvector Orthogonality (`\label{equitable_parallel}`) -/

section EquitableParallel

/-- **Cell-sum vanishing (`\label{equitable_parallel}`)**: if `π` is an equitable partition of
`G.adjMatrix ℝ` with quotient matrix `Q`, `θ` is not a root of `Q.charpoly`, and `x` is a
`θ`-eigenvector of `G.adjMatrix ℝ`, then `x` sums to `0` on every cell of `π`. -/
theorem equitable_parallel {V k : Type*} [Fintype V] [Fintype k] [DecidableEq k]
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → k} {Q : Matrix k k ℝ}
    (h : Matrix.IsEquitablePartition π Q (G.adjMatrix ℝ)) {θ : ℝ}
    (hθ : ¬ Q.charpoly.IsRoot θ) {x : V → ℝ} (hx : G.adjMatrix ℝ *ᵥ x = θ • x) (c : k) :
    ∑ u ∈ Finset.univ.filter (fun u ↦ π u = c), x u = 0 := by
  let y : k → ℝ := fun b ↦ ∑ u ∈ Finset.univ.filter (fun u ↦ π u = b), x u
  have hy_eig : Qᵀ *ᵥ y = θ • y := by
    ext b
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul, y]
    calc
      ∑ a : k, Q a b * ∑ u ∈ Finset.univ.filter (fun u ↦ π u = a), x u
          = ∑ a : k, ∑ u ∈ Finset.univ.filter (fun u ↦ π u = a), Q (π u) b * x u :=
            Finset.sum_congr rfl fun a _ ↦ by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
      _ = ∑ u : V, Q (π u) b * x u :=
            Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset k))
              (fun u _ ↦ Finset.mem_univ (π u)) _
      _ = ∑ u : V, (∑ w ∈ Finset.univ.filter (fun w ↦ π w = b), G.adjMatrix ℝ u w) * x u :=
            Finset.sum_congr rfl fun u _ ↦ by rw [h u b]
      _ = ∑ w ∈ Finset.univ.filter (fun w ↦ π w = b), ∑ u : V, G.adjMatrix ℝ w u * x u := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm (f := fun u w ↦ G.adjMatrix ℝ u w * x u)]
            exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ by
              rw [G.isSymm_adjMatrix.apply w u]
      _ = ∑ w ∈ Finset.univ.filter (fun w ↦ π w = b), θ * x w :=
            Finset.sum_congr rfl fun w _ ↦ by
              simpa [Matrix.mulVec, dotProduct] using congrFun hx w
      _ = θ * ∑ w ∈ Finset.univ.filter (fun w ↦ π w = b), x w := by rw [Finset.mul_sum]
  by_contra hne
  have hy_ne : y ≠ 0 := Function.ne_iff.mpr ⟨c, hne⟩
  have hsub : (Qᵀ - θ • 1) *ᵥ y = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
    exact hy_eig
  have hdet0 : (Qᵀ - θ • 1).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hy_ne, hsub⟩
  have htrans : (θ • 1 - Q)ᵀ = θ • 1 - Qᵀ := by simp
  have hneg : Qᵀ - θ • 1 = -(θ • 1 - Q)ᵀ := by rw [htrans, neg_sub]
  have heval_eq : Q.charpoly.eval θ = (θ • 1 - Q).det := by
    rw [Matrix.eval_charpoly]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hneg, Matrix.det_neg, Matrix.det_transpose, ← heval_eq] at hdet0
  have heval0 : Q.charpoly.eval θ = 0 :=
    (mul_eq_zero.mp hdet0).resolve_left (pow_ne_zero _ (by norm_num))
  exact hθ heval0

/-- Any vector `m : V → ℝ` constant on fibers of an equitable partition `π` with quotient `Q`
is annihilated by `G.spectralProj θ` whenever `θ` is not a root of `Q.charpoly`. -/
theorem spectralProj_mulVec_eq_zero_of_const_fibers {V k : Type*} [Fintype V] [DecidableEq V]
    [Fintype k] [DecidableEq k] {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → k}
    {Q : Matrix k k ℝ} (h : Matrix.IsEquitablePartition π Q (G.adjMatrix ℝ)) {θ : ℝ}
    (hθ : ¬ Q.charpoly.IsRoot θ) {m : V → ℝ} (hm : ∀ u w : V, π u = π w → m u = m w) :
    G.spectralProj θ *ᵥ m = 0 := by
  let x : V → ℝ := G.spectralProj θ *ᵥ m
  have hx_eig : G.adjMatrix ℝ *ᵥ x = θ • x := G.spectralProj_mulVec_eq_smul θ m
  have hcell : ∀ c : k, ∑ u ∈ Finset.univ.filter (fun u ↦ π u = c), x u = 0 :=
    equitable_parallel h hθ hx_eig
  have hdot_mx : m ⬝ᵥ x = 0 := by
    calc
      m ⬝ᵥ x = ∑ u : V, m u * x u := rfl
      _ = ∑ c : k, ∑ u ∈ Finset.univ.filter (fun u ↦ π u = c), m u * x u :=
            (Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset k))
              (fun u _ ↦ Finset.mem_univ (π u)) _).symm
      _ = ∑ c : k, 0 := Finset.sum_congr rfl fun c _ ↦ by
            by_cases hne : (Finset.univ.filter (fun u : V ↦ π u = c)).Nonempty
            · obtain ⟨u₀, hu₀⟩ := hne
              have hc : π u₀ = c := (Finset.mem_filter.mp hu₀).2
              have hcongr :
                  ∑ u ∈ Finset.univ.filter (fun u ↦ π u = c), m u * x u =
                    ∑ u ∈ Finset.univ.filter (fun u ↦ π u = c), m u₀ * x u :=
                Finset.sum_congr rfl fun u hu ↦ by
                  rw [hm u u₀ ((Finset.mem_filter.mp hu).2.trans hc.symm)]
              rw [hcongr, ← Finset.mul_sum, hcell c, mul_zero]
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      _ = 0 := Finset.sum_const_zero
  have hdot_xx : x ⬝ᵥ x = 0 := by
    have hx_fix : G.spectralProj θ *ᵥ x = x := by
      simp only [x, Matrix.mulVec_mulVec, G.spectralProj_mul_self]
    have hcomm : m ⬝ᵥ (G.spectralProj θ *ᵥ x) = (m ᵥ* G.spectralProj θ) ⬝ᵥ x :=
      Matrix.dotProduct_mulVec m (G.spectralProj θ) x
    rw [hx_fix, hdot_mx, ← G.spectralProj_transpose θ, Matrix.vecMul_transpose] at hcomm
    exact hcomm.symm
  ext u
  have hsum : ∑ w : V, x w ^ 2 = 0 := by
    simpa [dotProduct, sq] using hdot_xx
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ sq_nonneg (x w)).mp
    hsum u (Finset.mem_univ u))

end EquitableParallel

/-! ### 6. Perron–Frobenius Vertex Support Positivity -/

section PerronSupport

/-- On any connected finite simple graph `G`, the Perron root `hA.isSymm.maxEigenvalue` belongs
to `G.eigenvalueSupport u` for every vertex `u : V`. -/
theorem maxEigenvalue_mem_eigenvalueSupport_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hA : (G.adjMatrix ℝ).IsHermitian) (u : V) :
    hA.isSymm.maxEigenvalue ∈ G.eigenvalueSupport u := by
  have hnonempty : Nonempty V := hG.nonempty
  obtain ⟨v, hv_pos, _, heig⟩ := hG.exists_pos_unit_eigenvector_adjSpectralRadius
  rw [SimpleGraph.adjSpectralRadius_eq_maxEigenvalue] at heig
  have hmax : (G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue = hA.isSymm.maxEigenvalue := rfl
  rw [hmax] at heig
  have hv_fix : G.spectralProj hA.isSymm.maxEigenvalue *ᵥ v = v :=
    G.spectralProj_mulVec_eq_self heig
  by_contra hnot
  have hzero : G.spectralProj hA.isSymm.maxEigenvalue *ᵥ Pi.single u 1 = 0 :=
    not_ne_iff.mp ((G.mem_eigenvalueSupport_iff u _).not.mp hnot)
  have hdot :=
    calc
      v u = v ⬝ᵥ Pi.single u (1 : ℝ) := by simp
      _ = (G.spectralProj hA.isSymm.maxEigenvalue *ᵥ v) ⬝ᵥ Pi.single u 1 := by rw [hv_fix]
      _ = Pi.single u (1 : ℝ) ⬝ᵥ (G.spectralProj hA.isSymm.maxEigenvalue *ᵥ v) :=
            dotProduct_comm _ _
      _ = (Pi.single u (1 : ℝ) ᵥ* G.spectralProj hA.isSymm.maxEigenvalue) ⬝ᵥ v :=
            Matrix.dotProduct_mulVec _ _ _
      _ = (Pi.single u (1 : ℝ) ᵥ* (G.spectralProj hA.isSymm.maxEigenvalue)ᵀ) ⬝ᵥ v := by
            rw [G.spectralProj_transpose]
      _ = (G.spectralProj hA.isSymm.maxEigenvalue *ᵥ Pi.single u 1) ⬝ᵥ v := by
            rw [Matrix.vecMul_transpose]
      _ = 0 := by rw [hzero, zero_dotProduct]
  exact (hv_pos u).ne' hdot

end PerronSupport

end Papers.arxiv_2605_00518
