module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, "Existence of stable
   Lur'e systems for which the O'Shea-Zames-Falb stability test fails", arXiv:2607.23599,
   https://arxiv.org/abs/2607.23599. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_23599/README.md.
-/

public import PaperLib.Optimization.Conic.StandardQuadratic.Basic

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Finite-Horizon O'Shea–Zames–Falb and Full-Block Multipliers

Formalization of finite-horizon multiplier cones, the copositive characterization of full-block
multipliers for similarly ordered unbiased sequences, the characterization of O'Shea–Zames–Falb
(OZF) multipliers as passivity multipliers, and the $2 \times 2$ counterexample separating
$\mathbb{S}_+^{4 \times 4} + \boldsymbol{\Pi}_{\mathrm{OZF}}^2$ from
$\boldsymbol{\Pi}_{\mathrm{SO}}^2$.

## Main declarations

- `IsDoublyHyperdominant`: doubly hyperdominant matrices $\mathcal{H}_N$.
- `simOrderedCone`: similarly ordered unbiased sequences $\mathcal{K}_{\mathrm{SO}}^N$.
- `fullBlockMultCone`: full-block multipliers $\boldsymbol{\Pi}_{\mathrm{SO}}^N$.
- `offDiagBlock`, `ozfMultCone`: OZF multipliers $\boldsymbol{\Pi}_{\mathrm{OZF}}^N$.
- `permDiffMat`, `permBlockMat`: permutation difference matrices $L_\sigma$ and block matrices
  $K_\sigma$.
- `simOrderedCone_eq_iUnion_permBlockMat`, `fullBlockMultCone_eq_copositive`: union-of-cones
  representation of $\mathcal{K}_{\mathrm{SO}}^N$ and copositive characterization of
  $\boldsymbol{\Pi}_{\mathrm{SO}}^N$.
- `ozfMultCone_eq_fullBlockMultCone_inter_offDiag`, `ozfMultCone_eq_fullBlockMultCone_inter`,
  `ozfMultCone_subset_fullBlockMultCone`, `posSemidef_add_ozfMultCone_subset_fullBlockMultCone`:
  passivity characterization and cone inclusions.
- `exampleSmallB`, `exampleSmallPi`, `exampleSmallPi_mem_fullBlockMultCone`,
  `exampleSmallPi_notMem_posSemidef_add_ozf`,
  `posSemidef_add_ozfMultCone_ssubset_fullBlockMultCone_two`: explicit $N = 2$ counterexample
  showing strictness of $\mathbb{S}_+^{4 \times 4} + \boldsymbol{\Pi}_{\mathrm{OZF}}^2 \subsetneq
  \boldsymbol{\Pi}_{\mathrm{SO}}^2$.

## Source correspondence

Corresponds to Section 2.1 (finite-horizon $\mathcal{H}_N$) and Section 3 of Andrey Kharitenko,
*Existence of stable Lur'e systems for which the O'Shea-Zames-Falb stability test fails*
(`arXiv:2607.23599`):
- Section 2.1, Eq. for $\mathcal{H}_N$: `IsDoublyHyperdominant`.
- Section 3, $\mathcal{K}_{\mathrm{SO}}^N$, $\boldsymbol{\Pi}_{\mathrm{SO}}^N$,
  $\boldsymbol{\Pi}_{\mathrm{OZF}}^N$: `simOrderedCone`, `fullBlockMultCone`, `offDiagBlock`,
  `ozfMultCone`.
- Section 3, Willems and Mancera–Safonov inclusions: `ozfMultCone_subset_fullBlockMultCone`,
  `ozfMultCone_eq_fullBlockMultCone_inter_offDiag`, `ozfMultCone_eq_fullBlockMultCone_inter`,
  `posSemidef_add_ozfMultCone_subset_fullBlockMultCone`.
- Section 3.1, Example `ex:counterexampleSmall`: `exampleSmallB`, `exampleSmallPi`,
  `exampleSmallPi_mem_fullBlockMultCone`, `exampleSmallPi_notMem_posSemidef_add_ozf`.
- Section 3.2, Eq. `eq:transformationMatrices` and Theorem `thm:descriptionFullBlock`:
  `permDiffMat`, `permBlockMat`, `simOrderedCone_eq_iUnion_permBlockMat`,
  `fullBlockMultCone_eq_copositive`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_23599

open scoped Matrix

/-! ### Doubly hyperdominant matrices and multiplier cones -/

section Definitions

/-- A real `N × N` matrix `M` is doubly hyperdominant if its row sums and column sums are
nonnegative and all off-diagonal entries are nonpositive. -/
def IsDoublyHyperdominant {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ i, 0 ≤ ∑ j, M i j) ∧ (∀ j, 0 ≤ ∑ i, M i j) ∧ (∀ i j, i ≠ j → M i j ≤ 0)

/-- Definitional unfolding of `IsDoublyHyperdominant`. -/
theorem isDoublyHyperdominant_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    IsDoublyHyperdominant M =
      ((∀ i, 0 ≤ ∑ j, M i j) ∧ (∀ j, 0 ≤ ∑ i, M i j) ∧ (∀ i j, i ≠ j → M i j ≤ 0)) :=
  rfl

/-- Characterization of `IsDoublyHyperdominant`. -/
@[simp, grind =]
theorem isDoublyHyperdominant_iff {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} :
    IsDoublyHyperdominant M ↔
      (∀ i, 0 ≤ ∑ j, M i j) ∧ (∀ j, 0 ≤ ∑ i, M i j) ∧ (∀ i j, i ≠ j → M i j ≤ 0) :=
  Iff.rfl

theorem IsDoublyHyperdominant.row_sum_nonneg {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsDoublyHyperdominant M) (i : Fin N) : 0 ≤ ∑ j, M i j := hM.1 i

theorem IsDoublyHyperdominant.col_sum_nonneg {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsDoublyHyperdominant M) (j : Fin N) : 0 ≤ ∑ i, M i j := hM.2.1 j

theorem IsDoublyHyperdominant.offDiag_nonpos {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsDoublyHyperdominant M) {i j : Fin N} (hij : i ≠ j) : M i j ≤ 0 := hM.2.2 i j hij

/-- Diagonal entries of a doubly hyperdominant matrix are nonnegative. -/
theorem IsDoublyHyperdominant.diag_nonneg {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsDoublyHyperdominant M) (i : Fin N) : 0 ≤ M i i := by
  have hrow := hM.row_sum_nonneg i
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ M i j) (Finset.mem_univ i)] at hrow
  have hoff : ∑ j ∈ Finset.univ.erase i, M i j ≤ 0 :=
    Finset.sum_nonpos fun j hj ↦ hM.offDiag_nonpos (Finset.ne_of_mem_erase hj).symm
  linarith

/-- The transpose of a doubly hyperdominant matrix is doubly hyperdominant. -/
theorem IsDoublyHyperdominant.transpose {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsDoublyHyperdominant M) : IsDoublyHyperdominant Mᵀ :=
  ⟨fun i ↦ by simpa [Matrix.transpose_apply] using hM.col_sum_nonneg i,
    fun j ↦ by simpa [Matrix.transpose_apply] using hM.row_sum_nonneg j,
    fun i j hij ↦ hM.offDiag_nonpos hij.symm⟩

/-- Transposing preserves double hyperdominance. -/
theorem isDoublyHyperdominant_transpose_iff {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} :
    IsDoublyHyperdominant Mᵀ ↔ IsDoublyHyperdominant M :=
  ⟨fun hM ↦ by simpa using hM.transpose, IsDoublyHyperdominant.transpose⟩

/-- The zero matrix is doubly hyperdominant. -/
theorem isDoublyHyperdominant_zero (N : ℕ) :
    IsDoublyHyperdominant (0 : Matrix (Fin N) (Fin N) ℝ) :=
  ⟨fun i ↦ by simp, fun j ↦ by simp, fun i j hij ↦ by simp⟩

/-- The sum of two doubly hyperdominant matrices is doubly hyperdominant. -/
theorem IsDoublyHyperdominant.add {N : ℕ} {M₁ M₂ : Matrix (Fin N) (Fin N) ℝ}
    (h₁ : IsDoublyHyperdominant M₁) (h₂ : IsDoublyHyperdominant M₂) :
    IsDoublyHyperdominant (M₁ + M₂) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · simpa [Finset.sum_add_distrib] using add_nonneg (h₁.row_sum_nonneg i) (h₂.row_sum_nonneg i)
  · simpa [Finset.sum_add_distrib] using add_nonneg (h₁.col_sum_nonneg j) (h₂.col_sum_nonneg j)
  · exact add_nonpos (h₁.offDiag_nonpos hij) (h₂.offDiag_nonpos hij)

/-- Scaling a doubly hyperdominant matrix by a nonnegative scalar preserves double
hyperdominance. -/
theorem IsDoublyHyperdominant.smul {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsDoublyHyperdominant M) {c : ℝ} (hc : 0 ≤ c) :
    IsDoublyHyperdominant (c • M) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · simpa [← Finset.mul_sum] using mul_nonneg hc (hM.row_sum_nonneg i)
  · simpa [← Finset.mul_sum] using mul_nonneg hc (hM.col_sum_nonneg j)
  · exact mul_nonpos_of_nonneg_of_nonpos hc (hM.offDiag_nonpos hij)

/-- The cone of similarly ordered and unbiased finite-horizon signal pairs
`(x, y) ∈ ℝ^N × ℝ^N`. -/
def simOrderedCone (N : ℕ) : Set (Fin N ⊕ Fin N → ℝ) :=
  {z | (∀ i j : Fin N,
      0 ≤ (z (Sum.inl i) - z (Sum.inl j)) * (z (Sum.inr i) - z (Sum.inr j))) ∧
    (∀ i : Fin N, 0 ≤ z (Sum.inl i) * z (Sum.inr i))}

/-- Definitional unfolding of `simOrderedCone`. -/
theorem simOrderedCone_def (N : ℕ) :
    simOrderedCone N = {z | (∀ i j : Fin N,
        0 ≤ (z (Sum.inl i) - z (Sum.inl j)) * (z (Sum.inr i) - z (Sum.inr j))) ∧
      (∀ i : Fin N, 0 ≤ z (Sum.inl i) * z (Sum.inr i))} := rfl

/-- Membership characterization for `simOrderedCone`. -/
@[simp, grind =]
theorem mem_simOrderedCone_iff {N : ℕ} {z : Fin N ⊕ Fin N → ℝ} :
    z ∈ simOrderedCone N ↔ (∀ i j : Fin N,
        0 ≤ (z (Sum.inl i) - z (Sum.inl j)) * (z (Sum.inr i) - z (Sum.inr j))) ∧
      (∀ i : Fin N, 0 ≤ z (Sum.inl i) * z (Sum.inr i)) := Iff.rfl

/-- Membership of `Sum.elim x y` in `simOrderedCone N`. -/
theorem sum_elim_mem_simOrderedCone_iff {N : ℕ} {x y : Fin N → ℝ} :
    Sum.elim x y ∈ simOrderedCone N ↔
      (∀ i j : Fin N, 0 ≤ (x i - x j) * (y i - y j)) ∧ (∀ i : Fin N, 0 ≤ x i * y i) := by
  simp [mem_simOrderedCone_iff]

/-- The zero vector belongs to `simOrderedCone N`. -/
theorem zero_mem_simOrderedCone (N : ℕ) : (0 : Fin N ⊕ Fin N → ℝ) ∈ simOrderedCone N :=
  ⟨fun i j ↦ by simp, fun i ↦ by simp⟩

/-- `simOrderedCone N` is closed under negation. -/
theorem neg_mem_simOrderedCone {N : ℕ} {z : Fin N ⊕ Fin N → ℝ} (hz : z ∈ simOrderedCone N) :
    -z ∈ simOrderedCone N := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · have h := hz.1 i j; simp only [Pi.neg_apply]; nlinarith
  · have h := hz.2 i; simp only [Pi.neg_apply]; nlinarith

/-- `simOrderedCone N` is closed under scalar multiplication by any real scalar. -/
theorem smul_mem_simOrderedCone {N : ℕ} (c : ℝ) {z : Fin N ⊕ Fin N → ℝ}
    (hz : z ∈ simOrderedCone N) : c • z ∈ simOrderedCone N := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · have hmul : (c * z (Sum.inl i) - c * z (Sum.inl j)) *
        (c * z (Sum.inr i) - c * z (Sum.inr j)) =
        c ^ 2 * ((z (Sum.inl i) - z (Sum.inl j)) * (z (Sum.inr i) - z (Sum.inr j))) := by ring
    simp only [Pi.smul_apply, smul_eq_mul]; rw [hmul]
    exact mul_nonneg (sq_nonneg c) (hz.1 i j)
  · have hmul : (c * z (Sum.inl i)) * (c * z (Sum.inr i)) =
        c ^ 2 * (z (Sum.inl i) * z (Sum.inr i)) := by ring
    simp only [Pi.smul_apply, smul_eq_mul]; rw [hmul]
    exact mul_nonneg (sq_nonneg c) (hz.2 i)

/-- The cone of symmetric finite-horizon full-block multipliers for `simOrderedCone N`. -/
def fullBlockMultCone (N : ℕ) : Set (Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :=
  {P | P.IsSymm ∧ ∀ z ∈ simOrderedCone N, 0 ≤ z ⬝ᵥ (P *ᵥ z)}

/-- Definitional unfolding of `fullBlockMultCone`. -/
theorem fullBlockMultCone_def (N : ℕ) :
    fullBlockMultCone N = {P | P.IsSymm ∧ ∀ z ∈ simOrderedCone N, 0 ≤ z ⬝ᵥ (P *ᵥ z)} := rfl

/-- Membership characterization for `fullBlockMultCone`. -/
@[simp, grind =]
theorem mem_fullBlockMultCone_iff {N : ℕ} {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ} :
    P ∈ fullBlockMultCone N ↔ P.IsSymm ∧ ∀ z ∈ simOrderedCone N, 0 ≤ z ⬝ᵥ (P *ᵥ z) := Iff.rfl

/-- The zero matrix belongs to `fullBlockMultCone N`. -/
theorem zero_mem_fullBlockMultCone (N : ℕ) :
    (0 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) ∈ fullBlockMultCone N :=
  ⟨Matrix.isSymm_zero, fun z hz ↦ by simp⟩

/-- `fullBlockMultCone N` is closed under addition. -/
theorem add_mem_fullBlockMultCone {N : ℕ}
    {P₁ P₂ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    (h₁ : P₁ ∈ fullBlockMultCone N) (h₂ : P₂ ∈ fullBlockMultCone N) :
    P₁ + P₂ ∈ fullBlockMultCone N := by
  refine ⟨h₁.1.add h₂.1, fun z hz ↦ ?_⟩
  simpa [Matrix.add_mulVec, dotProduct_add] using add_nonneg (h₁.2 z hz) (h₂.2 z hz)

/-- `fullBlockMultCone N` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_fullBlockMultCone {N : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ} (hP : P ∈ fullBlockMultCone N) :
    c • P ∈ fullBlockMultCone N := by
  refine ⟨hP.1.smul c, fun z hz ↦ ?_⟩
  simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using mul_nonneg hc (hP.2 z hz)

/-- Every real positive semidefinite matrix belongs to `fullBlockMultCone N`. -/
theorem posSemidef_mem_fullBlockMultCone {N : ℕ}
    {T : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ} (hT : T.PosSemidef) :
    T ∈ fullBlockMultCone N := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · ext i j
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hT.isHermitian i) j
  · simpa only [star_trivial] using hT.dotProduct_mulVec_nonneg z

/-- The symmetric off-diagonal block matrix `fromBlocks 0 Mᵀ M 0`. -/
def offDiagBlock {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 0 Mᵀ M 0

/-- Definitional unfolding of `offDiagBlock`. -/
theorem offDiagBlock_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    offDiagBlock M = Matrix.fromBlocks 0 Mᵀ M 0 := rfl

@[simp, grind =]
theorem offDiagBlock_apply₁₁ {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    offDiagBlock M (Sum.inl i) (Sum.inl j) = 0 := rfl

@[simp, grind =]
theorem offDiagBlock_apply₁₂ {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    offDiagBlock M (Sum.inl i) (Sum.inr j) = M j i := rfl

@[simp, grind =]
theorem offDiagBlock_apply₂₁ {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    offDiagBlock M (Sum.inr i) (Sum.inl j) = M i j := rfl

@[simp, grind =]
theorem offDiagBlock_apply₂₂ {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    offDiagBlock M (Sum.inr i) (Sum.inr j) = 0 := rfl

/-- `offDiagBlock M` is always symmetric. -/
theorem isSymm_offDiagBlock {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    (offDiagBlock M).IsSymm := by
  rw [Matrix.IsSymm, offDiagBlock_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_transpose]

/-- Quadratic form identity for `offDiagBlock M` on block vectors `Sum.elim x y`. -/
theorem dotProduct_offDiagBlock_mulVec {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (x y : Fin N → ℝ) :
    Sum.elim x y ⬝ᵥ (offDiagBlock M *ᵥ Sum.elim x y) = 2 * (y ⬝ᵥ (M *ᵥ x)) := by
  rw [offDiagBlock_def, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
  have hcross : x ⬝ᵥ (Mᵀ *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      dotProduct_comm]
  simp only [Matrix.zero_mulVec, zero_add, add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr]
  change x ⬝ᵥ (Mᵀ *ᵥ y) + y ⬝ᵥ (M *ᵥ x) = _
  rw [hcross]; ring

/-- The cone of finite-horizon O'Shea–Zames–Falb (OZF) multipliers. -/
def ozfMultCone (N : ℕ) : Set (Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :=
  {P | ∃ M : Matrix (Fin N) (Fin N) ℝ, IsDoublyHyperdominant M ∧ P = offDiagBlock M}

/-- Definitional unfolding of `ozfMultCone`. -/
theorem ozfMultCone_def (N : ℕ) :
    ozfMultCone N =
      {P | ∃ M : Matrix (Fin N) (Fin N) ℝ, IsDoublyHyperdominant M ∧ P = offDiagBlock M} := rfl

/-- Membership characterization for `ozfMultCone`. -/
@[simp, grind =]
theorem mem_ozfMultCone_iff {N : ℕ} {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ} :
    P ∈ ozfMultCone N ↔
      ∃ M : Matrix (Fin N) (Fin N) ℝ, IsDoublyHyperdominant M ∧ P = offDiagBlock M := Iff.rfl

/-- Characterization of `offDiagBlock M ∈ ozfMultCone N`. -/
theorem offDiagBlock_mem_ozfMultCone_iff {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} :
    offDiagBlock M ∈ ozfMultCone N ↔ IsDoublyHyperdominant M := by
  constructor
  · rintro ⟨M', hM', hEq⟩
    have hbl : M' = M := by simpa [offDiagBlock] using congrArg Matrix.toBlocks₂₁ hEq.symm
    exact hbl ▸ hM'
  · intro hM; exact ⟨M, hM, rfl⟩

/-- Every matrix in `ozfMultCone N` is symmetric. -/
theorem isSymm_of_mem_ozfMultCone {N : ℕ}
    {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ} (hP : P ∈ ozfMultCone N) : P.IsSymm := by
  rcases hP with ⟨M, hM, rfl⟩; exact isSymm_offDiagBlock M

end Definitions

/-! ### Permutation matrices and copositive characterization -/

section CopositiveCharacterization

/-- The `{ -1, 0, 1 }`-valued matrix `L_σ` associated with a permutation `σ` of `Fin (N + 1)`. -/
def permDiffMat {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i k ↦
    if (σ.symm (Fin.last N)).val < k.val + 1 ∧ k.val + 1 ≤ (σ.symm i.castSucc).val then 1
    else if (σ.symm i.castSucc).val < k.val + 1 ∧ k.val + 1 ≤ (σ.symm (Fin.last N)).val then -1
    else 0

/-- Definitional unfolding of `permDiffMat`. -/
theorem permDiffMat_def {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) :
    permDiffMat σ = Matrix.of fun i k ↦
      if (σ.symm (Fin.last N)).val < k.val + 1 ∧ k.val + 1 ≤ (σ.symm i.castSucc).val then 1
      else if (σ.symm i.castSucc).val < k.val + 1 ∧ k.val + 1 ≤ (σ.symm (Fin.last N)).val then -1
      else 0 := rfl

/-- Entrywise evaluation of `permDiffMat`. -/
@[simp, grind =]
theorem permDiffMat_apply {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) (i k : Fin N) :
    permDiffMat σ i k =
      if (σ.symm (Fin.last N)).val < k.val + 1 ∧ k.val + 1 ≤ (σ.symm i.castSucc).val then 1
      else if (σ.symm i.castSucc).val < k.val + 1 ∧ k.val + 1 ≤ (σ.symm (Fin.last N)).val then -1
      else 0 := rfl

/-- The block-diagonal transformation matrix `K_σ = diag(L_σ, L_σ)`. -/
def permBlockMat {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (permDiffMat σ) 0 0 (permDiffMat σ)

/-- Definitional unfolding of `permBlockMat`. -/
theorem permBlockMat_def {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) :
    permBlockMat σ = Matrix.fromBlocks (permDiffMat σ) 0 0 (permDiffMat σ) := rfl

/-- Action of `permBlockMat σ` on a block vector `Sum.elim u v`. -/
theorem permBlockMat_mulVec_elim {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) (u v : Fin N → ℝ) :
    permBlockMat σ *ᵥ Sum.elim u v = Sum.elim (permDiffMat σ *ᵥ u) (permDiffMat σ *ᵥ v) := by
  rw [permBlockMat_def, Matrix.fromBlocks_mulVec]; simp [Matrix.zero_mulVec]

private def extZero {N : ℕ} (x : Fin N → ℝ) (j : Fin (N + 1)) : ℝ :=
  if h : j.val < N then x ⟨j.val, h⟩ else 0

@[simp]
private lemma extZero_castSucc {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    extZero x i.castSucc = x i := by
  simp [extZero, Fin.is_lt]

@[simp]
private lemma extZero_last {N : ℕ} (x : Fin N → ℝ) :
    extZero x (Fin.last N) = 0 := by
  simp [extZero]

private def prefixSum {N : ℕ} (α : Fin N → ℝ) (m : Fin (N + 1)) : ℝ :=
  ∑ k : Fin N, if k.val < m.val then α k else 0

private lemma prefixSum_zero {N : ℕ} (α : Fin N → ℝ) : prefixSum α 0 = 0 := by
  simp [prefixSum]

private lemma prefixSum_succ {N : ℕ} (α : Fin N → ℝ) (m : Fin N) :
    prefixSum α m.succ = prefixSum α m.castSucc + α m := by
  rw [prefixSum, prefixSum]
  have hsplit : (∑ k : Fin N, if k.val < m.succ.val then α k else 0) =
      ∑ k : Fin N, ((if k.val < m.castSucc.val then α k else 0) +
        (if k = m then α k else 0)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    by_cases hkm : k = m
    · subst hkm
      rw [ite_eq_left (by rw [Fin.val_succ]; omega),
        ite_eq_right (by rw [Fin.val_castSucc]; omega), ite_eq_left rfl]
      ring
    · by_cases hlt : k.val < m.val
      · rw [ite_eq_left (by rw [Fin.val_succ]; omega),
          ite_eq_left (by rw [Fin.val_castSucc]; exact hlt), ite_eq_right hkm]
        ring
      · have hne : k.val ≠ m.val := Fin.val_ne_of_ne hkm
        rw [ite_eq_right (by rw [Fin.val_succ]; omega),
          ite_eq_right (by rw [Fin.val_castSucc]; exact hlt), ite_eq_right hkm]
        ring
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ m α]
  simp

private lemma monotone_of_castSucc_le_succ {N : ℕ} {f : Fin (N + 1) → ℝ}
    (hstep : ∀ k : Fin N, f k.castSucc ≤ f k.succ) : Monotone f := by
  have hdiff : ∀ d : ℕ, ∀ m₁ m₂ : Fin (N + 1), m₂.val = m₁.val + d → f m₁ ≤ f m₂ := by
    intro d
    induction d with
    | zero =>
      intro m₁ m₂ hm
      have heq : m₁ = m₂ := Fin.ext (by omega)
      subst heq
      exact le_rfl
    | succ d ih =>
      intro m₁ m₂ hm
      let k : Fin N := ⟨m₁.val + d, by omega⟩
      have hk1 : k.castSucc.val = m₁.val + d := rfl
      have hk2 : k.succ = m₂ := Fin.ext (by simp [k, hm]; omega)
      exact (ih m₁ k.castSucc hk1).trans (hk2 ▸ hstep k)
  intro m₁ m₂ hm
  exact hdiff (m₂.val - m₁.val) m₁ m₂ (by omega)

private lemma prefixSum_monotone {N : ℕ} {α : Fin N → ℝ} (hα : ∀ k, 0 ≤ α k) :
    Monotone (prefixSum α) :=
  monotone_of_castSucc_le_succ fun m ↦ by rw [prefixSum_succ]; linarith [hα m]

private lemma extZero_permDiffMat_mulVec_apply {N : ℕ} (σ : Equiv.Perm (Fin (N + 1)))
    (α : Fin N → ℝ) (m : Fin (N + 1)) :
    extZero (permDiffMat σ *ᵥ α) (σ m) =
      prefixSum α m - prefixSum α (σ.symm (Fin.last N)) := by
  cases hσm : σ m using Fin.lastCases with
  | last =>
    have hm : m = σ.symm (Fin.last N) := (Equiv.eq_symm_apply σ).mpr hσm
    subst hm
    simp
  | cast i =>
    have hm : m = σ.symm i.castSucc := (Equiv.eq_symm_apply σ).mpr hσm
    rw [extZero_castSucc, prefixSum, prefixSum, ← Finset.sum_sub_distrib]
    simp only [Matrix.mulVec, dotProduct, permDiffMat_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hm]
    by_cases h1 : k.val < (σ.symm i.castSucc).val <;>
      by_cases h2 : k.val < (σ.symm (Fin.last N)).val
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (by omega)]; ring
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (by omega), ite_eq_left (by omega)]; ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega), ite_eq_right (by omega)]; ring

private lemma monotone_extZero_permDiffMat_mulVec {N : ℕ} (σ : Equiv.Perm (Fin (N + 1)))
    {α : Fin N → ℝ} (hα : ∀ k, 0 ≤ α k) :
    Monotone (extZero (permDiffMat σ *ᵥ α) ∘ σ) := by
  intro m₁ m₂ hm
  simp only [Function.comp_apply, extZero_permDiffMat_mulVec_apply]
  exact sub_le_sub_right (prefixSum_monotone hα hm) _

private lemma permDiffMat_mulVec_of_monotone {N : ℕ} {σ : Equiv.Perm (Fin (N + 1))}
    {x : Fin N → ℝ} (hx : Monotone (extZero x ∘ σ)) :
    ∃ α : Fin N → ℝ, (∀ k, 0 ≤ α k) ∧ permDiffMat σ *ᵥ α = x := by
  let α : Fin N → ℝ := fun k ↦ extZero x (σ k.succ) - extZero x (σ k.castSucc)
  refine ⟨α, fun k ↦ sub_nonneg.mpr (hx (Fin.castSucc_le_succ k)), ?_⟩
  have hprefix : ∀ m : Fin (N + 1), prefixSum α m = extZero x (σ m) - extZero x (σ 0) := by
    intro m
    induction m using Fin.induction with
    | zero => simp [prefixSum_zero]
    | succ k ih =>
      rw [prefixSum_succ, ih]
      simp only [α]
      ring
  ext i
  have h0 := extZero_permDiffMat_mulVec_apply σ α (σ.symm i.castSucc)
  rw [Equiv.apply_symm_apply, extZero_castSucc, hprefix, hprefix,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, extZero_castSucc, extZero_last] at h0
  linarith

private lemma simOrderedCone_iff_exists_perm_monotone {N : ℕ} (x y : Fin N → ℝ) :
    Sum.elim x y ∈ simOrderedCone N ↔
      ∃ σ : Equiv.Perm (Fin (N + 1)),
        Monotone (extZero x ∘ σ) ∧ Monotone (extZero y ∘ σ) := by
  constructor
  · intro hxy
    rw [sum_elim_mem_simOrderedCone_iff] at hxy
    have hext : ∀ a b : Fin (N + 1),
        0 ≤ (extZero x a - extZero x b) * (extZero y a - extZero y b) := by
      intro a b
      cases a using Fin.lastCases with
      | last =>
        cases b using Fin.lastCases with
        | last => simp
        | cast j => simpa using hxy.2 j
      | cast i =>
        cases b using Fin.lastCases with
        | last => simpa using hxy.2 i
        | cast j => simpa using hxy.1 i j
    let f : Fin (N + 1) → ℝ ×ₗ ℝ := fun a ↦ toLex (extZero x a, extZero y a)
    let σ : Equiv.Perm (Fin (N + 1)) := Tuple.sort f
    have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
    refine ⟨σ, ?_, ?_⟩
    · intro k₁ k₂ hk
      rcases Prod.Lex.toLex_le_toLex.mp (hmono hk) with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
    · intro k₁ k₂ hk
      rcases Prod.Lex.toLex_le_toLex.mp (hmono hk) with hlt | ⟨_, hle⟩
      · have hprod := hext (σ k₁) (σ k₂)
        change extZero x (σ k₁) < extZero x (σ k₂) at hlt
        change extZero y (σ k₁) ≤ extZero y (σ k₂)
        nlinarith
      · exact hle
  · rintro ⟨σ, hx, hy⟩
    rw [sum_elim_mem_simOrderedCone_iff]
    have hext : ∀ a b : Fin (N + 1),
        0 ≤ (extZero x a - extZero x b) * (extZero y a - extZero y b) := by
      intro a b
      rcases le_total (σ.symm a) (σ.symm b) with hle | hle
      · have hxab : extZero x a ≤ extZero x b := by simpa using hx hle
        have hyab : extZero y a ≤ extZero y b := by simpa using hy hle
        nlinarith
      · have hxba : extZero x b ≤ extZero x a := by simpa using hx hle
        have hyba : extZero y b ≤ extZero y a := by simpa using hy hle
        nlinarith
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · simpa using hext i.castSucc j.castSucc
    · simpa using hext i.castSucc (Fin.last N)

/-- Representation of `simOrderedCone N` as the union of the images of the nonnegative orthant
under `permBlockMat σ` over all permutations `σ` of `Fin (N + 1)`. -/
theorem simOrderedCone_eq_iUnion_permBlockMat (N : ℕ) :
    simOrderedCone N =
      ⋃ σ : Equiv.Perm (Fin (N + 1)),
        {z | ∃ w : Fin N ⊕ Fin N → ℝ, (∀ i, 0 ≤ w i) ∧ z = permBlockMat σ *ᵥ w} := by
  ext z
  have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
    ext i
    cases i <;> rfl
  constructor
  · intro hz_mem
    rw [hz] at hz_mem
    obtain ⟨σ, hx, hy⟩ := (simOrderedCone_iff_exists_perm_monotone _ _).mp hz_mem
    obtain ⟨u, hu, hLu⟩ := permDiffMat_mulVec_of_monotone hx
    obtain ⟨v, hv, hLv⟩ := permDiffMat_mulVec_of_monotone hy
    refine Set.mem_iUnion.mpr ⟨σ, Sum.elim u v, ?_, ?_⟩
    · intro i
      cases i with
      | inl k => exact hu k
      | inr k => exact hv k
    · rw [permBlockMat_mulVec_elim, hLu, hLv, ← hz]
  · intro hz_mem
    rcases Set.mem_iUnion.mp hz_mem with ⟨σ, w, hw, rfl⟩
    have hw' : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by
      ext i
      cases i <;> rfl
    rw [hw', permBlockMat_mulVec_elim]
    exact (simOrderedCone_iff_exists_perm_monotone _ _).mpr
      ⟨σ, monotone_extZero_permDiffMat_mulVec σ fun i ↦ hw (Sum.inl i),
        monotone_extZero_permDiffMat_mulVec σ fun i ↦ hw (Sum.inr i)⟩

/-- Copositive characterization of `fullBlockMultCone N`. -/
theorem fullBlockMultCone_eq_copositive {N : ℕ}
    (P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :
    P ∈ fullBlockMultCone N ↔
      P.IsSymm ∧
        ∀ σ : Equiv.Perm (Fin (N + 1)),
          ((permBlockMat σ)ᵀ * P * permBlockMat σ).IsCopositive := by
  have hquad : ∀ (σ : Equiv.Perm (Fin (N + 1))) (w : Fin N ⊕ Fin N → ℝ),
      w ⬝ᵥ (((permBlockMat σ)ᵀ * P * permBlockMat σ) *ᵥ w) =
        (permBlockMat σ *ᵥ w) ⬝ᵥ (P *ᵥ (permBlockMat σ *ᵥ w)) := by
    intro σ w
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [mem_fullBlockMultCone_iff, simOrderedCone_eq_iUnion_permBlockMat]
  refine and_congr_right fun hsymm ↦ ?_
  constructor
  · intro hnonneg σ w hw
    rw [hquad]
    exact hnonneg (permBlockMat σ *ᵥ w) (Set.mem_iUnion.mpr ⟨σ, w, hw, rfl⟩)
  · intro hcop z hz
    rcases Set.mem_iUnion.mp hz with ⟨σ, w, hw, rfl⟩
    rw [← hquad]
    exact hcop σ w hw

end CopositiveCharacterization

/-! ### Passivity characterization and cone inclusions -/

section Inclusions

private lemma sum_disjoint_nonpos_of_isDoublyHyperdominant {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : IsDoublyHyperdominant M)
    {S T : Finset (Fin N)} (hdisj : Disjoint S T) :
    ∑ i ∈ S, ∑ j ∈ T, M i j ≤ 0 := by
  refine Finset.sum_nonpos fun i hi ↦ Finset.sum_nonpos fun j hj ↦ ?_
  exact hM.offDiag_nonpos fun heq ↦ Finset.disjoint_left.mp hdisj hi (heq ▸ hj)

private lemma sum_subset_nonneg_of_isDoublyHyperdominant {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : IsDoublyHyperdominant M)
    {S T : Finset (Fin N)} (hsub : S ⊆ T) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ T, M i j := by
  refine Finset.sum_nonneg fun i hi ↦ ?_
  have hsplit : (∑ j ∈ Finset.univ \ T, M i j) + ∑ j ∈ T, M i j = ∑ j : Fin N, M i j :=
    Finset.sum_sdiff (Finset.subset_univ T)
  have hcomp : ∑ j ∈ Finset.univ \ T, M i j ≤ 0 := by
    refine Finset.sum_nonpos fun j hj ↦ ?_
    have hij : i ≠ j := fun heq ↦ (Finset.mem_sdiff.mp hj).2 (hsub (heq ▸ hi))
    exact hM.offDiag_nonpos hij
  linarith [hM.row_sum_nonneg i]

private lemma sum_nested_nonneg_of_isDoublyHyperdominant {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : IsDoublyHyperdominant M)
    {S T : Finset (Fin N)} (hcomp : S ⊆ T ∨ T ⊆ S) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ T, M i j := by
  rcases hcomp with hST | hTS
  · exact sum_subset_nonneg_of_isDoublyHyperdominant hM hST
  · have hT := sum_subset_nonneg_of_isDoublyHyperdominant hM.transpose hTS
    rw [Finset.sum_comm (f := fun j i ↦ Mᵀ j i)] at hT
    simpa [Matrix.transpose_apply] using hT

private lemma entry_nonneg_mul_permDiffMat_of_isDoublyHyperdominant {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : IsDoublyHyperdominant M)
    (σ : Equiv.Perm (Fin (N + 1))) (k l : Fin N) :
    0 ≤ ((permDiffMat σ)ᵀ * M * permDiffMat σ) k l := by
  let p : Fin N → ℕ := fun i ↦ (σ.symm i.castSucc).val
  let p₀ : ℕ := (σ.symm (Fin.last N)).val
  have hmul : ((permDiffMat σ)ᵀ * M * permDiffMat σ) k l =
      ∑ i : Fin N, ∑ j : Fin N, permDiffMat σ i k * M i j * permDiffMat σ j l := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hge : ∀ {i r : Fin N}, p₀ ≤ r.val →
      permDiffMat σ i r = if r.val < p i then 1 else 0 := fun hr ↦ by
    simp only [permDiffMat_apply]
    split_ifs <;> dsimp only [p, p₀] at * <;> omega
  have hlt : ∀ {i r : Fin N}, r.val < p₀ →
      permDiffMat σ i r = if p i ≤ r.val then -1 else 0 := fun hr ↦ by
    simp only [permDiffMat_apply]
    split_ifs <;> dsimp only [p, p₀] at * <;> omega
  rw [hmul]
  rcases le_or_gt p₀ k.val with hk | hk <;> rcases le_or_gt p₀ l.val with hl | hl
  · let S := Finset.univ.filter (fun i : Fin N ↦ k.val < p i)
    let T := Finset.univ.filter (fun j : Fin N ↦ l.val < p j)
    have heq : (∑ i : Fin N, ∑ j : Fin N, permDiffMat σ i k * M i j * permDiffMat σ j l) =
        ∑ i ∈ S, ∑ j ∈ T, M i j := by
      simp only [S, T, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hge hk]
      by_cases hik : k.val < p i
      · simp only [hik, ite_true, one_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hge hl]; split_ifs <;> ring
      · simp [hik]
    rw [heq]
    refine sum_nested_nonneg_of_isDoublyHyperdominant hM ?_
    rcases le_total k.val l.val with hkl | hkl
    · exact Or.inr (Finset.monotone_filter_right _ fun j hj ↦ by omega)
    · exact Or.inl (Finset.monotone_filter_right _ fun j hj ↦ by omega)
  · let S := Finset.univ.filter (fun i : Fin N ↦ k.val < p i)
    let T := Finset.univ.filter (fun j : Fin N ↦ p j ≤ l.val)
    have heq : (∑ i : Fin N, ∑ j : Fin N, permDiffMat σ i k * M i j * permDiffMat σ j l) =
        -(∑ i ∈ S, ∑ j ∈ T, M i j) := by
      rw [← Finset.sum_neg_distrib]; simp only [S, T, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hge hk]
      by_cases hik : k.val < p i
      · simp only [hik, ite_true, one_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hlt hl]; split_ifs <;> ring
      · simp [hik]
    rw [heq, neg_nonneg]
    refine sum_disjoint_nonpos_of_isDoublyHyperdominant hM
      (Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_)
    have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2; omega
  · let S := Finset.univ.filter (fun i : Fin N ↦ p i ≤ k.val)
    let T := Finset.univ.filter (fun j : Fin N ↦ l.val < p j)
    have heq : (∑ i : Fin N, ∑ j : Fin N, permDiffMat σ i k * M i j * permDiffMat σ j l) =
        -(∑ i ∈ S, ∑ j ∈ T, M i j) := by
      rw [← Finset.sum_neg_distrib]; simp only [S, T, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hlt hk]
      by_cases hik : p i ≤ k.val
      · simp only [hik, ite_true, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hge hl]; split_ifs <;> ring
      · simp [hik]
    rw [heq, neg_nonneg]
    refine sum_disjoint_nonpos_of_isDoublyHyperdominant hM
      (Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_)
    have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2; omega
  · let S := Finset.univ.filter (fun i : Fin N ↦ p i ≤ k.val)
    let T := Finset.univ.filter (fun j : Fin N ↦ p j ≤ l.val)
    have heq : (∑ i : Fin N, ∑ j : Fin N, permDiffMat σ i k * M i j * permDiffMat σ j l) =
        ∑ i ∈ S, ∑ j ∈ T, M i j := by
      simp only [S, T, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hlt hk]
      by_cases hik : p i ≤ k.val
      · simp only [hik, ite_true]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hlt hl]; split_ifs <;> ring
      · simp [hik]
    rw [heq]
    refine sum_nested_nonneg_of_isDoublyHyperdominant hM ?_
    rcases le_total k.val l.val with hkl | hkl
    · exact Or.inl (Finset.monotone_filter_right _ fun j hj ↦ by omega)
    · exact Or.inr (Finset.monotone_filter_right _ fun j hj ↦ by omega)

/-- Passivity characterization of OZF multipliers: an off-diagonal symmetric block matrix
`offDiagBlock M` belongs to `fullBlockMultCone N` if and only if `M` is doubly hyperdominant. -/
theorem ozfMultCone_eq_fullBlockMultCone_inter_offDiag {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℝ) :
    offDiagBlock M ∈ fullBlockMultCone N ↔ IsDoublyHyperdominant M := by
  classical
  constructor
  · intro hmem
    have hquad : ∀ x y : Fin N → ℝ, Sum.elim x y ∈ simOrderedCone N →
        0 ≤ y ⬝ᵥ (M *ᵥ x) := fun x y hxy ↦ by
      have hnonneg := hmem.2 (Sum.elim x y) hxy
      rw [dotProduct_offDiagBlock_mulVec] at hnonneg
      linarith
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j hij ↦ ?_⟩
    · have hq := hquad (fun _ ↦ 1) (Pi.single i 1) ((sum_elim_mem_simOrderedCone_iff).mpr
        ⟨fun a b ↦ by simp, fun a ↦ by by_cases ha : a = i <;> simp [ha]⟩)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hq
    · have hq := hquad (Pi.single j 1) (fun _ ↦ 1) ((sum_elim_mem_simOrderedCone_iff).mpr
        ⟨fun a b ↦ by simp, fun a ↦ by by_cases ha : a = j <;> simp [ha]⟩)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hq
    · by_contra hpos
      push Not at hpos
      let C : ℝ := |M i i| + |M j j| + |M j i| + 1
      have hC : 1 ≤ C := by
        linarith [abs_nonneg (M i i), abs_nonneg (M j j), abs_nonneg (M j i)]
      let ε : ℝ := min 1 (M i j / (2 * C))
      have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hpos (by linarith))
      have hε_le_one : ε ≤ 1 := min_le_left _ _
      let x : Fin N → ℝ := fun a ↦ if a = i then ε else if a = j then -1 else 0
      let y : Fin N → ℝ := fun a ↦ if a = i then 1 else if a = j then -ε else 0
      have hxy : Sum.elim x y ∈ simOrderedCone N := by
        rw [sum_elim_mem_simOrderedCone_iff]
        refine ⟨fun a b ↦ ?_, fun a ↦ ?_⟩
        · dsimp only [x, y]
          by_cases hai : a = i <;> by_cases haj : a = j <;>
            by_cases hbi : b = i <;> by_cases hbj : b = j <;>
            simp [hai, haj, hbi, hbj, hij.symm] <;> nlinarith
        · dsimp only [x, y]
          by_cases hai : a = i <;> by_cases haj : a = j <;> simp [hai, haj, hij.symm] <;> nlinarith
      have hq := hquad x y hxy
      have hsum_x : ∀ a : Fin N, (M *ᵥ x) a = M a i * ε - M a j := fun a ↦ by
        rw [Matrix.mulVec, dotProduct]
        have hx_sup : ∀ b : Fin N, M a b * x b =
            (if b = i then M a i * ε else 0) + (if b = j then -M a j else 0) := fun b ↦ by
          dsimp only [x]
          by_cases hbi : b = i <;> by_cases hbj : b = j <;> simp [hbi, hbj, hij, hij.symm]
        simp only [hx_sup, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      have hdot : y ⬝ᵥ (M *ᵥ x) = -M i j + ε * M i i + ε * M j j - ε ^ 2 * M j i := by
        rw [dotProduct]
        have hy_sup : ∀ a : Fin N, y a * (M *ᵥ x) a =
            (if a = i then (M *ᵥ x) i else 0) + (if a = j then -ε * (M *ᵥ x) j else 0) :=
          fun a ↦ by
            dsimp only [y]
            by_cases hai : a = i <;> by_cases haj : a = j <;> simp [hai, haj, hij, hij.symm]
        rw [Finset.sum_congr rfl fun a ha ↦ hy_sup a]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hsum_x]
        ring
      rw [hdot] at hq
      have hεC : ε * C ≤ M i j / 2 := by
        have hCne : C ≠ 0 := by linarith
        calc ε * C ≤ (M i j / (2 * C)) * C :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
          _ = M i j / 2 := by field_simp
      have hsq : ε ^ 2 ≤ ε := by nlinarith
      have hm1 : ε * M i i ≤ ε * |M i i| := mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
      have hm2 : ε * M j j ≤ ε * |M j j| := mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
      have hm3 : ε ^ 2 * (-M j i) ≤ ε * |M j i| :=
        (mul_le_mul_of_nonneg_left (neg_le_abs _) (sq_nonneg ε)).trans
          (mul_le_mul_of_nonneg_right hsq (abs_nonneg _))
      have hstrict : ε * (|M i i| + |M j j| + |M j i|) < ε * C := by dsimp only [C]; nlinarith
      linarith
  · intro hM
    rw [fullBlockMultCone_eq_copositive]
    refine ⟨isSymm_offDiagBlock M, fun σ ↦
      PaperLib.Matrix.isCopositive_of_nonneg_entries fun a b ↦ ?_⟩
    have hprod : (permBlockMat σ)ᵀ * offDiagBlock M * permBlockMat σ =
        Matrix.fromBlocks 0 ((permDiffMat σ)ᵀ * Mᵀ * permDiffMat σ)
          ((permDiffMat σ)ᵀ * M * permDiffMat σ) 0 := by
      rw [permBlockMat_def, offDiagBlock_def, Matrix.fromBlocks_transpose,
        Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp
    rw [hprod]
    cases a with
    | inl i =>
      cases b with
      | inl j => simp
      | inr j =>
        simpa [Matrix.fromBlocks_apply₁₂] using
          entry_nonneg_mul_permDiffMat_of_isDoublyHyperdominant hM.transpose σ i j
    | inr i =>
      cases b with
      | inl j =>
        simpa [Matrix.fromBlocks_apply₂₁] using
          entry_nonneg_mul_permDiffMat_of_isDoublyHyperdominant hM σ i j
      | inr j => simp

/-- Set-level passivity characterization of OZF multipliers. -/
theorem ozfMultCone_eq_fullBlockMultCone_inter (N : ℕ) :
    ozfMultCone N = fullBlockMultCone N ∩ {P | ∃ M, P = offDiagBlock M} := by
  ext P
  constructor
  · rintro ⟨M, hM, rfl⟩
    exact ⟨(ozfMultCone_eq_fullBlockMultCone_inter_offDiag M).mpr hM, M, rfl⟩
  · rintro ⟨hP, M, rfl⟩
    exact ⟨M, (ozfMultCone_eq_fullBlockMultCone_inter_offDiag M).mp hP, rfl⟩

/-- Every OZF multiplier is a full-block multiplier for `simOrderedCone N`. -/
theorem ozfMultCone_subset_fullBlockMultCone (N : ℕ) :
    ozfMultCone N ⊆ fullBlockMultCone N := by
  intro P hP
  rw [ozfMultCone_eq_fullBlockMultCone_inter] at hP
  exact hP.1

/-- Sums of positive semidefinite matrices and OZF multipliers lie in `fullBlockMultCone N`. -/
theorem posSemidef_add_mem_fullBlockMultCone {N : ℕ}
    {T M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    (hT : T.PosSemidef) (hM : M ∈ ozfMultCone N) :
    T + M ∈ fullBlockMultCone N :=
  add_mem_fullBlockMultCone (posSemidef_mem_fullBlockMultCone hT)
    (ozfMultCone_subset_fullBlockMultCone N hM)

/-- Cone inclusion `{T + M | T ≥ 0, M ∈ ozfMultCone N} ⊆ fullBlockMultCone N`. -/
theorem posSemidef_add_ozfMultCone_subset_fullBlockMultCone (N : ℕ) :
    {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ |
      ∃ T M, T.PosSemidef ∧ M ∈ ozfMultCone N ∧ P = T + M} ⊆ fullBlockMultCone N := by
  rintro P ⟨T, M, hT, hM, rfl⟩
  exact posSemidef_add_mem_fullBlockMultCone hT hM

end Inclusions

/-! ### Elementary 2x2 counterexample -/

section CounterexampleSmall

/-- The `2 × 2` off-diagonal block `B` for the `N = 2` counterexample separating
`PosSemidef + ozfMultCone 2` from `fullBlockMultCone 2`. -/
noncomputable def exampleSmallB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
  | 0, 0 => 3 / 4
  | 0, 1 => 1
  | 1, 0 => -2
  | 1, 1 => 3 / 4

/-- Definitional unfolding of `exampleSmallB`. -/
theorem exampleSmallB_def : exampleSmallB = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 3 / 4 | 0, 1 => 1 | 1, 0 => -2 | 1, 1 => 3 / 4 := rfl

/-- The `4 × 4` block multiplier `P = [I, Bᵀ; B, I]` for the `N = 2` counterexample. -/
noncomputable def exampleSmallPi : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks 1 exampleSmallBᵀ exampleSmallB 1

/-- Definitional unfolding of `exampleSmallPi`. -/
theorem exampleSmallPi_def :
    exampleSmallPi = Matrix.fromBlocks 1 exampleSmallBᵀ exampleSmallB 1 := rfl

/-- `exampleSmallPi` is symmetric. -/
theorem isSymm_exampleSmallPi : exampleSmallPi.IsSymm := by
  rw [Matrix.IsSymm, exampleSmallPi_def, Matrix.fromBlocks_transpose, Matrix.transpose_one,
    Matrix.transpose_transpose]

private lemma dotProduct_exampleSmallPi_mulVec (x y : Fin 2 → ℝ) :
    Sum.elim x y ⬝ᵥ (exampleSmallPi *ᵥ Sum.elim x y) =
      (x 0) ^ 2 + (x 1) ^ 2 + (y 0) ^ 2 + (y 1) ^ 2 +
        2 * (y 0 * ((3 / 4 : ℝ) * x 0 + x 1) + y 1 * (-2 * x 0 + (3 / 4 : ℝ) * x 1)) := by
  rw [exampleSmallPi_def, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
  simp only [Matrix.one_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add]
  change (x ⬝ᵥ x + x ⬝ᵥ (exampleSmallBᵀ *ᵥ y)) + (y ⬝ᵥ (exampleSmallB *ᵥ x) + y ⬝ᵥ y) = _
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_two,
    exampleSmallB, Matrix.of_apply]
  norm_num; ring

private lemma exampleSmallPi_quad_nonneg_C1 {x y : Fin 2 → ℝ}
    (hx1 : 0 ≤ x 1) (hx01 : x 1 ≤ x 0) (hy1 : 0 ≤ y 1) (hy01 : y 1 ≤ y 0) :
    0 ≤ Sum.elim x y ⬝ᵥ (exampleSmallPi *ᵥ Sum.elim x y) := by
  rw [dotProduct_exampleSmallPi_mulVec]
  nlinarith [sq_nonneg (x 0 - x 1 - 5 / 4 * y 1), mul_nonneg hx1 (sub_nonneg.mpr hx01),
    mul_nonneg hx1 hy1, mul_nonneg hx1 (sub_nonneg.mpr hy01),
    mul_nonneg (sub_nonneg.mpr hx01) (sub_nonneg.mpr hy01), mul_nonneg hy1 (sub_nonneg.mpr hy01)]

private lemma exampleSmallPi_quad_nonneg_C2 {x y : Fin 2 → ℝ}
    (hx0 : 0 ≤ x 0) (hx01 : x 0 ≤ x 1) (hy0 : 0 ≤ y 0) (hy01 : y 0 ≤ y 1) :
    0 ≤ Sum.elim x y ⬝ᵥ (exampleSmallPi *ᵥ Sum.elim x y) := by
  rw [dotProduct_exampleSmallPi_mulVec]
  nlinarith [sq_nonneg (y 1 - y 0 - 5 / 4 * x 0), mul_nonneg hx0 (sub_nonneg.mpr hx01),
    mul_nonneg hx0 hy0, mul_nonneg (sub_nonneg.mpr hx01) hy0,
    mul_nonneg (sub_nonneg.mpr hx01) (sub_nonneg.mpr hy01), mul_nonneg hy0 (sub_nonneg.mpr hy01)]

private lemma exampleSmallPi_quad_nonneg_C3 {x y : Fin 2 → ℝ}
    (hx0 : x 0 ≤ 0) (hx1 : 0 ≤ x 1) (hy0 : y 0 ≤ 0) (hy1 : 0 ≤ y 1) :
    0 ≤ Sum.elim x y ⬝ᵥ (exampleSmallPi *ᵥ Sum.elim x y) := by
  rw [dotProduct_exampleSmallPi_mulVec]
  nlinarith [sq_nonneg (x 1 + y 0), mul_nonneg (neg_nonneg.mpr hx0) (neg_nonneg.mpr hy0),
    mul_nonneg (neg_nonneg.mpr hx0) hy1, mul_nonneg hx1 hy1]

/-- `exampleSmallPi` belongs to the full-block multiplier cone `fullBlockMultCone 2`. -/
theorem exampleSmallPi_mem_fullBlockMultCone : exampleSmallPi ∈ fullBlockMultCone 2 := by
  rw [mem_fullBlockMultCone_iff]
  refine ⟨isSymm_exampleSmallPi, fun z hz ↦ ?_⟩
  have hquad_neg : ∀ x y : Fin 2 → ℝ,
      Sum.elim (-x) (-y) ⬝ᵥ (exampleSmallPi *ᵥ Sum.elim (-x) (-y)) =
        Sum.elim x y ⬝ᵥ (exampleSmallPi *ᵥ Sum.elim x y) := fun x y ↦ by
    simp only [dotProduct_exampleSmallPi_mulVec, Pi.neg_apply]; ring
  have hz_elim : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext i; cases i <;> rfl
  rw [hz_elim]
  set x : Fin 2 → ℝ := z ∘ Sum.inl
  set y : Fin 2 → ℝ := z ∘ Sum.inr
  have hmem : Sum.elim x y ∈ simOrderedCone 2 := hz_elim ▸ hz
  rw [sum_elim_mem_simOrderedCone_iff] at hmem
  rcases mul_nonneg_iff.mp (hmem.2 0) with ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩ <;>
    rcases mul_nonneg_iff.mp (hmem.2 1) with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;>
    rcases mul_nonneg_iff.mp (hmem.1 0 1) with ⟨hx_sub, hy_sub⟩ | ⟨hx_sub, hy_sub⟩
  · exact exampleSmallPi_quad_nonneg_C1 hx1 (by linarith) hy1 (by linarith)
  · exact exampleSmallPi_quad_nonneg_C2 hx0 (by linarith) hy0 (by linarith)
  · rw [← hquad_neg]
    exact exampleSmallPi_quad_nonneg_C3 (neg_nonpos.mpr hx0) (neg_nonneg.mpr hx1)
      (neg_nonpos.mpr hy0) (neg_nonneg.mpr hy1)
  · exact exampleSmallPi_quad_nonneg_C1 (by linarith) (by linarith) (by linarith) (by linarith)
  · exact exampleSmallPi_quad_nonneg_C1 (by linarith) (by linarith) (by linarith) (by linarith)
  · exact exampleSmallPi_quad_nonneg_C3 hx0 hx1 hy0 hy1
  · rw [← hquad_neg]
    exact exampleSmallPi_quad_nonneg_C2 (neg_nonneg.mpr hx0) (by simp only [Pi.neg_apply]; linarith)
      (neg_nonneg.mpr hy0) (by simp only [Pi.neg_apply]; linarith)
  · rw [← hquad_neg]
    exact exampleSmallPi_quad_nonneg_C1 (neg_nonneg.mpr hx1) (by simp only [Pi.neg_apply]; linarith)
      (neg_nonneg.mpr hy1) (by simp only [Pi.neg_apply]; linarith)

/-- `exampleSmallPi` does not lie in the Minkowski sum of positive semidefinite matrices and
OZF multipliers. -/
theorem exampleSmallPi_notMem_posSemidef_add_ozf :
    ¬ ∃ T M, T.PosSemidef ∧ M ∈ ozfMultCone 2 ∧ exampleSmallPi = T + M := by
  classical
  rintro ⟨T, M_ozf, hT, hM_ozf, hEq⟩
  rcases hM_ozf with ⟨M, hM, rfl⟩
  let R : Matrix (Fin 2) (Fin 2) ℝ := exampleSmallB - M
  have hT_eq : T = Matrix.fromBlocks 1 Rᵀ R 1 := by
    have hsub : T = exampleSmallPi - offDiagBlock M := eq_sub_of_add_eq hEq.symm
    rw [hsub, exampleSmallPi_def, offDiagBlock_def]
    ext (i | i) (j | j) <;> simp [R, Matrix.fromBlocks]
  have hT_quad : ∀ p q : Fin 2 → ℝ, 0 ≤ p ⬝ᵥ p + q ⬝ᵥ q + 2 * (q ⬝ᵥ (R *ᵥ p)) := by
    intro p q
    have hnonneg := hT.dotProduct_mulVec_nonneg (Sum.elim p q)
    rw [star_trivial, hT_eq, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block] at hnonneg
    have hcross : p ⬝ᵥ (Rᵀ *ᵥ q) = q ⬝ᵥ (R *ᵥ p) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        dotProduct_comm]
    simp only [Matrix.one_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add] at hnonneg
    change 0 ≤ p ⬝ᵥ p + p ⬝ᵥ (Rᵀ *ᵥ q) + (q ⬝ᵥ (R *ᵥ p) + q ⬝ᵥ q) at hnonneg
    rw [hcross] at hnonneg
    linarith
  have hcol1 := hT_quad (Pi.single 1 (1 : ℝ)) (-(R *ᵥ Pi.single 1 (1 : ℝ)))
  have hrow1 := hT_quad (-(Rᵀ *ᵥ Pi.single 1 (1 : ℝ))) (Pi.single 1 (1 : ℝ))
  have hcross_row : Pi.single 1 (1 : ℝ) ⬝ᵥ (R *ᵥ -(Rᵀ *ᵥ Pi.single 1 (1 : ℝ))) =
      -((Rᵀ *ᵥ Pi.single 1 (1 : ℝ)) ⬝ᵥ (Rᵀ *ᵥ Pi.single 1 (1 : ℝ))) := by
    rw [Matrix.mulVec_neg, dotProduct_neg, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct_neg, neg_dotProduct, neg_neg, hcross_row] at hcol1 hrow1
  have hcol1_eval : (R *ᵥ Pi.single 1 (1 : ℝ)) ⬝ᵥ (R *ᵥ Pi.single 1 (1 : ℝ)) =
      (1 - M 0 1) ^ 2 + (3 / 4 - M 1 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.single_apply, Fin.isValue,
      R, Matrix.sub_apply, exampleSmallB, Matrix.of_apply]
    norm_num; ring
  have hrow1_eval : (Rᵀ *ᵥ Pi.single 1 (1 : ℝ)) ⬝ᵥ (Rᵀ *ᵥ Pi.single 1 (1 : ℝ)) =
      (-2 - M 1 0) ^ 2 + (3 / 4 - M 1 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_two,
      Pi.single_apply, Fin.isValue, R, Matrix.sub_apply, exampleSmallB, Matrix.of_apply]
    norm_num; ring
  have he1_dot : (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) ⬝ᵥ Pi.single 1 1 = 1 := by
    simp [dotProduct, Fin.sum_univ_two]
  rw [hcol1_eval, he1_dot] at hcol1
  rw [hrow1_eval, he1_dot] at hrow1
  have hM01_le : M 0 1 ≤ 0 := hM.offDiag_nonpos (by decide)
  have hM11_eq : M 1 1 = 3 / 4 := by nlinarith [sq_nonneg (3 / 4 - M 1 1)]
  have hrow1_sum : 0 ≤ M 1 0 + M 1 1 := by
    simpa [Fin.sum_univ_two] using hM.row_sum_nonneg 1
  nlinarith

/-- Strict inclusion `S_+^{4 × 4} + ozfMultCone 2 ⊂ fullBlockMultCone 2`. -/
theorem posSemidef_add_ozfMultCone_ssubset_fullBlockMultCone_two :
    {P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ |
        ∃ T M, T.PosSemidef ∧ M ∈ ozfMultCone 2 ∧ P = T + M} ⊂ fullBlockMultCone 2 :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨posSemidef_add_ozfMultCone_subset_fullBlockMultCone 2, fun hEq ↦ by
      have hmem : exampleSmallPi ∈
          {P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ |
            ∃ T M, T.PosSemidef ∧ M ∈ ozfMultCone 2 ∧ P = T + M} := by
        rw [hEq]
        exact exampleSmallPi_mem_fullBlockMultCone
      exact exampleSmallPi_notMem_posSemidef_add_ozf hmem⟩

end CounterexampleSmall

end Papers.arxiv_2607_23599
