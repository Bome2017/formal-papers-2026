module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiechen Huang, Hector R. Rodriguez,
   Dingcheng Yang, Zuochang Ye, Yibo Lin, Wenjian Yu, "AttentionCap: Transformer Based
   Capacitance Matrix Learning Toward Full-Chip Extraction", arXiv:2606.08161 (v1),
   https://arxiv.org/abs/2606.08161v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Interconnect Capacitance Matrices, Signless Laplacians, and Gram Representations

This module formalizes the electrostatic capacitance matrix preliminaries (Section 2.1) and the
Gram representation framework (Section 3.2) of *AttentionCap: Transformer Based Capacitance Matrix
Learning Toward Full-Chip Extraction* (`arXiv:2606.08161v1`):

1. **Charge-potential linear system, physical capacitance matrices, and resistor networks**:
   - The linear equation $\mathbf{q} = \mathbf{C}\mathbf{u}$ (`chargeVec`) relating conductor
     potentials $\mathbf{u} \in \mathbb{R}^n$ to induced charges $\mathbf{q} \in \mathbb{R}^n$,
     together with electrostatic energy $\frac{1}{2}\mathbf{u}^\top \mathbf{C}\mathbf{u}$
     (`electrostaticEnergy`).
   - Physical signed capacitance matrices (`IsSignedCapacitanceMatrix`): non-negative diagonal
     total capacitances $C_{ii} \ge 0$, non-positive off-diagonal coupling capacitances
     $C_{ij} \le 0$ ($i \ne j$), symmetry $C_{ij} = C_{ji}$, and zero row-sum
     $\sum_{j} C_{ij} = 0$.
   - Pairwise potential-difference quadratic-form identity
     $\mathbf{u}^\top \mathbf{C}\mathbf{u} =
       \frac{1}{2}\sum_{i}\sum_{j} (-C_{ij})(u_i - u_j)^2$
     and positive semi-definiteness (`IsSignedCapacitanceMatrix.posSemidef`).
   - Exact correspondence (`IsSignedCapacitanceMatrix.toResistorNetwork`,
     `IsSignedCapacitanceMatrix.toResistorNetwork_laplacianMatrix`,
     `isSignedCapacitanceMatrix_laplacianMatrix`) between physical signed capacitance matrices and
     Laplacian matrices `N.laplacianMatrix` of finite undirected resistor networks
     (`ElectricalNetwork.ResistorNetwork`) with conductances $g_{ij} = -C_{ij}$ ($i \ne j$).
2. **Signless Laplacian capacitance representation**:
   - Equivalent signless Laplacian matrices (`IsSignlessLaplacianMatrix`) where off-diagonal
     entries store non-negative coupling magnitudes $|C_{ij}| \ge 0$ and diagonal entries satisfy
     $C_{ii} = \sum_{j \ne i} C_{ij}$.
   - Involutive bijection (`toSignlessLaplacian`, `toSignedCapacitance`,
     `equivSignedSignlessLaplacian`) between signed capacitance matrices and signless Laplacian
     capacitance matrices.
   - Pairwise potential-sum quadratic-form identity
     $\mathbf{u}^\top \mathbf{C}\mathbf{u} =
       \frac{1}{2}\sum_{i}\sum_{j \ne i} C_{ij}(u_i + u_j)^2$
     and positive semi-definiteness (`IsSignlessLaplacianMatrix.posSemidef`).
3. **Gram representation theorem**:
   - Gram outer product $\mathbf{G}\mathbf{G}^\top$ (`gramMatrix`), equivalence with Mathlib's
     canonical `Matrix.gram ℝ` on `EuclideanSpace ℝ k` rows (`gramMatrix_eq_matrixGram`),
     entrywise Euclidean inner-product characterizations $(\mathbf{G}\mathbf{G}^\top)_{ij} =
     \langle \bm{g}_i, \bm{g}_j \rangle$ (`gramMatrix_apply_eq_dotProduct`,
     `gramMatrix_apply_eq_inner`), positive semi-definiteness (`posSemidef_gramMatrix`), and rank
     bound (`rank_gramMatrix_le`).
   - Exact rank-$n'$ Gram factorization (`gramFactor`, `gramMatrix_gramFactor`,
     `rank_gramFactor`, `exists_gram_representation`, `lemma_gram`, `lemma_gram_inner`,
     `exists_gram_representation_of_rank_le`): every positive semi-definite matrix
     $\mathbf{C} \in \mathbb{R}^{n \times n}$ admits a factor
     $\mathbf{G} \in \mathbb{R}^{n \times n'}$ with $n' = \mathrm{rank}(\mathbf{C}) \le n$ such
     that $\mathbf{C} = \mathbf{G}\mathbf{G}^\top$ and
     $C_{ij} = \langle \bm{g}_i, \bm{g}_j \rangle$ (both as row vectors in $\mathbb{R}^{n'}$ and
     as vectors $\bm{g}_i \in \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ n')$), and embeds
     into $\mathbb{R}^{n \times d}$ for any model dimension $d \ge \mathrm{rank}(\mathbf{C})$.
4. **Intended-domain non-vacuity witnesses**:
   - Explicit 2-conductor and 3-conductor interconnect capacitance matrices satisfying
     all physical and signless Laplacian properties with positive couplings, strictly positive
     total capacitances, `ResistorNetwork` Laplacian correspondence, and full rank
     $\mathrm{rank}(\mathbf{C}_3^+) = 3$.

## Main declarations

- `Papers.arxiv_2606_08161.chargeVec`, `Papers.arxiv_2606_08161.electrostaticEnergy`
- `Papers.arxiv_2606_08161.IsSignedCapacitanceMatrix`,
  `Papers.arxiv_2606_08161.IsSignedCapacitanceMatrix.diag_eq_sum_neg_offDiag`,
  `Papers.arxiv_2606_08161.IsSignedCapacitanceMatrix.dotProduct_mulVec_eq`,
  `Papers.arxiv_2606_08161.IsSignedCapacitanceMatrix.posSemidef`,
  `Papers.arxiv_2606_08161.IsSignedCapacitanceMatrix.toResistorNetwork`,
  `Papers.arxiv_2606_08161.IsSignedCapacitanceMatrix.toResistorNetwork_laplacianMatrix`,
  `Papers.arxiv_2606_08161.isSignedCapacitanceMatrix_laplacianMatrix`
- `Papers.arxiv_2606_08161.IsSignlessLaplacianMatrix`,
  `Papers.arxiv_2606_08161.toSignlessLaplacian`,
  `Papers.arxiv_2606_08161.toSignedCapacitance`,
  `Papers.arxiv_2606_08161.equivSignedSignlessLaplacian`,
  `Papers.arxiv_2606_08161.IsSignlessLaplacianMatrix.dotProduct_mulVec_eq`,
  `Papers.arxiv_2606_08161.IsSignlessLaplacianMatrix.posSemidef`
- `Papers.arxiv_2606_08161.gramMatrix`,
  `Papers.arxiv_2606_08161.gramMatrix_eq_matrixGram`,
  `Papers.arxiv_2606_08161.gramMatrix_apply_eq_dotProduct`,
  `Papers.arxiv_2606_08161.gramMatrix_apply_eq_inner`,
  `Papers.arxiv_2606_08161.posSemidef_gramMatrix`,
  `Papers.arxiv_2606_08161.gramFactor`,
  `Papers.arxiv_2606_08161.gramMatrix_gramFactor`,
  `Papers.arxiv_2606_08161.rank_gramFactor`,
  `Papers.arxiv_2606_08161.exists_gram_representation`,
  `Papers.arxiv_2606_08161.lemma_gram`,
  `Papers.arxiv_2606_08161.lemma_gram_inner`,
  `Papers.arxiv_2606_08161.exists_gram_representation_of_rank_le`

## Source correspondence

- `\label{sec:prelim_cap}` (`dac26_acm_v2_camera.tex`, lines 153–163):
  `chargeVec`, `IsSignedCapacitanceMatrix`, `IsSignedCapacitanceMatrix.toResistorNetwork`,
  `IsSignedCapacitanceMatrix.toResistorNetwork_laplacianMatrix`,
  `isSignedCapacitanceMatrix_laplacianMatrix`, `IsSignlessLaplacianMatrix`,
  `toSignlessLaplacian`, `toSignedCapacitance`, `IsSignedCapacitanceMatrix.posSemidef`,
  `IsSignlessLaplacianMatrix.posSemidef`.
- `\label{lemma:gram}` (`dac26_acm_v2_camera.tex`, lines 230–240):
  `gramMatrix`, `gramMatrix_eq_matrixGram`, `gramMatrix_apply_eq_dotProduct`,
  `gramMatrix_apply_eq_inner`, `gramFactor`, `gramMatrix_gramFactor`, `rank_gramFactor`,
  `exists_gram_representation`, `lemma_gram`, `lemma_gram_inner`,
  `exists_gram_representation_of_rank_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08161

open Matrix
open scoped Matrix

/-! ### 1. Charge-Potential Linear Equation and Physical Capacitance Matrices -/

section Preliminaries

variable {n : Type*}

/-- Charge vector $\mathbf{q} = \mathbf{C}\mathbf{u}$ induced on a system of conductors by
potentials $\mathbf{u}$ under capacitance matrix $\mathbf{C}$. -/
def chargeVec [Fintype n] (C : Matrix n n ℝ) (u : n → ℝ) : n → ℝ :=
  C *ᵥ u

lemma chargeVec_def [Fintype n] (C : Matrix n n ℝ) (u : n → ℝ) :
    chargeVec C u = C *ᵥ u := by rfl

@[simp, grind =]
lemma chargeVec_apply [Fintype n] (C : Matrix n n ℝ) (u : n → ℝ) (i : n) :
    chargeVec C u i = ∑ j : n, C i j * u j := by rfl

@[simp]
lemma chargeVec_zero [Fintype n] (C : Matrix n n ℝ) :
    chargeVec C 0 = 0 := by
  simp [chargeVec_def]

lemma chargeVec_add [Fintype n] (C : Matrix n n ℝ) (u v : n → ℝ) :
    chargeVec C (u + v) = chargeVec C u + chargeVec C v :=
  mulVec_add C u v

lemma chargeVec_smul [Fintype n] (C : Matrix n n ℝ) (c : ℝ) (u : n → ℝ) :
    chargeVec C (c • u) = c • chargeVec C u :=
  mulVec_smul C c u

/-- Electrostatic energy $\frac{1}{2}\mathbf{u}^\top \mathbf{C}\mathbf{u}$ stored in a conductor
system at potential vector $\mathbf{u}$. -/
noncomputable def electrostaticEnergy [Fintype n] (C : Matrix n n ℝ) (u : n → ℝ) : ℝ :=
  (u ⬝ᵥ (C *ᵥ u)) / 2

lemma electrostaticEnergy_def [Fintype n] (C : Matrix n n ℝ) (u : n → ℝ) :
    electrostaticEnergy C u = (u ⬝ᵥ (C *ᵥ u)) / 2 := by rfl

/-- Physical signed capacitance matrix predicate on $\mathbf{C} \in \mathbb{R}^{n \times n}$:
(1) sign property ($C_{ii} \ge 0$ and $C_{ij} \le 0$ for $i \ne j$),
(2) symmetry ($C_{ij} = C_{ji}$), and
(3) zero row-sum ($\sum_{j} C_{ij} = 0$). -/
structure IsSignedCapacitanceMatrix [Fintype n] (C : Matrix n n ℝ) : Prop where
  /-- Diagonal total capacitances are non-negative: $C_{ii} \ge 0$. -/
  diag_nonneg : ∀ i : n, 0 ≤ C i i
  /-- Off-diagonal coupling entries are non-positive: $C_{ij} \le 0$ for $i \ne j$. -/
  offDiag_nonpos : ∀ ⦃i j : n⦄, i ≠ j → C i j ≤ 0
  /-- Symmetry of mutual capacitance: $\mathbf{C}^\top = \mathbf{C}$. -/
  isSymm : C.IsSymm
  /-- Zero row-sum conservation law: $\sum_{j} C_{ij} = 0$. -/
  row_sum_zero : ∀ i : n, ∑ j : n, C i j = 0

lemma isSignedCapacitanceMatrix_iff [Fintype n] {C : Matrix n n ℝ} :
    IsSignedCapacitanceMatrix C ↔
      (∀ i : n, 0 ≤ C i i) ∧ (∀ ⦃i j : n⦄, i ≠ j → C i j ≤ 0) ∧
        C.IsSymm ∧ (∀ i : n, ∑ j : n, C i j = 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

namespace IsSignedCapacitanceMatrix

variable [Fintype n] {C : Matrix n n ℝ}

/-- Every signed capacitance matrix is Hermitian over $\mathbb{R}$. -/
theorem isHermitian (hC : IsSignedCapacitanceMatrix C) : C.IsHermitian :=
  isHermitian_iff_isSymm.mpr hC.isSymm

/-- Entrywise symmetry $C_{ij} = C_{ji}$ of a signed capacitance matrix. -/
theorem symm_apply (hC : IsSignedCapacitanceMatrix C) (i j : n) :
    C i j = C j i := by
  simpa only [transpose_apply] using congrFun (congrFun hC.isSymm j) i

/-- In a signed capacitance matrix, each diagonal total capacitance equals the negated sum of the
off-diagonal entries in its row: $C_{ii} = \sum_{j \ne i} (-C_{ij})$. -/
theorem diag_eq_sum_neg_offDiag [DecidableEq n] (hC : IsSignedCapacitanceMatrix C) (i : n) :
    C i i = ∑ j ∈ Finset.univ.erase i, (-C i j) := by
  have hsum := hC.row_sum_zero i
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ C i j) (Finset.mem_univ i)] at hsum
  rw [Finset.sum_neg_distrib]
  linarith

/-- In a signed capacitance matrix, each diagonal total capacitance equals the sum of the absolute
values of the off-diagonal coupling capacitances in its row:
$C_{ii} = \sum_{j \ne i} |C_{ij}|$. -/
theorem diag_eq_sum_abs_offDiag [DecidableEq n] (hC : IsSignedCapacitanceMatrix C) (i : n) :
    C i i = ∑ j ∈ Finset.univ.erase i, |C i j| := by
  rw [hC.diag_eq_sum_neg_offDiag i]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  rw [abs_of_nonpos (hC.offDiag_nonpos hji)]

/-- Quadratic-form identity for a signed capacitance matrix:
$\mathbf{u}^\top \mathbf{C}\mathbf{u} = \frac{1}{2}\sum_{i}\sum_{j} (-C_{ij})(u_i - u_j)^2$. -/
theorem dotProduct_mulVec_eq (hC : IsSignedCapacitanceMatrix C) (u : n → ℝ) :
    u ⬝ᵥ (C *ᵥ u) = (∑ i : n, ∑ j : n, (-C i j) * (u i - u j) ^ 2) / 2 := by
  have hquad : ∑ i : n, ∑ j : n, (-C i j) * (u i - u j) ^ 2 = 2 * (u ⬝ᵥ (C *ᵥ u)) := by
    have hexp : ∀ i j : n, (-C i j) * (u i - u j) ^ 2 =
        2 * (u i * (C i j * u j)) - C i j * u i ^ 2 - C i j * u j ^ 2 := by
      intro i j
      ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hrow1 : ∑ i : n, ∑ j : n, C i j * u i ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_mul, hC.row_sum_zero i, zero_mul]
    have hrow2 : ∑ i : n, ∑ j : n, C i j * u j ^ 2 = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hcol : ∑ i : n, C i j = 0 := by
        simpa only [hC.symm_apply _ j] using hC.row_sum_zero j
      rw [← Finset.sum_mul, hcol, zero_mul]
    have hdot : (∑ i : n, u i * ∑ j : n, C i j * u j) = u ⬝ᵥ (C *ᵥ u) := rfl
    rw [hrow1, hrow2, hdot]
    ring
  linarith

/-- Every signed physical capacitance matrix is positive semi-definite. -/
theorem posSemidef (hC : IsSignedCapacitanceMatrix C) : C.PosSemidef := by
  classical
  refine PosSemidef.of_dotProduct_mulVec_nonneg hC.isHermitian fun u ↦ ?_
  rw [star_trivial, hC.dotProduct_mulVec_eq u]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_) zero_le_two
  by_cases hij : i = j
  · subst hij
    simp
  · exact mul_nonneg (neg_nonneg.mpr (hC.offDiag_nonpos hij)) (sq_nonneg _)

/-- The electrostatic energy $\frac{1}{2}\mathbf{u}^\top \mathbf{C}\mathbf{u}$ of a signed
capacitance matrix is always non-negative. -/
theorem electrostaticEnergy_nonneg (hC : IsSignedCapacitanceMatrix C) (u : n → ℝ) :
    0 ≤ electrostaticEnergy C u :=
  div_nonneg (by simpa only [star_trivial] using hC.posSemidef.dotProduct_mulVec_nonneg u)
    zero_le_two

end IsSignedCapacitanceMatrix

/-! ### 2. Signless Laplacian Representation of Capacitance Matrices -/

/-- Signless Laplacian capacitance matrix predicate on $\mathbf{C} \in \mathbb{R}^{n \times n}$
where off-diagonal entries record non-negative coupling magnitudes $|C_{ij}| \ge 0$, $\mathbf{C}$
is symmetric, and each diagonal entry satisfies $C_{ii} = \sum_{j \ne i} C_{ij}$. -/
structure IsSignlessLaplacianMatrix [Fintype n] [DecidableEq n] (C : Matrix n n ℝ) : Prop where
  /-- Off-diagonal coupling magnitudes are non-negative: $C_{ij} \ge 0$ for $i \ne j$. -/
  offDiag_nonneg : ∀ ⦃i j : n⦄, i ≠ j → 0 ≤ C i j
  /-- Symmetry of coupling capacitance: $\mathbf{C}^\top = \mathbf{C}$. -/
  isSymm : C.IsSymm
  /-- Signless Laplacian diagonal sum law: $C_{ii} = \sum_{j \ne i} C_{ij}$. -/
  diag_eq_sum_offDiag : ∀ i : n, C i i = ∑ j ∈ Finset.univ.erase i, C i j

lemma isSignlessLaplacianMatrix_iff [Fintype n] [DecidableEq n] {C : Matrix n n ℝ} :
    IsSignlessLaplacianMatrix C ↔
      (∀ ⦃i j : n⦄, i ≠ j → 0 ≤ C i j) ∧ C.IsSymm ∧
        (∀ i : n, C i i = ∑ j ∈ Finset.univ.erase i, C i j) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

namespace IsSignlessLaplacianMatrix

variable [Fintype n] [DecidableEq n] {C : Matrix n n ℝ}

/-- Every signless Laplacian matrix has non-negative diagonal entries $C_{ii} \ge 0$. -/
theorem diag_nonneg (hC : IsSignlessLaplacianMatrix C) (i : n) : 0 ≤ C i i := by
  rw [hC.diag_eq_sum_offDiag i]
  exact Finset.sum_nonneg fun j hj ↦ hC.offDiag_nonneg (Finset.ne_of_mem_erase hj).symm

/-- Every entry of a signless Laplacian capacitance matrix is non-negative. -/
theorem entry_nonneg (hC : IsSignlessLaplacianMatrix C) (i j : n) : 0 ≤ C i j := by
  by_cases hij : i = j
  · subst hij
    exact hC.diag_nonneg i
  · exact hC.offDiag_nonneg hij

/-- Every signless Laplacian matrix is Hermitian over $\mathbb{R}$. -/
theorem isHermitian (hC : IsSignlessLaplacianMatrix C) : C.IsHermitian :=
  isHermitian_iff_isSymm.mpr hC.isSymm

/-- Entrywise symmetry $C_{ij} = C_{ji}$ of a signless Laplacian matrix. -/
theorem symm_apply (hC : IsSignlessLaplacianMatrix C) (i j : n) :
    C i j = C j i := by
  simpa only [transpose_apply] using congrFun (congrFun hC.isSymm j) i

/-- Row sum of a signless Laplacian matrix equals twice its diagonal entry:
$\sum_{j} C_{ij} = 2 C_{ii}$. -/
theorem row_sum_eq_two_mul_diag (hC : IsSignlessLaplacianMatrix C) (i : n) :
    ∑ j : n, C i j = 2 * C i i := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ C i j) (Finset.mem_univ i),
    ← hC.diag_eq_sum_offDiag i, two_mul]

/-- Quadratic-form identity for a signless Laplacian matrix:
$\mathbf{u}^\top \mathbf{C}\mathbf{u} = \frac{1}{2}\sum_{i}\sum_{j \ne i} C_{ij}(u_i + u_j)^2$. -/
theorem dotProduct_mulVec_eq (hC : IsSignlessLaplacianMatrix C) (u : n → ℝ) :
    u ⬝ᵥ (C *ᵥ u) =
      (∑ i : n, ∑ j ∈ Finset.univ.erase i, C i j * (u i + u j) ^ 2) / 2 := by
  have hquad :
      ∑ i : n, ∑ j ∈ Finset.univ.erase i, C i j * (u i + u j) ^ 2 =
        2 * (u ⬝ᵥ (C *ᵥ u)) := by
    have hsplit : ∀ i : n,
        ∑ j ∈ Finset.univ.erase i, C i j * (u i + u j) ^ 2 =
          (∑ j : n, C i j * (u i + u j) ^ 2) - C i i * (2 * u i) ^ 2 := by
      intro i
      have h := Finset.add_sum_erase Finset.univ (fun j ↦ C i j * (u i + u j) ^ 2)
        (Finset.mem_univ i)
      rw [← two_mul (u i)] at h
      linarith
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hexp : ∀ i j : n, C i j * (u i + u j) ^ 2 =
        C i j * u i ^ 2 + C i j * u j ^ 2 + 2 * (u i * (C i j * u j)) := by
      intro i j
      ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hrow1 : ∑ i : n, ∑ j : n, C i j * u i ^ 2 = ∑ i : n, 2 * C i i * u i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, hC.row_sum_eq_two_mul_diag i]
    have hrow2 : ∑ i : n, ∑ j : n, C i j * u j ^ 2 = ∑ j : n, 2 * C j j * u j ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcol : ∑ i : n, C i j = 2 * C j j := by
        simpa only [hC.symm_apply _ j] using hC.row_sum_eq_two_mul_diag j
      rw [← Finset.sum_mul, hcol]
    have hdiag : ∑ i : n, C i i * (2 * u i) ^ 2 =
        (∑ i : n, 2 * C i i * u i ^ 2) + (∑ i : n, 2 * C i i * u i ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hdot : (∑ i : n, u i * ∑ j : n, C i j * u j) = u ⬝ᵥ (C *ᵥ u) := rfl
    rw [hrow1, hrow2, hdiag, hdot]
    ring
  linarith

/-- Every signless Laplacian capacitance matrix is positive semi-definite. -/
theorem posSemidef (hC : IsSignlessLaplacianMatrix C) : C.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hC.isHermitian fun u ↦ ?_
  rw [star_trivial, hC.dotProduct_mulVec_eq u]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_) zero_le_two
  exact mul_nonneg (hC.offDiag_nonneg (Finset.ne_of_mem_erase hj).symm) (sq_nonneg _)

end IsSignlessLaplacianMatrix

/-- Convert a signed capacitance matrix to its signless Laplacian form by replacing off-diagonal
entries $C_{ij}$ ($i \ne j$) with $|C_{ij}|$ while preserving diagonal entries $C_{ii}$. -/
def toSignlessLaplacian [DecidableEq n] (C : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ if i = j then C i j else |C i j|

lemma toSignlessLaplacian_def [DecidableEq n] (C : Matrix n n ℝ) :
    toSignlessLaplacian C = Matrix.of fun i j ↦ if i = j then C i j else |C i j| := by rfl

@[simp, grind =]
lemma toSignlessLaplacian_apply_diag [DecidableEq n] (C : Matrix n n ℝ) (i : n) :
    toSignlessLaplacian C i i = C i i := by
  simp [toSignlessLaplacian_def]

@[simp, grind =]
lemma toSignlessLaplacian_apply_offDiag [DecidableEq n] (C : Matrix n n ℝ) {i j : n}
    (hij : i ≠ j) : toSignlessLaplacian C i j = |C i j| := by
  simp [toSignlessLaplacian_def, hij]

/-- Convert a signless Laplacian matrix back to signed capacitance form by negating off-diagonal
entries while preserving diagonal entries. -/
def toSignedCapacitance [DecidableEq n] (C : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ if i = j then C i j else -C i j

lemma toSignedCapacitance_def [DecidableEq n] (C : Matrix n n ℝ) :
    toSignedCapacitance C = Matrix.of fun i j ↦ if i = j then C i j else -C i j := by rfl

@[simp, grind =]
lemma toSignedCapacitance_apply_diag [DecidableEq n] (C : Matrix n n ℝ) (i : n) :
    toSignedCapacitance C i i = C i i := by
  simp [toSignedCapacitance_def]

@[simp, grind =]
lemma toSignedCapacitance_apply_offDiag [DecidableEq n] (C : Matrix n n ℝ) {i j : n}
    (hij : i ≠ j) : toSignedCapacitance C i j = -C i j := by
  simp [toSignedCapacitance_def, hij]

/-- `toSignedCapacitance` is a two-sided involution on matrices. -/
@[simp]
theorem toSignedCapacitance_involutive [DecidableEq n] (C : Matrix n n ℝ) :
    toSignedCapacitance (toSignedCapacitance C) = C := by
  ext i j
  by_cases hij : i = j <;> simp [toSignedCapacitance_def, hij]

/-- If $\mathbf{C}$ is a signed capacitance matrix, then `toSignlessLaplacian C` coincides with
`toSignedCapacitance C` and satisfies `IsSignlessLaplacianMatrix`. -/
theorem IsSignedCapacitanceMatrix.toSignlessLaplacian_eq [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : IsSignedCapacitanceMatrix C) :
    toSignlessLaplacian C = toSignedCapacitance C := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, abs_of_nonpos (hC.offDiag_nonpos hij)]

/-- Converting any signed capacitance matrix via `toSignlessLaplacian` yields a signless Laplacian
matrix. -/
theorem IsSignedCapacitanceMatrix.isSignlessLaplacianMatrix [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : IsSignedCapacitanceMatrix C) :
    IsSignlessLaplacianMatrix (toSignlessLaplacian C) where
  offDiag_nonneg i j hij := by
    rw [toSignlessLaplacian_apply_offDiag C hij]
    exact abs_nonneg _
  isSymm := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [toSignlessLaplacian_def, hij, hji, hC.symm_apply j i]
  diag_eq_sum_offDiag i := by
    rw [toSignlessLaplacian_apply_diag, hC.diag_eq_sum_abs_offDiag i]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [toSignlessLaplacian_apply_offDiag C hij]

/-- Converting any signless Laplacian matrix via `toSignedCapacitance` yields a signed capacitance
matrix. -/
theorem IsSignlessLaplacianMatrix.isSignedCapacitanceMatrix [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : IsSignlessLaplacianMatrix C) :
    IsSignedCapacitanceMatrix (toSignedCapacitance C) where
  diag_nonneg i := by
    rw [toSignedCapacitance_apply_diag]
    exact hC.diag_nonneg i
  offDiag_nonpos i j hij := by
    rw [toSignedCapacitance_apply_offDiag C hij]
    exact neg_nonpos.mpr (hC.offDiag_nonneg hij)
  isSymm := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [toSignedCapacitance_def, hij, hji, hC.symm_apply j i]
  row_sum_zero i := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ toSignedCapacitance C i j) (Finset.mem_univ i),
      toSignedCapacitance_apply_diag, hC.diag_eq_sum_offDiag i]
    have hsum : ∑ j ∈ Finset.univ.erase i, toSignedCapacitance C i j =
        -(∑ j ∈ Finset.univ.erase i, C i j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [toSignedCapacitance_apply_offDiag C (Finset.ne_of_mem_erase hj).symm]
    rw [hsum, add_neg_cancel]

/-- Canonical equivalence between signed physical capacitance matrices and signless Laplacian
capacitance matrices on a finite conductor set. -/
def equivSignedSignlessLaplacian [Fintype n] [DecidableEq n] :
    {C : Matrix n n ℝ // IsSignedCapacitanceMatrix C} ≃
      {C : Matrix n n ℝ // IsSignlessLaplacianMatrix C} where
  toFun C := ⟨toSignlessLaplacian C.1, C.2.isSignlessLaplacianMatrix⟩
  invFun C := ⟨toSignedCapacitance C.1, C.2.isSignedCapacitanceMatrix⟩
  left_inv C := by
    apply Subtype.ext
    dsimp only
    rw [C.2.toSignlessLaplacian_eq, toSignedCapacitance_involutive]
  right_inv C := by
    apply Subtype.ext
    ext i j
    dsimp only
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, abs_of_nonneg (C.2.offDiag_nonneg hij)]

@[simp]
lemma equivSignedSignlessLaplacian_apply [Fintype n] [DecidableEq n]
    (C : {C : Matrix n n ℝ // IsSignedCapacitanceMatrix C}) :
    (equivSignedSignlessLaplacian C).1 = toSignlessLaplacian C.1 := by rfl

@[simp]
lemma equivSignedSignlessLaplacian_symm_apply [Fintype n] [DecidableEq n]
    (C : {C : Matrix n n ℝ // IsSignlessLaplacianMatrix C}) :
    (equivSignedSignlessLaplacian.symm C).1 = toSignedCapacitance C.1 := by rfl

end Preliminaries

/-! ### 2b. Resistor Network Laplacian Correspondence -/

section ResistorNetworkBridge

variable {n : Type*}

/-- Canonical finite undirected `ElectricalNetwork.ResistorNetwork` associated with a physical
signed capacitance matrix $\mathbf{C}$ via pairwise mutual conductances $g_{ij} = -C_{ij}$
($i \ne j$) and zero self-conductance $g_{ii} = 0$. -/
def IsSignedCapacitanceMatrix.toResistorNetwork [Fintype n] [DecidableEq n]
    (C : Matrix n n ℝ) (hC : IsSignedCapacitanceMatrix C) :
    ElectricalNetwork.ResistorNetwork n where
  conductance i j := if i = j then 0 else -C i j
  conductance_nonneg i j := by
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, hC.offDiag_nonpos hij]
  conductance_symm i j := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij, hC.symm_apply i j]
  conductance_self i := by simp

@[simp, grind =]
lemma IsSignedCapacitanceMatrix.toResistorNetwork_conductance [Fintype n] [DecidableEq n]
    (C : Matrix n n ℝ) (hC : IsSignedCapacitanceMatrix C) (i j : n) :
    (hC.toResistorNetwork).conductance i j = if i = j then 0 else -C i j := by rfl

/-- The graph Laplacian matrix of `hC.toResistorNetwork` recovers the signed capacitance matrix
$\mathbf{C}$ identically. -/
theorem IsSignedCapacitanceMatrix.toResistorNetwork_laplacianMatrix [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : IsSignedCapacitanceMatrix C) :
    (hC.toResistorNetwork).laplacianMatrix = C := by
  ext i j
  rw [ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hC.diag_eq_sum_neg_offDiag i,
      ← Finset.add_sum_erase Finset.univ
        (fun k ↦ (hC.toResistorNetwork).conductance i k) (Finset.mem_univ i),
      IsSignedCapacitanceMatrix.toResistorNetwork_conductance,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [IsSignedCapacitanceMatrix.toResistorNetwork_conductance,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hk))]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
      IsSignedCapacitanceMatrix.toResistorNetwork_conductance,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hij), neg_neg]

/-- Conversely, the graph Laplacian matrix `N.laplacianMatrix` of any finite undirected
`ElectricalNetwork.ResistorNetwork` satisfies `IsSignedCapacitanceMatrix`. -/
theorem isSignedCapacitanceMatrix_laplacianMatrix [Fintype n] [DecidableEq n]
    (N : ElectricalNetwork.ResistorNetwork n) :
    IsSignedCapacitanceMatrix N.laplacianMatrix where
  diag_nonneg i := by
    rw [N.laplacianMatrix_apply_diag]
    exact Finset.sum_nonneg fun k _ ↦ N.conductance_nonneg i k
  offDiag_nonpos i j hij := by
    rw [N.laplacianMatrix_apply_ne hij]
    exact neg_nonpos.mpr (N.conductance_nonneg i j)
  isSymm := N.laplacianMatrix_transpose
  row_sum_zero i := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      N.laplacianMatrix_apply_diag]
    have hself : ∑ k : n, N.conductance i k =
        ∑ k ∈ Finset.univ.erase i, N.conductance i k := by
      rw [← Finset.add_sum_erase Finset.univ (N.conductance i) (Finset.mem_univ i),
        N.conductance_self, zero_add]
    have hoff : ∑ j ∈ Finset.univ.erase i, N.laplacianMatrix i j =
        -(∑ j ∈ Finset.univ.erase i, N.conductance i j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact N.laplacianMatrix_apply_ne (Finset.ne_of_mem_erase hj).symm
    rw [hself, hoff, add_neg_cancel]

end ResistorNetworkBridge

/-! ### 3. Gram Representation Learning Framework (Section 3.2, Lemma 3.1) -/

section GramRepresentation

variable {n k : Type*}

/-- Gram matrix $\mathbf{G}\mathbf{G}^\top \in \mathbb{R}^{n \times n}$ associated with a Gram
representation matrix $\mathbf{G} \in \mathbb{R}^{n \times k}$ whose row vectors are
$\bm{g}_i \in \mathbb{R}^{1 \times k}$. -/
def gramMatrix [Fintype k] (G : Matrix n k ℝ) : Matrix n n ℝ :=
  G * Gᵀ

lemma gramMatrix_def [Fintype k] (G : Matrix n k ℝ) :
    gramMatrix G = G * Gᵀ := by rfl

/-- Entry $(i, j)$ of the Gram matrix $\mathbf{G}\mathbf{G}^\top$ equals the Euclidean dot product
$\langle \bm{g}_i, \bm{g}_j \rangle$ of row vectors $\bm{g}_i$ and $\bm{g}_j$. -/
@[simp, grind =]
theorem gramMatrix_apply_eq_dotProduct [Fintype k] (G : Matrix n k ℝ) (i j : n) :
    gramMatrix G i j = G i ⬝ᵥ G j := by
  rw [gramMatrix_def, Matrix.mul_apply, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [transpose_apply]

/-- Entry $(i, j)$ of the Gram matrix $\mathbf{G}\mathbf{G}^\top$ equals the canonical
`EuclideanSpace` inner product $\langle \bm{g}_i, \bm{g}_j \rangle$ of its row vectors. -/
theorem gramMatrix_apply_eq_inner [Fintype k] (G : Matrix n k ℝ) (i j : n) :
    gramMatrix G i j =
      @inner ℝ (EuclideanSpace ℝ k) _ (WithLp.toLp 2 (G i)) (WithLp.toLp 2 (G j)) := by
  rw [gramMatrix_apply_eq_dotProduct, PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [mul_comm]

/-- The paper's Gram matrix $\mathbf{G}\mathbf{G}^\top$ coincides with Mathlib's canonical
`Matrix.gram ℝ` applied to the row vectors of $\mathbf{G}$ embedded in `EuclideanSpace ℝ k`. -/
theorem gramMatrix_eq_matrixGram [Fintype k] (G : Matrix n k ℝ) :
    gramMatrix G = Matrix.gram ℝ (fun i : n ↦ WithLp.toLp 2 (G i)) := by
  ext i j
  rw [Matrix.gram_apply, gramMatrix_apply_eq_inner]

/-- Every Gram matrix $\mathbf{G}\mathbf{G}^\top$ is symmetric. -/
theorem isSymm_gramMatrix [Fintype k] (G : Matrix n k ℝ) :
    (gramMatrix G).IsSymm := by
  ext i j
  rw [transpose_apply, gramMatrix_apply_eq_dotProduct, gramMatrix_apply_eq_dotProduct,
    dotProduct_comm]

/-- Every Gram matrix $\mathbf{G}\mathbf{G}^\top$ is positive semi-definite. -/
theorem posSemidef_gramMatrix [Finite n] [Fintype k] (G : Matrix n k ℝ) :
    (gramMatrix G).PosSemidef := by
  cases nonempty_fintype n
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_gramMatrix G)) fun x ↦ ?_
  rw [star_trivial, gramMatrix_def, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  exact Finset.sum_nonneg fun r _ ↦ mul_self_nonneg _

/-- The rank of a Gram matrix $\mathbf{G}\mathbf{G}^\top$ is at most the inner embedding dimension
$|k|$. -/
theorem rank_gramMatrix_le [Fintype n] [Fintype k] (G : Matrix n k ℝ) :
    (gramMatrix G).rank ≤ Fintype.card k :=
  (rank_mul_le_left G Gᵀ).trans (rank_le_card_width G)

/-- Canonical full-column-rank Gram factor
$\mathbf{G} \in \mathbb{R}^{n \times \mathrm{rank}(\mathbf{C})}$ of a positive semi-definite
matrix $\mathbf{C} \in \mathbb{R}^{n \times n}$, constructed by scaling the unitary columns
corresponding to the $\mathrm{rank}(\mathbf{C})$ non-zero eigenvalues of $\mathbf{C}$ by the
square roots of their eigenvalues. -/
noncomputable def gramFactor [Fintype n] {C : Matrix n n ℝ}
    (hC : C.PosSemidef) : Matrix n (Fin C.rank) ℝ := by
  classical
  let e : {i : n // hC.1.eigenvalues i ≠ 0} ≃ Fin C.rank :=
    Fintype.equivOfCardEq (by rw [← hC.1.rank_eq_card_non_zero_eigs, Fintype.card_fin])
  exact Matrix.of fun i r ↦
    (hC.1.eigenvectorUnitary : Matrix n n ℝ) i (e.symm r).1 *
      Real.sqrt (hC.1.eigenvalues (e.symm r).1)

/-- The canonical Gram factor `gramFactor hC` satisfies
$\mathbf{C} = \mathbf{G}\mathbf{G}^\top$. -/
theorem gramMatrix_gramFactor [Fintype n] {C : Matrix n n ℝ}
    (hC : C.PosSemidef) :
    gramMatrix (gramFactor hC) = C := by
  classical
  let e : {i : n // hC.1.eigenvalues i ≠ 0} ≃ Fin C.rank :=
    Fintype.equivOfCardEq (by rw [← hC.1.rank_eq_card_non_zero_eigs, Fintype.card_fin])
  obtain ⟨U, hU⟩ : ∃ U : n → n → ℝ,
      ∀ a b, (hC.1.eigenvectorUnitary : Matrix n n ℝ) a b = U a b :=
    ⟨fun a b ↦ (hC.1.eigenvectorUnitary : Matrix n n ℝ) a b, fun _ _ ↦ rfl⟩
  ext i j
  have hspec : C i j = ∑ k : n, U i k * hC.1.eigenvalues k * U j k := by
    have h := congrFun (congrFun hC.1.spectral_theorem i) j
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      transpose_apply, hU i k, hU j k]
    rfl
  have hgram :
      gramMatrix (gramFactor hC) i j =
        ∑ r : Fin C.rank,
          (U i (e.symm r).1 * Real.sqrt (hC.1.eigenvalues (e.symm r).1)) *
            (U j (e.symm r).1 * Real.sqrt (hC.1.eigenvalues (e.symm r).1)) := by
    rw [gramMatrix_apply_eq_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← hU i (e.symm r).1, ← hU j (e.symm r).1]
    rfl
  have hreidx :
      (∑ r : Fin C.rank,
        (U i (e.symm r).1 * Real.sqrt (hC.1.eigenvalues (e.symm r).1)) *
          (U j (e.symm r).1 * Real.sqrt (hC.1.eigenvalues (e.symm r).1))) =
        ∑ k : {i : n // hC.1.eigenvalues i ≠ 0},
          (U i k.1 * Real.sqrt (hC.1.eigenvalues k.1)) *
            (U j k.1 * Real.sqrt (hC.1.eigenvalues k.1)) :=
    Equiv.sum_comp e.symm fun k ↦
      (U i k.1 * Real.sqrt (hC.1.eigenvalues k.1)) *
        (U j k.1 * Real.sqrt (hC.1.eigenvalues k.1))
  have hsum :
      (∑ k : {i : n // hC.1.eigenvalues i ≠ 0},
        (U i k.1 * Real.sqrt (hC.1.eigenvalues k.1)) *
          (U j k.1 * Real.sqrt (hC.1.eigenvalues k.1))) =
        ∑ k : n, U i k * hC.1.eigenvalues k * U j k := by
    have hsq :
        (∑ k : {i : n // hC.1.eigenvalues i ≠ 0},
          (U i k.1 * Real.sqrt (hC.1.eigenvalues k.1)) *
            (U j k.1 * Real.sqrt (hC.1.eigenvalues k.1))) =
          ∑ k : {i : n // hC.1.eigenvalues i ≠ 0},
            U i k.1 * hC.1.eigenvalues k.1 * U j k.1 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hnonneg : 0 ≤ hC.1.eigenvalues k.1 := hC.eigenvalues_nonneg k.1
      calc
        (U i k.1 * Real.sqrt (hC.1.eigenvalues k.1)) *
            (U j k.1 * Real.sqrt (hC.1.eigenvalues k.1))
          = U i k.1 * (Real.sqrt (hC.1.eigenvalues k.1) *
              Real.sqrt (hC.1.eigenvalues k.1)) * U j k.1 := by ring
        _ = U i k.1 * hC.1.eigenvalues k.1 * U j k.1 := by
            rw [Real.mul_self_sqrt hnonneg]
    have hsub :
        (∑ k : {i : n // hC.1.eigenvalues i ≠ 0},
          U i k.1 * hC.1.eigenvalues k.1 * U j k.1) =
          ∑ k ∈ Finset.univ.filter (fun k : n ↦ hC.1.eigenvalues k ≠ 0),
            U i k * hC.1.eigenvalues k * U j k :=
      (Finset.sum_subtype (Finset.univ.filter fun k : n ↦ hC.1.eigenvalues k ≠ 0)
        (fun _ ↦ Finset.mem_filter_univ _) (fun k ↦ U i k * hC.1.eigenvalues k * U j k)).symm
    have hfilt :
        (∑ k ∈ Finset.univ.filter (fun k : n ↦ hC.1.eigenvalues k ≠ 0),
          U i k * hC.1.eigenvalues k * U j k) =
          ∑ k : n, U i k * hC.1.eigenvalues k * U j k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : hC.1.eigenvalues k ≠ 0
      · simp [hk]
      · push Not at hk
        simp [hk]
    exact (hsq.trans hsub).trans hfilt
  exact ((hgram.trans hreidx).trans hsum).trans hspec.symm

/-- Entrywise inner-product identity for `gramFactor hC`:
$C_{ij} = \langle \bm{g}_i, \bm{g}_j \rangle$ for all $i, j$. -/
theorem dotProduct_gramFactor [Fintype n] {C : Matrix n n ℝ}
    (hC : C.PosSemidef) (i j : n) :
    gramFactor hC i ⬝ᵥ gramFactor hC j = C i j := by
  rw [← gramMatrix_apply_eq_dotProduct, gramMatrix_gramFactor hC]

/-- The canonical Gram factor `gramFactor hC` has rank equal to $\mathrm{rank}(\mathbf{C})$. -/
theorem rank_gramFactor [Fintype n] {C : Matrix n n ℝ}
    (hC : C.PosSemidef) :
    (gramFactor hC).rank = C.rank := by
  apply le_antisymm
  · simpa using rank_le_card_width (gramFactor hC)
  · conv_lhs => rw [← gramMatrix_gramFactor hC]
    exact rank_mul_le_left (gramFactor hC) (gramFactor hC)ᵀ

/-- **Gram Representation Lemma** (on arbitrary finite index type `n`): for any positive
semi-definite matrix $\mathbf{C} \in \mathbb{R}^{n \times n}$, there exists
$\mathbf{G} \in \mathbb{R}^{n \times n'}$ where $n' = \mathrm{rank}(\mathbf{C}) \le |n|$ such that
$\mathbf{C} = \mathbf{G}\mathbf{G}^\top$ and $C_{ij} = \langle \bm{g}_i, \bm{g}_j \rangle$ for all
$i, j$. -/
theorem exists_gram_representation [Fintype n] {C : Matrix n n ℝ}
    (hC : C.PosSemidef) :
    C.rank ≤ Fintype.card n ∧
      ∃ G : Matrix n (Fin C.rank) ℝ,
        C = G * Gᵀ ∧ (∀ i j : n, C i j = G i ⬝ᵥ G j) ∧ G.rank = C.rank :=
  ⟨rank_le_card_width C, gramFactor hC, (gramMatrix_gramFactor hC).symm,
    fun i j ↦ (dotProduct_gramFactor hC i j).symm, rank_gramFactor hC⟩

/-- **Gram Representation Lemma** (specialized to `Fin m` as stated in Section 3.2): for any
positive semi-definite matrix $\mathbf{C} \in \mathbb{R}^{m \times m}$, there exist
$n' \le m$ with $n' = \mathrm{rank}(\mathbf{C})$ and $\mathbf{G} \in \mathbb{R}^{m \times n'}$
such that $\mathbf{C} = \mathbf{G}\mathbf{G}^\top$ and
$C_{ij} = \langle \bm{g}_i, \bm{g}_j \rangle$ for all $i, j \in \{1, \dots, m\}$. -/
theorem lemma_gram {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ} (hC : C.PosSemidef) :
    ∃ (n' : ℕ) (G : Matrix (Fin m) (Fin n') ℝ),
      n' = C.rank ∧ n' ≤ m ∧ C = G * Gᵀ ∧ (∀ i j : Fin m, C i j = G i ⬝ᵥ G j) :=
  ⟨C.rank, gramFactor hC, rfl, rank_le_width C, (gramMatrix_gramFactor hC).symm,
    fun i j ↦ (dotProduct_gramFactor hC i j).symm⟩

/-- **Gram Representation Lemma** in canonical `EuclideanSpace` / `Matrix.gram` form (Section 3.2,
Lemma 3.1): every positive semi-definite matrix $\mathbf{C} \in \mathbb{R}^{m \times m}$ is the
canonical Gram matrix `Matrix.gram ℝ g` of $m$ vectors
$\bm{g}_1, \dots, \bm{g}_m \in \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ n')$ where
$n' = \mathrm{rank}(\mathbf{C}) \le m$, with $C_{ij} = \langle \bm{g}_i, \bm{g}_j \rangle$. -/
theorem lemma_gram_inner {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ} (hC : C.PosSemidef) :
    ∃ (n' : ℕ) (g : Fin m → EuclideanSpace ℝ (Fin n')),
      n' = C.rank ∧ n' ≤ m ∧ C = Matrix.gram ℝ g ∧
        (∀ i j : Fin m, C i j = @inner ℝ (EuclideanSpace ℝ (Fin n')) _ (g i) (g j)) := by
  refine ⟨C.rank, fun i ↦ WithLp.toLp 2 (gramFactor hC i), rfl, rank_le_width C, ?_, ?_⟩
  · rw [← gramMatrix_eq_matrixGram, gramMatrix_gramFactor hC]
  · intro i j
    rw [← gramMatrix_apply_eq_inner, gramMatrix_gramFactor hC]

/-- **Fixed-Dimension Embedding Representation** (Section 3.2, Eq. 7): for any positive
semi-definite matrix $\mathbf{C} \in \mathbb{R}^{n \times n}$ and any model dimension
$d \ge \mathrm{rank}(\mathbf{C})$, there exists a Gram factor
$\mathbf{G} \in \mathbb{R}^{n \times d}$ with $\mathbf{C} = \mathbf{G}\mathbf{G}^\top$ and
$C_{ij} = \langle \bm{g}_i, \bm{g}_j \rangle$. -/
theorem exists_gram_representation_of_rank_le [Fintype n] {C : Matrix n n ℝ}
    (hC : C.PosSemidef) {d : ℕ} (hd : C.rank ≤ d) :
    ∃ G : Matrix n (Fin d) ℝ,
      C = G * Gᵀ ∧ (∀ i j : n, C i j = G i ⬝ᵥ G j) := by
  classical
  obtain ⟨A, hA⟩ := hC.exists_eq_conjTranspose_mul_self_of_rank_le
    (m := Fin d) (by simpa using hd)
  refine ⟨Aᵀ, ?_, ?_⟩
  · simpa [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using hA
  · intro i j
    have hCeq : C = gramMatrix Aᵀ := by
      simpa [gramMatrix_def, conjTranspose_eq_transpose_of_trivial, transpose_transpose] using hA
    rw [hCeq, gramMatrix_apply_eq_dotProduct]

end GramRepresentation

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete non-degenerate 2-conductor signed physical capacitance matrix with unit mutual
coupling capacitance:
$$\mathbf{C} = \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}.$$ -/
def twoConductorSignedCap : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else -1

/-- Concrete non-degenerate 2-conductor signless Laplacian capacitance matrix:
$$\mathbf{C}^+ = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}.$$ -/
def twoConductorSignlessCap : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- `twoConductorSignedCap` satisfies all physical properties of a signed capacitance matrix and
is non-zero and positive semi-definite. -/
theorem isSignedCapacitanceMatrix_twoConductorSignedCap :
    IsSignedCapacitanceMatrix twoConductorSignedCap ∧
      twoConductorSignedCap ≠ 0 ∧ twoConductorSignedCap.PosSemidef := by
  have h : IsSignedCapacitanceMatrix twoConductorSignedCap := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩
    · simp [twoConductorSignedCap]
    · simp [twoConductorSignedCap, hij]
    · ext i j
      by_cases hij : i = j <;> simp [twoConductorSignedCap, hij, eq_comm]
    · fin_cases i <;> simp [twoConductorSignedCap, Fin.sum_univ_two]
  refine ⟨h, ?_, h.posSemidef⟩
  intro hzero
  have h00 : twoConductorSignedCap 0 0 = 0 := congrFun (congrFun hzero 0) 0
  simp [twoConductorSignedCap] at h00

/-- `twoConductorSignlessCap` satisfies all properties of a signless Laplacian capacitance matrix,
equals `toSignlessLaplacian twoConductorSignedCap`, and is positive semi-definite. -/
theorem isSignlessLaplacianMatrix_twoConductorSignlessCap :
    IsSignlessLaplacianMatrix twoConductorSignlessCap ∧
      toSignlessLaplacian twoConductorSignedCap = twoConductorSignlessCap ∧
      twoConductorSignlessCap.PosSemidef := by
  have heq : toSignlessLaplacian twoConductorSignedCap = twoConductorSignlessCap := by
    ext i j
    by_cases hij : i = j <;> simp [twoConductorSignedCap, twoConductorSignlessCap, hij]
  have h : IsSignlessLaplacianMatrix twoConductorSignlessCap :=
    heq ▸ isSignedCapacitanceMatrix_twoConductorSignedCap.1.isSignlessLaplacianMatrix
  exact ⟨h, heq, h.posSemidef⟩

/-- Concrete non-degenerate 3-conductor signed capacitance matrix with asymmetric pairwise
couplings $c_{01} = 2$, $c_{02} = 1$, $c_{12} = 3$:
$$\mathbf{C}_3 = \begin{pmatrix} 3 & -2 & -1 \\ -2 & 5 & -3 \\ -1 & -3 & 4 \end{pmatrix}.$$ -/
def threeConductorSignedCap : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 3
    | 1, 1 => 5
    | 2, 2 => 4
    | 0, 1 | 1, 0 => -2
    | 0, 2 | 2, 0 => -1
    | 1, 2 | 2, 1 => -3
    | _, _ => 0

/-- Concrete non-degenerate 3-conductor signless Laplacian capacitance matrix:
$$\mathbf{C}_3^+ = \begin{pmatrix} 3 & 2 & 1 \\ 2 & 5 & 3 \\ 1 & 3 & 4 \end{pmatrix}.$$ -/
def threeConductorSignlessCap : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 3
    | 1, 1 => 5
    | 2, 2 => 4
    | 0, 1 | 1, 0 => 2
    | 0, 2 | 2, 0 => 1
    | 1, 2 | 2, 1 => 3
    | _, _ => 0

/-- `threeConductorSignedCap` and `threeConductorSignlessCap` satisfy all physical capacitance
and signless Laplacian properties, match under `toSignlessLaplacian`, have strictly positive
diagonal entries, and are positive semi-definite. -/
theorem threeConductorCap_nonvacuity :
    IsSignedCapacitanceMatrix threeConductorSignedCap ∧
      IsSignlessLaplacianMatrix threeConductorSignlessCap ∧
      toSignlessLaplacian threeConductorSignedCap = threeConductorSignlessCap ∧
      (∀ i : Fin 3, 0 < threeConductorSignlessCap i i) ∧
      threeConductorSignlessCap.PosSemidef := by
  have hSigned : IsSignedCapacitanceMatrix threeConductorSignedCap := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩
    · fin_cases i <;> norm_num [threeConductorSignedCap]
    · fin_cases i <;> fin_cases j <;> simp_all [threeConductorSignedCap]
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [threeConductorSignedCap]
    · fin_cases i <;> norm_num [threeConductorSignedCap, Fin.sum_univ_three]
  have heq : toSignlessLaplacian threeConductorSignedCap = threeConductorSignlessCap := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [threeConductorSignedCap, threeConductorSignlessCap,
      toSignlessLaplacian_def]
  have hSignless : IsSignlessLaplacianMatrix threeConductorSignlessCap :=
    heq ▸ hSigned.isSignlessLaplacianMatrix
  have hdiag : ∀ i : Fin 3, 0 < threeConductorSignlessCap i i := fun i ↦ by
    fin_cases i <;> norm_num [threeConductorSignlessCap]
  exact ⟨hSigned, hSignless, heq, hdiag, hSignless.posSemidef⟩

/-- The 3-conductor signless Laplacian capacitance matrix $\mathbf{C}_3^+$ is strictly positive
definite. -/
theorem posDef_threeConductorSignlessCap :
    threeConductorSignlessCap.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    threeConductorCap_nonvacuity.2.1.isHermitian fun x hx ↦ ?_
  rw [star_trivial, threeConductorCap_nonvacuity.2.1.dotProduct_mulVec_eq x]
  have hsum :
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
        threeConductorSignlessCap i j * (x i + x j) ^ 2 =
      4 * (x 0 + x 1) ^ 2 + 2 * (x 0 + x 2) ^ 2 + 6 * (x 1 + x 2) ^ 2 := by
    simp only [Fin.sum_univ_three, Finset.mem_univ, Finset.sum_erase_eq_sub]
    norm_num [threeConductorSignlessCap]
    ring
  rw [hsum]
  have h01 : 0 ≤ (x 0 + x 1) ^ 2 := sq_nonneg _
  have h02 : 0 ≤ (x 0 + x 2) ^ 2 := sq_nonneg _
  have h12 : 0 ≤ (x 1 + x 2) ^ 2 := sq_nonneg _
  by_contra! hle
  have h01_zero : x 0 + x 1 = 0 := by nlinarith
  have h02_zero : x 0 + x 2 = 0 := by nlinarith
  have h12_zero : x 1 + x 2 = 0 := by nlinarith
  apply hx
  ext i
  fin_cases i <;> simp <;> linarith

/-- The 3-conductor signless Laplacian capacitance matrix $\mathbf{C}_3^+$ has determinant
$24 \ne 0$ and therefore full rank $\mathrm{rank}(\mathbf{C}_3^+) = 3$. -/
theorem rank_threeConductorSignlessCap :
    threeConductorSignlessCap.rank = 3 := by
  have hdet : threeConductorSignlessCap.det = 24 := by
    simp [threeConductorSignlessCap, Matrix.det_fin_three]
    norm_num
  have hne : threeConductorSignlessCap.det ≠ 0 := by
    rw [hdet]
    norm_num
  simpa using Matrix.rank_of_det_ne_zero hne

/-- The resistor network `threeConductorCap_nonvacuity.1.toResistorNetwork` induced by
$\mathbf{C}_3$ is connected and recovers $\mathbf{C}_3$ as its graph Laplacian matrix. -/
theorem threeConductorSignedCap_resistorNetwork :
    (threeConductorCap_nonvacuity.1.toResistorNetwork).laplacianMatrix =
      threeConductorSignedCap ∧
    (threeConductorCap_nonvacuity.1.toResistorNetwork).Connected := by
  have hlap : (threeConductorCap_nonvacuity.1.toResistorNetwork).laplacianMatrix =
      threeConductorSignedCap :=
    threeConductorCap_nonvacuity.1.toResistorNetwork_laplacianMatrix
  have hadj01 : (threeConductorCap_nonvacuity.1.toResistorNetwork).supportGraph.Adj 0 1 := by
    rw [ElectricalNetwork.ResistorNetwork.supportGraph_adj]
    norm_num [threeConductorSignedCap]
  have hadj12 : (threeConductorCap_nonvacuity.1.toResistorNetwork).supportGraph.Adj 1 2 := by
    rw [ElectricalNetwork.ResistorNetwork.supportGraph_adj]
    norm_num [threeConductorSignedCap]
  have hconn : (threeConductorCap_nonvacuity.1.toResistorNetwork).Connected := by
    rw [ElectricalNetwork.ResistorNetwork.connected_iff]
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact hadj01.reachable
    · exact hadj01.reachable.trans hadj12.reachable
    · exact hadj01.symm.reachable
    · exact SimpleGraph.Reachable.refl 1
    · exact hadj12.reachable
    · exact (hadj01.reachable.trans hadj12.reachable).symm
    · exact hadj12.symm.reachable
    · exact SimpleGraph.Reachable.refl 2
  exact ⟨hlap, hconn⟩

/-- The 3-conductor signed capacitance matrix $\mathbf{C}_3$ has rank $2$ because its induced
resistor network on $3$ conductors is connected. -/
theorem rank_threeConductorSignedCap :
    threeConductorSignedCap.rank = 2 := by
  rw [← threeConductorSignedCap_resistorNetwork.1]
  simpa using
    (threeConductorCap_nonvacuity.1.toResistorNetwork).rank_laplacianMatrix_of_connected
      threeConductorSignedCap_resistorNetwork.2

end NonVacuity

end Papers.arxiv_2606_08161
