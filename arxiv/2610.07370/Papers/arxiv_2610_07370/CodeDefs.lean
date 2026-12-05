module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roee Gross, Yitzchak Grunbaum, Matteo
   Bertuzzo, Eitan Yaakobi, Alberto Ravagnani, "Optimal Codes for the Coverage Depth Problem and
   the Performance of Random Codes", arXiv:2610.07370 (v1), https://arxiv.org/abs/2610.07370.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07370.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.Data.SetLike.Fintype
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import TauCeti.InformationTheory.Coding.RowOperations

/-!
# Generator Matrices, Column Distributions, Code Coverage Depth, and Optimal Depth

Connects the abstract subspace coverage depth from `Papers.«arxiv-2610.07370».Defs` to
generator matrices and linear codes (`TauCeti.LinearCode`):

* Column probability distribution `colProbDist` ($p_G$), zero-column count `zeroColCount` ($z_G$),
  subspace nonzero column count `subspaceColCount` ($m_G(V)$), and projective-direction column
  count `colDirCount` ($m_G(p)$).
* Spanning support characterization `spanningSupport_colProbDist_iff` via matrix rank.
* Matrix coverage depth `matrixCoverageDepth` ($\mathbb{E}[G]$) and invariance under invertible
  row operations (`matrixCoverageDepth_mul_of_isUnit`), column reindexing
  (`matrixCoverageDepth_submatrix_id`), nonzero column scaling (`matrixCoverageDepth_smul_cols`),
  and equality of row spaces (`matrixCoverageDepth_eq_of_generatedBy_eq`).
* Code coverage depth `codeCoverageDepth` ($\mathbb{E}[\mathcal{C}]$), coordinate reindexing
  invariance (`codeCoverageDepth_reindex`), and monomial equivalence invariance
  (`IsMonomialEquivalent.codeCoverageDepth_eq`).
* Optimal coverage depth `optCoverageDepth` ($\mathbb{E}_{\mathrm{opt}}[n, k]_q$) and its
  attaining-code and matrix-infimum characterizations.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_07370

open scoped BigOperators ENNReal LinearAlgebra.Projectivization
open Finset Matrix MeasureTheory TauCeti

section ColumnDistributions

private def uniformColIdxPMF (ι : Type*) [Fintype ι] [Nonempty ι] : PMF ι :=
  PMF.ofFintype (fun _ : ι ↦ (Fintype.card ι : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)])

private lemma uniformColIdxPMF_apply {ι : Type*} [Fintype ι] [Nonempty ι] (j : ι) :
    uniformColIdxPMF ι j = (Fintype.card ι : ℝ≥0∞)⁻¹ := rfl

@[simp]
private lemma support_uniformColIdxPMF (ι : Type*) [Fintype ι] [Nonempty ι] :
    (uniformColIdxPMF ι).support = Set.univ := by
  ext j
  simp [uniformColIdxPMF, ENNReal.natCast_ne_top]

/-- Uniform distribution over the columns of a matrix $G \in F^{\rho \times \iota}$. -/
def colProbDist {F ρ ι : Type*} [Fintype ι] [Nonempty ι] (G : Matrix ρ ι F) :
    PMF (ρ → F) :=
  (PMF.ofFintype (fun _ : ι ↦ (Fintype.card ι : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)])).map G.col

/-- Definitional unfolding of `colProbDist`. -/
theorem colProbDist_def {F ρ ι : Type*} [Fintype ι] [Nonempty ι] (G : Matrix ρ ι F) :
    colProbDist G = (PMF.ofFintype (fun _ : ι ↦ (Fintype.card ι : ℝ≥0∞)⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)])).map G.col := by
  unfold colProbDist; rfl

private lemma colProbDist_eq_map {F ρ ι : Type*} [Fintype ι] [Nonempty ι] (G : Matrix ρ ι F) :
    colProbDist G = (uniformColIdxPMF ι).map G.col := rfl

/-- Evaluation of `colProbDist G` at a vector $x$ in terms of `Nat.card`. -/
@[simp]
theorem colProbDist_apply {F ρ ι : Type*} [Fintype ι] [Nonempty ι]
    (G : Matrix ρ ι F) (x : ρ → F) :
    colProbDist G x = (Nat.card {j : ι // G.col j = x} : ℝ≥0∞) / Fintype.card ι := by
  classical
  rw [colProbDist_eq_map, PMF.map_apply, tsum_fintype]
  have hsum : (∑ j : ι, if x = G.col j then uniformColIdxPMF ι j else 0) =
      ∑ j ∈ Finset.univ.filter fun j ↦ G.col j = x, (Fintype.card ι : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : x = G.col j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h,
        ite_eq_left_iff.mpr fun h ↦ absurd hj.symm h, uniformColIdxPMF_apply]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- Evaluation of `colProbDist G` as a filtered `Finset` cardinality ratio. -/
theorem colProbDist_apply_eq_card_filter {F ρ ι : Type*} [Fintype ι] [Nonempty ι]
    (G : Matrix ρ ι F) (x : ρ → F) [DecidablePred fun j ↦ G.col j = x] :
    colProbDist G x =
      ((Finset.univ.filter fun j ↦ G.col j = x).card : ℝ≥0∞) / Fintype.card ι := by
  rw [colProbDist_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Real-valued probability `(colProbDist G x).toReal` in terms of `Nat.card`. -/
theorem colProbDist_toReal {F ρ ι : Type*} [Fintype ι] [Nonempty ι]
    (G : Matrix ρ ι F) (x : ρ → F) :
    (colProbDist G x).toReal = (Nat.card {j : ι // G.col j = x} : ℝ) / Fintype.card ι := by
  rw [colProbDist_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Real-valued probability `(colProbDist G x).toReal` as a filtered `Finset` ratio. -/
theorem colProbDist_toReal_eq_card_filter {F ρ ι : Type*} [Fintype ι] [Nonempty ι]
    (G : Matrix ρ ι F) (x : ρ → F) [DecidablePred fun j ↦ G.col j = x] :
    (colProbDist G x).toReal =
      ((Finset.univ.filter fun j ↦ G.col j = x).card : ℝ) / Fintype.card ι := by
  rw [colProbDist_toReal, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Support of `colProbDist G` is the set of columns of $G$. -/
@[simp]
theorem support_colProbDist {F ρ ι : Type*} [Fintype ι] [Nonempty ι] (G : Matrix ρ ι F) :
    (colProbDist G).support = Set.range G.col := by
  rw [colProbDist_eq_map, PMF.support_map, support_uniformColIdxPMF, Set.image_univ]

/-- Membership in `(colProbDist G).support` means being a column of $G$. -/
theorem mem_support_colProbDist_iff {F ρ ι : Type*} [Fintype ι] [Nonempty ι]
    (G : Matrix ρ ι F) (x : ρ → F) :
    x ∈ (colProbDist G).support ↔ ∃ j : ι, G.col j = x := by
  simp

private lemma col_submatrix_id {F ρ ι ι' : Type*} (G : Matrix ρ ι F) (e : ι' ≃ ι) (j : ι') :
    (G.submatrix id e).col j = G.col (e j) := rfl

/-- Reindexing columns along an equivalence does not change `colProbDist`. -/
@[simp]
theorem colProbDist_submatrix_id {F ρ ι ι' : Type*} [Fintype ι] [Nonempty ι]
    [Fintype ι'] [Nonempty ι'] (G : Matrix ρ ι F) (e : ι' ≃ ι) :
    colProbDist (G.submatrix id e) = colProbDist G := by
  ext x
  rw [colProbDist_apply, colProbDist_apply, Fintype.card_congr e]
  congr 1
  exact congrArg Nat.cast (Nat.card_congr
    (Equiv.subtypeEquiv e fun j ↦ by rw [col_submatrix_id]))

/-- Left matrix multiplication pushes forward `colProbDist` along `A.mulVecLin`. -/
theorem colProbDist_mul {F ρ ρ' ι : Type*} [CommSemiring F] [Fintype ρ] [Fintype ι]
    [Nonempty ι] (A : Matrix ρ' ρ F) (G : Matrix ρ ι F) :
    colProbDist (A * G) = (colProbDist G).map A.mulVecLin := by
  rw [colProbDist_eq_map, colProbDist_eq_map, PMF.map_comp]
  congr 1

/-- Number of zero columns of $G$, denoted $z_G$. -/
def zeroColCount {F ρ ι : Type*} [Zero F] [Fintype ι] (G : Matrix ρ ι F) : ℕ :=
  let _ : DecidablePred (fun j : ι ↦ G.col j = 0) := Classical.decPred _
  Fintype.card {j : ι // G.col j = 0}

/-- Definitional unfolding of `zeroColCount`. -/
theorem zeroColCount_def {F ρ ι : Type*} [Zero F] [Fintype ι] (G : Matrix ρ ι F) :
    zeroColCount G = Nat.card {j : ι // G.col j = 0} := by
  unfold zeroColCount
  rw [@Nat.card_eq_fintype_card _ (@Subtype.fintype _ _ (Classical.decPred _) _)]

/-- Filtered `Finset` cardinality formula for `zeroColCount`. -/
theorem zeroColCount_eq_card_filter {F ρ ι : Type*} [Zero F] [Fintype ι] (G : Matrix ρ ι F)
    [DecidablePred fun j ↦ G.col j = 0] :
    zeroColCount G = (Finset.univ.filter fun j ↦ G.col j = 0).card := by
  rw [zeroColCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `zeroColCount G` is at most the number of columns. -/
theorem zeroColCount_le_card {F ρ ι : Type*} [Zero F] [Fintype ι] (G : Matrix ρ ι F) :
    zeroColCount G ≤ Fintype.card ι := by
  classical
  rw [zeroColCount_eq_card_filter]
  exact Finset.card_filter_le _ _

/-- Number of nonzero columns of $G$ lying in a subspace $W$, denoted $m_G(W)$. -/
def subspaceColCount {F ρ ι : Type*} [Field F] [Fintype ι]
    (G : Matrix ρ ι F) (W : Submodule F (ρ → F)) : ℕ :=
  let _ : DecidablePred (fun j : ι ↦ G.col j ∈ W ∧ G.col j ≠ 0) := Classical.decPred _
  Fintype.card {j : ι // G.col j ∈ W ∧ G.col j ≠ 0}

/-- Definitional unfolding of `subspaceColCount`. -/
theorem subspaceColCount_def {F ρ ι : Type*} [Field F] [Fintype ι]
    (G : Matrix ρ ι F) (W : Submodule F (ρ → F)) :
    subspaceColCount G W = Nat.card {j : ι // G.col j ∈ W ∧ G.col j ≠ 0} := by
  unfold subspaceColCount
  let _ := Classical.propDecidable
  rw [Nat.card_eq_fintype_card]

/-- Filtered `Finset` cardinality formula for `subspaceColCount`. -/
theorem subspaceColCount_eq_card_filter {F ρ ι : Type*} [Field F] [Fintype ι]
    (G : Matrix ρ ι F) (W : Submodule F (ρ → F))
    [DecidablePred fun j ↦ G.col j ∈ W ∧ G.col j ≠ 0] :
    subspaceColCount G W = (Finset.univ.filter fun j ↦ G.col j ∈ W ∧ G.col j ≠ 0).card := by
  rw [subspaceColCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The zero subspace contains zero nonzero columns. -/
@[simp]
theorem subspaceColCount_bot {F ρ ι : Type*} [Field F] [Fintype ι] (G : Matrix ρ ι F) :
    subspaceColCount G (⊥ : Submodule F (ρ → F)) = 0 := by
  classical
  rw [subspaceColCount_eq_card_filter]
  simp

/-- Nonzero columns in `⊤` together with zero columns account for all columns. -/
theorem subspaceColCount_top_add_zeroColCount {F ρ ι : Type*} [Field F] [Fintype ι]
    (G : Matrix ρ ι F) :
    subspaceColCount G (⊤ : Submodule F (ρ → F)) + zeroColCount G = Fintype.card ι := by
  classical
  rw [subspaceColCount_eq_card_filter, zeroColCount_eq_card_filter]
  have hdisj : Disjoint (Finset.univ.filter fun j ↦ G.col j ∈ (⊤ : Submodule F (ρ → F)) ∧
      G.col j ≠ 0) (Finset.univ.filter fun j ↦ G.col j = 0) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    exact h1.2 h2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext j
  simp [em']

/-- `subspaceColCount G W + zeroColCount G` is at most the number of columns. -/
theorem subspaceColCount_add_zeroColCount_le {F ρ ι : Type*} [Field F] [Fintype ι]
    (G : Matrix ρ ι F) (W : Submodule F (ρ → F)) :
    subspaceColCount G W + zeroColCount G ≤ Fintype.card ι := by
  classical
  rw [subspaceColCount_eq_card_filter, zeroColCount_eq_card_filter]
  have hdisj : Disjoint (Finset.univ.filter fun j ↦ G.col j ∈ W ∧ G.col j ≠ 0)
      (Finset.univ.filter fun j ↦ G.col j = 0) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    exact h1.2 h2
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_univ _

/-- Number of nonzero columns of $G$ spanning projective point $p$, denoted $m_G(p)$. -/
def colDirCount {F ρ ι : Type*} [Field F] [Fintype ι]
    (G : Matrix ρ ι F) (p : ℙ F (ρ → F)) : ℕ :=
  let _ : DecidablePred (fun j : ι ↦
    ∃ hj : G.col j ≠ 0, Projectivization.mk F (G.col j) hj = p) := Classical.decPred _
  Fintype.card {j : ι // ∃ hj : G.col j ≠ 0, Projectivization.mk F (G.col j) hj = p}

/-- Definitional unfolding of `colDirCount`. -/
theorem colDirCount_def {F ρ ι : Type*} [Field F] [Fintype ι]
    (G : Matrix ρ ι F) (p : ℙ F (ρ → F)) :
    colDirCount G p =
      Nat.card {j : ι // ∃ hj : G.col j ≠ 0, Projectivization.mk F (G.col j) hj = p} := by
  unfold colDirCount
  rw [@Nat.card_eq_fintype_card _ (@Subtype.fintype _ _ (Classical.decPred _) _)]

/-- Filtered `Finset` cardinality formula for `colDirCount`. -/
theorem colDirCount_eq_card_filter {F ρ ι : Type*} [Field F] [Fintype ι]
    (G : Matrix ρ ι F) (p : ℙ F (ρ → F))
    [DecidablePred fun j ↦ ∃ hj : G.col j ≠ 0, Projectivization.mk F (G.col j) hj = p] :
    colDirCount G p = (Finset.univ.filter fun j ↦
      ∃ hj : G.col j ≠ 0, Projectivization.mk F (G.col j) hj = p).card := by
  rw [colDirCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma mk_eq_iff_mem_submodule {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {v : V} (hv : v ≠ 0) (p : ℙ F V) :
    Projectivization.mk F v hv = p ↔ v ∈ p.submodule := by
  induction p using Projectivization.ind with | h w hw =>
  rw [Projectivization.mk_eq_mk_iff', Projectivization.submodule_mk,
    Submodule.mem_span_singleton]

/-- For any projective point $p$, `colDirCount G p` equals `subspaceColCount G p.submodule`. -/
theorem colDirCount_eq_subspaceColCount {F ρ ι : Type*} [Field F] [Fintype ι]
    (G : Matrix ρ ι F) (p : ℙ F (ρ → F)) :
    colDirCount G p = subspaceColCount G p.submodule := by
  rw [colDirCount_def, subspaceColCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun j ↦ ?_)
  constructor
  · rintro ⟨hj, hp⟩
    exact ⟨(mk_eq_iff_mem_submodule hj p).mp hp, hj⟩
  · rintro ⟨hmem, hj⟩
    exact ⟨hj, (mk_eq_iff_mem_submodule hj p).mpr hmem⟩

/-- Summing `colDirCount G p` over all projective points $p$ plus `zeroColCount G` gives `card ι`.
-/
theorem sum_colDirCount_add_zeroColCount {F ρ ι : Type*} [Field F] [Fintype ι]
    (G : Matrix ρ ι F) [Fintype (ℙ F (ρ → F))] :
    ∑ p : ℙ F (ρ → F), colDirCount G p + zeroColCount G = Fintype.card ι := by
  classical
  have h1 : ∑ p : ℙ F (ρ → F), colDirCount G p = Fintype.card {j : ι // G.col j ≠ 0} := by
    let e : {j : ι // G.col j ≠ 0} ≃
        Σ p : ℙ F (ρ → F), {j : ι // ∃ hj : G.col j ≠ 0, Projectivization.mk F (G.col j) hj = p}
      := {
        toFun j := ⟨Projectivization.mk F (G.col j.1) j.2, ⟨j.1, j.2, rfl⟩⟩
        invFun x := ⟨x.2.1, x.2.2.1⟩
        left_inv _ := rfl
        right_inv x := by
          rcases x with ⟨p, j, hj, rfl⟩
          rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [colDirCount_def, Nat.card_eq_fintype_card]
  have h2 : Fintype.card {j : ι // G.col j ≠ 0} + zeroColCount G = Fintype.card ι := by
    rw [zeroColCount_def, Nat.card_eq_fintype_card, ← Fintype.card_sum]
    refine Fintype.card_congr
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun _ ↦ not_not.symm)).trans
        (Equiv.sumCompl fun j : ι ↦ G.col j ≠ 0))
  omega

/-- Probability of the zero vector under `colProbDist G` is `z_G / n`. -/
theorem colProbDist_zero_toReal {F ρ ι : Type*} [Field F] [Fintype ι] [Nonempty ι]
    (G : Matrix ρ ι F) :
    (colProbDist G 0).toReal = (zeroColCount G : ℝ) / Fintype.card ι := by
  rw [colProbDist_toReal, zeroColCount_def]

/-- Mass of a subspace $W$ under `colProbDist G` equals `(m_G(W) + z_G) / n`. -/
theorem subspaceMass_colProbDist {F ρ ι : Type*} [Field F] [Fintype ι] [Nonempty ι]
    (G : Matrix ρ ι F) (W : Submodule F (ρ → F)) :
    subspaceMass F (colProbDist G) W =
      ((subspaceColCount G W : ℝ) + zeroColCount G) / Fintype.card ι := by
  classical
  rw [subspaceMass_def]
  let img : Finset (ρ → F) := Finset.univ.image G.col
  have htsum : (∑' x : ρ → F, (W : Set (ρ → F)).indicator
      (fun y ↦ (colProbDist G y).toReal) x) =
      ∑ x ∈ img, (W : Set (ρ → F)).indicator (fun y ↦ (colProbDist G y).toReal) x := by
    refine tsum_eq_sum fun x hx ↦ ?_
    have hzero : colProbDist G x = 0 := by
      by_contra hne
      have hmem : x ∈ (colProbDist G).support := (PMF.mem_support_iff _ _).mpr hne
      rw [support_colProbDist] at hmem
      rcases hmem with ⟨j, rfl⟩
      exact hx (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hzeroR : (colProbDist G x).toReal = 0 := by rw [hzero, ENNReal.toReal_zero]
    rw [Set.indicator_apply, hzeroR, ite_self]
  rw [htsum]
  have hsum_img : (∑ x ∈ img, (W : Set (ρ → F)).indicator
      (fun y ↦ (colProbDist G y).toReal) x) =
      ∑ x ∈ img.filter (· ∈ W),
        ((Finset.univ.filter fun j : ι ↦ G.col j = x).card : ℝ) / Fintype.card ι := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxW : x ∈ W
    · rw [Set.indicator_of_mem hxW, ite_eq_left_iff.mpr fun h ↦ absurd hxW h,
        colProbDist_toReal_eq_card_filter]
    · simp [hxW]
  rw [hsum_img, ← Finset.sum_div]
  have hfib : (∑ x ∈ img.filter (· ∈ W),
      (Finset.univ.filter fun j : ι ↦ G.col j = x).card) =
      (Finset.univ.filter fun j : ι ↦ G.col j ∈ W).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := img.filter (· ∈ W))
      (g := G.col)]
    congr 1
    ext j
    simp [img]
  have hsplit : (Finset.univ.filter fun j : ι ↦ G.col j ∈ W).card =
      subspaceColCount G W + zeroColCount G := by
    rw [subspaceColCount_eq_card_filter, zeroColCount_eq_card_filter]
    have hdisj : Disjoint (Finset.univ.filter fun j ↦ G.col j ∈ W ∧ G.col j ≠ 0)
        (Finset.univ.filter fun j ↦ G.col j = 0) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2
      exact h1.2 h2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      by_cases h0 : G.col j = 0
      · exact Or.inr h0
      · exact Or.inl ⟨hj, h0⟩
    · rintro (⟨hj, _⟩ | h0)
      · exact hj
      · rw [h0]; exact W.zero_mem
  rw [← Nat.cast_sum, hfib, hsplit, Nat.cast_add]

/-- Mass of a projective point's line $p.\mathrm{submodule}$ under `colProbDist G`. -/
theorem subspaceMass_colProbDist_submodule {F ρ ι : Type*} [Field F] [Fintype ι] [Nonempty ι]
    (G : Matrix ρ ι F) (p : ℙ F (ρ → F)) :
    subspaceMass F (colProbDist G) p.submodule =
      ((colDirCount G p : ℝ) + zeroColCount G) / Fintype.card ι := by
  rw [subspaceMass_colProbDist, colDirCount_eq_subspaceColCount]

/-- Invertible square matrices have injective `mulVecLin`. -/
theorem mulVecLin_injective_of_isUnit {F ρ : Type*} [Field F] [Fintype ρ] [DecidableEq ρ]
    {A : Matrix ρ ρ F} (hA : IsUnit A) : Function.Injective A.mulVecLin := by
  obtain ⟨u, rfl⟩ := hA
  intro x y h
  have := congrArg ((u⁻¹ : (Matrix ρ ρ F)ˣ) : Matrix ρ ρ F).mulVecLin h
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using this

/-- Linear equivalence `(ρ → F) ≃ₗ[F] (ρ → F)` induced by an invertible matrix `A`. -/
def linearEquivOfIsUnit {F ρ : Type*} [Field F] [Fintype ρ] [DecidableEq ρ]
    {A : Matrix ρ ρ F} (hA : IsUnit A) : (ρ → F) ≃ₗ[F] (ρ → F) :=
  LinearEquiv.ofLinearMap A.mulVecLin ((hA.unit⁻¹ : (Matrix ρ ρ F)ˣ) : Matrix ρ ρ F).mulVecLin
    (LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply,
        Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, IsUnit.mul_val_inv, Matrix.one_mulVec])
    (LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply,
        Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, IsUnit.val_inv_mul, Matrix.one_mulVec])

/-- Evaluation of `linearEquivOfIsUnit`. -/
@[simp]
theorem linearEquivOfIsUnit_apply {F ρ : Type*} [Field F] [Fintype ρ] [DecidableEq ρ]
    {A : Matrix ρ ρ F} (hA : IsUnit A) (x : ρ → F) :
    linearEquivOfIsUnit hA x = A *ᵥ x := by
  unfold linearEquivOfIsUnit; rfl

/-- Underlying linear map of `linearEquivOfIsUnit`. -/
@[simp]
theorem linearEquivOfIsUnit_toLinearMap {F ρ : Type*} [Field F] [Fintype ρ] [DecidableEq ρ]
    {A : Matrix ρ ρ F} (hA : IsUnit A) :
    (linearEquivOfIsUnit hA).toLinearMap = A.mulVecLin := by
  ext x; simp

/-- Left multiplication by an invertible matrix preserves `zeroColCount`. -/
theorem zeroColCount_mul_of_isUnit {F ρ ι : Type*} [Field F] [Fintype ρ] [DecidableEq ρ]
    [Fintype ι] {A : Matrix ρ ρ F} (hA : IsUnit A) (G : Matrix ρ ι F) :
    zeroColCount (A * G) = zeroColCount G := by
  have hinj := mulVecLin_injective_of_isUnit hA
  rw [zeroColCount_def, zeroColCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun j ↦ ?_)
  have hcol : (A * G).col j = A.mulVecLin (G.col j) := by
    ext r; simp [Matrix.mulVec, Matrix.mul_apply, Matrix.col_apply, dotProduct]
  rw [hcol, map_eq_zero_iff A.mulVecLin hinj]

/-- Left multiplication by an invertible matrix maps `subspaceColCount` through `W.map`. -/
theorem subspaceColCount_mul_of_isUnit {F ρ ι : Type*} [Field F] [Fintype ρ] [DecidableEq ρ]
    [Fintype ι] {A : Matrix ρ ρ F} (hA : IsUnit A) (G : Matrix ρ ι F)
    (W : Submodule F (ρ → F)) :
    subspaceColCount (A * G) (W.map A.mulVecLin) = subspaceColCount G W := by
  have hinj := mulVecLin_injective_of_isUnit hA
  rw [subspaceColCount_def, subspaceColCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun j ↦ ?_)
  have hcol : (A * G).col j = A.mulVecLin (G.col j) := by
    ext r; simp [Matrix.mulVec, Matrix.mul_apply, Matrix.col_apply, dotProduct]
  have hmem : A.mulVecLin (G.col j) ∈ W.map A.mulVecLin ↔ G.col j ∈ W := by
    rw [Submodule.mem_map]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hinj hyx ▸ hy, fun h ↦ ⟨G.col j, h, rfl⟩⟩
  rw [hcol, hmem, map_ne_zero_iff A.mulVecLin hinj]

/-- Left multiplication by an invertible matrix transforms `colDirCount` along projective map. -/
theorem colDirCount_mul_of_isUnit {F ρ ι : Type*} [Field F] [Fintype ρ] [DecidableEq ρ]
    [Fintype ι] {A : Matrix ρ ρ F} (hA : IsUnit A) (G : Matrix ρ ι F)
    (p : ℙ F (ρ → F)) :
    colDirCount (A * G) (Projectivization.map A.mulVecLin (mulVecLin_injective_of_isUnit hA) p) =
      colDirCount G p := by
  have hinj := mulVecLin_injective_of_isUnit hA
  rw [colDirCount_def, colDirCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun j ↦ ?_)
  have hcol : (A * G).col j = A.mulVecLin (G.col j) := by
    ext r; simp [Matrix.mulVec, Matrix.mul_apply, Matrix.col_apply, dotProduct]
  constructor
  · rintro ⟨hj, hp⟩
    have hj' : G.col j ≠ 0 := fun h0 ↦ hj (by rw [hcol, h0, map_zero])
    refine ⟨hj', ?_⟩
    apply Projectivization.map_injective A.mulVecLin hinj
    rw [Projectivization.map_mk]
    have hmk : Projectivization.mk F (A.mulVecLin (G.col j))
        (map_zero A.mulVecLin ▸ hinj.ne hj') =
        Projectivization.mk F ((A * G).col j) hj := rfl
    exact hmk.trans hp
  · rintro ⟨hj, hp⟩
    have hj' : (A * G).col j ≠ 0 := by
      rw [hcol, map_ne_zero_iff A.mulVecLin hinj]
      exact hj
    refine ⟨hj', ?_⟩
    rw [← hp, Projectivization.map_mk]
    rfl

/-- Reindexing columns along `e` preserves `colDirCount`. -/
@[simp]
theorem colDirCount_submatrix_id {F ρ ι ι' : Type*} [Field F] [Fintype ι] [Fintype ι']
    (G : Matrix ρ ι F) (e : ι' ≃ ι) (p : ℙ F (ρ → F)) :
    colDirCount (G.submatrix id e) p = colDirCount G p := by
  rw [colDirCount_def, colDirCount_def]
  exact Nat.card_congr (Equiv.subtypeEquiv e fun j ↦ by rw [col_submatrix_id])

/-- Reindexing columns along `e` preserves `zeroColCount`. -/
@[simp]
theorem zeroColCount_submatrix_id {F ρ ι ι' : Type*} [Zero F] [Fintype ι] [Fintype ι']
    (G : Matrix ρ ι F) (e : ι' ≃ ι) :
    zeroColCount (G.submatrix id e) = zeroColCount G := by
  rw [zeroColCount_def, zeroColCount_def]
  exact Nat.card_congr (Equiv.subtypeEquiv e fun j ↦ by rw [col_submatrix_id])

/-- Scaling each column by a unit preserves `colDirCount`. -/
@[simp]
theorem colDirCount_smul_cols {F ρ ι : Type*} [Field F] [Fintype ι]
    (u : ι → Fˣ) (G : Matrix ρ ι F) (p : ℙ F (ρ → F)) :
    colDirCount (Matrix.of fun r j ↦ (u j : F) * G r j) p = colDirCount G p := by
  rw [colDirCount_def, colDirCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun j ↦ ?_)
  have hcol : (Matrix.of fun r j ↦ (u j : F) * G r j).col j = (u j : F) • G.col j := by
    ext r; simp [Matrix.col_apply]
  have hnz : (Matrix.of fun r j ↦ (u j : F) * G r j).col j ≠ 0 ↔ G.col j ≠ 0 := by
    rw [hcol, smul_ne_zero_iff]
    exact and_iff_right (Units.ne_zero (u j))
  constructor
  · rintro ⟨hj, hp⟩
    refine ⟨hnz.mp hj, ?_⟩
    rw [← hp, eq_comm, Projectivization.mk_eq_mk_iff]
    exact ⟨u j, hcol.symm⟩
  · rintro ⟨hj, hp⟩
    refine ⟨hnz.mpr hj, ?_⟩
    rw [← hp, Projectivization.mk_eq_mk_iff]
    exact ⟨u j, hcol.symm⟩

/-- Scaling each column by a unit preserves `zeroColCount`. -/
@[simp]
theorem zeroColCount_smul_cols {F ρ ι : Type*} [Field F] [Fintype ι]
    (u : ι → Fˣ) (G : Matrix ρ ι F) :
    zeroColCount (Matrix.of fun r j ↦ (u j : F) * G r j) = zeroColCount G := by
  rw [zeroColCount_def, zeroColCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun j ↦ ?_)
  have hcol : (Matrix.of fun r j ↦ (u j : F) * G r j).col j = (u j : F) • G.col j := by
    ext r; simp [Matrix.col_apply]
  rw [hcol, smul_eq_zero]
  exact or_iff_right (Units.ne_zero (u j))

/-- `colProbDist G` has spanning support iff $G$ has full row rank. -/
theorem spanningSupport_colProbDist_iff {F ρ ι : Type*} [Field F] [Fintype ρ] [Fintype ι]
    [Nonempty ι] (G : Matrix ρ ι F) :
    SpanningSupport F (colProbDist G) ↔ G.rank = Fintype.card ρ := by
  rw [spanningSupport_iff, support_colProbDist, G.rank_eq_finrank_span_cols,
    ← Module.finrank_fintype_fun_eq_card (R := F) (η := ρ)]
  exact ⟨fun h ↦ by rw [h, finrank_top], Submodule.eq_top_of_finrank_eq⟩

/-- Linearly independent rows give `colProbDist G` spanning support. -/
theorem spanningSupport_colProbDist_of_linearIndependent {F ρ ι : Type*} [Field F]
    [Fintype ι] [Nonempty ι] {G : Matrix ρ ι F} (hli : LinearIndependent F G.row) :
    SpanningSupport F (colProbDist G) := by
  have : Finite ρ := hli.finite
  let _ : Fintype ρ := Fintype.ofFinite ρ
  exact (spanningSupport_colProbDist_iff G).mpr hli.rank_matrix

/-- A full-row-rank generator matrix induces a column distribution with spanning support. -/
theorem spanningSupport_colProbDist_of_isGeneratorMatrix {F ρ ι : Type*} [Field F] [Fintype ρ]
    [Fintype ι] [Nonempty ι] {C : LinearCode F ι} {G : Matrix ρ ι F}
    (_hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    SpanningSupport F (colProbDist G) :=
  spanningSupport_colProbDist_of_linearIndependent hli

end ColumnDistributions

section MatrixCoverageDepth

/-- Expected coverage depth $\mathbb{E}[G]$ of a matrix $G \in F^{\rho \times \iota}$. -/
def matrixCoverageDepth {F ρ ι : Type*} [Field F] [Fintype ι] [Nonempty ι]
    (G : Matrix ρ ι F) : ℝ :=
  coverageDepth F (colProbDist G)

/-- Definitional unfolding of `matrixCoverageDepth`. -/
theorem matrixCoverageDepth_def {F ρ ι : Type*} [Field F] [Fintype ι] [Nonempty ι]
    (G : Matrix ρ ι F) :
    matrixCoverageDepth G = coverageDepth F (colProbDist G) := by
  unfold matrixCoverageDepth; rfl

/-- Coverage depth of a full-row-rank matrix is at least `1`. -/
theorem one_le_matrixCoverageDepth {F ρ ι : Type*} [Field F] [Finite F] [Fintype ρ]
    [Fintype ι] [Nonempty ι] {G : Matrix ρ ι F} (hrank : G.rank = Fintype.card ρ) :
    1 ≤ matrixCoverageDepth G := by
  rw [matrixCoverageDepth_def]
  exact one_le_coverageDepth ((spanningSupport_colProbDist_iff G).mpr hrank)

/-- Coverage depth of a full-row-rank matrix is strictly positive. -/
theorem matrixCoverageDepth_pos {F ρ ι : Type*} [Field F] [Finite F] [Fintype ρ]
    [Fintype ι] [Nonempty ι] {G : Matrix ρ ι F} (hrank : G.rank = Fintype.card ρ) :
    0 < matrixCoverageDepth G :=
  lt_of_lt_of_le zero_lt_one (one_le_matrixCoverageDepth hrank)

private lemma span_range_smul_eq {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (c : ℕ → Fˣ) (v : ℕ → V) (t : ℕ) :
    Submodule.span F (Set.range fun i : Fin t ↦ (c i : F) • v i) =
      Submodule.span F (Set.range fun i : Fin t ↦ v i) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    have hmem : (c i : F) • v i ∈ Submodule.span F
        (Set.range fun j : Fin t ↦ (c j : F) • v j) :=
      Submodule.subset_span ⟨i, rfl⟩
    have hsmul := Submodule.smul_mem _ ((c i)⁻¹ : F) hmem
    simpa [smul_smul] using hsmul

/-- Scaling sampled columns by units does not change the coverage stopping time. -/
theorem coverageStoppingTime_smul_cols {F ρ ι : Type*} [Field F] (G : Matrix ρ ι F)
    (u : ι → Fˣ) (J : ℕ → ι) :
    coverageStoppingTime F (fun t ↦ (u (J t) : F) • G.col (J t)) =
      coverageStoppingTime F (fun t ↦ G.col (J t)) := by
  rw [coverageStoppingTime_def, coverageStoppingTime_def]
  congr 2
  ext t
  simp only [Set.mem_ofPred_eq]
  rw [span_range_smul_eq (fun i ↦ u (J i)) (fun i ↦ G.col (J i)) t]

private lemma aemeasurable_toENNReal_coverageStoppingTime_of_finite_support
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {P : PMF V} (hP : P.support.Finite) :
    let : MeasurableSpace V := ⊤
    AEMeasurable (fun ω : ℕ → V ↦ (coverageStoppingTime F ω).toENNReal)
      (Measure.infinitePi fun _ : ℕ ↦ P.toMeasure) := by
  let : MeasurableSpace V := ⊤
  let : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  set μ := Measure.infinitePi fun _ : ℕ ↦ P.toMeasure
  rcases subsingleton_or_nontrivial V with _ | _
  · rw [show (fun ω : ℕ → V ↦ (coverageStoppingTime F ω).toENNReal) = fun _ ↦ 1 from by
      ext ω; simp [coverageStoppingTime_subsingleton]]
    exact measurable_const.aemeasurable
  · set S : Finset V := hP.toFinset
    let E (t : ℕ) : Set (Fin t → V) :=
      {v : Fin t → V | (∀ i, v i ∈ S) ∧ Submodule.span F (Set.range v) ≠ ⊤}
    let B (t : ℕ) : Set (ℕ → V) := (fun ω (i : Fin t) ↦ ω i) ⁻¹' E t
    have hE_fin (t : ℕ) : (E t).Finite := by
      have hsub : E t ⊆ {v : Fin t → V | ∀ i, v i ∈ (S : Set V)} := fun v hv ↦ hv.1
      exact (Set.Finite.pi' fun _ ↦ S.finite_toSet).subset hsub
    have hB_meas (t : ℕ) : MeasurableSet (B t) :=
      (Measurable.of_eval fun i : Fin t ↦ measurable_pi_apply i.1) (hE_fin t).measurableSet
    let T' : (ℕ → V) → ℝ≥0∞ :=
      fun ω ↦ 1 + ⨆ N : ℕ, ∑ t ∈ Finset.range N, (B (t + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
    have hT'_meas : Measurable T' :=
      (Measurable.iSup fun N ↦ Finset.measurable_sum (Finset.range N) fun t _ ↦
        measurable_const.indicator (hB_meas (t + 1))).const_add 1
    have hae : ∀ᵐ ω ∂μ, ∀ n : ℕ, ω n ∈ S := by
      rw [ae_all_iff]
      intro n
      rw [ae_iff]
      have hpre : {ω : ℕ → V | ω n ∉ S} = (fun ω ↦ ω n) ⁻¹' (S : Set V)ᶜ := rfl
      rw [hpre, ← Measure.map_apply (measurable_pi_apply n) (by trivial),
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ P.toMeasure) n,
        PMF.toMeasure_apply P (by trivial)]
      refine tsum_eq_zero_iff.mpr fun x ↦ ?_
      by_cases hx : x ∈ S
      · simp [hx]
      · have hP0 : P x = 0 := by
          rw [← not_ne_iff, ← PMF.mem_support_iff]
          intro hmem
          exact hx (hP.mem_toFinset.mpr hmem)
        rw [Set.indicator_of_mem hx, hP0]
    refine hT'_meas.aemeasurable.congr ?_
    filter_upwards [hae] with ω hω
    dsimp only [T']
    rw [← ENNReal.tsum_eq_iSup_nat]
    conv_rhs => rw [enat_toENNReal_eq_tsum_lt, tsum_eq_zero_add' CompleteLattice.summable]
    have h0 : (if ((0 : ℕ) : ℕ∞) < coverageStoppingTime F ω then (1 : ℝ≥0∞) else 0) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le (by simp)
        (one_le_coverageStoppingTime F ω)) h
    rw [h0]
    congr 1
    refine tsum_congr fun t ↦ ?_
    have hlt_iff : ((t + 1 : ℕ) : ℕ∞) < coverageStoppingTime F ω ↔
        Submodule.span F (Set.range fun i : Fin (t + 1) ↦ ω i) ≠ ⊤ := by
      rw [coverageStoppingTime_eq_subspaceStoppingTime_bot, subspaceStoppingTime_def]
      refine ⟨fun hlt htop ↦ ?_, fun hne ↦ lt_of_lt_of_le
        (WithTop.coe_lt_coe.mpr (t + 1).lt_succ_self)
        (le_sInf fun _ ⟨s, hs, h⟩ ↦ h ▸ WithTop.coe_le_coe.mpr ?_)⟩
      · have hle : sInf ((Nat.cast : ℕ → ℕ∞) ''
            {k : ℕ | (⊥ : Submodule F V) ⊔ Submodule.span F
              (Set.range fun i : Fin k ↦ ω i) = ⊤}) ≤
            ((t + 1 : ℕ) : ℕ∞) := sInf_le ⟨t + 1, by simpa using htop, rfl⟩
        exact absurd hle (not_le.mpr hlt)
      · by_contra! hst
        exact hne (top_unique ((by simpa using hs : Submodule.span F
          (Set.range fun i : Fin s ↦ ω i) = ⊤) ▸ Submodule.span_mono (by
          rintro _ ⟨i, rfl⟩; exact ⟨Fin.castLE (Nat.le_of_lt_succ hst) i, rfl⟩)))
    have hmem_iff : ω ∈ B (t + 1) ↔
        Submodule.span F (Set.range fun i : Fin (t + 1) ↦ ω i) ≠ ⊤ := by
      simp only [B, Set.mem_preimage, E, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro _ i
      exact hω i
    by_cases hmem : ω ∈ B (t + 1)
    · have hlt := hlt_iff.mpr (hmem_iff.mp hmem)
      rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    · have hnlt := mt hlt_iff.mp (mt hmem_iff.mpr hmem)
      rw [Set.indicator_of_notMem hmem, ite_eq_right_iff.mpr fun h ↦ absurd h hnlt]

/-- Left multiplication by an invertible matrix preserves `matrixCoverageDepth`. -/
theorem matrixCoverageDepth_mul_of_isUnit {F ρ ι : Type*} [Field F] [Finite F] [Fintype ρ]
    [DecidableEq ρ] [Fintype ι] [Nonempty ι] {A : Matrix ρ ρ F} (hA : IsUnit A)
    (G : Matrix ρ ι F) :
    matrixCoverageDepth (A * G) = matrixCoverageDepth G := by
  rw [matrixCoverageDepth_def, matrixCoverageDepth_def, colProbDist_mul,
    ← linearEquivOfIsUnit_toLinearMap hA]
  exact coverageDepth_map_linearEquiv (linearEquivOfIsUnit hA) (colProbDist G)

/-- Reindexing columns along an equivalence preserves `matrixCoverageDepth`. -/
theorem matrixCoverageDepth_submatrix_id {F ρ ι ι' : Type*} [Field F] [Fintype ι] [Nonempty ι]
    [Fintype ι'] [Nonempty ι'] (G : Matrix ρ ι F) (e : ι' ≃ ι) :
    matrixCoverageDepth (G.submatrix id e) = matrixCoverageDepth G := by
  rw [matrixCoverageDepth_def, matrixCoverageDepth_def, colProbDist_submatrix_id]

/-- Scaling columns by units preserves `matrixCoverageDepth`. -/
theorem matrixCoverageDepth_smul_cols {F ρ ι : Type*} [Field F] [Fintype ι] [Nonempty ι]
    (u : ι → Fˣ) (G : Matrix ρ ι F) :
    matrixCoverageDepth (Matrix.of fun r j ↦ (u j : F) * G r j) = matrixCoverageDepth G := by
  let : MeasurableSpace ι := ⊤
  let : MeasurableSpace (ρ → F) := ⊤
  set G' : Matrix ρ ι F := Matrix.of fun r j ↦ (u j : F) * G r j
  set μ₀ : Measure ι := (uniformColIdxPMF ι).toMeasure
  set μι : Measure (ℕ → ι) := Measure.infinitePi fun _ : ℕ ↦ μ₀
  have hcol' (j : ι) : G'.col j = (u j : F) • G.col j := by
    ext r; simp [G', Matrix.col_apply]
  have hmeasG : Measurable (fun J : ℕ → ι ↦ fun t ↦ G.col (J t)) :=
    Measurable.of_eval fun n ↦ Measurable.comp (fun _ _ ↦ trivial) (measurable_pi_apply n)
  have hmeasG' : Measurable (fun J : ℕ → ι ↦ fun t ↦ G'.col (J t)) :=
    Measurable.of_eval fun n ↦ Measurable.comp (fun _ _ ↦ trivial) (measurable_pi_apply n)
  have hG_meas : Measurable G.col := fun _ _ ↦ trivial
  have hG'_meas : Measurable G'.col := fun _ _ ↦ trivial
  have hmapG : Measure.infinitePi (fun _ : ℕ ↦ (colProbDist G).toMeasure) =
      μι.map (fun J : ℕ → ι ↦ fun t ↦ G.col (J t)) := by
    simp_rw [colProbDist_eq_map, ← PMF.toMeasure_map G.col (uniformColIdxPMF ι) hG_meas]
    exact (Measure.infinitePi_map_pi (fun _ : ℕ ↦ μ₀) fun _ ↦ hG_meas).symm
  have hmapG' : Measure.infinitePi (fun _ : ℕ ↦ (colProbDist G').toMeasure) =
      μι.map (fun J : ℕ → ι ↦ fun t ↦ G'.col (J t)) := by
    simp_rw [colProbDist_eq_map, ← PMF.toMeasure_map G'.col (uniformColIdxPMF ι) hG'_meas]
    exact (Measure.infinitePi_map_pi (fun _ : ℕ ↦ μ₀) fun _ ↦ hG'_meas).symm
  have hsupG : (colProbDist G).support.Finite := by
    rw [support_colProbDist]; exact Set.finite_range _
  have hsupG' : (colProbDist G').support.Finite := by
    rw [support_colProbDist]; exact Set.finite_range _
  have haeG := aemeasurable_toENNReal_coverageStoppingTime_of_finite_support (F := F) hsupG
  have haeG' := aemeasurable_toENNReal_coverageStoppingTime_of_finite_support (F := F) hsupG'
  dsimp only at haeG haeG'
  rw [hmapG] at haeG
  rw [hmapG'] at haeG'
  rw [matrixCoverageDepth_def, matrixCoverageDepth_def, coverageDepth_def, coverageDepth_def]
  dsimp only
  rw [hmapG', hmapG, lintegral_map' haeG' hmeasG'.aemeasurable,
    lintegral_map' haeG hmeasG.aemeasurable]
  congr 1
  refine lintegral_congr fun J ↦ ?_
  simp only [hcol', coverageStoppingTime_smul_cols]

/-- Two full-row-rank matrices generating the same code have equal `matrixCoverageDepth`. -/
theorem matrixCoverageDepth_eq_of_generatedBy_eq {F ρ₁ ρ₂ ι : Type*} [Field F] [Finite F]
    [Fintype ρ₁] [Fintype ρ₂] [Fintype ι] [Nonempty ι]
    {G₁ : Matrix ρ₁ ι F} {G₂ : Matrix ρ₂ ι F}
    (hli₁ : LinearIndependent F G₁.row) (hli₂ : LinearIndependent F G₂.row)
    (hgen : G₁.generatedBy = G₂.generatedBy) :
    matrixCoverageDepth G₁ = matrixCoverageDepth G₂ := by
  classical
  let C : LinearCode F ι := G₁.generatedBy
  have hG₁ : C.IsGeneratorMatrix G₁ := (LinearCode.isGeneratorMatrix_def C G₁).mpr rfl
  have hG₂ : C.IsGeneratorMatrix G₂ := (LinearCode.isGeneratorMatrix_def C G₂).mpr hgen.symm
  let e₁ : (ρ₁ → F) ≃ₗ[F] C := hG₁.encodingEquiv hli₁
  let e₂ : (ρ₂ → F) ≃ₗ[F] C := hG₂.encodingEquiv hli₂
  let Φ : (ρ₁ → F) ≃ₗ[F] (ρ₂ → F) := e₁.trans e₂.symm
  have hΦ (a : ρ₁ → F) : (Φ a) ᵥ* G₂ = a ᵥ* G₁ := by
    have h1 : (e₂ (Φ a) : ι → F) = (Φ a) ᵥ* G₂ :=
      hG₂.coe_encodingEquiv_apply hli₂ (Φ a)
    have h2 : (e₂ (Φ a) : ι → F) = (e₁ a : ι → F) := by
      simp [Φ]
    rw [← h1, h2]
    exact hG₁.coe_encodingEquiv_apply hli₁ a
  have hΦ_symm (b : ρ₂ → F) : (Φ.symm b) ᵥ* G₁ = b ᵥ* G₂ := by
    simpa using (hΦ (Φ.symm b)).symm
  let M : Matrix ρ₂ ρ₁ F := Matrix.of fun r₂ r₁ ↦ Φ.symm (Pi.single r₂ 1) r₁
  let N : Matrix ρ₁ ρ₂ F := Matrix.of fun r₁ r₂ ↦ Φ (Pi.single r₁ 1) r₂
  have hMN : M * N = 1 := by
    ext r₂ r₂'
    have hv : Φ.symm (Pi.single r₂ 1) =
        ∑ r₁ : ρ₁, Φ.symm (Pi.single r₂ 1) r₁ • Pi.single r₁ (1 : F) := by
      ext r₁'; simp [Pi.single_apply]
    have hΦv := congrFun (congrArg Φ hv) r₂'
    simp only [LinearEquiv.apply_symm_apply, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hΦv
    rw [Matrix.mul_apply]
    simpa [M, N, Matrix.one_apply, Pi.single_apply, eq_comm] using hΦv.symm
  have hNM : N * M = 1 := by
    ext r₁ r₁'
    have hv : Φ (Pi.single r₁ 1) =
        ∑ r₂ : ρ₂, Φ (Pi.single r₁ 1) r₂ • Pi.single r₂ (1 : F) := by
      ext r₂'; simp [Pi.single_apply]
    have hΦv := congrFun (congrArg Φ.symm hv) r₁'
    simp only [LinearEquiv.symm_apply_apply, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hΦv
    rw [Matrix.mul_apply]
    simpa [M, N, Matrix.one_apply, Pi.single_apply, eq_comm] using hΦv.symm
  let Ψ : (ρ₁ → F) ≃ₗ[F] (ρ₂ → F) :=
    LinearEquiv.ofLinearMap M.mulVecLin N.mulVecLin
      (LinearMap.ext fun x ↦ by simp [Matrix.mulVec_mulVec, hMN])
      (LinearMap.ext fun y ↦ by simp [Matrix.mulVec_mulVec, hNM])
  have hcol (j : ι) : Ψ (G₁.col j) = G₂.col j := by
    ext r₂
    have hvec := congrFun (hΦ_symm (Pi.single r₂ 1)) j
    rw [Matrix.single_vecMul, one_smul] at hvec
    simpa [Ψ, M, Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
      Matrix.col_apply] using hvec
  have hdist : colProbDist G₂ = (colProbDist G₁).map Ψ := by
    rw [colProbDist_eq_map, colProbDist_eq_map, PMF.map_comp]
    congr 1
    funext j
    exact (hcol j).symm
  rw [matrixCoverageDepth_def, matrixCoverageDepth_def, hdist]
  exact (coverageDepth_map_linearEquiv Ψ (colProbDist G₁)).symm

/-- Any two full-row-rank generator matrices of `C` have equal `matrixCoverageDepth`. -/
theorem matrixCoverageDepth_eq_of_isGeneratorMatrix {F ρ₁ ρ₂ ι : Type*} [Field F] [Finite F]
    [Fintype ρ₁] [Fintype ρ₂] [Fintype ι] [Nonempty ι] {C : LinearCode F ι}
    {G₁ : Matrix ρ₁ ι F} {G₂ : Matrix ρ₂ ι F}
    (hG₁ : C.IsGeneratorMatrix G₁) (hli₁ : LinearIndependent F G₁.row)
    (hG₂ : C.IsGeneratorMatrix G₂) (hli₂ : LinearIndependent F G₂.row) :
    matrixCoverageDepth G₁ = matrixCoverageDepth G₂ := by
  rw [LinearCode.isGeneratorMatrix_def] at hG₁ hG₂
  exact matrixCoverageDepth_eq_of_generatedBy_eq hli₁ hli₂ (hG₁.trans hG₂.symm)

end MatrixCoverageDepth

section CodeCoverageDepth

/-- Coverage depth $\mathbb{E}[\mathcal{C}]$ of a linear code $\mathcal{C} \subseteq F^\iota$.
-/
def codeCoverageDepth {F ι : Type*} [Field F] [Fintype ι] [Nonempty ι]
    (C : LinearCode F ι) : ℝ :=
  matrixCoverageDepth C.exists_isGeneratorMatrix.choose

/-- Definitional unfolding of `codeCoverageDepth`. -/
theorem codeCoverageDepth_def {F ι : Type*} [Field F] [Fintype ι] [Nonempty ι]
    (C : LinearCode F ι) :
    codeCoverageDepth C = matrixCoverageDepth C.exists_isGeneratorMatrix.choose := by
  unfold codeCoverageDepth; rfl

/-- `codeCoverageDepth C` equals `matrixCoverageDepth G` for any full-row-rank generator
matrix $G$. -/
theorem codeCoverageDepth_eq_matrixCoverageDepth {F ρ ι : Type*} [Field F] [Finite F]
    [Fintype ρ] [Fintype ι] [Nonempty ι] {C : LinearCode F ι} {G : Matrix ρ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    codeCoverageDepth C = matrixCoverageDepth G := by
  rw [codeCoverageDepth_def]
  have hspec := C.exists_isGeneratorMatrix.choose_spec
  exact matrixCoverageDepth_eq_of_isGeneratorMatrix hspec.1 hspec.2 hG hli

/-- `codeCoverageDepth C` equals `matrixCoverageDepth G` when $C = G.\mathrm{generatedBy}$ and
$G$ has full row rank. -/
theorem codeCoverageDepth_eq_matrixCoverageDepth_of_generatedBy {F ρ ι : Type*} [Field F]
    [Finite F] [Fintype ρ] [Fintype ι] [Nonempty ι] {C : LinearCode F ι} {G : Matrix ρ ι F}
    (hC : C = G.generatedBy) (hrank : G.rank = Fintype.card ρ) :
    codeCoverageDepth C = matrixCoverageDepth G := by
  have hli : LinearIndependent F G.row := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    simpa [Set.finrank, G.rank_eq_finrank_span_row] using hrank.symm
  exact codeCoverageDepth_eq_matrixCoverageDepth
    ((LinearCode.isGeneratorMatrix_def C G).mpr hC.symm) hli

/-- Reindexing coordinates preserves `codeCoverageDepth`. -/
@[simp]
theorem codeCoverageDepth_reindex {F ι ι' : Type*} [Field F] [Finite F] [Fintype ι] [Nonempty ι]
    [Fintype ι'] [Nonempty ι'] (C : LinearCode F ι) (e : ι' ≃ ι) :
    codeCoverageDepth (TauCeti.reindex C e) = codeCoverageDepth C := by
  obtain ⟨G, hG, hli⟩ := C.exists_isGeneratorMatrix
  have hG' : (TauCeti.reindex C e).IsGeneratorMatrix (G.submatrix id e) := by
    rw [LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_submatrix_equiv,
      (LinearCode.isGeneratorMatrix_def C G).mp hG, TauCeti.reindex_def]
  have hli' : LinearIndependent F (G.submatrix id e).row := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    have hr : (G.submatrix id e).rank = Fintype.card (Fin (Module.finrank F C)) := by
      rw [show G.submatrix id e = G.submatrix (Equiv.refl _) e from rfl,
        Matrix.rank_submatrix, hli.rank_matrix]
    simpa [Set.finrank, (G.submatrix id e).rank_eq_finrank_span_row] using hr.symm
  rw [codeCoverageDepth_eq_matrixCoverageDepth hG' hli',
    codeCoverageDepth_eq_matrixCoverageDepth hG hli, matrixCoverageDepth_submatrix_id]

/-- Monomially equivalent linear codes have the same coverage depth. -/
theorem IsMonomialEquivalent.codeCoverageDepth_eq {F ι κ : Type*} [Field F]
    [Finite F] [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {C : LinearCode F ι} {D : LinearCode F κ} (h : IsMonomialEquivalent C D) :
    codeCoverageDepth C = codeCoverageDepth D := by
  rw [TauCeti.isMonomialEquivalent_iff] at h
  obtain ⟨u, e, hmap⟩ := h
  obtain ⟨G, hG, hli⟩ := C.exists_isGeneratorMatrix
  let G₁ : Matrix (Fin (Module.finrank F C)) ι F := Matrix.of fun r j ↦ (u j : F) * G r j
  let G₂ : Matrix (Fin (Module.finrank F C)) κ F := G₁.submatrix id e.symm
  have hrow (r : Fin (Module.finrank F C)) : G₂.row r = monomialEquiv u e (G.row r) := by
    ext k
    simp [G₂, G₁, Matrix.row_apply, monomialEquiv_apply]
  have hG₂ : D.IsGeneratorMatrix G₂ := by
    rw [LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_eq_span_rows,
      show Set.range G₂.row = (monomialEquiv u e : (ι → F) →ₗ[F] (κ → F)) '' Set.range G.row
        from by ext y; simp [hrow],
      ← Submodule.map_span, ← Matrix.generatedBy_eq_span_rows,
      (LinearCode.isGeneratorMatrix_def C G).mp hG]
    exact hmap
  have hli₂ : LinearIndependent F G₂.row := by
    rw [show G₂.row = (monomialEquiv u e : (ι → F) →ₗ[F] (κ → F)) ∘ G.row from funext hrow]
    exact hli.map' _ (LinearEquiv.ker _)
  rw [codeCoverageDepth_eq_matrixCoverageDepth hG hli,
    codeCoverageDepth_eq_matrixCoverageDepth hG₂ hli₂,
    matrixCoverageDepth_submatrix_id G₁ e.symm, matrixCoverageDepth_smul_cols]

/-- Permutation-equivalent linear codes have the same coverage depth. -/
theorem IsPermutationEquivalent.codeCoverageDepth_eq {F ι κ : Type*} [Field F]
    [Finite F] [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {C : LinearCode F ι} {D : LinearCode F κ} (h : IsPermutationEquivalent C D) :
    codeCoverageDepth C = codeCoverageDepth D :=
  IsMonomialEquivalent.codeCoverageDepth_eq h.isMonomialEquivalent

/-- Every linear code over a finite field has coverage depth at least `1`. -/
theorem one_le_codeCoverageDepth {F ι : Type*} [Field F] [Finite F] [Fintype ι] [Nonempty ι]
    (C : LinearCode F ι) : 1 ≤ codeCoverageDepth C := by
  obtain ⟨G, hG, hli⟩ := C.exists_isGeneratorMatrix
  rw [codeCoverageDepth_eq_matrixCoverageDepth hG hli]
  exact one_le_matrixCoverageDepth hli.rank_matrix

/-- Every linear code over a finite field has strictly positive coverage depth. -/
theorem codeCoverageDepth_pos {F ι : Type*} [Field F] [Finite F] [Fintype ι] [Nonempty ι]
    (C : LinearCode F ι) : 0 < codeCoverageDepth C :=
  lt_of_lt_of_le zero_lt_one (one_le_codeCoverageDepth C)

end CodeCoverageDepth

section OptimalCoverageDepth

/-- Optimal coverage depth $\mathbb{E}_{\mathrm{opt}}[n, k]_q$: minimum of
$\mathbb{E}[\mathcal{C}]$ over $k$-dimensional linear codes $\mathcal{C} \subseteq F^n$
(defined as `0` when $n = 0$). -/
def optCoverageDepth (F : Type*) [Field F] (n k : ℕ) : ℝ :=
  if hn : 0 < n then
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    sInf {x : ℝ | ∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧ x = codeCoverageDepth C}
  else 0

/-- Definitional unfolding of `optCoverageDepth`. -/
theorem optCoverageDepth_def (F : Type*) [Field F] (n k : ℕ) :
    optCoverageDepth F n k = if hn : 0 < n then
      let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      sInf {x : ℝ | ∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧ x = codeCoverageDepth C}
    else 0 := by
  unfold optCoverageDepth; rfl

/-- When $n = 0$, `optCoverageDepth F 0 k` is `0`. -/
@[simp]
theorem optCoverageDepth_zero (F : Type*) [Field F] (k : ℕ) :
    optCoverageDepth F 0 k = 0 := by
  rw [optCoverageDepth_def, dite_eq_right_iff]
  exact fun h ↦ absurd h (lt_irrefl 0)

/-- Unfolding `optCoverageDepth` for positive blocklength $n$. -/
theorem optCoverageDepth_of_pos (F : Type*) [Field F] {n : ℕ} (hn : 0 < n) (k : ℕ) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    optCoverageDepth F n k = sInf {x : ℝ | ∃ C : LinearCode F (Fin n),
      Module.finrank F C = k ∧ x = codeCoverageDepth C} := by
  rw [optCoverageDepth_def]
  split_ifs
  rfl

private lemma exists_linearCode_finrank_eq (F : Type*) [Field F] {n k : ℕ} (hkn : k ≤ n) :
    ∃ C : LinearCode F (Fin n), Module.finrank F C = k := by
  classical
  let f : Fin k → (Fin n → F) := fun i ↦ Pi.single (Fin.castLE hkn i) 1
  have hli : LinearIndependent F f :=
    (Pi.linearIndependent_single_one (Fin n) F).comp (Fin.castLE hkn) (Fin.castLE_injective hkn)
  refine ⟨Submodule.span F (Set.range f), ?_⟩
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- `optCoverageDepth F n k` is at most the coverage depth of any $k$-dimensional code of length
$n$. -/
theorem optCoverageDepth_le {F : Type*} [Field F] {n k : ℕ} [Nonempty (Fin n)]
    {C : LinearCode F (Fin n)} (hC : Module.finrank F C = k) :
    optCoverageDepth F n k ≤ codeCoverageDepth C := by
  have hn : 0 < n := by simpa [Fintype.card_fin] using (Fintype.card_pos (α := Fin n))
  rw [optCoverageDepth_of_pos F hn k]
  refine csInf_le ⟨0, ?_⟩ ⟨C, hC, rfl⟩
  rintro x ⟨C', _, rfl⟩
  rw [codeCoverageDepth_def, matrixCoverageDepth_def, coverageDepth_def]
  exact ENNReal.toReal_nonneg

/-- For $0 < n$ and $k \le n$ over a finite field, some code attains `optCoverageDepth F n k`. -/
theorem exists_code_eq_optCoverageDepth {F : Type*} [Field F] [Finite F] {n k : ℕ}
    (hn : 0 < n) (hkn : k ≤ n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    ∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧
      codeCoverageDepth C = optCoverageDepth F n k := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : Fintype (LinearCode F (Fin n)) := Fintype.ofFinite _
  let s : Finset (LinearCode F (Fin n)) := Finset.univ.filter fun C ↦ Module.finrank F C = k
  have hs : s.Nonempty := by
    obtain ⟨C₀, hC₀⟩ := exists_linearCode_finrank_eq F hkn
    exact ⟨C₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC₀⟩⟩
  obtain ⟨C, hCs, hCmin⟩ := Finset.exists_min_image s codeCoverageDepth hs
  have hCk : Module.finrank F C = k := (Finset.mem_filter.mp hCs).2
  refine ⟨C, hCk, le_antisymm ?_ (optCoverageDepth_le hCk)⟩
  rw [optCoverageDepth_of_pos F hn k]
  refine le_csInf ⟨codeCoverageDepth C, C, hCk, rfl⟩ ?_
  rintro x ⟨C', hC'k, rfl⟩
  exact hCmin C' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC'k⟩)

/-- For $0 < n$ over a finite field, `optCoverageDepth` equals the infimum of
`matrixCoverageDepth` over full-rank $k \times n$ matrices. -/
theorem optCoverageDepth_eq_sInf_matrix (F : Type*) [Field F] [Finite F] {n : ℕ}
    (hn : 0 < n) (k : ℕ) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    optCoverageDepth F n k =
      sInf {x : ℝ | ∃ G : Matrix (Fin k) (Fin n) F, G.rank = k ∧ x = matrixCoverageDepth G} := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [optCoverageDepth_of_pos F hn k]
  congr 1
  ext x
  constructor
  · rintro ⟨C, hCk, rfl⟩
    obtain ⟨G₀, hG₀, hli₀⟩ := C.exists_isGeneratorMatrix
    let e : Fin k ≃ Fin (Module.finrank F C) := finCongr hCk.symm
    let G : Matrix (Fin k) (Fin n) F := G₀.submatrix e id
    have hli : LinearIndependent F G.row := hli₀.comp e e.injective
    have hG : C.IsGeneratorMatrix G := by
      rw [LinearCode.isGeneratorMatrix_def]
      exact (Matrix.generatedBy_submatrix_rows_eq_of_surjective G₀ e e.surjective).trans
        ((LinearCode.isGeneratorMatrix_def C G₀).mp hG₀)
    refine ⟨G, ?_, codeCoverageDepth_eq_matrixCoverageDepth hG hli⟩
    simpa [Fintype.card_fin] using hli.rank_matrix
  · rintro ⟨G, hrank, rfl⟩
    refine ⟨G.generatedBy, ?_, (codeCoverageDepth_eq_matrixCoverageDepth_of_generatedBy rfl
      (by simpa [Fintype.card_fin] using hrank)).symm⟩
    rw [Matrix.finrank_generatedBy, hrank]

/-- Lower bound characterization of `optCoverageDepth F n k` in terms of all $k$-dimensional
codes. -/
theorem le_optCoverageDepth_iff {F : Type*} [Field F] {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (a : ℝ) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    a ≤ optCoverageDepth F n k ↔
      ∀ C : LinearCode F (Fin n), Module.finrank F C = k → a ≤ codeCoverageDepth C := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun h C hC ↦ le_trans h (optCoverageDepth_le hC), fun h ↦ ?_⟩
  rw [optCoverageDepth_of_pos F hn k]
  obtain ⟨C₀, hC₀⟩ := exists_linearCode_finrank_eq F hkn
  refine le_csInf ⟨codeCoverageDepth C₀, C₀, hC₀, rfl⟩ ?_
  rintro x ⟨C, hCk, rfl⟩
  exact h C hCk

/-- Lower bound characterization of `optCoverageDepth F n k` over full-rank $k \times n$ matrices.
-/
theorem le_optCoverageDepth_iff_matrix {F : Type*} [Field F] [Finite F] {n k : ℕ} (hn : 0 < n)
    (hkn : k ≤ n) (a : ℝ) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    a ≤ optCoverageDepth F n k ↔
      ∀ G : Matrix (Fin k) (Fin n) F, G.rank = k → a ≤ matrixCoverageDepth G := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [optCoverageDepth_eq_sInf_matrix F hn k]
  constructor
  · intro h G hrank
    refine le_trans h (csInf_le ⟨0, ?_⟩ ⟨G, hrank, rfl⟩)
    rintro x ⟨G', _, rfl⟩
    rw [matrixCoverageDepth_def, coverageDepth_def]
    exact ENNReal.toReal_nonneg
  · intro h
    obtain ⟨C₀, hC₀⟩ := exists_linearCode_finrank_eq F hkn
    obtain ⟨G₀, _, hli₀⟩ := C₀.exists_isGeneratorMatrix
    let G₁ : Matrix (Fin k) (Fin n) F := G₀.submatrix (finCongr hC₀.symm) id
    have hli₁ : LinearIndependent F G₁.row :=
      hli₀.comp (finCongr hC₀.symm) (finCongr hC₀.symm).injective
    have hrank₁ : G₁.rank = k := by simpa [Fintype.card_fin] using hli₁.rank_matrix
    refine le_csInf ⟨matrixCoverageDepth G₁, G₁, hrank₁, rfl⟩ ?_
    rintro x ⟨G, hrank, rfl⟩
    exact h G hrank

/-- For $0 < n$ and $k \le n$ over a finite field, `optCoverageDepth F n k` is at least `1`. -/
theorem one_le_optCoverageDepth {F : Type*} [Field F] [Finite F] {n k : ℕ} (hn : 0 < n)
    (hkn : k ≤ n) : 1 ≤ optCoverageDepth F n k := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨C, _, hC⟩ := exists_code_eq_optCoverageDepth (F := F) hn hkn
  rw [← hC]
  exact one_le_codeCoverageDepth C

/-- For $0 < n$ and $k \le n$ over a finite field, `optCoverageDepth F n k` is strictly positive.
-/
theorem optCoverageDepth_pos {F : Type*} [Field F] [Finite F] {n k : ℕ} (hn : 0 < n)
    (hkn : k ≤ n) : 0 < optCoverageDepth F n k :=
  lt_of_lt_of_le zero_lt_one (one_le_optCoverageDepth hn hkn)

end OptimalCoverageDepth

end Papers.arxiv_2610_07370
