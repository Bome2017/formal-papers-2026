module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. M. Encinas, K. Kranthi Priya, K. C.
   Sivakumar, "Graphs of Moore-Penrose inverse of matrices possessing the treeangle property",
   arXiv:2609.25983, https://arxiv.org/abs/2609.25983. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_25983/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
public import PaperLib.LinearAlgebra.Matrix.Treeangle
public import PaperLib.NumericalAnalysis.LinearAlgebra.SchurMultigrid
public import Mathlib.Algebra.Order.Star.Real

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Section 1: Preliminaries, Klein's Theorems, Full-Rank Factorization, and Tree-Edge Splitting

This module formalizes Section 1 ("Introduction") of A. M. Encinas, K. Kranthi Priya, and
K. C. Sivakumar, *Graphs of Moore-Penrose inverse of matrices possessing the treeangle property*
(`arXiv:2609.25983`, `Treeangle_property_paper_preprint.tex`,
lines 109–283), proved under standard Lean axioms.

## Source correspondence

* Lines 111–123 (Graph preliminaries): `exists_two_isPendant_of_isTree`,
  `isTree_comap_castSucc_of_isPendant`, `existsUnique_neighbor_of_isPendant_last`,
  `one_lt_degree_of_adj_isPendant_last`, `leadingPrincipal`, `deleteLastGraph`,
  `isTree_deleteLastGraph_of_isPendant`, `HasTreeangle.leadingPrincipal`,
  `IsWeaklyTreediagonal.leadingPrincipal`, `IsTreediagonal.leadingPrincipal`.
* Lines 125–136 (Associated graph `G(A)` and reducibility): `supportGraph_adj_iff`,
  `isWeaklyTreediagonal_iff_supportGraph_le`, `isTreediagonal_iff_supportGraph_eq`,
  `supportGraph_transpose`, `supportGraph_submatrix_iso`, `IsReducible`, `IsIrreducible`,
  `exists_isTreediagonal_and_isReducible`, `isWeaklyTreediagonal_pathGraph_iff_isTridiagonal`,
  `isTreediagonal_pathGraph_iff_tridiagonal_and_nonzero`,
  `isTreediagonal_pathGraph_iff_tridiagonal_and_abs_pos`.
* Lines 137–174 (Pair minors, Remarks 1.1–1.3, Klein Theorems 1.4 and 1.5): `pairMinor`,
  `treediagonal_diagonal_mul_diagonal` (`\label{diagtree}`),
  `triangleProperty_principal_submatrix` (`\label{psub}`),
  `singular_of_triangleProperty_minor_zero` (`\label{inv}`),
  `klein_direct_weak_and_formula`, `klein_direct_formula_of_nontrivial`, `klein_direct_strict`,
  `klein_direct_strict_counterexample`, `klein_direct_strict_literal_false` (`\label{klein1}`,
  `\eqref{invfor}`), and `klein_converse` (`\label{klein2}`).
* Lines 176–186 (Moore–Penrose review and full-rank factorization): `pinv_transpose`,
  `exists_fullRank_factorization_of_ne_zero`, `isUnit_transpose_mul_of_rank_eq`,
  `isUnit_mul_transpose_of_rank_eq`, `pinv_eq_of_fullRank_mul`,
  `pinv_eq_pinv_mul_pinv_of_fullRank_mul`.
* Lines 256–282 (Lemma 1.8 and Remark 1.9): `IsBlockDiagonalSplit`, `nztreeangle_counterexample`,
  `nztreeangle_literal_false`, `bridgeSplitEquiv`, `nztreeangle_offDiag_eq_zero`,
  `nztreeangle_repaired` (`\label{nztreeangle}`), `isBlockDiagonalSplit_of_nztreeangle`,
  `pinv_fromBlocks_diag_real`, `pinv_blockDiagonal_real`, `pinv_blockDiagonal'_real`, and
  `pinv_submatrix_bridgeSplitEquiv` (`\label{rnztreeangle}`).
-/

public section

open SimpleGraph Matrix

namespace Papers.arxiv_2609_25983

/-! ### 1. Graph Preliminaries and Leading Principal Deletions -/

section GraphPreliminaries

/-- Every finite tree on at least two vertices has at least two distinct pendant vertices. -/
theorem exists_two_isPendant_of_isTree {V : Type*} [Fintype V] {Γ : SimpleGraph V}
    [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) (hcard : 2 ≤ Fintype.card V) :
    ∃ u v : V, Γ.IsPendant u ∧ Γ.IsPendant v ∧ u ≠ v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le (by omega) hcard)
  obtain ⟨u, v, huv, hu, hv⟩ := hΓ.exists_ne_and_degree_eq_one
  exact ⟨u, v, isPendant_iff.mpr hu, isPendant_iff.mpr hv, huv⟩

/-- Deleting a pendant last vertex `Fin.last n` from a tree `Γ` on `Fin (n + 1)` leaves a tree
`Γ.comap Fin.castSucc` on `Fin n`. -/
theorem isTree_comap_castSucc_of_isPendant {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))}
    [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) (hpend : Γ.IsPendant (Fin.last n)) :
    (Γ.comap Fin.castSucc).IsTree := by
  have hdeg : Γ.degree (Fin.last n) = 1 := isPendant_iff.mp hpend
  have hconn_ind : (Γ.induce ({Fin.last n}ᶜ : Set (Fin (n + 1)))).Connected :=
    hΓ.connected.induce_compl_singleton_of_degree_eq_one hdeg
  have hacyc_ind : (Γ.induce ({Fin.last n}ᶜ : Set (Fin (n + 1)))).IsAcyclic :=
    hΓ.isAcyclic.induce _
  have htree_ind : (Γ.induce ({Fin.last n}ᶜ : Set (Fin (n + 1)))).IsTree :=
    ⟨hconn_ind, hacyc_ind⟩
  let e : (Γ.comap Fin.castSucc) ≃g (Γ.induce ({Fin.last n}ᶜ : Set (Fin (n + 1)))) :=
    { toFun := fun i ↦ ⟨i.castSucc, Fin.castSucc_ne_last i⟩
      invFun := fun x ↦ x.1.castPred x.2
      left_inv := fun i ↦ Fin.castPred_castSucc
      right_inv := fun x ↦ Subtype.ext (Fin.castSucc_castPred x.1 x.2)
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  exact (SimpleGraph.Iso.isTree_iff e).mpr htree_ind

/-- A pendant last vertex `Fin.last n` has a unique neighbor `r : Fin n`. -/
theorem existsUnique_neighbor_of_isPendant_last {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))}
    [DecidableRel Γ.Adj] (hpend : Γ.IsPendant (Fin.last n)) :
    ∃! r : Fin n, Γ.Adj r.castSucc (Fin.last n) := by
  obtain ⟨u, hu, huniq⟩ := hpend.existsUnique_adj
  have hne : u ≠ Fin.last n := (Γ.ne_of_adj hu).symm
  refine ⟨u.castPred hne, ?_, fun r hr ↦ ?_⟩
  · simpa only [Fin.castSucc_castPred] using hu.symm
  · have hru : r.castSucc = u := huniq r.castSucc hr.symm
    exact Fin.castSucc_injective n (by simpa only [Fin.castSucc_castPred] using hru)

/-- If `Γ` is a tree on `Fin (n + 1)` with `2 ≤ n` (`3 ≤ n + 1`) and `Fin.last n` is pendant,
then its neighbor `r.castSucc` is an interior vertex (`1 < Γ.degree r.castSucc`). -/
theorem one_lt_degree_of_adj_isPendant_last {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))}
    [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) (hpend : Γ.IsPendant (Fin.last n))
    (hn : 2 ≤ n) {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n)) :
    1 < Γ.degree r.castSucc := by
  have htree : (Γ.comap Fin.castSucc).IsTree := isTree_comap_castSucc_of_isPendant hΓ hpend
  have : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp
      (by simpa only [Fintype.card_fin] using (by omega : 1 < n))
  obtain ⟨u, hu_ne⟩ := exists_ne r
  obtain ⟨p⟩ := htree.connected r u
  cases p with
  | nil => exact (hu_ne rfl).elim
  | @cons _ w _ hrw _ =>
    have hmem₁ : Fin.last n ∈ Γ.neighborFinset r.castSucc :=
      (mem_neighborFinset Γ r.castSucc (Fin.last n)).mpr hr
    have hmem₂ : w.castSucc ∈ Γ.neighborFinset r.castSucc :=
      (mem_neighborFinset Γ r.castSucc w.castSucc).mpr hrw
    have hsub : ({w.castSucc, Fin.last n} : Finset (Fin (n + 1))) ⊆
        Γ.neighborFinset r.castSucc := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (Fin.castSucc_ne_last w), card_neighborFinset_eq_degree] at hcard
    exact lt_of_lt_of_le (by omega) hcard

/-- The leading principal submatrix of order `n` obtained by deleting the last row and column. -/
def leadingPrincipal {n : ℕ} {R : Type*} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix (Fin n) (Fin n) R :=
  A.submatrix Fin.castSucc Fin.castSucc

/-- Definitional expansion of `leadingPrincipal`. -/
theorem leadingPrincipal_def {n : ℕ} {R : Type*}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    leadingPrincipal A = A.submatrix Fin.castSucc Fin.castSucc := by
  rfl

/-- Entrywise evaluation of `leadingPrincipal`. -/
@[simp]
theorem leadingPrincipal_apply {n : ℕ} {R : Type*}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin n) :
    leadingPrincipal A i j = A i.castSucc j.castSucc := by
  rfl

/-- Transposition commutes with `leadingPrincipal`. -/
@[simp]
theorem leadingPrincipal_transpose {n : ℕ} {R : Type*}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    leadingPrincipal Aᵀ = (leadingPrincipal A)ᵀ := by
  ext i j
  simp [leadingPrincipal_apply]

/-- The subgraph of `Γ : SimpleGraph (Fin (n + 1))` obtained by deleting `Fin.last n`. -/
def deleteLastGraph {n : ℕ} (Γ : SimpleGraph (Fin (n + 1))) : SimpleGraph (Fin n) :=
  Γ.comap Fin.castSucc

/-- Definitional expansion of `deleteLastGraph`. -/
theorem deleteLastGraph_def {n : ℕ} (Γ : SimpleGraph (Fin (n + 1))) :
    deleteLastGraph Γ = Γ.comap Fin.castSucc := by
  rfl

/-- Adjacency characterization for `deleteLastGraph`. -/
@[simp]
theorem deleteLastGraph_adj {n : ℕ} (Γ : SimpleGraph (Fin (n + 1))) (i j : Fin n) :
    (deleteLastGraph Γ).Adj i j ↔ Γ.Adj i.castSucc j.castSucc := by
  rw [deleteLastGraph_def]
  rfl

/-- Deleting a pendant last vertex from a tree yields a tree `deleteLastGraph Γ`. -/
theorem isTree_deleteLastGraph_of_isPendant {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))}
    [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) (hpend : Γ.IsPendant (Fin.last n)) :
    (deleteLastGraph Γ).IsTree := by
  rw [deleteLastGraph_def]
  exact isTree_comap_castSucc_of_isPendant hΓ hpend

/-- The leading principal submatrix inherits the `deleteLastGraph Γ`-treeangle property. -/
theorem HasTreeangle.leadingPrincipal {n : ℕ} {R : Type*} [Mul R]
    {Γ : SimpleGraph (Fin (n + 1))} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hA : A.HasTreeangle Γ) :
    (leadingPrincipal A).HasTreeangle (deleteLastGraph Γ) := by
  rw [hasTreeangle_def] at hA ⊢
  intro i j k p hp hk
  let f : deleteLastGraph Γ →g Γ :=
    { toFun := Fin.castSucc
      map_rel' := fun h ↦ (deleteLastGraph_adj Γ _ _).mp h }
  let p' : Γ.Walk (f i) (f j) := p.map f
  have hp' : p'.IsPath := hp.map (Fin.castSucc_injective n)
  have hk' : f k ∈ p'.support := by
    rw [show p'.support = p.support.map f from Walk.support_map f p]
    exact List.mem_map_of_mem hk
  rw [leadingPrincipal_apply, leadingPrincipal_apply, leadingPrincipal_apply,
    leadingPrincipal_apply]
  exact hA p' hp' hk'

/-- The leading principal submatrix inherits weak `deleteLastGraph Γ`-treediagonality. -/
theorem IsWeaklyTreediagonal.leadingPrincipal {n : ℕ} {R : Type*} [Zero R]
    {Γ : SimpleGraph (Fin (n + 1))} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hA : A.IsWeaklyTreediagonal Γ) :
    (leadingPrincipal A).IsWeaklyTreediagonal (deleteLastGraph Γ) := by
  rw [isWeaklyTreediagonal_iff] at hA ⊢
  intro i j hij hnot
  rw [leadingPrincipal_apply]
  exact hA i.castSucc j.castSucc ((Fin.castSucc_injective n).ne hij)
    (fun h ↦ hnot ((deleteLastGraph_adj Γ i j).mpr h))

/-- The leading principal submatrix inherits strict `deleteLastGraph Γ`-treediagonality. -/
theorem IsTreediagonal.leadingPrincipal {n : ℕ} {R : Type*} [Zero R]
    {Γ : SimpleGraph (Fin (n + 1))} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hA : A.IsTreediagonal Γ) :
    (leadingPrincipal A).IsTreediagonal (deleteLastGraph Γ) := by
  rw [isTreediagonal_iff] at hA ⊢
  refine ⟨IsWeaklyTreediagonal.leadingPrincipal hA.1, fun i j hij ↦ ?_⟩
  simpa only [leadingPrincipal_apply] using
    hA.2 i.castSucc j.castSucc ((deleteLastGraph_adj Γ i j).mp hij)

end GraphPreliminaries

/-! ### 2. Associated Graph `G(A)` and Reducibility -/

section SupportGraphAndReducibility

/-- Adjacency characterization for the associated graph `A.symmSupportGraph`. -/
theorem supportGraph_adj_iff {V R : Type*} [Zero R] (A : Matrix V V R) (i j : V) :
    A.symmSupportGraph.Adj i j ↔ i ≠ j ∧ (A i j ≠ 0 ∨ A j i ≠ 0) :=
  symmSupportGraph_adj A i j

/-- `A` is weakly `Γ`-treediagonal iff `A.symmSupportGraph ≤ Γ`. -/
theorem isWeaklyTreediagonal_iff_supportGraph_le {V R : Type*} [Zero R]
    {Γ : SimpleGraph V} {A : Matrix V V R} :
    A.IsWeaklyTreediagonal Γ ↔ A.symmSupportGraph ≤ Γ := by
  rw [isWeaklyTreediagonal_iff]
  refine ⟨fun h i j hadj ↦ ?_, fun h i j hij hnot ↦ ?_⟩
  · rcases (supportGraph_adj_iff A i j).mp hadj with ⟨hij, hne⟩
    by_contra hnot
    rcases hne with h1 | h2
    · exact h1 (h i j hij hnot)
    · exact h2 (h j i hij.symm fun hadj' ↦ hnot hadj'.symm)
  · by_contra hzero
    exact hnot (h ((supportGraph_adj_iff A i j).mpr ⟨hij, Or.inl hzero⟩))

/-- `A` is strictly `Γ`-treediagonal iff `A.symmSupportGraph = Γ`. -/
theorem isTreediagonal_iff_supportGraph_eq {V R : Type*} [Zero R]
    {Γ : SimpleGraph V} {A : Matrix V V R} :
    A.IsTreediagonal Γ ↔ A.symmSupportGraph = Γ := by
  rw [isTreediagonal_iff]
  refine ⟨fun ⟨hw, he⟩ ↦ le_antisymm (isWeaklyTreediagonal_iff_supportGraph_le.mp hw) ?_,
    fun h ↦ ⟨isWeaklyTreediagonal_iff_supportGraph_le.mpr h.le, fun i j hij ↦ ?_⟩⟩
  · intro i j hij
    exact (supportGraph_adj_iff A i j).mpr ⟨Γ.ne_of_adj hij, he i j hij⟩
  · exact ((supportGraph_adj_iff A i j).mp (h.symm ▸ hij)).2

/-- Transposition preserves the associated graph `symmSupportGraph`. -/
@[simp]
theorem supportGraph_transpose {V R : Type*} [Zero R] (A : Matrix V V R) :
    Aᵀ.symmSupportGraph = A.symmSupportGraph := by
  ext i j
  simp [or_comm]

/-- Simultaneous bijective reindexing induces a graph isomorphism of associated graphs. -/
def supportGraph_submatrix_iso {V W R : Type*} [Zero R] (A : Matrix V V R) (e : W ≃ V) :
    (A.submatrix e e).symmSupportGraph ≃g A.symmSupportGraph where
  toEquiv := e
  map_rel_iff' := by
    intro i j
    simp

/-- Definitional expansion of `supportGraph_submatrix_iso`. -/
theorem supportGraph_submatrix_iso_def {V W R : Type*} [Zero R] (A : Matrix V V R) (e : W ≃ V) :
    (supportGraph_submatrix_iso A e).toEquiv = e := by
  rfl

/-- Evaluation of `supportGraph_submatrix_iso`. -/
@[simp]
theorem supportGraph_submatrix_iso_apply {V W R : Type*} [Zero R] (A : Matrix V V R) (e : W ≃ V)
    (i : W) :
    supportGraph_submatrix_iso A e i = e i := by
  rfl

/-- Inverse evaluation of `supportGraph_submatrix_iso`. -/
@[simp]
theorem supportGraph_submatrix_iso_symm_apply {V W R : Type*} [Zero R] (A : Matrix V V R)
    (e : W ≃ V) (i : V) :
    (supportGraph_submatrix_iso A e).symm i = e.symm i := by
  rfl

/-- A square matrix `A` is *reducible* if there exists a permutation reindexing
`e : Fin m₁ ⊕ Fin m₂ ≃ V` with `0 < m₁` and `0 < m₂` making the lower-left off-diagonal block
vanish. -/
def IsReducible {V R : Type*} [Zero R] (A : Matrix V V R) : Prop :=
  ∃ (m₁ m₂ : ℕ), 0 < m₁ ∧ 0 < m₂ ∧ ∃ (e : Fin m₁ ⊕ Fin m₂ ≃ V),
    ∀ i : Fin m₂, ∀ j : Fin m₁, A (e (Sum.inr i)) (e (Sum.inl j)) = 0

/-- Definitional expansion of `IsReducible`. -/
theorem isReducible_def {V R : Type*} [Zero R] (A : Matrix V V R) :
    IsReducible A ↔
      ∃ (m₁ m₂ : ℕ), 0 < m₁ ∧ 0 < m₂ ∧ ∃ (e : Fin m₁ ⊕ Fin m₂ ≃ V),
        ∀ i : Fin m₂, ∀ j : Fin m₁, A (e (Sum.inr i)) (e (Sum.inl j)) = 0 :=
  Iff.rfl

/-- Characterization of `IsReducible` in terms of `fromBlocks`. -/
theorem isReducible_iff_exists_fromBlocks {V R : Type*} [Zero R] (A : Matrix V V R) :
    IsReducible A ↔
      ∃ (m₁ m₂ : ℕ), 0 < m₁ ∧ 0 < m₂ ∧ ∃ (e : Fin m₁ ⊕ Fin m₂ ≃ V)
        (B₁₁ : Matrix (Fin m₁) (Fin m₁) R) (B₁₂ : Matrix (Fin m₁) (Fin m₂) R)
        (B₂₂ : Matrix (Fin m₂) (Fin m₂) R),
        A.submatrix e e = fromBlocks B₁₁ B₁₂ 0 B₂₂ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m₁, m₂, hm₁, hm₂, e, hzero⟩
    refine ⟨m₁, m₂, hm₁, hm₂, e, (A.submatrix e e).toBlocks₁₁, (A.submatrix e e).toBlocks₁₂,
      (A.submatrix e e).toBlocks₂₂, ?_⟩
    ext (i | i) (j | j)
    · rfl
    · rfl
    · exact hzero i j
    · rfl
  · rintro ⟨m₁, m₂, hm₁, hm₂, e, B₁₁, B₁₂, B₂₂, hblocks⟩
    refine ⟨m₁, m₂, hm₁, hm₂, e, fun i j ↦ ?_⟩
    have h := congrFun (congrFun hblocks (Sum.inr i)) (Sum.inl j)
    simpa [fromBlocks_apply₂₁] using h

/-- Transposition preserves reducibility. -/
theorem isReducible_transpose_iff {V R : Type*} [Zero R] {A : Matrix V V R} :
    IsReducible Aᵀ ↔ IsReducible A := by
  refine ⟨fun ⟨m₁, m₂, hm₁, hm₂, e, hzero⟩ ↦ ?_, fun ⟨m₁, m₂, hm₁, hm₂, e, hzero⟩ ↦ ?_⟩
  · refine ⟨m₂, m₁, hm₂, hm₁, (Equiv.sumComm (Fin m₂) (Fin m₁)).trans e, fun i j ↦ ?_⟩
    simpa using hzero j i
  · refine ⟨m₂, m₁, hm₂, hm₁, (Equiv.sumComm (Fin m₂) (Fin m₁)).trans e, fun i j ↦ ?_⟩
    simpa using hzero j i

/-- A square matrix `A` is *irreducible* if it is not reducible. -/
def IsIrreducible {V R : Type*} [Zero R] (A : Matrix V V R) : Prop :=
  ¬ IsReducible A

/-- Definitional expansion of `IsIrreducible`. -/
theorem isIrreducible_def {V R : Type*} [Zero R] (A : Matrix V V R) :
    IsIrreducible A ↔ ¬ IsReducible A :=
  Iff.rfl

/-- Characterization of `IsIrreducible`. -/
@[simp]
theorem isIrreducible_iff {V R : Type*} [Zero R] {A : Matrix V V R} :
    IsIrreducible A ↔ ¬ IsReducible A :=
  Iff.rfl

/-- Transposition preserves irreducibility. -/
theorem isIrreducible_transpose_iff {V R : Type*} [Zero R] {A : Matrix V V R} :
    IsIrreducible Aᵀ ↔ IsIrreducible A := by
  simp [isReducible_transpose_iff]

/-- A `Γ`-treediagonal matrix on a tree `Γ` can be reducible (witness on `pathGraph 3`). -/
theorem exists_isTreediagonal_and_isReducible :
    ∃ (Γ : SimpleGraph (Fin 3)) (A : Matrix (Fin 3) (Fin 3) ℝ),
      Γ.IsTree ∧ A.IsTreediagonal Γ ∧ IsReducible A := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]]
  refine ⟨pathGraph 3, A, isTree_pathGraph_add_one 2, ?_, ?_⟩
  · rw [isTreediagonal_iff, isWeaklyTreediagonal_iff]
    refine ⟨?_, ?_⟩
    · intro i j hij hnot
      rw [pathGraph_adj] at hnot
      fin_cases i <;> fin_cases j <;> simp_all [A]
    · intro i j hij
      rw [pathGraph_adj] at hij
      fin_cases i <;> fin_cases j <;> simp_all [A]
  · refine ⟨1, 2, by omega, by omega, ?_, ?_⟩
    · refine ⟨fun x ↦ match x with
          | Sum.inl 0 => 0
          | Sum.inr 0 => 1
          | Sum.inr 1 => 2,
        fun x ↦ match x with
          | 0 => Sum.inl 0
          | 1 => Sum.inr 0
          | 2 => Sum.inr 1,
        ?_, ?_⟩
      · intro x; rcases x with i | i <;> fin_cases i <;> rfl
      · intro x; fin_cases x <;> rfl
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [A]

/-- A matrix `A : Matrix (Fin n) (Fin n) R` is weakly `(pathGraph n)`-treediagonal iff it is
tridiagonal. -/
theorem isWeaklyTreediagonal_pathGraph_iff_isTridiagonal {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} :
    A.IsWeaklyTreediagonal (pathGraph n) ↔ A.IsTridiagonal := by
  rw [isWeaklyTreediagonal_iff, isTridiagonal_iff]
  refine ⟨fun h i j hij ↦ h i j (Fin.ne_of_val_ne (by omega)) fun hadj ↦ ?_,
    fun h i j hij hnot ↦ h i j ?_⟩
  · rw [pathGraph_adj] at hadj
    omega
  · rw [pathGraph_adj] at hnot
    have hval : (i : ℕ) ≠ j := Fin.val_ne_of_ne hij
    omega

/-- A matrix `A : Matrix (Fin n) (Fin n) R` is `(pathGraph n)`-treediagonal iff it is tridiagonal
and at least one of `A i (i + 1)` or `A (i + 1) i` is nonzero for every adjacent pair. -/
theorem isTreediagonal_pathGraph_iff_tridiagonal_and_nonzero {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} :
    A.IsTreediagonal (pathGraph n) ↔
      A.IsTridiagonal ∧
        ∀ i : Fin n, ∀ h : (i : ℕ) + 1 < n, A i ⟨i + 1, h⟩ ≠ 0 ∨ A ⟨i + 1, h⟩ i ≠ 0 := by
  rw [isTreediagonal_iff, isWeaklyTreediagonal_pathGraph_iff_isTridiagonal]
  refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_, fun h i j hij ↦ ?_⟩
  · exact h i ⟨i + 1, hi⟩ (pathGraph_adj.mpr (Or.inl rfl))
  · rcases pathGraph_adj.mp hij with h1 | h2
    · have hj : j = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext h1.symm
      simpa only [hj] using h i (by omega)
    · have hi : i = ⟨(j : ℕ) + 1, by omega⟩ := Fin.ext h2.symm
      rw [hi]
      exact (h j (by omega)).symm

/-- Real specialization of `isTreediagonal_pathGraph_iff_tridiagonal_and_nonzero` matching
`|a_{i, i+1}| + |a_{i+1, i}| > 0`. -/
theorem isTreediagonal_pathGraph_iff_tridiagonal_and_abs_pos {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} :
    A.IsTreediagonal (pathGraph n) ↔
      A.IsTridiagonal ∧
        ∀ i : Fin n, ∀ h : (i : ℕ) + 1 < n, 0 < |A i ⟨i + 1, h⟩| + |A ⟨i + 1, h⟩ i| := by
  rw [isTreediagonal_pathGraph_iff_tridiagonal_and_nonzero]
  refine and_congr_right fun _ ↦ forall₂_congr fun i hi ↦ ?_
  constructor
  · rintro (h1 | h2)
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr h1) (abs_nonneg _)
    · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr h2)
  · intro hpos
    by_contra hzero
    push Not at hzero
    rw [hzero.1, hzero.2, abs_zero, add_zero] at hpos
    exact lt_irrefl 0 hpos

end SupportGraphAndReducibility

/-! ### 3. Pair Minor, Remarks 1.1–1.3, and Klein's Theorems 1.4–1.5 -/

section KleinAndRemarks

/-- The `2 × 2` principal-minor expression `d_{ij} = a_{ii} a_{jj} - a_{ij} a_{ji}`. -/
def pairMinor {V R : Type*} [Mul R] [Sub R] (A : Matrix V V R) (i j : V) : R :=
  A i i * A j j - A i j * A j i

/-- Definitional expansion of `pairMinor`. -/
theorem pairMinor_def {V R : Type*} [Mul R] [Sub R] (A : Matrix V V R) (i j : V) :
    pairMinor A i j = A i i * A j j - A i j * A j i := by
  rfl

/-- Entrywise expansion of `pairMinor`. -/
@[simp]
theorem pairMinor_apply {V R : Type*} [Mul R] [Sub R] (A : Matrix V V R) (i j : V) :
    pairMinor A i j = A i i * A j j - A i j * A j i := by
  rfl

/-- Diagonal identity `d_{ii} = 0`. -/
theorem pairMinor_self {V R : Type*} [Mul R] [AddGroup R] (A : Matrix V V R) (i : V) :
    pairMinor A i i = 0 :=
  sub_self _

/-- Symmetry `d_{ij} = d_{ji}` over a commutative multiplication. -/
theorem pairMinor_comm {V R : Type*} [CommMagma R] [Sub R] (A : Matrix V V R) (i j : V) :
    pairMinor A i j = pairMinor A j i := by
  simp [pairMinor_apply, mul_comm]

/-- Transposition invariance `pairMinor Aᵀ i j = pairMinor A i j`. -/
theorem pairMinor_transpose {V R : Type*} [CommMagma R] [Sub R] (A : Matrix V V R) (i j : V) :
    pairMinor Aᵀ i j = pairMinor A i j := by
  simp [pairMinor_apply, mul_comm]

/-- Over a star-ordered field with trivial star (such as `ℝ`), Moore–Penrose pseudoinversion
commutes with transposition: `(Aᵀ).pinv = (A.pinv)ᵀ`. -/
theorem pinv_transpose {m n R : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [TrivialStar R] [Fintype m] [Fintype n] (A : Matrix m n R) :
    (Aᵀ).pinv = (A.pinv)ᵀ := by
  rw [← conjTranspose_eq_transpose_of_trivial, pinv_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]

/-- Diagonal-scaling invariance of treediagonality: if `A` is `Γ`-treediagonal and
`D₁ = diagonal d₁`, `D₂ = diagonal d₂` are invertible diagonal matrices, then `D₁ * A * D₂` is
`Γ`-treediagonal. -/
theorem treediagonal_diagonal_mul_diagonal {V R : Type*} [Fintype V] [DecidableEq V] [Semiring R]
    {Γ : SimpleGraph V} {A : Matrix V V R} (hA : A.IsTreediagonal Γ) {d₁ d₂ : V → R}
    (hd₁ : IsUnit (diagonal d₁)) (hd₂ : IsUnit (diagonal d₂)) :
    (diagonal d₁ * A * diagonal d₂).IsTreediagonal Γ := by
  have hu₁ : ∀ i : V, IsUnit (d₁ i) := by
    obtain ⟨U, hU⟩ := hd₁
    let Uinv : Matrix V V R := ((U⁻¹ : (Matrix V V R)ˣ) : Matrix V V R)
    have hmul : diagonal d₁ * Uinv = 1 := by simp [Uinv, ← hU]
    have hinv : Uinv * diagonal d₁ = 1 := by simp [Uinv, ← hU]
    intro i
    refine ⟨⟨d₁ i, Uinv i i, ?_, ?_⟩, rfl⟩
    · simpa [Matrix.diagonal_mul] using congrFun (congrFun hmul i) i
    · simpa [Matrix.mul_diagonal] using congrFun (congrFun hinv i) i
  have hu₂ : ∀ i : V, IsUnit (d₂ i) := by
    obtain ⟨U, hU⟩ := hd₂
    let Uinv : Matrix V V R := ((U⁻¹ : (Matrix V V R)ˣ) : Matrix V V R)
    have hmul : diagonal d₂ * Uinv = 1 := by simp [Uinv, ← hU]
    have hinv : Uinv * diagonal d₂ = 1 := by simp [Uinv, ← hU]
    intro i
    refine ⟨⟨d₂ i, Uinv i i, ?_, ?_⟩, rfl⟩
    · simpa [Matrix.diagonal_mul] using congrFun (congrFun hmul i) i
    · simpa [Matrix.mul_diagonal] using congrFun (congrFun hinv i) i
  exact hA.diagonal_mul_mul_diagonal hu₁ hu₂

/-- Principal submatrix inheritance: every principal submatrix of order `m > 2` of a matrix with
the triangle property also has the triangle property. -/
theorem triangleProperty_principal_submatrix {R : Type*} [DivisionRing R] {m n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.HasTriangleProperty) (hm : 2 < m)
    {f : Fin m → Fin n} (hf : StrictMono f) :
    (A.submatrix f f).HasTriangleProperty :=
  hA.submatrix_strictMono hm hf

/-- Barrett's singularity criterion: if `A` has the triangle property and
`pairMinor A i (i + 1) = 0` for some adjacent pair `(i, i + 1)`, then `A` is singular. -/
theorem singular_of_triangleProperty_minor_zero {R : Type*} [Field R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.HasTriangleProperty) (i : Fin n)
    (hi : (i : ℕ) + 1 < n) (hmin : pairMinor A i ⟨(i : ℕ) + 1, hi⟩ = 0) :
    A.det = 0 ∧ ¬ IsUnit A :=
  ⟨hA.det_eq_zero_of_minor_eq_zero (i₁ := ⟨(i : ℕ) + 1, hi⟩) rfl hmin,
    hA.not_isUnit_of_minor_eq_zero (i₁ := ⟨(i : ℕ) + 1, hi⟩) rfl hmin⟩

/-- Klein's direct theorem (weak treediagonality and entry formulas): if `A` is invertible, has
the `Γ`-treeangle property on a tree `Γ`, and has nonzero diagonal entries at interior vertices,
then `pairMinor A i j ≠ 0` along edges, `A⁻¹` is weakly `Γ`-treediagonal, and the entries of `A⁻¹`
satisfy the explicit edge, pendant, interior-diagonal, and off-edge formulas. -/
theorem klein_direct_weak_and_formula {V R : Type*} [Field R] [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) {A : Matrix V V R}
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : V, 1 < Γ.degree v → A v v ≠ 0) (hUnit : IsUnit A) :
    (∀ ⦃i j : V⦄, Γ.Adj i j → pairMinor A i j ≠ 0) ∧
      A⁻¹.IsWeaklyTreediagonal Γ ∧
      (∀ ⦃i j : V⦄, Γ.Adj i j → A⁻¹ i j = -A i j / pairMinor A i j) ∧
      (∀ ⦃i k : V⦄, Γ.degree i = 1 → Γ.Adj i k → A⁻¹ i i = A k k / pairMinor A i k) ∧
      (∀ ⦃i : V⦄, 2 ≤ Γ.degree i →
        A⁻¹ i i = (1 + ∑ k ∈ Γ.neighborFinset i, A i k * A k i / pairMinor A i k) / A i i) ∧
      (∀ ⦃i j : V⦄, i ≠ j → ¬ Γ.Adj i j → A⁻¹ i j = 0) :=
  ⟨fun _ _ hadj ↦ hA.pairMinor_ne_zero_of_adj_of_isUnit hΓ hInt hUnit hadj,
    hA.isWeaklyTreediagonal_inv hΓ hInt hUnit,
    fun _ _ hadj ↦ hA.inv_apply_of_adj hΓ hInt hUnit hadj,
    fun _ _ hdeg hik ↦ hA.inv_apply_self_of_degree_eq_one hΓ hInt hUnit hdeg hik,
    fun _ hdeg ↦ hA.inv_apply_self_of_two_le_degree hΓ hInt hUnit hdeg,
    fun _ _ hij hnot ↦ hA.inv_apply_of_not_adj hΓ hInt hUnit hij hnot⟩

/-- Piecewise inverse entry formula for an invertible `Γ`-treeangle matrix with nonzero interior
diagonal entries when `2 ≤ Fintype.card V` (so every vertex of `Γ` has degree at least `1`). -/
theorem klein_direct_formula_of_nontrivial {V R : Type*} [Field R] [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) (hcard : 2 ≤ Fintype.card V)
    {A : Matrix V V R} (hA : A.HasTreeangle Γ)
    (hInt : ∀ v : V, 1 < Γ.degree v → A v v ≠ 0) (hUnit : IsUnit A) (i j : V) :
    A⁻¹ i j =
      if Γ.Adj i j then -A i j / pairMinor A i j
      else if hdeg : i = j ∧ Γ.degree i = 1 then
        let k := Classical.choose (isPendant_iff.mpr hdeg.2).existsUnique_adj
        A k k / pairMinor A i k
      else if i = j ∧ 2 ≤ Γ.degree i then
        (1 + ∑ k ∈ Γ.neighborFinset i, A i k * A k i / pairMinor A i k) / A i i
      else 0 := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le (by omega) hcard)
  split_ifs with h1 h2 h3
  · exact hA.inv_apply_of_adj hΓ hInt hUnit h1
  · have hdeg : Γ.degree i = 1 := h2.2
    have hk : Γ.Adj i (Classical.choose (isPendant_iff.mpr h2.2).existsUnique_adj) :=
      (Classical.choose_spec (isPendant_iff.mpr h2.2).existsUnique_adj).1
    conv_lhs => rw [← h2.1]
    exact hA.inv_apply_self_of_degree_eq_one hΓ hInt hUnit hdeg hk
  · rw [← h3.1]
    exact hA.inv_apply_self_of_two_le_degree hΓ hInt hUnit h3.2
  · by_cases hij : i = j
    · subst hij
      exfalso
      have hne0 : Γ.degree i ≠ 0 := by
        intro h0
        obtain ⟨w, hw⟩ := exists_ne i
        obtain ⟨p⟩ := hΓ.connected i w
        cases p with
        | nil => exact hw rfl
        | @cons _ b _ hib _ =>
          have hpos : 0 < Γ.degree i := by
            rw [← card_neighborFinset_eq_degree, Finset.card_pos]
            exact ⟨b, (mem_neighborFinset Γ i b).mpr hib⟩
          omega
      have hdeg1 : Γ.degree i ≠ 1 := fun h ↦ h2 ⟨rfl, h⟩
      have hdeg2 : ¬ 2 ≤ Γ.degree i := fun h ↦ h3 ⟨rfl, h⟩
      omega
    · exact hA.inv_apply_of_not_adj hΓ hInt hUnit hij h1

/-- Strict treediagonality of the inverse in Klein's direct theorem when every edge of `Γ` carries
at least one nonzero entry of `A`. -/
theorem klein_direct_strict {V R : Type*} [Field R] [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) {A : Matrix V V R}
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : V, 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit A) (hEdge : ∀ i j : V, Γ.Adj i j → A i j ≠ 0 ∨ A j i ≠ 0) :
    A⁻¹.IsTreediagonal Γ :=
  hA.isTreediagonal_inv hΓ hInt hUnit hEdge

/-- Counterexample showing that strict `Γ`-treediagonality fails without edge-nonvanishing of `A`:
`A = 1` on `pathGraph 3` is invertible, satisfies the `pathGraph 3`-treeangle property, and has
nonzero diagonal entries, yet `A⁻¹ = 1` vanishes on all edges of `pathGraph 3`. -/
theorem klein_direct_strict_counterexample :
    (pathGraph 3).IsTree ∧
      IsUnit (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      (1 : Matrix (Fin 3) (Fin 3) ℝ).HasTreeangle (pathGraph 3) ∧
      (∀ v : Fin 3, 1 < (pathGraph 3).degree v → (1 : Matrix (Fin 3) (Fin 3) ℝ) v v ≠ 0) ∧
      ¬ (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹.IsTreediagonal (pathGraph 3) := by
  refine ⟨isTree_pathGraph_add_one 2, isUnit_one, ?_, ?_, ?_⟩
  · rw [hasTreeangle_def]
    intro i j k p hp hk
    by_cases hij : i = j
    · subst hij
      have hp_nil : p = Walk.nil := by
        cases p with
        | nil => rfl
        | @cons _ b _ _ q =>
          exfalso
          have hnodup := hp.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnodup
          exact hnodup.1 q.end_mem_support
      subst hp_nil
      rw [Walk.support_nil, List.mem_singleton] at hk
      subst hk
      rfl
    · by_cases hik : i = k
      · subst hik
        simp [hij]
      · simp [hij, hik]
  · intro v _
    simp
  · intro htree
    rw [isTreediagonal_iff] at htree
    have hadj : (pathGraph 3).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
    rcases htree.2 0 1 hadj with h01 | h10
    · simp at h01
    · simp at h10

/-- Negation of strict `Γ`-treediagonality of `A⁻¹` without an edge-nonvanishing hypothesis on
`A`. -/
theorem klein_direct_strict_literal_false :
    ¬ ∀ (n : ℕ) (_ : 2 ≤ n) (Γ : SimpleGraph (Fin n)) [DecidableRel Γ.Adj] (_ : Γ.IsTree)
        (A : Matrix (Fin n) (Fin n) ℝ),
        IsUnit A → A.HasTreeangle Γ → (∀ v : Fin n, 1 < Γ.degree v → A v v ≠ 0) →
        A⁻¹.IsTreediagonal Γ := by
  intro h
  rcases klein_direct_strict_counterexample with ⟨hT, hU, hA, hInt, hnot⟩
  exact hnot (h 3 (by omega) (pathGraph 3) hT 1 hU hA hInt)

/-- Klein's converse theorem: the inverse of an invertible `Γ`-treediagonal matrix satisfies the
`Γ`-treeangle property. -/
theorem klein_converse {V R : Type*} [Field R] [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) {A : Matrix V V R}
    (hA : A.IsTreediagonal Γ) (hUnit : IsUnit A) :
    A⁻¹.HasTreeangle Γ :=
  hA.hasTreeangle_inv hΓ hUnit

/-- Weak variant of Klein's converse theorem: weak `Γ`-treediagonality of an invertible matrix `A`
suffices for `A⁻¹` to satisfy the `Γ`-treeangle property. -/
theorem klein_converse_weak {V R : Type*} [Field R] [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) {A : Matrix V V R}
    (hA : A.IsWeaklyTreediagonal Γ) (hUnit : IsUnit A) :
    A⁻¹.HasTreeangle Γ :=
  hA.hasTreeangle_inv hΓ hUnit

end KleinAndRemarks

/-! ### 4. Full-Rank Factorization and the Moore–Penrose Pseudoinverse -/

section FullRankFactorization

/-- Every nonzero matrix `A : Matrix m n R` over a field has a full-rank factorization
`A = F * G` through `Fin A.rank` with `0 < A.rank` and `F.rank = A.rank = G.rank`. -/
theorem exists_fullRank_factorization_of_ne_zero {m n R : Type*} [Field R]
    [Fintype n] {A : Matrix m n R} (hA : A ≠ 0) :
    0 < A.rank ∧
      ∃ (F : Matrix m (Fin A.rank) R) (G : Matrix (Fin A.rank) n R),
        A = F * G ∧ F.rank = A.rank ∧ G.rank = A.rank := by
  obtain ⟨F, G, hFG⟩ := Matrix.exists_eq_mul_fin_rank A
  have hrpos : 0 < A.rank := by
    by_contra hr0
    have h0 : A.rank = 0 := by omega
    apply hA
    ext i j
    rw [hFG, Matrix.mul_apply]
    have hzero : ∀ x : Fin A.rank, False := fun x ↦ Nat.not_lt_zero x.1 (h0 ▸ x.2)
    exact Finset.sum_eq_zero fun x _ ↦ (hzero x).elim
  have hF : F.rank = A.rank := by
    refine le_antisymm ?_ ?_
    · simpa only [Fintype.card_fin] using F.rank_le_card_width
    · calc A.rank = (F * G).rank := congrArg Matrix.rank hFG
        _ ≤ F.rank := rank_mul_le_left F G
  have hG : G.rank = A.rank := by
    refine le_antisymm ?_ ?_
    · simpa only [Fintype.card_fin] using G.rank_le_card_height
    · calc A.rank = (F * G).rank := congrArg Matrix.rank hFG
        _ ≤ G.rank := rank_mul_le_right F G
  exact ⟨hrpos, F, G, hFG, hF, hG⟩

/-- For a real matrix `F : Matrix m r ℝ` of full column rank `F.rank = Fintype.card r`, the
Gram matrix `Fᵀ * F` is a unit. -/
theorem isUnit_transpose_mul_of_rank_eq {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {F : Matrix m r ℝ} (hF : F.rank = Fintype.card r) : IsUnit (Fᵀ * F) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (isUnit_conjTranspose_mul_self_iff_rank_eq_card F).mpr hF

/-- For a real matrix `G : Matrix r n ℝ` of full row rank `G.rank = Fintype.card r`, the dual
Gram matrix `G * Gᵀ` is a unit. -/
theorem isUnit_mul_transpose_of_rank_eq {r n : Type*} [Fintype r] [Fintype n] [DecidableEq r]
    {G : Matrix r n ℝ} (hG : G.rank = Fintype.card r) : IsUnit (G * Gᵀ) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (isUnit_self_mul_conjTranspose_iff_rank_eq_card G).mpr hG

/-- Explicit Moore–Penrose formula for a full-rank factorization `A = F * G` over `ℝ`:
`A.pinv = Gᵀ * (G * Gᵀ)⁻¹ * (Fᵀ * F)⁻¹ * Fᵀ`. -/
theorem pinv_eq_of_fullRank_mul {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]
    [DecidableEq r] {A : Matrix m n ℝ} {F : Matrix m r ℝ} {G : Matrix r n ℝ}
    (hFG : A = F * G) (hF : F.rank = Fintype.card r) (hG : G.rank = Fintype.card r) :
    A.pinv = Gᵀ * (G * Gᵀ)⁻¹ * (Fᵀ * F)⁻¹ * Fᵀ := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    isMoorePenroseInverse_of_full_rank_mul hFG hF hG

/-- Reverse-order identity `A.pinv = G.pinv * F.pinv` for a full-rank factorization `A = F * G`.
-/
theorem pinv_eq_pinv_mul_pinv_of_fullRank_mul {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]
    {A : Matrix m n ℝ} {F : Matrix m r ℝ} {G : Matrix r n ℝ}
    (hFG : A = F * G) (hF : F.rank = Fintype.card r) (hG : G.rank = Fintype.card r) :
    A.pinv = G.pinv * F.pinv := by
  classical
  have hF_inj : Function.Injective F.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective F).mp hF
  have hG_inj : Function.Injective G.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective G).mp hG
  have hFpinv : F.pinv = (Fᵀ * F)⁻¹ * Fᵀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_eq_of_mulVec_injective hF_inj
  have hGpinv : G.pinv = Gᵀ * (G * Gᵀ)⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_eq_of_vecMul_injective hG_inj
  rw [pinv_eq_of_fullRank_mul hFG hF hG, hFpinv, hGpinv, Matrix.mul_assoc]

end FullRankFactorization

/-! ### 5. Edge-Zero Block Diagonalization (Lemma 1.8 and Remark 1.9) -/

section EdgeZeroSplitting

/-- A square matrix `A` admits a *nontrivial block-diagonal split* if there is a partition
`e : Fin m₁ ⊕ Fin m₂ ≃ V` with `0 < m₁` and `0 < m₂` making both off-diagonal blocks zero. -/
def IsBlockDiagonalSplit {V R : Type*} [Zero R] (A : Matrix V V R) : Prop :=
  ∃ (m₁ m₂ : ℕ), 0 < m₁ ∧ 0 < m₂ ∧ ∃ (e : Fin m₁ ⊕ Fin m₂ ≃ V),
    (∀ i : Fin m₂, ∀ j : Fin m₁, A (e (Sum.inr i)) (e (Sum.inl j)) = 0) ∧
    (∀ i : Fin m₁, ∀ j : Fin m₂, A (e (Sum.inl i)) (e (Sum.inr j)) = 0)

/-- Definitional expansion of `IsBlockDiagonalSplit`. -/
theorem isBlockDiagonalSplit_def {V R : Type*} [Zero R] (A : Matrix V V R) :
    IsBlockDiagonalSplit A ↔
      ∃ (m₁ m₂ : ℕ), 0 < m₁ ∧ 0 < m₂ ∧ ∃ (e : Fin m₁ ⊕ Fin m₂ ≃ V),
        (∀ i : Fin m₂, ∀ j : Fin m₁, A (e (Sum.inr i)) (e (Sum.inl j)) = 0) ∧
        (∀ i : Fin m₁, ∀ j : Fin m₂, A (e (Sum.inl i)) (e (Sum.inr j)) = 0) :=
  Iff.rfl

/-- Characterization of `IsBlockDiagonalSplit`. -/
@[simp]
theorem isBlockDiagonalSplit_iff {V R : Type*} [Zero R] {A : Matrix V V R} :
    IsBlockDiagonalSplit A ↔
      ∃ (m₁ m₂ : ℕ), 0 < m₁ ∧ 0 < m₂ ∧ ∃ (e : Fin m₁ ⊕ Fin m₂ ≃ V),
        (∀ i : Fin m₂, ∀ j : Fin m₁, A (e (Sum.inr i)) (e (Sum.inl j)) = 0) ∧
        (∀ i : Fin m₁, ∀ j : Fin m₂, A (e (Sum.inl i)) (e (Sum.inr j)) = 0) :=
  Iff.rfl

/-- Block-matrix characterization of `IsBlockDiagonalSplit`. -/
theorem isBlockDiagonalSplit_iff_exists_fromBlocks {V R : Type*} [Zero R] (A : Matrix V V R) :
    IsBlockDiagonalSplit A ↔
      ∃ (m₁ m₂ : ℕ), 0 < m₁ ∧ 0 < m₂ ∧ ∃ (e : Fin m₁ ⊕ Fin m₂ ≃ V)
        (A₁ : Matrix (Fin m₁) (Fin m₁) R) (A₂ : Matrix (Fin m₂) (Fin m₂) R),
        A.submatrix e e = fromBlocks A₁ 0 0 A₂ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m₁, m₂, hm₁, hm₂, e, h₂₁, h₁₂⟩
    refine ⟨m₁, m₂, hm₁, hm₂, e, (A.submatrix e e).toBlocks₁₁, (A.submatrix e e).toBlocks₂₂, ?_⟩
    ext (i | i) (j | j)
    · rfl
    · exact h₁₂ i j
    · exact h₂₁ i j
    · rfl
  · rintro ⟨m₁, m₂, hm₁, hm₂, e, A₁, A₂, hblocks⟩
    refine ⟨m₁, m₂, hm₁, hm₂, e, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have h := congrFun (congrFun hblocks (Sum.inr i)) (Sum.inl j)
      simpa [fromBlocks_apply₂₁] using h
    · have h := congrFun (congrFun hblocks (Sum.inl i)) (Sum.inr j)
      simpa [fromBlocks_apply₁₂] using h

/-- Any matrix with a nontrivial block-diagonal split is reducible. -/
theorem IsBlockDiagonalSplit.isReducible {V R : Type*} [Zero R] {A : Matrix V V R}
    (h : IsBlockDiagonalSplit A) : IsReducible A := by
  rcases h with ⟨m₁, m₂, hm₁, hm₂, e, h₂₁, _⟩
  exact ⟨m₁, m₂, hm₁, hm₂, e, h₂₁⟩

/-- Counterexample showing that block-diagonal splitting fails when interior diagonal entries are
allowed to vanish: `A = Matrix.of ![![0, 1, 1], ![0, 0, 0], ![0, 0, 0]]` satisfies the
`pathGraph 3`-treeangle property and `A 1 2 = 0 ∧ A 2 1 = 0` on edge `{1, 2}`, yet `A 0 2 ≠ 0`
and `¬ IsBlockDiagonalSplit A`. -/
theorem nztreeangle_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 1], ![0, 0, 0], ![0, 0, 0]]
    (pathGraph 3).IsTree ∧
      A.HasTreeangle (pathGraph 3) ∧
      (pathGraph 3).Adj 1 2 ∧
      A 1 2 = 0 ∧
      A 2 1 = 0 ∧
      A 0 2 ≠ 0 ∧
      ¬ IsBlockDiagonalSplit A := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 1], ![0, 0, 0], ![0, 0, 0]]
  refine ⟨isTree_pathGraph_add_one 2, ?_, pathGraph_adj.mpr (Or.inl rfl),
    by simp, by simp, by simp, ?_⟩
  · rw [hasTreeangle_iff_dist (isTree_pathGraph_add_one 2)]
    intro i j k _
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  · intro hsplit
    rcases hsplit with ⟨m₁, m₂, hm₁, hm₂, e, h₂₁, h₁₂⟩
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by
      fin_cases x <;> simp
    cases h0 : e.symm 0 with
    | inl i₀ =>
      let w := e (Sum.inr ⟨0, hm₂⟩)
      have h0w : 0 ≠ w := by
        intro heq
        have := congrArg e.symm heq
        rw [h0, e.symm_apply_apply] at this
        exact Sum.inl_ne_inr this
      have hzero : A 0 w = 0 := by
        have h := h₁₂ i₀ ⟨0, hm₂⟩
        rw [← h0, e.apply_symm_apply] at h
        exact h
      rcases hfin3 w with hw | hw | hw
      · exact h0w hw.symm
      · rw [hw] at hzero
        exact absurd hzero (by simp [A])
      · rw [hw] at hzero
        exact absurd hzero (by simp [A])
    | inr i₀ =>
      let w := e (Sum.inl ⟨0, hm₁⟩)
      have h0w : 0 ≠ w := by
        intro heq
        have := congrArg e.symm heq
        rw [h0, e.symm_apply_apply] at this
        exact Sum.inr_ne_inl this
      have hzero : A 0 w = 0 := by
        have h := h₂₁ i₀ ⟨0, hm₁⟩
        rw [← h0, e.apply_symm_apply] at h
        exact h
      rcases hfin3 w with hw | hw | hw
      · exact h0w hw.symm
      · rw [hw] at hzero
        exact absurd hzero (by simp [A])
      · rw [hw] at hzero
        exact absurd hzero (by simp [A])

/-- Negation of the block-diagonal splitting implication when interior diagonal entries of a
treeangle matrix are permitted to vanish. -/
theorem nztreeangle_literal_false :
    ¬ ∀ (n : ℕ) (_ : 3 ≤ n) (Γ : SimpleGraph (Fin n)) (_ : Γ.IsTree)
        (A : Matrix (Fin n) (Fin n) ℝ),
        A.HasTreeangle Γ → ∀ s t : Fin n, Γ.Adj s t → A s t = 0 → A t s = 0 →
        IsBlockDiagonalSplit A := by
  intro h
  rcases nztreeangle_counterexample with ⟨hT, hA, hadj, hst, hts, _, hnot⟩
  exact hnot (h 3 (by omega) (pathGraph 3) hT _ hA 1 2 hadj hst hts)

private lemma snd_mem_support_tail_of_not_nil {V : Type*} {G : SimpleGraph V} {u v : V} :
    ∀ {p : G.Walk u v}, ¬ p.Nil → p.snd ∈ p.support.tail
  | .nil, hp => (hp Walk.Nil.nil).elim
  | .cons _ _, _ => by simp [Walk.snd, Walk.support_cons]

private lemma one_lt_degree_of_mem_bridgeReachSet_ne {V : Type*} [Fintype V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) {s t u : V}
    (hst : Γ.Adj s t) (hu : u ∈ Γ.bridgeReachSet t s) (hne : u ≠ t) :
    1 < Γ.degree t := by
  classical
  by_contra hle
  have hdeg_pos : 0 < Γ.degree t := by
    rw [← card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨s, (mem_neighborFinset Γ t s).mpr hst.symm⟩
  have hdeg1 : Γ.degree t = 1 := by omega
  have hnbr : Γ.neighborFinset t = {s} := by
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg1
    obtain ⟨w, hw⟩ := hdeg1
    have hsw : s ∈ ({w} : Finset V) := hw ▸ (mem_neighborFinset Γ t s).mpr hst.symm
    rw [Finset.mem_singleton] at hsw
    subst hsw
    exact hw
  let q := hΓ.uniquePath t u
  have hq_len : 0 < q.length := by
    have hpos := hΓ.connected.pos_dist_of_ne hne.symm
    rwa [← hΓ.uniquePath_length_eq_dist t u] at hpos
  have hq_not_nil : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr hq_len
  have htsnd : q.snd ∈ Γ.neighborFinset t :=
    (mem_neighborFinset Γ t q.snd).mpr (q.adj_snd hq_not_nil)
  rw [hnbr, Finset.mem_singleton] at htsnd
  have hs_mem_q : s ∈ q.support.tail :=
    htsnd ▸ snd_mem_support_tail_of_not_nil hq_not_nil
  have ht_mem : t ∈ (hΓ.uniquePath s u).support := by
    rw [hΓ.bridgeReachSet_eq_sector hst, IsTree.mem_sector_iff] at hu
    exact hu
  have happ := hΓ.uniquePath_append_of_mem_support ht_mem
  have hst_path : hΓ.uniquePath s t = Walk.cons hst Walk.nil :=
    (hΓ.uniquePath_eq_of_isPath (Walk.IsPath.of_adj hst)).symm
  have hnodup := (hΓ.uniquePath_isPath s u).support_nodup
  simp only [← happ, hst_path, Walk.support_append, Walk.support_cons, Walk.support_nil,
    List.cons_append, List.nil_append] at hnodup
  exact (List.nodup_cons.mp hnodup).1 (List.mem_cons_of_mem t hs_mem_q)

/-- Equivalence partitioning `V` into the two tree components `Γ.bridgeReachSet s t` and
`Γ.bridgeReachSet t s` separated by an edge `Γ.Adj s t`. -/
noncomputable def bridgeSplitEquiv {V : Type*} {Γ : SimpleGraph V} (hΓ : Γ.IsTree)
    {s t : V} (hst : Γ.Adj s t) :
    ↥(Γ.bridgeReachSet s t) ⊕ ↥(Γ.bridgeReachSet t s) ≃ V := by
  classical
  have hbr : Γ.IsBridge s(s, t) := hΓ.isBridge_of_adj hst
  have hdisj : Disjoint (Γ.bridgeReachSet s t) (Γ.bridgeReachSet t s) :=
    hbr.disjoint_bridgeReachSet
  have hmem_iff : ∀ z : V, z ∈ Γ.bridgeReachSet t s ↔ z ∉ Γ.bridgeReachSet s t :=
    hΓ.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr
  exact
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun z ↦
        if hz : z ∈ Γ.bridgeReachSet s t then Sum.inl ⟨z, hz⟩
        else Sum.inr ⟨z, (hmem_iff z).mpr hz⟩
      left_inv := fun x ↦ by
        rcases x with ⟨x, hx⟩ | ⟨y, hy⟩
        · simp [hx]
        · have hy_not : y ∉ Γ.bridgeReachSet s t := Set.disjoint_right.mp hdisj hy
          simp [hy_not]
      right_inv := fun z ↦ by
        by_cases hz : z ∈ Γ.bridgeReachSet s t <;> simp [hz] }

/-- Definitional expansion of `bridgeSplitEquiv`. -/
theorem bridgeSplitEquiv_def {V : Type*} {Γ : SimpleGraph V} (hΓ : Γ.IsTree)
    {s t : V} (hst : Γ.Adj s t) :
    (bridgeSplitEquiv hΓ hst :
      ↥(Γ.bridgeReachSet s t) ⊕ ↥(Γ.bridgeReachSet t s) → V) =
      Sum.elim Subtype.val Subtype.val := by
  ext (x | x) <;> rfl

/-- Evaluation of `bridgeSplitEquiv` on the `s`-side component. -/
@[simp]
theorem bridgeSplitEquiv_apply_inl {V : Type*} {Γ : SimpleGraph V} (hΓ : Γ.IsTree)
    {s t : V} (hst : Γ.Adj s t) (x : ↥(Γ.bridgeReachSet s t)) :
    bridgeSplitEquiv hΓ hst (Sum.inl x) = x.1 := by
  simp [bridgeSplitEquiv]

/-- Evaluation of `bridgeSplitEquiv` on the `t`-side component. -/
@[simp]
theorem bridgeSplitEquiv_apply_inr {V : Type*} {Γ : SimpleGraph V} (hΓ : Γ.IsTree)
    {s t : V} (hst : Γ.Adj s t) (y : ↥(Γ.bridgeReachSet t s)) :
    bridgeSplitEquiv hΓ hst (Sum.inr y) = y.1 := by
  simp [bridgeSplitEquiv]

private lemma nztreeangle_directed_zero {V R : Type*} [Fintype V] [MulZeroClass R]
    [NoZeroDivisors R] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hΓ : Γ.IsTree)
    {A : Matrix V V R} (hA : A.HasTreeangle Γ)
    (hInt : ∀ v : V, 1 < Γ.degree v → A v v ≠ 0)
    {s t : V} (hst : Γ.Adj s t) (hzero : A s t = 0)
    {i j : V} (hi : i ∈ Γ.bridgeReachSet s t) (hj : j ∈ Γ.bridgeReachSet t s) :
    A i j = 0 := by
  have hbr : Γ.IsBridge s(s, t) := hΓ.isBridge_of_adj hst
  have hit_zero : A i t = 0 := by
    by_cases his : i = s
    · subst his; exact hzero
    · have hdeg_s : 1 < Γ.degree s :=
        one_lt_degree_of_mem_bridgeReachSet_ne hΓ hst.symm hi his
      have hss : A s s ≠ 0 := hInt s hdeg_s
      have hdist : Γ.dist i s + Γ.dist s t = Γ.dist i t := by
        have h1 := hΓ.connected.dist_eq_add_one_add_of_isBridge hbr hi
          (Γ.self_mem_bridgeReachSet t s)
        have h2 : Γ.dist s t = 1 := dist_eq_one_iff_adj.mpr hst
        rw [dist_self, add_zero] at h1
        omega
      have htri := (hasTreeangle_iff_dist hΓ).mp hA i t s hdist
      rw [hzero, mul_zero] at htri
      exact (mul_eq_zero.mp htri).resolve_right hss
  by_cases hjt : j = t
  · subst hjt; exact hit_zero
  · have hdeg_t : 1 < Γ.degree t :=
      one_lt_degree_of_mem_bridgeReachSet_ne hΓ hst hj hjt
    have htt : A t t ≠ 0 := hInt t hdeg_t
    have hdist : Γ.dist i t + Γ.dist t j = Γ.dist i j := by
      have hij := hΓ.connected.dist_eq_add_one_add_of_isBridge hbr hi hj
      have hit := hΓ.connected.dist_eq_add_one_add_of_isBridge hbr hi
        (Γ.self_mem_bridgeReachSet t s)
      rw [dist_self, add_zero] at hit
      omega
    have htri := (hasTreeangle_iff_dist hΓ).mp hA i j t hdist
    rw [hit_zero, zero_mul] at htri
    exact (mul_eq_zero.mp htri).resolve_right htt

/-- Vanishing of entries crossing an edge `{s, t}` where `A s t = 0` and `A t s = 0`, assuming
nonzero diagonal entries at interior vertices of the tree `Γ`. -/
theorem nztreeangle_offDiag_eq_zero {V R : Type*} [Fintype V] [MulZeroClass R]
    [NoZeroDivisors R] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hΓ : Γ.IsTree)
    {A : Matrix V V R} (hA : A.HasTreeangle Γ)
    (hInt : ∀ v : V, 1 < Γ.degree v → A v v ≠ 0)
    {s t : V} (hst : Γ.Adj s t) (hst0 : A s t = 0) (hts0 : A t s = 0)
    {i j : V} (hi : i ∈ Γ.bridgeReachSet s t) (hj : j ∈ Γ.bridgeReachSet t s) :
    A i j = 0 ∧ A j i = 0 :=
  ⟨nztreeangle_directed_zero hΓ hA hInt hst hst0 hi hj,
    nztreeangle_directed_zero hΓ hA hInt hst.symm hts0 hj hi⟩

/-- If `Γ` is a finite tree, `A` has entries in a zero-divisor-free multiplicative algebra with
zero, `A` satisfies the `Γ`-treeangle property, all interior vertices of `Γ` have nonzero diagonal
entries in `A`, and `A s t = 0 ∧ A t s = 0` for an edge `Γ.Adj s t`, then `A` decomposes into two
block-diagonal submatrices along `bridgeSplitEquiv hΓ hst`, and each block satisfies the treeangle
property on the corresponding subtree `Γ.induce (Γ.bridgeReachSet ...)`. -/
theorem nztreeangle_repaired {V R : Type*} [Fintype V] [MulZeroClass R]
    [NoZeroDivisors R] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hΓ : Γ.IsTree)
    {A : Matrix V V R} (hA : A.HasTreeangle Γ)
    (hInt : ∀ v : V, 1 < Γ.degree v → A v v ≠ 0)
    {s t : V} (hst : Γ.Adj s t) (hst0 : A s t = 0) (hts0 : A t s = 0) :
    (∀ i ∈ Γ.bridgeReachSet s t, ∀ j ∈ Γ.bridgeReachSet t s, A i j = 0 ∧ A j i = 0) ∧
      A.submatrix (bridgeSplitEquiv hΓ hst) (bridgeSplitEquiv hΓ hst) =
        fromBlocks
          (A.submatrix (Subtype.val : ↥(Γ.bridgeReachSet s t) → V) Subtype.val)
          0 0
          (A.submatrix (Subtype.val : ↥(Γ.bridgeReachSet t s) → V) Subtype.val) ∧
      (Γ.induce (Γ.bridgeReachSet s t)).IsTree ∧
      (Γ.induce (Γ.bridgeReachSet t s)).IsTree ∧
      (A.submatrix (Subtype.val : ↥(Γ.bridgeReachSet s t) → V) Subtype.val).HasTreeangle
        (Γ.induce (Γ.bridgeReachSet s t)) ∧
      (A.submatrix (Subtype.val : ↥(Γ.bridgeReachSet t s) → V) Subtype.val).HasTreeangle
        (Γ.induce (Γ.bridgeReachSet t s)) := by
  have hoff : ∀ i ∈ Γ.bridgeReachSet s t, ∀ j ∈ Γ.bridgeReachSet t s, A i j = 0 ∧ A j i = 0 :=
    fun i hi j hj ↦ nztreeangle_offDiag_eq_zero hΓ hA hInt hst hst0 hts0 hi hj
  refine ⟨hoff, ?_, hΓ.isTree_induce_bridgeReachSet s t, hΓ.isTree_induce_bridgeReachSet t s,
    hA.induce (Γ.bridgeReachSet s t), hA.induce (Γ.bridgeReachSet t s)⟩
  ext (i | i) (j | j)
  · simp [submatrix_apply, fromBlocks_apply₁₁]
  · simp [submatrix_apply, fromBlocks_apply₁₂, (hoff i.1 i.2 j.1 j.2).1]
  · simp [submatrix_apply, fromBlocks_apply₂₁, (hoff j.1 j.2 i.1 i.2).2]
  · simp [submatrix_apply, fromBlocks_apply₂₂]

/-- Under the hypotheses of `nztreeangle_repaired`, `A` admits a nontrivial block-diagonal split.
-/
theorem isBlockDiagonalSplit_of_nztreeangle {V R : Type*} [Fintype V] [MulZeroClass R]
    [NoZeroDivisors R] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hΓ : Γ.IsTree)
    {A : Matrix V V R} (hA : A.HasTreeangle Γ)
    (hInt : ∀ v : V, 1 < Γ.degree v → A v v ≠ 0)
    {s t : V} (hst : Γ.Adj s t) (hst0 : A s t = 0) (hts0 : A t s = 0) :
    IsBlockDiagonalSplit A := by
  classical
  let m₁ := Fintype.card ↥(Γ.bridgeReachSet s t)
  let m₂ := Fintype.card ↥(Γ.bridgeReachSet t s)
  have hm₁ : 0 < m₁ := Fintype.card_pos_iff.mpr ⟨⟨s, Γ.self_mem_bridgeReachSet s t⟩⟩
  have hm₂ : 0 < m₂ := Fintype.card_pos_iff.mpr ⟨⟨t, Γ.self_mem_bridgeReachSet t s⟩⟩
  let e₁ : Fin m₁ ≃ ↥(Γ.bridgeReachSet s t) := (Fintype.equivFin _).symm
  let e₂ : Fin m₂ ≃ ↥(Γ.bridgeReachSet t s) := (Fintype.equivFin _).symm
  let e : Fin m₁ ⊕ Fin m₂ ≃ V := (Equiv.sumCongr e₁ e₂).trans (bridgeSplitEquiv hΓ hst)
  refine ⟨m₁, m₂, hm₁, hm₂, e, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · exact (nztreeangle_offDiag_eq_zero hΓ hA hInt hst hst0 hts0 (e₁ j).2 (e₂ i).2).2
  · exact (nztreeangle_offDiag_eq_zero hΓ hA hInt hst hst0 hts0 (e₁ i).2 (e₂ j).2).1

/-- Moore–Penrose pseudoinverse of a `2 × 2` block-diagonal real matrix
`fromBlocks A₁ 0 0 A₂`. -/
theorem pinv_fromBlocks_diag_real {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A₁ : Matrix m₁ n₁ ℝ) (A₂ : Matrix m₂ n₂ ℝ) :
    (fromBlocks A₁ (0 : Matrix m₁ n₂ ℝ) (0 : Matrix m₂ n₁ ℝ) A₂).pinv =
      fromBlocks A₁.pinv (0 : Matrix n₁ m₂ ℝ) (0 : Matrix n₂ m₁ ℝ) A₂.pinv :=
  pinv_fromBlocks_diag A₁ A₂

/-- Moore–Penrose pseudoinverse of a uniform block-diagonal real matrix. -/
theorem pinv_blockDiagonal_real {o m n : Type*} [Fintype o] [DecidableEq o]
    [Fintype m] [Fintype n] (M : o → Matrix m n ℝ) :
    (blockDiagonal M).pinv = blockDiagonal (fun k ↦ (M k).pinv) :=
  pinv_blockDiagonal M

/-- Moore–Penrose pseudoinverse of a block-diagonal real matrix with arbitrary block sizes. -/
theorem pinv_blockDiagonal'_real {o : Type*} [Fintype o] [DecidableEq o]
    {m' n' : o → Type*} [∀ k, Fintype (m' k)] [∀ k, Fintype (n' k)]
    (M : ∀ k, Matrix (m' k) (n' k) ℝ) :
    (blockDiagonal' M).pinv = blockDiagonal' (fun k ↦ (M k).pinv) :=
  pinv_blockDiagonal' M

/-- Block-diagonal reduction of `A.pinv` under the hypotheses of `nztreeangle_repaired`. -/
theorem pinv_submatrix_bridgeSplitEquiv {V : Type*} [Fintype V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hΓ : Γ.IsTree)
    {A : Matrix V V ℝ} (hA : A.HasTreeangle Γ)
    (hInt : ∀ v : V, 1 < Γ.degree v → A v v ≠ 0)
    {s t : V} (hst : Γ.Adj s t) (hst0 : A s t = 0) (hts0 : A t s = 0)
    [Fintype ↥(Γ.bridgeReachSet s t)] [Fintype ↥(Γ.bridgeReachSet t s)] :
    A.pinv.submatrix (bridgeSplitEquiv hΓ hst) (bridgeSplitEquiv hΓ hst) =
      fromBlocks
        (A.submatrix (Subtype.val : ↥(Γ.bridgeReachSet s t) → V) Subtype.val).pinv
        0 0
        (A.submatrix (Subtype.val : ↥(Γ.bridgeReachSet t s) → V) Subtype.val).pinv := by
  have hrep := nztreeangle_repaired hΓ hA hInt hst hst0 hts0
  rw [← pinv_submatrix_bijective A (bridgeSplitEquiv hΓ hst) (bridgeSplitEquiv hΓ hst),
    hrep.2.1, pinv_fromBlocks_diag_real]

end EdgeZeroSplitting

end Papers.arxiv_2609_25983
