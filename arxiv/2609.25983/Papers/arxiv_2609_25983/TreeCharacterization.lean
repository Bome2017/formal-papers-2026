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

public import Papers.arxiv_2609_25983.GraphStructure

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Section 2 (Part 2): Pentadiagonal Inverses, Tree Characterization, and Treediagonal Equivalence

This module formalizes the remaining results of Section 2 ("Graph of Moore-Penrose Inverse") of
A. M. Encinas, K. Kranthi Priya, and K. C. Sivakumar, *Graphs of Moore-Penrose inverse of matrices
possessing the treeangle property* (`arXiv:2609.25983`,
`Treeangle_property_paper_preprint.tex`, lines 619–626, 648–672,
and 718–786), proved under standard Lean axioms.

## Source correspondence

* Lines 619–626 (Theorem 2.6, `\label{mppenta}`): `isUnit_leadingPrincipal_of_rank_eq`,
  `isPendant_last_pathGraph`, `pathGraph_adj_pred_last`, `leadingPrincipal_hasTriangleProperty`,
  `sScalar_pathGraph_eq_and_ne_zero`, and `mppenta`.
* Lines 648–672 (Corollary 2.8, `\label{mptree}`): `disjoint_edgeSet_newEdgesH`,
  `disjoint_sdiff_edgeSet_newEdgesH`, `mptree`, and `mptree_iff_ncard`.
* Lines 718–758 (Theorem 2.10, `\label{dag1}` and Claim at line 740): `IsPendantRankOneForm`,
  `isPendantRankOneForm_def`, `isPendantRankOneForm_iff`, `eq_fromBlocks_of_isPendantRankOneForm`,
  `isPendantRankOneForm_iff_exists_fromBlocks`, `dag1_claim_last_col_zero`, `dag1_mp`,
  `dag1_mpr_weak`, `dag1_mpr`, and `dag1`.
* Lines 760–786 (Example 2.11 joint non-vacuity witness): `dag1_joint_hypotheses_inhabited`.
-/

public section

open SimpleGraph Matrix

namespace Papers.arxiv_2609_25983

/-! ### 1. Pentadiagonal Moore–Penrose Inverse of Triangle Matrices -/

section PentadiagonalTheorem

/-- If the leading `n × n` principal submatrix of `A` has full rank `n`, then it is a unit. -/
theorem isUnit_leadingPrincipal_of_rank_eq {n : ℕ} {R : Type*} [Field R]
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hRank : (leadingPrincipal A).rank = n) :
    IsUnit (leadingPrincipal A) := by
  refine (Matrix.mulVec_injective_iff_isUnit (A := leadingPrincipal A)).mp ?_
  refine (Matrix.rank_eq_card_iff_mulVec_injective (leadingPrincipal A)).mp ?_
  simpa only [Fintype.card_fin] using hRank

/-- For `1 ≤ n`, the last vertex `Fin.last n` is adjacent to `⟨n - 1, _⟩.castSucc` in
`pathGraph (n + 1)`. -/
theorem pathGraph_adj_pred_last {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph (n + 1)).Adj (⟨n - 1, by omega⟩ : Fin n).castSucc (Fin.last n) := by
  rw [pathGraph_adj]
  left
  simp only [Fin.val_castSucc, Fin.val_last]
  omega

/-- For `1 ≤ n`, the last vertex `Fin.last n` of `pathGraph (n + 1)` is pendant. -/
theorem isPendant_last_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph (n + 1)).IsPendant (Fin.last n) := by
  rw [isPendant_iff, ← card_neighborFinset_eq_degree]
  have hnbr : (pathGraph (n + 1)).neighborFinset (Fin.last n) =
      {(⟨n - 1, by omega⟩ : Fin n).castSucc} := by
    ext x
    rw [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
    simp only [Fin.val_last, Fin.val_castSucc]
    omega
  rw [hnbr, Finset.card_singleton]

private lemma interior_nonzero_of_hasTriangleProperty {n : ℕ} {R : Type*} [DivisionRing R]
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hTri : A.HasTriangleProperty) :
    ∀ v : Fin (n + 1), 1 < (pathGraph (n + 1)).degree v → A v v ≠ 0 := by
  intro v hv
  have hn : 2 ≤ n := by
    have h1 := (hasTriangleProperty_iff.mp hTri).1
    omega
  have hv_ne0 : 0 < (v : ℕ) := by
    by_contra h0
    have hv0 : v = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    subst hv0
    have hsub : (pathGraph (n + 1)).neighborFinset 0 ⊆ {⟨1, by omega⟩} := by
      intro w hw
      rw [mem_neighborFinset, pathGraph_adj] at hw
      simp only [Finset.mem_singleton, Fin.ext_iff]
      rcases hw with hw1 | hw2
      · simp only [Fin.val_zero, zero_add] at hw1
        exact hw1.symm
      · exfalso
        simp only [Fin.val_zero] at hw2
        omega
    have hcard := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree, Finset.card_singleton] at hcard
    omega
  have hv_ne_last : (v : ℕ) + 1 < n + 1 := by
    by_contra hlast
    have hv_val : (v : ℕ) = n := by omega
    have hvlast : v = Fin.last n := Fin.ext hv_val
    subst hvlast
    have hdeg1 : (pathGraph (n + 1)).degree (Fin.last n) = 1 :=
      isPendant_iff.mp (isPendant_last_pathGraph (by omega))
    omega
  exact (hasTriangleProperty_iff.mp hTri).2.1 v hv_ne0 hv_ne_last

private lemma degree_deleteLastGraph_le {n : ℕ} (Γ : SimpleGraph (Fin (n + 1)))
    [DecidableRel Γ.Adj] [DecidableRel (deleteLastGraph Γ).Adj] (v : Fin n) :
    (deleteLastGraph Γ).degree v ≤ Γ.degree v.castSucc := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn Fin.castSucc (fun k hk ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.castSucc_injective n h)
  rw [Finset.mem_coe, mem_neighborFinset] at hk ⊢
  exact (deleteLastGraph_adj Γ v k).mp hk

private lemma interior_nonzero_deleteLastGraph {n : ℕ} (Γ : SimpleGraph (Fin (n + 1)))
    [DecidableRel Γ.Adj] [DecidableRel (deleteLastGraph Γ).Adj]
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0) :
    ∀ v : Fin n, 1 < (deleteLastGraph Γ).degree v → leadingPrincipal A v v ≠ 0 := by
  intro v hv
  rw [leadingPrincipal_apply]
  exact hInt v.castSucc (lt_of_lt_of_le hv (degree_deleteLastGraph_le Γ v))

/-- For `3 ≤ n`, the leading `n × n` principal submatrix of a matrix with the triangle property
also satisfies the triangle property. -/
theorem leadingPrincipal_hasTriangleProperty {n : ℕ} (hn : 3 ≤ n) {R : Type*} [DivisionRing R]
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hTri : A.HasTriangleProperty) :
    (leadingPrincipal A).HasTriangleProperty := by
  rw [leadingPrincipal_def]
  exact hTri.submatrix_strictMono (by omega) Fin.strictMono_castSucc

/-- For `3 ≤ n`, the path-graph scalar `sScalar (pathGraph (n + 1)) A r` at `r = ⟨n - 1, _⟩`
simplifies to `A k.castSucc k.castSucc / pairMinor (leadingPrincipal A) r k` with
`k = ⟨n - 2, _⟩` and is nonzero. -/
theorem sScalar_pathGraph_eq_and_ne_zero {n : ℕ} (hn : 3 ≤ n)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hTri : A.HasTriangleProperty)
    (hRank : (leadingPrincipal A).rank = n) :
    let r : Fin n := ⟨n - 1, by omega⟩
    let k : Fin n := ⟨n - 2, by omega⟩
    sScalar (pathGraph (n + 1)) A r =
        A k.castSucc k.castSucc / pairMinor (leadingPrincipal A) r k ∧
      sScalar (pathGraph (n + 1)) A r ≠ 0 := by
  classical
  dsimp only
  let r : Fin n := ⟨n - 1, by omega⟩
  let k : Fin n := ⟨n - 2, by omega⟩
  have hΓ : (pathGraph (n + 1)).IsTree := isTree_pathGraph_add_one n
  have hpend : (pathGraph (n + 1)).IsPendant (Fin.last n) :=
    isPendant_last_pathGraph (by omega)
  have hr : (pathGraph (n + 1)).Adj r.castSucc (Fin.last n) := pathGraph_adj_pred_last (by omega)
  have hA : A.HasTreeangle (pathGraph (n + 1)) := hTri.hasTreeangle_pathGraph
  have hInt := interior_nonzero_of_hasTriangleProperty hTri
  have hUnit : IsUnit (leadingPrincipal A) := isUnit_leadingPrincipal_of_rank_eq hRank
  have hadj : (deleteLastGraph (pathGraph (n + 1))).Adj r k := by
    rw [deleteLastGraph_adj, pathGraph_adj]
    right
    simp only [r, k, Fin.val_castSucc]
    omega
  have hmin : pairMinor (leadingPrincipal A) r k ≠ 0 :=
    AdagG_part1 hΓ hpend hA hInt hUnit r k hadj
  have hnbr : (deleteLastGraph (pathGraph (n + 1))).neighborFinset r = {k} := by
    ext x
    rw [mem_neighborFinset, deleteLastGraph_adj, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
    simp only [r, k, Fin.val_castSucc]
    omega
  have hrr : A r.castSucc r.castSucc ≠ 0 := by
    refine (hasTriangleProperty_iff.mp hTri).2.1 r.castSucc ?_ ?_
    · simp only [r, Fin.val_castSucc]; omega
    · simp only [r, Fin.val_castSucc]; omega
  have hkk : A k.castSucc k.castSucc ≠ 0 := by
    refine (hasTriangleProperty_iff.mp hTri).2.1 k.castSucc ?_ ?_
    · simp only [k, Fin.val_castSucc]; omega
    · simp only [k, Fin.val_castSucc]; omega
  have hformula : sScalar (pathGraph (n + 1)) A r =
      A k.castSucc k.castSucc / pairMinor (leadingPrincipal A) r k := by
    rw [sScalar_eq_neighborFinset, hnbr, Finset.sum_singleton]
    have hpm : pairMinor (leadingPrincipal A) r k =
        A r.castSucc r.castSucc * A k.castSucc k.castSucc -
          A r.castSucc k.castSucc * A k.castSucc r.castSucc := by
      simp [pairMinor_apply, leadingPrincipal_apply]
    have hpm' : A r.castSucc r.castSucc * A k.castSucc k.castSucc -
        A r.castSucc k.castSucc * A k.castSucc r.castSucc ≠ 0 := by
      rwa [← hpm]
    rw [hpm, leadingPrincipal_apply, leadingPrincipal_apply]
    field_simp [hrr, hpm']
    ring
  exact ⟨hformula, hformula ▸ div_ne_zero hkk hmin⟩

/-- Every singular real matrix of order `n + 1` satisfying the triangle property whose leading
`n × n` principal submatrix has rank `n` has a pentadiagonal Moore–Penrose pseudoinverse. -/
theorem mppenta {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hTri : A.HasTriangleProperty) (hSing : A.det = 0)
    (hRank : (leadingPrincipal A).rank = n) :
    A.pinv.IsPentadiagonal := by
  classical
  have hn : 2 ≤ n := by
    have h1 := (hasTriangleProperty_iff.mp hTri).1
    omega
  let Γ := pathGraph (n + 1)
  let r : Fin n := ⟨n - 1, by omega⟩
  have hΓ : Γ.IsTree := isTree_pathGraph_add_one n
  have hpend : Γ.IsPendant (Fin.last n) := isPendant_last_pathGraph (by omega)
  have hr : Γ.Adj r.castSucc (Fin.last n) := pathGraph_adj_pred_last (by omega)
  have hA : A.HasTreeangle Γ := hTri.hasTreeangle_pathGraph
  have hInt := interior_nonzero_of_hasTriangleProperty hTri
  have hUnit : IsUnit (leadingPrincipal A) := isUnit_leadingPrincipal_of_rank_eq hRank
  have hblk := pinv_eq_treeangle_block hΓ hn hpend hr hSing hA hInt hUnit
  have hklein := klein_direct_weak_and_formula (isTree_deleteLastGraph_of_isPendant hΓ hpend)
    (HasTreeangle.leadingPrincipal hA) (interior_nonzero_deleteLastGraph Γ hInt) hUnit
  rw [isPentadiagonal_iff]
  intro i j hij
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last =>
      exfalso
      simp only [Fin.val_last] at hij
      omega
    | cast j₀ =>
      have hj₀ : (j₀ : ℕ) + 2 < n := by
        simp only [Fin.val_last, Fin.val_castSucc] at hij
        omega
      have hne : r ≠ j₀ := by
        intro h
        subst h
        simp only [r] at hj₀
        omega
      have hnot : ¬ (deleteLastGraph Γ).Adj r j₀ := by
        rw [deleteLastGraph_adj, pathGraph_adj]
        simp only [r, Fin.val_castSucc]
        omega
      rw [hblk.2.2.1 j₀, coreScaledInv_apply, hklein.2.2.2.2.2 hne hnot, mul_zero, zero_mul,
        mul_zero]
  | cast i₀ =>
    cases j using Fin.lastCases with
    | last =>
      have hi₀ : (i₀ : ℕ) + 2 < n := by
        simp only [Fin.val_last, Fin.val_castSucc] at hij
        omega
      have hne : i₀ ≠ r := by
        intro h
        subst h
        simp only [r] at hi₀
        omega
      have hnot : ¬ (deleteLastGraph Γ).Adj i₀ r := by
        rw [deleteLastGraph_adj, pathGraph_adj]
        simp only [r, Fin.val_castSucc]
        omega
      rw [hblk.2.1 i₀, coreScaledInv_apply, hklein.2.2.2.2.2 hne hnot, mul_zero, zero_mul,
        mul_zero]
    | cast j₀ =>
      simp only [Fin.val_castSucc] at hij
      have hne : i₀ ≠ j₀ := Fin.ne_of_val_ne (by omega)
      have hnot : ¬ (deleteLastGraph Γ).Adj i₀ j₀ := by
        rw [deleteLastGraph_adj, pathGraph_adj]
        simp only [Fin.val_castSucc]
        omega
      rw [hblk.1 i₀ j₀, coreScaledInv_apply, hklein.2.2.2.2.2 hne hnot, mul_zero, zero_mul]

end PentadiagonalTheorem

/-! ### 2. Characterization of When `G(A.pinv)` Is a Tree -/

section TreeCharacterizationSection

/-- Every edge in `newEdgesH Γ A r` connects `Fin.last n` to a neighbor `j.castSucc ≠ r.castSucc`
of `r.castSucc`, so `Γ.edgeSet` and `newEdgesH Γ A r` are disjoint whenever `Fin.last n` is
pendant with neighbor `r.castSucc`. -/
theorem disjoint_edgeSet_newEdgesH {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))} [DecidableRel Γ.Adj]
    (hpend : Γ.IsPendant (Fin.last n)) {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Disjoint Γ.edgeSet (newEdgesH Γ A r) := by
  rw [Set.disjoint_left]
  intro e heΓ heH
  obtain ⟨u, _, huniq⟩ := hpend.existsUnique_adj
  have hmem_case : ∃ j : Fin n, Γ.Adj r.castSucc j.castSucc ∧ e = s(j.castSucc, Fin.last n) := by
    rw [mem_newEdgesH_iff] at heH
    rcases heH with ⟨_, hcol⟩ | ⟨_, hrow⟩
    · rw [mem_pendantColNbrEdges_iff] at hcol
      obtain ⟨j, hadj, _, heq⟩ := hcol
      exact ⟨j, hadj, heq⟩
    · rw [mem_pendantRowNbrEdges_iff] at hrow
      obtain ⟨j, hadj, _, heq⟩ := hrow
      exact ⟨j, hadj, heq⟩
  obtain ⟨j, hadj_rj, rfl⟩ := hmem_case
  rw [SimpleGraph.mem_edgeSet] at heΓ
  have hjr : j.castSucc = r.castSucc :=
    (huniq j.castSucc heΓ.symm).trans (huniq r.castSucc hr.symm).symm
  exact hadj_rj.ne' hjr

/-- Removing `{s(r.castSucc, Fin.last n)}` from `Γ.edgeSet` preserves disjointness from
`newEdgesH Γ A r`. -/
theorem disjoint_sdiff_edgeSet_newEdgesH {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))}
    [DecidableRel Γ.Adj] (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Disjoint (Γ.edgeSet \ {s(r.castSucc, Fin.last n)}) (newEdgesH Γ A r) :=
  (disjoint_edgeSet_newEdgesH hpend hr A).mono_left Set.sdiff_subset

private lemma edgeSet_ncard_eq_of_isTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) :
    G.edgeSet.ncard + 1 = Fintype.card V := by
  classical
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact hG.card_edgeFinset

private lemma ncard_sdiff_singleton_of_mem {α : Type*} {S : Set α} (hfin : S.Finite) {x : α}
    (hx : x ∈ S) :
    (S \ {x}).ncard + 1 = S.ncard := by
  have h1 : (insert x (S \ {x})).ncard = (S \ {x}).ncard + 1 :=
    Set.ncard_insert_of_notMem (fun h ↦ h.2 rfl) (hfin.subset Set.sdiff_subset)
  rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx] at h1
  exact h1.symm

/-- Under the standing treeangle hypotheses, `A.pinv.symmSupportGraph` is a tree if and only if
either `sScalar Γ A r ≠ 0` and `newEdgesH Γ A r = ∅`, or `sScalar Γ A r = 0` and
`newEdgesH Γ A r` is a singleton. -/
theorem mptree {n : ℕ} (hn : 3 ≤ n) {Γ : SimpleGraph (Fin (n + 1))} [DecidableRel Γ.Adj]
    (hΓ : Γ.IsTree) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A))
    (hEdge : ∀ i j : Fin (n + 1), Γ.Adj i j → A i j ≠ 0 ∨ A j i ≠ 0) :
    A.pinv.symmSupportGraph.IsTree ↔
      (sScalar Γ A r ≠ 0 ∧ newEdgesH Γ A r = ∅) ∨
        (sScalar Γ A r = 0 ∧ ∃ e, newEdgesH Γ A r = {e}) := by
  have hΓ_card : Γ.edgeSet.ncard = n := by
    have h := edgeSet_ncard_eq_of_isTree hΓ
    rw [Fintype.card_fin] at h
    omega
  have hr_mem : s(r.castSucc, Fin.last n) ∈ Γ.edgeSet := by
    rw [SimpleGraph.mem_edgeSet]
    exact hr
  constructor
  · intro hG
    have hG_card : A.pinv.symmSupportGraph.edgeSet.ncard = n := by
      have h := edgeSet_ncard_eq_of_isTree hG
      rw [Fintype.card_fin] at h
      omega
    by_cases hs : sScalar Γ A r = 0
    · right
      refine ⟨hs, ?_⟩
      have hE := AdagG_part2_eq_zero hΓ (by omega) hpend hr hSing hA hInt hUnit hEdge hs
      have hdisj := disjoint_sdiff_edgeSet_newEdgesH hpend hr A
      have hnc := congrArg Set.ncard hE
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hG_card] at hnc
      have hsdiff : (Γ.edgeSet \ {s(r.castSucc, Fin.last n)}).ncard + 1 = Γ.edgeSet.ncard :=
        ncard_sdiff_singleton_of_mem (Set.toFinite _) hr_mem
      have hH_card : (newEdgesH Γ A r).ncard = 1 := by omega
      exact Set.ncard_eq_one.mp hH_card
    · left
      refine ⟨hs, ?_⟩
      have hE := AdagG_part2_ne_zero hΓ (by omega) hpend hr hSing hA hInt hUnit hEdge hs
      have hdisj := disjoint_edgeSet_newEdgesH hpend hr A
      have hnc := congrArg Set.ncard hE
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hG_card, hΓ_card] at hnc
      exact (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
  · rintro (⟨hs, hH⟩ | ⟨hs, e, hH⟩)
    · have hE := AdagG_part2_ne_zero hΓ (by omega) hpend hr hSing hA hInt hUnit hEdge hs
      rw [hH, Set.union_empty] at hE
      have heq : A.pinv.symmSupportGraph = Γ := SimpleGraph.edgeSet_inj.mp hE
      rwa [heq]
    · have hE := AdagG_part2_eq_zero hΓ (by omega) hpend hr hSing hA hInt hUnit hEdge hs
      have he_mem : e ∈ newEdgesH Γ A r := hH ▸ Set.mem_singleton e
      have he_shape :
          ∃ j : Fin n, Γ.Adj r.castSucc j.castSucc ∧ e = s(j.castSucc, Fin.last n) := by
        rw [mem_newEdgesH_iff] at he_mem
        rcases he_mem with ⟨_, hcol⟩ | ⟨_, hrow⟩
        · rw [mem_pendantColNbrEdges_iff] at hcol
          obtain ⟨j, hadj, _, heq⟩ := hcol
          exact ⟨j, hadj, heq⟩
        · rw [mem_pendantRowNbrEdges_iff] at hrow
          obtain ⟨j, hadj, _, heq⟩ := hrow
          exact ⟨j, hadj, heq⟩
      obtain ⟨j, _, rfl⟩ := he_shape
      have hdisj := disjoint_sdiff_edgeSet_newEdgesH hpend hr A
      have hG_ncard : A.pinv.symmSupportGraph.edgeSet.ncard = n := by
        have hnc := congrArg Set.ncard hE
        rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hH,
          Set.ncard_singleton] at hnc
        have hsdiff : (Γ.edgeSet \ {s(r.castSucc, Fin.last n)}).ncard + 1 = Γ.edgeSet.ncard :=
          ncard_sdiff_singleton_of_mem (Set.toFinite _) hr_mem
        omega
      have hTree' : (deleteLastGraph Γ).IsTree := isTree_deleteLastGraph_of_isPendant hΓ hpend
      let f : deleteLastGraph Γ →g A.pinv.symmSupportGraph :=
        { toFun := Fin.castSucc
          map_rel' := by
            intro a b hab
            rw [deleteLastGraph_adj] at hab
            rw [← SimpleGraph.mem_edgeSet, hE]
            refine Set.mem_union_left _ ⟨by rw [SimpleGraph.mem_edgeSet]; exact hab, ?_⟩
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Fin.castSucc_ne_last b h2
            · exact Fin.castSucc_ne_last a h1 }
      have hadj_j_last : A.pinv.symmSupportGraph.Adj j.castSucc (Fin.last n) := by
        rw [← SimpleGraph.mem_edgeSet, hE]
        exact Set.mem_union_right _ he_mem
      have hconn : A.pinv.symmSupportGraph.Connected := by
        rw [connected_iff_exists_forall_reachable]
        refine ⟨j.castSucc, fun v ↦ ?_⟩
        cases v using Fin.lastCases with
        | last => exact Adj.reachable hadj_j_last
        | cast v₀ => exact (hTree'.connected j v₀).map f
      rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_coe_set_eq,
        Nat.card_eq_fintype_card, Fintype.card_fin]
      exact ⟨hconn, by omega⟩

/-- Cardinality form of the tree characterization for `A.pinv.symmSupportGraph`, replacing the
singleton condition on `newEdgesH Γ A r` with `(newEdgesH Γ A r).ncard = 1`. -/
theorem mptree_iff_ncard {n : ℕ} (hn : 3 ≤ n) {Γ : SimpleGraph (Fin (n + 1))}
    [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A))
    (hEdge : ∀ i j : Fin (n + 1), Γ.Adj i j → A i j ≠ 0 ∨ A j i ≠ 0) :
    A.pinv.symmSupportGraph.IsTree ↔
      (sScalar Γ A r ≠ 0 ∧ newEdgesH Γ A r = ∅) ∨
        (sScalar Γ A r = 0 ∧ (newEdgesH Γ A r).ncard = 1) := by
  rw [mptree hn hΓ hpend hr hSing hA hInt hUnit hEdge]
  simp only [Set.ncard_eq_one]

end TreeCharacterizationSection

/-! ### 3. Characterization of When `A.pinv` Is `Γ`-Treediagonal -/

section TreediagonalCharacterization

/-- Rank-one pendant block form of a matrix `A` at `r`: the last column and bottom-right corner
vanish, the last row is `ζ • (Pi.single r 1 ᵥ* leadingPrincipal A)` for some `ζ ≠ 0`, and the
`r`-th column of `leadingPrincipal A` is `β • Pi.single r 1` for some `β ≠ 0`. -/
def IsPendantRankOneForm {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) : Prop :=
  ∃ ζ : ℝ, ζ ≠ 0 ∧ ∃ β : ℝ, β ≠ 0 ∧
    lastColVec A = 0 ∧
    A (Fin.last n) (Fin.last n) = 0 ∧
    lastRowVec A = ζ • (Pi.single r 1 ᵥ* leadingPrincipal A) ∧
    leadingPrincipal A *ᵥ Pi.single r 1 = β • Pi.single r 1

/-- Definitional expansion of `IsPendantRankOneForm`. -/
theorem isPendantRankOneForm_def {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) :
    IsPendantRankOneForm A r ↔
      ∃ ζ : ℝ, ζ ≠ 0 ∧ ∃ β : ℝ, β ≠ 0 ∧
        lastColVec A = 0 ∧
        A (Fin.last n) (Fin.last n) = 0 ∧
        lastRowVec A = ζ • (Pi.single r 1 ᵥ* leadingPrincipal A) ∧
        leadingPrincipal A *ᵥ Pi.single r 1 = β • Pi.single r 1 :=
  Iff.rfl

/-- Characterization of `IsPendantRankOneForm`. -/
@[simp]
theorem isPendantRankOneForm_iff {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r : Fin n} :
    IsPendantRankOneForm A r ↔
      ∃ ζ : ℝ, ζ ≠ 0 ∧ ∃ β : ℝ, β ≠ 0 ∧
        lastColVec A = 0 ∧
        A (Fin.last n) (Fin.last n) = 0 ∧
        lastRowVec A = ζ • (Pi.single r 1 ᵥ* leadingPrincipal A) ∧
        leadingPrincipal A *ᵥ Pi.single r 1 = β • Pi.single r 1 :=
  Iff.rfl

/-- Block-matrix characterization of `IsPendantRankOneForm` via `fromBlocks` and `finSumFinEquiv`.
-/
theorem isPendantRankOneForm_iff_exists_fromBlocks {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) :
    IsPendantRankOneForm A r ↔
      ∃ ζ : ℝ, ζ ≠ 0 ∧ ∃ β : ℝ, β ≠ 0 ∧
        A.submatrix finSumFinEquiv finSumFinEquiv =
          fromBlocks (leadingPrincipal A) (0 : Matrix (Fin n) (Fin 1) ℝ)
            (replicateRow (Fin 1) (ζ • (Pi.single r 1 ᵥ* leadingPrincipal A)))
            (0 : Matrix (Fin 1) (Fin 1) ℝ) ∧
        leadingPrincipal A *ᵥ Pi.single r 1 = β • Pi.single r 1 := by
  have hcast : ∀ i : Fin n, Fin.castAdd 1 i = i.castSucc := fun _ ↦ rfl
  have hnat : Fin.natAdd n (0 : Fin 1) = Fin.last n := Fin.ext (by simp)
  rw [isPendantRankOneForm_iff]
  constructor
  · rintro ⟨ζ, hζ, β, hβ, hcol, hlast, hrow, hBcol⟩
    refine ⟨ζ, hζ, β, hβ, ?_, hBcol⟩
    ext (i | i) (j | j)
    · simp [leadingPrincipal_apply, finSumFinEquiv_apply_left, hcast]
    · fin_cases j
      have hi := congrFun hcol i
      simpa [lastColVec_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hcast, hnat]
        using hi
    · fin_cases i
      have hj := congrFun hrow j
      simpa [lastRowVec_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hcast, hnat]
        using hj
    · fin_cases i
      fin_cases j
      simpa [finSumFinEquiv_apply_right, hnat] using hlast
  · rintro ⟨ζ, hζ, β, hβ, hblk, hBcol⟩
    refine ⟨ζ, hζ, β, hβ, ?_, ?_, ?_, hBcol⟩
    · ext i
      have hi := congrFun (congrFun hblk (Sum.inl i)) (Sum.inr 0)
      simpa [lastColVec_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hcast, hnat]
        using hi
    · have h0 := congrFun (congrFun hblk (Sum.inr 0)) (Sum.inr 0)
      simpa [finSumFinEquiv_apply_right, hnat] using h0
    · ext j
      have hj := congrFun (congrFun hblk (Sum.inr 0)) (Sum.inl j)
      simpa [lastRowVec_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hcast, hnat]
        using hj

/-- Block-matrix form implied by `IsPendantRankOneForm`. -/
theorem eq_fromBlocks_of_isPendantRankOneForm {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r : Fin n} (h : IsPendantRankOneForm A r) :
    ∃ ζ : ℝ, ζ ≠ 0 ∧ ∃ β : ℝ, β ≠ 0 ∧
      A.submatrix finSumFinEquiv finSumFinEquiv =
        fromBlocks (leadingPrincipal A) (0 : Matrix (Fin n) (Fin 1) ℝ)
          (replicateRow (Fin 1) (ζ • (Pi.single r 1 ᵥ* leadingPrincipal A)))
          (0 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      leadingPrincipal A *ᵥ Pi.single r 1 = β • Pi.single r 1 :=
  (isPendantRankOneForm_iff_exists_fromBlocks A r).mp h

private lemma isUnit_transpose_of_isUnit {n : ℕ} {R : Type*} [CommRing R]
    {B : Matrix (Fin n) (Fin n) R} (hB : IsUnit B) : IsUnit Bᵀ := by
  obtain ⟨U, hU⟩ := hB
  refine ⟨⟨Uᵀ, ((U⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R)ᵀ, ?_, ?_⟩, ?_⟩
  · rw [← transpose_mul, U.inv_mul, transpose_one]
  · rw [← transpose_mul, U.mul_inv, transpose_one]
  · exact congrArg transpose hU

/-- If `A.pinv` is `Γ`-treediagonal and `A (Fin.last n) r.castSucc ≠ 0`, then
`A r.castSucc (Fin.last n) = 0`. -/
theorem dag1_claim_last_col_zero {n : ℕ} (hn : 3 ≤ n) {Γ : SimpleGraph (Fin (n + 1))}
    [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A))
    (hEdge : ∀ i j : Fin (n + 1), Γ.Adj i j → A i j ≠ 0 ∨ A j i ≠ 0)
    (htree : A.pinv.IsTreediagonal Γ) (hlast_r : A (Fin.last n) r.castSucc ≠ 0) :
    A r.castSucc (Fin.last n) = 0 := by
  by_contra hr_last
  have hAdag := AdagG hn hΓ hpend hr hSing hA hInt hUnit hEdge
  have hsupp : A.pinv.symmSupportGraph = Γ := isTreediagonal_iff_supportGraph_eq.mp htree
  have hH_eq : newEdgesH Γ A r = pendantColNbrEdges Γ A r ∪ pendantRowNbrEdges Γ A r :=
    hAdag.2.2.1 ⟨hr_last, hlast_r⟩
  have hH_sub_pinv : newEdgesH Γ A r ⊆ A.pinv.symmSupportGraph.edgeSet := by
    by_cases hs : sScalar Γ A r = 0
    · rw [hAdag.2.2.2.2.2 hs]
      exact Set.subset_union_right
    · rw [hAdag.2.2.2.2.1 hs]
      exact Set.subset_union_right
  have hH_sub : newEdgesH Γ A r ⊆ Γ.edgeSet := by
    rwa [hsupp] at hH_sub_pinv
  have hTree' : (deleteLastGraph Γ).IsTree := isTree_deleteLastGraph_of_isPendant hΓ hpend
  have : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp
      (by simpa only [Fintype.card_fin] using (by omega : 1 < n))
  obtain ⟨u, hu⟩ := exists_ne r
  obtain ⟨p⟩ := hTree'.connected r u
  cases p with
  | nil => exact (hu rfl).elim
  | @cons _ ℓ _ hrℓ _ =>
    have hℓr : ℓ ≠ r := hrℓ.ne'
    have hadj : Γ.Adj r.castSucc ℓ.castSucc := (deleteLastGraph_adj Γ r ℓ).mp hrℓ
    have hmem_H : s(ℓ.castSucc, Fin.last n) ∈ newEdgesH Γ A r := by
      rw [hH_eq]
      rcases hEdge r.castSucc ℓ.castSucc hadj with hrl | hlr
      · exact Set.mem_union_right _ ((mem_pendantRowNbrEdges_iff Γ A r _).mpr ⟨ℓ, hadj, hrl, rfl⟩)
      · exact Set.mem_union_left _ ((mem_pendantColNbrEdges_iff Γ A r _).mpr ⟨ℓ, hadj, hlr, rfl⟩)
    have hmem_Γ : Γ.Adj ℓ.castSucc (Fin.last n) := by
      have h := hH_sub hmem_H
      rwa [SimpleGraph.mem_edgeSet] at h
    obtain ⟨w, _, huniq⟩ := hpend.existsUnique_adj
    have hℓ_eq : ℓ.castSucc = r.castSucc :=
      (huniq ℓ.castSucc hmem_Γ.symm).trans (huniq r.castSucc hr.symm).symm
    exact hℓr (Fin.castSucc_injective n hℓ_eq)

private lemma dag1_mp_of_pinv_r_last_ne_zero {n : ℕ} (hn : 3 ≤ n)
    {Γ : SimpleGraph (Fin (n + 1))} [DecidableRel Γ.Adj]
    (hΓ : Γ.IsTree) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A))
    (hEdge : ∀ i j : Fin (n + 1), Γ.Adj i j → A i j ≠ 0 ∨ A j i ≠ 0)
    (htree : A.pinv.IsTreediagonal Γ) (hp_rlast : A.pinv r.castSucc (Fin.last n) ≠ 0) :
    IsPendantRankOneForm A r := by
  let B := leadingPrincipal A
  have hblk := pinv_eq_treeangle_block hΓ (by omega) hpend hr hSing hA hInt hUnit
  obtain ⟨hrr, hcol⟩ := lastColVec_eq_leadingPrincipal_mulVec hΓ (by omega) hpend hr hA hInt
  have hrow := lastRowVec_eq_vecMul_leadingPrincipal hΓ (by omega) hpend hr hA hInt
  have hrlast_eq := hblk.2.1 r
  have hlast_r : A (Fin.last n) r.castSucc ≠ 0 := by
    intro h0
    exact hp_rlast (by rw [hrlast_eq, h0, zero_div, zero_mul])
  have hcore_rr : coreScaledInv A r r r ≠ 0 := by
    intro h0
    exact hp_rlast (by rw [hrlast_eq, h0, mul_zero])
  have hBinv_rr : B⁻¹ r r ≠ 0 := by
    rw [coreScaledInv_apply] at hcore_rr
    intro h0
    exact hcore_rr (by rw [show (leadingPrincipal A)⁻¹ r r = B⁻¹ r r from rfl, h0, mul_zero,
      zero_mul])
  have hBinv_off : ∀ i : Fin n, i ≠ r → B⁻¹ i r = 0 := by
    intro i hir
    have hnot_adj : ¬ Γ.Adj i.castSucc (Fin.last n) := by
      intro hadj
      obtain ⟨u, _, huniq⟩ := hpend.existsUnique_adj
      have heq := (huniq i.castSucc hadj.symm).trans (huniq r.castSucc hr.symm).symm
      exact hir (Fin.castSucc_injective n heq)
    have hp0 : A.pinv i.castSucc (Fin.last n) = 0 :=
      (isWeaklyTreediagonal_iff.mp (isTreediagonal_iff.mp htree).1) i.castSucc (Fin.last n)
        (Fin.castSucc_ne_last i) hnot_adj
    rw [hblk.2.1 i] at hp0
    have hdiv : A (Fin.last n) r.castSucc / A r.castSucc r.castSucc ≠ 0 :=
      div_ne_zero hlast_r hrr
    have hcore0 : coreScaledInv A r i r = 0 := (mul_eq_zero.mp hp0).resolve_left hdiv
    rw [coreScaledInv_apply] at hcore0
    have hd2 : (diagD2Vec A r i)⁻¹ ≠ 0 := inv_ne_zero (diagD2Vec_ne_zero A r i)
    have hd1 : (diagD1Vec A r r)⁻¹ ≠ 0 := inv_ne_zero (diagD1Vec_ne_zero A r r)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hcore0).resolve_right hd1)).resolve_left hd2
  let δ : ℝ := B⁻¹ r r
  have hδ : δ ≠ 0 := hBinv_rr
  have hBinv_col : B⁻¹ *ᵥ Pi.single r 1 = δ • Pi.single r 1 := by
    ext i
    rw [mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hir : i = r
    · subst hir; simp [δ]
    · simp [hir, hBinv_off i hir]
  have hBdet : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hUnit
  have hBmul : Pi.single r (1 : ℝ) = δ • (B *ᵥ Pi.single r 1) := by
    calc Pi.single r (1 : ℝ)
        = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single r 1 := (one_mulVec _).symm
      _ = (B * B⁻¹) *ᵥ Pi.single r 1 := by rw [Matrix.mul_nonsing_inv B hBdet]
      _ = B *ᵥ (B⁻¹ *ᵥ Pi.single r 1) := by rw [mulVec_mulVec]
      _ = B *ᵥ (δ • Pi.single r 1) := by rw [hBinv_col]
      _ = δ • (B *ᵥ Pi.single r 1) := mulVec_smul B δ _
  have hBcol : B *ᵥ Pi.single r 1 = δ⁻¹ • Pi.single r 1 := by
    have h1 := congrArg (fun x : Fin n → ℝ ↦ δ⁻¹ • x) hBmul
    rw [smul_smul, inv_mul_cancel₀ hδ, one_smul] at h1
    exact h1.symm
  have hr_last : A r.castSucc (Fin.last n) = 0 :=
    dag1_claim_last_col_zero hn hΓ hpend hr hSing hA hInt hUnit hEdge htree hlast_r
  have hcol0 : lastColVec A = 0 := by
    rw [hcol, hr_last, zero_div, zero_smul]
  have hdiag := (diag_mul_last_eq_edge_prod hΓ (by omega) hpend hr hSing hA hInt hUnit).2
  have hlast0 : A (Fin.last n) (Fin.last n) = 0 := by
    rw [hr_last, zero_mul] at hdiag
    exact (mul_eq_zero.mp hdiag).resolve_left hrr
  let ζ : ℝ := A (Fin.last n) r.castSucc / A r.castSucc r.castSucc
  have hζ : ζ ≠ 0 := div_ne_zero hlast_r hrr
  exact ⟨ζ, hζ, δ⁻¹, inv_ne_zero hδ, hcol0, hlast0, hrow, hBcol⟩

private lemma transpose_treeangle_hypotheses {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))}
    [DecidableRel Γ.Adj] {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A)) :
    Aᵀ.det = 0 ∧ Aᵀ.HasTreeangle Γ ∧
      (∀ v : Fin (n + 1), 1 < Γ.degree v → Aᵀ v v ≠ 0) ∧ IsUnit (leadingPrincipal Aᵀ) :=
  ⟨by simpa only [det_transpose] using hSing, hasTreeangle_transpose_iff.mpr hA,
    fun v hv ↦ hInt v hv,
    by rw [leadingPrincipal_transpose]; exact isUnit_transpose_of_isUnit hUnit⟩

/-- Forward direction of the treediagonal characterization: if `A.pinv` is `Γ`-treediagonal,
then either `A` or `Aᵀ` is in `IsPendantRankOneForm _ r`. -/
theorem dag1_mp {n : ℕ} (hn : 3 ≤ n) {Γ : SimpleGraph (Fin (n + 1))} [DecidableRel Γ.Adj]
    (hΓ : Γ.IsTree) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A))
    (hEdge : ∀ i j : Fin (n + 1), Γ.Adj i j → A i j ≠ 0 ∨ A j i ≠ 0)
    (htree : A.pinv.IsTreediagonal Γ) :
    IsPendantRankOneForm A r ∨ IsPendantRankOneForm Aᵀ r := by
  rcases (isTreediagonal_iff.mp htree).2 r.castSucc (Fin.last n) hr with hp_rlast | hp_lastr
  · exact Or.inl (dag1_mp_of_pinv_r_last_ne_zero hn hΓ hpend hr hSing hA hInt hUnit hEdge htree
      hp_rlast)
  · right
    obtain ⟨hSingT, hAT, hIntT, hUnitT⟩ := transpose_treeangle_hypotheses hSing hA hInt hUnit
    have hEdgeT : ∀ i j : Fin (n + 1), Γ.Adj i j → Aᵀ i j ≠ 0 ∨ Aᵀ j i ≠ 0 :=
      fun i j hij ↦ (hEdge i j hij).symm
    have htreeT : Aᵀ.pinv.IsTreediagonal Γ := by
      rw [pinv_transpose]
      exact isTreediagonal_transpose_iff.mpr htree
    have hp_rlastT : Aᵀ.pinv r.castSucc (Fin.last n) ≠ 0 := by
      simpa only [pinv_transpose, transpose_apply] using hp_lastr
    exact dag1_mp_of_pinv_r_last_ne_zero hn hΓ hpend hr hSingT hAT hIntT hUnitT hEdgeT htreeT
      hp_rlastT

private lemma dag1_mpr_weak_left {n : ℕ} (hn : 2 ≤ n) {Γ : SimpleGraph (Fin (n + 1))}
    [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A)) (hform : IsPendantRankOneForm A r) :
    A.pinv.IsWeaklyTreediagonal Γ ∧ A.pinv r.castSucc (Fin.last n) ≠ 0 := by
  classical
  rcases hform with ⟨ζ, hζ, β, hβ, hcol0, _, hrow, hBcol⟩
  let B := leadingPrincipal A
  have hr_last : A r.castSucc (Fin.last n) = 0 := by
    have := congrFun hcol0 r
    simpa only [lastColVec_apply, Pi.zero_apply] using this
  have hBrr : B r r = β := by
    have h := congrFun hBcol r
    simpa only [mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      mul_one] using h
  have hrr : A r.castSucc r.castSucc = β := by
    simpa only [B, leadingPrincipal_apply] using hBrr
  have hlast_r : A (Fin.last n) r.castSucc = ζ * β := by
    have h := congrFun hrow r
    simpa only [lastRowVec_apply, Pi.smul_apply, smul_eq_mul, single_one_vecMul, row_apply,
      B, leadingPrincipal_apply, hrr] using h
  have hBdet : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hUnit
  have hBinv_mul : Pi.single r (1 : ℝ) = β • (B⁻¹ *ᵥ Pi.single r 1) := by
    calc Pi.single r (1 : ℝ)
        = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single r 1 := (one_mulVec _).symm
      _ = (B⁻¹ * B) *ᵥ Pi.single r 1 := by rw [Matrix.nonsing_inv_mul B hBdet]
      _ = B⁻¹ *ᵥ (B *ᵥ Pi.single r 1) := by rw [mulVec_mulVec]
      _ = B⁻¹ *ᵥ (β • Pi.single r 1) := by rw [hBcol]
      _ = β • (B⁻¹ *ᵥ Pi.single r 1) := mulVec_smul B⁻¹ β _
  have hBinv_col : B⁻¹ *ᵥ Pi.single r 1 = β⁻¹ • Pi.single r 1 := by
    have h1 := congrArg (fun x : Fin n → ℝ ↦ β⁻¹ • x) hBinv_mul
    rw [smul_smul, inv_mul_cancel₀ hβ, one_smul] at h1
    exact h1.symm
  have hBinv_rr : B⁻¹ r r = β⁻¹ := by
    have h := congrFun hBinv_col r
    simpa only [mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      mul_one] using h
  have hBinv_off : ∀ i : Fin n, i ≠ r → B⁻¹ i r = 0 := by
    intro i hir
    have h := congrFun hBinv_col i
    simpa only [mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_of_ne hir, mul_zero] using h
  have hblk := pinv_eq_treeangle_block hΓ hn hpend hr hSing hA hInt hUnit
  have hklein := klein_direct_weak_and_formula (isTree_deleteLastGraph_of_isPendant hΓ hpend)
    (HasTreeangle.leadingPrincipal hA) (interior_nonzero_deleteLastGraph Γ hInt) hUnit
  refine ⟨?_, ?_⟩
  · rw [isWeaklyTreediagonal_iff]
    intro u v huv hnot
    cases u using Fin.lastCases with
    | last =>
      cases v using Fin.lastCases with
      | last => exact (huv rfl).elim
      | cast v₀ =>
        rw [hblk.2.2.1 v₀, hr_last, zero_div, zero_mul]
    | cast u₀ =>
      cases v using Fin.lastCases with
      | last =>
        have hur : u₀ ≠ r := by
          intro h
          subst h
          exact hnot hr
        rw [hblk.2.1 u₀, coreScaledInv_apply, hBinv_off u₀ hur, mul_zero, zero_mul, mul_zero]
      | cast v₀ =>
        have huv' : u₀ ≠ v₀ := fun h ↦ huv (congrArg Fin.castSucc h)
        have hnot' : ¬ (deleteLastGraph Γ).Adj u₀ v₀ := fun hadj ↦
          hnot ((deleteLastGraph_adj Γ u₀ v₀).mp hadj)
        rw [hblk.1 u₀ v₀, coreScaledInv_apply, hklein.2.2.2.2.2 huv' hnot', mul_zero, zero_mul]
  · rw [hblk.2.1 r, coreScaledInv_apply, hlast_r, hrr, hBinv_rr]
    have hnz : (ζ * β / β) ≠ 0 := div_ne_zero (mul_ne_zero hζ hβ) hβ
    have hd2 : (diagD2Vec A r r)⁻¹ ≠ 0 := inv_ne_zero (diagD2Vec_ne_zero A r r)
    have hd1 : (diagD1Vec A r r)⁻¹ ≠ 0 := inv_ne_zero (diagD1Vec_ne_zero A r r)
    exact mul_ne_zero hnz (mul_ne_zero (mul_ne_zero hd2 (inv_ne_zero hβ)) hd1)

/-- Weak converse of the treediagonal characterization without edge-nonvanishing: if either `A`
or `Aᵀ` is in `IsPendantRankOneForm _ r`, then `A.pinv` is weakly `Γ`-treediagonal. -/
theorem dag1_mpr_weak {n : ℕ} (hn : 2 ≤ n) {Γ : SimpleGraph (Fin (n + 1))} [DecidableRel Γ.Adj]
    (hΓ : Γ.IsTree) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A))
    (hform : IsPendantRankOneForm A r ∨ IsPendantRankOneForm Aᵀ r) :
    A.pinv.IsWeaklyTreediagonal Γ := by
  rcases hform with hformA | hformAT
  · exact (dag1_mpr_weak_left hn hΓ hpend hr hSing hA hInt hUnit hformA).1
  · obtain ⟨hSingT, hAT, hIntT, hUnitT⟩ := transpose_treeangle_hypotheses hSing hA hInt hUnit
    have hwT := (dag1_mpr_weak_left hn hΓ hpend hr hSingT hAT hIntT hUnitT hformAT).1
    rw [pinv_transpose] at hwT
    exact isWeaklyTreediagonal_transpose_iff.mp hwT

private lemma dag1_mpr_left {n : ℕ} (hn : 2 ≤ n) {Γ : SimpleGraph (Fin (n + 1))}
    [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A))
    (hEdge : ∀ i j : Fin (n + 1), Γ.Adj i j → A i j ≠ 0 ∨ A j i ≠ 0)
    (hform : IsPendantRankOneForm A r) :
    A.pinv.IsTreediagonal Γ := by
  classical
  obtain ⟨hweak, hp_rlast⟩ := dag1_mpr_weak_left hn hΓ hpend hr hSing hA hInt hUnit hform
  have hblk := pinv_eq_treeangle_block hΓ hn hpend hr hSing hA hInt hUnit
  have hEdge' : ∀ u v : Fin n, (deleteLastGraph Γ).Adj u v →
      leadingPrincipal A u v ≠ 0 ∨ leadingPrincipal A v u ≠ 0 := fun u v huv ↦ by
    simpa only [leadingPrincipal_apply] using
      hEdge u.castSucc v.castSucc ((deleteLastGraph_adj Γ u v).mp huv)
  have hstrict := klein_direct_strict (isTree_deleteLastGraph_of_isPendant hΓ hpend)
    (HasTreeangle.leadingPrincipal hA) (interior_nonzero_deleteLastGraph Γ hInt) hUnit hEdge'
  rw [isTreediagonal_iff]
  refine ⟨hweak, fun u v hadj ↦ ?_⟩
  cases u using Fin.lastCases with
  | last =>
    cases v using Fin.lastCases with
    | last => exact (Γ.ne_of_adj hadj rfl).elim
    | cast v₀ =>
      obtain ⟨w, _, huniq⟩ := hpend.existsUnique_adj
      have hvr : v₀ = r :=
        Fin.castSucc_injective n ((huniq v₀.castSucc hadj).trans (huniq r.castSucc hr.symm).symm)
      subst hvr
      exact Or.inr hp_rlast
  | cast u₀ =>
    cases v using Fin.lastCases with
    | last =>
      obtain ⟨w, _, huniq⟩ := hpend.existsUnique_adj
      have hur : u₀ = r :=
        Fin.castSucc_injective n
          ((huniq u₀.castSucc hadj.symm).trans (huniq r.castSucc hr.symm).symm)
      subst hur
      exact Or.inl hp_rlast
    | cast v₀ =>
      have hadj' : (deleteLastGraph Γ).Adj u₀ v₀ := (deleteLastGraph_adj Γ u₀ v₀).mpr hadj
      rw [hblk.1 u₀ v₀, hblk.1 v₀ u₀]
      rcases (isTreediagonal_iff.mp hstrict).2 u₀ v₀ hadj' with h1 | h2
      · left
        rw [coreScaledInv_apply]
        exact mul_ne_zero (mul_ne_zero (inv_ne_zero (diagD2Vec_ne_zero A r u₀)) h1)
          (inv_ne_zero (diagD1Vec_ne_zero A r v₀))
      · right
        rw [coreScaledInv_apply]
        exact mul_ne_zero (mul_ne_zero (inv_ne_zero (diagD2Vec_ne_zero A r v₀)) h2)
          (inv_ne_zero (diagD1Vec_ne_zero A r u₀))

/-- Converse direction of the treediagonal characterization: if either `A` or `Aᵀ` is in
`IsPendantRankOneForm _ r`, then `A.pinv` is `Γ`-treediagonal. -/
theorem dag1_mpr {n : ℕ} (hn : 3 ≤ n) {Γ : SimpleGraph (Fin (n + 1))} [DecidableRel Γ.Adj]
    (hΓ : Γ.IsTree) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A))
    (hEdge : ∀ i j : Fin (n + 1), Γ.Adj i j → A i j ≠ 0 ∨ A j i ≠ 0)
    (hform : IsPendantRankOneForm A r ∨ IsPendantRankOneForm Aᵀ r) :
    A.pinv.IsTreediagonal Γ := by
  rcases hform with hformA | hformAT
  · exact dag1_mpr_left (by omega) hΓ hpend hr hSing hA hInt hUnit hEdge hformA
  · obtain ⟨hSingT, hAT, hIntT, hUnitT⟩ := transpose_treeangle_hypotheses hSing hA hInt hUnit
    have hEdgeT : ∀ i j : Fin (n + 1), Γ.Adj i j → Aᵀ i j ≠ 0 ∨ Aᵀ j i ≠ 0 :=
      fun i j hij ↦ (hEdge i j hij).symm
    have htT := dag1_mpr_left (by omega) hΓ hpend hr hSingT hAT hIntT hUnitT hEdgeT hformAT
    rw [pinv_transpose] at htT
    exact isTreediagonal_transpose_iff.mp htT

/-- Under the standing treeangle hypotheses, `A.pinv` is `Γ`-treediagonal if and only if
either `A` or `Aᵀ` is in `IsPendantRankOneForm _ r`. -/
theorem dag1 {n : ℕ} (hn : 3 ≤ n) {Γ : SimpleGraph (Fin (n + 1))} [DecidableRel Γ.Adj]
    (hΓ : Γ.IsTree) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A))
    (hEdge : ∀ i j : Fin (n + 1), Γ.Adj i j → A i j ≠ 0 ∨ A j i ≠ 0) :
    A.pinv.IsTreediagonal Γ ↔ IsPendantRankOneForm A r ∨ IsPendantRankOneForm Aᵀ r :=
  ⟨dag1_mp hn hΓ hpend hr hSing hA hInt hUnit hEdge,
    dag1_mpr hn hΓ hpend hr hSing hA hInt hUnit hEdge⟩

end TreediagonalCharacterization

/-! ### 4. Joint Non-Vacuity Witness -/

section NonVacuityWitness

private def witnessGraph5 : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2)
  symm := ⟨by intro u v h; rcases h with h | h | h | h | h | h | h | h <;> simp_all⟩
  loopless := ⟨by intro u h; rcases h with h | h | h | h | h | h | h | h <;> omega⟩

private instance instDecidableRelWitnessGraph5 : DecidableRel witnessGraph5.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private def witnessMatrix5 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![![1, -2, -6, 0, -12],
      ![1, 1, 3, 0, 6],
      ![0, 0, 1, 0, 2],
      ![0, 0, -1, 1, -2],
      ![0, 0, 0, 0, 0]]

private lemma not_mem_support_of_degree_le_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : V} (hdeg : G.degree k ≤ 1) :
    ∀ {i j : V} (p : G.Walk i j), p.IsPath → k ≠ i → k ≠ j → k ∉ p.support
  | _, _, .nil, _, hki, _, hk => by
    rw [Walk.support_nil, List.mem_singleton] at hk
    exact hki hk
  | i, j, .cons (v := b) hib q, hp, hki, hkj, hk => by
    classical
    rcases List.mem_cons.mp hk with hkeq | hkq
    · exact hki hkeq
    · by_cases hkb : k = b
      · subst hkb
        cases q with
        | nil => exact hkj rfl
        | @cons _ c _ hkc r =>
          have hnod := (List.nodup_cons.mp hp.support_nodup).1
          have hic : i ≠ c := by
            intro h
            subst h
            exact hnod (List.mem_cons_of_mem k r.start_mem_support)
          have hsub : ({i, c} : Finset V) ⊆ G.neighborFinset k := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rw [mem_neighborFinset]
            rcases hw with rfl | rfl
            · exact hib.symm
            · exact hkc
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_pair hic, card_neighborFinset_eq_degree] at hcard
          omega
      · exact not_mem_support_of_degree_le_one hdeg q hp.of_cons hkb hkj hkq

private lemma witnessGraph5_isTree : witnessGraph5.IsTree := by
  have hconn : witnessGraph5.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨2, fun v ↦ ?_⟩
    fin_cases v
    · exact (Adj.reachable (show witnessGraph5.Adj 2 1 by simp [witnessGraph5])).trans
        (Adj.reachable (show witnessGraph5.Adj 1 0 by simp [witnessGraph5]))
    · exact Adj.reachable (show witnessGraph5.Adj 2 1 by simp [witnessGraph5])
    · exact Reachable.refl 2
    · exact Adj.reachable (show witnessGraph5.Adj 2 3 by simp [witnessGraph5])
    · exact Adj.reachable (show witnessGraph5.Adj 2 4 by simp [witnessGraph5])
  have hcard : Nat.card witnessGraph5.edgeSet + 1 = Nat.card (Fin 5) := by
    rw [Nat.card_coe_set_eq, ← witnessGraph5.coe_edgeFinset, Set.ncard_coe_finset,
      Nat.card_eq_fintype_card, Fintype.card_fin]
    have hedg : witnessGraph5.edgeFinset.card = 4 := by decide
    omega
  exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩

private lemma witnessGraph5_path_one_mem :
    ∀ {a b : Fin 5} (r : witnessGraph5.Walk a b), r.IsPath → 1 ∈ r.support →
      1 ≠ a → 1 ≠ b → a = 0 ∨ b = 0
  | _, _, .nil, _, h1mem, h1a, _ => by
    rw [Walk.support_nil, List.mem_singleton] at h1mem
    exact (h1a h1mem).elim
  | x, _, .cons (v := y) hxy s, hs, h1mem, h1x, h1z => by
    rcases List.mem_cons.mp h1mem with rfl | h1s
    · exact (h1x rfl).elim
    · by_cases hy1 : y = 1
      · subst hy1
        cases s with
        | nil => exact (h1z rfl).elim
        | @cons _ w _ h1w t =>
          have hxw : x ≠ w := by
            intro h
            subst h
            have hnod := (List.nodup_cons.mp hs.support_nodup).1
            exact hnod (List.mem_cons_of_mem 1 t.start_mem_support)
          have hx_adj : x = 0 ∨ x = 2 := by
            fin_cases x <;> simp [witnessGraph5] at hxy ⊢
          have hw_adj : w = 0 ∨ w = 2 := by
            fin_cases w <;> simp [witnessGraph5] at h1w ⊢
          rcases hx_adj with rfl | rfl
          · left; rfl
          · rcases hw_adj with rfl | rfl
            · right
              cases t with
              | nil => rfl
              | @cons _ u _ h0u t' =>
                have hu1 : u = 1 := by
                  fin_cases u <;> simp [witnessGraph5] at h0u ⊢
                subst hu1
                have hnod := (List.nodup_cons.mp (List.nodup_cons.mp hs.support_nodup).2).1
                exact (hnod (List.mem_cons_of_mem 0 t'.start_mem_support)).elim
            · exact (hxw rfl).elim
      · have hy1' : 1 ≠ y := Ne.symm hy1
        rcases witnessGraph5_path_one_mem s hs.of_cons h1s hy1' h1z with rfl | rfl
        · have hx1 : x = 1 := by
            fin_cases x <;> simp [witnessGraph5] at hxy ⊢
          exact (h1x hx1.symm).elim
        · exact Or.inr rfl

private lemma witnessGraph5_hasTreeangle : witnessMatrix5.HasTreeangle witnessGraph5 := by
  have hT := witnessGraph5_isTree
  rw [hasTreeangle_iff_uniquePath hT]
  intro i j k hk
  by_cases hki : k = i
  · subst hki; exact mul_comm _ _
  by_cases hkj : k = j
  · subst hkj; rfl
  have hp := hT.uniquePath_isPath i j
  fin_cases k
  · exact absurd hk (not_mem_support_of_degree_le_one (by decide) _ hp hki hkj)
  · rcases witnessGraph5_path_one_mem (hT.uniquePath i j) hp hk hki hkj with rfl | rfl
    · fin_cases j
      · change (1 : Fin 5) ∈ (hT.uniquePath 0 0).support at hk
        simp at hk
      · exact (hkj rfl).elim
      · simp [witnessMatrix5]; norm_num
      · simp [witnessMatrix5]
      · simp [witnessMatrix5]; norm_num
    · fin_cases i
      · change (1 : Fin 5) ∈ (hT.uniquePath 0 0).support at hk
        simp at hk
      · exact (hki rfl).elim
      · simp [witnessMatrix5]
      · simp [witnessMatrix5]
      · simp [witnessMatrix5]
  · have hrest : (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨
        (i = 3 ∧ j = 3) ∨
        witnessMatrix5 i j * witnessMatrix5 2 2 = witnessMatrix5 i 2 * witnessMatrix5 2 j := by
      fin_cases i <;> fin_cases j <;> simp [witnessMatrix5] <;> norm_num
    rcases hrest with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | heq
    · have hp0 : hT.uniquePath (0 : Fin 5) 0 = Walk.nil := by simp
      rw [hp0, Walk.support_nil, List.mem_singleton] at hk
      exact absurd hk (by decide)
    · have hadj : witnessGraph5.Adj 0 1 := by simp [witnessGraph5]
      have hp01 : hT.uniquePath (0 : Fin 5) 1 = Walk.cons hadj Walk.nil :=
        (hT.uniquePath_eq_of_isPath (Walk.IsPath.of_adj hadj)).symm
      rw [hp01] at hk
      simp at hk
    · have hadj : witnessGraph5.Adj 1 0 := by simp [witnessGraph5]
      have hp10 : hT.uniquePath (1 : Fin 5) 0 = Walk.cons hadj Walk.nil :=
        (hT.uniquePath_eq_of_isPath (Walk.IsPath.of_adj hadj)).symm
      rw [hp10] at hk
      simp at hk
    · have hp1 : hT.uniquePath (1 : Fin 5) 1 = Walk.nil := by simp
      rw [hp1, Walk.support_nil, List.mem_singleton] at hk
      exact absurd hk (by decide)
    · have hp3 : hT.uniquePath (3 : Fin 5) 3 = Walk.nil := by simp
      rw [hp3, Walk.support_nil, List.mem_singleton] at hk
      exact absurd hk (by decide)
    · exact heq
  · exact absurd hk (not_mem_support_of_degree_le_one (by decide) _ hp hki hkj)
  · exact absurd hk (not_mem_support_of_degree_le_one (by decide) _ hp hki hkj)

/-- Non-vacuity witness showing that all standing hypotheses of `AdagG`, `mptree`, and `dag1`
hold jointly on a `5 × 5` treeangle matrix (`n = 4 ≥ 3`), and that `A.pinv.IsTreediagonal Γ`
and `IsPendantRankOneForm Aᵀ 2` hold. -/
theorem dag1_joint_hypotheses_inhabited :
    ∃ (Γ : SimpleGraph (Fin 5)) (_ : DecidableRel Γ.Adj) (r : Fin 4)
      (A : Matrix (Fin 5) (Fin 5) ℝ),
      Γ.IsTree ∧
      Γ.IsPendant (Fin.last 4) ∧
      Γ.Adj r.castSucc (Fin.last 4) ∧
      A.det = 0 ∧
      A.HasTreeangle Γ ∧
      (∀ v : Fin 5, 1 < Γ.degree v → A v v ≠ 0) ∧
      IsUnit (leadingPrincipal A) ∧
      (∀ i j : Fin 5, Γ.Adj i j → A i j ≠ 0 ∨ A j i ≠ 0) ∧
      IsPendantRankOneForm Aᵀ r ∧
      A.pinv.IsTreediagonal Γ := by
  let Γ := witnessGraph5
  let r : Fin 4 := 2
  let A := witnessMatrix5
  have hΓ : Γ.IsTree := witnessGraph5_isTree
  have hpend : Γ.IsPendant (Fin.last 4) := by
    rw [isPendant_iff]
    decide
  have hr : Γ.Adj r.castSucc (Fin.last 4) := by simp [Γ, witnessGraph5, r]
  have hSing : A.det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero 4 (fun j ↦ by fin_cases j <;> simp [A, witnessMatrix5])
  have hA : A.HasTreeangle Γ := witnessGraph5_hasTreeangle
  have hInt : ∀ v : Fin 5, 1 < Γ.degree v → A v v ≠ 0 := by
    intro v hv
    fin_cases v
    · simp [A, witnessMatrix5]
    · simp [A, witnessMatrix5]
    · simp [A, witnessMatrix5]
    · simp [A, witnessMatrix5]
    · exact absurd hv (by decide)
  have hUnit : IsUnit (leadingPrincipal A) := by
    let Binv : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![1 / 3, 2 / 3, 0, 0], ![-1 / 3, 1 / 3, -3, 0], ![0, 0, 1, 0], ![0, 0, 1, 1]]
    refine ⟨⟨leadingPrincipal A, Binv, ?_, ?_⟩, rfl⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Binv, Matrix.mul_apply, Fin.sum_univ_four, leadingPrincipal_apply,
          A, witnessMatrix5] <;>
        norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Binv, Matrix.mul_apply, Fin.sum_univ_four, leadingPrincipal_apply,
          A, witnessMatrix5] <;>
        norm_num
  have hEdge : ∀ i j : Fin 5, Γ.Adj i j → A i j ≠ 0 ∨ A j i ≠ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [Γ, witnessGraph5] at hij <;>
      simp [A, witnessMatrix5]
  have hform : IsPendantRankOneForm Aᵀ r := by
    refine ⟨2, by norm_num, 1, by norm_num, ?_, ?_, ?_, ?_⟩
    · ext i
      fin_cases i <;> simp [lastColVec_apply, A, witnessMatrix5]
    · simp [A, witnessMatrix5]
    · ext j
      fin_cases j <;>
        simp [lastRowVec_apply, leadingPrincipal_apply, r, A, witnessMatrix5] <;>
        norm_num
    · ext i
      fin_cases i <;>
        simp [leadingPrincipal_apply, r, A, witnessMatrix5]
  have htree : A.pinv.IsTreediagonal Γ :=
    dag1_mpr (by omega) hΓ hpend hr hSing hA hInt hUnit hEdge (Or.inr hform)
  exact ⟨Γ, instDecidableRelWitnessGraph5, r, A, hΓ, hpend, hr, hSing, hA, hInt, hUnit, hEdge,
    hform, htree⟩

end NonVacuityWitness

end Papers.arxiv_2609_25983
