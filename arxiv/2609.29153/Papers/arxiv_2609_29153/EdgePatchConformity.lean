module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Korotov, "On degeneration of
   tetrahedra under longest-edge n-section refinement", arXiv:2609.29153,
   https://arxiv.org/abs/2609.29153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29153.Refinement

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conformity Preservation Under Edge-Patch Longest-Edge n-Section

Proves that every refinement step of the conforming longest-edge `n`-section algorithm (`def:P`)
applies a genuine longest-edge `n`-section to each tetrahedron in the selected edge patch and
preserves tetrahedral partitioning, nestedness, and face-to-face conformity (`sec:conforming`)
under standard Lean axioms.

## Main declarations

- `conformingStep`, `conformingStep_def`, `isConformingLERefinementStep_iff`,
  `isConformingLERefinementStep_of_eq`, `mem_conformingStep_iff`,
  `mem_of_conformingStep_not_mem_edgePatch`, `mem_of_conformingStep_maxEdgeLength_lt`,
  `edgeNSection_subset_of_conformingStep`
- `isLongestEdge_of_mem_edgePatch`, `isLEChild_openSimplex_subset`
- `mem_or_isLEChild_of_conformingStep_patch`, `mem_or_isLEChild_of_conformingStep`,
  `exists_patch_mem_or_isLEChild_of_conformingStep`
- `isTetrahedralPartition_of_conformingStep`, `isTetrahedralPartition_conformingLESequence`,
  `isNestedPartitionSeq_of_conformingStep_seq`, `isNestedPartitionSeq_conformingLESequence`
- `isCommonFace_of_conformingStep`, `isConformingPartition_of_conformingStep`,
  `isConformingPartition_conformingLESequence`

## Source correspondence

- `LE-n-Section-Tets-ARXIV.tex` (`arXiv:2609.29153`):
  - Section 2.2, Definition 4: conforming LE `n`-section algorithm
  - Section 9 (, L638-643): shared-point edge-patch subdivision,
    longest-edge admissibility on incident elements, and face-to-face conformity preservation

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29153

open scoped EuclideanGeometry

/-! ### 1. Longest-Edge Property and Patch Step Membership API -/

/-- One patch refinement step replacing `edgePatch P s(u, v)` by its `edgeNSection` children. -/
@[expose] noncomputable def conformingStep (n : ℕ) (hn : 2 ≤ n) (P : Finset Tet)
    (u v : Vec3) : Finset Tet :=
  let := Classical.decEq Tet
  (P \ edgePatch P s(u, v)) ∪
    (edgePatch P s(u, v)).biUnion fun T ↦
      if h : s(u, v) ∈ tetEdges T then edgeNSection T n hn u v h else ∅

theorem conformingStep_def (n : ℕ) (hn : 2 ≤ n) (P : Finset Tet) (u v : Vec3) :
    conformingStep n hn P u v =
      let := Classical.decEq Tet
      (P \ edgePatch P s(u, v)) ∪
        (edgePatch P s(u, v)).biUnion fun T ↦
          if h : s(u, v) ∈ tetEdges T then edgeNSection T n hn u v h else ∅ := rfl

theorem isConformingLERefinementStep_iff {n : ℕ} {hn : 2 ≤ n} {P P' : Finset Tet} :
    IsConformingLERefinementStep n hn P P' ↔
      ∃ u v : Vec3, s(u, v) ∈ partitionEdges P ∧ edgeLength s(u, v) = meshSize P ∧
        P' = conformingStep n hn P u v := Iff.rfl

theorem isConformingLERefinementStep_of_eq {n : ℕ} {hn : 2 ≤ n} {P P' : Finset Tet}
    {u v : Vec3} (he : s(u, v) ∈ partitionEdges P) (hlen : edgeLength s(u, v) = meshSize P)
    (hP' : P' = conformingStep n hn P u v) :
    IsConformingLERefinementStep n hn P P' :=
  ⟨u, v, he, hlen, hP'⟩

theorem mem_conformingStep_iff {n : ℕ} {hn : 2 ≤ n} {P : Finset Tet} {u v : Vec3}
    {T' : Tet} :
    T' ∈ conformingStep n hn P u v ↔
      (T' ∈ P ∧ s(u, v) ∉ tetEdges T') ∨
        ∃ S ∈ edgePatch P s(u, v), ∃ h : s(u, v) ∈ tetEdges S,
          T' ∈ edgeNSection S n hn u v h := by
  classical
  simp only [conformingStep_def, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro (⟨hP, hnot⟩ | ⟨S, hS, hT'⟩)
    · exact Or.inl ⟨hP, fun he ↦ hnot (mem_edgePatch_iff.mpr ⟨hP, he⟩)⟩
    · have hSe : s(u, v) ∈ tetEdges S := (mem_edgePatch_iff.mp hS).2
      rw [dite_eq_left hSe] at hT'
      exact Or.inr ⟨S, hS, hSe, hT'⟩
  · rintro (⟨hP, hnot⟩ | ⟨S, hS, hSe, hT'⟩)
    · exact Or.inl ⟨hP, fun hp ↦ hnot (mem_edgePatch_iff.mp hp).2⟩
    · refine Or.inr ⟨S, hS, ?_⟩
      rw [dite_eq_left hSe]
      exact hT'

theorem mem_of_conformingStep_not_mem_edgePatch {n : ℕ} {hn : 2 ≤ n} {P P' : Finset Tet}
    {u v : Vec3}
    (hP' : let := Classical.decEq Tet
      P' = (P \ edgePatch P s(u, v)) ∪
        (edgePatch P s(u, v)).biUnion fun T ↦
          if h : s(u, v) ∈ tetEdges T then edgeNSection T n hn u v h else ∅)
    {T : Tet} (hT : T ∈ P) (hnot : s(u, v) ∉ tetEdges T) :
    T ∈ P' := by
  have hP'' : P' = conformingStep n hn P u v := hP'
  rw [hP'', mem_conformingStep_iff]
  exact Or.inl ⟨hT, hnot⟩

theorem mem_of_conformingStep_maxEdgeLength_lt {n : ℕ} {hn : 2 ≤ n} {P P' : Finset Tet}
    {u v : Vec3} (hlen : edgeLength s(u, v) = meshSize P)
    (hP' : P' = conformingStep n hn P u v)
    {T : Tet} (hT : T ∈ P) (hlt : T.maxEdgeLength < meshSize P) :
    T ∈ P' := by
  refine mem_of_conformingStep_not_mem_edgePatch hP' hT fun he ↦ ?_
  linarith [edgeLength_le_maxEdgeLength he]

theorem edgeNSection_subset_of_conformingStep {n : ℕ} {hn : 2 ≤ n} {P P' : Finset Tet}
    {u v : Vec3}
    (hP' : let := Classical.decEq Tet
      P' = (P \ edgePatch P s(u, v)) ∪
        (edgePatch P s(u, v)).biUnion fun T ↦
          if h : s(u, v) ∈ tetEdges T then edgeNSection T n hn u v h else ∅)
    {S : Tet} (hS : S ∈ edgePatch P s(u, v)) (h : s(u, v) ∈ tetEdges S) :
    (edgeNSection S n hn u v h : Set Tet) ⊆ (P' : Set Tet) := by
  intro T' hT'
  have hP'' : P' = conformingStep n hn P u v := hP'
  rw [Finset.mem_coe, hP'', mem_conformingStep_iff]
  exact Or.inr ⟨S, hS, h, hT'⟩

/-- A globally longest edge of `P` is a longest edge of every tetrahedron in its incident patch
(Section 9, L642). -/
theorem isLongestEdge_of_mem_edgePatch {P : Finset Tet} {e : Sym2 Vec3}
    (hlen : edgeLength e = meshSize P) {T : Tet} (hT : T ∈ edgePatch P e) :
    IsLongestEdge T e := by
  obtain ⟨hTP, heT⟩ := mem_edgePatch_iff.mp hT
  refine ⟨heT, le_antisymm (edgeLength_le_maxEdgeLength heT) ?_⟩
  rw [hlen]
  exact le_meshSize hTP

theorem isLEChild_openSimplex_subset {n : ℕ} {hn : 2 ≤ n} {T T' : Tet}
    (h : IsLEChild n hn T T') : T'.openSimplex ⊆ T.openSimplex := by
  rw [Affine.Simplex.openSimplex_def, Affine.Simplex.openSimplex_def]
  exact interior_mono (isLEChild_closedSimplex_subset h)

theorem mem_or_isLEChild_of_conformingStep_patch {n : ℕ} {hn : 2 ≤ n} {P P' : Finset Tet}
    {u v : Vec3} (hlen : edgeLength s(u, v) = meshSize P)
    (hP' : P' = conformingStep n hn P u v) {T' : Tet} (hT' : T' ∈ P') :
    (T' ∈ P ∧ T' ∉ edgePatch P s(u, v)) ∨
      ∃ S ∈ edgePatch P s(u, v), IsLEChild n hn S T' ∧ T'.closedSimplex ⊆ S.closedSimplex := by
  rw [hP', mem_conformingStep_iff] at hT'
  rcases hT' with ⟨hP, hnot⟩ | ⟨S, hS, hSe, hmem⟩
  · exact Or.inl ⟨hP, fun hp ↦ hnot (mem_edgePatch_iff.mp hp).2⟩
  · have hchild : IsLEChild n hn S T' :=
      ⟨u, v, hSe, isLongestEdge_of_mem_edgePatch hlen hS, hmem⟩
    exact Or.inr ⟨S, hS, hchild, isLEChild_closedSimplex_subset hchild⟩

theorem exists_patch_mem_or_isLEChild_of_conformingStep {n : ℕ} {hn : 2 ≤ n}
    {P P' : Finset Tet} (hstep : IsConformingLERefinementStep n hn P P') :
    ∃ u v : Vec3, s(u, v) ∈ partitionEdges P ∧ edgeLength s(u, v) = meshSize P ∧
      P' = conformingStep n hn P u v ∧
      ∀ T' ∈ P', (T' ∈ P ∧ T' ∉ edgePatch P s(u, v)) ∨
        ∃ S ∈ edgePatch P s(u, v), IsLEChild n hn S T' ∧ T'.closedSimplex ⊆ S.closedSimplex := by
  obtain ⟨u, v, he, hlen, hP'⟩ := isConformingLERefinementStep_iff.mp hstep
  exact ⟨u, v, he, hlen, hP', fun _ hT' ↦
    mem_or_isLEChild_of_conformingStep_patch hlen hP' hT'⟩

theorem mem_or_isLEChild_of_conformingStep {n : ℕ} {hn : 2 ≤ n} {P P' : Finset Tet}
    (hstep : IsConformingLERefinementStep n hn P P') {T' : Tet} (hT' : T' ∈ P') :
    T' ∈ P ∨ ∃ S ∈ P, IsLEChild n hn S T' ∧ T'.closedSimplex ⊆ S.closedSimplex := by
  obtain ⟨u, v, _, hlen, hP'⟩ := isConformingLERefinementStep_iff.mp hstep
  rcases mem_or_isLEChild_of_conformingStep_patch hlen hP' hT' with
    ⟨hP, _⟩ | ⟨S, hS, hchild, hsub⟩
  · exact Or.inl hP
  · exact Or.inr ⟨S, edgePatch_subset P s(u, v) hS, hchild, hsub⟩

/-! ### 2. Partition Invariance and Nestedness -/

theorem isTetrahedralPartition_of_conformingStep {n : ℕ} {hn : 2 ≤ n} {Ω : Set Vec3}
    {P P' : Finset Tet} (hpart : IsTetrahedralPartition Ω P)
    (hstep : IsConformingLERefinementStep n hn P P') :
    IsTetrahedralPartition Ω P' := by
  obtain ⟨u, v, _, hlen, hP'⟩ := isConformingLERefinementStep_iff.mp hstep
  constructor
  · intro T₁' h₁' T₂' h₂' hne
    rw [hP', mem_conformingStep_iff] at h₁' h₂'
    rcases h₁' with ⟨h₁P, h₁not⟩ | ⟨S₁, hS₁, hSe₁, h₁mem⟩ <;>
      rcases h₂' with ⟨h₂P, h₂not⟩ | ⟨S₂, hS₂, hSe₂, h₂mem⟩
    · exact hpart.1 T₁' h₁P T₂' h₂P hne
    · obtain ⟨r₂, rfl⟩ := mem_edgeNSection_iff.mp h₂mem
      have hneS : T₁' ≠ S₂ := fun heq ↦ h₁not (heq ▸ (mem_edgePatch_iff.mp hS₂).2)
      exact (hpart.1 T₁' h₁P S₂ (edgePatch_subset P s(u, v) hS₂) hneS).mono_right
        (edgeNSectionChild_openSimplex_subset S₂ hn u v hSe₂ r₂)
    · obtain ⟨r₁, rfl⟩ := mem_edgeNSection_iff.mp h₁mem
      have hneS : S₁ ≠ T₂' := fun heq ↦ h₂not (heq ▸ (mem_edgePatch_iff.mp hS₁).2)
      exact (hpart.1 S₁ (edgePatch_subset P s(u, v) hS₁) T₂' h₂P hneS).mono_left
        (edgeNSectionChild_openSimplex_subset S₁ hn u v hSe₁ r₁)
    · obtain ⟨r₁, rfl⟩ := mem_edgeNSection_iff.mp h₁mem
      obtain ⟨r₂, rfl⟩ := mem_edgeNSection_iff.mp h₂mem
      by_cases hSeq : S₁ = S₂
      · subst hSeq
        exact edgeNSectionChild_openSimplex_disjoint S₁ hn u v hSe₁ (by rintro rfl; exact hne rfl)
      · exact (hpart.1 S₁ (edgePatch_subset P s(u, v) hS₁)
          S₂ (edgePatch_subset P s(u, v) hS₂) hSeq).mono
          (edgeNSectionChild_openSimplex_subset S₁ hn u v hSe₁ r₁)
          (edgeNSectionChild_openSimplex_subset S₂ hn u v hSe₂ r₂)
  · rw [← hpart.2]
    refine Set.Subset.antisymm ?_ ?_
    · refine Set.iUnion₂_subset fun T' hT' ↦ ?_
      rcases mem_or_isLEChild_of_conformingStep_patch hlen hP' hT' with
        ⟨hP, _⟩ | ⟨S, hS, _, hsub⟩
      · exact Set.subset_iUnion₂_of_subset T' hP Set.Subset.rfl
      · exact Set.subset_iUnion₂_of_subset S (edgePatch_subset P s(u, v) hS) hsub
    · refine Set.iUnion₂_subset fun S hSP ↦ ?_
      by_cases hSe : s(u, v) ∈ tetEdges S
      · rw [← edgeNSection_iUnion_closedSimplex S hn u v hSe]
        refine Set.iUnion₂_subset fun T' hT' ↦ ?_
        have hmem : T' ∈ P' :=
          edgeNSection_subset_of_conformingStep hP' (mem_edgePatch_iff.mpr ⟨hSP, hSe⟩) hSe hT'
        exact Set.subset_iUnion₂_of_subset T' hmem Set.Subset.rfl
      · exact Set.subset_iUnion₂_of_subset S
          (mem_of_conformingStep_not_mem_edgePatch hP' hSP hSe) Set.Subset.rfl

theorem isTetrahedralPartition_conformingLESequence {n : ℕ} {hn : 2 ≤ n} {Ω : Set Vec3}
    {P : ℕ → Finset Tet} (hseq : IsConformingLESequence n hn Ω P) (m : ℕ) :
    IsTetrahedralPartition Ω (P m) := by
  induction m with
  | zero => exact hseq.1.1
  | succ m ih => exact isTetrahedralPartition_of_conformingStep ih (hseq.2 m)

theorem isNestedPartitionSeq_of_conformingStep_seq {n : ℕ} {hn : 2 ≤ n} {P : ℕ → Finset Tet}
    (hstep : ∀ m : ℕ, IsConformingLERefinementStep n hn (P m) (P (m + 1))) :
    IsNestedPartitionSeq P := by
  intro m T' hT'
  rcases mem_or_isLEChild_of_conformingStep (hstep m) hT' with hP | ⟨S, hS, _, hsub⟩
  · exact ⟨T', hP, Set.Subset.rfl⟩
  · exact ⟨S, hS, hsub⟩

theorem isNestedPartitionSeq_conformingLESequence {n : ℕ} {hn : 2 ≤ n} {Ω : Set Vec3}
    {P : ℕ → Finset Tet} (hseq : IsConformingLESequence n hn Ω P) :
    IsNestedPartitionSeq P :=
  isNestedPartitionSeq_of_conformingStep_seq hseq.2

/-! ### 3. Barycentric Face Coordinates and Edge-Patch Conformity -/

private lemma edge_vertices_of_mem_tetEdges {S : Tet} {u v : Vec3}
    (huv : s(u, v) ∈ tetEdges S) :
    ∃ a b : Fin 4, a ≠ b ∧ S.points a = u ∧ S.points b = v := by
  obtain ⟨i, j, hij, heq⟩ := mem_tetEdges_iff.mp huv
  rcases Sym2.eq_iff.mp heq.symm with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact ⟨i, j, hij, hi, hj⟩
  · exact ⟨j, i, hij.symm, hj, hi⟩

private lemma tet_edge_frame_vertices (S : Tet) {u v : Vec3} (huv : s(u, v) ∈ tetEdges S) :
    ∃ a b i j : Fin 4, S.points a = u ∧ S.points b = v ∧
      S.points i = otherVertex0 S huv ∧ S.points j = otherVertex1 S huv ∧
      u ≠ v ∧ otherVertex0 S huv ≠ u ∧ otherVertex0 S huv ≠ v ∧
      otherVertex1 S huv ≠ u ∧ otherVertex1 S huv ≠ v ∧
      otherVertex0 S huv ≠ otherVertex1 S huv := by
  obtain ⟨a, b, hab, ha, hb⟩ := edge_vertices_of_mem_tetEdges huv
  have hcard : (Finset.univ \ ({a, b} : Finset (Fin 4))).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hab]
  obtain ⟨x, y, hxy, hset⟩ := Finset.card_eq_two.mp hcard
  have hx_mem : x ∈ Finset.univ \ ({a, b} : Finset (Fin 4)) := by rw [hset]; simp
  have hy_mem : y ∈ Finset.univ \ ({a, b} : Finset (Fin 4)) := by rw [hset]; simp
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and,
    not_or] at hx_mem hy_mem
  have hnot : ∀ {k : Fin 4}, k ≠ a → k ≠ b → S.points k ≠ u ∧ S.points k ≠ v :=
    fun hka hkb ↦ ⟨fun h ↦ hka (S.independent.injective (h.trans ha.symm)),
      fun h ↦ hkb (S.independent.injective (h.trans hb.symm))⟩
  obtain ⟨i, j, hlt, hi_eq, hj_eq⟩ : ∃ i j : Fin 4, i < j ∧
      S.points i = otherVertex0 S huv ∧ S.points j = otherVertex1 S huv := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have h0 := otherVertices_eq_of_lt huv hlt (hnot hx_mem.1 hx_mem.2).1
        (hnot hx_mem.1 hx_mem.2).2 (hnot hy_mem.1 hy_mem.2).1 (hnot hy_mem.1 hy_mem.2).2
      exact ⟨x, y, hlt, h0.1.symm, h0.2.symm⟩
    · have h0 := otherVertices_eq_of_lt huv hgt (hnot hy_mem.1 hy_mem.2).1
        (hnot hy_mem.1 hy_mem.2).2 (hnot hx_mem.1 hx_mem.2).1 (hnot hx_mem.1 hx_mem.2).2
      exact ⟨y, x, hgt, h0.1.symm, h0.2.symm⟩
  exact ⟨a, b, i, j, ha, hb, hi_eq, hj_eq,
    fun h ↦ hab (S.independent.injective (ha.trans (h.trans hb.symm))),
    otherVertex0_ne_u S huv, otherVertex0_ne_v S huv,
    otherVertex1_ne_u S huv, otherVertex1_ne_v S huv, otherVertex0_ne_otherVertex1 S huv⟩

private lemma mem_range_points_of_edge_iff {S : Tet} {u v : Vec3}
    (huv : s(u, v) ∈ tetEdges S) {x : Vec3} :
    x ∈ Set.range S.points ↔
      x = u ∨ x = v ∨ x = otherVertex0 S huv ∨ x = otherVertex1 S huv := by
  classical
  obtain ⟨a, b, i, j, ha, hb, hi, hj, huv_ne, hCu, hCv, hDu, hDv, hCD⟩ :=
    tet_edge_frame_vertices S huv
  let verts : Finset Vec3 := {u, v, otherVertex0 S huv, otherVertex1 S huv}
  have hsub : verts ⊆ Finset.univ.image S.points := fun y hy ↦ by
    simp only [verts, Finset.mem_insert, Finset.mem_singleton] at hy
    rw [Finset.mem_image]
    rcases hy with rfl | rfl | rfl | rfl <;> [exact ⟨a, Finset.mem_univ a, ha⟩;
      exact ⟨b, Finset.mem_univ b, hb⟩; exact ⟨i, Finset.mem_univ i, hi⟩;
      exact ⟨j, Finset.mem_univ j, hj⟩]
  have hcard4 : verts.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [huv_ne, hCu.symm, hDu.symm]),
      Finset.card_insert_of_notMem (by simp [hCv.symm, hDv.symm]),
      Finset.card_insert_of_notMem (by simp [hCD]), Finset.card_singleton]
  have heq_set : verts = Finset.univ.image S.points :=
    Finset.eq_of_subset_of_card_le hsub
      ((Finset.card_image_le.trans (by simp)).trans_eq hcard4.symm)
  rw [show x ∈ Set.range S.points ↔ x ∈ verts by rw [heq_set]; simp]
  simp [verts]

private lemma affineIndependent_edge_frame {S : Tet} {u v : Vec3}
    (huv : s(u, v) ∈ tetEdges S) :
    AffineIndependent ℝ ![u, v, otherVertex0 S huv, otherVertex1 S huv] := by
  obtain ⟨a, b, i, j, ha, hb, hi, hj, huv_ne, hCu, hCv, hDu, hDv, hCD⟩ :=
    tet_edge_frame_vertices S huv
  let f : Fin 4 → Vec3 := ![u, v, otherVertex0 S huv, otherVertex1 S huv]
  let g : Fin 4 → Fin 4 := ![a, b, i, j]
  have hcomp : S.points ∘ g = f := by
    ext k; fin_cases k <;> simp [g, f, ha, hb, hi, hj]
  have hf_inj : Function.Injective f := fun k₁ k₂ hij ↦ by
    fin_cases k₁ <;> fin_cases k₂ <;> dsimp [f] at hij <;>
      first | rfl | exact absurd hij huv_ne | exact absurd hij huv_ne.symm |
        exact absurd hij hCu.symm | exact absurd hij hCu |
        exact absurd hij hCv.symm | exact absurd hij hCv |
        exact absurd hij hDu.symm | exact absurd hij hDu |
        exact absurd hij hDv.symm | exact absurd hij hDv |
        exact absurd hij hCD | exact absurd hij hCD.symm
  have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ by
    have h' : (S.points ∘ g) k₁ = (S.points ∘ g) k₂ := by simp [h]
    rw [hcomp] at h'
    exact hf_inj h'
  have hfeq : ![u, v, otherVertex0 S huv, otherVertex1 S huv] = S.points ∘ g := hcomp.symm
  rw [hfeq]
  exact S.independent.comp_embedding ⟨g, hg_inj⟩

private lemma tet_edge_coords_unique {S : Tet} {u v : Vec3} (huv : s(u, v) ∈ tetEdges S)
    {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ}
    (ha : a₀ + a₁ + a₂ + a₃ = 1) (hb : b₀ + b₁ + b₂ + b₃ = 1)
    (heq : a₀ • u + a₁ • v + a₂ • otherVertex0 S huv + a₃ • otherVertex1 S huv =
      b₀ • u + b₁ • v + b₂ • otherVertex0 S huv + b₃ • otherVertex1 S huv) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  let f : Fin 4 → Vec3 := ![u, v, otherVertex0 S huv, otherVertex1 S huv]
  let α : Fin 4 → ℝ := ![a₀, a₁, a₂, a₃]
  let β : Fin 4 → ℝ := ![b₀, b₁, b₂, b₃]
  have hsumα : ∑ i, α i = 1 := by simpa [α, Fin.sum_univ_four] using ha
  have hsumβ : ∑ i, β i = 1 := by simpa [β, Fin.sum_univ_four] using hb
  have hcomb : Finset.univ.affineCombination ℝ f α = Finset.univ.affineCombination ℝ f β := by
    rw [Finset.affineCombination_eq_linear_combination Finset.univ f α hsumα,
      Finset.affineCombination_eq_linear_combination Finset.univ f β hsumβ]
    simpa [α, β, f, Fin.sum_univ_four, add_assoc] using heq
  have hfun :=
    (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ f).mp
      (affineIndependent_edge_frame huv) α β hsumα hsumβ hcomb
  exact ⟨congrFun hfun 0, congrFun hfun 1, congrFun hfun 2, congrFun hfun 3⟩

private lemma sum_fin_smul_mem_convexHull {m : ℕ} {s : Set Vec3} (w : Fin m → ℝ)
    (p : Fin m → Vec3) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hmem : ∀ i, w i = 0 ∨ p i ∈ s) :
    (∑ i, w i • p i) ∈ convexHull ℝ s := by
  classical
  let K : Finset (Fin m) := Finset.univ.filter fun i ↦ w i ≠ 0
  have hK_sum : ∑ i ∈ K, w i = 1 := by rw [← hsum]; exact Finset.sum_filter_ne_zero Finset.univ
  have hK_vec : ∑ i ∈ K, w i • p i = ∑ i, w i • p i := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i ↦ w i ≠ 0) (fun i ↦ w i • p i)
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬w i ≠ 0), w i • p i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hwi : w i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
      rw [hwi, zero_smul]
    rw [← hsplit, hzero, add_zero]
  have hcm : K.centerMass w p ∈ convexHull ℝ s :=
    Finset.centerMass_mem_convexHull K (fun i _ ↦ hw i) (hK_sum.symm ▸ zero_lt_one)
      fun i hi ↦ (hmem i).resolve_left (Finset.mem_filter.mp hi).2
  rw [Finset.centerMass_eq_of_sum_1 K p hK_sum, hK_vec] at hcm
  exact hcm

private lemma mem_convexHull_iff_tet_edge_coords (S : Tet) {u v : Vec3}
    (huv : s(u, v) ∈ tetEdges S) {V : Finset Vec3}
    (hV : (V : Set Vec3) ⊆ Set.range S.points) {x : Vec3} :
    x ∈ convexHull ℝ (V : Set Vec3) ↔
      ∃ a₀ a₁ a₂ a₃ : ℝ,
        0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ a₀ + a₁ + a₂ + a₃ = 1 ∧
        (u ∉ V → a₀ = 0) ∧ (v ∉ V → a₁ = 0) ∧
        (otherVertex0 S huv ∉ V → a₂ = 0) ∧ (otherVertex1 S huv ∉ V → a₃ = 0) ∧
        a₀ • u + a₁ • v + a₂ • otherVertex0 S huv + a₃ • otherVertex1 S huv = x := by
  obtain ⟨_, _, _, _, _, _, _, _, huv_ne, hCu, hCv, hDu, hDv, hCD⟩ :=
    tet_edge_frame_vertices S huv
  set C := otherVertex0 S huv
  set D := otherVertex1 S huv
  constructor
  · intro hx
    obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hx
    let a₀ : ℝ := if u ∈ V then w u else 0
    let a₁ : ℝ := if v ∈ V then w v else 0
    let a₂ : ℝ := if C ∈ V then w C else 0
    let a₃ : ℝ := if D ∈ V then w D else 0
    let U : Finset Vec3 := {u, v, C, D}
    let w' : Vec3 → ℝ := fun y ↦ if y ∈ V then w y else 0
    have hVU : V ⊆ U := fun y hy ↦ by
      simpa [U, C, D, or_assoc] using (mem_range_points_of_edge_iff huv).mp (hV hy)
    have h1 : u ∉ ({v, C, D} : Finset Vec3) := by simp [huv_ne, hCu.symm, hDu.symm]
    have h2 : v ∉ ({C, D} : Finset Vec3) := by simp [hCv.symm, hDv.symm]
    have h3 : C ∉ ({D} : Finset Vec3) := Finset.notMem_singleton.mpr hCD
    have hsum_eq : a₀ + a₁ + a₂ + a₃ = 1 := by
      have hs1 : ∑ y ∈ U, w' y = ∑ y ∈ V, w' y :=
        (Finset.sum_subset hVU fun y _ hy ↦ by simp [w', hy]).symm
      have hs2 : ∑ y ∈ V, w' y = ∑ y ∈ V, w y := Finset.sum_congr rfl fun y hy ↦ by simp [w', hy]
      have hs3 : ∑ y ∈ U, w' y = a₀ + a₁ + a₂ + a₃ := by
        simp only [U, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
          Finset.sum_singleton]; dsimp only [a₀, a₁, a₂, a₃, w']; ring
      linarith
    have hvec_eq : a₀ • u + a₁ • v + a₂ • C + a₃ • D = x := by
      have hv1 : ∑ y ∈ U, w' y • y = ∑ y ∈ V, w' y • y :=
        (Finset.sum_subset hVU fun y _ hy ↦ by simp [w', hy]).symm
      have hv2 : ∑ y ∈ V, w' y • y = ∑ y ∈ V, w y • y :=
        Finset.sum_congr rfl fun y hy ↦ by simp [w', hy]
      have hv3 : ∑ y ∈ U, w' y • y = a₀ • u + a₁ • v + a₂ • C + a₃ • D := by
        simp only [U, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
          Finset.sum_singleton]; dsimp only [a₀, a₁, a₂, a₃, w']; abel
      rw [← hwx, ← hv2, ← hv1, hv3]
    have hw' (y : Vec3) : 0 ≤ w' y := by
      dsimp [w']; split_ifs with h <;> [exact hw0 y h; exact le_rfl]
    refine ⟨a₀, a₁, a₂, a₃, hw' u, hw' v, hw' C, hw' D, hsum_eq,
      fun h ↦ by simp only [a₀, h, ↓reduceIte], fun h ↦ by simp only [a₁, h, ↓reduceIte],
      fun h ↦ by simp only [a₂, h, ↓reduceIte], fun h ↦ by simp only [a₃, h, ↓reduceIte], hvec_eq⟩
  · rintro ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hsum, h0, h1, h2, h3, hx_eq⟩
    let w : Fin 4 → ℝ := ![a₀, a₁, a₂, a₃]
    let p : Fin 4 → Vec3 := ![u, v, C, D]
    have hsum' : ∑ i, w i = 1 := by simpa [w, Fin.sum_univ_four, add_assoc] using hsum
    have hvec' : ∑ i, w i • p i = x := by simpa [w, p, Fin.sum_univ_four, add_assoc] using hx_eq
    rw [← hvec']
    refine sum_fin_smul_mem_convexHull w p (fun i ↦ by fin_cases i <;> assumption) hsum' ?_
    intro i; fin_cases i
    · by_cases h : u ∈ V <;> [exact Or.inr h; exact Or.inl (h0 h)]
    · by_cases h : v ∈ V <;> [exact Or.inr h; exact Or.inl (h1 h)]
    · by_cases h : C ∈ V <;> [exact Or.inr h; exact Or.inl (h2 h)]
    · by_cases h : D ∈ V <;> [exact Or.inr h; exact Or.inl (h3 h)]

private lemma isCommonFace_of_inter_hull {T₁ T₂ : Tet} {V : Finset Vec3}
    (hcard : V.card ≤ 3) (h1 : (V : Set Vec3) ⊆ Set.range T₁.points)
    (h2 : (V : Set Vec3) ⊆ Set.range T₂.points)
    (hinter : T₁.closedSimplex ∩ T₂.closedSimplex = convexHull ℝ (V : Set Vec3)) :
    IsCommonFace T₁ T₂ := by
  by_cases hne : V.Nonempty
  · exact Or.inr ⟨V, hne, hcard, h1, h2, hinter⟩
  · left
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.coe_empty, convexHull_empty] at hinter
    exact hinter

private lemma isCommonFace_not_mem_edgePatch_child {n : ℕ} (hn : 2 ≤ n)
    {T₁ S : Tet} {u v : Vec3} (hnot : s(u, v) ∉ tetEdges T₁)
    (hS : s(u, v) ∈ tetEdges S) (hface : IsCommonFace T₁ S) (r : Fin n) :
    IsCommonFace T₁ (edgeNSectionChild S n hn u v hS r) := by
  let T₂' := edgeNSectionChild S n hn u v hS r
  have hsub2 : T₂'.closedSimplex ⊆ S.closedSimplex :=
    edgeNSectionChild_closedSimplex_subset S hn u v hS r
  rcases hface with hemp | ⟨V, hne, hcard, hV1, hVS, hinter⟩
  · left
    exact Set.eq_empty_of_subset_empty fun x ⟨hx1, hx2⟩ ↦ hemp ▸ Set.mem_inter hx1 (hsub2 hx2)
  · obtain ⟨_, _, _, _, _, _, _, _, huv_ne, _⟩ := tet_edge_frame_vertices S hS
    have hnot_both : ¬ (u ∈ V ∧ v ∈ V) := by
      rintro ⟨hu, hv⟩
      obtain ⟨i, hi⟩ := hV1 hu
      obtain ⟨j, hj⟩ := hV1 hv
      have hij : i ≠ j := fun h ↦ huv_ne (by rw [← hi, ← hj, h])
      exact hnot (hi ▸ hj ▸ mem_tetEdges_of_ne hij)
    have hC2 : otherVertex0 S hS ∈ Set.range T₂'.points := ⟨2, by simp [T₂']⟩
    have hD2 : otherVertex1 S hS ∈ Set.range T₂'.points := ⟨3, by simp [T₂']⟩
    have hsub_preserve : (V : Set Vec3) ⊆ Set.range T₂'.points → IsCommonFace T₁ T₂' := fun hV2 ↦
      Or.inr ⟨V, hne, hcard, hV1, hV2, Set.Subset.antisymm
        (fun x ⟨hx1, hx2⟩ ↦ hinter ▸ ⟨hx1, hsub2 hx2⟩)
        (Set.subset_inter (hinter ▸ Set.inter_subset_left)
          (Affine.Simplex.closedSimplex_def T₂' ▸ convexHull_mono hV2))⟩
    have hcoords : ∀ x ∈ T₁.closedSimplex ∩ T₂'.closedSimplex,
        ∃ a₀ a₁ a₂ a₃ : ℝ, 0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ a₀ + a₁ + a₂ + a₃ = 1 ∧
          (u ∉ V → a₀ = 0) ∧ (v ∉ V → a₁ = 0) ∧
          (otherVertex0 S hS ∉ V → a₂ = 0) ∧ (otherVertex1 S hS ∉ V → a₃ = 0) ∧
          ((r.val : ℝ) / n) * (a₀ + a₁) ≤ a₁ ∧
          a₁ ≤ (((r.val : ℝ) + 1) / n) * (a₀ + a₁) ∧
          a₀ • u + a₁ • v + a₂ • otherVertex0 S hS + a₃ • otherVertex1 S hS = x := by
      intro x ⟨hx1, hx2⟩
      have hxV : x ∈ convexHull ℝ (V : Set Vec3) := by rw [← hinter]; exact ⟨hx1, hsub2 hx2⟩
      obtain ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hsum, ha00, ha10, ha20, ha30, hx_eq⟩ :=
        (mem_convexHull_iff_tet_edge_coords S hS hVS).mp hxV
      obtain ⟨b₀, b₁, b₂, b₃, _, _, _, _, hsum_b, hlo, hhi, hx_eq_b⟩ :=
        (mem_closedSimplex_edgeNSectionChild_iff S hn u v hS r).mp hx2
      obtain ⟨rfl, rfl, rfl, rfl⟩ :=
        tet_edge_coords_unique hS hsum hsum_b (hx_eq.trans hx_eq_b.symm)
      exact ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hsum, ha00, ha10, ha20, ha30, hlo, hhi, hx_eq⟩
    have h_erase : ∀ w : Vec3,
        (∀ y ∈ V.erase w, y = otherVertex0 S hS ∨ y = otherVertex1 S hS) →
        (∀ x ∈ T₁.closedSimplex ∩ T₂'.closedSimplex,
          x ∈ convexHull ℝ ((V.erase w : Finset Vec3) : Set Vec3)) →
        IsCommonFace T₁ T₂' := by
      intro w hCD hsub_hull
      let V' : Finset Vec3 := V.erase w
      have hV'1 : (V' : Set Vec3) ⊆ Set.range T₁.points :=
        (Finset.coe_subset.mpr (Finset.erase_subset w V)).trans hV1
      have hV'2 : (V' : Set Vec3) ⊆ Set.range T₂'.points := fun y hy ↦ by
        rcases hCD y hy with rfl | rfl <;> [exact hC2; exact hD2]
      exact isCommonFace_of_inter_hull (Finset.card_erase_le.trans hcard) hV'1 hV'2
        (Set.Subset.antisymm hsub_hull (Set.subset_inter
          ((convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset w V))).trans
            (hinter ▸ Set.inter_subset_left))
          (Affine.Simplex.closedSimplex_def T₂' ▸ convexHull_mono hV'2)))
    have hn_pos : (0 : ℝ) < n := by positivity
    by_cases hu : u ∈ V
    · have hv : v ∉ V := fun hv ↦ hnot_both ⟨hu, hv⟩
      by_cases hr0 : r.val = 0
      · refine hsub_preserve fun y hy ↦ ?_
        rcases (mem_range_points_of_edge_iff hS).mp (hVS hy) with rfl | rfl | rfl | rfl <;>
          [exact ⟨0, by simp [T₂', hr0]⟩; exact absurd hy hv; exact hC2; exact hD2]
      · refine h_erase u (fun y hy ↦ ?_) (fun x hx ↦ ?_)
        · have hy' := Finset.mem_erase.mp hy
          rcases (mem_range_points_of_edge_iff hS).mp (hVS hy'.2) with rfl | rfl | rfl | rfl <;>
            [exact absurd rfl hy'.1; exact absurd hy'.2 hv; exact Or.inl rfl; exact Or.inr rfl]
        · obtain ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hsum, _, ha10, ha20, ha30, hlo, _, hx_eq⟩ :=
            hcoords x hx
          have ha₁0 : a₁ = 0 := ha10 hv
          have hr_pos : (0 : ℝ) < r.val := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
          have ha₀0 : a₀ = 0 := by rw [ha₁0, add_zero] at hlo; nlinarith [div_pos hr_pos hn_pos]
          refine (mem_convexHull_iff_tet_edge_coords S hS
            ((Finset.coe_subset.mpr (Finset.erase_subset u V)).trans hVS)).mpr
            ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hsum, fun _ ↦ ha₀0, fun _ ↦ ha₁0,
              fun hC ↦ ha20 fun hCV ↦ hC (Finset.mem_erase.mpr ⟨otherVertex0_ne_u S hS, hCV⟩),
              fun hD ↦ ha30 fun hDV ↦ hD (Finset.mem_erase.mpr ⟨otherVertex1_ne_u S hS, hDV⟩),
              hx_eq⟩
    · by_cases hv : v ∈ V
      · by_cases hrn : r.val + 1 = n
        · refine hsub_preserve fun y hy ↦ ?_
          rcases (mem_range_points_of_edge_iff hS).mp (hVS hy) with rfl | rfl | rfl | rfl <;>
            [exact absurd hy hu; exact ⟨1, by simp [T₂', hrn, show n ≠ 0 by omega]⟩;
             exact hC2; exact hD2]
        · refine h_erase v (fun y hy ↦ ?_) (fun x hx ↦ ?_)
          · have hy' := Finset.mem_erase.mp hy
            rcases (mem_range_points_of_edge_iff hS).mp (hVS hy'.2) with rfl | rfl | rfl | rfl <;>
              [exact absurd hy'.2 hu; exact absurd rfl hy'.1; exact Or.inl rfl; exact Or.inr rfl]
          · obtain ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hsum, ha00, _, ha20, ha30,
              _, hhi, hx_eq⟩ := hcoords x hx
            have ha₀0 : a₀ = 0 := ha00 hu
            have hfrac_lt : ((r.val : ℝ) + 1) / n < 1 := by
              rw [div_lt_one hn_pos]; exact_mod_cast lt_of_le_of_ne r.isLt hrn
            have ha₁0 : a₁ = 0 := by rw [ha₀0, zero_add] at hhi; nlinarith
            refine (mem_convexHull_iff_tet_edge_coords S hS
              ((Finset.coe_subset.mpr (Finset.erase_subset v V)).trans hVS)).mpr
              ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hsum, fun _ ↦ ha₀0, fun _ ↦ ha₁0,
                fun hC ↦ ha20 fun hCV ↦ hC (Finset.mem_erase.mpr ⟨otherVertex0_ne_v S hS, hCV⟩),
                fun hD ↦ ha30 fun hDV ↦ hD (Finset.mem_erase.mpr ⟨otherVertex1_ne_v S hS, hDV⟩),
                hx_eq⟩
      · refine hsub_preserve fun y hy ↦ ?_
        rcases (mem_range_points_of_edge_iff hS).mp (hVS hy) with rfl | rfl | rfl | rfl <;>
          [exact absurd hy hu; exact absurd hy hv; exact hC2; exact hD2]

private lemma transfer_otherVertices_weights {C₁ D₁ C₂ D₂ : Vec3} {W : Finset Vec3}
    (hCD₁ : C₁ ≠ D₁) (hW₂ : ∀ y ∈ W, y = C₂ ∨ y = D₂)
    {a₂ a₃ : ℝ} (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (hC0 : C₁ ∉ W → a₂ = 0) (hD0 : D₁ ∉ W → a₃ = 0) :
    ∃ b₂ b₃ : ℝ, 0 ≤ b₂ ∧ 0 ≤ b₃ ∧ b₂ + b₃ = a₂ + a₃ ∧
      b₂ • C₂ + b₃ • D₂ = a₂ • C₁ + a₃ • D₁ := by
  by_cases hC₁ : C₁ ∈ W <;> by_cases hD₁ : D₁ ∈ W
  · rcases hW₂ C₁ hC₁ with rfl | rfl <;> rcases hW₂ D₁ hD₁ with hCD | hCD
    · exact absurd hCD.symm hCD₁
    · exact ⟨a₂, a₃, ha₂, ha₃, rfl, by rw [hCD]⟩
    · exact ⟨a₃, a₂, ha₃, ha₂, add_comm a₃ a₂, by rw [hCD, add_comm]⟩
    · exact absurd hCD.symm hCD₁
  · have ha₃0 : a₃ = 0 := hD0 hD₁
    rcases hW₂ C₁ hC₁ with rfl | rfl <;>
      [exact ⟨a₂, 0, ha₂, le_rfl, by simp [ha₃0], by simp [ha₃0]⟩;
       exact ⟨0, a₂, le_rfl, ha₂, by simp [ha₃0], by simp [ha₃0]⟩]
  · have ha₂0 : a₂ = 0 := hC0 hC₁
    rcases hW₂ D₁ hD₁ with rfl | rfl <;>
      [exact ⟨a₃, 0, ha₃, le_rfl, by simp [ha₂0], by simp [ha₂0]⟩;
       exact ⟨0, a₃, le_rfl, ha₃, by simp [ha₂0], by simp [ha₂0]⟩]
  · exact ⟨0, 0, le_rfl, le_rfl, by simp [hC0 hC₁, hD0 hD₁], by simp [hC0 hC₁, hD0 hD₁]⟩

private lemma isCommonFace_child_child_of_le {n : ℕ} (hn : 2 ≤ n)
    {S₁ S₂ : Tet} {u v : Vec3} (hS₁ : s(u, v) ∈ tetEdges S₁) (hS₂ : s(u, v) ∈ tetEdges S₂)
    {r₁ r₂ : Fin n} (hle : r₁.val ≤ r₂.val) {W : Finset Vec3}
    (hW₁ : ∀ y ∈ W, y = otherVertex0 S₁ hS₁ ∨ y = otherVertex1 S₁ hS₁)
    (hW₂ : ∀ y ∈ W, y = otherVertex0 S₂ hS₂ ∨ y = otherVertex1 S₂ hS₂)
    (hW_card : W.card ≤ 2) (hcase : W.card ≤ 1 ∨ r₁ ≠ r₂)
    (hinter : S₁.closedSimplex ∩ S₂.closedSimplex =
      convexHull ℝ ((insert u (insert v W) : Finset Vec3) : Set Vec3)) :
    IsCommonFace (edgeNSectionChild S₁ n hn u v hS₁ r₁)
      (edgeNSectionChild S₂ n hn u v hS₂ r₂) := by
  let T₁' := edgeNSectionChild S₁ n hn u v hS₁ r₁
  let T₂' := edgeNSectionChild S₂ n hn u v hS₂ r₂
  let C₁ := otherVertex0 S₁ hS₁; let D₁ := otherVertex1 S₁ hS₁
  let C₂ := otherVertex0 S₂ hS₂; let D₂ := otherVertex1 S₂ hS₂
  let V : Finset Vec3 := insert u (insert v W)
  have hVS₁ : (V : Set Vec3) ⊆ Set.range S₁.points := fun y hy ↦ by
    rw [mem_range_points_of_edge_iff hS₁]
    rcases (by simpa [V] using hy : y = u ∨ y = v ∨ y ∈ W) with rfl | rfl | hyW
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rcases hW₁ y hyW with rfl | rfl <;>
        [exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))]
  have hW_T₁' : (W : Set Vec3) ⊆ Set.range T₁'.points := fun y hy ↦ by
    rcases hW₁ y hy with rfl | rfl <;> [exact ⟨2, by simp [T₁']⟩; exact ⟨3, by simp [T₁']⟩]
  have hW_T₂' : (W : Set Vec3) ⊆ Set.range T₂'.points := fun y hy ↦ by
    rcases hW₂ y hy with rfl | rfl <;> [exact ⟨2, by simp [T₂']⟩; exact ⟨3, by simp [T₂']⟩]
  have hsub1 : T₁'.closedSimplex ⊆ S₁.closedSimplex :=
    edgeNSectionChild_closedSimplex_subset S₁ hn u v hS₁ r₁
  have hsub2 : T₂'.closedSimplex ⊆ S₂.closedSimplex :=
    edgeNSectionChild_closedSimplex_subset S₂ hn u v hS₂ r₂
  have hC₁_mem : C₁ ∉ W → C₁ ∉ V := fun hnot hmem ↦ by
    simp [C₁, V, otherVertex0_ne_u S₁ hS₁, otherVertex0_ne_v S₁ hS₁, hnot] at hmem
  have hD₁_mem : D₁ ∉ W → D₁ ∉ V := fun hnot hmem ↦ by
    simp [D₁, V, otherVertex1_ne_u S₁ hS₁, otherVertex1_ne_v S₁ hS₁, hnot] at hmem
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  by_cases hreq : r₁ = r₂
  · subst hreq
    have hW1 : W.card ≤ 1 := hcase.resolve_right (fun h ↦ h rfl)
    let P₀ := subdivPoint u v n r₁.val
    let P₁ := subdivPoint u v n (r₁.val + 1)
    let V' : Finset Vec3 := insert P₀ (insert P₁ W)
    have hV'_card1 : (insert P₁ W).card ≤ 2 := (Finset.card_insert_le _ _).trans (by omega)
    have hV'_card : V'.card ≤ 3 := (Finset.card_insert_le _ _).trans (by omega)
    have hV'1 : (V' : Set Vec3) ⊆ Set.range T₁'.points := fun y hy ↦ by
      rcases (by simpa [V'] using hy : y = P₀ ∨ y = P₁ ∨ y ∈ W) with rfl | rfl | hyW <;>
        [exact ⟨0, by simp [T₁', P₀]⟩; exact ⟨1, by simp [T₁', P₁]⟩; exact hW_T₁' hyW]
    have hV'2 : (V' : Set Vec3) ⊆ Set.range T₂'.points := fun y hy ↦ by
      rcases (by simpa [V'] using hy : y = P₀ ∨ y = P₁ ∨ y ∈ W) with rfl | rfl | hyW <;>
        [exact ⟨0, by simp [T₂', P₀]⟩; exact ⟨1, by simp [T₂', P₁]⟩; exact hW_T₂' hyW]
    refine Or.inr ⟨V', ⟨P₀, Finset.mem_insert_self _ _⟩, hV'_card, hV'1, hV'2,
        Set.Subset.antisymm ?_ ?_⟩
    · intro x ⟨hx1, hx2⟩
      have hxV : x ∈ convexHull ℝ (V : Set Vec3) := by rw [← hinter]; exact ⟨hsub1 hx1, hsub2 hx2⟩
      obtain ⟨a₀, a₁, a₂, a₃, _, _, ha₂, ha₃, hsum, _, _, ha20, ha30, hx_eq⟩ :=
        (mem_convexHull_iff_tet_edge_coords S₁ hS₁ hVS₁).mp hxV
      obtain ⟨b₀, b₁, b₂, b₃, _, _, _, _, hsum_b, hlo, hhi, hx_eq_b⟩ :=
        (mem_closedSimplex_edgeNSectionChild_iff S₁ hn u v hS₁ r₁).mp hx1
      obtain ⟨rfl, rfl, rfl, rfl⟩ :=
        tet_edge_coords_unique hS₁ hsum hsum_b (hx_eq.trans hx_eq_b.symm)
      let w₀ := (n : ℝ) * (((r₁.val : ℝ) + 1) / n * (a₀ + a₁) - a₁)
      let w₁ := (n : ℝ) * (a₁ - (r₁.val : ℝ) / n * (a₀ + a₁))
      have hw₀ : 0 ≤ w₀ := mul_nonneg hn_pos.le (sub_nonneg.mpr hhi)
      have hw₁ : 0 ≤ w₁ := mul_nonneg hn_pos.le (sub_nonneg.mpr hlo)
      have hw01 : w₀ + w₁ = a₀ + a₁ := by dsimp [w₀, w₁]; field_simp [hn0]; ring
      have hw_v : w₀ * ((r₁.val : ℝ) / n) + w₁ * (((r₁.val : ℝ) + 1) / n) = a₁ := by
        dsimp [w₀, w₁]; field_simp [hn0]; ring
      have hw_u : w₀ * (1 - (r₁.val : ℝ) / n) + w₁ * (1 - ((r₁.val : ℝ) + 1) / n) = a₀ := by
        linarith
      have hcomb_eq : w₀ • P₀ + w₁ • P₁ + a₂ • C₁ + a₃ • D₁ = x := by
        rw [← hx_eq]; simp only [P₀, P₁, subdivPoint_eq_add]; push_cast
        calc w₀ • ((1 - (r₁.val : ℝ) / n) • u + ((r₁.val : ℝ) / n) • v) +
              w₁ • ((1 - ((r₁.val : ℝ) + 1) / n) • u + (((r₁.val : ℝ) + 1) / n) • v) +
              a₂ • C₁ + a₃ • D₁
            = (w₀ * (1 - (r₁.val : ℝ) / n) + w₁ * (1 - ((r₁.val : ℝ) + 1) / n)) • u +
                (w₀ * ((r₁.val : ℝ) / n) + w₁ * (((r₁.val : ℝ) + 1) / n)) • v +
                a₂ • C₁ + a₃ • D₁ := by module
          _ = a₀ • u + a₁ • v + a₂ • C₁ + a₃ • D₁ := by rw [hw_u, hw_v]
      let wt : Fin 4 → ℝ := ![w₀, w₁, a₂, a₃]; let pts : Fin 4 → Vec3 := ![P₀, P₁, C₁, D₁]
      rw [← (by simpa [wt, pts, Fin.sum_univ_four, add_assoc] using hcomb_eq :
        ∑ i, wt i • pts i = x)]
      refine sum_fin_smul_mem_convexHull wt pts (fun i ↦ by fin_cases i <;> assumption)
        (by simpa [wt, Fin.sum_univ_four, add_assoc] using
          (show w₀ + w₁ + a₂ + a₃ = 1 by linarith))
        fun i ↦ ?_
      fin_cases i
      · exact Or.inr (Finset.mem_insert_self _ _)
      · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · by_cases hC : C₁ ∈ W <;> [exact Or.inr (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem hC)); exact Or.inl (ha20 (hC₁_mem hC))]
      · by_cases hD : D₁ ∈ W <;> [exact Or.inr (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem hD)); exact Or.inl (ha30 (hD₁_mem hD))]
    · exact Set.subset_inter (Affine.Simplex.closedSimplex_def T₁' ▸ convexHull_mono hV'1)
        (Affine.Simplex.closedSimplex_def T₂' ▸ convexHull_mono hV'2)
  · have hr_lt : r₁.val < r₂.val := lt_of_le_of_ne hle (fun h ↦ hreq (Fin.ext h))
    have hbounds : ∀ x ∈ T₁'.closedSimplex ∩ T₂'.closedSimplex,
        ∃ a₀ a₁ a₂ a₃ : ℝ, 0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ a₀ + a₁ + a₂ + a₃ = 1 ∧
          (C₁ ∉ W → a₂ = 0) ∧ (D₁ ∉ W → a₃ = 0) ∧
          ((r₁.val : ℝ) / n) * (a₀ + a₁) ≤ a₁ ∧ a₁ ≤ (((r₁.val : ℝ) + 1) / n) * (a₀ + a₁) ∧
          ((r₂.val : ℝ) / n) * (a₀ + a₁) ≤ a₁ ∧ a₁ ≤ (((r₂.val : ℝ) + 1) / n) * (a₀ + a₁) ∧
          a₀ • u + a₁ • v + a₂ • C₁ + a₃ • D₁ = x := by
      intro x ⟨hx1, hx2⟩
      have hxV : x ∈ convexHull ℝ (V : Set Vec3) := by rw [← hinter]; exact ⟨hsub1 hx1, hsub2 hx2⟩
      obtain ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hsum, _, _, ha20, ha30, hx_eq⟩ :=
        (mem_convexHull_iff_tet_edge_coords S₁ hS₁ hVS₁).mp hxV
      obtain ⟨b₀, b₁, b₂, b₃, _, _, _, _, hsum_b, hlo₁, hhi₁, hx_eq_b⟩ :=
        (mem_closedSimplex_edgeNSectionChild_iff S₁ hn u v hS₁ r₁).mp hx1
      obtain ⟨rfl, rfl, rfl, rfl⟩ :=
        tet_edge_coords_unique hS₁ hsum hsum_b (hx_eq.trans hx_eq_b.symm)
      obtain ⟨c₂, c₃, _, _, hcsum, hcvec⟩ :=
        transfer_otherVertices_weights (otherVertex0_ne_otherVertex1 S₁ hS₁) hW₂
          ha₂ ha₃ (fun h ↦ ha20 (hC₁_mem h)) (fun h ↦ ha30 (hD₁_mem h))
      have hsum₂ : a₀ + a₁ + c₂ + c₃ = 1 := by linarith
      have hx_eq₂ : a₀ • u + a₁ • v + c₂ • C₂ + c₃ • D₂ = x := by
        rw [← hx_eq, add_assoc (a₀ • u + a₁ • v), hcvec, ← add_assoc]
      obtain ⟨d₀, d₁, d₂, d₃, _, _, _, _, hsum_d, hlo₂, hhi₂, hx_eq_d⟩ :=
        (mem_closedSimplex_edgeNSectionChild_iff S₂ hn u v hS₂ r₂).mp hx2
      obtain ⟨hd0, hd1, _, _⟩ :=
        tet_edge_coords_unique hS₂ hsum₂ hsum_d (hx_eq₂.trans hx_eq_d.symm)
      rw [← hd0, ← hd1] at hlo₂ hhi₂
      exact ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hsum, fun h ↦ ha20 (hC₁_mem h),
        fun h ↦ ha30 (hD₁_mem h), hlo₁, hhi₁, hlo₂, hhi₂, hx_eq⟩
    by_cases hadj : r₁.val + 1 = r₂.val
    · let P₂ := subdivPoint u v n r₂.val; let V' : Finset Vec3 := insert P₂ W
      have hV'_card : V'.card ≤ 3 := (Finset.card_insert_le _ _).trans (by omega)
      have hV'1 : (V' : Set Vec3) ⊆ Set.range T₁'.points := fun y hy ↦ by
        rcases (by simpa [V'] using hy : y = P₂ ∨ y ∈ W) with rfl | hyW <;>
          [exact ⟨1, by simp [T₁', P₂, hadj]⟩; exact hW_T₁' hyW]
      have hV'2 : (V' : Set Vec3) ⊆ Set.range T₂'.points := fun y hy ↦ by
        rcases (by simpa [V'] using hy : y = P₂ ∨ y ∈ W) with rfl | hyW <;>
          [exact ⟨0, by simp [T₂', P₂]⟩; exact hW_T₂' hyW]
      refine Or.inr ⟨V', ⟨P₂, Finset.mem_insert_self _ _⟩, hV'_card, hV'1, hV'2,
          Set.Subset.antisymm ?_ ?_⟩
      · intro x hx
        obtain ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hsum, hC0, hD0,
          _, hhi₁, hlo₂, _, hx_eq⟩ := hbounds x hx
        have ha₁_eq : a₁ = ((r₂.val : ℝ) / n) * (a₀ + a₁) := by
          have hcast : ((r₁.val : ℝ) + 1) = (r₂.val : ℝ) := by exact_mod_cast hadj
          rw [hcast] at hhi₁; exact le_antisymm hhi₁ hlo₂
        have huv_eq : a₀ • u + a₁ • v = (a₀ + a₁) • P₂ := by
          dsimp [P₂]
          rw [subdivPoint_eq_add, smul_add, smul_smul, smul_smul, mul_one_sub,
            mul_comm (a₀ + a₁), ← ha₁_eq, show (a₀ + a₁) - a₁ = a₀ by ring]
        let wt : Fin 3 → ℝ := ![a₀ + a₁, a₂, a₃]; let pts : Fin 3 → Vec3 := ![P₂, C₁, D₁]
        rw [← (by simpa [wt, pts, Fin.sum_univ_three, add_assoc] using
          (show (a₀ + a₁) • P₂ + a₂ • C₁ + a₃ • D₁ = x by rw [← hx_eq, huv_eq]) :
          ∑ i, wt i • pts i = x)]
        refine sum_fin_smul_mem_convexHull wt pts
          (fun i ↦ by fin_cases i <;> [exact add_nonneg ha₀ ha₁; exact ha₂; exact ha₃])
          (by simpa [wt, Fin.sum_univ_three, add_assoc] using hsum) fun i ↦ ?_
        fin_cases i
        · exact Or.inr (Finset.mem_insert_self _ _)
        · by_cases hC : C₁ ∈ W <;>
            [exact Or.inr (Finset.mem_insert_of_mem hC); exact Or.inl (hC0 hC)]
        · by_cases hD : D₁ ∈ W <;>
            [exact Or.inr (Finset.mem_insert_of_mem hD); exact Or.inl (hD0 hD)]
      · exact Set.subset_inter (Affine.Simplex.closedSimplex_def T₁' ▸ convexHull_mono hV'1)
          (Affine.Simplex.closedSimplex_def T₂' ▸ convexHull_mono hV'2)
    · have hinter' : T₁'.closedSimplex ∩ T₂'.closedSimplex = convexHull ℝ (W : Set Vec3) := by
        refine Set.Subset.antisymm ?_ ?_
        · intro x hx
          obtain ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hsum, hC0, hD0,
            _, hhi₁, hlo₂, _, hx_eq⟩ := hbounds x hx
          have hfrac_lt : ((r₁.val : ℝ) + 1) / n < (r₂.val : ℝ) / n := by
            gcongr; exact_mod_cast lt_of_le_of_ne hr_lt hadj
          have h01_sum : a₀ + a₁ = 0 := by nlinarith
          have ha₀_zero : a₀ = 0 := by linarith
          have ha₁_zero : a₁ = 0 := by linarith
          let wt : Fin 2 → ℝ := ![a₂, a₃]; let pts : Fin 2 → Vec3 := ![C₁, D₁]
          rw [← (by simpa [wt, pts, Fin.sum_univ_two] using (show a₂ • C₁ + a₃ • D₁ = x by
            rw [← hx_eq, ha₀_zero, ha₁_zero, zero_smul, zero_smul, add_zero, zero_add]) :
            ∑ i, wt i • pts i = x)]
          refine sum_fin_smul_mem_convexHull wt pts (fun i ↦ by fin_cases i <;> assumption)
            (by simpa [wt, Fin.sum_univ_two] using (show a₂ + a₃ = 1 by linarith)) fun i ↦ ?_
          fin_cases i
          · by_cases hC : C₁ ∈ W <;> [exact Or.inr hC; exact Or.inl (hC0 hC)]
          · by_cases hD : D₁ ∈ W <;> [exact Or.inr hD; exact Or.inl (hD0 hD)]
        · exact Set.subset_inter (Affine.Simplex.closedSimplex_def T₁' ▸ convexHull_mono hW_T₁')
            (Affine.Simplex.closedSimplex_def T₂' ▸ convexHull_mono hW_T₂')
      exact isCommonFace_of_inter_hull (by omega) hW_T₁' hW_T₂' hinter'

private lemma isCommonFace_same_parent_children {n : ℕ} (hn : 2 ≤ n)
    {S : Tet} {u v : Vec3} (hS : s(u, v) ∈ tetEdges S)
    {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) :
    IsCommonFace (edgeNSectionChild S n hn u v hS r₁)
      (edgeNSectionChild S n hn u v hS r₂) := by
  classical
  let W : Finset Vec3 := {otherVertex0 S hS, otherVertex1 S hS}
  have hW : ∀ y ∈ W, y = otherVertex0 S hS ∨ y = otherVertex1 S hS := fun y hy ↦ by
    simpa [W] using hy
  have hinter : S.closedSimplex ∩ S.closedSimplex =
      convexHull ℝ ((insert u (insert v W) : Finset Vec3) : Set Vec3) := by
    rw [Set.inter_self, Affine.Simplex.closedSimplex_def]
    congr 1; ext y; rw [mem_range_points_of_edge_iff hS]; simp [W]
  rcases le_total r₁.val r₂.val with hle | hle
  · exact isCommonFace_child_child_of_le hn hS hS hle hW hW Finset.card_le_two (Or.inr hne) hinter
  · exact isCommonFace_symm (isCommonFace_child_child_of_le hn hS hS hle hW hW
      Finset.card_le_two (Or.inr hne.symm) hinter)

private lemma mem_inter_of_tetEdges {S : Tet} {u v : Vec3} (hS : s(u, v) ∈ tetEdges S) :
    u ∈ S.closedSimplex ∧ v ∈ S.closedSimplex := by
  obtain ⟨a, b, _, ha, hb⟩ := edge_vertices_of_mem_tetEdges hS
  exact ⟨ha ▸ S.point_mem_closedSimplex a, hb ▸ S.point_mem_closedSimplex b⟩

private lemma isCommonFace_diff_parent_children {n : ℕ} (hn : 2 ≤ n)
    {S₁ S₂ : Tet} {u v : Vec3} (hS₁ : s(u, v) ∈ tetEdges S₁) (hS₂ : s(u, v) ∈ tetEdges S₂)
    (hface : IsCommonFace S₁ S₂) (r₁ r₂ : Fin n) :
    IsCommonFace (edgeNSectionChild S₁ n hn u v hS₁ r₁)
      (edgeNSectionChild S₂ n hn u v hS₂ r₂) := by
  classical
  obtain ⟨hu1, hv1⟩ := mem_inter_of_tetEdges hS₁
  obtain ⟨hu2, hv2⟩ := mem_inter_of_tetEdges hS₂
  rcases hface with hemp | ⟨V, _, hcard, hV1, hV2, hinter⟩
  · exfalso; have hu : u ∈ S₁.closedSimplex ∩ S₂.closedSimplex := ⟨hu1, hu2⟩; rwa [hemp] at hu
  · obtain ⟨_, _, _, _, _, _, _, _, huv_ne, _⟩ := tet_edge_frame_vertices S₁ hS₁
    have huV : u ∈ V := by
      have hu_ch : u ∈ convexHull ℝ (V : Set Vec3) := by rw [← hinter]; exact ⟨hu1, hu2⟩
      obtain ⟨a₀, a₁, a₂, a₃, _, _, _, _, hsum, ha00, _, _, _, hx_eq⟩ :=
        (mem_convexHull_iff_tet_edge_coords S₁ hS₁ hV1).mp hu_ch
      have heq1 : a₀ • u + a₁ • v + a₂ • otherVertex0 S₁ hS₁ + a₃ • otherVertex1 S₁ hS₁ =
          (1 : ℝ) • u + (0 : ℝ) • v + (0 : ℝ) • otherVertex0 S₁ hS₁ +
            (0 : ℝ) • otherVertex1 S₁ hS₁ := by
        rw [hx_eq, one_smul, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero]
      obtain ⟨ha0, _, _, _⟩ :=
        tet_edge_coords_unique hS₁ hsum (by norm_num : (1 : ℝ) + 0 + 0 + 0 = 1) heq1
      by_contra hnot; have h0 := ha00 hnot; linarith
    have hvV : v ∈ V := by
      have hv_ch : v ∈ convexHull ℝ (V : Set Vec3) := by rw [← hinter]; exact ⟨hv1, hv2⟩
      obtain ⟨a₀, a₁, a₂, a₃, _, _, _, _, hsum, _, ha10, _, _, hx_eq⟩ :=
        (mem_convexHull_iff_tet_edge_coords S₁ hS₁ hV1).mp hv_ch
      have heq1 : a₀ • u + a₁ • v + a₂ • otherVertex0 S₁ hS₁ + a₃ • otherVertex1 S₁ hS₁ =
          (0 : ℝ) • u + (1 : ℝ) • v + (0 : ℝ) • otherVertex0 S₁ hS₁ +
            (0 : ℝ) • otherVertex1 S₁ hS₁ := by
        rw [hx_eq, zero_smul, one_smul, zero_smul, zero_smul, zero_add, add_zero, add_zero]
      obtain ⟨_, ha1, _, _⟩ :=
        tet_edge_coords_unique hS₁ hsum (by norm_num : (0 : ℝ) + 1 + 0 + 0 = 1) heq1
      by_contra hnot; have h0 := ha10 hnot; linarith
    let W : Finset Vec3 := (V.erase u).erase v
    have hv_in : v ∈ V.erase u := Finset.mem_erase.mpr ⟨huv_ne.symm, hvV⟩
    have hV_eq : insert u (insert v W) = V := by
      rw [Finset.insert_erase hv_in, Finset.insert_erase huV]
    have hW_card : W.card ≤ 1 := by
      have h1 : (V.erase u).card = V.card - 1 := Finset.card_erase_of_mem huV
      have h2 : W.card = (V.erase u).card - 1 := Finset.card_erase_of_mem hv_in
      omega
    have hW_sub : ∀ {S : Tet} (hS : s(u, v) ∈ tetEdges S), (V : Set Vec3) ⊆ Set.range S.points →
        ∀ y ∈ W, y = otherVertex0 S hS ∨ y = otherVertex1 S hS := by
      intro S hS hVS y hy
      have hy1 := Finset.mem_erase.mp hy; have hy2 := Finset.mem_erase.mp hy1.2
      rcases (mem_range_points_of_edge_iff hS).mp (hVS hy2.2) with rfl | rfl | rfl | rfl <;>
        [exact absurd rfl hy2.1; exact absurd rfl hy1.1; exact Or.inl rfl; exact Or.inr rfl]
    have hinter' : S₁.closedSimplex ∩ S₂.closedSimplex =
        convexHull ℝ ((insert u (insert v W) : Finset Vec3) : Set Vec3) := hV_eq.symm ▸ hinter
    rcases le_total r₁.val r₂.val with hle | hle
    · exact isCommonFace_child_child_of_le hn hS₁ hS₂ hle
        (hW_sub hS₁ hV1) (hW_sub hS₂ hV2) (hW_card.trans (by decide)) (Or.inl hW_card) hinter'
    · exact isCommonFace_symm (isCommonFace_child_child_of_le hn hS₂ hS₁ hle
        (hW_sub hS₂ hV2) (hW_sub hS₁ hV1) (hW_card.trans (by decide)) (Or.inl hW_card)
        (by rw [Set.inter_comm]; exact hinter'))

theorem isCommonFace_of_conformingStep {n : ℕ} {hn : 2 ≤ n} {Ω : Set Vec3}
    {P P' : Finset Tet} (hconf : IsConformingPartition Ω P)
    (hstep : IsConformingLERefinementStep n hn P P')
    {T₁' T₂' : Tet} (h₁' : T₁' ∈ P') (h₂' : T₂' ∈ P') (hne : T₁' ≠ T₂') :
    IsCommonFace T₁' T₂' := by
  obtain ⟨u, v, _, _, hP'⟩ := isConformingLERefinementStep_iff.mp hstep
  rw [hP', mem_conformingStep_iff] at h₁' h₂'
  rcases h₁' with ⟨h₁P, h₁not⟩ | ⟨S₁, hS₁, hSe₁, h₁mem⟩ <;>
    rcases h₂' with ⟨h₂P, h₂not⟩ | ⟨S₂, hS₂, hSe₂, h₂mem⟩
  · exact hconf.2 T₁' h₁P T₂' h₂P hne
  · obtain ⟨r₂, rfl⟩ := mem_edgeNSection_iff.mp h₂mem
    have hneS : T₁' ≠ S₂ := fun heq ↦ h₁not (heq ▸ (mem_edgePatch_iff.mp hS₂).2)
    exact isCommonFace_not_mem_edgePatch_child hn h₁not hSe₂
      (hconf.2 T₁' h₁P S₂ (edgePatch_subset P s(u, v) hS₂) hneS) r₂
  · obtain ⟨r₁, rfl⟩ := mem_edgeNSection_iff.mp h₁mem
    have hneS : T₂' ≠ S₁ := fun heq ↦ h₂not (heq ▸ (mem_edgePatch_iff.mp hS₁).2)
    exact isCommonFace_symm (isCommonFace_not_mem_edgePatch_child hn h₂not hSe₁
      (hconf.2 T₂' h₂P S₁ (edgePatch_subset P s(u, v) hS₁) hneS) r₁)
  · obtain ⟨r₁, rfl⟩ := mem_edgeNSection_iff.mp h₁mem
    obtain ⟨r₂, rfl⟩ := mem_edgeNSection_iff.mp h₂mem
    by_cases hSeq : S₁ = S₂
    · subst hSeq
      exact isCommonFace_same_parent_children hn hSe₁ (fun hr ↦ hne (by subst hr; rfl))
    · exact isCommonFace_diff_parent_children hn hSe₁ hSe₂
        (hconf.2 S₁ (edgePatch_subset P s(u, v) hS₁)
          S₂ (edgePatch_subset P s(u, v) hS₂) hSeq) r₁ r₂

/-- Every step of the conforming LE `n`-section algorithm (`def:P`) preserves face-to-face
conformity (Section 9, L642). -/
theorem isConformingPartition_of_conformingStep {n : ℕ} {hn : 2 ≤ n} {Ω : Set Vec3}
    {P P' : Finset Tet} (hconf : IsConformingPartition Ω P)
    (hstep : IsConformingLERefinementStep n hn P P') :
    IsConformingPartition Ω P' :=
  ⟨isTetrahedralPartition_of_conformingStep hconf.1 hstep,
    fun _ h₁ _ h₂ hne ↦ isCommonFace_of_conformingStep hconf hstep h₁ h₂ hne⟩

/-- Every partition `P m` generated by the conforming LE `n`-section algorithm (`def:P`) is
conforming (Section 9, L642). -/
theorem isConformingPartition_conformingLESequence {n : ℕ} {hn : 2 ≤ n} {Ω : Set Vec3}
    {P : ℕ → Finset Tet} (hseq : IsConformingLESequence n hn Ω P) (m : ℕ) :
    IsConformingPartition Ω (P m) := by
  induction m with
  | zero => exact hseq.1
  | succ m ih => exact isConformingPartition_of_conformingStep ih (hseq.2 m)

end Papers.arxiv_2609_29153
