module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofía Garzón Mora, Christian Haase,
   "Containments of Tensor Network Varieties", arXiv:2601.19805v1,
   https://arxiv.org/abs/2601.19805. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Lattice.Indexed
public import Papers.arxiv_2601_19805.BinaryAddresses

import Mathlib.Data.Fin.Rev

/-!
# Ordered Plane Tree Intervals, Vertex Height Bounds, and Train-Track DOAD Covers

This module formalizes Section 4 of Sofía Garzón Mora and Christian Haase, *Containments of Tensor
Network Varieties* (`arXiv:2601.19805v1`): closed-interval descendant sets of ordered plane trees,
`DOAD(T𝒯_n)` and the `2`-set train-track cover of plane-tree DOAD sets, the prefix/suffix bounds
`1 + h_ℓ` and `1 + h^*_ℓ` with their symmetric refinement `1 + symmetricHeightMax`, and the
`(k + 1) / 2` bound for the hierarchical tree `H𝒯_k`.

## Main declarations

* `Papers.arxiv_2601_19805.exists_icc_descendantLeaves_of_isOrderedPlaneTree`: descendant sets of
  ordered plane trees are nonempty closed intervals `Set.Icc a b`.
* `Papers.arxiv_2601_19805.iic_mem_doadSets_trainTrackTree`,
  `Papers.arxiv_2601_19805.ici_mem_doadSets_trainTrackTree`,
  `Papers.arxiv_2601_19805.exists_iic_of_mem_nodes_trainTrackTree`,
  `Papers.arxiv_2601_19805.mem_doadSets_trainTrackTree_iff`,
  `Papers.arxiv_2601_19805.tt_doad_cover_of_isOrderedPlaneTree`: `DOAD(T𝒯_n)` and `2`-covers.
* `Papers.arxiv_2601_19805.prefix_covered_by_descendantLeaves_via_height`,
  `Papers.arxiv_2601_19805.suffix_covered_by_descendantLeaves_via_dualHeight`,
  `Papers.arxiv_2601_19805.symmetricHeightMax`,
  `Papers.arxiv_2601_19805.tt_doad_covered_via_symmetric_heights`: height and dual-height bounds.
* `Papers.arxiv_2601_19805.height_add_dualHeight_succ_hierarchicalPlaneTree_le`,
  `Papers.arxiv_2601_19805.min_height_dualHeight_hierarchicalPlaneTree_le`,
  `Papers.arxiv_2601_19805.one_add_symmetricHeightMax_hierarchicalPlaneTree_le`,
  `Papers.arxiv_2601_19805.tt_doad_covered_by_hierarchicalTree`: hierarchical tree bounds.

## Source correspondence

* Section 4 (`main.tex` lines 796–803, 1098–1101):
  `exists_icc_descendantLeaves_of_isOrderedPlaneTree`.
* Section 4.1 (`main.tex` lines 851–1072): `exists_descendantLeaves_trainTrackTree_eq_iic`,
  `iic_mem_doadSets_trainTrackTree`, `ici_mem_doadSets_trainTrackTree`,
  `exists_iic_of_mem_nodes_trainTrackTree`, `mem_doadSets_trainTrackTree_iff`,
  `prefix_covered_by_descendantLeaves_via_height`,
  `suffix_covered_by_descendantLeaves_via_dualHeight`, `symmetricHeightMax`,
  `min_height_dualHeight_le_symmetricHeightMax`, `tt_doad_covered_via_symmetric_heights`,
  `height_add_dualHeight_succ_hierarchicalPlaneTree_le`,
  `min_height_dualHeight_hierarchicalPlaneTree_le`,
  `one_add_symmetricHeightMax_hierarchicalPlaneTree_le`, `tt_doad_covered_by_hierarchicalTree`.
* Section 4.2 (`main.tex` lines 1079–1102): `tt_doad_cover_of_isOrderedPlaneTree`.

## Formalization Notes

In `main.tex` lines 851–856, the informal list of non-empty sets in `DOAD(T𝒯_n)` mentions only
prefixes and suffixes, omitting leaf singletons `{ℓ}` and complements `{ℓ}ᶜ` for interior leaves
when `n ≥ 3` (which belong to `DOAD(𝒯)` for every full binary tree `𝒯`);
`mem_doadSets_trainTrackTree_iff` gives the exact collection, while
`exists_iic_of_mem_nodes_trainTrackTree` shows internal nodes give prefixes. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_19805

universe u

/-! ### 1. Contiguous-Interval Descendant Leaf Sets of Ordered Plane Trees -/

private theorem leafLabels_eq_append_of_subtreeAt {α : Type u} (t : BinaryTreeShape α)
    (p : List Bool) (sub : BinaryTreeShape α) (h : subtreeAt t p = some sub) :
    ∃ pfx sfx : List α, t.leafLabels = pfx ++ sub.leafLabels ++ sfx := by
  induction t generalizing p with
  | leaf _ =>
    cases p with
    | nil => rw [subtreeAt_nil, Option.some.injEq] at h; subst h; exact ⟨[], [], by simp⟩
    | cons _ _ => simp at h
  | branch l r ihl ihr =>
    cases p with
    | nil => rw [subtreeAt_nil, Option.some.injEq] at h; subst h; exact ⟨[], [], by simp⟩
    | cons b bs =>
      cases b
      · obtain ⟨pfx, sfx, hl⟩ := ihl bs (by simpa using h)
        exact ⟨pfx, sfx ++ r.leafLabels, by simp [hl, List.append_assoc]⟩
      · obtain ⟨pfx, sfx, hr⟩ := ihr bs (by simpa using h)
        exact ⟨l.leafLabels ++ pfx, sfx, by simp [hr, List.append_assoc]⟩

private theorem val_getElem_of_ofFn_id_eq {n : ℕ} {pfx mid sfx : List (Fin n)}
    (h : List.ofFn (id : Fin n → Fin n) = pfx ++ mid ++ sfx) {i : ℕ} (hi : i < mid.length) :
    (mid[i]).1 = pfx.length + i := by
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_ofFn] at hlen
  have hget :
      (pfx ++ mid ++ sfx)[pfx.length + i]'(by simp [List.length_append]; omega) = mid[i] := by
    rw [List.getElem_append_left (by simp [List.length_append]; omega),
      List.getElem_append_right (Nat.le_add_right _ _)]
    simp
  have heq : (⟨pfx.length + i, by omega⟩ : Fin n) = mid[i] :=
    calc
      (⟨pfx.length + i, by omega⟩ : Fin n) =
          (List.ofFn (id : Fin n → Fin n))[pfx.length + i]'(by simp; omega) := by simp
      _ = (pfx ++ mid ++ sfx)[pfx.length + i]'(by simp [List.length_append]; omega) := by congr 1
      _ = mid[i] := hget
  simpa using (congrArg Fin.val heq).symm

private theorem slice_ofFn_id_eq_icc {n : ℕ} {pfx mid sfx : List (Fin n)} (hmid : mid ≠ [])
    (hslice : List.ofFn (id : Fin n → Fin n) = pfx ++ mid ++ sfx) :
    ∃ a b : Fin n, a ≤ b ∧ {ℓ : Fin n | ℓ ∈ mid} = Set.Icc a b := by
  have hmid_pos : 0 < mid.length := List.length_pos_of_ne_nil hmid
  have hlen := congrArg List.length hslice
  simp only [List.length_append, List.length_ofFn] at hlen
  refine ⟨⟨pfx.length, by omega⟩, ⟨pfx.length + mid.length - 1, by omega⟩,
    Fin.mk_le_mk.mpr (by omega), Set.ext fun ℓ ↦ ?_⟩
  rw [Set.mem_ofPred_eq, Set.mem_Icc, Fin.le_def, Fin.le_def]
  refine ⟨fun hmem ↦ ?_, fun ⟨hle1, hle2⟩ ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hv := val_getElem_of_ofFn_id_eq hslice hi
    change pfx.length ≤ (mid[i]).1 ∧ (mid[i]).1 ≤ pfx.length + mid.length - 1; omega
  · change pfx.length ≤ ℓ.1 at hle1; change ℓ.1 ≤ pfx.length + mid.length - 1 at hle2
    have hi : ℓ.1 - pfx.length < mid.length := by omega
    have hv := val_getElem_of_ofFn_id_eq hslice hi
    exact (Fin.ext (by omega) : ℓ = mid[ℓ.1 - pfx.length]) ▸ List.getElem_mem hi

/-- In an ordered plane tree on `Fin n`, every descendant leaf set `↓v` is a nonempty closed
interval `Set.Icc a b` with `a ≤ b` (`main.tex` lines 796–803, 1098–1101). -/
theorem exists_icc_descendantLeaves_of_isOrderedPlaneTree {n : ℕ} {P : BinaryTreeShape (Fin n)}
    (hP : IsOrderedPlaneTree n P) (v : (planeToFullBinaryTree P hP.isPlaneTreeOn).Vertex) :
    ∃ a b : Fin n, a ≤ b ∧
      (planeToFullBinaryTree P hP.isPlaneTreeOn).descendantLeaves v = Set.Icc a b := by
  obtain ⟨sub, hsub⟩ := Option.isSome_iff_exists.mp (isSome_subtreeAt_planeVertexCode v)
  obtain ⟨pfx, sfx, hslice⟩ := leafLabels_eq_append_of_subtreeAt P (planeVertexCode v) sub hsub
  rw [(isOrderedPlaneTree_iff P).mp hP] at hslice
  obtain ⟨a, b, hab, hicc⟩ := slice_ofFn_id_eq_icc sub.leafLabels_ne_nil hslice
  exact ⟨a, b, hab, (descendantLeaves_planeToFullBinaryTree_eq v hsub).trans hicc⟩

/-! ### 2. Train-Track Tree DOAD Sets and the 2-Cover Property -/

private theorem compl_iic_eq_ici {n : ℕ} {ℓ : Fin n} (h : ℓ.1 + 1 < n) :
    (Set.Iic ℓ)ᶜ = Set.Ici (⟨ℓ.1 + 1, h⟩ : Fin n) := by
  ext x; simp only [Set.mem_compl_iff, Set.mem_Iic, Set.mem_Ici, Fin.le_def]; omega

private theorem iic_eq_univ_of_not_lt {n : ℕ} {ℓ : Fin n} (h : ¬ ℓ.1 + 1 < n) :
    Set.Iic ℓ = Set.univ := by
  ext x; simp only [Set.mem_Iic, Set.mem_univ, iff_true, Fin.le_def]; omega

private theorem exists_eq_leafVertex_of_mem_leafVertices {L : Type u} (T : FullBinaryTree L)
    {v : T.Vertex} (hv : v ∈ T.leafVertices) : ∃ ℓ : L, v = T.leafVertex ℓ := by
  refine ⟨T.leafEquivFinset.symm ⟨v, hv⟩, ?_⟩
  have h := T.coe_leafEquivFinset_apply (T.leafEquivFinset.symm ⟨v, hv⟩)
  simpa only [Equiv.apply_symm_apply] using h

private theorem subtreeAt_mapBinaryTreeShape {α β : Type u} (f : α → β) (t : BinaryTreeShape α)
    (p : List Bool) :
    subtreeAt (mapBinaryTreeShape f t) p = (subtreeAt t p).map (mapBinaryTreeShape f) := by
  induction t generalizing p with
  | leaf _ => cases p <;> simp
  | branch _ _ ihl ihr => cases p with | nil => simp | cons b _ => cases b <;> simp [ihl, ihr]

private theorem mem_map_castSucc_iic_iff {m k : ℕ} (hk : k ≤ m)
    {sub : BinaryTreeShape (Fin (m + 1))}
    (hset : ∀ j : Fin (m + 1), j ∈ sub.leafLabels ↔ j.1 ≤ k) (i : Fin (m + 2)) :
    i ∈ (mapBinaryTreeShape Fin.castSucc sub).leafLabels ↔ i.1 ≤ k := by
  rw [leafLabels_mapBinaryTreeShape, List.mem_map]
  exact ⟨by rintro ⟨j, hj, rfl⟩; simpa [Fin.val_castSucc] using (hset j).mp hj,
    fun hile ↦ ⟨⟨i.1, by omega⟩, (hset ⟨i.1, by omega⟩).mpr hile, Fin.ext rfl⟩⟩

private theorem exists_subtreeAt_trainTrackPlaneTreeSucc_eq_iic (m : ℕ) {k : ℕ} (hk : k ≤ m) :
    ∃ (p : List Bool) (sub : BinaryTreeShape (Fin (m + 1))),
      subtreeAt (trainTrackPlaneTreeSucc m) p = some sub ∧
        ∀ i : Fin (m + 1), i ∈ sub.leafLabels ↔ i.1 ≤ k := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact ⟨[], .leaf 0, by simp, fun i ↦ by obtain rfl : i = 0 := Fin.ext (by omega); simp⟩
  | succ m ih =>
    by_cases hkm : k = m + 1
    · subst hkm
      refine ⟨[], trainTrackPlaneTreeSucc (m + 1), by simp, fun i ↦ ?_⟩
      rw [(isOrderedPlaneTree_iff _).mp (isOrderedPlaneTree_trainTrackPlaneTreeSucc (m + 1))]
      simp only [List.mem_ofFn, id_eq, exists_eq, true_iff]; omega
    · obtain ⟨p, sub, hp, hset⟩ := ih (by omega)
      refine ⟨false :: p, mapBinaryTreeShape Fin.castSucc sub, ?_,
        mem_map_castSucc_iic_iff (by omega) hset⟩
      rw [trainTrackPlaneTreeSucc_succ, subtreeAt_branch_false, subtreeAt_mapBinaryTreeShape, hp]
      rfl

private theorem branch_subtreeAt_trainTrackPlaneTreeSucc_eq_iic (m : ℕ) (p : List Bool)
    {l r : BinaryTreeShape (Fin (m + 1))}
    (hp : subtreeAt (trainTrackPlaneTreeSucc m) p = some (.branch l r)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧
      ∀ i : Fin (m + 1), i ∈ (BinaryTreeShape.branch l r).leafLabels ↔ i.1 ≤ k := by
  induction m generalizing p with
  | zero => rw [trainTrackPlaneTreeSucc_zero] at hp; cases p <;> simp at hp
  | succ m ih =>
    rw [trainTrackPlaneTreeSucc_succ] at hp
    cases p with
    | nil =>
      rw [subtreeAt_nil, Option.some.injEq] at hp
      refine ⟨m + 1, by omega, le_rfl, fun i ↦ ?_⟩
      rw [← hp, ← trainTrackPlaneTreeSucc_succ,
        (isOrderedPlaneTree_iff _).mp (isOrderedPlaneTree_trainTrackPlaneTreeSucc (m + 1))]
      simp only [List.mem_ofFn, id_eq, exists_eq, true_iff]; omega
    | cons b bs =>
      cases b with
      | true => rw [subtreeAt_branch_true] at hp; cases bs <;> simp at hp
      | false =>
        rw [subtreeAt_branch_false, subtreeAt_mapBinaryTreeShape] at hp
        cases hsub : subtreeAt (trainTrackPlaneTreeSucc m) bs with
        | none => rw [hsub] at hp; simp at hp
        | some sub0 =>
          rw [hsub, Option.map_some, Option.some.injEq] at hp
          cases sub0 with
          | leaf _ => simp at hp
          | branch l0 r0 =>
            obtain ⟨k, hk1, hkm, hset⟩ := ih bs hsub
            exact ⟨k, hk1, by omega, fun i ↦ hp ▸ mem_map_castSucc_iic_iff hkm hset i⟩

private theorem set_map_finCongr_eq_iic {n : ℕ} (hn : 0 < n)
    {sub : BinaryTreeShape (Fin (n - 1 + 1))} (ℓ : Fin n)
    (hset : ∀ j : Fin (n - 1 + 1), j ∈ sub.leafLabels ↔ j.1 ≤ ℓ.1) :
    {i : Fin n | i ∈ (mapBinaryTreeShape (finCongr (Nat.succ_pred_eq_of_pos hn)) sub).leafLabels} =
      Set.Iic ℓ := by
  let e := finCongr (Nat.succ_pred_eq_of_pos hn)
  ext i
  rw [Set.mem_ofPred_eq, Set.mem_Iic, leafLabels_mapBinaryTreeShape, List.mem_map, Fin.le_def]
  exact ⟨by rintro ⟨j, hj, rfl⟩; simpa [e] using (hset j).mp hj,
    fun hile ↦ ⟨e.symm i, (hset (e.symm i)).mpr (by simpa [e] using hile), e.apply_symm_apply i⟩⟩

/-- Every initial interval `Set.Iic ℓ` is the descendant leaf set of some vertex of
`trainTrackTree n hn` (`main.tex` lines 851–856). -/
theorem exists_descendantLeaves_trainTrackTree_eq_iic {n : ℕ} (hn : 0 < n) (ℓ : Fin n) :
    ∃ v : (trainTrackTree n hn).Vertex, (trainTrackTree n hn).descendantLeaves v = Set.Iic ℓ := by
  obtain ⟨p, sub, hp, hset⟩ :=
    exists_subtreeAt_trainTrackPlaneTreeSucc_eq_iic (n - 1) (k := ℓ.1) (by omega)
  have hp' : subtreeAt (trainTrackPlaneTree n hn) p =
      some (mapBinaryTreeShape (finCongr (Nat.succ_pred_eq_of_pos hn)) sub) := by
    rw [trainTrackPlaneTree_def, subtreeAt_mapBinaryTreeShape, hp]; rfl
  obtain ⟨v, hv⟩ := exists_planeVertex_of_subtreeAt (trainTrackPlaneTree n hn)
    (isOrderedPlaneTree_trainTrackPlaneTree n hn).isPlaneTreeOn p hp'
  rw [trainTrackTree_def]
  exact ⟨v, (descendantLeaves_planeToFullBinaryTree_eq v (hv.symm ▸ hp')).trans
    (set_map_finCongr_eq_iic hn ℓ hset)⟩

/-- Every initial interval `Set.Iic ℓ` belongs to `DOAD(T𝒯_n)` (`main.tex` lines 851–856). -/
theorem iic_mem_doadSets_trainTrackTree {n : ℕ} (hn : 0 < n) (ℓ : Fin n) :
    Set.Iic ℓ ∈ (trainTrackTree n hn).doadSets :=
  let ⟨v, hv⟩ := exists_descendantLeaves_trainTrackTree_eq_iic hn ℓ
  hv ▸ (trainTrackTree n hn).descendantLeaves_mem_doadSets v

/-- Every terminal interval `Set.Ici ℓ` belongs to `DOAD(T𝒯_n)` (`main.tex` lines 851–856). -/
theorem ici_mem_doadSets_trainTrackTree {n : ℕ} (hn : 0 < n) (ℓ : Fin n) :
    Set.Ici ℓ ∈ (trainTrackTree n hn).doadSets := by
  by_cases h0 : ℓ.1 = 0
  · have huniv : Set.Ici ℓ = Set.univ := by
      ext i; simp only [Set.mem_Ici, Set.mem_univ, iff_true, Fin.le_def, h0]; omega
    exact huniv ▸ (trainTrackTree n hn).descendantLeaves_root ▸
      (trainTrackTree n hn).descendantLeaves_mem_doadSets (trainTrackTree n hn).root
  · have hlt : (⟨ℓ.1 - 1, by omega⟩ : Fin n).1 + 1 < n := by dsimp only; omega
    have hcompl : Set.Ici ℓ = (Set.Iic (⟨ℓ.1 - 1, by omega⟩ : Fin n))ᶜ := by
      rw [compl_iic_eq_ici hlt]; congr 1; ext; dsimp only; omega
    rw [hcompl, (trainTrackTree n hn).compl_mem_doadSets_iff]
    exact iic_mem_doadSets_trainTrackTree hn ⟨ℓ.1 - 1, by omega⟩

private theorem mem_nodes_planeToFullBinaryTree_iff_isBranch {L : Type u}
    (P : BinaryTreeShape L) (hP : IsPlaneTreeOn L P) (v : (planeToFullBinaryTree P hP).Vertex) :
    v ∈ (planeToFullBinaryTree P hP).nodes ↔
      ∃ l r : BinaryTreeShape L, subtreeAt P (planeVertexCode v) = some (.branch l r) := by
  let T := planeToFullBinaryTree P hP
  have hnot_leaf : v ∈ T.nodes ↔ v ∉ T.leafVertices :=
    ⟨fun hn hl ↦ Finset.disjoint_left.mp T.disjoint_nodes_leafVertices hn hl, fun hnl ↦
      (Finset.mem_union.mp (T.nodes_union_leafVertices ▸ Finset.mem_univ v)).resolve_right hnl⟩
  rw [hnot_leaf]
  obtain ⟨sub, hsub⟩ := Option.isSome_iff_exists.mp (isSome_subtreeAt_planeVertexCode v)
  cases sub with
  | leaf a =>
    refine ⟨fun hnl ↦ False.elim (hnl ?_), by rintro ⟨_, _, hbr⟩; rw [hsub] at hbr; cases hbr⟩
    have hv : T.leafVertex a = v := planeVertexCode_injective P hP
      ((planeVertexCode_leafVertex P hP a).trans ((planeLeafAddress_eq_iff P hP a _).mpr hsub))
    exact hv ▸ T.leafVertex_mem_leafVertices a
  | branch l r =>
    refine ⟨fun _ ↦ ⟨l, r, hsub⟩, fun _ hl ↦ ?_⟩
    obtain ⟨a, rfl⟩ := exists_eq_leafVertex_of_mem_leafVertices T hl
    have hleaf := subtreeAt_planeLeafAddress P hP a
    rw [← planeVertexCode_leafVertex P hP a, hsub] at hleaf; cases hleaf

/-- For every internal node `v ∈ (trainTrackTree n hn).nodes`, `↓v` is an initial interval
`Set.Iic ℓ` with `1 ≤ ℓ.1` (`main.tex` lines 318–334, 851–856). -/
theorem exists_iic_of_mem_nodes_trainTrackTree {n : ℕ} (hn : 0 < n)
    {v : (trainTrackTree n hn).Vertex} (hv : v ∈ (trainTrackTree n hn).nodes) :
    ∃ ℓ : Fin n, 1 ≤ ℓ.1 ∧ (trainTrackTree n hn).descendantLeaves v = Set.Iic ℓ := by
  revert v; rw [trainTrackTree_def]; intro v hv
  obtain ⟨l, r, hbr⟩ := (mem_nodes_planeToFullBinaryTree_iff_isBranch _ _ v).mp hv
  let code := planeVertexCode v
  have hbr' : subtreeAt (trainTrackPlaneTree n hn) code = some (.branch l r) := hbr
  rw [trainTrackPlaneTree_def, subtreeAt_mapBinaryTreeShape] at hbr'
  cases hsub : subtreeAt (trainTrackPlaneTreeSucc (n - 1)) code with
  | none => rw [hsub] at hbr'; simp at hbr'
  | some sub0 =>
    rw [hsub, Option.map_some, Option.some.injEq] at hbr'
    cases sub0 with
    | leaf _ => simp at hbr'
    | branch l0 r0 =>
      obtain ⟨k, hk1, hkm, hset⟩ :=
        branch_subtreeAt_trainTrackPlaneTreeSucc_eq_iic (n - 1) code hsub
      refine ⟨⟨k, by omega⟩, hk1, ?_⟩
      rw [descendantLeaves_planeToFullBinaryTree_eq v hbr, ← hbr']
      exact set_map_finCongr_eq_iic hn ⟨k, by omega⟩ hset

/-- Complete characterization of `DOAD(T𝒯_n)`: a subset of `Fin n` belongs to
`(trainTrackTree n hn).doadSets` iff it is empty, an initial interval `Set.Iic ℓ`, a terminal
interval `Set.Ici ℓ`, a singleton `{ℓ}`, or `{ℓ}ᶜ` (`main.tex` lines 851–856). -/
theorem mem_doadSets_trainTrackTree_iff {n : ℕ} (hn : 0 < n) (S : Set (Fin n)) :
    S ∈ (trainTrackTree n hn).doadSets ↔
      S = ∅ ∨ (∃ ℓ : Fin n, S = Set.Iic ℓ) ∨ (∃ ℓ : Fin n, S = Set.Ici ℓ) ∨
        (∃ ℓ : Fin n, S = {ℓ}) ∨ (∃ ℓ : Fin n, S = ({ℓ} : Set (Fin n))ᶜ) := by
  let T := trainTrackTree n hn
  rw [T.mem_doadSets_iff]
  refine ⟨?_, fun h ↦ (T.mem_doadSets_iff S).mp ?_⟩
  · rintro ⟨v, hv⟩
    rcases Finset.mem_union.mp (T.nodes_union_leafVertices ▸ Finset.mem_univ v) with hnode | hleaf
    · obtain ⟨ℓ, _, hdesc⟩ := exists_iic_of_mem_nodes_trainTrackTree hn hnode
      rcases hv with rfl | rfl
      · exact Or.inr (Or.inl ⟨ℓ, hdesc⟩)
      · rw [T.antiDescendantLeaves_def, hdesc]
        by_cases hlt : ℓ.1 + 1 < n
        · exact Or.inr (Or.inr (Or.inl ⟨⟨ℓ.1 + 1, hlt⟩, compl_iic_eq_ici hlt⟩))
        · rw [iic_eq_univ_of_not_lt hlt, Set.compl_univ]; exact Or.inl rfl
    · obtain ⟨ℓ, rfl⟩ := exists_eq_leafVertex_of_mem_leafVertices T hleaf
      rcases hv with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ℓ, T.descendantLeaves_leafVertex ℓ⟩)))
      · rw [T.antiDescendantLeaves_def, T.descendantLeaves_leafVertex]
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ℓ, rfl⟩)))
  · rcases h with rfl | ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
    · exact T.antiDescendantLeaves_root ▸ T.antiDescendantLeaves_mem_doadSets T.root
    · exact iic_mem_doadSets_trainTrackTree hn ℓ
    · exact ici_mem_doadSets_trainTrackTree hn ℓ
    · exact T.singleton_mem_doadSets ℓ
    · exact (T.compl_mem_doadSets_iff ({ℓ} : Set (Fin n))).mpr (T.singleton_mem_doadSets ℓ)

/-- Combinatorial core of train-track containment with exponent `2`: for every ordered plane tree
`P` on `Fin n` and every vertex `v` of `P`, either `↓v` or `↑v` is a union of at most `2` sets in
`DOAD(T𝒯_n)` (`main.tex` lines 1079–1102). -/
theorem tt_doad_cover_of_isOrderedPlaneTree {n : ℕ} (hn : 0 < n) {P : BinaryTreeShape (Fin n)}
    (hP : IsOrderedPlaneTree n P) (v : (planeToFullBinaryTree P hP.isPlaneTreeOn).Vertex) :
    ∃ (m : ℕ) (S : Fin m → Set (Fin n)), m ≤ 2 ∧
      (∀ i, S i ∈ (trainTrackTree n hn).doadSets) ∧
      ((planeToFullBinaryTree P hP.isPlaneTreeOn).descendantLeaves v = ⋃ i, S i ∨
        (planeToFullBinaryTree P hP.isPlaneTreeOn).antiDescendantLeaves v = ⋃ i, S i) := by
  obtain ⟨a, b, hab, hdesc⟩ := exists_icc_descendantLeaves_of_isOrderedPlaneTree hP v
  by_cases ha : a.1 = 0
  · refine ⟨1, fun _ ↦ Set.Iic b, by decide, fun _ ↦ iic_mem_doadSets_trainTrackTree hn b,
      Or.inl ?_⟩
    rw [hdesc]; ext i
    simp only [Set.mem_Icc, Set.mem_iUnion, Set.mem_Iic, Fin.le_def, ha, Nat.zero_le, true_and,
      exists_const]
  · by_cases hb : b.1 + 1 = n
    · refine ⟨1, fun _ ↦ Set.Ici a, by decide, fun _ ↦ ici_mem_doadSets_trainTrackTree hn a,
        Or.inl ?_⟩
      rw [hdesc]; ext i
      simp only [Set.mem_Icc, Set.mem_iUnion, Set.mem_Ici, Fin.le_def, exists_const,
        and_iff_left_iff_imp]; intro _; omega
    · let S : Fin 2 → Set (Fin n) := fun i ↦
        if i.1 = 0 then Set.Iic ⟨a.1 - 1, by omega⟩ else Set.Ici ⟨b.1 + 1, by omega⟩
      refine ⟨2, S, le_rfl, fun i ↦ ?_, Or.inr ?_⟩
      · dsimp only [S]; split_ifs
        · exact iic_mem_doadSets_trainTrackTree hn ⟨a.1 - 1, by omega⟩
        · exact ici_mem_doadSets_trainTrackTree hn ⟨b.1 + 1, by omega⟩
      · rw [FullBinaryTree.antiDescendantLeaves_def, hdesc]; ext x
        simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_iUnion, Fin.le_def, S]
        refine ⟨fun _ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
        · by_cases hxa : x.1 < a.1
          · exact ⟨⟨0, by decide⟩, by simp only [↓reduceIte, Set.mem_Iic, Fin.le_def]; omega⟩
          · refine ⟨⟨1, by decide⟩, ?_⟩
            simp only [Nat.one_ne_zero, ↓reduceIte, Set.mem_Ici, Fin.le_def]; omega
        · by_cases hi0 : i.1 = 0 <;>
            simp only [hi0, ↓reduceIte, Set.mem_Iic, Set.mem_Ici, Fin.le_def] at hi <;> omega

/-! ### 3. Covering Initial Intervals via Vertex Heights -/

private theorem codeHeight_eq_zero_of_false_notMem {code : List Bool} (h : false ∉ code) :
    codeHeight code = 0 := by
  induction code using List.reverseRecOn with
  | nil => simp
  | append_singleton xs b ih =>
    cases b
    · exact False.elim (h (by simp))
    · rw [codeHeight_append_true]; exact ih fun hm ↦ h (List.mem_append_left [true] hm)

private theorem codeHeight_cons_false (code : List Bool) :
    codeHeight (false :: code) = codeHeight code := by
  induction code using List.reverseRecOn with
  | nil => exact (codeHeight_append_false []).trans codeHeight_nil.symm
  | append_singleton xs b ih =>
    cases b
    · have hc : (false :: xs).count true = xs.count true := by simp
      exact (codeHeight_append_false (false :: xs)).trans
        (hc.trans (codeHeight_append_false xs).symm)
    · exact (codeHeight_append_true (false :: xs)).trans (ih.trans (codeHeight_append_true xs).symm)

private theorem codeHeight_cons_true_of_false_mem {code : List Bool} (h : false ∈ code) :
    codeHeight (true :: code) = codeHeight code + 1 := by
  induction code using List.reverseRecOn with
  | nil => simp at h
  | append_singleton xs b ih =>
    cases b
    · have hc : (true :: xs).count true = xs.count true + 1 := by simp
      exact (codeHeight_append_false (true :: xs)).trans
        (hc.trans (congrArg (· + 1) (codeHeight_append_false xs).symm))
    · have hxs : false ∈ xs := (List.mem_append.mp h).resolve_right (by simp)
      exact (codeHeight_append_true (true :: xs)).trans
        ((ih hxs).trans (congrArg (· + 1) (codeHeight_append_true xs).symm))

private theorem codeHeight_cons_true_le (code : List Bool) :
    codeHeight (true :: code) ≤ codeHeight code + 1 := by
  by_cases h : false ∈ code
  · rw [codeHeight_cons_true_of_false_mem h]
  · rw [codeHeight_eq_zero_of_false_notMem
      (fun hm ↦ (List.mem_cons.mp hm).elim Bool.noConfusion h)]; omega

private theorem dualCodeHeight_eq_zero_of_true_notMem {code : List Bool} (h : true ∉ code) :
    dualCodeHeight code = 0 := by
  rw [dualCodeHeight_def]
  refine codeHeight_eq_zero_of_false_notMem fun hm ↦ ?_
  obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hm
  cases b
  · cases hbeq
  · exact h hb

private theorem dualCodeHeight_cons_true (code : List Bool) :
    dualCodeHeight (true :: code) = dualCodeHeight code := by
  rw [dualCodeHeight_def, dualCodeHeight_def, List.map_cons]
  exact codeHeight_cons_false (code.map (!·))

private theorem dualCodeHeight_cons_false_le (code : List Bool) :
    dualCodeHeight (false :: code) ≤ dualCodeHeight code + 1 := by
  rw [dualCodeHeight_def, dualCodeHeight_def, List.map_cons]
  exact codeHeight_cons_true_le (code.map (!·))

private def nthLeafCode {α : Type u} :
    (t : BinaryTreeShape α) → (idx : ℕ) → idx < t.leafLabels.length → List Bool
  | .leaf _, _, _ => []
  | .branch l r, idx, hidx =>
      if hlt : idx < l.leafLabels.length then false :: nthLeafCode l idx hlt
      else true :: nthLeafCode r (idx - l.leafLabels.length) (by
        rw [BinaryTreeShape.leafLabels_branch, List.length_append] at hidx; omega)

private theorem subtreeAt_nthLeafCode {α : Type u} (t : BinaryTreeShape α) (idx : ℕ)
    (hidx : idx < t.leafLabels.length) :
    subtreeAt t (nthLeafCode t idx hidx) = some (.leaf t.leafLabels[idx]) := by
  induction t generalizing idx with
  | leaf _ =>
    obtain rfl : idx = 0 := by
      rw [BinaryTreeShape.leafLabels_leaf, List.length_singleton] at hidx; omega
    simp [nthLeafCode]
  | branch l r ihl ihr =>
    simp only [nthLeafCode]; split_ifs with hlt
    · rw [subtreeAt_branch_false, ihl idx hlt]
      simp [BinaryTreeShape.leafLabels_branch, List.getElem_append_left hlt]
    · rw [subtreeAt_branch_true, ihr (idx - l.leafLabels.length)]
      simp [BinaryTreeShape.leafLabels_branch, List.getElem_append_right (Nat.le_of_not_lt hlt)]

private theorem add_one_eq_length_of_false_notMem_nthLeafCode {α : Type u} (t : BinaryTreeShape α)
    (idx : ℕ) (hidx : idx < t.leafLabels.length) (hnot : false ∉ nthLeafCode t idx hidx) :
    idx + 1 = t.leafLabels.length := by
  induction t generalizing idx with
  | leaf _ => rw [BinaryTreeShape.leafLabels_leaf, List.length_singleton] at hidx ⊢; omega
  | branch l r _ ihr =>
    simp only [nthLeafCode] at hnot; split_ifs at hnot with hlt
    · exact False.elim (hnot List.mem_cons_self)
    · have hr := ihr (idx - l.leafLabels.length) _ (fun hm ↦ hnot (List.mem_cons_of_mem true hm))
      rw [BinaryTreeShape.leafLabels_branch, List.length_append]; omega

private theorem exists_subtrees_take_leafLabels {α : Type u} (t : BinaryTreeShape α) (idx : ℕ)
    (hidx : idx < t.leafLabels.length) :
    ∃ (m : ℕ) (p : Fin m → List Bool) (sub : Fin m → BinaryTreeShape α),
      m ≤ 1 + codeHeight (nthLeafCode t idx hidx) ∧
      (∀ i, subtreeAt t (p i) = some (sub i)) ∧
      ∀ a : α, a ∈ t.leafLabels.take (idx + 1) ↔ ∃ i, a ∈ (sub i).leafLabels := by
  induction t generalizing idx with
  | leaf x =>
    obtain rfl : idx = 0 := by
      rw [BinaryTreeShape.leafLabels_leaf, List.length_singleton] at hidx; omega
    exact ⟨1, fun _ ↦ [], fun _ ↦ .leaf x, by simp, fun _ ↦ by simp, fun a ↦ by simp⟩
  | branch l r ihl ihr =>
    by_cases hlt : idx < l.leafLabels.length
    · obtain ⟨m, p, sub, hlen, hsub, hcov⟩ := ihl idx hlt
      refine ⟨m, fun i ↦ false :: p i, sub, ?_, fun i ↦ by simpa using hsub i, fun a ↦ ?_⟩
      · simpa [nthLeafCode, hlt, codeHeight_cons_false] using hlen
      · rw [BinaryTreeShape.leafLabels_branch, List.take_append_of_le_length (by omega), hcov a]
    · have hj : idx - l.leafLabels.length < r.leafLabels.length := by
        rw [BinaryTreeShape.leafLabels_branch, List.length_append] at hidx; omega
      by_cases hmem : false ∈ nthLeafCode r (idx - l.leafLabels.length) hj
      · obtain ⟨m, p, sub, hlen, hsub, hcov⟩ := ihr (idx - l.leafLabels.length) hj
        refine ⟨m + 1, Fin.cons [false] (fun i ↦ true :: p i), Fin.cons l sub, ?_,
          Fin.cases (by simp) (fun i ↦ by simpa using hsub i), fun a ↦ ?_⟩
        · simp only [nthLeafCode, hlt, ↓reduceDIte, codeHeight_cons_true_of_false_mem hmem]; omega
        · have heq : idx + 1 = l.leafLabels.length + (idx - l.leafLabels.length + 1) := by omega
          rw [BinaryTreeShape.leafLabels_branch, heq, List.take_append,
            List.take_of_length_le (Nat.le_add_right _ _)]
          simp only [Nat.add_sub_cancel_left, List.mem_append, hcov a, Fin.exists_fin_succ,
            Fin.cons_zero, Fin.cons_succ]
      · have hfull_r := add_one_eq_length_of_false_notMem_nthLeafCode r _ hj hmem
        have hfull : idx + 1 = (BinaryTreeShape.branch l r).leafLabels.length := by
          rw [BinaryTreeShape.leafLabels_branch, List.length_append]; omega
        exact ⟨1, fun _ ↦ [], fun _ ↦ .branch l r, by simp, fun _ ↦ by simp,
          fun a ↦ by rw [hfull, List.take_length]; simp⟩

/-- For any ordered plane tree `P` on `Fin n` and any leaf `ℓ : Fin n`, the initial interval
`Set.Iic ℓ` is a union of at most `1 + planeLeafHeight P hP.isPlaneTreeOn ℓ` descendant leaf sets
of `P` (`main.tex` lines 874–1034). -/
theorem prefix_covered_by_descendantLeaves_via_height {n : ℕ} (P : BinaryTreeShape (Fin n))
    (hP : IsOrderedPlaneTree n P) (ℓ : Fin n) :
    ∃ (m : ℕ) (v : Fin m → (planeToFullBinaryTree P hP.isPlaneTreeOn).Vertex),
      m ≤ 1 + planeLeafHeight P hP.isPlaneTreeOn ℓ ∧
        Set.Iic ℓ =
          ⋃ i : Fin m, (planeToFullBinaryTree P hP.isPlaneTreeOn).descendantLeaves (v i) := by
  have hlen : P.leafLabels.length = n := by
    rw [(isOrderedPlaneTree_iff P).mp hP, List.length_ofFn]
  have hidx : ℓ.1 < P.leafLabels.length := by rw [hlen]; exact ℓ.2
  obtain ⟨m, p, sub, hm, hsub, hcov⟩ := exists_subtrees_take_leafLabels P ℓ.1 hidx
  have hget : P.leafLabels[ℓ.1] = ℓ := by simp [(isOrderedPlaneTree_iff P).mp hP]
  have haddr : planeLeafAddress P hP.isPlaneTreeOn ℓ = nthLeafCode P ℓ.1 hidx := by
    rw [planeLeafAddress_eq_iff, subtreeAt_nthLeafCode, hget]
  let v : Fin m → (planeToFullBinaryTree P hP.isPlaneTreeOn).Vertex := fun i ↦
    Classical.choose (exists_planeVertex_of_subtreeAt P hP.isPlaneTreeOn (p i) (hsub i))
  refine ⟨m, v, by rw [planeLeafHeight_def, haddr]; exact hm, Set.ext fun x ↦ ?_⟩
  rw [Set.mem_Iic, Set.mem_iUnion]
  have hxtake : x ≤ ℓ ↔ x ∈ P.leafLabels.take (ℓ.1 + 1) := by
    rw [(isOrderedPlaneTree_iff P).mp hP, Fin.le_def]
    refine ⟨fun hxle ↦ ?_, fun hxmem ↦ ?_⟩
    · have hlt_take : x.1 < ((List.ofFn (id : Fin n → Fin n)).take (ℓ.1 + 1)).length := by
        rw [List.length_take, List.length_ofFn]; omega
      have hgx : ((List.ofFn (id : Fin n → Fin n)).take (ℓ.1 + 1))[x.1] = x := by simp
      exact hgx ▸ List.getElem_mem hlt_take
    · obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hxmem
      rw [List.length_take, List.length_ofFn] at hk
      simp only [List.getElem_take, List.getElem_ofFn, id_eq] at hgk
      subst hgk; change k ≤ ℓ.1; omega
  rw [hxtake, hcov x]
  refine exists_congr fun i ↦ ?_
  have hv : planeVertexCode (v i) = p i :=
    Classical.choose_spec (exists_planeVertex_of_subtreeAt P hP.isPlaneTreeOn (p i) (hsub i))
  rw [descendantLeaves_planeToFullBinaryTree_eq (v i) (hv.symm ▸ hsub i), Set.mem_ofPred_eq]

/-! ### 4. Dual Suffix Bound via Mirror Trees and Symmetric Train-Track Cover -/

private theorem subtreeAt_mirrorPlaneTree_map_not {α : Type u} (t : BinaryTreeShape α)
    (p : List Bool) :
    subtreeAt (mirrorPlaneTree t) (p.map (!·)) = (subtreeAt t p).map mirrorPlaneTree := by
  induction t generalizing p with
  | leaf _ => cases p <;> simp
  | branch _ _ ihl ihr => cases p with | nil => simp | cons b _ => cases b <;> simp [ihl, ihr]

private theorem isOrderedPlaneTree_map_rev_mirror {n : ℕ} {P : BinaryTreeShape (Fin n)}
    (hP : IsOrderedPlaneTree n P) :
    IsOrderedPlaneTree n (mapBinaryTreeShape Fin.rev (mirrorPlaneTree P)) := by
  rw [isOrderedPlaneTree_iff, leafLabels_mapBinaryTreeShape, leafLabels_mirrorPlaneTree,
    (isOrderedPlaneTree_iff P).mp hP]
  refine List.ext_getElem (by simp) fun i _ h2 ↦ ?_
  simp only [List.length_ofFn] at h2
  simp only [List.getElem_map, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn, id_eq]
  ext; simp [Fin.val_rev]; omega

private theorem exists_orig_vertex_of_mirror_vertex {n : ℕ} {P : BinaryTreeShape (Fin n)}
    (hP : IsOrderedPlaneTree n P)
    (v' : (planeToFullBinaryTree (mapBinaryTreeShape Fin.rev (mirrorPlaneTree P))
      (isOrderedPlaneTree_map_rev_mirror hP).isPlaneTreeOn).Vertex) :
    ∃ v : (planeToFullBinaryTree P hP.isPlaneTreeOn).Vertex, ∀ x : Fin n,
      Fin.rev x ∈ (planeToFullBinaryTree (mapBinaryTreeShape Fin.rev (mirrorPlaneTree P))
        (isOrderedPlaneTree_map_rev_mirror hP).isPlaneTreeOn).descendantLeaves v' ↔
        x ∈ (planeToFullBinaryTree P hP.isPlaneTreeOn).descendantLeaves v := by
  have hinv : ∀ q : List Bool, (q.map (!·)).map (!·) = q := fun q ↦ by
    rw [List.map_map]; convert List.map_id q; ext b; cases b <;> rfl
  let p := (planeVertexCode v').map (!·)
  have hsome' := isSome_subtreeAt_planeVertexCode v'
  change (subtreeAt (mapBinaryTreeShape Fin.rev (mirrorPlaneTree P)) _).isSome at hsome'
  rw [← hinv (planeVertexCode v'), subtreeAt_mapBinaryTreeShape,
    subtreeAt_mirrorPlaneTree_map_not] at hsome'
  cases hsub : subtreeAt P p with
  | none => rw [hsub] at hsome'; simp at hsome'
  | some sub =>
    obtain ⟨v, hv⟩ := exists_planeVertex_of_subtreeAt P hP.isPlaneTreeOn p hsub
    have hsub' : subtreeAt (mapBinaryTreeShape Fin.rev (mirrorPlaneTree P)) (planeVertexCode v') =
        some (mapBinaryTreeShape Fin.rev (mirrorPlaneTree sub)) := by
      conv_lhs => rw [← hinv (planeVertexCode v')]
      rw [subtreeAt_mapBinaryTreeShape, subtreeAt_mirrorPlaneTree_map_not, hsub]; simp
    refine ⟨v, fun x ↦ ?_⟩
    rw [descendantLeaves_planeToFullBinaryTree_eq v' hsub',
      descendantLeaves_planeToFullBinaryTree_eq v (hv.symm ▸ hsub), Set.mem_ofPred_eq,
      Set.mem_ofPred_eq, leafLabels_mapBinaryTreeShape, leafLabels_mirrorPlaneTree, List.mem_map]
    exact ⟨by rintro ⟨y, hy, hyrev⟩; cases Fin.rev_injective hyrev; exact List.mem_reverse.mp hy,
      fun hx ↦ ⟨x, List.mem_reverse.mpr hx, rfl⟩⟩

/-- Dual version of the height cover: for any ordered plane tree `P` on `Fin n` and any leaf
`ℓ : Fin n`, the terminal interval `Set.Ici ℓ` is a union of at most
`1 + planeLeafDualHeight P hP.isPlaneTreeOn ℓ` descendant leaf sets of `P`
(`main.tex` lines 1054–1057). -/
theorem suffix_covered_by_descendantLeaves_via_dualHeight {n : ℕ} (P : BinaryTreeShape (Fin n))
    (hP : IsOrderedPlaneTree n P) (ℓ : Fin n) :
    ∃ (m : ℕ) (v : Fin m → (planeToFullBinaryTree P hP.isPlaneTreeOn).Vertex),
      m ≤ 1 + planeLeafDualHeight P hP.isPlaneTreeOn ℓ ∧
        Set.Ici ℓ =
          ⋃ i : Fin m, (planeToFullBinaryTree P hP.isPlaneTreeOn).descendantLeaves (v i) := by
  let P' := mapBinaryTreeShape Fin.rev (mirrorPlaneTree P)
  have hP' : IsOrderedPlaneTree n P' := isOrderedPlaneTree_map_rev_mirror hP
  obtain ⟨m, v', hm, hcov⟩ := prefix_covered_by_descendantLeaves_via_height P' hP' (Fin.rev ℓ)
  have haddr : planeLeafAddress P' hP'.isPlaneTreeOn (Fin.rev ℓ) =
      (planeLeafAddress P hP.isPlaneTreeOn ℓ).map (!·) := by
    rw [planeLeafAddress_eq_iff]
    change subtreeAt (mapBinaryTreeShape Fin.rev (mirrorPlaneTree P)) _ = _
    rw [subtreeAt_mapBinaryTreeShape, subtreeAt_mirrorPlaneTree_map_not, subtreeAt_planeLeafAddress]
    simp
  have hheight : planeLeafHeight P' hP'.isPlaneTreeOn (Fin.rev ℓ) =
      planeLeafDualHeight P hP.isPlaneTreeOn ℓ := by
    rw [planeLeafHeight_def, haddr, planeLeafDualHeight_def, dualCodeHeight_def]
  have hex := fun i ↦ exists_orig_vertex_of_mirror_vertex hP (v' i)
  refine ⟨m, fun i ↦ Classical.choose (hex i), hheight ▸ hm, Set.ext fun x ↦ ?_⟩
  rw [show (x ∈ Set.Ici ℓ) ↔ Fin.rev x ∈ Set.Iic (Fin.rev ℓ) by
      simp only [Set.mem_Ici, Set.mem_Iic, Fin.rev_le_rev],
    hcov, Set.mem_iUnion, Set.mem_iUnion]
  exact exists_congr fun i ↦ Classical.choose_spec (hex i) x

/-- Symmetric maximum height `max_{0 ≤ ℓ < n - 1} min(h_ℓ, h^*_{ℓ+1})` of an ordered plane tree `P`
on `Fin n` (`main.tex` line 1045; equals `0` when `n ≤ 1`). -/
noncomputable def symmetricHeightMax (n : ℕ) (P : BinaryTreeShape (Fin n))
    (hP : IsOrderedPlaneTree n P) : ℕ :=
  Finset.univ.sup fun i : Fin (n - 1) ↦
    min (planeLeafHeight P hP.isPlaneTreeOn ⟨i.1, by omega⟩)
      (planeLeafDualHeight P hP.isPlaneTreeOn ⟨i.1 + 1, by omega⟩)

theorem symmetricHeightMax_def (n : ℕ) (P : BinaryTreeShape (Fin n))
    (hP : IsOrderedPlaneTree n P) :
    symmetricHeightMax n P hP =
      Finset.univ.sup fun i : Fin (n - 1) ↦
        min (planeLeafHeight P hP.isPlaneTreeOn ⟨i.1, by omega⟩)
          (planeLeafDualHeight P hP.isPlaneTreeOn ⟨i.1 + 1, by omega⟩) := by rfl

/-- Pointwise upper bound `min(h_ℓ, h^*_{ℓ+1}) ≤ symmetricHeightMax n P hP` for `ℓ + 1 < n`. -/
theorem min_height_dualHeight_le_symmetricHeightMax {n : ℕ} (P : BinaryTreeShape (Fin n))
    (hP : IsOrderedPlaneTree n P) (ℓ : Fin n) (hℓ : ℓ.1 + 1 < n) :
    min (planeLeafHeight P hP.isPlaneTreeOn ℓ)
        (planeLeafDualHeight P hP.isPlaneTreeOn ⟨ℓ.1 + 1, hℓ⟩) ≤
      symmetricHeightMax n P hP := by
  let idx : Fin (n - 1) := ⟨ℓ.1, by omega⟩
  simpa [symmetricHeightMax, idx] using Finset.le_sup (f := fun i : Fin (n - 1) ↦
    min (planeLeafHeight P hP.isPlaneTreeOn ⟨i.1, by omega⟩)
      (planeLeafDualHeight P hP.isPlaneTreeOn ⟨i.1 + 1, by omega⟩)) (Finset.mem_univ idx)

/-- Combinatorial core of the symmetric height containment bound: for every ordered plane tree `P`
on `Fin n` (`0 < n`) and every vertex `w` of `trainTrackTree n hn`, either `↓w` or `↑w` is a union
of at most `1 + symmetricHeightMax n P hP` sets in `DOAD(P)` (`main.tex` lines 1042–1057). -/
theorem tt_doad_covered_via_symmetric_heights {n : ℕ} (hn : 0 < n) (P : BinaryTreeShape (Fin n))
    (hP : IsOrderedPlaneTree n P) (w : (trainTrackTree n hn).Vertex) :
    ∃ (m : ℕ) (S : Fin m → Set (Fin n)),
      m ≤ 1 + symmetricHeightMax n P hP ∧
      (∀ i, S i ∈ (planeToFullBinaryTree P hP.isPlaneTreeOn).doadSets) ∧
      ((trainTrackTree n hn).descendantLeaves w = ⋃ i, S i ∨
        (trainTrackTree n hn).antiDescendantLeaves w = ⋃ i, S i) := by
  let TT := trainTrackTree n hn
  let TP := planeToFullBinaryTree P hP.isPlaneTreeOn
  rcases Finset.mem_union.mp (TT.nodes_union_leafVertices ▸ Finset.mem_univ w) with hnode | hleaf
  · obtain ⟨ℓ, _, hdesc⟩ := exists_iic_of_mem_nodes_trainTrackTree hn hnode
    by_cases hlt : ℓ.1 + 1 < n
    · have hmin := min_height_dualHeight_le_symmetricHeightMax P hP ℓ hlt
      by_cases hcmp : planeLeafHeight P hP.isPlaneTreeOn ℓ ≤
          planeLeafDualHeight P hP.isPlaneTreeOn ⟨ℓ.1 + 1, hlt⟩
      · obtain ⟨m, v, hm, hcov⟩ := prefix_covered_by_descendantLeaves_via_height P hP ℓ
        have hle : planeLeafHeight P hP.isPlaneTreeOn ℓ ≤ symmetricHeightMax n P hP := by
          simpa [Nat.min_eq_left hcmp] using hmin
        exact ⟨m, fun i ↦ TP.descendantLeaves (v i), by omega,
          fun i ↦ TP.descendantLeaves_mem_doadSets (v i), Or.inl (hdesc.trans hcov)⟩
      · obtain ⟨m, v, hm, hcov⟩ :=
          suffix_covered_by_descendantLeaves_via_dualHeight P hP ⟨ℓ.1 + 1, hlt⟩
        have hle : planeLeafDualHeight P hP.isPlaneTreeOn ⟨ℓ.1 + 1, hlt⟩ ≤
            symmetricHeightMax n P hP := by
          simpa [Nat.min_eq_right (Nat.le_of_not_le hcmp)] using hmin
        have hanti : TT.antiDescendantLeaves w = Set.Ici ⟨ℓ.1 + 1, hlt⟩ := by
          rw [TT.antiDescendantLeaves_def, hdesc, compl_iic_eq_ici hlt]
        exact ⟨m, fun i ↦ TP.descendantLeaves (v i), by omega,
          fun i ↦ TP.descendantLeaves_mem_doadSets (v i), Or.inr (hanti.trans hcov)⟩
    · refine ⟨1, fun _ ↦ TP.descendantLeaves TP.root, by omega,
        fun _ ↦ TP.descendantLeaves_mem_doadSets TP.root, Or.inl ?_⟩
      rw [hdesc, iic_eq_univ_of_not_lt hlt, TP.descendantLeaves_root]; ext x; simp
  · obtain ⟨ℓ, rfl⟩ := exists_eq_leafVertex_of_mem_leafVertices TT hleaf
    refine ⟨1, fun _ ↦ {ℓ}, by omega, fun _ ↦ TP.singleton_mem_doadSets ℓ, Or.inl ?_⟩
    rw [TT.descendantLeaves_leafVertex]; ext x; simp

/-! ### 5. Binary-Expansion Height Bound for Hierarchical Trees -/

private def hierarchicalLeafCode : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, m =>
      if m < 2 ^ k then false :: hierarchicalLeafCode k m
      else true :: hierarchicalLeafCode k (m - 2 ^ k)

@[simp]
private theorem hierarchicalLeafCode_zero (m : ℕ) : hierarchicalLeafCode 0 m = [] := rfl

private theorem hierarchicalLeafCode_succ_lt {k m : ℕ} (h : m < 2 ^ k) :
    hierarchicalLeafCode (k + 1) m = false :: hierarchicalLeafCode k m := by
  simp [hierarchicalLeafCode, h]

private theorem hierarchicalLeafCode_succ_ge {k m : ℕ} (h : ¬ m < 2 ^ k) :
    hierarchicalLeafCode (k + 1) m = true :: hierarchicalLeafCode k (m - 2 ^ k) := by
  simp [hierarchicalLeafCode, h]

private theorem subtreeAt_hierarchicalLeafCode (k : ℕ) (ℓ : Fin (2 ^ k)) :
    subtreeAt (hierarchicalPlaneTree k) (hierarchicalLeafCode k ℓ.1) = some (.leaf ℓ) := by
  induction k with
  | zero => obtain rfl : ℓ = ⟨0, by decide⟩ := Fin.ext (by omega); simp
  | succ k ih =>
    rw [hierarchicalPlaneTree_succ]
    by_cases hlt : ℓ.1 < 2 ^ k
    · rw [hierarchicalLeafCode_succ_lt hlt, subtreeAt_branch_false, subtreeAt_mapBinaryTreeShape,
        ih ⟨ℓ.1, hlt⟩]; simp
    · have hr : ℓ.1 - 2 ^ k < 2 ^ k := by
        have hlt2 := ℓ.2; have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by omega
        omega
      rw [hierarchicalLeafCode_succ_ge hlt, subtreeAt_branch_true, subtreeAt_mapBinaryTreeShape,
        ih ⟨ℓ.1 - 2 ^ k, hr⟩]
      simp only [Option.map_some, mapBinaryTreeShape_leaf, Option.some.injEq,
        BinaryTreeShape.leaf.injEq]
      ext; dsimp only; omega

private theorem true_notMem_hierarchicalLeafCode_zero (k : ℕ) :
    true ∉ hierarchicalLeafCode k 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hierarchicalLeafCode_succ_lt (Nat.two_pow_pos k)]
    exact fun hm ↦ (List.mem_cons.mp hm).elim Bool.noConfusion ih

private theorem false_notMem_hierarchicalLeafCode_last (k : ℕ) :
    false ∉ hierarchicalLeafCode k (2 ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by omega
    rw [hierarchicalLeafCode_succ_ge (by omega), show 2 ^ (k + 1) - 1 - 2 ^ k = 2 ^ k - 1 by omega]
    exact fun hm ↦ (List.mem_cons.mp hm).elim Bool.noConfusion ih

private theorem codeHeight_add_dualCodeHeight_hierarchicalLeafCode_le :
    ∀ (k m : ℕ), m + 1 < 2 ^ k →
      codeHeight (hierarchicalLeafCode k m) +
        dualCodeHeight (hierarchicalLeafCode k (m + 1)) ≤ k - 1
  | 0, _, hm => by omega
  | k + 1, m, hm => by
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by omega
    by_cases h1 : m + 1 < 2 ^ k
    · have hk1 : 1 ≤ k := by cases k with | zero => simp at h1 | succ _ => omega
      have ih := codeHeight_add_dualCodeHeight_hierarchicalLeafCode_le k m h1
      have hdual := dualCodeHeight_cons_false_le (hierarchicalLeafCode k (m + 1))
      rw [hierarchicalLeafCode_succ_lt (by omega), codeHeight_cons_false,
        hierarchicalLeafCode_succ_lt h1]; omega
    · by_cases h2 : m + 1 = 2 ^ k
      · rw [hierarchicalLeafCode_succ_lt (by omega), codeHeight_cons_false,
          hierarchicalLeafCode_succ_ge h1, dualCodeHeight_cons_true,
          show m = 2 ^ k - 1 by omega, show 2 ^ k - 1 + 1 - 2 ^ k = 0 by omega,
          codeHeight_eq_zero_of_false_notMem (false_notMem_hierarchicalLeafCode_last k),
          dualCodeHeight_eq_zero_of_true_notMem (true_notMem_hierarchicalLeafCode_zero k)]; omega
      · have hj : (m - 2 ^ k) + 1 < 2 ^ k := by omega
        have hk1 : 1 ≤ k := by cases k with | zero => simp at hj | succ _ => omega
        have ih := codeHeight_add_dualCodeHeight_hierarchicalLeafCode_le k (m - 2 ^ k) hj
        have hcode := codeHeight_cons_true_le (hierarchicalLeafCode k (m - 2 ^ k))
        rw [hierarchicalLeafCode_succ_ge (by omega), hierarchicalLeafCode_succ_ge h1,
          dualCodeHeight_cons_true, show m + 1 - 2 ^ k = (m - 2 ^ k) + 1 by omega]; omega

/-- In the hierarchical plane tree `H𝒯_k`, consecutive leaves `ℓ` and `ℓ + 1` satisfy
`h_ℓ + h^*_{ℓ+1} ≤ k - 1` (`main.tex` line 1070). -/
theorem height_add_dualHeight_succ_hierarchicalPlaneTree_le {k : ℕ} (ℓ : Fin (2 ^ k))
    (hℓ : ℓ.1 + 1 < 2 ^ k) :
    planeLeafHeight (hierarchicalPlaneTree k)
        (isOrderedPlaneTree_hierarchicalPlaneTree k).isPlaneTreeOn ℓ +
      planeLeafDualHeight (hierarchicalPlaneTree k)
        (isOrderedPlaneTree_hierarchicalPlaneTree k).isPlaneTreeOn ⟨ℓ.1 + 1, hℓ⟩ ≤ k - 1 := by
  let hP := (isOrderedPlaneTree_hierarchicalPlaneTree k).isPlaneTreeOn
  have h1 := (planeLeafAddress_eq_iff (hierarchicalPlaneTree k) hP ℓ _).mpr
    (subtreeAt_hierarchicalLeafCode k ℓ)
  have h2 := (planeLeafAddress_eq_iff (hierarchicalPlaneTree k) hP ⟨ℓ.1 + 1, hℓ⟩ _).mpr
    (subtreeAt_hierarchicalLeafCode k ⟨ℓ.1 + 1, hℓ⟩)
  rw [planeLeafHeight_def, planeLeafDualHeight_def, h1, h2]
  exact codeHeight_add_dualCodeHeight_hierarchicalLeafCode_le k ℓ.1 hℓ

/-- In `H𝒯_k`, `min(h_ℓ, h^*_{ℓ+1}) ≤ (k - 1) / 2` for every leaf `ℓ` with `ℓ + 1 < 2 ^ k`
(`main.tex` lines 1070–1071). -/
theorem min_height_dualHeight_hierarchicalPlaneTree_le {k : ℕ} (ℓ : Fin (2 ^ k))
    (hℓ : ℓ.1 + 1 < 2 ^ k) :
    min
      (planeLeafHeight (hierarchicalPlaneTree k)
        (isOrderedPlaneTree_hierarchicalPlaneTree k).isPlaneTreeOn ℓ)
      (planeLeafDualHeight (hierarchicalPlaneTree k)
        (isOrderedPlaneTree_hierarchicalPlaneTree k).isPlaneTreeOn ⟨ℓ.1 + 1, hℓ⟩) ≤
      (k - 1) / 2 := by
  have hsum := height_add_dualHeight_succ_hierarchicalPlaneTree_le ℓ hℓ; omega

/-- For `k ≥ 1`, `1 + symmetricHeightMax` for `H𝒯_k` is at most `(k + 1) / 2` (`⌈k / 2⌉` in `ℕ`)
(`main.tex` lines 1059–1072). -/
theorem one_add_symmetricHeightMax_hierarchicalPlaneTree_le {k : ℕ} (hk : 1 ≤ k) :
    1 + symmetricHeightMax (2 ^ k) (hierarchicalPlaneTree k)
      (isOrderedPlaneTree_hierarchicalPlaneTree k) ≤ (k + 1) / 2 := by
  have hsup : symmetricHeightMax (2 ^ k) (hierarchicalPlaneTree k)
      (isOrderedPlaneTree_hierarchicalPlaneTree k) ≤ (k - 1) / 2 := by
    rw [symmetricHeightMax_def]
    refine Finset.sup_le fun i _ ↦ ?_
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hi := i.2
    exact min_height_dualHeight_hierarchicalPlaneTree_le ⟨i.1, by omega⟩ (by dsimp only; omega)
  omega

/-- Every vertex `w` of `trainTrackTree (2 ^ k)` (`k ≥ 1`) has either `↓w` or `↑w` covered by at
most `(k + 1) / 2` DOAD sets of `hierarchicalTree k` (`main.tex` lines 1059–1072). -/
theorem tt_doad_covered_by_hierarchicalTree {k : ℕ} (hk : 1 ≤ k)
    (w : (trainTrackTree (2 ^ k) (Nat.two_pow_pos k)).Vertex) :
    ∃ (m : ℕ) (S : Fin m → Set (Fin (2 ^ k))),
      m ≤ (k + 1) / 2 ∧
      (∀ i, S i ∈ (hierarchicalTree k).doadSets) ∧
      ((trainTrackTree (2 ^ k) (Nat.two_pow_pos k)).descendantLeaves w = ⋃ i, S i ∨
        (trainTrackTree (2 ^ k) (Nat.two_pow_pos k)).antiDescendantLeaves w = ⋃ i, S i) := by
  obtain ⟨m, S, hm, hdoad, hcov⟩ :=
    tt_doad_covered_via_symmetric_heights (Nat.two_pow_pos k) (hierarchicalPlaneTree k)
      (isOrderedPlaneTree_hierarchicalPlaneTree k) w
  have hbound := one_add_symmetricHeightMax_hierarchicalPlaneTree_le hk
  rw [hierarchicalTree_def]
  exact ⟨m, S, le_trans hm hbound, hdoad, hcov⟩

end Papers.arxiv_2601_19805
