module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Mitsuru Funakoshi, Takuya
   Mieno, Masakazu Ishihata, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, Masayuki Takeda,
   "Online Computation of Palindromes and Suffix Trees on Tries", arXiv:2601.16485,
   https://arxiv.org/abs/2601.16485. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16485.SuffixTreeCore

/-!
# Backward-Trie Suffix Tree Update Characterizations (Section 4.2)

This module proves exact characterizations of `Trie.stNodes`, `Trie.stParent`, and `Trie.stIsMarked`
under trie leaf insertions (`stNodes_insertLeaf_unmarked`, `st_insertLeaf_split_witness`,
`stNodes_insertLeaf_marked_existing`, `stNodes_insertLeaf_split`) and trie leaf deletions
(`Trie.stLeaf_not_marked`, `Trie.stContract_not_marked`, `stNodes_deleteLeaf`)
(`main.tex:1207-1220, 1286-1293`).
-/

public section

namespace Papers.arxiv_2601_16485

section InsertionDeletionAndEulerTour

variable {α : Type} [DecidableEq α]

/-- Exact characterization of `stNodes` and `stParent` when inserting a fresh leaf `u ++ [c]`
in **Case A** (no existing node in `ST(T)` is marked by `c`). -/
theorem stNodes_insertLeaf_unmarked {T : Trie α} {u : List α} {c : α}
    (hu : u ∈ T.nodes) (hfresh : u ++ [c] ∉ T.nodes)
    (hno : ∀ z ∈ T.stNodes, ¬ T.stIsMarked z c) :
    let T' := T.insertLeaf u c hu
    let Y := backwardStr (u ++ [c])
    Y ∉ T.stNodes ∧
    T'.stNodes = insert Y T.stNodes ∧
    T'.stParent Y = some [] ∧
    ∀ q ∈ T.stNodes, T'.stParent q = T.stParent q := by
  intro T' Y
  have hY_eq : Y = some c :: backwardStr u := backwardStr_append_singleton u c
  have hY_not : Y ∉ T.stNodes := fun h ↦
    hno (backwardStr u) (T.stLeaves_subset_stNodes (Finset.mem_image.mpr ⟨u, hu, rfl⟩))
      ⟨T.stLeaves_subset_stNodes (Finset.mem_image.mpr ⟨u, hu, rfl⟩), hY_eq ▸ h⟩
  have hlcp_nil : ∀ z ∈ T.stLeaves, lcp Y z = [] := by
    intro z hz
    rw [hY_eq]
    cases z with
    | nil => rfl
    | cons a rest =>
      cases a with
      | none => exact lcp_cons_ne (by simp) _ _
      | some b =>
        by_cases hbc : c = b
        · subst hbc
          have hr := T.tail_mem_stLeaves_of_cons hz
          exact absurd ⟨T.stLeaves_subset_stNodes hr, T.stLeaves_subset_stNodes hz⟩
            (hno rest (T.stLeaves_subset_stNodes hr))
        · exact lcp_cons_ne (by simp [hbc]) _ _
  have hleaves' : T'.stLeaves = insert Y T.stLeaves := by
    simp [T', Trie.stLeaves_eq_image, Trie.insertLeaf_nodes, Y]
  have hnodes' : T'.stNodes = insert Y T.stNodes := by
    ext q
    simp only [Trie.stNodes_eq_insert_union, hleaves', Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Finset.mem_product]
    constructor
    · rintro (rfl | (rfl | hq) | ⟨⟨x, y⟩, ⟨(rfl | hx), (rfl | hy)⟩, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl hq))
      · rw [lcp_self]; exact Or.inl rfl
      · rw [hlcp_nil y hy]; exact Or.inr (Or.inl rfl)
      · rw [lcp_comm, hlcp_nil x hx]; exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨(x, y), ⟨hx, hy⟩, rfl⟩))
    · rintro (rfl | rfl | hq | ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩)
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inr hq))
      · exact Or.inr (Or.inr ⟨(x, y), ⟨Or.inr hx, Or.inr hy⟩, rfl⟩)
  refine ⟨hY_not, hnodes', ?_, ?_⟩
  · rw [Trie.stParent_eq_longestStrictPrefixIn, hnodes', longestStrictPrefixIn_eq_some_iff]
    refine ⟨Finset.mem_insert_of_mem T.nil_mem_stNodes, List.nil_prefix, by simp [hY_eq],
      fun q hq hqY hqne ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqT
    · exact absurd rfl hqne
    · cases q with
      | nil => exact List.prefix_rfl
      | cons a rest =>
        rw [hY_eq] at hqY
        rcases List.cons_prefix_cons.mp hqY with ⟨rfl, _⟩
        have hr := T.tail_mem_stNodes_of_cons hqT
        exact absurd ⟨hr, hqT⟩ (hno rest hr)
  · intro q hq
    cases q with
    | nil => rfl
    | cons a rest =>
      obtain ⟨p, hp⟩ := T.exists_stParent (u := a :: rest) (by simp)
      obtain ⟨hpT, hpq, hpne, hpmax⟩ := longestStrictPrefixIn_eq_some_iff.mp hp
      rw [hp, Trie.stParent_eq_longestStrictPrefixIn, hnodes', longestStrictPrefixIn_eq_some_iff]
      refine ⟨Finset.mem_insert_of_mem hpT, hpq, hpne, fun r hr hrq hrne ↦ ?_⟩
      rcases Finset.mem_insert.mp hr with rfl | hrT
      · exfalso
        obtain ⟨x, hx, hqx⟩ := T.exists_leaf_prefix_of_mem_stNodes hq
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
        have heq := backwardStr_prefix_iff.mp (hrq.trans hqx)
        exact hfresh (heq ▸ hw)
      · exact hpmax r hrT hrq hrne

/-- Existence and uniqueness of the deepest common ancestor `x'` of `X` with `c`-marked nodes in
`ST(T)`, and (when `¬ T.stIsMarked x' c`) of the unique shallowest `c`-marked descendant `z_top`
of `x'` (`main.tex:1208-1220`). -/
theorem st_insertLeaf_split_witness {T : Trie α} {u : List α} {c : α}
    (hu : u ∈ T.nodes) (hfresh : u ++ [c] ∉ T.nodes)
    (hex : ∃ z ∈ T.stNodes, T.stIsMarked z c) :
    let X := backwardStr u
    ∃ x' ∈ T.stNodes, x' <+: X ∧ x' ≠ X ∧
      (∃ z ∈ T.stNodes, T.stIsMarked z c ∧ lcp X z = x') ∧
      (∀ z ∈ T.stNodes, T.stIsMarked z c → lcp X z <+: x') ∧
      (¬ T.stIsMarked x' c →
        ∃ z_top ∈ T.stNodes, x' <+: z_top ∧ T.stIsMarked z_top c ∧
          ∀ z ∈ T.stNodes, x' <+: z → T.stIsMarked z c → z_top <+: z) := by
  intro X
  have hX_leaf : X ∈ T.stLeaves := Finset.mem_image.mpr ⟨u, hu, rfl⟩
  have hX_mem : X ∈ T.stNodes := T.stLeaves_subset_stNodes hX_leaf
  set M := T.stNodes.filter (fun z ↦ T.stIsMarked z c)
  have hM_ne : M.Nonempty := by
    obtain ⟨z, hz, hzm⟩ := hex
    exact ⟨z, Finset.mem_filter.mpr ⟨hz, hzm⟩⟩
  obtain ⟨z0, hz0M, hz0_max⟩ := Finset.exists_max_image M (fun z ↦ (lcp X z).length) hM_ne
  obtain ⟨hz0_mem, hz0_mk⟩ := Finset.mem_filter.mp hz0M
  set x' := lcp X z0
  have hx'_mem : x' ∈ T.stNodes := T.lcp_mem_stNodes hX_mem hz0_mem
  have hx'_pref : x' <+: X := lcp_prefix_left X z0
  have hx'_ne : x' ≠ X := by
    intro heq
    have hXz0 : X <+: z0 := heq ▸ lcp_prefix_right X z0
    obtain ⟨zL, hzL, hz0L⟩ := T.exists_leaf_prefix_of_mem_stNodes hz0_mem
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hzL
    have hw_eq : u = w := backwardStr_prefix_iff.mp (hXz0.trans hz0L)
    subst hw_eq
    have hz0_eq : z0 = X := hz0L.eq_of_length (le_antisymm hz0L.length_le hXz0.length_le)
    have hY_mem : backwardStr (u ++ [c]) ∈ T.stNodes := by
      rw [backwardStr_append_singleton]; change some c :: X ∈ T.stNodes
      rw [← hz0_eq]; exact hz0_mk.2
    obtain ⟨yL, hyL, hYL⟩ := T.exists_leaf_prefix_of_mem_stNodes hY_mem
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hyL
    have heq' := backwardStr_prefix_iff.mp hYL
    exact hfresh (heq' ▸ hw')
  have hx'_dom : ∀ z ∈ T.stNodes, T.stIsMarked z c → lcp X z <+: x' := by
    intro z hz hzm
    exact (prefix_iff_length_le_of_prefix_same (lcp_prefix_left X z) hx'_pref).mpr
      (hz0_max z (Finset.mem_filter.mpr ⟨hz, hzm⟩))
  refine ⟨x', hx'_mem, hx'_pref, hx'_ne, ⟨z0, hz0_mem, hz0_mk, rfl⟩, hx'_dom, fun hnotmk ↦ ?_⟩
  set S := M.filter (fun z ↦ x' <+: z)
  have hS_ne : S.Nonempty := ⟨z0, Finset.mem_filter.mpr ⟨hz0M, lcp_prefix_right X z0⟩⟩
  obtain ⟨z_top, hztS, hzt_min⟩ := Finset.exists_min_image S List.length hS_ne
  obtain ⟨hztM, hxt_pref⟩ := Finset.mem_filter.mp hztS
  obtain ⟨hzt_mem, hzt_mk⟩ := Finset.mem_filter.mp hztM
  refine ⟨z_top, hzt_mem, hxt_pref, hzt_mk, fun z hz hxz hzm ↦ ?_⟩
  set w := lcp z_top z
  have hw_mem : w ∈ T.stNodes := T.lcp_mem_stNodes hzt_mem hz
  have hcw_mem : some c :: w ∈ T.stNodes := by
    have h1 : some c :: w = lcp (some c :: z_top) (some c :: z) := (lcp_cons_same _ _ _).symm
    rw [h1]; exact T.lcp_mem_stNodes hzt_mk.2 hzm.2
  have hw_S : w ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hw_mem, ⟨hw_mem, hcw_mem⟩⟩,
      prefix_lcp_iff.mpr ⟨hxt_pref, hxz⟩⟩
  have hlen_le := hzt_min w hw_S
  have hw_eq : w = z_top := (lcp_prefix_left z_top z).eq_of_length
    (le_antisymm (lcp_prefix_left z_top z).length_le hlen_le)
  exact hw_eq ▸ lcp_prefix_right z_top z

/-- Exact characterization of `stNodes` and `stParent` when inserting `u ++ [c]` in **Case B1**
(`x'` is already marked by `c`, so `y' = some c :: x' ∈ T.stNodes`). -/
theorem stNodes_insertLeaf_marked_existing {T : Trie α} {u : List α} {c : α}
    (hu : u ∈ T.nodes) (hfresh : u ++ [c] ∉ T.nodes) {x' : List (Option α)}
    (hx'_pref : x' <+: backwardStr u) (hx'_mk : T.stIsMarked x' c)
    (hx'_max : ∀ z ∈ T.stNodes, T.stIsMarked z c → lcp (backwardStr u) z <+: x') :
    let T' := T.insertLeaf u c hu
    let Y := backwardStr (u ++ [c])
    Y ∉ T.stNodes ∧
    T'.stNodes = insert Y T.stNodes ∧
    T'.stParent Y = some (some c :: x') ∧
    ∀ q ∈ T.stNodes, T'.stParent q = T.stParent q := by
  intro T' Y
  have hY_eq : Y = some c :: backwardStr u := backwardStr_append_singleton u c
  have hY_not : Y ∉ T.stNodes := fun h ↦ by
    obtain ⟨yL, hyL, hYL⟩ := T.exists_leaf_prefix_of_mem_stNodes h
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hyL
    exact hfresh ((backwardStr_prefix_iff.mp hYL) ▸ hw)
  have hlcp_in : ∀ z ∈ T.stLeaves, lcp Y z ∈ T.stNodes := by
    intro z hz
    rw [hY_eq]
    cases z with
    | nil => exact T.nil_mem_stNodes
    | cons a rest =>
      cases a with
      | none => rw [lcp_cons_ne (by simp)]; exact T.nil_mem_stNodes
      | some b =>
        by_cases hbc : c = b
        · subst hbc
          have hr_leaf := T.tail_mem_stLeaves_of_cons hz
          have hr_node := T.stLeaves_subset_stNodes hr_leaf
          have h1 : lcp (backwardStr u) rest <+: x' :=
            hx'_max rest hr_node ⟨hr_node, T.stLeaves_subset_stNodes hz⟩
          have h2 : lcp (some c :: backwardStr u) (some c :: rest) =
              lcp (some c :: x') (some c :: rest) := by
            rw [lcp_cons_same, lcp_cons_same]
            congr 1
            apply List.IsPrefix.eq_of_length
            · exact prefix_lcp_iff.mpr ⟨h1, lcp_prefix_right _ _⟩
            · have h3 := (prefix_lcp_iff.mpr
                ⟨(lcp_prefix_left x' rest).trans hx'_pref, lcp_prefix_right x' rest⟩).length_le
              have h4 := (prefix_lcp_iff.mpr ⟨h1, lcp_prefix_right _ _⟩).length_le
              omega
          rw [h2]
          exact T.lcp_mem_stNodes hx'_mk.2 (T.stLeaves_subset_stNodes hz)
        · rw [lcp_cons_ne (by simp [hbc])]; exact T.nil_mem_stNodes
  have hleaves' : T'.stLeaves = insert Y T.stLeaves := by
    simp [T', Trie.stLeaves_eq_image, Trie.insertLeaf_nodes, Y]
  have hnodes' : T'.stNodes = insert Y T.stNodes := by
    ext q
    simp only [Trie.stNodes_eq_insert_union, hleaves', Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Finset.mem_product]
    constructor
    · rintro (rfl | (rfl | hq) | ⟨⟨x, y⟩, ⟨(rfl | hx), (rfl | hy)⟩, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl hq))
      · rw [lcp_self]; exact Or.inl rfl
      · exact Or.inr (by simpa [Trie.stNodes_eq_insert_union] using hlcp_in y hy)
      · rw [lcp_comm]; exact Or.inr (by simpa [Trie.stNodes_eq_insert_union] using hlcp_in x hx)
      · exact Or.inr (Or.inr (Or.inr ⟨(x, y), ⟨hx, hy⟩, rfl⟩))
    · rintro (rfl | rfl | hq | ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩)
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inr hq))
      · exact Or.inr (Or.inr ⟨(x, y), ⟨Or.inr hx, Or.inr hy⟩, rfl⟩)
  refine ⟨hY_not, hnodes', ?_, ?_⟩
  · rw [Trie.stParent_eq_longestStrictPrefixIn, hnodes', longestStrictPrefixIn_eq_some_iff]
    refine ⟨Finset.mem_insert_of_mem hx'_mk.2,
      hY_eq ▸ List.cons_prefix_cons.mpr ⟨rfl, hx'_pref⟩,
      fun h ↦ hY_not (h ▸ hx'_mk.2), fun q hq hqY hqne ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqT
    · exact absurd rfl hqne
    · cases q with
      | nil => exact List.nil_prefix
      | cons a rest =>
        rw [hY_eq] at hqY
        rcases List.cons_prefix_cons.mp hqY with ⟨rfl, hrest⟩
        have hr := T.tail_mem_stNodes_of_cons hqT
        have hdom := hx'_max rest hr ⟨hr, hqT⟩
        rw [lcp_eq_right_of_prefix hrest] at hdom
        exact List.cons_prefix_cons.mpr ⟨rfl, hdom⟩
  · intro q hq
    cases q with
    | nil => rfl
    | cons a rest =>
      obtain ⟨p, hp⟩ := T.exists_stParent (u := a :: rest) (by simp)
      obtain ⟨hpT, hpq, hpne, hpmax⟩ := longestStrictPrefixIn_eq_some_iff.mp hp
      rw [hp, Trie.stParent_eq_longestStrictPrefixIn, hnodes', longestStrictPrefixIn_eq_some_iff]
      refine ⟨Finset.mem_insert_of_mem hpT, hpq, hpne, fun r hr hrq hrne ↦ ?_⟩
      rcases Finset.mem_insert.mp hr with rfl | hrT
      · exfalso
        obtain ⟨x, hx, hqx⟩ := T.exists_leaf_prefix_of_mem_stNodes hq
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
        exact hfresh ((backwardStr_prefix_iff.mp (hrq.trans hqx)) ▸ hw)
      · exact hpmax r hrT hrq hrne

/-- Exact characterization of `stNodes` and `stParent` when inserting `u ++ [c]` in **Case B2**
(`¬ T.stIsMarked x' c`, so `y' = some c :: x'` splits the edge `(parent(w_top), w_top)` where
`w_top = some c :: z_top`). -/
theorem stNodes_insertLeaf_split {T : Trie α} {u : List α} {c : α}
    (hu : u ∈ T.nodes) (hfresh : u ++ [c] ∉ T.nodes) {x' z_top : List (Option α)}
    (hx'_mem : x' ∈ T.stNodes) (hx'_pref : x' <+: backwardStr u)
    (hx'_notmk : ¬ T.stIsMarked x' c)
    (hx'_max : ∀ z ∈ T.stNodes, T.stIsMarked z c → lcp (backwardStr u) z <+: x')
    (hzt_mem : z_top ∈ T.stNodes) (hzt_pref : x' <+: z_top) (hzt_mk : T.stIsMarked z_top c)
    (hzt_min : ∀ z ∈ T.stNodes, x' <+: z → T.stIsMarked z c → z_top <+: z) :
    let T' := T.insertLeaf u c hu
    let Y := backwardStr (u ++ [c])
    let y' := some c :: x'
    let w_top := some c :: z_top
    Y ∉ T.stNodes ∧ y' ∉ T.stNodes ∧ Y ≠ y' ∧ w_top ∈ T.stNodes ∧ w_top ≠ [] ∧
    T'.stNodes = insert Y (insert y' T.stNodes) ∧
    T'.stParent Y = some y' ∧
    T'.stParent w_top = some y' ∧
    T'.stParent y' = T.stParent w_top ∧
    ∀ q ∈ T.stNodes, q ≠ w_top → T'.stParent q = T.stParent q := by
  intro T' Y y' w_top
  have hY_eq : Y = some c :: backwardStr u := backwardStr_append_singleton u c
  have hY_not : Y ∉ T.stNodes := fun h ↦ by
    obtain ⟨yL, hyL, hYL⟩ := T.exists_leaf_prefix_of_mem_stNodes h
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hyL
    exact hfresh ((backwardStr_prefix_iff.mp hYL) ▸ hw)
  have hy'_not : y' ∉ T.stNodes := fun h ↦ hx'_notmk ⟨hx'_mem, h⟩
  have hY_ne_y' : Y ≠ y' := fun h ↦ by
    have h1 : backwardStr u = x' := by rw [hY_eq] at h; exact (List.cons.inj h).2
    have h2 : backwardStr u <+: z_top := h1 ▸ hzt_pref
    obtain ⟨zL, hzL, hzL'⟩ := T.exists_leaf_prefix_of_mem_stNodes hzt_mem
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hzL
    have heq : u = w := backwardStr_prefix_iff.mp (h2.trans hzL')
    subst heq
    have hz_eq : z_top = backwardStr u :=
      hzL'.eq_of_length (le_antisymm hzL'.length_le h2.length_le)
    exact hy'_not (by dsimp only [y']; rw [← h1, ← hz_eq]; exact hzt_mk.2)
  have hzt_ne_x' : x' ≠ z_top := fun h ↦ hx'_notmk (h ▸ hzt_mk)
  have hy'_w : y' <+: w_top := List.cons_prefix_cons.mpr ⟨rfl, hzt_pref⟩
  have hy'_ne_w : y' ≠ w_top := fun h ↦ hzt_ne_x' (List.cons.inj h).2
  have hlcp_in : ∀ z ∈ T.stLeaves, lcp Y z ∈ insert y' T.stNodes := by
    intro z hz
    rw [hY_eq]
    cases z with
    | nil => exact Finset.mem_insert_of_mem T.nil_mem_stNodes
    | cons a rest =>
      cases a with
      | none => rw [lcp_cons_ne (by simp)]; exact Finset.mem_insert_of_mem T.nil_mem_stNodes
      | some b =>
        by_cases hbc : c = b
        · subst hbc
          have hr_leaf := T.tail_mem_stLeaves_of_cons hz
          have hr_node := T.stLeaves_subset_stNodes hr_leaf
          have h1 : lcp (backwardStr u) rest <+: x' :=
            hx'_max rest hr_node ⟨hr_node, T.stLeaves_subset_stNodes hz⟩
          by_cases hEq : lcp (backwardStr u) rest = x'
          · rw [lcp_cons_same, hEq]; exact Finset.mem_insert_self _ _
          · have hlt : (lcp (backwardStr u) rest).length < x'.length :=
              length_lt_of_strict_prefix h1 hEq
            have h2 : lcp (backwardStr u) rest = lcp z_top rest := by
              have h3 : lcp (backwardStr u) rest <+: z_top := h1.trans hzt_pref
              have h4 : lcp (backwardStr u) rest <+: lcp z_top rest :=
                prefix_lcp_iff.mpr ⟨h3, lcp_prefix_right _ _⟩
              have h5 : lcp z_top rest <+: lcp (backwardStr u) rest := by
                rcases prefix_total_of_prefix_same h3 (lcp_prefix_left z_top rest) with h | h
                · have h6 : lcp z_top rest <+: z_top := lcp_prefix_left z_top rest
                  rcases prefix_total_of_prefix_same hzt_pref h6 with hxz | hzx
                  · exfalso
                    have h7 : x' <+: lcp (backwardStr u) rest :=
                      prefix_lcp_iff.mpr ⟨hx'_pref, hxz.trans (lcp_prefix_right z_top rest)⟩
                    have := h7.length_le; omega
                  · exact prefix_lcp_iff.mpr ⟨hzx.trans hx'_pref, lcp_prefix_right z_top rest⟩
                · exact h
              exact h4.eq_of_length (le_antisymm h4.length_le h5.length_le)
            rw [lcp_cons_same, h2, ← lcp_cons_same]
            exact Finset.mem_insert_of_mem
              (T.lcp_mem_stNodes hzt_mk.2 (T.stLeaves_subset_stNodes hz))
        · rw [lcp_cons_ne (by simp [hbc])]; exact Finset.mem_insert_of_mem T.nil_mem_stNodes
  have hy'_is_lcp : ∃ z ∈ T.stLeaves, lcp Y z = y' := by
    obtain ⟨zL, hzL, hztL⟩ := T.exists_leaf_prefix_of_mem_stNodes hzt_mk.2
    refine ⟨zL, hzL, ?_⟩
    cases zL with
    | nil => simp at hztL
    | cons a rest =>
      rcases List.cons_prefix_cons.mp hztL with ⟨rfl, hrest⟩
      have hr := T.tail_mem_stLeaves_of_cons hzL
      have hdom := hx'_max rest (T.stLeaves_subset_stNodes hr)
        ⟨T.stLeaves_subset_stNodes hr, T.stLeaves_subset_stNodes hzL⟩
      have hge : x' <+: lcp (backwardStr u) rest :=
        prefix_lcp_iff.mpr ⟨hx'_pref, hzt_pref.trans hrest⟩
      have heq : lcp (backwardStr u) rest = x' :=
        hdom.eq_of_length (le_antisymm hdom.length_le hge.length_le)
      rw [hY_eq, lcp_cons_same, heq]
  have hleaves' : T'.stLeaves = insert Y T.stLeaves := by
    simp [T', Trie.stLeaves_eq_image, Trie.insertLeaf_nodes, Y]
  have hnodes' : T'.stNodes = insert Y (insert y' T.stNodes) := by
    ext q
    simp only [Trie.stNodes_eq_insert_union, hleaves', Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Finset.mem_product]
    constructor
    · rintro (rfl | (rfl | hq) | ⟨⟨x, y⟩, ⟨(rfl | hx), (rfl | hy)⟩, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl hq)))
      · rw [lcp_self]; exact Or.inl rfl
      · have hm := hlcp_in y hy
        rcases Finset.mem_insert.mp hm with h1 | h2
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (by simpa [Trie.stNodes_eq_insert_union] using h2))
      · rw [lcp_comm]
        have hm := hlcp_in x hx
        rcases Finset.mem_insert.mp hm with h1 | h2
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (by simpa [Trie.stNodes_eq_insert_union] using h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(x, y), ⟨hx, hy⟩, rfl⟩)))
    · rintro (rfl | rfl | rfl | hq | ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩)
      · exact Or.inr (Or.inl (Or.inl rfl))
      · obtain ⟨z, hz, hlcp⟩ := hy'_is_lcp
        exact Or.inr (Or.inr ⟨(Y, z), ⟨Or.inl rfl, Or.inr hz⟩, hlcp⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inr hq))
      · exact Or.inr (Or.inr ⟨(x, y), ⟨Or.inr hx, Or.inr hy⟩, rfl⟩)
  have hno_between : ∀ r ∈ T.stNodes, r <+: w_top → r ≠ w_top → r <+: y' ∧ r ≠ y' := by
    intro r hr hrw hrne
    have hr_ne_y' : r ≠ y' := fun h ↦ hy'_not (h ▸ hr)
    refine ⟨?_, hr_ne_y'⟩
    cases r with
    | nil => exact List.nil_prefix
    | cons a rest =>
      rcases List.cons_prefix_cons.mp hrw with ⟨rfl, hrest⟩
      have hrest_mem := T.tail_mem_stNodes_of_cons hr
      rcases prefix_total_of_prefix_same hrest hzt_pref with h | h
      · exact List.cons_prefix_cons.mpr ⟨rfl, h⟩
      · have hz_r : z_top <+: rest := hzt_min rest hrest_mem h ⟨hrest_mem, hr⟩
        have heq : rest = z_top := hrest.eq_of_length (le_antisymm hrest.length_le hz_r.length_le)
        exact absurd (by rw [heq]) hrne
  refine ⟨hY_not, hy'_not, hY_ne_y', hzt_mk.2, by simp [w_top], hnodes', ?_, ?_, ?_, ?_⟩
  · rw [Trie.stParent_eq_longestStrictPrefixIn, hnodes', longestStrictPrefixIn_eq_some_iff]
    refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      hY_eq ▸ List.cons_prefix_cons.mpr ⟨rfl, hx'_pref⟩, hY_ne_y'.symm, fun q hq hqY hqne ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hq1
    · exact absurd rfl hqne
    · rcases Finset.mem_insert.mp hq1 with rfl | hqT
      · exact List.prefix_rfl
      · cases q with
        | nil => exact List.nil_prefix
        | cons a rest =>
          rw [hY_eq] at hqY
          rcases List.cons_prefix_cons.mp hqY with ⟨rfl, hrest⟩
          have hr := T.tail_mem_stNodes_of_cons hqT
          have hdom := hx'_max rest hr ⟨hr, hqT⟩
          rw [lcp_eq_right_of_prefix hrest] at hdom
          exact List.cons_prefix_cons.mpr ⟨rfl, hdom⟩
  · rw [Trie.stParent_eq_longestStrictPrefixIn, hnodes', longestStrictPrefixIn_eq_some_iff]
    refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hy'_w, hy'_ne_w,
      fun q hq hqw hqne ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hq1
    · exfalso
      obtain ⟨x, hx, hwx⟩ := T.exists_leaf_prefix_of_mem_stNodes hzt_mk.2
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      exact hfresh ((backwardStr_prefix_iff.mp (hqw.trans hwx)) ▸ hw)
    · rcases Finset.mem_insert.mp hq1 with rfl | hqT
      · exact List.prefix_rfl
      · exact (hno_between q hqT hqw hqne).1
  · obtain ⟨p, hp⟩ := T.exists_stParent (u := w_top) (by simp [w_top])
    obtain ⟨hpT, hpw, hpne, hpmax⟩ := longestStrictPrefixIn_eq_some_iff.mp hp
    have hpy' := hno_between p hpT hpw hpne
    rw [hp, Trie.stParent_eq_longestStrictPrefixIn, hnodes', longestStrictPrefixIn_eq_some_iff]
    refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpT), hpy'.1, hpy'.2,
      fun q hq hqy' hqne ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hq1
    · exfalso
      have hy'Y : y' <+: Y := hY_eq ▸ List.cons_prefix_cons.mpr ⟨rfl, hx'_pref⟩
      exact hY_ne_y' (hqy'.eq_of_length (le_antisymm hqy'.length_le hy'Y.length_le))
    · rcases Finset.mem_insert.mp hq1 with rfl | hqT
      · exact absurd rfl hqne
      · refine hpmax q hqT (hqy'.trans hy'_w) (fun h ↦ ?_)
        rw [h] at hqy'
        exact hqne (h.trans (hy'_w.eq_of_length (le_antisymm hy'_w.length_le hqy'.length_le)).symm)
  · intro q hq hqne_w
    cases q with
    | nil => rfl
    | cons a rest =>
      obtain ⟨p, hp⟩ := T.exists_stParent (u := a :: rest) (by simp)
      obtain ⟨hpT, hpq, hpne, hpmax⟩ := longestStrictPrefixIn_eq_some_iff.mp hp
      rw [hp, Trie.stParent_eq_longestStrictPrefixIn, hnodes', longestStrictPrefixIn_eq_some_iff]
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpT), hpq, hpne,
        fun r hr hrq hrne ↦ ?_⟩
      rcases Finset.mem_insert.mp hr with rfl | hr1
      · exfalso
        obtain ⟨x, hx, hqx⟩ := T.exists_leaf_prefix_of_mem_stNodes hq
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
        exact hfresh ((backwardStr_prefix_iff.mp (hrq.trans hqx)) ▸ hw)
      · rcases Finset.mem_insert.mp hr1 with rfl | hrT
        · rcases List.cons_prefix_cons.mp hrq with ⟨rfl, hrest⟩
          have hr_mem := T.tail_mem_stNodes_of_cons hq
          have hz_r : z_top <+: rest := hzt_min rest hr_mem hrest ⟨hr_mem, hq⟩
          have hwq : w_top <+: some c :: rest := List.cons_prefix_cons.mpr ⟨rfl, hz_r⟩
          exact hy'_w.trans (hpmax w_top hzt_mk.2 hwq hqne_w.symm)
        · exact hpmax r hrT hrq hrne

/-- A trie leaf `v` (`T.IsLeaf v`) has its suffix-tree leaf `backwardStr v` unmarked by every
character `b : α`. -/
theorem Trie.stLeaf_not_marked {T : Trie α} {v : List α} (hv : T.IsLeaf v) (b : α) :
    ¬ T.stIsMarked (backwardStr v) b := by
  intro hm
  have h1 : backwardStr (v ++ [b]) ∈ T.stNodes := by
    rw [backwardStr_append_singleton]; exact hm.2
  obtain ⟨x, hx, hpx⟩ := T.exists_leaf_prefix_of_mem_stNodes h1
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
  have heq : v ++ [b] = w := backwardStr_prefix_iff.mp hpx
  exact hv.2.2 b (heq ▸ hw)

/-- If deleting trie leaf `v` leaves `y' = stParent (backwardStr v)` non-root with only `2`
children in `T` (so `y'` is contracted), then `y'` is unmarked by every `b : α`. -/
theorem Trie.stContract_not_marked {T : Trie α} {v : List α} (hv : T.IsLeaf v)
    {y' : List (Option α)} (hy'_par : T.stParent (backwardStr v) = some y')
    (hcard2 : (T.stChildren y').card = 2) (b : α) :
    ¬ T.stIsMarked y' b := by
  intro hm
  set Y := backwardStr v
  have hY_leaf : Y ∈ T.stLeaves := Finset.mem_image.mpr ⟨v, hv.1, rfl⟩
  have hY_ch : Y ∈ T.stChildren y' :=
    Finset.mem_filter.mpr ⟨T.stLeaves_subset_stNodes hY_leaf, hy'_par⟩
  have hby'_mem : some b :: y' ∈ T.stNodes := hm.2
  have hby'_nleaf : some b :: y' ∉ T.stLeaves := by
    intro hl
    have hy'_leaf := T.tail_mem_stLeaves_of_cons hl
    exact T.stParent_not_mem_stLeaves (T.stLeaves_subset_stNodes hY_leaf) hy'_par hy'_leaf
  have h2ch := T.two_le_card_stChildren_of_internal hby'_mem (by simp) hby'_nleaf
  obtain ⟨u₁, hu₁, u₂, hu₂, hne12⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (T.stChildren (some b :: y')).card)
  obtain ⟨hu₁_mem, hu₁_par⟩ := Finset.mem_filter.mp hu₁
  obtain ⟨hu₂_mem, hu₂_par⟩ := Finset.mem_filter.mp hu₂
  obtain ⟨x₁, hx₁, hu₁x₁⟩ := T.exists_leaf_prefix_of_mem_stNodes hu₁_mem
  obtain ⟨x₂, hx₂, hu₂x₂⟩ := T.exists_leaf_prefix_of_mem_stNodes hu₂_mem
  have hx₁_pref : some b :: y' <+: x₁ :=
    (longestStrictPrefixIn_eq_some_iff.mp hu₁_par).2.1.trans hu₁x₁
  have hx₂_pref : some b :: y' <+: x₂ :=
    (longestStrictPrefixIn_eq_some_iff.mp hu₂_par).2.1.trans hu₂x₂
  cases x₁ with
  | nil => simp at hx₁_pref
  | cons a₁ r₁ =>
    cases x₂ with
    | nil => simp at hx₂_pref
    | cons a₂ r₂ =>
      rcases List.cons_prefix_cons.mp hx₁_pref with ⟨rfl, hr₁⟩
      rcases List.cons_prefix_cons.mp hx₂_pref with ⟨rfl, hr₂⟩
      have hr₁_leaf := T.tail_mem_stLeaves_of_cons hx₁
      have hr₂_leaf := T.tail_mem_stLeaves_of_cons hx₂
      have hr₁_ne_y' : y' ≠ r₁ := fun h ↦ by
        subst h
        exact T.stParent_not_mem_stLeaves (T.stLeaves_subset_stNodes hY_leaf) hy'_par hr₁_leaf
      have hr₂_ne_y' : y' ≠ r₂ := fun h ↦ by
        subst h
        exact T.stParent_not_mem_stLeaves (T.stLeaves_subset_stNodes hY_leaf) hy'_par hr₂_leaf
      obtain ⟨w₁, hw₁, hw₁r₁⟩ :=
        T.exists_child_between hm.1 (T.stLeaves_subset_stNodes hr₁_leaf) hr₁ hr₁_ne_y'
      obtain ⟨w₂, hw₂, hw₂r₂⟩ :=
        T.exists_child_between hm.1 (T.stLeaves_subset_stNodes hr₂_leaf) hr₂ hr₂_ne_y'
      have hw₁_ne_Y : w₁ ≠ Y := by
        rintro rfl
        have hr₁_eq : r₁ = Y := by
          obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hr₁_leaf
          exact congrArg backwardStr (backwardStr_prefix_iff.mp hw₁r₁).symm
        exact T.stLeaf_not_marked hv b ⟨T.stLeaves_subset_stNodes hY_leaf,
          by change some b :: Y ∈ T.stNodes; rw [← hr₁_eq]; exact T.stLeaves_subset_stNodes hx₁⟩
      have hw₂_ne_Y : w₂ ≠ Y := by
        rintro rfl
        have hr₂_eq : r₂ = Y := by
          obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp hr₂_leaf
          exact congrArg backwardStr (backwardStr_prefix_iff.mp hw₂r₂).symm
        exact T.stLeaf_not_marked hv b ⟨T.stLeaves_subset_stNodes hY_leaf,
          by change some b :: Y ∈ T.stNodes; rw [← hr₂_eq]; exact T.stLeaves_subset_stNodes hx₂⟩
      have hw12 : w₁ = w₂ := by
        have hsub : {Y, w₁, w₂} ⊆ T.stChildren y' := by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> assumption
        by_contra hne
        have hc3 : ({Y, w₁, w₂} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hne]
          · simp [hw₁_ne_Y.symm, hw₂_ne_Y.symm]
        have := Finset.card_le_card hsub; omega
      subst hw12
      have hbw_mem : some b :: w₁ <+: lcp (some b :: r₁) (some b :: r₂) :=
        prefix_lcp_iff.mpr ⟨List.cons_prefix_cons.mpr ⟨rfl, hw₁r₁⟩,
          List.cons_prefix_cons.mpr ⟨rfl, hw₂r₂⟩⟩
      have hlcp_eq : lcp (some b :: r₁) (some b :: r₂) = some b :: y' := by
        have hinc := T.stChildren_incomparable hu₁ hu₂ hne12
        have hinc2 := T.stChildren_incomparable hu₂ hu₁ hne12.symm
        rw [lcp_eq_of_incomparable hu₁x₁ hu₂x₂ hinc hinc2]
        have hle1 : lcp u₁ u₂ <+: some b :: y' := by
          have hmem := T.lcp_mem_stNodes hu₁_mem hu₂_mem
          exact (longestStrictPrefixIn_eq_some_iff.mp hu₁_par).2.2.2 _ hmem (lcp_prefix_left _ _)
            (fun h ↦ hinc (h ▸ lcp_prefix_right _ _))
        have hge1 : some b :: y' <+: lcp u₁ u₂ :=
          prefix_lcp_iff.mpr ⟨(longestStrictPrefixIn_eq_some_iff.mp hu₁_par).2.1,
            (longestStrictPrefixIn_eq_some_iff.mp hu₂_par).2.1⟩
        exact hle1.eq_of_length (le_antisymm hle1.length_le hge1.length_le)
      rw [hlcp_eq] at hbw_mem
      have hw₁_le := (List.cons_prefix_cons.mp hbw_mem).2.length_le
      obtain ⟨_, hw₁_par⟩ := Finset.mem_filter.mp hw₁
      have hy'_lt := length_lt_of_strict_prefix
        (longestStrictPrefixIn_eq_some_iff.mp hw₁_par).2.1
        (longestStrictPrefixIn_eq_some_iff.mp hw₁_par).2.2.1
      omega

/-- Exact characterization of `stNodes` and `stParent` when deleting a trie leaf `v`
(`main.tex:1286-1293`): either `y'` survives (`y' = []` or `≥ 3` children) or `y'` is contracted
(`y' ≠ []` and `2` children). -/
theorem stNodes_deleteLeaf {T : Trie α} {v : List α} (hv : T.IsLeaf v)
    {y' : List (Option α)} (hy'_par : T.stParent (backwardStr v) = some y') :
    let T' := T.deleteLeaf v hv
    let Y := backwardStr v
    Y ∈ T.stNodes ∧
    ((y' = [] ∨ 3 ≤ (T.stChildren y').card) →
      T'.stNodes = T.stNodes.erase Y ∧
      ∀ q ∈ T'.stNodes, T'.stParent q = T.stParent q) ∧
    ((y' ≠ [] ∧ (T.stChildren y').card = 2) →
      T'.stNodes = (T.stNodes.erase Y).erase y' ∧
      ∃ w ∈ T.stChildren y', w ≠ Y ∧ T'.stParent w = T.stParent y' ∧
        ∀ q ∈ T'.stNodes, q ≠ w → T'.stParent q = T.stParent q) := by
  intro T' Y
  have hY_leaf : Y ∈ T.stLeaves := Finset.mem_image.mpr ⟨v, hv.1, rfl⟩
  have hY_mem : Y ∈ T.stNodes := T.stLeaves_subset_stNodes hY_leaf
  have hleaves' : T'.stLeaves = T.stLeaves.erase Y := by
    ext x
    simp only [T', Trie.stLeaves_eq_image, Trie.deleteLeaf_nodes, Finset.mem_image,
      Finset.mem_erase, Y]
    constructor
    · rintro ⟨w, ⟨hne, hw⟩, rfl⟩
      exact ⟨fun h ↦ hne (backwardStr_injective h), ⟨w, hw, rfl⟩⟩
    · rintro ⟨hne, ⟨w, hw, rfl⟩⟩
      exact ⟨w, ⟨fun h ↦ hne (congrArg backwardStr h), hw⟩, rfl⟩
  have hsub : T'.stNodes ⊆ T.stNodes.erase Y := by
    intro q hq
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · rintro rfl
      obtain ⟨x, hx, hYx⟩ := T'.exists_leaf_prefix_of_mem_stNodes hq
      rw [hleaves', Finset.mem_erase] at hx
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx.2
      exact hx.1 (congrArg backwardStr (backwardStr_prefix_iff.mp hYx).symm)
    · simp only [Trie.stNodes_eq_insert_union, hleaves', Finset.mem_insert, Finset.mem_union,
        Finset.mem_image, Finset.mem_product, Finset.mem_erase] at hq ⊢
      rcases hq with rfl | ⟨_, hl⟩ | ⟨⟨x, y⟩, ⟨⟨_, hx⟩, ⟨_, hy⟩⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hl)
      · exact Or.inr (Or.inr ⟨(x, y), ⟨hx, hy⟩, rfl⟩)
  have hother_keep : ∀ q ∈ T.stNodes, q ≠ Y → q ≠ y' → q ∈ T'.stNodes := by
    intro q hq hqY hqy'
    by_cases hq0 : q = []
    · exact hq0 ▸ T'.nil_mem_stNodes
    · by_cases hql : q ∈ T.stLeaves
      · exact T'.stLeaves_subset_stNodes (hleaves' ▸ Finset.mem_erase.mpr ⟨hqY, hql⟩)
      · have h2 := T.two_le_card_stChildren_of_internal hq hq0 hql
        obtain ⟨c₁, hc₁, c₂, hc₂, hne12⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (T.stChildren q).card)
        have hex_leaf : ∀ c ∈ T.stChildren q, ∃ x ∈ T'.stLeaves, c <+: x := by
          intro c hc
          obtain ⟨hc_mem, hc_par⟩ := Finset.mem_filter.mp hc
          by_cases hcY : c = Y
          · exfalso; subst hcY
            have h1 := hy'_par.symm.trans hc_par
            exact hqy' (Option.some.inj h1).symm
          · by_cases hcl : c ∈ T.stLeaves
            · exact ⟨c, hleaves' ▸ Finset.mem_erase.mpr ⟨hcY, hcl⟩, List.prefix_rfl⟩
            · have hc0 : c ≠ [] := fun h ↦ by subst h; simp at hc_par
              have h2c := T.two_le_card_stChildren_of_internal hc_mem hc0 hcl
              obtain ⟨d₁, hd₁, d₂, hd₂, hnd⟩ :=
                Finset.one_lt_card.mp (by omega : 1 < (T.stChildren c).card)
              obtain ⟨x₁, hx₁, hd₁x₁⟩ :=
                T.exists_leaf_prefix_of_mem_stNodes (Finset.mem_filter.mp hd₁).1
              obtain ⟨x₂, hx₂, hd₂x₂⟩ :=
                T.exists_leaf_prefix_of_mem_stNodes (Finset.mem_filter.mp hd₂).1
              have hx12 : x₁ ≠ x₂ := by
                rintro rfl
                rcases prefix_total_of_prefix_same hd₁x₁ hd₂x₂ with h | h
                · exact T.stChildren_incomparable hd₁ hd₂ hnd h
                · exact T.stChildren_incomparable hd₂ hd₁ hnd.symm h
              by_cases h1Y : x₁ = Y
              · refine ⟨x₂, hleaves' ▸ Finset.mem_erase.mpr ⟨fun h ↦ hx12 (h1Y.trans h.symm), hx₂⟩,
                ?_⟩
                exact (longestStrictPrefixIn_eq_some_iff.mp
                  (Finset.mem_filter.mp hd₂).2).2.1.trans hd₂x₂
              · refine ⟨x₁, hleaves' ▸ Finset.mem_erase.mpr ⟨h1Y, hx₁⟩, ?_⟩
                exact (longestStrictPrefixIn_eq_some_iff.mp
                  (Finset.mem_filter.mp hd₁).2).2.1.trans hd₁x₁
        obtain ⟨x₁, hx₁, hc₁x₁⟩ := hex_leaf c₁ hc₁
        obtain ⟨x₂, hx₂, hc₂x₂⟩ := hex_leaf c₂ hc₂
        have hlcp_q : lcp x₁ x₂ = q := by
          rw [lcp_eq_of_incomparable hc₁x₁ hc₂x₂ (T.stChildren_incomparable hc₁ hc₂ hne12)
            (T.stChildren_incomparable hc₂ hc₁ hne12.symm)]
          have hc₁_mem := (Finset.mem_filter.mp hc₁).1
          have hc₂_mem := (Finset.mem_filter.mp hc₂).1
          have hc₁_par := (Finset.mem_filter.mp hc₁).2
          have hc₂_par := (Finset.mem_filter.mp hc₂).2
          have hle := (longestStrictPrefixIn_eq_some_iff.mp hc₁_par).2.2.2 _
            (T.lcp_mem_stNodes hc₁_mem hc₂_mem) (lcp_prefix_left _ _)
            (fun h ↦ T.stChildren_incomparable hc₁ hc₂ hne12 (h ▸ lcp_prefix_right _ _))
          have hge := prefix_lcp_iff.mpr
            ⟨(longestStrictPrefixIn_eq_some_iff.mp hc₁_par).2.1,
             (longestStrictPrefixIn_eq_some_iff.mp hc₂_par).2.1⟩
          exact hle.eq_of_length (le_antisymm hle.length_le hge.length_le)
        rw [← hlcp_q]
        exact T'.lcp_mem_stNodes (T'.stLeaves_subset_stNodes hx₁) (T'.stLeaves_subset_stNodes hx₂)
  refine ⟨hY_mem, ?_, ?_⟩
  · intro hkeep
    have hy'_in : y' ∈ T'.stNodes := by
      rcases hkeep with rfl | h3
      · exact T'.nil_mem_stNodes
      · have h2rem : 2 ≤ ((T.stChildren y').erase Y).card := by
          have hY_ch : Y ∈ T.stChildren y' := Finset.mem_filter.mpr ⟨hY_mem, hy'_par⟩
          rw [Finset.card_erase_of_mem hY_ch]; omega
        obtain ⟨c₁, hc₁, c₂, hc₂, hne12⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < ((T.stChildren y').erase Y).card)
        obtain ⟨hc₁_neY, hc₁'⟩ := Finset.mem_erase.mp hc₁
        obtain ⟨hc₂_neY, hc₂'⟩ := Finset.mem_erase.mp hc₂
        have hc₁_mem := (Finset.mem_filter.mp hc₁').1
        have hc₂_mem := (Finset.mem_filter.mp hc₂').1
        have hc₁_in' : c₁ ∈ T'.stNodes := hother_keep c₁ hc₁_mem hc₁_neY (fun h ↦ by
          have h1 := (longestStrictPrefixIn_eq_some_iff.mp (Finset.mem_filter.mp hc₁').2).2.2.1
          exact h1 h.symm)
        have hc₂_in' : c₂ ∈ T'.stNodes := hother_keep c₂ hc₂_mem hc₂_neY (fun h ↦ by
          have h2 := (longestStrictPrefixIn_eq_some_iff.mp (Finset.mem_filter.mp hc₂').2).2.2.1
          exact h2 h.symm)
        have hlcp_eq : lcp c₁ c₂ = y' := by
          have hle := (longestStrictPrefixIn_eq_some_iff.mp (Finset.mem_filter.mp hc₁').2).2.2.2 _
            (T.lcp_mem_stNodes hc₁_mem hc₂_mem) (lcp_prefix_left _ _)
            (fun h ↦ T.stChildren_incomparable hc₁' hc₂' hne12 (h ▸ lcp_prefix_right _ _))
          have hge := prefix_lcp_iff.mpr
            ⟨(longestStrictPrefixIn_eq_some_iff.mp (Finset.mem_filter.mp hc₁').2).2.1,
             (longestStrictPrefixIn_eq_some_iff.mp (Finset.mem_filter.mp hc₂').2).2.1⟩
          exact hle.eq_of_length (le_antisymm hle.length_le hge.length_le)
        rw [← hlcp_eq]; exact T'.lcp_mem_stNodes hc₁_in' hc₂_in'
    have hnodes' : T'.stNodes = T.stNodes.erase Y := by
      apply Finset.Subset.antisymm hsub
      intro q hq
      obtain ⟨hqY, hqT⟩ := Finset.mem_erase.mp hq
      by_cases hqy' : q = y'
      · exact hqy' ▸ hy'_in
      · exact hother_keep q hqT hqY hqy'
    refine ⟨hnodes', fun q hq ↦ ?_⟩
    cases q with
    | nil => rfl
    | cons a rest =>
      have hqT : a :: rest ∈ T.stNodes := (Finset.mem_erase.mp (hnodes' ▸ hq)).2
      obtain ⟨p, hp⟩ := T.exists_stParent (u := a :: rest) (by simp)
      obtain ⟨hpT, hpq, hpne, hpmax⟩ := longestStrictPrefixIn_eq_some_iff.mp hp
      have hp_neY : p ≠ Y := fun h ↦
        T.stParent_not_mem_stLeaves hqT hp (h ▸ hY_leaf)
      rw [hp, Trie.stParent_eq_longestStrictPrefixIn, hnodes', longestStrictPrefixIn_eq_some_iff]
      exact ⟨Finset.mem_erase.mpr ⟨hp_neY, hpT⟩, hpq, hpne,
        fun r hr hrq hrne ↦ hpmax r (Finset.mem_erase.mp hr).2 hrq hrne⟩
  · rintro ⟨hy'_ne, hcard2⟩
    have hY_ch : Y ∈ T.stChildren y' := Finset.mem_filter.mpr ⟨hY_mem, hy'_par⟩
    have h1rem : ((T.stChildren y').erase Y).card = 1 := by
      rw [Finset.card_erase_of_mem hY_ch, hcard2]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp h1rem
    have hw_in : w ∈ (T.stChildren y').erase Y := by rw [hw_eq]; exact Finset.mem_singleton_self w
    obtain ⟨hw_neY, hw_ch⟩ := Finset.mem_erase.mp hw_in
    obtain ⟨hw_mem, hw_par⟩ := Finset.mem_filter.mp hw_ch
    have hy'_not_in : y' ∉ T'.stNodes := by
      intro hin
      have hy'_nleaf : y' ∉ T'.stLeaves := fun hl ↦
        T.stParent_not_mem_stLeaves hY_mem hy'_par (Finset.mem_erase.mp (hleaves' ▸ hl)).2
      have hhy := hin
      simp only [Trie.stNodes_eq_insert_union, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image, Finset.mem_product] at hhy
      rcases hhy with rfl | hl | ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, hlcp⟩
      · exact hy'_ne rfl
      · exact hy'_nleaf hl
      · have hx₁T := Finset.mem_erase.mp (hleaves' ▸ hx₁)
        have hx₂T := Finset.mem_erase.mp (hleaves' ▸ hx₂)
        have hx₁_ne : y' ≠ x₁ := fun h ↦ hy'_nleaf (h ▸ hx₁)
        have hx₂_ne : y' ≠ x₂ := fun h ↦ hy'_nleaf (h ▸ hx₂)
        obtain ⟨c₁, hc₁, hc₁x₁⟩ :=
          T.exists_child_between (longestStrictPrefixIn_eq_some_iff.mp hy'_par).1
          (T.stLeaves_subset_stNodes hx₁T.2) (hlcp ▸ lcp_prefix_left _ _) hx₁_ne
        obtain ⟨c₂, hc₂, hc₂x₂⟩ :=
          T.exists_child_between (longestStrictPrefixIn_eq_some_iff.mp hy'_par).1
          (T.stLeaves_subset_stNodes hx₂T.2) (hlcp ▸ lcp_prefix_right _ _) hx₂_ne
        have hc₁_neY : c₁ ≠ Y := fun h ↦ by
          subst h; obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hx₁T.2
          exact hx₁T.1 (congrArg backwardStr (backwardStr_prefix_iff.mp hc₁x₁).symm)
        have hc₂_neY : c₂ ≠ Y := fun h ↦ by
          subst h; obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp hx₂T.2
          exact hx₂T.1 (congrArg backwardStr (backwardStr_prefix_iff.mp hc₂x₂).symm)
        have hc₁_w : c₁ = w := Finset.mem_singleton.mp (hw_eq ▸ Finset.mem_erase.mpr ⟨hc₁_neY, hc₁⟩)
        have hc₂_w : c₂ = w := Finset.mem_singleton.mp (hw_eq ▸ Finset.mem_erase.mpr ⟨hc₂_neY, hc₂⟩)
        rw [hc₁_w] at hc₁x₁; rw [hc₂_w] at hc₂x₂
        have hw_lcp : w <+: y' := hlcp ▸ prefix_lcp_iff.mpr ⟨hc₁x₁, hc₂x₂⟩
        have hy'_lt := length_lt_of_strict_prefix
          (longestStrictPrefixIn_eq_some_iff.mp hw_par).2.1
          (longestStrictPrefixIn_eq_some_iff.mp hw_par).2.2.1
        have := hw_lcp.length_le; omega
    have hnodes' : T'.stNodes = (T.stNodes.erase Y).erase y' := by
      apply Finset.Subset.antisymm
      · intro q hq
        exact Finset.mem_erase.mpr ⟨fun h ↦ hy'_not_in (h ▸ hq), hsub hq⟩
      · intro q hq
        obtain ⟨hqy', hq1⟩ := Finset.mem_erase.mp hq
        obtain ⟨hqY, hqT⟩ := Finset.mem_erase.mp hq1
        exact hother_keep q hqT hqY hqy'
    refine ⟨hnodes', w, hw_ch, hw_neY, ?_, ?_⟩
    · obtain ⟨p, hp⟩ := T.exists_stParent hy'_ne
      obtain ⟨hpT, hpy', hpne, hpmax⟩ := longestStrictPrefixIn_eq_some_iff.mp hp
      have hp_neY : p ≠ Y := fun h ↦
        T.stParent_not_mem_stLeaves
          (longestStrictPrefixIn_eq_some_iff.mp hy'_par).1 hp (h ▸ hY_leaf)
      have hw_y' := longestStrictPrefixIn_eq_some_iff.mp hw_par
      rw [hp, Trie.stParent_eq_longestStrictPrefixIn, hnodes', longestStrictPrefixIn_eq_some_iff]
      refine ⟨Finset.mem_erase.mpr ⟨hpne, Finset.mem_erase.mpr ⟨hp_neY, hpT⟩⟩,
        hpy'.trans hw_y'.2.1, fun h ↦ by
          have := length_lt_of_strict_prefix hpy' hpne
          have := hw_y'.2.1.length_le; subst h; omega,
        fun r hr hrw hrne ↦ ?_⟩
      obtain ⟨hry', hr1⟩ := Finset.mem_erase.mp hr
      obtain ⟨_, hrT⟩ := Finset.mem_erase.mp hr1
      exact hpmax r hrT (hw_y'.2.2.2 r hrT hrw hrne) hry'
    · intro q hq hqne_w
      cases q with
      | nil => rfl
      | cons a rest =>
        obtain ⟨hqy', hq1⟩ := Finset.mem_erase.mp (hnodes' ▸ hq)
        obtain ⟨hqY, hqT⟩ := Finset.mem_erase.mp hq1
        obtain ⟨p, hp⟩ := T.exists_stParent (u := a :: rest) (by simp)
        obtain ⟨hpT, hpq, hpne, hpmax⟩ := longestStrictPrefixIn_eq_some_iff.mp hp
        have hp_neY : p ≠ Y := fun h ↦ T.stParent_not_mem_stLeaves hqT hp (h ▸ hY_leaf)
        have hp_ney' : p ≠ y' := by
          intro hpeq
          have hq_ch : a :: rest ∈ (T.stChildren y').erase Y :=
            Finset.mem_erase.mpr ⟨hqY, Finset.mem_filter.mpr ⟨hqT, hpeq ▸ hp⟩⟩
          exact hqne_w (Finset.mem_singleton.mp (hw_eq ▸ hq_ch))
        rw [hp, Trie.stParent_eq_longestStrictPrefixIn, hnodes', longestStrictPrefixIn_eq_some_iff]
        exact ⟨Finset.mem_erase.mpr ⟨hp_ney', Finset.mem_erase.mpr ⟨hp_neY, hpT⟩⟩,
          hpq, hpne, fun r hr hrq hrne ↦
            hpmax r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2 hrq hrne⟩

end InsertionDeletionAndEulerTour

end Papers.arxiv_2601_16485
