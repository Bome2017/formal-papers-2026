module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sogol Jahanbekam, "Spanning Trees with Many
   Leaves in Graphs of Minimum Degree at Least 7", arXiv:2609.30354 (v1),
   https://arxiv.org/abs/2609.30354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30354.Expansion

/-!
# Extensions `(E1_i)`, `(E2_i)`, and `(E3)` and One-Step Increment Bounds

This module formalizes the three extension operations `(E1_i)`, `(E2_i)`, and `(E3)` of Section 2
and proves their one-step structural preservation and increment inequalities (`Δx` and `Δy`) from
the proof of Lemma 5 (`\label{lem:ratio}`) in Sogol Jahanbekam, *Spanning Trees with Many Leaves
in Graphs of Minimum Degree at Least 7* (`arXiv:2609.30354v1`).

## Main declarations

- **Exterior count decrease under expansion**:
  `Papers.«arxiv-2609.30354».zCount_expandVertex_add_card_nzNeighbors`,
  `Papers.«arxiv-2609.30354».zCount_expandVertex_le`,
  `Papers.«arxiv-2609.30354».zCount_expandVertex_lt_of_nonempty`.
- **Extensions `(E1_i)`, `(E2_i)`, and `(E3)`**:
  `Papers.«arxiv-2609.30354».IsValidE1`, `Papers.«arxiv-2609.30354».applyE1`,
  `Papers.«arxiv-2609.30354».IsValidE2`, `Papers.«arxiv-2609.30354».applyE2`,
  `Papers.«arxiv-2609.30354».IsValidE3`, `Papers.«arxiv-2609.30354».applyE3`.
- **One-step increment theorems**:
  `Papers.«arxiv-2609.30354».step_applyE2`,
  `Papers.«arxiv-2609.30354».step_applyE1`,
  `Papers.«arxiv-2609.30354».step_applyE3`.

## Source correspondence

- `jahanbekam-delta7-general.tex`, Section 2 (`\label{sec:alg}`,
  lines 87–95): `IsValidE1`, `applyE1`, `IsValidE2`, `applyE2`, `IsValidE3`, `applyE3`.
- `jahanbekam-delta7-general.tex`, proof of Lemma 5
  (`\label{lem:ratio}`, lines 133–142): `step_applyE1`, `step_applyE2`, `step_applyE3`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30354

open SimpleGraph

/-! ### Extensions `(E1_i)`, `(E2_i)`, `(E3)` and One-Step Increment Bounds -/

section Extensions

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem zCount_expandVertex_add_card_nzNeighbors {T : G.Subgraph} {v : V} (hv : v ∈ T.verts) :
    zCount (expandVertex T v) + (nzNeighbors T v).card = zCount T := by
  classical
  rw [zCount_def, extVerts_expandVertex hv, zCount_def,
    Finset.card_sdiff_of_subset (nzNeighbors_subset_extVerts T v),
    Nat.sub_add_cancel (Finset.card_le_card (nzNeighbors_subset_extVerts T v))]

theorem zCount_expandVertex_le {T : G.Subgraph} {v : V} (hv : v ∈ T.verts) :
    zCount (expandVertex T v) ≤ zCount T := by
  have := zCount_expandVertex_add_card_nzNeighbors hv
  omega

theorem zCount_expandVertex_lt_of_nonempty {T : G.Subgraph} {v : V} (hv : v ∈ T.verts)
    (hnz : (nzNeighbors T v).Nonempty) :
    zCount (expandVertex T v) < zCount T := by
  have h1 := zCount_expandVertex_add_card_nzNeighbors hv
  have h2 : 0 < (nzNeighbors T v).card := Finset.card_pos.mpr hnz
  omega

/-- Condition `(E1_i)`: a leaf `l ∈ Y(T)` and a vertex `w ∈ N_Z(l)` with `|N_Z(w)| ≥ a_δ - i`. -/
def IsValidE1 (δ i : ℕ) (T : G.Subgraph) (l w : V) : Prop :=
  l ∈ treeLeaves T ∧ w ∈ nzNeighbors T l ∧ aDelta δ - i ≤ (nzNeighbors T w).card

/-- Extension `(E1_i)`: expand `l`, then expand `w`. -/
noncomputable def applyE1 (T : G.Subgraph) (l w : V) : G.Subgraph :=
  expandVertex (expandVertex T l) w

/-- Condition `(E2_i)`: a leaf `l ∈ Y(T)` with `|N_Z(l)| ≥ β_i + 1`. -/
def IsValidE2 (δ i : ℕ) (T : G.Subgraph) (l : V) : Prop :=
  l ∈ treeLeaves T ∧ beta δ i + 1 ≤ (nzNeighbors T l).card

/-- Extension `(E2_i)`: expand `l`. -/
noncomputable def applyE2 (T : G.Subgraph) (l : V) : G.Subgraph :=
  expandVertex T l

/-- Condition `(E3)` (stage `0` only): a vertex `w ∈ Z(T)` with no neighbor in `T`, having a
neighbor `u` with a neighbor `l` in `T`. -/
def IsValidE3 (T : G.Subgraph) (l u w : V) : Prop :=
  w ∈ extVerts T ∧ (∀ v ∈ T.verts, ¬G.Adj w v) ∧ G.Adj w u ∧ G.Adj u l ∧ l ∈ T.verts

/-- Extension `(E3)`: expand `l`, then `u`, then `w`. -/
noncomputable def applyE3 (T : G.Subgraph) (l u w : V) : G.Subgraph :=
  expandVertex (expandVertex (expandVertex T l) u) w

/-! #### Increment bounds for `(E2_i)` -/

/-- One-step properties of extension `(E2_i)`: `Δx = 1` and `Δy ≥ β_i`. -/
theorem step_applyE2 {δ i : ℕ} {T : G.Subgraph} (hT : T.IsSubtree)
    (hcard : 2 ≤ (vertFinset T).card) (hinv : NoNonLeafExtNeighbor T) {l : V}
    (hE2 : IsValidE2 δ i T l) :
    (applyE2 T l).IsSubtree ∧
      2 ≤ (vertFinset (applyE2 T l)).card ∧
      NoNonLeafExtNeighbor (applyE2 T l) ∧
      T ≤ applyE2 T l ∧
      zCount (applyE2 T l) < zCount T ∧
      xCount (applyE2 T l) = xCount T + 1 ∧
      yCount T + beta δ i ≤ yCount (applyE2 T l) := by
  classical
  rcases hE2 with ⟨hlY, hbeta⟩
  have hlV : l ∈ T.verts := (mem_treeLeaves_iff.mp hlY).1
  have hnz : (nzNeighbors T l).Nonempty := Finset.card_pos.mp (by omega)
  have hnotX : l ∉ nonLeaves T :=
    Finset.disjoint_right.mp (disjoint_nonLeaves_treeLeaves T) hlY
  have hx : xCount (applyE2 T l) = xCount T + 1 := by
    rw [xCount_def, applyE2, nonLeaves_expandVertex_of_nonempty hT.connected hcard hlV hnz,
      Finset.card_insert_of_notMem hnotX, xCount_def]
  have hy : yCount T + beta δ i ≤ yCount (applyE2 T l) := by
    change yCount T + beta δ i ≤ (treeLeaves (expandVertex T l)).card
    rw [treeLeaves_expandVertex_of_nonempty hT.connected hcard hlV hnz,
      Finset.card_union_of_disjoint]
    · have hl_card : (treeLeaves T \ {l}).card + 1 = yCount T := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hlY),
          Finset.card_singleton, yCount_def,
          Nat.sub_add_cancel (Finset.card_pos.mpr ⟨l, hlY⟩)]
      omega
    · rw [Finset.disjoint_left]
      intro u hu1 hu2
      have huT : u ∈ T.verts := (mem_treeLeaves_iff.mp (Finset.mem_sdiff.mp hu1).1).1
      exact (mem_nzNeighbors_iff.mp hu2).2 huT
  exact ⟨isSubtree_expandVertex hT l,
    two_le_card_vertFinset_expandVertex hcard hlV,
    noNonLeafExtNeighbor_expandVertex hinv hT.connected hcard hlV,
    le_expandVertex T l,
    zCount_expandVertex_lt_of_nonempty hlV hnz,
    hx, hy⟩

/-! #### Increment bounds for `(E1_i)` -/

/-- One-step properties of extension `(E1_i)`: `Δx ≤ 2` and `Δy ≥ a_δ - i - 1`. -/
theorem step_applyE1 {δ i : ℕ} (hδ : 3 ≤ δ) (hi : i ≤ iMax δ) {T : G.Subgraph}
    (hT : T.IsSubtree) (hcard : 2 ≤ (vertFinset T).card) (hinv : NoNonLeafExtNeighbor T)
    {l w : V} (hE1 : IsValidE1 δ i T l w) :
    (applyE1 T l w).IsSubtree ∧
      2 ≤ (vertFinset (applyE1 T l w)).card ∧
      NoNonLeafExtNeighbor (applyE1 T l w) ∧
      T ≤ applyE1 T l w ∧
      zCount (applyE1 T l w) < zCount T ∧
      xCount T ≤ xCount (applyE1 T l w) ∧
      xCount (applyE1 T l w) ≤ xCount T + 2 ∧
      yCount T + (aDelta δ - i - 1) ≤ yCount (applyE1 T l w) := by
  classical
  rcases hE1 with ⟨hlY, hwZ, had⟩
  have hlV : l ∈ T.verts := (mem_treeLeaves_iff.mp hlY).1
  have hnz_l : (nzNeighbors T l).Nonempty := ⟨w, hwZ⟩
  let T₁ := expandVertex T l
  have hT₁ : T₁.IsSubtree := isSubtree_expandVertex hT l
  have hcard₁ : 2 ≤ (vertFinset T₁).card := two_le_card_vertFinset_expandVertex hcard hlV
  have hinv₁ : NoNonLeafExtNeighbor T₁ :=
    noNonLeafExtNeighbor_expandVertex hinv hT.connected hcard hlV
  have hwV₁ : w ∈ T₁.verts := by
    rw [← mem_vertFinset_iff, vertFinset_expandVertex hlV, Finset.mem_union]
    exact Or.inr hwZ
  have hT₂ : (applyE1 T l w).IsSubtree := isSubtree_expandVertex hT₁ w
  have hcard₂ : 2 ≤ (vertFinset (applyE1 T l w)).card :=
    two_le_card_vertFinset_expandVertex hcard₁ hwV₁
  have hinv₂ : NoNonLeafExtNeighbor (applyE1 T l w) :=
    noNonLeafExtNeighbor_expandVertex hinv₁ hT₁.connected hcard₁ hwV₁
  have hle₂ : T ≤ applyE1 T l w := (le_expandVertex T l).trans (le_expandVertex T₁ w)
  have hz₂ : zCount (applyE1 T l w) < zCount T :=
    (zCount_expandVertex_le hwV₁).trans_lt (zCount_expandVertex_lt_of_nonempty hlV hnz_l)
  have hx_ge : xCount T ≤ xCount (applyE1 T l w) :=
    Finset.card_le_card ((nonLeaves_subset_nonLeaves_expandVertex hT.connected hcard hlV).trans
      (nonLeaves_subset_nonLeaves_expandVertex hT₁.connected hcard₁ hwV₁))
  have hx_le : xCount (applyE1 T l w) ≤ xCount T + 2 := by
    have hsub₁ := nonLeaves_expandVertex_subset_insert hT.connected hcard hlV
    have hsub₂ := nonLeaves_expandVertex_subset_insert hT₁.connected hcard₁ hwV₁
    have hsub : nonLeaves (applyE1 T l w) ⊆ insert w (insert l (nonLeaves T)) :=
      hsub₂.trans (Finset.insert_subset_insert w hsub₁)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le w (insert l (nonLeaves T))
    have h3 := Finset.card_insert_le l (nonLeaves T)
    rw [xCount_def, xCount_def]
    omega
  have hy_sub : (treeLeaves T \ {l}) ∪ nzNeighbors T w ⊆ treeLeaves (applyE1 T l w) := by
    have hY₁ := subset_treeLeaves_expandVertex hT.connected hcard hlV
    have hY₂ := subset_treeLeaves_expandVertex hT₁.connected hcard₁ hwV₁
    intro u hu
    apply hY₂
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
      nzNeighbors_expandVertex hlV w, Finset.mem_sdiff]
    rcases Finset.mem_union.mp hu with huY | huW
    · left
      refine ⟨hY₁ (Finset.mem_union_left _ huY), ?_⟩
      intro huw
      subst huw
      exact (mem_nzNeighbors_iff.mp hwZ).2
        (mem_treeLeaves_iff.mp (Finset.mem_sdiff.mp huY).1).1
    · by_cases huL : u ∈ nzNeighbors T l
      · left
        exact ⟨hY₁ (Finset.mem_union_right _ huL),
          fun huw ↦ notMem_nzNeighbors_self T w (huw ▸ huW)⟩
      · right
        exact ⟨huW, huL⟩
  have hy_disj : Disjoint (treeLeaves T \ {l}) (nzNeighbors T w) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (mem_nzNeighbors_iff.mp hu2).2
      (mem_treeLeaves_iff.mp (Finset.mem_sdiff.mp hu1).1).1
  have hy_le : yCount T + (aDelta δ - i - 1) ≤ yCount (applyE1 T l w) := by
    have hcard_u : (treeLeaves T \ {l}).card + (nzNeighbors T w).card ≤
        yCount (applyE1 T l w) :=
      (Finset.card_union_of_disjoint hy_disj).symm.trans_le (Finset.card_le_card hy_sub)
    have hl_card : (treeLeaves T \ {l}).card + 1 = yCount T := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hlY),
        Finset.card_singleton, yCount_def,
        Nat.sub_add_cancel (Finset.card_pos.mpr ⟨l, hlY⟩)]
    have had1 := one_le_aDelta_sub_sub_one hδ hi
    omega
  exact ⟨hT₂, hcard₂, hinv₂, hle₂, hz₂, hx_ge, hx_le, hy_le⟩

/-! #### Increment bounds for `(E3)` -/

/-- One-step properties of extension `(E3)`: `Δx ≤ 3` and `Δy ≥ δ - 2`. -/
theorem step_applyE3 {δ : ℕ} (hδ : 2 ≤ δ) [DecidableRel G.Adj] (hmindeg : δ ≤ G.minDegree)
    {T : G.Subgraph} (hT : T.IsSubtree) (hcard : 2 ≤ (vertFinset T).card)
    (hinv : NoNonLeafExtNeighbor T) {l u w : V} (hE3 : IsValidE3 T l u w) :
    (applyE3 T l u w).IsSubtree ∧
      2 ≤ (vertFinset (applyE3 T l u w)).card ∧
      NoNonLeafExtNeighbor (applyE3 T l u w) ∧
      T ≤ applyE3 T l u w ∧
      zCount (applyE3 T l u w) < zCount T ∧
      xCount T ≤ xCount (applyE3 T l u w) ∧
      xCount (applyE3 T l u w) ≤ xCount T + 3 ∧
      yCount T + (δ - 2) ≤ yCount (applyE3 T l u w) := by
  classical
  rcases hE3 with ⟨hwZ, hnoT, hadj_wu, hadj_ul, hlV⟩
  have hu_notT : u ∉ T.verts := fun huT ↦ hnoT u huT hadj_wu
  have huZ : u ∈ extVerts T := mem_extVerts_iff.mpr hu_notT
  have hlY : l ∈ treeLeaves T := obs_inv_neighbor_is_leaf hinv huZ hlV hadj_ul
  have hu_nz_l : u ∈ nzNeighbors T l := mem_nzNeighbors_iff.mpr ⟨hadj_ul.symm, hu_notT⟩
  have hw_notT : w ∉ T.verts := mem_extVerts_iff.mp hwZ
  have hw_nz_u : w ∈ nzNeighbors T u := mem_nzNeighbors_iff.mpr ⟨hadj_wu.symm, hw_notT⟩
  have hw_not_nz_l : w ∉ nzNeighbors T l := fun h ↦
    hnoT l hlV (mem_nzNeighbors_iff.mp h).1.symm
  let T₁ := expandVertex T l
  have hT₁ : T₁.IsSubtree := isSubtree_expandVertex hT l
  have hcard₁ : 2 ≤ (vertFinset T₁).card := two_le_card_vertFinset_expandVertex hcard hlV
  have hinv₁ : NoNonLeafExtNeighbor T₁ :=
    noNonLeafExtNeighbor_expandVertex hinv hT.connected hcard hlV
  have huV₁ : u ∈ T₁.verts := by
    rw [← mem_vertFinset_iff, vertFinset_expandVertex hlV, Finset.mem_union]
    exact Or.inr hu_nz_l
  let T₂ := expandVertex T₁ u
  have hT₂ : T₂.IsSubtree := isSubtree_expandVertex hT₁ u
  have hcard₂ : 2 ≤ (vertFinset T₂).card := two_le_card_vertFinset_expandVertex hcard₁ huV₁
  have hinv₂ : NoNonLeafExtNeighbor T₂ :=
    noNonLeafExtNeighbor_expandVertex hinv₁ hT₁.connected hcard₁ huV₁
  have hw_nz₁_u : w ∈ nzNeighbors T₁ u := by
    rw [nzNeighbors_expandVertex hlV u, Finset.mem_sdiff]
    exact ⟨hw_nz_u, hw_not_nz_l⟩
  have hwV₂ : w ∈ T₂.verts := by
    rw [← mem_vertFinset_iff, vertFinset_expandVertex huV₁, Finset.mem_union]
    exact Or.inr hw_nz₁_u
  have hT₃ : (applyE3 T l u w).IsSubtree := isSubtree_expandVertex hT₂ w
  have hcard₃ : 2 ≤ (vertFinset (applyE3 T l u w)).card :=
    two_le_card_vertFinset_expandVertex hcard₂ hwV₂
  have hinv₃ : NoNonLeafExtNeighbor (applyE3 T l u w) :=
    noNonLeafExtNeighbor_expandVertex hinv₂ hT₂.connected hcard₂ hwV₂
  have hle₃ : T ≤ applyE3 T l u w :=
    (le_expandVertex T l).trans ((le_expandVertex T₁ u).trans (le_expandVertex T₂ w))
  have hz₃ : zCount (applyE3 T l u w) < zCount T :=
    (zCount_expandVertex_le hwV₂).trans_lt
      ((zCount_expandVertex_le huV₁).trans_lt
        (zCount_expandVertex_lt_of_nonempty hlV ⟨u, hu_nz_l⟩))
  have hx_ge : xCount T ≤ xCount (applyE3 T l u w) :=
    Finset.card_le_card ((nonLeaves_subset_nonLeaves_expandVertex hT.connected hcard hlV).trans
      ((nonLeaves_subset_nonLeaves_expandVertex hT₁.connected hcard₁ huV₁).trans
        (nonLeaves_subset_nonLeaves_expandVertex hT₂.connected hcard₂ hwV₂)))
  have hx_le : xCount (applyE3 T l u w) ≤ xCount T + 3 := by
    have hsub₁ := nonLeaves_expandVertex_subset_insert hT.connected hcard hlV
    have hsub₂ := nonLeaves_expandVertex_subset_insert hT₁.connected hcard₁ huV₁
    have hsub₃ := nonLeaves_expandVertex_subset_insert hT₂.connected hcard₂ hwV₂
    have hsub : nonLeaves (applyE3 T l u w) ⊆ insert w (insert u (insert l (nonLeaves T))) :=
      hsub₃.trans (Finset.insert_subset_insert w
        (hsub₂.trans (Finset.insert_subset_insert u hsub₁)))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le w (insert u (insert l (nonLeaves T)))
    have h3 := Finset.card_insert_le u (insert l (nonLeaves T))
    have h4 := Finset.card_insert_le l (nonLeaves T)
    rw [xCount_def, xCount_def]
    omega
  have hnw_eq : nzNeighbors T w = G.neighborFinset w := by
    ext v
    rw [mem_nzNeighbors_iff, mem_neighborFinset]
    exact ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, fun hvT ↦ hnoT v hvT hadj⟩⟩
  have hy_sub : (treeLeaves T \ {l}) ∪ (nzNeighbors T w \ {u}) ⊆ treeLeaves (applyE3 T l u w) := by
    have hY₁ := subset_treeLeaves_expandVertex hT.connected hcard hlV
    have hY₂ := subset_treeLeaves_expandVertex hT₁.connected hcard₁ huV₁
    have hY₃ := subset_treeLeaves_expandVertex hT₂.connected hcard₂ hwV₂
    intro v hv
    apply hY₃
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
      nzNeighbors_expandVertex huV₁ w, nzNeighbors_expandVertex hlV w,
      nzNeighbors_expandVertex hlV u, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_sdiff]
    rcases Finset.mem_union.mp hv with hvY | hvW
    · left
      have hvT : v ∈ T.verts := (mem_treeLeaves_iff.mp (Finset.mem_sdiff.mp hvY).1).1
      have hvu : v ≠ u := fun h ↦ hu_notT (h ▸ hvT)
      have hvw : v ≠ w := fun h ↦ hw_notT (h ▸ hvT)
      have hv1 : v ∈ treeLeaves T₁ := hY₁ (Finset.mem_union_left _ hvY)
      have hv2 : v ∈ treeLeaves T₂ :=
        hY₂ (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨hv1, Finset.notMem_singleton.mpr hvu⟩))
      exact ⟨hv2, hvw⟩
    · rcases Finset.mem_sdiff.mp hvW with ⟨hv_nzw, hvu⟩
      rw [Finset.mem_singleton] at hvu
      have hvw : v ≠ w := fun h ↦ notMem_nzNeighbors_self T w (h ▸ hv_nzw)
      by_cases hvL : v ∈ nzNeighbors T l
      · left
        have hv1 : v ∈ treeLeaves T₁ := hY₁ (Finset.mem_union_right _ hvL)
        have hv2 : v ∈ treeLeaves T₂ :=
          hY₂ (Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨hv1, Finset.notMem_singleton.mpr hvu⟩))
        exact ⟨hv2, hvw⟩
      · by_cases hvU : v ∈ nzNeighbors T u
        · left
          have hv_nzu1 : v ∈ nzNeighbors T₁ u := by
            rw [nzNeighbors_expandVertex hlV u, Finset.mem_sdiff]
            exact ⟨hvU, hvL⟩
          exact ⟨hY₂ (Finset.mem_union_right _ hv_nzu1), hvw⟩
        · right
          exact ⟨⟨hv_nzw, hvL⟩, fun h ↦ hvU h.1⟩
  have hy_disj : Disjoint (treeLeaves T \ {l}) (nzNeighbors T w \ {u}) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (mem_nzNeighbors_iff.mp (Finset.mem_sdiff.mp hv2).1).2
      (mem_treeLeaves_iff.mp (Finset.mem_sdiff.mp hv1).1).1
  have hy_le : yCount T + (δ - 2) ≤ yCount (applyE3 T l u w) := by
    have hcard_u : (treeLeaves T \ {l}).card + (nzNeighbors T w \ {u}).card ≤
        yCount (applyE3 T l u w) :=
      (Finset.card_union_of_disjoint hy_disj).symm.trans_le (Finset.card_le_card hy_sub)
    have hl_card : (treeLeaves T \ {l}).card + 1 = yCount T := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hlY),
        Finset.card_singleton, yCount_def,
        Nat.sub_add_cancel (Finset.card_pos.mpr ⟨l, hlY⟩)]
    have hu_mem_nzw : u ∈ nzNeighbors T w := by
      rw [hnw_eq, mem_neighborFinset]
      exact hadj_wu
    have hw_card : (nzNeighbors T w \ {u}).card + 1 = G.degree w := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hu_mem_nzw),
        Finset.card_singleton,
        Nat.sub_add_cancel (Finset.card_pos.mpr ⟨u, hu_mem_nzw⟩),
        hnw_eq, card_neighborFinset_eq_degree]
    have hdeg_w : δ ≤ G.degree w := hmindeg.trans (G.minDegree_le_degree w)
    omega
  exact ⟨hT₃, hcard₃, hinv₃, hle₃, hz₃, hx_ge, hx_le, hy_le⟩

end Extensions

end Papers.arxiv_2609_30354
