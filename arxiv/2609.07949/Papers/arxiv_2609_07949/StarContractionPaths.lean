module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elfarouk Harb, "Improved Integrality Gap
   for Multicommodity Flow on Trees", arXiv:2609.07949 (v1), https://arxiv.org/abs/2609.07949.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07949.Defs

/-!
# Attached-Star Path Classification and Contracted Tree Transfer

This module formalizes the attached-star path decomposition (`localPaths`, `crossingPaths`,
`survivingPaths`), contracted endpoints and capacities (`contractEnd`, `contractCap`), edge-load
transfer across `T.contractStar v w`, and polymorphic capacity restoration from
`T.contractStar v w` back to `T`, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_07949.exists_attachedStar_starLeaves`: existence of an attached star
  `(v, w)` with `T.starLeaves v w ⊆ T.leaves` whenever `2 ≤ T.internalNodes.card`.
- `Papers.arxiv_2609_07949.localPaths`, `Papers.arxiv_2609_07949.crossingPaths`,
  `Papers.arxiv_2609_07949.survivingPaths`: classification of labeled leaf-to-leaf paths
  relative to an attached star `(v, w)`.
- `Papers.arxiv_2609_07949.contractEnd`, `Papers.arxiv_2609_07949.contractCap`: endpoint
  projection and inherited edge capacities on `T.contractStar v w`.
- `Papers.arxiv_2609_07949.card_crossingPaths_eq_edgeLoad`,
  `Papers.arxiv_2609_07949.edgeLoad_survivingPaths_eq`,
  `Papers.arxiv_2609_07949.colorLoad_retained_edge_eq`: edge-load and color-load transfer
  between `T` and `T.contractStar v w`.
- `Papers.arxiv_2609_07949.isValidPathColoring_of_contractStar_of_starLeaves`,
  `Papers.arxiv_2609_07949.isValidPathColoring_of_contractStar`: polymorphic capacity
  restoration from `T.contractStar v w` to `T` over an arbitrary color palette `α`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.07949v1`),
`sec:trees` (lines 189--270).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07949

open SimpleGraph

section StarContractionPaths

variable {V ι : Type*}

/-- Every finite tree with at least two internal nodes contains an attached star `(v, w)` with
`v, w ∈ T.internalNodes`, `T.Adj v w`, and `T.starLeaves v w ⊆ T.leaves`. -/
theorem exists_attachedStar_starLeaves {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) (hint : 2 ≤ T.internalNodes.card) :
    ∃ v w : V, v ∈ T.internalNodes ∧ w ∈ T.internalNodes ∧ T.Adj v w ∧
      ∀ x ∈ T.starLeaves v w, x ∈ T.leaves := by
  obtain ⟨v, w, hv, hw, hadj, hneigh⟩ :=
    hT.exists_attachedStar_of_two_le_card_internalNodes hint
  refine ⟨v, w, hv, hw, hadj, fun x hx ↦ ?_⟩
  rw [T.starLeaves_def, Finset.mem_erase] at hx
  exact hneigh x hx.2 hx.1

/-- Local paths of an attached star `(v, w)`: labeled paths in `P` with both endpoints in
`T.starLeaves v w`. -/
def localPaths (T : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (v w : V) (P : Finset ι) (s t : ι → V) : Finset ι :=
  P.filter fun p ↦ s p ∈ T.starLeaves v w ∧ t p ∈ T.starLeaves v w

theorem localPaths_def (T : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (v w : V) (P : Finset ι) (s t : ι → V) :
    localPaths T v w P s t =
      P.filter fun p ↦ s p ∈ T.starLeaves v w ∧ t p ∈ T.starLeaves v w := by rfl

@[simp, grind =]
theorem mem_localPaths_iff {T : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    {v w : V} {P : Finset ι} {s t : ι → V} {p : ι} :
    p ∈ localPaths T v w P s t ↔
      p ∈ P ∧ s p ∈ T.starLeaves v w ∧ t p ∈ T.starLeaves v w := by
  rw [localPaths_def, Finset.mem_filter]

theorem localPaths_subset {T : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    {v w : V} {P : Finset ι} {s t : ι → V} :
    localPaths T v w P s t ⊆ P :=
  Finset.filter_subset _ _

/-- Crossing paths of an attached star `(v, w)`: labeled paths in `P` with exactly one endpoint
in `T.starLeaves v w`. -/
def crossingPaths (T : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (v w : V) (P : Finset ι) (s t : ι → V) : Finset ι :=
  P.filter fun p ↦
    (s p ∈ T.starLeaves v w ∧ t p ∉ T.starLeaves v w) ∨
      (s p ∉ T.starLeaves v w ∧ t p ∈ T.starLeaves v w)

theorem crossingPaths_def (T : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (v w : V) (P : Finset ι) (s t : ι → V) :
    crossingPaths T v w P s t =
      P.filter fun p ↦
        (s p ∈ T.starLeaves v w ∧ t p ∉ T.starLeaves v w) ∨
          (s p ∉ T.starLeaves v w ∧ t p ∈ T.starLeaves v w) := by rfl

@[simp, grind =]
theorem mem_crossingPaths_iff {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] {v w : V} {P : Finset ι} {s t : ι → V} {p : ι} :
    p ∈ crossingPaths T v w P s t ↔
      p ∈ P ∧
        ((s p ∈ T.starLeaves v w ∧ t p ∉ T.starLeaves v w) ∨
          (s p ∉ T.starLeaves v w ∧ t p ∈ T.starLeaves v w)) := by
  rw [crossingPaths_def, Finset.mem_filter]

theorem crossingPaths_subset {T : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    {v w : V} {P : Finset ι} {s t : ι → V} :
    crossingPaths T v w P s t ⊆ P :=
  Finset.filter_subset _ _

/-- Surviving paths after temporarily removing `localPaths`: all paths in `P` that do not have
both endpoints in `T.starLeaves v w`. -/
def survivingPaths (T : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (v w : V) (P : Finset ι) (s t : ι → V) : Finset ι :=
  P.filter fun p ↦ ¬(s p ∈ T.starLeaves v w ∧ t p ∈ T.starLeaves v w)

theorem survivingPaths_def (T : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (v w : V) (P : Finset ι) (s t : ι → V) :
    survivingPaths T v w P s t =
      P.filter fun p ↦ ¬(s p ∈ T.starLeaves v w ∧ t p ∈ T.starLeaves v w) := by rfl

@[simp, grind =]
theorem mem_survivingPaths_iff {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] {v w : V} {P : Finset ι} {s t : ι → V} {p : ι} :
    p ∈ survivingPaths T v w P s t ↔
      p ∈ P ∧ ¬(s p ∈ T.starLeaves v w ∧ t p ∈ T.starLeaves v w) := by
  rw [survivingPaths_def, Finset.mem_filter]

theorem survivingPaths_subset {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] {v w : V} {P : Finset ι} {s t : ι → V} :
    survivingPaths T v w P s t ⊆ P :=
  Finset.filter_subset _ _

theorem survivingPaths_eq_sdiff {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] [DecidableEq ι] (v w : V) (P : Finset ι) (s t : ι → V) :
    survivingPaths T v w P s t = P \ localPaths T v w P s t := by
  ext p
  simp only [mem_survivingPaths_iff, Finset.mem_sdiff, mem_localPaths_iff]
  exact ⟨fun ⟨hp, h⟩ ↦ ⟨hp, fun ⟨_, hs, ht⟩ ↦ h ⟨hs, ht⟩⟩,
    fun ⟨hp, h⟩ ↦ ⟨hp, fun ⟨hs, ht⟩ ↦ h ⟨hp, hs, ht⟩⟩⟩

theorem crossingPaths_subset_survivingPaths {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] {v w : V} {P : Finset ι} {s t : ι → V} :
    crossingPaths T v w P s t ⊆ survivingPaths T v w P s t := by
  intro p hp
  rw [mem_crossingPaths_iff] at hp
  rw [mem_survivingPaths_iff]
  refine ⟨hp.1, ?_⟩
  rcases hp.2 with ⟨_, hnt⟩ | ⟨hns, _⟩
  · exact fun ⟨_, ht⟩ ↦ hnt ht
  · exact fun ⟨hs, _⟩ ↦ hns hs

theorem disjoint_survivingPaths_localPaths {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] {v w : V} {P : Finset ι} {s t : ι → V} :
    Disjoint (survivingPaths T v w P s t) (localPaths T v w P s t) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  exact (mem_survivingPaths_iff.mp hp₁).2 (mem_localPaths_iff.mp hp₂).2

/-- Contracted endpoint projection sending every attached leaf `x ∈ T.starLeaves v w` to the
contracted center `⟨v, T.self_mem_contractStarVerts v w⟩` and keeping every surviving vertex
fixed. -/
def contractEnd (T : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (v w : V) (x : V) : T.contractStarVerts v w :=
  if hx : x ∈ T.contractStarVerts v w then ⟨x, hx⟩
  else ⟨v, T.self_mem_contractStarVerts v w⟩

theorem contractEnd_def (T : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (v w : V) (x : V) :
    contractEnd T v w x =
      if hx : x ∈ T.contractStarVerts v w then ⟨x, hx⟩
      else ⟨v, T.self_mem_contractStarVerts v w⟩ := by rfl

@[simp]
theorem contractEnd_of_mem_starLeaves {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] {v w x : V} (hx : x ∈ T.starLeaves v w) :
    contractEnd T v w x = ⟨v, T.self_mem_contractStarVerts v w⟩ := by
  rw [contractEnd_def]
  have hnot : x ∉ T.contractStarVerts v w := by simp [hx]
  simp [hnot]

theorem contractEnd_of_notMem_starLeaves {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] {v w x : V} (hx : x ∉ T.starLeaves v w) :
    contractEnd T v w x = ⟨x, (T.mem_contractStarVerts_iff).mpr hx⟩ := by
  rw [contractEnd_def]
  have hmem : x ∈ T.contractStarVerts v w := (T.mem_contractStarVerts_iff).mpr hx
  simp [hmem]

theorem contractEnd_val_of_notMem_starLeaves {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] {v w x : V} (hx : x ∉ T.starLeaves v w) :
    (contractEnd T v w x).1 = x := by
  rw [contractEnd_of_notMem_starLeaves hx]

theorem contractEnd_eq_center_iff {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] {v w x : V} :
    contractEnd T v w x = ⟨v, T.self_mem_contractStarVerts v w⟩ ↔
      x = v ∨ x ∈ T.starLeaves v w := by
  by_cases hx : x ∈ T.starLeaves v w
  · simp [hx]
  · rw [contractEnd_of_notMem_starLeaves hx, Subtype.ext_iff]
    simp [hx]

/-- Edge capacity function on `T.contractStar v w` inherited from `u : Sym2 V → ℕ`. -/
def contractCap (T : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (v w : V) (u : Sym2 V → ℕ) : Sym2 (T.contractStarVerts v w) → ℕ :=
  fun e ↦ u (e.map Subtype.val)

theorem contractCap_def (T : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (v w : V) (u : Sym2 V → ℕ) :
    contractCap T v w u = fun e ↦ u (e.map Subtype.val) := by rfl

@[simp, grind =]
theorem contractCap_apply {T : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    {v w : V} (u : Sym2 V → ℕ) (e : Sym2 (T.contractStarVerts v w)) :
    contractCap T v w u e = u (e.map Subtype.val) := by rfl

theorem one_le_contractCap {T : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    {v w : V} {u : Sym2 V → ℕ} (hu : ∀ e ∈ T.edgeSet, 1 ≤ u e) :
    ∀ e ∈ (T.contractStar v w).edgeSet, 1 ≤ contractCap T v w u e := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rw [contractCap_apply, Sym2.map_mk]
    exact hu s(a.1, b.1) (T.mem_edgeSet.mpr
      (((T.contractStar_adj v w a b).mp ((T.contractStar v w).mem_edgeSet.mp he))))

/-- Leaves of `T.contractStar v w`: the leaves of `T.contractStar v w` are precisely the
contracted center `⟨v, _⟩` together with all surviving leaves of `T`. -/
theorem mem_leaves_contractStar_iff {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {v w : V} (hadj : T.Adj v w)
    (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves) {z : T.contractStarVerts v w} :
    z ∈ (T.contractStar v w).leaves ↔
      z = ⟨v, T.self_mem_contractStarVerts v w⟩ ∨ z.1 ∈ T.leaves := by
  by_cases hzv : z.1 = v
  · have hzeq : z = ⟨v, T.self_mem_contractStarVerts v w⟩ := Subtype.ext hzv
    subst hzeq
    simp [mem_leaves_iff, hT.degree_contractStar_center hadj]
  · have hz_ne : z ≠ ⟨v, T.self_mem_contractStarVerts v w⟩ := fun h ↦ hzv (congrArg Subtype.val h)
    simp [hz_ne, mem_leaves_iff, hT.degree_contractStar_of_ne hleaves hzv]

/-- Every internal edge of `T.contractStar v w` was already an internal edge of `T`. -/
theorem isInternalEdge_of_contractStar {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {v w : V} (hadj : T.Adj v w)
    (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves)
    {x y : T.contractStarVerts v w} (hxy : (T.contractStar v w).IsInternalEdge x y) :
    T.IsInternalEdge x.1 y.1 := by
  obtain ⟨hadj_xy, hdeg_x, hdeg_y⟩ := ((T.contractStar v w).isInternalEdge_def x y).mp hxy
  have hxv : x.1 ≠ v := by
    intro hx
    have hxeq : x = ⟨v, T.self_mem_contractStarVerts v w⟩ := Subtype.ext hx
    rw [hxeq, hT.degree_contractStar_center hadj] at hdeg_x
    omega
  have hyv : y.1 ≠ v := by
    intro hy
    have hyeq : y = ⟨v, T.self_mem_contractStarVerts v w⟩ := Subtype.ext hy
    rw [hyeq, hT.degree_contractStar_center hadj] at hdeg_y
    omega
  rw [hT.degree_contractStar_of_ne hleaves hxv] at hdeg_x
  rw [hT.degree_contractStar_of_ne hleaves hyv] at hdeg_y
  exact (T.isInternalEdge_def x.1 y.1).mpr
    ⟨(T.contractStar_adj v w x y).mp hadj_xy, hdeg_x, hdeg_y⟩

private theorem leaf_ne_of_mem_internalNodes {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]
    {a v : V} (ha : a ∈ T.leaves) (hv : v ∈ T.internalNodes) : a ≠ v := by
  intro heq
  subst heq
  exact (mem_internalNodes_iff.mp hv) (mem_leaves_iff.mp ha)

/-- Surviving paths under `contractEnd` form a valid `IsLeafPathSystem` on `T.contractStar v w`. -/
theorem isLeafPathSystem_survivingPaths {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {v w : V} (hv : v ∈ T.internalNodes)
    (hadj : T.Adj v w) (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves)
    {P : Finset ι} {s t : ι → V} (hP : IsLeafPathSystem T P s t) :
    IsLeafPathSystem (T.contractStar v w) (survivingPaths T v w P s t)
      (contractEnd T v w ∘ s) (contractEnd T v w ∘ t) := by
  rw [isLeafPathSystem_iff] at hP ⊢
  intro p hp
  obtain ⟨hpP, hnot_loc⟩ := mem_survivingPaths_iff.mp hp
  obtain ⟨hs_leaf, ht_leaf, hst_ne⟩ := hP p hpP
  have hsv : s p ≠ v := leaf_ne_of_mem_internalNodes hs_leaf hv
  have htv : t p ≠ v := leaf_ne_of_mem_internalNodes ht_leaf hv
  refine ⟨?_, ?_, ?_⟩
  · rw [Function.comp_apply, mem_leaves_contractStar_iff hT hadj hleaves]
    by_cases hs_star : s p ∈ T.starLeaves v w
    · exact Or.inl (contractEnd_of_mem_starLeaves hs_star)
    · exact Or.inr ((contractEnd_val_of_notMem_starLeaves hs_star).symm ▸ hs_leaf)
  · rw [Function.comp_apply, mem_leaves_contractStar_iff hT hadj hleaves]
    by_cases ht_star : t p ∈ T.starLeaves v w
    · exact Or.inl (contractEnd_of_mem_starLeaves ht_star)
    · exact Or.inr ((contractEnd_val_of_notMem_starLeaves ht_star).symm ▸ ht_leaf)
  · rw [Function.comp_apply, Function.comp_apply]
    intro heq
    by_cases hs_star : s p ∈ T.starLeaves v w
    · have ht_not : t p ∉ T.starLeaves v w := fun ht ↦ hnot_loc ⟨hs_star, ht⟩
      rw [contractEnd_of_mem_starLeaves hs_star,
        contractEnd_of_notMem_starLeaves ht_not, Subtype.ext_iff] at heq
      exact htv heq.symm
    · by_cases ht_star : t p ∈ T.starLeaves v w
      · rw [contractEnd_of_notMem_starLeaves hs_star,
          contractEnd_of_mem_starLeaves ht_star, Subtype.ext_iff] at heq
        exact hsv heq
      · rw [contractEnd_of_notMem_starLeaves hs_star,
          contractEnd_of_notMem_starLeaves ht_star, Subtype.ext_iff] at heq
        exact hst_ne heq

/-- In `T.contractStar v w`, the surviving paths ending at the contracted leaf `⟨v, _⟩` are
precisely `crossingPaths T v w P s t`. -/
theorem pathsEndingAt_survivingPaths_center {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] {v w : V} (hv : v ∈ T.internalNodes)
    {P : Finset ι} {s t : ι → V} (hP : IsLeafPathSystem T P s t) :
    pathsEndingAt (survivingPaths T v w P s t)
        (contractEnd T v w ∘ s) (contractEnd T v w ∘ t)
        ⟨v, T.self_mem_contractStarVerts v w⟩ =
      crossingPaths T v w P s t := by
  rw [isLeafPathSystem_iff] at hP
  ext p
  simp only [mem_pathsEndingAt_iff, mem_survivingPaths_iff, Function.comp_apply,
    contractEnd_eq_center_iff, mem_crossingPaths_iff]
  constructor
  · rintro ⟨⟨hpP, hnot_loc⟩, hsc | htc⟩
    · have hsv : s p ≠ v := leaf_ne_of_mem_internalNodes (hP p hpP).1 hv
      have hs_star : s p ∈ T.starLeaves v w := hsc.resolve_left hsv
      exact ⟨hpP, Or.inl ⟨hs_star, fun ht ↦ hnot_loc ⟨hs_star, ht⟩⟩⟩
    · have htv : t p ≠ v := leaf_ne_of_mem_internalNodes (hP p hpP).2.1 hv
      have ht_star : t p ∈ T.starLeaves v w := htc.resolve_left htv
      exact ⟨hpP, Or.inr ⟨fun hs ↦ hnot_loc ⟨hs, ht_star⟩, ht_star⟩⟩
  · rintro ⟨hpP, ⟨hs_star, ht_not⟩ | ⟨hs_not, ht_star⟩⟩
    · exact ⟨⟨hpP, fun ⟨_, ht⟩ ↦ ht_not ht⟩, Or.inl (Or.inr hs_star)⟩
    · exact ⟨⟨hpP, fun ⟨hs, _⟩ ↦ hs_not hs⟩, Or.inr (Or.inr ht_star)⟩

/-- At every surviving vertex `z` other than `v`, `pathsEndingAt` for `survivingPaths` in
`T.contractStar v w` coincides with `pathsEndingAt P s t z.1` in `T`. -/
theorem pathsEndingAt_survivingPaths_of_ne {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] {v w : V} {P : Finset ι} {s t : ι → V}
    {z : T.contractStarVerts v w} (hz : z.1 ≠ v) :
    pathsEndingAt (survivingPaths T v w P s t) (contractEnd T v w ∘ s) (contractEnd T v w ∘ t) z =
      pathsEndingAt P s t z.1 := by
  have hz_not : z.1 ∉ T.starLeaves v w := (T.mem_contractStarVerts_iff).mp z.2
  have hend_iff : ∀ x : V, contractEnd T v w x = z ↔ x = z.1 := fun x ↦ by
    by_cases hx : x ∈ T.starLeaves v w
    · rw [contractEnd_of_mem_starLeaves hx]
      exact ⟨fun h ↦ (hz (congrArg Subtype.val h.symm)).elim, fun h ↦ (hz_not (h ▸ hx)).elim⟩
    · rw [contractEnd_of_notMem_starLeaves hx, Subtype.ext_iff]
  ext p
  simp only [mem_pathsEndingAt_iff, mem_survivingPaths_iff, Function.comp_apply, hend_iff]
  refine ⟨fun ⟨⟨hpP, _⟩, h⟩ ↦ ⟨hpP, h⟩, fun ⟨hpP, h⟩ ↦ ⟨⟨hpP, ?_⟩, h⟩⟩
  rcases h with hs | ht
  · exact fun ⟨hs_star, _⟩ ↦ hz_not (hs ▸ hs_star)
  · exact fun ⟨_, ht_star⟩ ↦ hz_not (ht ▸ ht_star)

private theorem retained_edge_ne_starLeaf_edge {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] {v w x : V} (hx : x ∈ T.starLeaves v w)
    (a b : T.contractStarVerts v w) : s(a.1, b.1) ≠ s(x, v) := by
  intro heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨ha, _⟩ | ⟨_, hb⟩
  · exact ((T.mem_contractStarVerts_iff).mp a.2) (ha ▸ hx)
  · exact ((T.mem_contractStarVerts_iff).mp b.2) (hb ▸ hx)

/-- No local path of an attached star `(v, w)` uses any edge whose endpoints both lie in
`T.contractStarVerts v w`. -/
theorem not_usesEdge_of_mem_localPaths {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {v w : V} {P : Finset ι} {s t : ι → V}
    (hP : IsLeafPathSystem T P s t) {p : ι} (hp : p ∈ localPaths T v w P s t)
    (a b : T.contractStarVerts v w) : ¬usesEdge hT s t p s(a.1, b.1) := by
  rw [isLeafPathSystem_iff] at hP
  obtain ⟨hpP, hs_star, ht_star⟩ := mem_localPaths_iff.mp hp
  rw [usesEdge_iff, hT.uniquePath_local_edges hs_star ht_star (hP p hpP).2.2]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (h1 | h2)
  · exact retained_edge_ne_starLeaf_edge hs_star a b h1
  · exact retained_edge_ne_starLeaf_edge ht_star a b (h2.trans Sym2.eq_swap)

/-- A surviving path `p` uses a retained edge `s(a, b)` in `T.contractStar v w` if and only if it
uses `s(a.1, b.1)` in `T`. -/
theorem usesEdge_survivingPaths_iff {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {v w : V} (hv : v ∈ T.internalNodes)
    (hadj : T.Adj v w) (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves)
    {P : Finset ι} {s t : ι → V} (hP : IsLeafPathSystem T P s t)
    {p : ι} (hp : p ∈ survivingPaths T v w P s t) (a b : T.contractStarVerts v w) :
    usesEdge (hT.isTree_contractStar hadj hleaves)
        (contractEnd T v w ∘ s) (contractEnd T v w ∘ t) p s(a, b) ↔
      usesEdge hT s t p s(a.1, b.1) := by
  rw [isLeafPathSystem_iff] at hP
  obtain ⟨hpP, hnot_loc⟩ := mem_survivingPaths_iff.mp hp
  obtain ⟨hs_leaf, ht_leaf, -⟩ := hP p hpP
  set hT' := hT.isTree_contractStar hadj hleaves
  set s' := contractEnd T v w ∘ s
  set t' := contractEnd T v w ∘ t
  have hinj : Function.Injective (Sym2.map (Subtype.val : T.contractStarVerts v w → V)) :=
    Sym2.map.injective Subtype.val_injective
  have hmap_iff : usesEdge hT' s' t' p s(a, b) ↔
      s(a.1, b.1) ∈ (hT.uniquePath (s' p).1 (t' p).1).edges := by
    rw [usesEdge_iff, ← hT.uniquePath_contractStar_edges hadj hleaves (s' p) (t' p),
      ← Sym2.map_mk Subtype.val a b, List.mem_map_of_injective hinj]
  rw [hmap_iff, usesEdge_iff]
  by_cases hs_star : s p ∈ T.starLeaves v w
  · have ht_not : t p ∉ T.starLeaves v w := fun ht ↦ hnot_loc ⟨hs_star, ht⟩
    have htv : (t' p).1 ≠ v := by
      dsimp [t']
      rw [contractEnd_val_of_notMem_starLeaves ht_not]
      exact leaf_ne_of_mem_internalNodes ht_leaf hv
    have hs_val : (s' p).1 = v := by
      dsimp [s']
      rw [contractEnd_of_mem_starLeaves hs_star]
    have ht_val : (t' p).1 = t p := by
      dsimp [t']
      rw [contractEnd_val_of_notMem_starLeaves ht_not]
    rw [hs_val]
    have hcross := (hT.uniquePath_crossing_edges hleaves hs_star (t' p) htv).2 s(a.1, b.1)
      (retained_edge_ne_starLeaf_edge hs_star a b)
    rw [ht_val] at hcross ⊢
    exact hcross.symm
  · by_cases ht_star : t p ∈ T.starLeaves v w
    · have hsv : (s' p).1 ≠ v := by
        dsimp [s']
        rw [contractEnd_val_of_notMem_starLeaves hs_star]
        exact leaf_ne_of_mem_internalNodes hs_leaf hv
      have hs_val : (s' p).1 = s p := by
        dsimp [s']
        rw [contractEnd_val_of_notMem_starLeaves hs_star]
      have ht_val : (t' p).1 = v := by
        dsimp [t']
        rw [contractEnd_of_mem_starLeaves ht_star]
      rw [ht_val, ← hT.uniquePath_reverse v (s' p).1, Walk.edges_reverse, List.mem_reverse,
        ← hT.uniquePath_reverse (t p) (s p), Walk.edges_reverse, List.mem_reverse]
      have hcross := (hT.uniquePath_crossing_edges hleaves ht_star (s' p) hsv).2 s(a.1, b.1)
        (retained_edge_ne_starLeaf_edge ht_star a b)
      rw [hs_val] at hcross ⊢
      exact hcross.symm
    · have hs_val : (s' p).1 = s p := by
        dsimp [s']
        rw [contractEnd_val_of_notMem_starLeaves hs_star]
      have ht_val : (t' p).1 = t p := by
        dsimp [t']
        rw [contractEnd_val_of_notMem_starLeaves ht_star]
      rw [hs_val, ht_val]

/-- A path `p ∈ P` uses the connecting edge `s(v, w)` of an attached star `(v, w)` if and only if
`p ∈ crossingPaths T v w P s t`. -/
theorem usesEdge_iff_mem_crossingPaths {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {v w : V} (hv : v ∈ T.internalNodes)
    (hadj : T.Adj v w) (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves)
    {P : Finset ι} {s t : ι → V} (hP : IsLeafPathSystem T P s t) {p : ι} (hp : p ∈ P) :
    usesEdge hT s t p s(v, w) ↔ p ∈ crossingPaths T v w P s t := by
  let v₀ : T.contractStarVerts v w := ⟨v, T.self_mem_contractStarVerts v w⟩
  let w₀ : T.contractStarVerts v w := ⟨w, T.target_mem_contractStarVerts v w⟩
  by_cases hloc : s p ∈ T.starLeaves v w ∧ t p ∈ T.starLeaves v w
  · have hp_loc : p ∈ localPaths T v w P s t := mem_localPaths_iff.mpr ⟨hp, hloc⟩
    have hnu : ¬usesEdge hT s t p s(v, w) :=
      not_usesEdge_of_mem_localPaths hT hP hp_loc v₀ w₀
    have hnc : p ∉ crossingPaths T v w P s t := fun hc ↦
      Finset.disjoint_left.mp disjoint_survivingPaths_localPaths
        (crossingPaths_subset_survivingPaths hc) hp_loc
    exact iff_of_false hnu hnc
  · have hp_surv : p ∈ survivingPaths T v w P s t := mem_survivingPaths_iff.mpr ⟨hp, hloc⟩
    have hP' := isLeafPathSystem_survivingPaths hT hv hadj hleaves hP
    have hv₀_leaf : v₀ ∈ (T.contractStar v w).leaves :=
      (mem_leaves_contractStar_iff hT hadj hleaves).mpr (Or.inl rfl)
    have hadj' : (T.contractStar v w).Adj v₀ w₀ := (T.contractStar_adj v w v₀ w₀).mpr hadj
    rw [← usesEdge_survivingPaths_iff hT hv hadj hleaves hP hp_surv v₀ w₀,
      usesEdge_leaf_edge_iff (hT.isTree_contractStar hadj hleaves)
        ((isLeafPathSystem_iff.mp hP') p hp_surv).2.2 hv₀_leaf hadj',
      ← pathsEndingAt_survivingPaths_center hv hP, mem_pathsEndingAt_iff]
    exact ⟨fun h ↦ ⟨hp_surv, h⟩, fun h ↦ h.2⟩

/-- The cardinality of `crossingPaths T v w P s t` equals `edgeLoad hT s t P s(v, w)`. -/
theorem card_crossingPaths_eq_edgeLoad {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {v w : V} (hv : v ∈ T.internalNodes)
    (hadj : T.Adj v w) (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves)
    {P : Finset ι} {s t : ι → V} (hP : IsLeafPathSystem T P s t) :
    (crossingPaths T v w P s t).card = edgeLoad hT s t P s(v, w) := by
  rw [edgeLoad_eq_card_filter]
  refine congrArg Finset.card (Finset.ext fun p ↦ ?_)
  simp only [Finset.mem_filter]
  by_cases hp : p ∈ P
  · simp only [hp, true_and, ← usesEdge_iff]
    exact (usesEdge_iff_mem_crossingPaths hT hv hadj hleaves hP hp).symm
  · exact iff_of_false (fun h ↦ hp (crossingPaths_subset h)) (fun h ↦ hp h.1)

/-- On every retained edge `s(a, b)` of `T.contractStar v w`, the load of `survivingPaths` equals
the load of `P` on `s(a.1, b.1)` in `T`. -/
theorem edgeLoad_survivingPaths_eq {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {v w : V} (hv : v ∈ T.internalNodes)
    (hadj : T.Adj v w) (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves)
    {P : Finset ι} {s t : ι → V} (hP : IsLeafPathSystem T P s t)
    (a b : T.contractStarVerts v w) :
    edgeLoad (hT.isTree_contractStar hadj hleaves)
        (contractEnd T v w ∘ s) (contractEnd T v w ∘ t) (survivingPaths T v w P s t) s(a, b) =
      edgeLoad hT s t P s(a.1, b.1) := by
  rw [edgeLoad_eq_card_filter, edgeLoad_eq_card_filter]
  refine congrArg Finset.card (Finset.ext fun p ↦ ?_)
  simp only [Finset.mem_filter, ← usesEdge_iff]
  constructor
  · rintro ⟨hp_surv, huse⟩
    exact ⟨survivingPaths_subset hp_surv,
      (usesEdge_survivingPaths_iff hT hv hadj hleaves hP hp_surv a b).mp huse⟩
  · rintro ⟨hpP, huse⟩
    have hnot_loc : ¬(s p ∈ T.starLeaves v w ∧ t p ∈ T.starLeaves v w) := fun hloc ↦
      not_usesEdge_of_mem_localPaths hT hP (mem_localPaths_iff.mpr ⟨hpP, hloc⟩) a b huse
    have hp_surv : p ∈ survivingPaths T v w P s t := mem_survivingPaths_iff.mpr ⟨hpP, hnot_loc⟩
    exact ⟨hp_surv, (usesEdge_survivingPaths_iff hT hv hadj hleaves hP hp_surv a b).mpr huse⟩

/-- If `col` agrees with `col₀` on `survivingPaths T v w P s t`, then for every color `c` and
every retained edge `s(a, b)`, the `c`-load of `P` on `s(a.1, b.1)` in `T` equals the `c`-load of
`survivingPaths` on `s(a, b)` in `T.contractStar v w`. -/
theorem colorLoad_retained_edge_eq {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {v w : V} (hv : v ∈ T.internalNodes)
    (hadj : T.Adj v w) (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves)
    {P : Finset ι} {s t : ι → V} (hP : IsLeafPathSystem T P s t)
    {α : Type*} {col₀ col : ι → α} (hagree : ∀ p ∈ survivingPaths T v w P s t, col p = col₀ p)
    (c : α) (a b : T.contractStarVerts v w) :
    {p : ι | p ∈ P ∧ col p = c ∧ usesEdge hT s t p s(a.1, b.1)}.ncard =
      {p : ι | p ∈ survivingPaths T v w P s t ∧ col₀ p = c ∧
        usesEdge (hT.isTree_contractStar hadj hleaves)
          (contractEnd T v w ∘ s) (contractEnd T v w ∘ t) p s(a, b)}.ncard := by
  refine congrArg Set.ncard (Set.ext fun p ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hpP, hcol, huse⟩
    have hnot_loc : ¬(s p ∈ T.starLeaves v w ∧ t p ∈ T.starLeaves v w) := fun hloc ↦
      not_usesEdge_of_mem_localPaths hT hP (mem_localPaths_iff.mpr ⟨hpP, hloc⟩) a b huse
    have hp_surv : p ∈ survivingPaths T v w P s t := mem_survivingPaths_iff.mpr ⟨hpP, hnot_loc⟩
    exact ⟨hp_surv, (hagree p hp_surv) ▸ hcol,
      (usesEdge_survivingPaths_iff hT hv hadj hleaves hP hp_surv a b).mpr huse⟩
  · rintro ⟨hp_surv, hcol₀, huse⟩
    exact ⟨survivingPaths_subset hp_surv, (hagree p hp_surv).trans hcol₀,
      (usesEdge_survivingPaths_iff hT hv hadj hleaves hP hp_surv a b).mp huse⟩

/-- Polymorphic capacity restoration across an attached-star contraction: if `col₀ : ι → α` is
capacity-valid on `(T.contractStar v w, survivingPaths)`, and `col : ι → α` agrees with `col₀` on
`survivingPaths` while assigning pairwise distinct colors within each bin at `T.starLeaves v w`,
then `col` is a capacity-valid coloring of `P` on `T`. -/
theorem isValidPathColoring_of_contractStar_of_starLeaves {T : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel T.Adj] (hT : T.IsTree) {v w : V}
    (hv : v ∈ T.internalNodes) (hadj : T.Adj v w)
    (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves) {u : Sym2 V → ℕ}
    {P : Finset ι} [DecidableEq ι] {s t : ι → V} (hP : IsLeafPathSystem T P s t)
    {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    (hstar_cap : ∀ a ∈ T.starLeaves v w, ∀ y : V, T.Adj a y → (bins a).parts.card ≤ u s(a, y))
    {α : Type*} {col₀ col : ι → α}
    (hcol₀ : IsValidPathColoring (T.contractStar v w) (hT.isTree_contractStar hadj hleaves)
      (contractCap T v w u) (survivingPaths T v w P s t)
      (contractEnd T v w ∘ s) (contractEnd T v w ∘ t) col₀)
    (hagree : ∀ p ∈ survivingPaths T v w P s t, col p = col₀ p)
    (hstar_inj : ∀ a ∈ T.starLeaves v w, ∀ B ∈ (bins a).parts, Set.InjOn col (B : Set ι)) :
    IsValidPathColoring T hT u P s t col := by
  rw [isValidPathColoring_iff] at hcol₀ ⊢
  intro c e he
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : T.Adj x y := T.mem_edgeSet.mp he
    by_cases hx : x ∈ T.starLeaves v w
    · exact colorLoad_leaf_edge_le_of_respectsLeafBins hT hP
        (hstar_inj x hx) (hleaves x hx) hxy (hstar_cap x hx y hxy) c
    · by_cases hy : y ∈ T.starLeaves v w
      · rw [Sym2.eq_swap]
        exact colorLoad_leaf_edge_le_of_respectsLeafBins hT hP
          (hstar_inj y hy) (hleaves y hy) hxy.symm (hstar_cap y hy x hxy.symm) c
      · let a : T.contractStarVerts v w := ⟨x, (T.mem_contractStarVerts_iff).mpr hx⟩
        let b : T.contractStarVerts v w := ⟨y, (T.mem_contractStarVerts_iff).mpr hy⟩
        have hab : s(a, b) ∈ (T.contractStar v w).edgeSet :=
          (T.contractStar v w).mem_edgeSet.mpr ((T.contractStar_adj v w a b).mpr hxy)
        rw [colorLoad_retained_edge_eq hT hv hadj hleaves hP hagree c a b]
        simpa using hcol₀ c s(a, b) hab

/-- Polymorphic capacity restoration under `RespectsLeafBins T bins col`. -/
theorem isValidPathColoring_of_contractStar {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {v w : V} (hv : v ∈ T.internalNodes) (hadj : T.Adj v w)
    (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves) {u : Sym2 V → ℕ}
    {P : Finset ι} [DecidableEq ι] {s t : ι → V} (hP : IsLeafPathSystem T P s t)
    {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    (hbins_cap : ∀ a ∈ T.leaves, ∀ y : V, T.Adj a y → (bins a).parts.card ≤ u s(a, y))
    {α : Type*} {col₀ col : ι → α}
    (hcol₀ : IsValidPathColoring (T.contractStar v w) (hT.isTree_contractStar hadj hleaves)
      (contractCap T v w u) (survivingPaths T v w P s t)
      (contractEnd T v w ∘ s) (contractEnd T v w ∘ t) col₀)
    (hagree : ∀ p ∈ survivingPaths T v w P s t, col p = col₀ p)
    (hresp : RespectsLeafBins T bins col) :
    IsValidPathColoring T hT u P s t col :=
  isValidPathColoring_of_contractStar_of_starLeaves hT hv hadj hleaves hP
    (fun a ha ↦ hbins_cap a (hleaves a ha)) hcol₀ hagree
    (fun a ha ↦ (respectsLeafBins_iff.mp hresp) a (hleaves a ha))

end StarContractionPaths

end Papers.arxiv_2609_07949
