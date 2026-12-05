module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Troyanov, "The Isoperimetric Problem
   in Regular Trees", arXiv:2604.18769, https://arxiv.org/abs/2604.18769. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18769.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Abstract Stem Diagrams

Section 7.3 formalization for Marc Troyanov, *The Isoperimetric Problem in Regular Trees*
(`arXiv:2604.18769`, `RegularTrees.tex:1421-1751`), proved under standard Lean axioms on canonical
`SimpleGraph` carriers from `Mathlib`, `PaperLib`, and `Basic.lean`.

## Main declarations

- **Stem diagrams and branching excess**: `IsStemDiagram`, `IsTrivialStem`, `tauStar`,
  `IsStemDiagram.subsingleton_of_empty_red`, `IsStemDiagram.nonempty_red_iff_two_le_card`,
  `IsStemDiagram.two_le_degree_of_mem_red`.
- **Inequalities, edge count, and stem bounds**: `basicstemequ`, `lem_graphcount`,
  `tauStar_eq_card_sub_one_sub_eulerChar`, `cor_stem_bounds`, `maxDegree_le_tauStar_add_one`.
- **General constructions**: `isStemDiagram_leafColoring`, `subdivideRedEdge`,
  `subdivideRedEdge_isTree`, `subdivideRedEdge_isStemDiagram`.
- **Small stem diagrams (`τ* ≤ 3`)**: concrete `IsStemDiagram` instances and exact invariants
  `(r, m, l, tauStar)` covering all 12 isomorphism classes with `τ* ≤ 3` (`τ* = 0, 1, 2, 3`).

## Source correspondence

Corresponds to Section 7.3 (`\label{sec.stemdiagrams}`, `RegularTrees.tex:1421-1751`):
- `\label{def.stemdiagram}` (`RegularTrees.tex:1426-1443`): `IsStemDiagram`, `IsTrivialStem`,
  `tauStar`.
- `\eqref{basicstemequ}` (`RegularTrees.tex:1444-1456`): `basicstemequ`.
- `\label{lem.graphcount}` (`RegularTrees.tex:1460-1489`): `lem_graphcount`.
- `\label{cor.stem-bounds}` (`RegularTrees.tex:1493-1517`): `cor_stem_bounds`.
- Max degree remark (`RegularTrees.tex:1540`): `maxDegree_le_tauStar_add_one`.
- Examples with `τ* ≤ 3` (`RegularTrees.tex:1542-1715`): `stemTau0`, `stemTau1`,
  `stemTau2_star`, `stemTau2_redEdge`, `stemTau2_alt`, `stemTau3_star`, `stemTau3_fork`,
  `stemTau3_subdivFork`, `stemTau3_altPath`, `stemTau3_mixedPath`, `stemTau3_redPath`,
  `stemTau3_branch`.
- General family (`RegularTrees.tex:1719-1741`): `isStemDiagram_leafColoring`,
  `subdivideRedEdge_isStemDiagram`.

## Formalization Notes

None for Section 7.3. (In `IsStemDiagram`, `B.Nonempty` encodes the requirement from
`\label{def.stemdiagram}` that a one-vertex trivial stem diagram consists of a single blue vertex
rather than an empty blue set.)
-/

public section

namespace Papers.arxiv_2604_18769

open SimpleGraph

/-! ### 1. Stem Diagrams, Trivial Stems, and Branching Excess -/

section StemDefinitions

variable {V W : Type*}

/-- An **abstract stem diagram** `G` partitioned into red vertices `R` and blue vertices `B`:
`G` is a finite tree, `B` is an independent set, every leaf of `G` belongs to `B`, and `B` is
nonempty (so a one-vertex tree consists of a single blue vertex). -/
def IsStemDiagram (G : SimpleGraph V) (R B : Set V) : Prop :=
  Finite V ∧ R ∪ B = Set.univ ∧ Disjoint R B ∧ G.IsTree ∧ G.IsIndepSet B ∧
    (∀ v, G.IsLeaf v → v ∈ B) ∧ B.Nonempty

/-- Definitional expansion of `IsStemDiagram`. -/
theorem isStemDiagram_def (G : SimpleGraph V) (R B : Set V) :
    IsStemDiagram G R B =
      (Finite V ∧ R ∪ B = Set.univ ∧ Disjoint R B ∧ G.IsTree ∧ G.IsIndepSet B ∧
        (∀ v, G.IsLeaf v → v ∈ B) ∧ B.Nonempty) := by
  rfl

/-- Equivalence characterization of `IsStemDiagram`. -/
@[simp]
theorem isStemDiagram_iff {G : SimpleGraph V} {R B : Set V} :
    IsStemDiagram G R B ↔
      Finite V ∧ R ∪ B = Set.univ ∧ Disjoint R B ∧ G.IsTree ∧ G.IsIndepSet B ∧
        (∀ v, G.IsLeaf v → v ∈ B) ∧ B.Nonempty := by
  rfl

/-- On a graph with at least two vertices, `B.Nonempty` follows automatically from `G.IsTree` and
`∀ v, G.IsLeaf v → v ∈ B`. -/
theorem IsStemDiagram.of_two_le_card {G : SimpleGraph V} {R B : Set V} (hfin : Finite V)
    (h2 : 2 ≤ Nat.card V) (huniv : R ∪ B = Set.univ) (hdisj : Disjoint R B) (htree : G.IsTree)
    (hindep : G.IsIndepSet B) (hleaf : ∀ v, G.IsLeaf v → v ∈ B) : IsStemDiagram G R B := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, _, _, hdu, _⟩ := htree.exists_ne_and_degree_eq_one
  exact (isStemDiagram_iff).mpr
    ⟨hfin, huniv, hdisj, htree, hindep, hleaf, ⟨u, hleaf u (isLeaf_iff_degree_eq_one.mpr hdu)⟩⟩

theorem IsStemDiagram.finite {G : SimpleGraph V} {R B : Set V} (h : IsStemDiagram G R B) :
    Finite V := ((isStemDiagram_iff).mp h).1

theorem IsStemDiagram.union_eq_univ {G : SimpleGraph V} {R B : Set V}
    (h : IsStemDiagram G R B) : R ∪ B = Set.univ := ((isStemDiagram_iff).mp h).2.1

theorem IsStemDiagram.disjoint {G : SimpleGraph V} {R B : Set V} (h : IsStemDiagram G R B) :
    Disjoint R B := ((isStemDiagram_iff).mp h).2.2.1

theorem IsStemDiagram.isTree {G : SimpleGraph V} {R B : Set V} (h : IsStemDiagram G R B) :
    G.IsTree := ((isStemDiagram_iff).mp h).2.2.2.1

theorem IsStemDiagram.isIndepSet_blue {G : SimpleGraph V} {R B : Set V}
    (h : IsStemDiagram G R B) : G.IsIndepSet B := ((isStemDiagram_iff).mp h).2.2.2.2.1

theorem IsStemDiagram.mem_blue_of_isLeaf {G : SimpleGraph V} {R B : Set V}
    (h : IsStemDiagram G R B) {v : V} (hv : G.IsLeaf v) : v ∈ B :=
  ((isStemDiagram_iff).mp h).2.2.2.2.2.1 v hv

theorem IsStemDiagram.nonempty_blue {G : SimpleGraph V} {R B : Set V}
    (h : IsStemDiagram G R B) : B.Nonempty := ((isStemDiagram_iff).mp h).2.2.2.2.2.2

theorem IsStemDiagram.finite_red {G : SimpleGraph V} {R B : Set V} (h : IsStemDiagram G R B) :
    R.Finite := by
  have _ : Finite V := h.finite
  exact Set.toFinite R

theorem IsStemDiagram.finite_blue {G : SimpleGraph V} {R B : Set V} (h : IsStemDiagram G R B) :
    B.Finite := by
  have _ : Finite V := h.finite
  exact Set.toFinite B

theorem IsStemDiagram.mem_red_or_mem_blue {G : SimpleGraph V} {R B : Set V}
    (h : IsStemDiagram G R B) (v : V) : v ∈ R ∨ v ∈ B := by
  have hv : v ∈ R ∪ B := h.union_eq_univ.symm ▸ Set.mem_univ v
  exact hv

theorem IsStemDiagram.notMem_blue_of_mem_red {G : SimpleGraph V} {R B : Set V}
    (h : IsStemDiagram G R B) {v : V} (hv : v ∈ R) : v ∉ B :=
  Set.disjoint_left.mp h.disjoint hv

theorem IsStemDiagram.notMem_red_of_mem_blue {G : SimpleGraph V} {R B : Set V}
    (h : IsStemDiagram G R B) {v : V} (hv : v ∈ B) : v ∉ R :=
  Set.disjoint_right.mp h.disjoint hv

theorem IsStemDiagram.compl_red_eq_blue {G : SimpleGraph V} {R B : Set V}
    (h : IsStemDiagram G R B) : Rᶜ = B := by
  ext v
  exact ⟨fun hv ↦ (h.mem_red_or_mem_blue v).resolve_left hv, fun hv ↦ h.notMem_red_of_mem_blue hv⟩

theorem IsStemDiagram.compl_blue_eq_red {G : SimpleGraph V} {R B : Set V}
    (h : IsStemDiagram G R B) : Bᶜ = R := by
  rw [← h.compl_red_eq_blue, compl_compl]

theorem IsStemDiagram.ncard_red_add_ncard_blue {G : SimpleGraph V} {R B : Set V}
    (h : IsStemDiagram G R B) : R.ncard + B.ncard = Nat.card V := by
  have _ : Finite V := h.finite
  rw [← h.compl_red_eq_blue]
  exact Set.ncard_add_ncard_compl R

/-- Graph isomorphisms preserve stem diagrams. -/
theorem Iso.isStemDiagram_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (R B : Set V) : IsStemDiagram H (e '' R) (e '' B) ↔ IsStemDiagram G R B := by
  rw [Papers.arxiv_2604_18769.isStemDiagram_iff,
    Papers.arxiv_2604_18769.isStemDiagram_iff]
  have hfin : Finite W ↔ Finite V := e.toEquiv.symm.finite_iff
  have huniv : e '' R ∪ e '' B = Set.univ ↔ R ∪ B = Set.univ := by
    rw [← Set.image_union]
    constructor
    · intro hU
      ext v
      simp only [Set.mem_univ, iff_true]
      have hv : e v ∈ e '' (R ∪ B) := hU.symm ▸ Set.mem_univ (e v)
      rcases hv with ⟨x, hx, hxe⟩
      exact e.injective hxe ▸ hx
    · intro hU
      rw [hU]
      ext w
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨e.symm w, trivial, e.apply_symm_apply w⟩⟩
  have hdisj : Disjoint (e '' R) (e '' B) ↔ Disjoint R B :=
    Set.disjoint_image_iff e.injective
  have hindep : H.IsIndepSet (e '' B) ↔ G.IsIndepSet B := by
    refine ⟨fun hI x hx y hy hne hadj ↦
        hI (Set.mem_image_of_mem e hx) (Set.mem_image_of_mem e hy) (e.injective.ne hne)
          (e.map_adj_iff.mpr hadj),
      fun hI u hu v hv hne hadj ↦ ?_⟩
    rcases hu with ⟨x, hx, rfl⟩
    rcases hv with ⟨y, hy, rfl⟩
    exact hI hx hy (fun hxy ↦ hne (congrArg e hxy)) (e.map_adj_iff.mp hadj)
  have hleaf : (∀ w, H.IsLeaf w → w ∈ e '' B) ↔ (∀ v, G.IsLeaf v → v ∈ B) := by
    refine ⟨fun hw v hv ↦ ?_, fun hv w hw ↦ ?_⟩
    · rcases hw (e v) ((e.isLeaf_iff v).mp hv) with ⟨x, hx, hxe⟩
      exact e.injective hxe ▸ hx
    · refine ⟨e.symm w, hv (e.symm w) ((e.isLeaf_iff (e.symm w)).mpr ?_), e.apply_symm_apply w⟩
      simpa using hw
  rw [hfin, huniv, hdisj, e.isTree_iff, hindep, hleaf, Set.image_nonempty]

/-- Every red vertex in a stem diagram is non-leaf and has at least two neighbors. -/
theorem IsStemDiagram.two_le_ncard_neighborSet_of_mem_red {G : SimpleGraph V} {R B : Set V}
    (h : IsStemDiagram G R B) {x : V} (hx : x ∈ R) : 2 ≤ (G.neighborSet x).ncard := by
  classical
  have _ : Finite V := h.finite
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨b, hb⟩ := h.nonempty_blue
  have hxb : x ≠ b := fun heq ↦ h.notMem_blue_of_mem_red hx (heq ▸ hb)
  have _ : Nontrivial V := ⟨⟨x, b, hxb⟩⟩
  have hnotleaf : ¬ G.IsLeaf x := fun hl ↦ h.notMem_blue_of_mem_red hx (h.mem_blue_of_isLeaf hl)
  have hnonleaf : G.IsNonLeaf x := (isNonLeaf_iff_not_isLeaf h.isTree.connected).mpr hnotleaf
  have hdeg : 2 ≤ G.degree x := (isNonLeaf_iff_two_le_degree).mp hnonleaf
  rwa [← ncard_neighborSet] at hdeg

/-- Every red vertex in a stem diagram has degree at least `2`. -/
theorem IsStemDiagram.two_le_degree_of_mem_red {G : SimpleGraph V} {R B : Set V}
    (h : IsStemDiagram G R B) {x : V} (hx : x ∈ R) [Fintype (G.neighborSet x)] :
    2 ≤ G.degree x := by
  have h2 := h.two_le_ncard_neighborSet_of_mem_red hx
  rwa [ncard_neighborSet] at h2

/-- A stem diagram is **trivial** if `R = ∅`. -/
def IsTrivialStem (R : Set V) : Prop := R = ∅

/-- Definitional expansion of `IsTrivialStem`. -/
theorem isTrivialStem_def (R : Set V) : IsTrivialStem R = (R = ∅) := by
  rfl

/-- Equivalence characterization of `IsTrivialStem`. -/
@[simp]
theorem isTrivialStem_iff {R : Set V} : IsTrivialStem R ↔ R = ∅ := by
  rfl

/-- A trivial stem diagram (`R = ∅`) consists of a single blue vertex. -/
theorem IsStemDiagram.subsingleton_of_empty_red {G : SimpleGraph V} {R B : Set V}
    (h : IsStemDiagram G R B) (hR : R = ∅) :
    Subsingleton V ∧ Nat.card V = 1 ∧ B = Set.univ := by
  have hB : B = Set.univ := by
    have hu := h.union_eq_univ
    rwa [hR, Set.empty_union] at hu
  have hss : Subsingleton V := by
    refine ⟨fun u v ↦ ?_⟩
    by_contra huv
    obtain ⟨p⟩ := h.isTree.connected u v
    cases p with
    | nil => exact huv rfl
    | @cons _ w _ huw _ =>
      exact h.isIndepSet_blue (hB ▸ Set.mem_univ u) (hB ▸ Set.mem_univ w) (G.ne_of_adj huw) huw
  have _ : Nonempty V := h.isTree.connected.nonempty
  exact ⟨hss, Nat.card_unique, hB⟩

/-- A stem diagram is non-trivial (`R.Nonempty`) if and only if it has at least two vertices. -/
theorem IsStemDiagram.nonempty_red_iff_two_le_card {G : SimpleGraph V} {R B : Set V}
    (h : IsStemDiagram G R B) : R.Nonempty ↔ 2 ≤ Nat.card V := by
  have _ : Finite V := h.finite
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨b, hb⟩ := h.nonempty_blue
    have hnt : Nontrivial V := ⟨⟨x, b, fun heq ↦ h.notMem_blue_of_mem_red hx (heq ▸ hb)⟩⟩
    exact Finite.one_lt_card_iff_nontrivial.mpr hnt
  · intro h2
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hcard := (h.subsingleton_of_empty_red hne).2.1
    omega

/-- The **branching excess** `τ*(G*) = ∑ x ∈ R, (deg_G(x) - 1)` of a stem diagram. -/
noncomputable def tauStar (G : SimpleGraph V) (R : Set V) : ℕ :=
  let _ := Classical.propDecidable
  if hR : R.Finite then ∑ x ∈ hR.toFinset, ((G.neighborSet x).ncard - 1) else 0

/-- Definitional expansion of `tauStar`. -/
theorem tauStar_def (G : SimpleGraph V) (R : Set V) :
    tauStar G R =
      (let _ := Classical.propDecidable
       if hR : R.Finite then ∑ x ∈ hR.toFinset, ((G.neighborSet x).ncard - 1) else 0) := by
  rfl

/-- Sum expansion of `tauStar` in terms of neighbor-set cardinalities. -/
theorem tauStar_eq_sum_ncard (G : SimpleGraph V) {R : Set V} (hR : R.Finite) :
    tauStar G R = ∑ x ∈ hR.toFinset, ((G.neighborSet x).ncard - 1) := by
  classical
  rw [tauStar_def]
  split_ifs
  rfl

/-- Sum expansion of `tauStar` in terms of `G.degree` for locally finite graphs. -/
theorem tauStar_eq_sum (G : SimpleGraph V) [G.LocallyFinite] {R : Set V} (hR : R.Finite) :
    tauStar G R = ∑ x ∈ hR.toFinset, (G.degree x - 1) := by
  rw [tauStar_eq_sum_ncard G hR]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [ncard_neighborSet]

/-- Sum expansion of `tauStar` over an explicit `Finset V`. -/
theorem tauStar_eq_sum_finset (G : SimpleGraph V) [G.LocallyFinite] (s : Finset V) :
    tauStar G (s : Set V) = ∑ x ∈ s, (G.degree x - 1) := by
  rw [tauStar_eq_sum G s.finite_toSet]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp

/-- The branching excess of an empty red set is `0`. -/
@[simp]
theorem tauStar_empty (G : SimpleGraph V) : tauStar G ∅ = 0 := by
  rw [tauStar_eq_sum_ncard G Set.finite_empty]
  simp

/-- Graph isomorphisms preserve `tauStar`. -/
theorem Iso.tauStar_image {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (R : Set V) :
    tauStar H (e '' R) = tauStar G R := by
  classical
  by_cases hR : R.Finite
  · have himg : (e '' R).Finite := hR.image e
    rw [tauStar_eq_sum_ncard H himg, tauStar_eq_sum_ncard G hR]
    have heq : himg.toFinset = hR.toFinset.image e := by
      ext w
      simp [Set.mem_image]
    rw [heq, Finset.sum_image (fun x _ y _ hxy ↦ e.injective hxy)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have himgN : H.neighborSet (e x) = e '' G.neighborSet x := by
      ext w
      simp only [mem_neighborSet, Set.mem_image]
      exact ⟨fun hw ↦ ⟨e.symm w, e.map_adj_iff.mp (by simpa using hw), e.apply_symm_apply w⟩,
        fun ⟨y, hy, hye⟩ ↦ hye ▸ e.map_adj_iff.mpr hy⟩
    rw [himgN, Set.ncard_image_of_injective _ e.injective]
  · have himg : ¬ (e '' R).Finite := fun hf ↦
      hR (hf.of_finite_image e.injective.injOn)
    rw [tauStar_def, tauStar_def]
    split_ifs
    rfl

end StemDefinitions

/-! ### 2. Basic Inequalities, Edge-Count Identity, and Stem Bounds -/

section StemInequalities

variable {V : Type*}

/-- Every non-trivial stem diagram has at least `2` blue vertices. -/
theorem IsStemDiagram.two_le_ncard_blue {G : SimpleGraph V} {R B : Set V}
    (h : IsStemDiagram G R B) (hR : R.Nonempty) : 2 ≤ B.ncard := by
  classical
  have _ : Finite V := h.finite
  let _ : Fintype V := Fintype.ofFinite V
  have h2 : 2 ≤ Nat.card V := h.nonempty_red_iff_two_le_card.mp hR
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv, hdu, hdv⟩ := h.isTree.exists_ne_and_degree_eq_one
  have huB : u ∈ B := h.mem_blue_of_isLeaf (isLeaf_iff_degree_eq_one.mpr hdu)
  have hvB : v ∈ B := h.mem_blue_of_isLeaf (isLeaf_iff_degree_eq_one.mpr hdv)
  have hsub : ({u, v} : Set V) ⊆ B := by rintro w (rfl | rfl) <;> assumption
  have hle := Set.ncard_le_ncard hsub h.finite_blue
  rwa [Set.ncard_pair huv] at hle

/-- In any stem diagram, `|R| ≤ τ*(G*)`. -/
theorem IsStemDiagram.ncard_red_le_tauStar {G : SimpleGraph V} {R B : Set V}
    (h : IsStemDiagram G R B) : R.ncard ≤ tauStar G R := by
  rw [tauStar_eq_sum_ncard G h.finite_red, Set.ncard_eq_toFinset_card R h.finite_red,
    Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have h2 := h.two_le_ncard_neighborSet_of_mem_red (h.finite_red.mem_toFinset.mp hx)
  omega

/-- For any non-trivial stem diagram, `χ(G*[R]) = |R| - |E(G*[R])| ≥ 1`. -/
theorem IsStemDiagram.one_le_eulerChar_induce_red {G : SimpleGraph V} {R B : Set V}
    (h : IsStemDiagram G R B) (hR : R.Nonempty) :
    1 ≤ (R.ncard : ℤ) - ((G.induce R).edgeSet.ncard : ℤ) := by
  have _ : Finite R := h.finite_red.to_subtype
  have _ : Nonempty R := hR.to_subtype
  have hle := (h.isTree.isAcyclic.induce R).ncard_edgeSet_add_one_le_card
  rw [Nat.card_coe_set_eq] at hle
  omega

/-- **Basic stem inequalities (`\eqref{basicstemequ}`, `RegularTrees.tex:1445-1447`)**:
For any non-trivial stem diagram, `m ≥ 2`, `1 ≤ r ≤ τ*`, and `r - l ≥ 1`. -/
theorem basicstemequ {G : SimpleGraph V} {R B : Set V} (h : IsStemDiagram G R B)
    (hR : R.Nonempty) :
    2 ≤ B.ncard ∧ 1 ≤ R.ncard ∧ R.ncard ≤ tauStar G R ∧
      1 ≤ (R.ncard : ℤ) - ((G.induce R).edgeSet.ncard : ℤ) :=
  ⟨h.two_le_ncard_blue hR, hR.ncard_pos h.finite_red, h.ncard_red_le_tauStar,
    h.one_le_eulerChar_induce_red hR⟩

private theorem card_edgeFinset_induce_add_blue {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {R B : Set V} (h : IsStemDiagram G R B) :
    G.edgeFinset.card = (G.induce R).edgeSet.ncard +
      ∑ b ∈ h.finite_blue.toFinset, G.degree b := by
  classical
  let E_B : Finset (Sym2 V) := h.finite_blue.toFinset.biUnion fun b ↦ G.incidenceFinset b
  have hdisj : (h.finite_blue.toFinset : Set V).PairwiseDisjoint
      (fun b ↦ G.incidenceFinset b) := by
    intro b₁ hb₁ b₂ hb₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    rw [mem_incidenceFinset] at he₁ he₂
    have heq : e = s(b₁, b₂) := (G.incidenceSet_inter_incidenceSet_subset hne) ⟨he₁, he₂⟩
    have hadj : G.Adj b₁ b₂ := (G.mem_incidenceSet b₁ b₂).mp (heq ▸ he₁)
    have hb₁' : b₁ ∈ B := (h.finite_blue.mem_toFinset).mp hb₁
    have hb₂' : b₂ ∈ B := (h.finite_blue.mem_toFinset).mp hb₂
    exact h.isIndepSet_blue hb₁' hb₂' hne hadj
  have hcard_EB : E_B.card = ∑ b ∈ h.finite_blue.toFinset, G.degree b := by
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun b _ ↦ G.card_incidenceFinset_eq_degree b
  have hEB_sub : E_B ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨b, _, hinc⟩
    exact G.incidenceFinset_subset b hinc
  have hfin_E : (G.induce R).edgeSet.Finite := Set.toFinite _
  have hcomp : G.edgeFinset \ E_B = hfin_E.toFinset.image (Sym2.map Subtype.val) := by
    ext e
    simp only [Finset.mem_sdiff, mem_edgeFinset, Finset.mem_image, Set.Finite.mem_toFinset,
      E_B, Finset.mem_biUnion, mem_incidenceFinset, not_exists, not_and]
    constructor
    · rintro ⟨he, hno⟩
      induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := he
      have huR : u ∈ R := by
        refine (h.mem_red_or_mem_blue u).resolve_right fun huB ↦ ?_
        exact hno u huB ⟨huv, Sym2.mem_mk_left u v⟩
      have hvR : v ∈ R := by
        refine (h.mem_red_or_mem_blue v).resolve_right fun hvB ↦ ?_
        exact hno v hvB ⟨huv, Sym2.mem_mk_right u v⟩
      exact ⟨s(⟨u, huR⟩, ⟨v, hvR⟩), huv, rfl⟩
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with | _ a b =>
      have hab : G.Adj a.1 b.1 := he'
      refine ⟨hab, fun w hwB hinc ↦ ?_⟩
      have hw_mem : w ∈ s(a.1, b.1) := hinc.2
      rcases Sym2.mem_iff.mp hw_mem with rfl | rfl
      · exact h.notMem_blue_of_mem_red a.2 hwB
      · exact h.notMem_blue_of_mem_red b.2 hwB
  have hcard_sdiff : (G.edgeFinset \ E_B).card = (G.induce R).edgeSet.ncard := by
    rw [hcomp, Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      ← Set.ncard_eq_toFinset_card _ hfin_E]
  have hsplit := Finset.card_sdiff_add_card_eq_card hEB_sub
  rw [hcard_sdiff, hcard_EB] at hsplit
  exact hsplit.symm

/-- **Edge-count identity (`\label{lem.graphcount}`, `RegularTrees.tex:1460-1489`)**:
In any stem diagram, `|B| + |E(G[R])| = τ*(G*) + 1`. -/
theorem lem_graphcount {G : SimpleGraph V} {R B : Set V} (h : IsStemDiagram G R B) :
    B.ncard + (G.induce R).edgeSet.ncard = tauStar G R + 1 := by
  classical
  have _ : Finite V := h.finite
  let _ : Fintype V := Fintype.ofFinite V
  have hdisj : Disjoint h.finite_red.toFinset h.finite_blue.toFinset := by
    rw [Finset.disjoint_left]
    intro x hxR hxB
    exact h.notMem_blue_of_mem_red (h.finite_red.mem_toFinset.mp hxR)
      (h.finite_blue.mem_toFinset.mp hxB)
  have hunion : h.finite_red.toFinset ∪ h.finite_blue.toFinset = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, Set.Finite.mem_toFinset]
    exact h.mem_red_or_mem_blue x
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hsum_split : ∑ x ∈ h.finite_red.toFinset, G.degree x +
      ∑ b ∈ h.finite_blue.toFinset, G.degree b = 2 * G.edgeFinset.card := by
    rw [← Finset.sum_union hdisj, hunion, hhand]
  have hedge := card_edgeFinset_induce_add_blue h
  have htree : G.edgeFinset.card + 1 = Nat.card V := by
    have hcard_e := (isTree_iff_connected_and_card.mp h.isTree).2
    rwa [Nat.card_coe_set_eq, ← G.coe_edgeFinset, Set.ncard_coe_finset] at hcard_e
  have htau : tauStar G R + R.ncard = ∑ x ∈ h.finite_red.toFinset, G.degree x := by
    rw [tauStar_eq_sum G h.finite_red, Set.ncard_eq_toFinset_card R h.finite_red,
      Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have h2 := h.two_le_degree_of_mem_red (h.finite_red.mem_toFinset.mp hx)
    omega
  have hcard : R.ncard + B.ncard = Nat.card V := h.ncard_red_add_ncard_blue
  omega

/-- Relation between `τ*(G*)`, the vertex count, and the Euler characteristic of the red
subgraph: `τ*(G*) = |V| - 1 - χ(G[R])`. -/
theorem tauStar_eq_card_sub_one_sub_eulerChar {G : SimpleGraph V} [Finite V] {R B : Set V}
    (h : IsStemDiagram G R B) :
    (tauStar G R : ℤ) = (Nat.card V : ℤ) - 1 - eulerChar (G.induce R) := by
  rw [eulerChar_def, Nat.card_coe_set_eq]
  have hgc := lem_graphcount h
  have hcard := h.ncard_red_add_ncard_blue
  omega

/-- **Stem bounds (`\label{cor.stem-bounds}`, `RegularTrees.tex:1493-1517`)**:
For any non-trivial stem diagram (`R.Nonempty`):
1. `τ* + 2 - r ≤ m ≤ τ* + 1`;
2. `τ* = |V| - 1 - χ(G[R])`;
3. `τ* ≤ |V| - 2`, with equality if and only if `G[R]` is connected. -/
theorem cor_stem_bounds {G : SimpleGraph V} [Finite V] {R B : Set V}
    (h : IsStemDiagram G R B) (hR : R.Nonempty) :
    ((tauStar G R : ℤ) + 2 - (R.ncard : ℤ) ≤ (B.ncard : ℤ)) ∧
      B.ncard ≤ tauStar G R + 1 ∧
      (tauStar G R : ℤ) = (Nat.card V : ℤ) - 1 - eulerChar (G.induce R) ∧
      tauStar G R ≤ Nat.card V - 2 ∧
      (tauStar G R = Nat.card V - 2 ↔ (G.induce R).Connected) := by
  have hgc := lem_graphcount h
  have hchi_ge : 1 ≤ eulerChar (G.induce R) := by
    rw [eulerChar_def, Nat.card_coe_set_eq]
    exact h.one_le_eulerChar_induce_red hR
  have htau_eq := tauStar_eq_card_sub_one_sub_eulerChar h
  have hcard2 : 2 ≤ Nat.card V := h.nonempty_red_iff_two_le_card.mp hR
  have htau_le : tauStar G R ≤ Nat.card V - 2 := by omega
  have hiff : tauStar G R = Nat.card V - 2 ↔ (G.induce R).Connected := by
    have hchi_cc := eulerChar_eq_card_connectedComponent_of_isAcyclic (h.isTree.isAcyclic.induce R)
    have _ : Nonempty R := hR.to_subtype
    constructor
    · intro heq
      have hcc1 : Nat.card (G.induce R).ConnectedComponent = 1 := by omega
      have _ : Subsingleton (G.induce R).ConnectedComponent :=
        Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact ⟨fun x y ↦ ConnectedComponent.eq.mp (Subsingleton.elim _ _)⟩
    · intro hconn
      have hchi1 : eulerChar (G.induce R) = 1 :=
        (eulerChar_eq_one_iff_isTree hconn).mpr ⟨hconn, h.isTree.isAcyclic.induce R⟩
      omega
  refine ⟨?_, by omega, htau_eq, htau_le, hiff⟩
  have h1 := h.one_le_eulerChar_induce_red hR
  omega

/-- **Max-degree bound (`RegularTrees.tex:1540`)**:
Every vertex in a stem diagram has degree at most `τ*(G*) + 1`. -/
theorem maxDegree_le_tauStar_add_one {G : SimpleGraph V} {R B : Set V}
    (h : IsStemDiagram G R B) (v : V) [Fintype (G.neighborSet v)] :
    G.degree v ≤ tauStar G R + 1 := by
  rcases h.mem_red_or_mem_blue v with hvR | hvB
  · have hmem : v ∈ h.finite_red.toFinset := h.finite_red.mem_toFinset.mpr hvR
    have hle : (G.neighborSet v).ncard - 1 ≤ tauStar G R := by
      rw [tauStar_eq_sum_ncard G h.finite_red]
      exact Finset.single_le_sum (f := fun x ↦ (G.neighborSet x).ncard - 1)
        (fun _ _ ↦ Nat.zero_le _) hmem
    rw [ncard_neighborSet] at hle
    omega
  · have hsub : G.neighborSet v ⊆ R := by
      intro u hu
      exact (h.mem_red_or_mem_blue u).resolve_right fun huB ↦
        h.isIndepSet_blue hvB huB (G.ne_of_adj hu) hu
    have hle : (G.neighborSet v).ncard ≤ R.ncard := Set.ncard_le_ncard hsub h.finite_red
    rw [ncard_neighborSet] at hle
    exact le_trans (hle.trans h.ncard_red_le_tauStar) (Nat.le_succ _)

end StemInequalities

/-! ### 3. General Constructions of Stem Diagrams -/

section GeneralConstructions

variable {V : Type*}

private theorem eq_of_isLeaf_adj {T : SimpleGraph V} [Finite V] {v u w : V}
    (hv : T.IsLeaf v) (hu : T.Adj v u) (hw : T.Adj v w) : u = w := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_contra hne
  have hsub : ({u, w} : Set V) ⊆ T.neighborSet v := by
    rintro z (rfl | rfl) <;> assumption
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair hne, ncard_neighborSet, isLeaf_iff_degree_eq_one.mp hv] at hle
  omega

private theorem mem_compl_leafSet_of_isPath {T : SimpleGraph V} [Finite V] {x y : V}
    (hx : x ∈ T.leafSetᶜ) (hy : y ∈ T.leafSetᶜ) {p : T.Walk x y} (hp : p.IsPath) :
    ∀ w ∈ p.support, w ∈ T.leafSetᶜ := by
  induction p with
  | nil =>
    intro w hw
    simp only [Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ hx
  | @cons u v y huv q ih =>
    have hnodup : (u :: q.support).Nodup := hp.support_nodup
    have hq : q.IsPath := hp.of_cons
    have hv : v ∈ T.leafSetᶜ := by
      cases q with
      | nil => exact hy
      | @cons _ w' _ hvw' q' =>
        intro hvL
        have huw' : u ≠ w' := fun heq ↦
          (List.nodup_cons.mp hnodup).1 (by simp [heq])
        exact huw' (eq_of_isLeaf_adj hvL huv.symm hvw')
    intro w hw
    simp only [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hwq
    · exact hx
    · exact ih hv hy hq w hwq

/-- **Leaf-coloring construction (`RegularTrees.tex:1722-1728`)**:
Coloring all leaves of a finite tree `T` with `|V| ≥ 3` (i.e., `|V| = τ + 2` for `τ ≥ 1`) blue
and all non-leaves red produces a stem diagram whose red subgraph is connected and whose
branching excess equals `|V| - 2`. -/
theorem isStemDiagram_leafColoring {T : SimpleGraph V} [Finite V] (hT : T.IsTree)
    (hcard : 3 ≤ Nat.card V) :
    IsStemDiagram T T.leafSetᶜ T.leafSet ∧
      (T.induce T.leafSetᶜ).Connected ∧
      tauStar T T.leafSetᶜ = Nat.card V - 2 := by
  classical
  have hindep : T.IsIndepSet T.leafSet := by
    intro u hu v hv huv hadj
    have hex : ∃ w : V, w ≠ u ∧ w ≠ v := by
      by_contra hall
      push Not at hall
      have hsub : (Set.univ : Set V) ⊆ {u, v} := fun w _ ↦ by
        by_cases hwu : w = u
        · exact Or.inl hwu
        · exact Or.inr (hall w hwu)
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_univ, Set.ncard_pair huv] at hle
      omega
    obtain ⟨w, hwu, hwv⟩ := hex
    obtain ⟨p, hp⟩ := (hT.connected u w).exists_isPath
    cases p with
    | nil => exact hwu rfl
    | @cons _ z _ huz q =>
      have hzv : z = v := eq_of_isLeaf_adj hu huz hadj
      subst hzv
      cases q with
      | nil => exact hwv rfl
      | @cons _ z' _ hvz' q' =>
        have hz'u : z' = u := eq_of_isLeaf_adj hv hvz' hadj.symm
        subst hz'u
        exact (List.nodup_cons.mp hp.support_nodup).1 (by simp)
  have hstem : IsStemDiagram T T.leafSetᶜ T.leafSet :=
    IsStemDiagram.of_two_le_card inferInstance (by omega) (Set.compl_union_self _)
      disjoint_compl_left hT hindep (fun _ hv ↦ hv)
  have hRne : T.leafSetᶜ.Nonempty := hstem.nonempty_red_iff_two_le_card.mpr (by omega)
  have hconn : (T.induce T.leafSetᶜ).Connected := by
    have _ : Nonempty (T.leafSetᶜ : Set V) := hRne.to_subtype
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨p, hp⟩ := (hT.connected x.1 y.1).exists_isPath
    exact ⟨p.induce T.leafSetᶜ (mem_compl_leafSet_of_isPath x.2 y.2 hp)⟩
  have htau : tauStar T T.leafSetᶜ = Nat.card V - 2 :=
    (cor_stem_bounds hstem hRne).2.2.2.2.mpr hconn
  exact ⟨hstem, hconn, htau⟩

/-- **Red-edge subdivision (`RegularTrees.tex:1730-1741`)**:
Subdivide the edge `{x, y}` of `G` by inserting a new vertex `none : Option V` between `some x`
and `some y`. -/
def subdivideRedEdge (G : SimpleGraph V) (x y : V) : SimpleGraph (Option V) where
  Adj a b :=
    match a, b with
    | some u, some v => G.Adj u v ∧ s(u, v) ≠ s(x, y)
    | none, some u => u = x ∨ u = y
    | some u, none => u = x ∨ u = y
    | none, none => False
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, fun heq ↦ h.2 (by rwa [Sym2.eq_swap])⟩⟩
  loopless := ⟨fun a h ↦ by
    cases a with
    | none => exact h
    | some u => exact G.ne_of_adj h.1 rfl⟩

/-- Definitional expansion of adjacency in `subdivideRedEdge`. -/
theorem subdivideRedEdge_adj_def (G : SimpleGraph V) (x y : V) (a b : Option V) :
    (subdivideRedEdge G x y).Adj a b =
      match a, b with
      | some u, some v => G.Adj u v ∧ s(u, v) ≠ s(x, y)
      | none, some u => u = x ∨ u = y
      | some u, none => u = x ∨ u = y
      | none, none => False := by
  rfl

@[simp]
theorem subdivideRedEdge_adj_some_some (G : SimpleGraph V) (x y u v : V) :
    (subdivideRedEdge G x y).Adj (some u) (some v) ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y) := by
  rfl

@[simp]
theorem subdivideRedEdge_adj_none_some (G : SimpleGraph V) (x y u : V) :
    (subdivideRedEdge G x y).Adj none (some u) ↔ u = x ∨ u = y := by
  rfl

@[simp]
theorem subdivideRedEdge_adj_some_none (G : SimpleGraph V) (x y u : V) :
    (subdivideRedEdge G x y).Adj (some u) none ↔ u = x ∨ u = y := by
  rfl

theorem subdivideRedEdge_adj_none_none (G : SimpleGraph V) (x y : V) :
    ¬ (subdivideRedEdge G x y).Adj none none := by
  exact not_false

private noncomputable def subdivideRedEdge_neighborSet_equiv {G : SimpleGraph V} {x y : V}
    (hxy : G.Adj x y) (v : V) :
    (subdivideRedEdge G x y).neighborSet (some v) ≃ G.neighborSet v :=
  let _ := Classical.propDecidable
  if hvx : v = x then
    { toFun := fun ⟨w, hw⟩ ↦
        match w, hw with
        | none, _ => ⟨y, hvx ▸ hxy⟩
        | some u, hu => ⟨u, hu.1⟩
      invFun := fun ⟨u, hu⟩ ↦
        if huy : u = y then ⟨none, Or.inl hvx⟩
        else ⟨some u, hu, fun heq ↦ by
          rw [hvx, Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨hxy', _⟩
          · exact huy rfl
          · exact G.ne_of_adj hxy hxy'⟩
      left_inv := fun ⟨w, hw⟩ ↦ by
        cases w with
        | none => simp
        | some u =>
          dsimp only
          split_ifs with huy
          · exact (hw.2 (by rw [hvx, huy])).elim
          · rfl
      right_inv := fun ⟨u, hu⟩ ↦ by
        dsimp only
        by_cases huy : u = y
        · rw [dite_eq_left_of_eq_true (eq_true huy)]
          exact Subtype.ext huy.symm
        · rw [dite_eq_right_of_eq_false (eq_false huy)] }
  else if hvy : v = y then
    { toFun := fun ⟨w, hw⟩ ↦
        match w, hw with
        | none, _ => ⟨x, hvy ▸ hxy.symm⟩
        | some u, hu => ⟨u, hu.1⟩
      invFun := fun ⟨u, hu⟩ ↦
        if hux : u = x then ⟨none, Or.inr hvy⟩
        else ⟨some u, hu, fun heq ↦ by
          rw [hvy, Sym2.eq_iff] at heq
          rcases heq with ⟨hxy', _⟩ | ⟨_, rfl⟩
          · exact G.ne_of_adj hxy hxy'.symm
          · exact hux rfl⟩
      left_inv := fun ⟨w, hw⟩ ↦ by
        cases w with
        | none => simp
        | some u =>
          dsimp only
          split_ifs with hux
          · exact (hw.2 (by rw [hvy, hux, Sym2.eq_swap])).elim
          · rfl
      right_inv := fun ⟨u, hu⟩ ↦ by
        dsimp only
        by_cases hux : u = x
        · rw [dite_eq_left_of_eq_true (eq_true hux)]
          exact Subtype.ext hux.symm
        · rw [dite_eq_right_of_eq_false (eq_false hux)] }
  else
    { toFun := fun ⟨w, hw⟩ ↦
        match w, hw with
        | none, hw => absurd hw (by simp [hvx, hvy])
        | some u, hu => ⟨u, hu.1⟩
      invFun := fun ⟨u, hu⟩ ↦
        ⟨some u, hu, fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hvx rfl
          · exact hvy rfl⟩
      left_inv := fun ⟨w, hw⟩ ↦ by
        cases w with
        | none => exact absurd hw (by simp [hvx, hvy])
        | some u => rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Subdividing an edge of a finite tree produces a finite tree. -/
theorem subdivideRedEdge_isTree {G : SimpleGraph V} [Finite V] (hT : G.IsTree)
    {x y : V} (hxy : G.Adj x y) : (subdivideRedEdge G x y).IsTree := by
  let G' := subdivideRedEdge G x y
  have hreach_adj : ∀ u v : V, G.Adj u v → G'.Reachable (some u) (some v) := by
    intro u v huv
    by_cases heq : s(u, v) = s(x, y)
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (show G'.Adj (some u) none from Or.inl rfl).reachable.trans
          (show G'.Adj none (some v) from Or.inr rfl).reachable
      · exact (show G'.Adj (some u) none from Or.inr rfl).reachable.trans
          (show G'.Adj none (some v) from Or.inl rfl).reachable
    · exact (show G'.Adj (some u) (some v) from ⟨huv, heq⟩).reachable
  have hreach_some : ∀ u v : V, G'.Reachable (some u) (some v) := by
    intro u v
    obtain ⟨p⟩ := hT.connected u v
    induction p with
    | nil => exact Reachable.refl _
    | cons hadj _ ih => exact (hreach_adj _ _ hadj).trans ih
  have hconn : G'.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    cases a with
    | none =>
      cases b with
      | none => exact Reachable.refl _
      | some v =>
        exact (show G'.Adj none (some x) from Or.inl rfl).reachable.trans (hreach_some x v)
    | some u =>
      cases b with
      | none =>
        exact (hreach_some u x).trans (show G'.Adj (some x) none from Or.inl rfl).reachable
      | some v => exact hreach_some u v
  have hne : x ≠ y := G.ne_of_adj hxy
  have hedge_eq : G'.edgeSet =
      (Sym2.map Option.some '' (G.edgeSet \ {s(x, y)})) ∪
        {s(none, some x), s(none, some y)} := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeSet, Set.mem_union, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_insert_iff]
    cases a <;> cases b
    · simp only [G', subdivideRedEdge_adj_none_none, false_iff, not_or]
      refine ⟨?_, by simp, by simp⟩
      rintro ⟨e', _, he'⟩
      induction e' using Sym2.ind with | _ u v => simp at he'
    · rename_i u
      simp only [G', subdivideRedEdge_adj_none_some]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (⟨e', _, he'⟩ | h1 | h1)
        · induction e' using Sym2.ind with | _ p q => simp at he'
        · exact Or.inl (by simpa using h1)
        · exact Or.inr (by simpa using h1)
    · rename_i u
      simp only [G', subdivideRedEdge_adj_some_none]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inr Sym2.eq_swap)
      · rintro (⟨e', _, he'⟩ | h1 | h1)
        · induction e' using Sym2.ind with | _ p q => simp at he'
        · exact Or.inl (by simpa using h1)
        · exact Or.inr (by simpa using h1)
    · rename_i u v
      simp only [G', subdivideRedEdge_adj_some_some]
      constructor
      · rintro ⟨huv, hne'⟩
        exact Or.inl ⟨s(u, v), ⟨huv, hne'⟩, rfl⟩
      · rintro (⟨e', ⟨he', hne'⟩, heq⟩ | h1 | h1)
        · induction e' using Sym2.ind with | _ p q =>
          have hpq : s(p, q) = s(u, v) := Sym2.map.injective (Option.some_injective V) heq
          have he'' : s(u, v) ∈ G.edgeSet := hpq ▸ he'
          exact ⟨he'', hpq ▸ hne'⟩
        · simp at h1
        · simp at h1
  have hdisj : Disjoint (Sym2.map Option.some '' (G.edgeSet \ {s(x, y)}))
      {s(none, some x), s(none, some y)} := by
    rw [Set.disjoint_left]
    rintro e ⟨e', _, rfl⟩ (h1 | h1) <;>
      · induction e' using Sym2.ind with | _ p q => simp at h1
  have hpair_ne : s((none : Option V), some x) ≠ s(none, some y) := by
    intro h1
    exact hne (by simpa using h1)
  have hcard_e' : G'.edgeSet.ncard = G.edgeSet.ncard + 1 := by
    rw [hedge_eq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (Sym2.map.injective (Option.some_injective V)),
      Set.ncard_pair hpair_ne]
    have hdiff := Set.ncard_sdiff_singleton_add_one (s := G.edgeSet) (a := s(x, y)) hxy
      (Set.toFinite _)
    omega
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hcard_G : Nat.card G.edgeSet + 1 = Nat.card V :=
    (isTree_iff_connected_and_card.mp hT).2
  have hcard_opt : Nat.card (Option V) = Nat.card V + 1 := by
    let _ : Fintype V := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]
  rw [Nat.card_coe_set_eq, hcard_e', ← Nat.card_coe_set_eq, hcard_opt]
  omega

/-- **Red-edge subdivision on stem diagrams (`RegularTrees.tex:1730-1741`)**:
Subdividing a red--red edge `{x, y}` of a stem diagram by inserting a blue vertex `none` yields
a stem diagram with `|B'| = |B| + 1`, `|E(G'[R'])| = |E(G[R])| - 1`, and the same branching
excess `τ*(G'*) = τ*(G*)`. -/
theorem subdivideRedEdge_isStemDiagram {G : SimpleGraph V} {R B : Set V}
    (h : IsStemDiagram G R B) {x y : V} (hx : x ∈ R) (hy : y ∈ R) (hxy : G.Adj x y) :
    let G' := subdivideRedEdge G x y
    let R' : Set (Option V) := Option.some '' R
    let B' : Set (Option V) := insert none (Option.some '' B)
    IsStemDiagram G' R' B' ∧
      B'.ncard = B.ncard + 1 ∧
      (G'.induce R').edgeSet.ncard + 1 = (G.induce R).edgeSet.ncard ∧
      tauStar G' R' = tauStar G R := by
  have _ : Finite V := h.finite
  let G' := subdivideRedEdge G x y
  let R' : Set (Option V) := Option.some '' R
  let B' : Set (Option V) := insert none (Option.some '' B)
  have huniv : R' ∪ B' = Set.univ := by
    ext a
    simp only [Set.mem_union, Set.mem_univ, iff_true, R', B', Set.mem_insert_iff, Set.mem_image]
    cases a with
    | none => exact Or.inr (Or.inl rfl)
    | some v =>
      rcases h.mem_red_or_mem_blue v with hvR | hvB
      · exact Or.inl ⟨v, hvR, rfl⟩
      · exact Or.inr (Or.inr ⟨v, hvB, rfl⟩)
  have hdisj : Disjoint R' B' := by
    rw [Set.disjoint_left]
    rintro a ⟨u, huR, rfl⟩ (hnone | ⟨v, hvB, hv⟩)
    · cases hnone
    · exact h.notMem_blue_of_mem_red huR (Option.some.inj hv ▸ hvB)
  have htree : G'.IsTree := subdivideRedEdge_isTree h.isTree hxy
  have hindep : G'.IsIndepSet B' := by
    intro a ha b hb _ hadj
    rcases ha with rfl | ⟨u, huB, rfl⟩
    · rcases hb with rfl | ⟨v, hvB, rfl⟩
      · exact hadj
      · rcases hadj with rfl | rfl
        · exact h.notMem_blue_of_mem_red hx hvB
        · exact h.notMem_blue_of_mem_red hy hvB
    · rcases hb with rfl | ⟨v, hvB, rfl⟩
      · rcases hadj with rfl | rfl
        · exact h.notMem_blue_of_mem_red hx huB
        · exact h.notMem_blue_of_mem_red hy huB
      · exact h.isIndepSet_blue huB hvB (G.ne_of_adj hadj.1) hadj.1
  have hleaf : ∀ w, G'.IsLeaf w → w ∈ B' := by
    intro w hw
    cases w with
    | none => exact Set.mem_insert _ _
    | some v =>
      by_contra hvB'
      have hvR : v ∈ R := by
        refine (h.mem_red_or_mem_blue v).resolve_right fun hvB ↦ ?_
        exact hvB' (Set.mem_insert_of_mem none ⟨v, hvB, rfl⟩)
      have hcard_eq : (G'.neighborSet (some v)).ncard = (G.neighborSet v).ncard := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        exact Nat.card_congr (subdivideRedEdge_neighborSet_equiv hxy v)
      have h2 := h.two_le_ncard_neighborSet_of_mem_red hvR
      have h1 : (G'.neighborSet (some v)).ncard = 1 := by
        classical
        let _ : Fintype (Option V) := Fintype.ofFinite (Option V)
        rw [ncard_neighborSet]
        exact isLeaf_iff_degree_eq_one.mp hw
      omega
  have hstem' : IsStemDiagram G' R' B' :=
    (isStemDiagram_iff).mpr ⟨inferInstance, huniv, hdisj, htree, hindep, hleaf,
      ⟨none, Set.mem_insert _ _⟩⟩
  have hB' : B'.ncard = B.ncard + 1 := by
    have hnot : (none : Option V) ∉ Option.some '' B := by
      rintro ⟨_, _, h1⟩; cases h1
    rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _),
      Set.ncard_image_of_injective _ (Option.some_injective V)]
  have htau' : tauStar G' R' = tauStar G R := by
    classical
    have hR'fin : R'.Finite := Set.toFinite R'
    rw [tauStar_eq_sum_ncard G' hR'fin, tauStar_eq_sum_ncard G h.finite_red]
    have hto : hR'fin.toFinset = h.finite_red.toFinset.image Option.some := by
      ext w
      simp [R', Set.mem_image]
    rw [hto, Finset.sum_image (fun _ _ _ _ h1 ↦ Option.some.inj h1)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hcard_eq : (G'.neighborSet (some v)).ncard = (G.neighborSet v).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (subdivideRedEdge_neighborSet_equiv hxy v)
    rw [hcard_eq]
  have hl' : (G'.induce R').edgeSet.ncard + 1 = (G.induce R).edgeSet.ncard := by
    have hgc := lem_graphcount h
    have hgc' := lem_graphcount hstem'
    omega
  exact ⟨hstem', hB', hl', htau'⟩

end GeneralConstructions

/-! ### 4. Small Stem Diagrams (`τ* ≤ 3`) -/

section SmallStemDiagrams

/-- Finite tree on `Fin (n + 1)` defined by a parent function `p` with `p i < i` for `i ≠ 0`. -/
@[expose]
def parentTree {n : ℕ} (p : Fin (n + 1) → Fin (n + 1)) (hp : ∀ i, i ≠ 0 → p i < i) :
    SimpleGraph (Fin (n + 1)) where
  Adj u v := (u ≠ 0 ∧ p u = v) ∨ (v ≠ 0 ∧ p v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩ <;> exact (hp u hu).ne heq⟩

/-- Definitional expansion of adjacency in `parentTree`. -/
theorem parentTree_adj_def {n : ℕ} (p : Fin (n + 1) → Fin (n + 1)) (hp : ∀ i, i ≠ 0 → p i < i)
    (u v : Fin (n + 1)) :
    (parentTree p hp).Adj u v = ((u ≠ 0 ∧ p u = v) ∨ (v ≠ 0 ∧ p v = u)) := by
  rfl

@[simp]
theorem parentTree_adj_iff {n : ℕ} (p : Fin (n + 1) → Fin (n + 1)) (hp : ∀ i, i ≠ 0 → p i < i)
    (u v : Fin (n + 1)) :
    (parentTree p hp).Adj u v ↔ (u ≠ 0 ∧ p u = v) ∨ (v ≠ 0 ∧ p v = u) := by
  rfl

instance instDecidableRelAdjParentTree {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i, i ≠ 0 → p i < i) : DecidableRel (parentTree p hp).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u ≠ 0 ∧ p u = v) ∨ (v ≠ 0 ∧ p v = u)))

private theorem parentTree_isTree {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i, i ≠ 0 → p i < i) : (parentTree p hp).IsTree := by
  let G := parentTree p hp
  have hreach0 : ∀ k : ℕ, ∀ i : Fin (n + 1), i.1 < k → G.Reachable i 0 := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; exact Reachable.refl 0
      · have hlt : p i < i := hp i hi0
        have hadj : G.Adj i (p i) := Or.inl ⟨hi0, rfl⟩
        exact hadj.reachable.trans (ih (p i) (by omega))
  have hconn : G.Connected :=
    ⟨fun u v ↦ (hreach0 (n + 1) u u.2).trans (hreach0 (n + 1) v v.2).symm⟩
  let S : Finset (Fin (n + 1)) := Finset.univ.erase 0
  let f : Fin (n + 1) → Sym2 (Fin (n + 1)) := fun i ↦ s(i, p i)
  have hf_inj : Set.InjOn f S := by
    intro i hi j hj heq
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨h1, h2⟩
    · rfl
    · have hlt1 : p i < i := hp i hi0
      have hlt2 : p j < j := hp j hj0
      omega
  have hedge : G.edgeFinset = S.image f := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_image, S, Finset.mem_erase,
      Finset.mem_univ, and_true, f, G, parentTree_adj_iff]
    constructor
    · rintro (⟨hu0, rfl⟩ | ⟨hv0, rfl⟩)
      · exact ⟨u, hu0, rfl⟩
      · exact ⟨v, hv0, Sym2.eq_swap⟩
    · rintro ⟨i, hi0, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hi0, rfl⟩
      · exact Or.inr ⟨hi0, rfl⟩
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hcard_e : Nat.card G.edgeSet = n := by
    rw [Nat.card_coe_set_eq, ← G.coe_edgeFinset, Set.ncard_coe_finset, hedge,
      Finset.card_image_of_injOn hf_inj, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_fin]
    omega
  rw [hcard_e, Nat.card_fin]

private theorem stem_of_parentTree {n : ℕ} {p : Fin (n + 1) → Fin (n + 1)}
    (hp : ∀ i, i ≠ 0 → p i < i) (R B : Finset (Fin (n + 1))) {r m l τ : ℕ}
    (huniv : R ∪ B = Finset.univ) (hdisj : Disjoint R B)
    (hindep : ∀ u ∈ B, ∀ v ∈ B, ¬ (parentTree p hp).Adj u v)
    (hdeg : ∀ v ∈ R, 2 ≤ (parentTree p hp).degree v) (hB : B.Nonempty)
    (hr : R.card = r) (hm : B.card = m)
    (hτ : ∑ x ∈ R, ((parentTree p hp).degree x - 1) = τ) (hl : m + l = τ + 1) :
    IsStemDiagram (parentTree p hp) (R : Set (Fin (n + 1))) (B : Set (Fin (n + 1))) ∧
      (R : Set (Fin (n + 1))).ncard = r ∧
      (B : Set (Fin (n + 1))).ncard = m ∧
      ((parentTree p hp).induce (R : Set (Fin (n + 1)))).edgeSet.ncard = l ∧
      tauStar (parentTree p hp) (R : Set (Fin (n + 1))) = τ := by
  let G := parentTree p hp
  have hU : (R : Set (Fin (n + 1))) ∪ (B : Set (Fin (n + 1))) = Set.univ := by
    rw [← Finset.coe_union, huniv, Finset.coe_univ]
  have hD : Disjoint (R : Set (Fin (n + 1))) (B : Set (Fin (n + 1))) :=
    Finset.disjoint_coe.mpr hdisj
  have hI : G.IsIndepSet (B : Set (Fin (n + 1))) := fun u hu v hv _ ↦ hindep u hu v hv
  have hL : ∀ v, G.IsLeaf v → v ∈ (B : Set (Fin (n + 1))) := by
    intro v hv
    have hvU : v ∈ R ∪ B := huniv.symm ▸ Finset.mem_univ v
    rcases Finset.mem_union.mp hvU with hvR | hvB
    · have h2 := hdeg v hvR
      have h1 := isLeaf_iff_degree_eq_one.mp hv
      dsimp only [G] at h1
      omega
    · exact hvB
  have hstem : IsStemDiagram G (R : Set (Fin (n + 1))) (B : Set (Fin (n + 1))) :=
    (isStemDiagram_iff).mpr
      ⟨inferInstance, hU, hD, parentTree_isTree p hp, hI, hL, Finset.coe_nonempty.mpr hB⟩
  have hr' : (R : Set (Fin (n + 1))).ncard = r := by rw [Set.ncard_coe_finset, hr]
  have hm' : (B : Set (Fin (n + 1))).ncard = m := by rw [Set.ncard_coe_finset, hm]
  have hτ' : tauStar G (R : Set (Fin (n + 1))) = τ := by rw [tauStar_eq_sum_finset, hτ]
  have hl' : (G.induce (R : Set (Fin (n + 1)))).edgeSet.ncard = l := by
    have hgc := lem_graphcount hstem
    omega
  exact ⟨hstem, hr', hm', hl', hτ'⟩

/-- Trivial stem diagram (`τ* = 0`, `RegularTrees.tex:1553-1554`): a single blue vertex. -/
@[expose] def stemTau0 : SimpleGraph (Fin 1) :=
  parentTree ![0] (by decide)

theorem stemTau0_isStemDiagram :
    IsStemDiagram stemTau0 ((∅ : Finset (Fin 1)) : Set (Fin 1))
        (({0} : Finset (Fin 1)) : Set (Fin 1)) ∧
      ((∅ : Finset (Fin 1)) : Set (Fin 1)).ncard = 0 ∧
      (({0} : Finset (Fin 1)) : Set (Fin 1)).ncard = 1 ∧
      (stemTau0.induce ((∅ : Finset (Fin 1)) : Set (Fin 1))).edgeSet.ncard = 0 ∧
      tauStar stemTau0 ((∅ : Finset (Fin 1)) : Set (Fin 1)) = 0 :=
  stem_of_parentTree (by decide) ∅ {0}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Unique stem diagram with `τ* = 1` (`RegularTrees.tex:1555-1559`): path `B - R - B`. -/
@[expose] def stemTau1 : SimpleGraph (Fin 3) :=
  parentTree ![0, 0, 1] (by decide)

theorem stemTau1_isStemDiagram :
    IsStemDiagram stemTau1 (({1} : Finset (Fin 3)) : Set (Fin 3))
        (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) ∧
      (({1} : Finset (Fin 3)) : Set (Fin 3)).ncard = 1 ∧
      (({0, 2} : Finset (Fin 3)) : Set (Fin 3)).ncard = 2 ∧
      (stemTau1.induce (({1} : Finset (Fin 3)) : Set (Fin 3))).edgeSet.ncard = 0 ∧
      tauStar stemTau1 (({1} : Finset (Fin 3)) : Set (Fin 3)) = 1 :=
  stem_of_parentTree (by decide) {1} {0, 2}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Stem diagram with `τ* = 2` (`RegularTrees.tex:1568-1576`, diagram 1): star `K_{1,3}` with red
center `0` and blue leaves `1, 2, 3`. -/
@[expose] def stemTau2_star : SimpleGraph (Fin 4) :=
  parentTree ![0, 0, 0, 0] (by decide)

theorem stemTau2_star_isStemDiagram :
    IsStemDiagram stemTau2_star (({0} : Finset (Fin 4)) : Set (Fin 4))
        (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) ∧
      (({0} : Finset (Fin 4)) : Set (Fin 4)).ncard = 1 ∧
      (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)).ncard = 3 ∧
      (stemTau2_star.induce (({0} : Finset (Fin 4)) : Set (Fin 4))).edgeSet.ncard = 0 ∧
      tauStar stemTau2_star (({0} : Finset (Fin 4)) : Set (Fin 4)) = 2 :=
  stem_of_parentTree (by decide) {0} {1, 2, 3}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Stem diagram with `τ* = 2` (`RegularTrees.tex:1580-1589`, diagram 2): path `B - R == R - B`
with one red--red edge. -/
@[expose] def stemTau2_redEdge : SimpleGraph (Fin 4) :=
  parentTree ![0, 0, 1, 2] (by decide)

theorem stemTau2_redEdge_isStemDiagram :
    IsStemDiagram stemTau2_redEdge (({1, 2} : Finset (Fin 4)) : Set (Fin 4))
        (({0, 3} : Finset (Fin 4)) : Set (Fin 4)) ∧
      (({1, 2} : Finset (Fin 4)) : Set (Fin 4)).ncard = 2 ∧
      (({0, 3} : Finset (Fin 4)) : Set (Fin 4)).ncard = 2 ∧
      (stemTau2_redEdge.induce (({1, 2} : Finset (Fin 4)) : Set (Fin 4))).edgeSet.ncard = 1 ∧
      tauStar stemTau2_redEdge (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) = 2 :=
  stem_of_parentTree (by decide) {1, 2} {0, 3}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Stem diagram with `τ* = 2` (`RegularTrees.tex:1593-1601`, diagram 3): alternating path
`B - R - B - R - B`. -/
@[expose] def stemTau2_alt : SimpleGraph (Fin 5) :=
  parentTree ![0, 0, 1, 2, 3] (by decide)

theorem stemTau2_alt_isStemDiagram :
    IsStemDiagram stemTau2_alt (({1, 3} : Finset (Fin 5)) : Set (Fin 5))
        (({0, 2, 4} : Finset (Fin 5)) : Set (Fin 5)) ∧
      (({1, 3} : Finset (Fin 5)) : Set (Fin 5)).ncard = 2 ∧
      (({0, 2, 4} : Finset (Fin 5)) : Set (Fin 5)).ncard = 3 ∧
      (stemTau2_alt.induce (({1, 3} : Finset (Fin 5)) : Set (Fin 5))).edgeSet.ncard = 0 ∧
      tauStar stemTau2_alt (({1, 3} : Finset (Fin 5)) : Set (Fin 5)) = 2 :=
  stem_of_parentTree (by decide) {1, 3} {0, 2, 4}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Stem diagram with `τ* = 3` (`RegularTrees.tex:1611-1622`, diagram 1): star `K_{1,4}` with red
center `0` and blue leaves `1, 2, 3, 4`. -/
@[expose] def stemTau3_star : SimpleGraph (Fin 5) :=
  parentTree ![0, 0, 0, 0, 0] (by decide)

theorem stemTau3_star_isStemDiagram :
    IsStemDiagram stemTau3_star (({0} : Finset (Fin 5)) : Set (Fin 5))
        (({1, 2, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) ∧
      (({0} : Finset (Fin 5)) : Set (Fin 5)).ncard = 1 ∧
      (({1, 2, 3, 4} : Finset (Fin 5)) : Set (Fin 5)).ncard = 4 ∧
      (stemTau3_star.induce (({0} : Finset (Fin 5)) : Set (Fin 5))).edgeSet.ncard = 0 ∧
      tauStar stemTau3_star (({0} : Finset (Fin 5)) : Set (Fin 5)) = 3 :=
  stem_of_parentTree (by decide) {0} {1, 2, 3, 4}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Stem diagram with `τ* = 3` (`RegularTrees.tex:1626-1637`, diagram 2): forked tree
`0(B) - 1(R) == 2(R)` with blue leaves `3, 4` attached to `2`. -/
@[expose] def stemTau3_fork : SimpleGraph (Fin 5) :=
  parentTree ![0, 0, 1, 2, 2] (by decide)

theorem stemTau3_fork_isStemDiagram :
    IsStemDiagram stemTau3_fork (({1, 2} : Finset (Fin 5)) : Set (Fin 5))
        (({0, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) ∧
      (({1, 2} : Finset (Fin 5)) : Set (Fin 5)).ncard = 2 ∧
      (({0, 3, 4} : Finset (Fin 5)) : Set (Fin 5)).ncard = 3 ∧
      (stemTau3_fork.induce (({1, 2} : Finset (Fin 5)) : Set (Fin 5))).edgeSet.ncard = 1 ∧
      tauStar stemTau3_fork (({1, 2} : Finset (Fin 5)) : Set (Fin 5)) = 3 :=
  stem_of_parentTree (by decide) {1, 2} {0, 3, 4}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Stem diagram with `τ* = 3` (`RegularTrees.tex:1641-1651`, diagram 3): subdivided fork
`0(B) - 1(R) - 2(B) - 3(R)` with blue leaves `4, 5` attached to `3`. -/
@[expose] def stemTau3_subdivFork : SimpleGraph (Fin 6) :=
  parentTree ![0, 0, 1, 2, 3, 3] (by decide)

theorem stemTau3_subdivFork_isStemDiagram :
    IsStemDiagram stemTau3_subdivFork (({1, 3} : Finset (Fin 6)) : Set (Fin 6))
        (({0, 2, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) ∧
      (({1, 3} : Finset (Fin 6)) : Set (Fin 6)).ncard = 2 ∧
      (({0, 2, 4, 5} : Finset (Fin 6)) : Set (Fin 6)).ncard = 4 ∧
      (stemTau3_subdivFork.induce (({1, 3} : Finset (Fin 6)) : Set (Fin 6))).edgeSet.ncard = 0 ∧
      tauStar stemTau3_subdivFork (({1, 3} : Finset (Fin 6)) : Set (Fin 6)) = 3 :=
  stem_of_parentTree (by decide) {1, 3} {0, 2, 4, 5}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Stem diagram with `τ* = 3` (`RegularTrees.tex:1660-1670`, diagram 5): alternating path
`B - R - B - R - B - R - B`. -/
@[expose] def stemTau3_altPath : SimpleGraph (Fin 7) :=
  parentTree ![0, 0, 1, 2, 3, 4, 5] (by decide)

theorem stemTau3_altPath_isStemDiagram :
    IsStemDiagram stemTau3_altPath (({1, 3, 5} : Finset (Fin 7)) : Set (Fin 7))
        (({0, 2, 4, 6} : Finset (Fin 7)) : Set (Fin 7)) ∧
      (({1, 3, 5} : Finset (Fin 7)) : Set (Fin 7)).ncard = 3 ∧
      (({0, 2, 4, 6} : Finset (Fin 7)) : Set (Fin 7)).ncard = 4 ∧
      (stemTau3_altPath.induce (({1, 3, 5} : Finset (Fin 7)) : Set (Fin 7))).edgeSet.ncard = 0 ∧
      tauStar stemTau3_altPath (({1, 3, 5} : Finset (Fin 7)) : Set (Fin 7)) = 3 :=
  stem_of_parentTree (by decide) {1, 3, 5} {0, 2, 4, 6}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Stem diagram with `τ* = 3` (`RegularTrees.tex:1672-1683`, diagram 5+): mixed path
`B - R == R - B - R - B` with one red--red edge. -/
@[expose] def stemTau3_mixedPath : SimpleGraph (Fin 6) :=
  parentTree ![0, 0, 1, 2, 3, 4] (by decide)

theorem stemTau3_mixedPath_isStemDiagram :
    IsStemDiagram stemTau3_mixedPath (({1, 2, 4} : Finset (Fin 6)) : Set (Fin 6))
        (({0, 3, 5} : Finset (Fin 6)) : Set (Fin 6)) ∧
      (({1, 2, 4} : Finset (Fin 6)) : Set (Fin 6)).ncard = 3 ∧
      (({0, 3, 5} : Finset (Fin 6)) : Set (Fin 6)).ncard = 3 ∧
      (stemTau3_mixedPath.induce (({1, 2, 4} : Finset (Fin 6)) : Set (Fin 6))).edgeSet.ncard = 1 ∧
      tauStar stemTau3_mixedPath (({1, 2, 4} : Finset (Fin 6)) : Set (Fin 6)) = 3 :=
  stem_of_parentTree (by decide) {1, 2, 4} {0, 3, 5}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Stem diagram with `τ* = 3` (`RegularTrees.tex:1687-1697`, diagram 4): red path
`B - R == R == R - B` with two red--red edges. -/
@[expose] def stemTau3_redPath : SimpleGraph (Fin 5) :=
  parentTree ![0, 0, 1, 2, 3] (by decide)

theorem stemTau3_redPath_isStemDiagram :
    IsStemDiagram stemTau3_redPath (({1, 2, 3} : Finset (Fin 5)) : Set (Fin 5))
        (({0, 4} : Finset (Fin 5)) : Set (Fin 5)) ∧
      (({1, 2, 3} : Finset (Fin 5)) : Set (Fin 5)).ncard = 3 ∧
      (({0, 4} : Finset (Fin 5)) : Set (Fin 5)).ncard = 2 ∧
      (stemTau3_redPath.induce (({1, 2, 3} : Finset (Fin 5)) : Set (Fin 5))).edgeSet.ncard = 2 ∧
      tauStar stemTau3_redPath (({1, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) = 3 :=
  stem_of_parentTree (by decide) {1, 2, 3} {0, 4}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Stem diagram with `τ* = 3` (`RegularTrees.tex:1701-1712`, diagram 6): subdivided `K_{1,3}`
with central blue vertex `0` and three `R - B` branches `(1, 2)`, `(3, 4)`, `(5, 6)`. -/
@[expose] def stemTau3_branch : SimpleGraph (Fin 7) :=
  parentTree ![0, 0, 1, 0, 3, 0, 5] (by decide)

theorem stemTau3_branch_isStemDiagram :
    IsStemDiagram stemTau3_branch (({1, 3, 5} : Finset (Fin 7)) : Set (Fin 7))
        (({0, 2, 4, 6} : Finset (Fin 7)) : Set (Fin 7)) ∧
      (({1, 3, 5} : Finset (Fin 7)) : Set (Fin 7)).ncard = 3 ∧
      (({0, 2, 4, 6} : Finset (Fin 7)) : Set (Fin 7)).ncard = 4 ∧
      (stemTau3_branch.induce (({1, 3, 5} : Finset (Fin 7)) : Set (Fin 7))).edgeSet.ncard = 0 ∧
      tauStar stemTau3_branch (({1, 3, 5} : Finset (Fin 7)) : Set (Fin 7)) = 3 :=
  stem_of_parentTree (by decide) {1, 3, 5} {0, 2, 4, 6}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- `stemTau3_altPath` and `stemTau3_branch` are non-isomorphic (despite sharing
`(r, m, l, τ*) = (3, 4, 0, 3)`): `stemTau3_branch` has a vertex of degree `3`, whereas every
vertex of `stemTau3_altPath` has degree at most `2`. -/
theorem not_iso_stemTau3_altPath_branch : IsEmpty (stemTau3_altPath ≃g stemTau3_branch) := by
  let _ : DecidableRel stemTau3_branch.Adj := instDecidableRelAdjParentTree _ _
  let _ : DecidableRel stemTau3_altPath.Adj := instDecidableRelAdjParentTree _ _
  refine ⟨fun e ↦ ?_⟩
  have h3 : stemTau3_branch.degree 0 = 3 := by decide
  have h2 : stemTau3_altPath.degree (e.symm 0) ≤ 2 := by
    have hall : ∀ v : Fin 7, stemTau3_altPath.degree v ≤ 2 := by decide
    exact hall (e.symm 0)
  have heq : stemTau3_altPath.degree (e.symm 0) = stemTau3_branch.degree 0 := by
    rw [← e.degree_eq (e.symm 0), e.apply_symm_apply]
  omega

end SmallStemDiagrams

end Papers.arxiv_2604_18769
