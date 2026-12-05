module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.PartiteMatching
public import Papers.arxiv_2606_16921.Defs

/-!
# Sharpness Examples for the 3-Set Cover Integrality Gap and Stable Edge Covers

This module constructs and verifies the concrete extremal hypergraphs and cyclic preference systems
from Sections 1 and 4 of Eli Berger and Ron Holzman's *A sharp bound on the integrality gap in the
$3$-set cover problem* (`arXiv:2606.16921v1`), establishing that the integrality gap bound `3 / 2`
and the stable edge-set bound `|V| / 2` are sharp:

1. **Complete `3`-uniform hypergraph `K_4^{(3)}`**: `3`-uniform, `3`-regular, `ρ = 2`, `ρ* = 4 / 3`,
   and integrality gap `3 / 2`.
2. **Truncated projective plane `TPP(2)`**: `3`-uniform, `2`-regular, `3`-partite on `6` vertices,
   `ρ = 3`, `ρ* = 2`, and integrality gap `3 / 2`.
3. **Cyclic pair-triple hypergraphs**: arbitrarily large connected `3`-uniform, `3`-regular
   hypergraphs on `2k` vertices (`k ≥ 2`) with `ρ = k`, `ρ* = 2k / 3`, and integrality gap `3 / 2`.
4. **Cyclic preference systems on `K_4^{(3)}` and disjoint copies**: `3`-uniform hypergraphs on `4`
   and `4k` vertices admitting no stable edge set of cardinality smaller than `2` and `2k`,
   respectively.

## Main declarations

- **Complete `3`-uniform hypergraph `K_4^{(3)}`**:
  `Papers.arxiv_2606_16921.Hypergraph.completeThreeHypergraphFin4`,
  `Papers.arxiv_2606_16921.Hypergraph.completeThreeHypergraphFin4_isUniform`,
  `Papers.arxiv_2606_16921.Hypergraph.completeThreeHypergraphFin4_isRegularOfDegree`,
  `Papers.arxiv_2606_16921.Hypergraph.completeThreeHypergraphFin4_edgeCoverNum`,
  `Papers.arxiv_2606_16921.Hypergraph.completeThreeHypergraphFin4_fracEdgeCoverNum`,
  `Papers.arxiv_2606_16921.Hypergraph.completeThreeHypergraphFin4_integralityGap`.
- **Truncated projective plane `TPP(2)`**:
  `Papers.arxiv_2606_16921.Hypergraph.tpp2Hypergraph`,
  `Papers.arxiv_2606_16921.Hypergraph.tpp2Hypergraph_isUniform`,
  `Papers.arxiv_2606_16921.Hypergraph.tpp2Hypergraph_isRegularOfDegree`,
  `Papers.arxiv_2606_16921.Hypergraph.tpp2Hypergraph_isPartite`,
  `Papers.arxiv_2606_16921.Hypergraph.tpp2Hypergraph_edgeCoverNum`,
  `Papers.arxiv_2606_16921.Hypergraph.tpp2Hypergraph_fracEdgeCoverNum`,
  `Papers.arxiv_2606_16921.Hypergraph.tpp2Hypergraph_integralityGap`.
- **Cyclic pair-triple hypergraphs**:
  `Papers.arxiv_2606_16921.Hypergraph.cyclicPairTripleHypergraph`,
  `Papers.arxiv_2606_16921.Hypergraph.cyclicPairTripleHypergraph_isUniform`,
  `Papers.arxiv_2606_16921.Hypergraph.cyclicPairTripleHypergraph_isRegularOfDegree`,
  `Papers.arxiv_2606_16921.Hypergraph.cyclicPairTripleHypergraph_primalGraph_connected`,
  `Papers.arxiv_2606_16921.Hypergraph.cyclicPairTripleHypergraph_edgeCoverNum`,
  `Papers.arxiv_2606_16921.Hypergraph.cyclicPairTripleHypergraph_fracEdgeCoverNum`,
  `Papers.arxiv_2606_16921.Hypergraph.cyclicPairTripleHypergraph_integralityGap`.
- **Cyclic preferences on `K_4^{(3)}` and disjoint copies**:
  `Papers.arxiv_2606_16921.Hypergraph.k4CyclicRank`,
  `Papers.arxiv_2606_16921.Hypergraph.k4CyclicPref`,
  `Papers.arxiv_2606_16921.Hypergraph.k4CyclicPref_le_iff`,
  `Papers.arxiv_2606_16921.Hypergraph.two_le_card_of_isStableEdgeSet_k4CyclicPref`,
  `Papers.arxiv_2606_16921.Hypergraph.k4DisjointCopies`,
  `Papers.arxiv_2606_16921.Hypergraph.k4DisjointCopies_isUniform`,
  `Papers.arxiv_2606_16921.Hypergraph.k4DisjointCopiesIncEquiv`,
  `Papers.arxiv_2606_16921.Hypergraph.k4DisjointCopiesPref`,
  `Papers.arxiv_2606_16921.Hypergraph.k4DisjointCopiesPref_le_iff`,
  `Papers.arxiv_2606_16921.Hypergraph.two_mul_le_card_of_isStableEdgeSet_k4DisjointCopies`.

## Source correspondence

`3_cover.tex` (`arXiv:2606.16921v1`):
- `\label{ex:1}`: `Papers.arxiv_2606_16921.Hypergraph.completeThreeHypergraphFin4`,
  `Papers.arxiv_2606_16921.Hypergraph.completeThreeHypergraphFin4_isUniform`,
  `Papers.arxiv_2606_16921.Hypergraph.completeThreeHypergraphFin4_isRegularOfDegree`,
  `Papers.arxiv_2606_16921.Hypergraph.completeThreeHypergraphFin4_edgeCoverNum`,
  `Papers.arxiv_2606_16921.Hypergraph.completeThreeHypergraphFin4_fracEdgeCoverNum`,
  `Papers.arxiv_2606_16921.Hypergraph.completeThreeHypergraphFin4_integralityGap`.
- `\label{ex:2}`: `Papers.arxiv_2606_16921.Hypergraph.tpp2Hypergraph`,
  `Papers.arxiv_2606_16921.Hypergraph.tpp2Hypergraph_isUniform`,
  `Papers.arxiv_2606_16921.Hypergraph.tpp2Hypergraph_isRegularOfDegree`,
  `Papers.arxiv_2606_16921.Hypergraph.tpp2Hypergraph_isPartite`,
  `Papers.arxiv_2606_16921.Hypergraph.tpp2Hypergraph_edgeCoverNum`,
  `Papers.arxiv_2606_16921.Hypergraph.tpp2Hypergraph_fracEdgeCoverNum`,
  `Papers.arxiv_2606_16921.Hypergraph.tpp2Hypergraph_integralityGap`.
- `\label{ex:3}`: `Papers.arxiv_2606_16921.Hypergraph.cyclicPairTripleHypergraph`,
  `Papers.arxiv_2606_16921.Hypergraph.cyclicPairTripleHypergraph_isUniform`,
  `Papers.arxiv_2606_16921.Hypergraph.cyclicPairTripleHypergraph_isRegularOfDegree`,
  `Papers.arxiv_2606_16921.Hypergraph.cyclicPairTripleHypergraph_primalGraph_connected`,
  `Papers.arxiv_2606_16921.Hypergraph.cyclicPairTripleHypergraph_edgeCoverNum`,
  `Papers.arxiv_2606_16921.Hypergraph.cyclicPairTripleHypergraph_fracEdgeCoverNum`,
  `Papers.arxiv_2606_16921.Hypergraph.cyclicPairTripleHypergraph_integralityGap`.
- Section 4 (`K_4^{(3)}` cyclic preferences and `k` disjoint copies):
  `Papers.arxiv_2606_16921.Hypergraph.k4CyclicRank`,
  `Papers.arxiv_2606_16921.Hypergraph.k4CyclicPref`,
  `Papers.arxiv_2606_16921.Hypergraph.two_le_card_of_isStableEdgeSet_k4CyclicPref`,
  `Papers.arxiv_2606_16921.Hypergraph.k4DisjointCopies`,
  `Papers.arxiv_2606_16921.Hypergraph.k4DisjointCopiesPref`,
  `Papers.arxiv_2606_16921.Hypergraph.two_mul_le_card_of_isStableEdgeSet_k4DisjointCopies`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_16921

open scoped Finset _root_.Hypergraph

namespace Hypergraph

/-! ### Complete `3`-Uniform Hypergraph on Four Vertices -/

/-- The complete `3`-uniform hypergraph `K_4^{(3)}` on `Fin 4`, whose hyperedges are all
`3`-element subsets of `Fin 4`. -/
def completeThreeHypergraphFin4 : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {e : Set (Fin 4) | e.ncard = 3}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

@[simp]
theorem completeThreeHypergraphFin4_vertexSet :
    V(completeThreeHypergraphFin4) = Set.univ := by rfl

theorem completeThreeHypergraphFin4_edgeSet :
    E(completeThreeHypergraphFin4) = {e : Set (Fin 4) | e.ncard = 3} := by rfl

@[simp, grind =]
lemma mem_completeThreeHypergraphFin4_edgeSet {e : Set (Fin 4)} :
    e ∈ E(completeThreeHypergraphFin4) ↔ e.ncard = 3 := by rfl

/-- `completeThreeHypergraphFin4` is `3`-uniform. -/
theorem completeThreeHypergraphFin4_isUniform : completeThreeHypergraphFin4.IsUniform 3 :=
  fun e he ↦ ⟨Set.toFinite e, he⟩

private lemma eq_compl_singleton_iff_ncard_three_fin4 {e : Set (Fin 4)} :
    e.ncard = 3 ↔ ∃ j : Fin 4, e = ({j} : Set (Fin 4))ᶜ := by
  constructor
  · intro h3
    have hcomp : eᶜ.ncard = 1 := by
      have hadd := Set.ncard_add_ncard_compl e
      have hcard4 : Nat.card (Fin 4) = 4 := by simp
      omega
    obtain ⟨j, hj⟩ := Set.ncard_eq_one.mp hcomp
    exact ⟨j, by rw [← compl_compl e, hj]⟩
  · rintro ⟨j, rfl⟩
    have hadd := Set.ncard_add_ncard_compl ({j} : Set (Fin 4))
    have hcard4 : Nat.card (Fin 4) = 4 := by simp
    have h1 : ({j} : Set (Fin 4)).ncard = 1 := Set.ncard_singleton j
    omega

/-- `completeThreeHypergraphFin4` is `3`-regular. -/
theorem completeThreeHypergraphFin4_isRegularOfDegree :
    IsRegularOfDegree completeThreeHypergraphFin4 3 := by
  classical
  intro v _
  rw [completeThreeHypergraphFin4.degree_def, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  have hbij : (Set.toFinite (completeThreeHypergraphFin4.incEdges v)).toFinset =
      (Finset.univ.erase v).image (fun j : Fin 4 ↦ ({j} : Set (Fin 4))ᶜ) := by
    ext e
    simp only [Set.Finite.mem_toFinset, completeThreeHypergraphFin4.mem_incEdges_iff,
      mem_completeThreeHypergraphFin4_edgeSet, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨h3, hv⟩
      obtain ⟨j, rfl⟩ := eq_compl_singleton_iff_ncard_three_fin4.mp h3
      exact ⟨j, fun h ↦ hv h.symm, rfl⟩
    · rintro ⟨j, hjv, rfl⟩
      exact ⟨eq_compl_singleton_iff_ncard_three_fin4.mpr ⟨j, rfl⟩, fun h ↦ hjv h.symm⟩
  rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦
    Set.singleton_eq_singleton_iff.mp (compl_injective h)),
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

/-- `completeThreeHypergraphFin4` has edge covering number `2`. -/
theorem completeThreeHypergraphFin4_edgeCoverNum :
    edgeCoverNum completeThreeHypergraphFin4 = 2 := by
  classical
  have hcov : IsEdgeCovering completeThreeHypergraphFin4 :=
    IsRegularOfDegree.isEdgeCovering (Set.toFinite _)
      completeThreeHypergraphFin4_isRegularOfDegree (by omega)
  let e₀ : Set (Fin 4) := ({(0 : Fin 4)} : Set (Fin 4))ᶜ
  let e₁ : Set (Fin 4) := ({(1 : Fin 4)} : Set (Fin 4))ᶜ
  have hle : edgeCoverNum completeThreeHypergraphFin4 ≤ 2 := by
    let C₂ : Finset (Set (Fin 4)) := {e₀, e₁}
    have hC : IsEdgeCover completeThreeHypergraphFin4 (C₂ : Set (Set (Fin 4))) := by
      refine ⟨fun e he ↦ ?_, fun v _ ↦ ?_⟩
      · simp only [C₂, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he
        rcases he with rfl | rfl
        · exact eq_compl_singleton_iff_ncard_three_fin4.mpr ⟨0, rfl⟩
        · exact eq_compl_singleton_iff_ncard_three_fin4.mpr ⟨1, rfl⟩
      · by_cases hv : v = 0
        · exact ⟨e₁, by simp [C₂], by simp [e₁, hv]⟩
        · exact ⟨e₀, by simp [C₂], by simp [e₀, hv]⟩
    exact (edgeCoverNum_le_of_isEdgeCover hC).trans Finset.card_le_two
  have hge : 2 ≤ edgeCoverNum completeThreeHypergraphFin4 := by
    obtain ⟨C, hC, hcard⟩ := exists_isEdgeCover_card_eq_edgeCoverNum hcov
    rw [← hcard]; by_contra hlt
    rcases Finset.card_le_one_iff_subset_singleton.mp (by omega : C.card ≤ 1) with ⟨e, hsub⟩
    by_cases hCe : e ∈ C
    · obtain ⟨j, rfl⟩ := eq_compl_singleton_iff_ncard_three_fin4.mp (hC.1 hCe)
      obtain ⟨e', he'C, hje'⟩ := hC.2 (Set.mem_univ j)
      rw [Finset.mem_singleton.mp (hsub he'C)] at hje'; exact hje' rfl
    · have hCemp : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        hCe (Finset.mem_singleton.mp (hsub hx) ▸ hx)
      obtain ⟨e', he'C, -⟩ := hC.2 (Set.mem_univ (0 : Fin 4))
      exact Finset.notMem_empty e' (hCemp ▸ he'C)
  omega

/-- `completeThreeHypergraphFin4` has fractional edge covering number `4 / 3`. -/
theorem completeThreeHypergraphFin4_fracEdgeCoverNum :
    fracEdgeCoverNum completeThreeHypergraphFin4 = 4 / 3 := by
  have hex := IsRegularOfDegree.isExactFracEdgeCover_const
    completeThreeHypergraphFin4_isRegularOfDegree (by omega)
  simpa using IsUniform.fracEdgeCoverNum_eq_card_div_three_of_exact
    completeThreeHypergraphFin4_isUniform hex

/-- `completeThreeHypergraphFin4` attains the sharp integrality gap ratio `3 / 2`. -/
theorem completeThreeHypergraphFin4_integralityGap :
    (edgeCoverNum completeThreeHypergraphFin4 : ℝ) /
      fracEdgeCoverNum completeThreeHypergraphFin4 = 3 / 2 := by
  rw [completeThreeHypergraphFin4_edgeCoverNum, completeThreeHypergraphFin4_fracEdgeCoverNum]
  norm_num

/-! ### Truncated Projective Plane of Order `2` -/

/-- The truncated projective plane of order `2`, `TPP(2)`, on `Fin 6` with hyperedges
`{0, 2, 4}`, `{0, 3, 5}`, `{1, 2, 5}`, and `{1, 3, 4}`. -/
def tpp2Hypergraph : Hypergraph (Fin 6) where
  vertexSet := Set.univ
  edgeSet := {{0, 2, 4}, {0, 3, 5}, {1, 2, 5}, {1, 3, 4}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

@[simp]
theorem tpp2Hypergraph_vertexSet : V(tpp2Hypergraph) = Set.univ := by rfl

theorem tpp2Hypergraph_edgeSet :
    E(tpp2Hypergraph) = {{0, 2, 4}, {0, 3, 5}, {1, 2, 5}, {1, 3, 4}} := by rfl

@[simp, grind =]
lemma mem_tpp2Hypergraph_edgeSet {e : Set (Fin 6)} :
    e ∈ E(tpp2Hypergraph) ↔
      e = {0, 2, 4} ∨ e = {0, 3, 5} ∨ e = {1, 2, 5} ∨ e = {1, 3, 4} := by
  simp [tpp2Hypergraph_edgeSet]

private lemma ncard_triple_fin6 {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set (Fin 6)).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]

/-- `tpp2Hypergraph` is `3`-uniform. -/
theorem tpp2Hypergraph_isUniform : tpp2Hypergraph.IsUniform 3 := by
  rintro e (rfl | rfl | rfl | rfl) <;>
    exact ⟨Set.toFinite _, ncard_triple_fin6 (by decide) (by decide) (by decide)⟩

private lemma set_ne_of_mem_notMem {α : Type*} {s t : Set α} {x : α} (hx : x ∈ s) (hnot : x ∉ t) :
    s ≠ t :=
  fun h ↦ hnot (h ▸ hx)

private lemma tpp2_degree_of_incEdges {v x : Fin 6} {e₁ e₂ : Set (Fin 6)}
    (hx₁ : x ∈ e₁) (hx₂ : x ∉ e₂) (heq : tpp2Hypergraph.incEdges v = {e₁, e₂}) :
    tpp2Hypergraph.degree v = 2 := by
  rw [tpp2Hypergraph.degree_def, heq, Set.ncard_pair (set_ne_of_mem_notMem hx₁ hx₂)]

/-- `tpp2Hypergraph` is `2`-regular. -/
theorem tpp2Hypergraph_isRegularOfDegree : IsRegularOfDegree tpp2Hypergraph 2 := by
  intro v _
  fin_cases v
  · refine tpp2_degree_of_incEdges (x := 2) (e₁ := {0, 2, 4}) (e₂ := {0, 3, 5})
      (by simp) (by simp) ?_
    ext e; simp only [tpp2Hypergraph.mem_incEdges_iff, mem_tpp2Hypergraph_edgeSet,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨(rfl | rfl | rfl | rfl), hv⟩ <;> simp_all, by rintro (rfl | rfl) <;> simp⟩
  · refine tpp2_degree_of_incEdges (x := 2) (e₁ := {1, 2, 5}) (e₂ := {1, 3, 4})
      (by simp) (by simp) ?_
    ext e; simp only [tpp2Hypergraph.mem_incEdges_iff, mem_tpp2Hypergraph_edgeSet,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨(rfl | rfl | rfl | rfl), hv⟩ <;> simp_all, by rintro (rfl | rfl) <;> simp⟩
  · refine tpp2_degree_of_incEdges (x := 0) (e₁ := {0, 2, 4}) (e₂ := {1, 2, 5})
      (by simp) (by simp) ?_
    ext e; simp only [tpp2Hypergraph.mem_incEdges_iff, mem_tpp2Hypergraph_edgeSet,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨(rfl | rfl | rfl | rfl), hv⟩ <;> simp_all, by rintro (rfl | rfl) <;> simp⟩
  · refine tpp2_degree_of_incEdges (x := 0) (e₁ := {0, 3, 5}) (e₂ := {1, 3, 4})
      (by simp) (by simp) ?_
    ext e; simp only [tpp2Hypergraph.mem_incEdges_iff, mem_tpp2Hypergraph_edgeSet,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨(rfl | rfl | rfl | rfl), hv⟩ <;> simp_all, by rintro (rfl | rfl) <;> simp⟩
  · refine tpp2_degree_of_incEdges (x := 0) (e₁ := {0, 2, 4}) (e₂ := {1, 3, 4})
      (by simp) (by simp) ?_
    ext e; simp only [tpp2Hypergraph.mem_incEdges_iff, mem_tpp2Hypergraph_edgeSet,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨(rfl | rfl | rfl | rfl), hv⟩ <;> simp_all, by rintro (rfl | rfl) <;> simp⟩
  · refine tpp2_degree_of_incEdges (x := 0) (e₁ := {0, 3, 5}) (e₂ := {1, 2, 5})
      (by simp) (by simp) ?_
    ext e; simp only [tpp2Hypergraph.mem_incEdges_iff, mem_tpp2Hypergraph_edgeSet,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨(rfl | rfl | rfl | rfl), hv⟩ <;> simp_all, by rintro (rfl | rfl) <;> simp⟩

/-- `tpp2Hypergraph` is `3`-partite with parts `{0, 1}`, `{2, 3}`, and `{4, 5}`. -/
theorem tpp2Hypergraph_isPartite : tpp2Hypergraph.IsPartite 3 := by
  rw [tpp2Hypergraph.isPartite_iff_exists_coloring]
  let c : V(tpp2Hypergraph) → Fin 3 := fun v ↦
    match v.1 with | 0 | 1 => 0 | 2 | 3 => 1 | 4 | 5 => 2
  refine ⟨c, ?_⟩
  rintro e (rfl | rfl | rfl | rfl) i <;> fin_cases i
  · exact ⟨⟨0, trivial⟩, ⟨by simp, rfl⟩, by rintro ⟨v, _⟩ ⟨hv, hcv⟩; fin_cases v <;> simp_all [c]⟩
  · exact ⟨⟨2, trivial⟩, ⟨by simp, rfl⟩, by rintro ⟨v, _⟩ ⟨hv, hcv⟩; fin_cases v <;> simp_all [c]⟩
  · exact ⟨⟨4, trivial⟩, ⟨by simp, rfl⟩, by rintro ⟨v, _⟩ ⟨hv, hcv⟩; fin_cases v <;> simp_all [c]⟩
  · exact ⟨⟨0, trivial⟩, ⟨by simp, rfl⟩, by rintro ⟨v, _⟩ ⟨hv, hcv⟩; fin_cases v <;> simp_all [c]⟩
  · exact ⟨⟨3, trivial⟩, ⟨by simp, rfl⟩, by rintro ⟨v, _⟩ ⟨hv, hcv⟩; fin_cases v <;> simp_all [c]⟩
  · exact ⟨⟨5, trivial⟩, ⟨by simp, rfl⟩, by rintro ⟨v, _⟩ ⟨hv, hcv⟩; fin_cases v <;> simp_all [c]⟩
  · exact ⟨⟨1, trivial⟩, ⟨by simp, rfl⟩, by rintro ⟨v, _⟩ ⟨hv, hcv⟩; fin_cases v <;> simp_all [c]⟩
  · exact ⟨⟨2, trivial⟩, ⟨by simp, rfl⟩, by rintro ⟨v, _⟩ ⟨hv, hcv⟩; fin_cases v <;> simp_all [c]⟩
  · exact ⟨⟨5, trivial⟩, ⟨by simp, rfl⟩, by rintro ⟨v, _⟩ ⟨hv, hcv⟩; fin_cases v <;> simp_all [c]⟩
  · exact ⟨⟨1, trivial⟩, ⟨by simp, rfl⟩, by rintro ⟨v, _⟩ ⟨hv, hcv⟩; fin_cases v <;> simp_all [c]⟩
  · exact ⟨⟨3, trivial⟩, ⟨by simp, rfl⟩, by rintro ⟨v, _⟩ ⟨hv, hcv⟩; fin_cases v <;> simp_all [c]⟩
  · exact ⟨⟨4, trivial⟩, ⟨by simp, rfl⟩, by rintro ⟨v, _⟩ ⟨hv, hcv⟩; fin_cases v <;> simp_all [c]⟩

private lemma tpp2_two_edges_not_cover {e₁ e₂ : Set (Fin 6)}
    (h₁ : e₁ ∈ E(tpp2Hypergraph)) (h₂ : e₂ ∈ E(tpp2Hypergraph)) : ¬ (Set.univ ⊆ e₁ ∪ e₂) := by
  intro hsub
  have hex : ∃ v : Fin 6, v ∉ e₁ ∪ e₂ := by
    rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨3, by simp⟩
    · exact ⟨5, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨4, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨3, by simp⟩
    · exact ⟨4, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨5, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
  obtain ⟨v, hv⟩ := hex
  exact hv (hsub (Set.mem_univ v))

/-- `tpp2Hypergraph` has edge covering number `3`. -/
theorem tpp2Hypergraph_edgeCoverNum : edgeCoverNum tpp2Hypergraph = 3 := by
  classical
  have hcov : IsEdgeCovering tpp2Hypergraph :=
    IsRegularOfDegree.isEdgeCovering (Set.toFinite _)
      tpp2Hypergraph_isRegularOfDegree (by omega)
  let C₃ : Finset (Set (Fin 6)) := {{0, 2, 4}, {0, 3, 5}, {1, 2, 5}}
  have hle : edgeCoverNum tpp2Hypergraph ≤ 3 := by
    have hC : IsEdgeCover tpp2Hypergraph (C₃ : Set (Set (Fin 6))) := by
      refine ⟨fun e he ↦ ?_, fun v _ ↦ ?_⟩
      · simp only [C₃, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he
        rcases he with rfl | rfl | rfl <;> simp
      · fin_cases v
        · exact ⟨{0, 2, 4}, by simp [C₃], by simp⟩
        · exact ⟨{1, 2, 5}, by simp [C₃], by simp⟩
        · exact ⟨{0, 2, 4}, by simp [C₃], by simp⟩
        · exact ⟨{0, 3, 5}, by simp [C₃], by simp⟩
        · exact ⟨{0, 2, 4}, by simp [C₃], by simp⟩
        · exact ⟨{0, 3, 5}, by simp [C₃], by simp⟩
    exact (edgeCoverNum_le_of_isEdgeCover hC).trans (by
      calc C₃.card ≤ ({({0, 3, 5} : Set (Fin 6)), {1, 2, 5}} : Finset _).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
        _ = 3 := rfl)
  have hge : 3 ≤ edgeCoverNum tpp2Hypergraph := by
    obtain ⟨C, hC, hcard⟩ := exists_isEdgeCover_card_eq_edgeCoverNum hcov
    rw [← hcard]; by_contra hlt
    have hle2 : C.card ≤ 2 := by omega
    obtain ⟨e₀, he₀C, -⟩ := hC.2 (Set.mem_univ (0 : Fin 6))
    have hcard_erase : (C.erase e₀).card ≤ 1 := by
      have := Finset.card_erase_of_mem he₀C; omega
    obtain ⟨e₁, hsub⟩ := Finset.card_le_one_iff_subset_singleton.mp hcard_erase
    let b : Set (Fin 6) := if e₁ ∈ C then e₁ else e₀
    have hbE : b ∈ E(tpp2Hypergraph) := by
      dsimp [b]; split_ifs with h <;> [exact hC.1 h; exact hC.1 he₀C]
    refine tpp2_two_edges_not_cover (hC.1 he₀C) hbE fun v _ ↦ ?_
    obtain ⟨e, heC, hve⟩ := hC.2 (Set.mem_univ v)
    by_cases he0 : e = e₀
    · exact Or.inl (he0 ▸ hve)
    · have he_eq : e = e₁ :=
        Finset.mem_singleton.mp (hsub (Finset.mem_erase.mpr ⟨he0, heC⟩))
      exact Or.inr (by dsimp [b]; rw [ite_eq_left (he_eq ▸ heC)]; exact he_eq ▸ hve)
  omega

/-- `tpp2Hypergraph` has fractional edge covering number `2`. -/
theorem tpp2Hypergraph_fracEdgeCoverNum : fracEdgeCoverNum tpp2Hypergraph = 2 := by
  have hex := IsRegularOfDegree.isExactFracEdgeCover_const
    tpp2Hypergraph_isRegularOfDegree (by omega)
  rw [IsUniform.fracEdgeCoverNum_eq_card_div_three_of_exact tpp2Hypergraph_isUniform hex]
  have h6 : V(tpp2Hypergraph).ncard = 6 := by simp
  rw [h6]; norm_num

/-- `tpp2Hypergraph` attains the sharp integrality gap ratio `3 / 2`. -/
theorem tpp2Hypergraph_integralityGap :
    (edgeCoverNum tpp2Hypergraph : ℝ) / fracEdgeCoverNum tpp2Hypergraph = 3 / 2 := by
  rw [tpp2Hypergraph_edgeCoverNum, tpp2Hypergraph_fracEdgeCoverNum]
  norm_num

/-! ### Cyclic Pair-Triple Hypergraphs -/

/-- The cyclic pair-triple hypergraph on `ZMod k × Fin 2` (`k ≥ 2`): vertices are partitioned into
`k` cyclically arranged pairs `P_i = {(i, 0), (i, 1)}`, and hyperedges are all triples
`{(i, 0), (i, 1), (i + 1, b)}` for `i : ZMod k` and `b : Fin 2`. -/
def cyclicPairTripleHypergraph (k : ℕ) : Hypergraph (ZMod k × Fin 2) where
  vertexSet := Set.univ
  edgeSet := {e | ∃ (i : ZMod k) (b : Fin 2), e = {(i, 0), (i, 1), (i + 1, b)}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

@[simp]
theorem cyclicPairTripleHypergraph_vertexSet (k : ℕ) :
    V(cyclicPairTripleHypergraph k) = Set.univ := by rfl

theorem cyclicPairTripleHypergraph_edgeSet (k : ℕ) :
    E(cyclicPairTripleHypergraph k) =
      {e | ∃ (i : ZMod k) (b : Fin 2), e = {(i, 0), (i, 1), (i + 1, b)}} := by rfl

@[simp, grind =]
lemma mem_cyclicPairTripleHypergraph_edgeSet {k : ℕ} {e : Set (ZMod k × Fin 2)} :
    e ∈ E(cyclicPairTripleHypergraph k) ↔
      ∃ (i : ZMod k) (b : Fin 2), e = {(i, 0), (i, 1), (i + 1, b)} := by rfl

private lemma zmod_add_one_ne_self {k : ℕ} (hk : 2 ≤ k) (i : ZMod k) : i + 1 ≠ i := by
  have : NeZero k := ⟨by omega⟩
  have : Fact (1 < k) := ⟨by omega⟩
  intro h
  have h10 : (1 : ZMod k) = 0 := by simpa using congrArg (fun x ↦ x - i) h
  have hval := congrArg ZMod.val h10
  rw [ZMod.val_one, ZMod.val_zero] at hval
  omega

/-- For `2 ≤ k`, `cyclicPairTripleHypergraph k` is `3`-uniform. -/
theorem cyclicPairTripleHypergraph_isUniform {k : ℕ} (hk : 2 ≤ k) :
    (cyclicPairTripleHypergraph k).IsUniform 3 := by
  rintro e ⟨i, b, rfl⟩
  have : NeZero k := ⟨by omega⟩
  have hne : i + 1 ≠ i := zmod_add_one_ne_self hk i
  refine ⟨Set.toFinite _, ?_⟩
  rw [Set.ncard_insert_of_notMem, Set.ncard_pair]
  · exact fun h ↦ hne (congrArg Prod.fst h).symm
  · rintro (h | h)
    · have h01 : (0 : Fin 2) = 1 := congrArg Prod.snd h
      exact absurd h01 (by decide)
    · exact hne (congrArg Prod.fst h).symm

private lemma cyclicPairTriple_edge_injective {k : ℕ} (hk : 2 ≤ k)
    {i₁ i₂ : ZMod k} {b₁ b₂ : Fin 2}
    (heq : ({(i₁, 0), (i₁, 1), (i₁ + 1, b₁)} : Set (ZMod k × Fin 2)) =
      {(i₂, 0), (i₂, 1), (i₂ + 1, b₂)}) : i₁ = i₂ ∧ b₁ = b₂ := by
  have hne₁ : i₁ + 1 ≠ i₁ := zmod_add_one_ne_self hk i₁
  have hne₂ : i₂ + 1 ≠ i₂ := zmod_add_one_ne_self hk i₂
  have h0mem : (i₁, 0) ∈ ({(i₂, 0), (i₂, 1), (i₂ + 1, b₂)} : Set (ZMod k × Fin 2)) :=
    heq ▸ (by simp)
  have h1mem : (i₁, 1) ∈ ({(i₂, 0), (i₂, 1), (i₂ + 1, b₂)} : Set (ZMod k × Fin 2)) :=
    heq ▸ (by simp)
  have hi : i₁ = i₂ := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h0mem h1mem
    rcases h0mem with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h (by decide)
    · rcases h1mem with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · exact (hne₂ h).elim
      · exact (hne₂ h).elim
      · exact absurd h (by decide)
  subst hi
  have hbmem : (i₁ + 1, b₁) ∈ ({(i₁, 0), (i₁, 1), (i₁ + 1, b₂)} : Set (ZMod k × Fin 2)) :=
    heq ▸ (by simp)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hbmem
  rcases hbmem with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hb⟩
  · exact (hne₁ h).elim
  · exact (hne₁ h).elim
  · exact ⟨rfl, hb⟩

/-- For `2 ≤ k`, `cyclicPairTripleHypergraph k` is `3`-regular. -/
theorem cyclicPairTripleHypergraph_isRegularOfDegree {k : ℕ} (hk : 2 ≤ k) :
    IsRegularOfDegree (cyclicPairTripleHypergraph k) 3 := by
  have : NeZero k := ⟨by omega⟩
  rintro ⟨i, b⟩ _
  rw [(cyclicPairTripleHypergraph k).degree_def]
  let e₀ : Set (ZMod k × Fin 2) := {(i, 0), (i, 1), (i + 1, 0)}
  let e₁ : Set (ZMod k × Fin 2) := {(i, 0), (i, 1), (i + 1, 1)}
  let e₂ : Set (ZMod k × Fin 2) := {(i - 1, 0), (i - 1, 1), (i, b)}
  have hinc : (cyclicPairTripleHypergraph k).incEdges (i, b) = {e₀, e₁, e₂} := by
    ext e
    simp only [(cyclicPairTripleHypergraph k).mem_incEdges_iff,
      mem_cyclicPairTripleHypergraph_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨j, c, rfl⟩, hmem⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hji, rfl⟩
      · fin_cases c <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
      · fin_cases c <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
      · have hj : j = i - 1 := by rw [hji]; ring
        subst hj; exact Or.inr (Or.inr (by simp [e₂]))
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨i, 0, rfl⟩, by fin_cases b <;> simp [e₀]⟩
      · exact ⟨⟨i, 1, rfl⟩, by fin_cases b <;> simp [e₁]⟩
      · exact ⟨⟨i - 1, b, by simp [e₂]⟩, by simp [e₂]⟩
  rw [hinc]
  have hne01 : e₀ ≠ e₁ := fun h ↦ absurd (cyclicPairTriple_edge_injective hk h).2 (by decide)
  have he₂' : e₂ = {(i - 1, 0), (i - 1, 1), ((i - 1) + 1, b)} := by simp [e₂]
  have hne02 : e₀ ≠ e₂ := fun h ↦ zmod_add_one_ne_self hk (i - 1)
    (by rw [sub_add_cancel]; exact (cyclicPairTriple_edge_injective hk (h.trans he₂')).1)
  have hne12 : e₁ ≠ e₂ := fun h ↦ zmod_add_one_ne_self hk (i - 1)
    (by rw [sub_add_cancel]; exact (cyclicPairTriple_edge_injective hk (h.trans he₂')).1)
  rw [Set.ncard_insert_of_notMem (by simp [hne01, hne02]), Set.ncard_pair hne12]

/-- For `2 ≤ k`, the primal graph of `cyclicPairTripleHypergraph k` is connected. -/
theorem cyclicPairTripleHypergraph_primalGraph_connected {k : ℕ} (hk : 2 ≤ k) :
    (cyclicPairTripleHypergraph k).primalGraph.Connected := by
  have : NeZero k := ⟨by omega⟩
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hreach_step : ∀ (i : ZMod k) (b : Fin 2),
      (cyclicPairTripleHypergraph k).primalGraph.Reachable (i, 0) (i + 1, b) := fun i b ↦
    SimpleGraph.Adj.reachable ⟨fun h ↦ zmod_add_one_ne_self hk i (congrArg Prod.fst h).symm,
      {(i, 0), (i, 1), (i + 1, b)}, ⟨i, b, rfl⟩, by simp, by simp⟩
  have hreach_same : ∀ (i : ZMod k) (b : Fin 2),
      (cyclicPairTripleHypergraph k).primalGraph.Reachable (i, 0) (i, b) := fun i b ↦ by
    fin_cases b
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ⟨fun h ↦ h01 (congrArg Prod.snd h),
        {(i, 0), (i, 1), (i + 1, 0)}, ⟨i, 0, rfl⟩, by simp, by simp⟩
  have hreach_nat : ∀ n : ℕ,
      (cyclicPairTripleHypergraph k).primalGraph.Reachable ((0 : ZMod k), 0) ((n : ZMod k), 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ]; exact ih.trans (hreach_step (n : ZMod k) 0)
  have h0 : ∀ w : ZMod k × Fin 2,
      (cyclicPairTripleHypergraph k).primalGraph.Reachable ((0 : ZMod k), 0) w := fun ⟨i, b⟩ ↦
    ((ZMod.natCast_zmod_val i) ▸ hreach_nat i.val).trans (hreach_same i b)
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- For `2 ≤ k`, `cyclicPairTripleHypergraph k` has edge covering number `k`. -/
theorem cyclicPairTripleHypergraph_edgeCoverNum {k : ℕ} (hk : 2 ≤ k) :
    edgeCoverNum (cyclicPairTripleHypergraph k) = k := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hcov : IsEdgeCovering (cyclicPairTripleHypergraph k) :=
    IsRegularOfDegree.isEdgeCovering (Set.toFinite _)
      (cyclicPairTripleHypergraph_isRegularOfDegree hk) (by omega)
  let Ck : Finset (Set (ZMod k × Fin 2)) :=
    Finset.univ.image (fun i : ZMod k ↦ ({(i, 0), (i, 1), (i + 1, 0)} : Set (ZMod k × Fin 2)))
  have hle : edgeCoverNum (cyclicPairTripleHypergraph k) ≤ k := by
    have hC : IsEdgeCover (cyclicPairTripleHypergraph k) (Ck : Set (Set (ZMod k × Fin 2))) := by
      refine ⟨fun e he ↦ ?_, fun ⟨i, b⟩ _ ↦ ?_⟩
      · simp only [Ck, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at he
        obtain ⟨i, rfl⟩ := he; exact ⟨i, 0, rfl⟩
      · refine ⟨{(i, 0), (i, 1), (i + 1, 0)}, ?_, by fin_cases b <;> simp⟩
        simp only [Ck, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨i, rfl⟩
    calc edgeCoverNum (cyclicPairTripleHypergraph k) ≤ Ck.card := edgeCoverNum_le_of_isEdgeCover hC
      _ ≤ (Finset.univ : Finset (ZMod k)).card := Finset.card_image_le
      _ = k := by rw [Finset.card_univ, ZMod.card k]
  have hge : k ≤ edgeCoverNum (cyclicPairTripleHypergraph k) := by
    obtain ⟨C, hC, hcard⟩ := exists_isEdgeCover_card_eq_edgeCoverNum hcov
    rw [← hcard]
    let c : ZMod k → ℕ := fun i ↦
      (Finset.univ.filter fun b : Fin 2 ↦
        ({(i, 0), (i, 1), (i + 1, b)} : Set (ZMod k × Fin 2)) ∈ C).card
    have hc_le2 : ∀ i : ZMod k, c i ≤ 2 := fun i ↦ (Finset.card_filter_le _ _).trans (by simp)
    have hzero_pred : ∀ i : ZMod k, c i = 0 → c (i - 1) = 2 := by
      intro i hci0
      have hnot : ∀ b : Fin 2, ({(i, 0), (i, 1), (i + 1, b)} : Set (ZMod k × Fin 2)) ∉ C :=
        fun b hmem ↦ by
          have : 0 < c i :=
            Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hmem⟩⟩
          omega
      have hboth : ∀ b : Fin 2, ({(i - 1, 0), (i - 1, 1), (i, b)} : Set (ZMod k × Fin 2)) ∈ C := by
        intro b
        obtain ⟨e, heC, hv⟩ := hC.2 (Set.mem_univ (i, b))
        obtain ⟨j, d, rfl⟩ := hC.1 heC
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hv
        rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hji, rfl⟩
        · exact (hnot d heC).elim
        · exact (hnot d heC).elim
        · have hj : j = i - 1 := by rw [hji]; ring
          subst hj; simpa using heC
      have hfilt : (Finset.univ.filter fun b : Fin 2 ↦
          ({(i - 1, 0), (i - 1, 1), ((i - 1) + 1, b)} : Set (ZMod k × Fin 2)) ∈ C) =
          Finset.univ := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, sub_add_cancel]
        exact hboth b
      change (Finset.univ.filter fun b : Fin 2 ↦
          ({(i - 1, 0), (i - 1, 1), ((i - 1) + 1, b)} : Set (ZMod k × Fin 2)) ∈ C).card = 2
      rw [hfilt]; simp
    have hsum_card : ∑ i : ZMod k, c i = C.card := by
      let f : ZMod k × Fin 2 → Set (ZMod k × Fin 2) :=
        fun p ↦ {(p.1, 0), (p.1, 1), (p.1 + 1, p.2)}
      have hbij : (∑ i : ZMod k, c i) =
          (Finset.univ.filter fun p : ZMod k × Fin 2 ↦ f p ∈ C).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.card_filter _ _
      rw [hbij]
      refine Finset.card_bij (fun p _ ↦ f p) (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
        (fun _ _ _ _ heq ↦ let ⟨h1, h2⟩ := cyclicPairTriple_edge_injective hk heq; Prod.ext h1 h2)
        fun e heC ↦ ?_
      obtain ⟨i, b, rfl⟩ := hC.1 heC
      exact ⟨(i, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, heC⟩, rfl⟩
    let s0 := Finset.univ.filter fun i : ZMod k ↦ c i = 0
    let s1 := Finset.univ.filter fun i : ZMod k ↦ c i = 1
    let s2 := Finset.univ.filter fun i : ZMod k ↦ c i = 2
    have hzeros_le_twos : s0.card ≤ s2.card :=
      Finset.card_le_card_of_injOn (fun i : ZMod k ↦ i - 1)
        (fun i hi ↦ by
          simp only [s0, s2, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hzero_pred i hi)
        (fun x _ y _ hxy ↦ by
          have := congrArg (fun z : ZMod k ↦ z + 1) hxy
          simpa [sub_add_cancel] using this)
    have hu : s0 ∪ (s1 ∪ s2) = Finset.univ := by
      ext i
      simp only [s0, s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      have := hc_le2 i; omega
    have hd0 : Disjoint s0 (s1 ∪ s2) := Finset.disjoint_left.mpr fun i hi h12 ↦ by
      simp only [s0, s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hi h12; omega
    have hd12 : Disjoint s1 s2 := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hcard_univ : s0.card + s1.card + s2.card = k := by
      rw [Nat.add_assoc, ← Finset.card_union_of_disjoint hd12,
        ← Finset.card_union_of_disjoint hd0, hu, Finset.card_univ, ZMod.card k]
    have hsum_eq : ∑ i : ZMod k, c i = s1.card + 2 * s2.card := by
      rw [← hu, Finset.sum_union hd0, Finset.sum_union hd12]
      have h0 : ∑ i ∈ s0, c i = 0 := Finset.sum_eq_zero fun i hi ↦ (Finset.mem_filter.mp hi).2
      have h1 : ∑ i ∈ s1, c i = s1.card := by
        rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
          smul_eq_mul, mul_one]
      have h2 : ∑ i ∈ s2, c i = 2 * s2.card := by
        rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
          smul_eq_mul, mul_comm]
      rw [h0, h1, h2, Nat.zero_add]
    omega
  omega

/-- For `2 ≤ k`, `cyclicPairTripleHypergraph k` has fractional edge covering number `2 * k / 3`. -/
theorem cyclicPairTripleHypergraph_fracEdgeCoverNum {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    fracEdgeCoverNum (cyclicPairTripleHypergraph k) = (2 * k : ℝ) / 3 := by
  have hex := IsRegularOfDegree.isExactFracEdgeCover_const
    (cyclicPairTripleHypergraph_isRegularOfDegree hk) (by omega)
  rw [IsUniform.fracEdgeCoverNum_eq_card_div_three_of_exact
    (cyclicPairTripleHypergraph_isUniform hk) hex]
  have hcard : V(cyclicPairTripleHypergraph k).ncard = 2 * k := by
    rw [cyclicPairTripleHypergraph_vertexSet, Set.ncard_univ, Nat.card_prod, Nat.card_zmod,
      Nat.card_eq_fintype_card, Fintype.card_fin, mul_comm]
  rw [hcard, Nat.cast_mul, Nat.cast_ofNat]

/-- For `2 ≤ k`, `cyclicPairTripleHypergraph k` attains the sharp integrality gap ratio `3 / 2`. -/
theorem cyclicPairTripleHypergraph_integralityGap {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    (edgeCoverNum (cyclicPairTripleHypergraph k) : ℝ) /
      fracEdgeCoverNum (cyclicPairTripleHypergraph k) = 3 / 2 := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cyclicPairTripleHypergraph_edgeCoverNum hk, cyclicPairTripleHypergraph_fracEdgeCoverNum hk]
  field_simp [hkR]

/-! ### Cyclic Preferences on `K_4^{(3)}` and Disjoint Copies -/

/-- Numerical rank of a hyperedge `e` incident to `v : Fin 4` in the cyclic preference order on
`completeThreeHypergraphFin4`: `V \ {v + 1} ↦ 3`, `V \ {v + 2} ↦ 2`, `V \ {v + 3} ↦ 1`. -/
noncomputable def k4CyclicRank (v : Fin 4)
    (e : {e : Set (Fin 4) // e ∈ E(completeThreeHypergraphFin4) ∧ v ∈ e}) : ℕ :=
  let j := (eq_compl_singleton_iff_ncard_three_fin4.mp e.2.1).choose
  if j = v + 1 then 3 else if j = v + 2 then 2 else 1

@[simp]
theorem k4CyclicRank_compl (v j : Fin 4)
    {h : ({j} : Set (Fin 4))ᶜ ∈ E(completeThreeHypergraphFin4) ∧ v ∈ ({j} : Set (Fin 4))ᶜ} :
    k4CyclicRank v ⟨({j} : Set (Fin 4))ᶜ, h⟩ =
      if j = v + 1 then 3 else if j = v + 2 then 2 else 1 := by
  dsimp only [k4CyclicRank]
  have hspec := (eq_compl_singleton_iff_ncard_three_fin4.mp h.1).choose_spec
  have hcho : (eq_compl_singleton_iff_ncard_three_fin4.mp h.1).choose = j :=
    (Set.singleton_eq_singleton_iff.mp (compl_injective hspec)).symm
  rw [hcho]

private lemma k4CyclicRank_injective (v : Fin 4) : Function.Injective (k4CyclicRank v) := by
  intro e₁ e₂ hEq
  obtain ⟨j₁, hj₁⟩ := eq_compl_singleton_iff_ncard_three_fin4.mp e₁.2.1
  obtain ⟨j₂, hj₂⟩ := eq_compl_singleton_iff_ncard_three_fin4.mp e₂.2.1
  have he₁' : ({j₁} : Set (Fin 4))ᶜ ∈ E(completeThreeHypergraphFin4) := hj₁ ▸ e₁.2.1
  have he₂' : ({j₂} : Set (Fin 4))ᶜ ∈ E(completeThreeHypergraphFin4) := hj₂ ▸ e₂.2.1
  have hv₁' : v ∈ ({j₁} : Set (Fin 4))ᶜ := hj₁ ▸ e₁.2.2
  have hv₂' : v ∈ ({j₂} : Set (Fin 4))ᶜ := hj₂ ▸ e₂.2.2
  have hs₁ : e₁ = ⟨({j₁} : Set (Fin 4))ᶜ, he₁', hv₁'⟩ := Subtype.ext hj₁
  have hs₂ : e₂ = ⟨({j₂} : Set (Fin 4))ᶜ, he₂', hv₂'⟩ := Subtype.ext hj₂
  rw [hs₁, hs₂, k4CyclicRank_compl, k4CyclicRank_compl] at hEq
  have hne₁ : j₁ ≠ v := fun h ↦ hv₁' h.symm
  have hne₂ : j₂ ≠ v := fun h ↦ hv₂' h.symm
  have hj_eq : j₁ = j₂ := by fin_cases v <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all
  exact Subtype.ext (by rw [hj₁, hj₂, hj_eq])

/-- Cyclic preference system on `completeThreeHypergraphFin4` (`K_4^{(3)}`): each vertex `i : Fin 4`
prefers `V \ {i + 1} ≻_i V \ {i + 2} ≻_i V \ {i + 3}` (where `e ≤ e'` denotes `e' ⪰_i e`). -/
@[instance_reducible]
noncomputable def k4CyclicPref (v : Fin 4) :
    LinearOrder {e : Set (Fin 4) // e ∈ E(completeThreeHypergraphFin4) ∧ v ∈ e} :=
  LinearOrder.lift' (k4CyclicRank v) (k4CyclicRank_injective v)

@[simp, grind =]
theorem k4CyclicPref_le_iff (v : Fin 4)
    (x y : {e : Set (Fin 4) // e ∈ E(completeThreeHypergraphFin4) ∧ v ∈ e}) :
    (k4CyclicPref v).le x y ↔ k4CyclicRank v x ≤ k4CyclicRank v y := by rfl

/-- Every stable edge set of `completeThreeHypergraphFin4` under `k4CyclicPref` has cardinality at
least `2`. -/
theorem two_le_card_of_isStableEdgeSet_k4CyclicPref {S : Finset (Set (Fin 4))}
    (hS : IsStableEdgeSet completeThreeHypergraphFin4 k4CyclicPref (S : Set (Set (Fin 4)))) :
    2 ≤ S.card := by
  by_contra hlt
  rcases Finset.card_le_one_iff_subset_singleton.mp (by omega : S.card ≤ 1) with ⟨e₀, hsub⟩
  by_cases he₀S : e₀ ∈ S
  · obtain ⟨i, rfl⟩ := eq_compl_singleton_iff_ncard_three_fin4.mp (hS.1 he₀S)
    have he'E : ({i + 3} : Set (Fin 4))ᶜ ∈ E(completeThreeHypergraphFin4) :=
      eq_compl_singleton_iff_ncard_three_fin4.mpr ⟨i + 3, rfl⟩
    obtain ⟨v, hv', e₁, he₁E, hv₁, he₁S, hle⟩ := hS.2 ({i + 3} : Set (Fin 4))ᶜ he'E
    have he₁_eq : e₁ = ({i} : Set (Fin 4))ᶜ := Finset.mem_singleton.mp (hsub he₁S)
    subst he₁_eq
    have hv_ne3 : v ≠ i + 3 := by simpa using hv'
    have hv_nei : v ≠ i := by simpa using hv₁
    rw [k4CyclicPref_le_iff, k4CyclicRank_compl, k4CyclicRank_compl] at hle
    fin_cases i <;> fin_cases v <;> simp_all
  · have hSemp : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      he₀S (Finset.mem_singleton.mp (hsub hx) ▸ hx)
    have he'E : ({(0 : Fin 4)} : Set (Fin 4))ᶜ ∈ E(completeThreeHypergraphFin4) :=
      eq_compl_singleton_iff_ncard_three_fin4.mpr ⟨0, rfl⟩
    obtain ⟨_, _, e₁, _, _, he₁S, _⟩ := hS.2 _ he'E
    exact Finset.notMem_empty e₁ (hSemp ▸ he₁S)

/-- Disjoint union of `k` copies of `K_4^{(3)}` on `Fin k × Fin 4`. -/
def k4DisjointCopies (k : ℕ) : Hypergraph (Fin k × Fin 4) where
  vertexSet := Set.univ
  edgeSet := {e | ∃ (c : Fin k) (e₀ : Set (Fin 4)),
    e₀ ∈ E(completeThreeHypergraphFin4) ∧ e = Prod.mk c '' e₀}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

@[simp]
theorem k4DisjointCopies_vertexSet (k : ℕ) :
    V(k4DisjointCopies k) = Set.univ := by rfl

theorem k4DisjointCopies_edgeSet (k : ℕ) :
    E(k4DisjointCopies k) =
      {e | ∃ (c : Fin k) (e₀ : Set (Fin 4)),
        e₀ ∈ E(completeThreeHypergraphFin4) ∧ e = Prod.mk c '' e₀} := by rfl

@[simp, grind =]
lemma mem_k4DisjointCopies_edgeSet {k : ℕ} {e : Set (Fin k × Fin 4)} :
    e ∈ E(k4DisjointCopies k) ↔
      ∃ (c : Fin k) (e₀ : Set (Fin 4)),
        e₀ ∈ E(completeThreeHypergraphFin4) ∧ e = Prod.mk c '' e₀ := by rfl

/-- `k4DisjointCopies k` is `3`-uniform. -/
theorem k4DisjointCopies_isUniform (k : ℕ) : (k4DisjointCopies k).IsUniform 3 := by
  rintro e ⟨c, e₀, he₀, rfl⟩
  exact ⟨(Set.toFinite e₀).image _,
    by rw [Set.ncard_image_of_injective _ (Prod.mk_right_injective c)]; exact he₀⟩

private lemma k4DisjointCopies_edge_copy {k : ℕ} {c : Fin k} {v : Fin 4}
    {e : Set (Fin k × Fin 4)} (he : e ∈ E(k4DisjointCopies k)) (hv : (c, v) ∈ e) :
    ∃ e₀ : Set (Fin 4), e₀ ∈ E(completeThreeHypergraphFin4) ∧ v ∈ e₀ ∧ e = Prod.mk c '' e₀ := by
  obtain ⟨c', e₀, he₀, rfl⟩ := he
  obtain ⟨w, hw, hpair⟩ := hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  exact ⟨e₀, he₀, hw, rfl⟩

/-- Canonical bijection between incident hyperedges at `p = (c, v)` in `k4DisjointCopies k` and
incident hyperedges at `v` in `completeThreeHypergraphFin4`. -/
noncomputable def k4DisjointCopiesIncEquiv (k : ℕ) (p : Fin k × Fin 4) :
    {e : Set (Fin k × Fin 4) // e ∈ E(k4DisjointCopies k) ∧ p ∈ e} ≃
      {e₀ : Set (Fin 4) // e₀ ∈ E(completeThreeHypergraphFin4) ∧ p.2 ∈ e₀} where
  toFun e :=
    ⟨(k4DisjointCopies_edge_copy e.2.1 e.2.2).choose,
      (k4DisjointCopies_edge_copy e.2.1 e.2.2).choose_spec.1,
      (k4DisjointCopies_edge_copy e.2.1 e.2.2).choose_spec.2.1⟩
  invFun e₀ := ⟨Prod.mk p.1 '' e₀.1, ⟨p.1, e₀.1, e₀.2.1, rfl⟩, ⟨p.2, e₀.2.2, rfl⟩⟩
  left_inv e := Subtype.ext (k4DisjointCopies_edge_copy e.2.1 e.2.2).choose_spec.2.2.symm
  right_inv e₀ := Subtype.ext <| by
    have hspec := (k4DisjointCopies_edge_copy (c := p.1) (v := p.2)
      ⟨p.1, e₀.1, e₀.2.1, rfl⟩ ⟨p.2, e₀.2.2, rfl⟩).choose_spec.2.2
    exact Set.image_injective.mpr (Prod.mk_right_injective p.1) hspec.symm

@[simp]
theorem k4DisjointCopiesIncEquiv_symm_apply_coe (k : ℕ) (p : Fin k × Fin 4)
    (e₀ : {e₀ : Set (Fin 4) // e₀ ∈ E(completeThreeHypergraphFin4) ∧ p.2 ∈ e₀}) :
    ((k4DisjointCopiesIncEquiv k p).symm e₀ : Set (Fin k × Fin 4)) =
      Prod.mk p.1 '' e₀.1 := by rfl

/-- Cyclic preference system on `k4DisjointCopies k`, inherited copy-by-copy from `k4CyclicPref`. -/
@[instance_reducible]
noncomputable def k4DisjointCopiesPref (k : ℕ) (p : Fin k × Fin 4) :
    LinearOrder {e : Set (Fin k × Fin 4) // e ∈ E(k4DisjointCopies k) ∧ p ∈ e} :=
  @LinearOrder.lift' _ _ (k4CyclicPref p.2) (k4DisjointCopiesIncEquiv k p)
    (k4DisjointCopiesIncEquiv k p).injective

@[simp, grind =]
theorem k4DisjointCopiesPref_le_iff (k : ℕ) (p : Fin k × Fin 4)
    (x y : {e : Set (Fin k × Fin 4) // e ∈ E(k4DisjointCopies k) ∧ p ∈ e}) :
    (k4DisjointCopiesPref k p).le x y ↔
      (k4CyclicPref p.2).le (k4DisjointCopiesIncEquiv k p x)
        (k4DisjointCopiesIncEquiv k p y) := by rfl

/-- Every stable edge set of `k4DisjointCopies k` under `k4DisjointCopiesPref k` has cardinality
at least `2 * k`. -/
theorem two_mul_le_card_of_isStableEdgeSet_k4DisjointCopies (k : ℕ)
    {S : Finset (Set (Fin k × Fin 4))}
    (hS : IsStableEdgeSet (k4DisjointCopies k) (k4DisjointCopiesPref k)
      (S : Set (Set (Fin k × Fin 4)))) :
    2 * k ≤ S.card := by
  classical
  let Sc : Fin k → Finset (Set (Fin k × Fin 4)) := fun c ↦
    S.filter fun e ↦ ∃ e₀ ∈ E(completeThreeHypergraphFin4), e = Prod.mk c '' e₀
  have hcopy_ge : ∀ c : Fin k, 2 ≤ (Sc c).card := by
    intro c
    let T : Finset (Set (Fin 4)) := (Sc c).image fun e ↦ Prod.snd '' e
    have hT_card : T.card = (Sc c).card := by
      refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq ↦ ?_
      obtain ⟨_, e₁', _, rfl⟩ := Finset.mem_filter.mp he₁
      obtain ⟨_, e₂', _, rfl⟩ := Finset.mem_filter.mp he₂
      have h1 : Prod.snd '' (Prod.mk c '' e₁') = e₁' := by ext x; simp
      have h2 : Prod.snd '' (Prod.mk c '' e₂') = e₂' := by ext x; simp
      rw [h1, h2] at hEq; rw [hEq]
    have hT_stable : IsStableEdgeSet completeThreeHypergraphFin4 k4CyclicPref
        (T : Set (Set (Fin 4))) := by
      refine ⟨fun e₀ he₀ ↦ ?_, fun e₀ he₀ ↦ ?_⟩
      · simp only [T, Finset.mem_coe, Finset.mem_image] at he₀
        obtain ⟨e, heSc, rfl⟩ := he₀
        obtain ⟨_, e₀', he₀', rfl⟩ := Finset.mem_filter.mp heSc
        have : Prod.snd '' (Prod.mk c '' e₀') = e₀' := by ext x; simp
        rwa [this]
      · let e : Set (Fin k × Fin 4) := Prod.mk c '' e₀
        have heE : e ∈ E(k4DisjointCopies k) := ⟨c, e₀, he₀, rfl⟩
        obtain ⟨p, hp, e₁, he₁E, hp₁, he₁S, hle⟩ := hS.2 e heE
        obtain ⟨v, hv₀, rfl⟩ := hp
        obtain ⟨e₁₀, he₁₀E, hv₁₀, he₁_eq⟩ := k4DisjointCopies_edge_copy he₁E hp₁
        have he₁Sc : e₁ ∈ Sc c := Finset.mem_filter.mpr ⟨he₁S, e₁₀, he₁₀E, he₁_eq⟩
        have he₁₀T : e₁₀ ∈ (T : Set (Set (Fin 4))) := by
          simp only [T, Finset.mem_coe, Finset.mem_image]
          exact ⟨e₁, he₁Sc, by rw [he₁_eq]; ext x; simp⟩
        refine ⟨v, hv₀, e₁₀, he₁₀E, hv₁₀, he₁₀T, ?_⟩
        rw [k4DisjointCopiesPref_le_iff] at hle
        have hleft :
            k4DisjointCopiesIncEquiv k (c, v) ⟨e, heE, ⟨v, hv₀, rfl⟩⟩ = ⟨e₀, he₀, hv₀⟩ :=
          (k4DisjointCopiesIncEquiv k (c, v)).apply_symm_apply ⟨e₀, he₀, hv₀⟩
        have hright :
            k4DisjointCopiesIncEquiv k (c, v) ⟨e₁, he₁E, hp₁⟩ = ⟨e₁₀, he₁₀E, hv₁₀⟩ := by
          have : (⟨e₁, he₁E, hp₁⟩ : {x // x ∈ E(k4DisjointCopies k) ∧ (c, v) ∈ x}) =
              (k4DisjointCopiesIncEquiv k (c, v)).symm ⟨e₁₀, he₁₀E, hv₁₀⟩ :=
            Subtype.ext he₁_eq
          rw [this, Equiv.apply_symm_apply]
        rwa [hleft, hright] at hle
    rw [← hT_card]
    exact two_le_card_of_isStableEdgeSet_k4CyclicPref hT_stable
  have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint Sc := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    obtain ⟨_, e₁, he₁E, rfl⟩ := Finset.mem_filter.mp he₁
    obtain ⟨_, e₂, _, heq⟩ := Finset.mem_filter.mp he₂
    obtain ⟨v, hv⟩ := (Set.ncard_pos (Set.toFinite e₁)).mp (by rw [he₁E]; omega)
    have hmem : (c₁, v) ∈ Prod.mk c₁ '' e₁ := ⟨v, hv, rfl⟩
    rw [heq] at hmem
    obtain ⟨_, _, hpair⟩ := hmem
    exact hne (Prod.mk.inj hpair).1.symm
  have hbi_sub : Finset.univ.biUnion Sc ⊆ S := fun e he ↦
    let ⟨_, _, hec⟩ := Finset.mem_biUnion.mp he; (Finset.mem_filter.mp hec).1
  calc 2 * k = ∑ _ : Fin k, 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    _ ≤ ∑ c : Fin k, (Sc c).card := Finset.sum_le_sum fun c _ ↦ hcopy_ge c
    _ = (Finset.univ.biUnion Sc).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card hbi_sub

end Hypergraph

end Papers.arxiv_2606_16921
