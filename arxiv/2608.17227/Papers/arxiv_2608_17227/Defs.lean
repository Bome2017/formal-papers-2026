module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roozbeh Pournader, "Completing the Boundary
   Case of the Mahmoodian-Mirzakhani Conjecture and 117 New Computational 5-Cycle Decompositions
   of Complete Tripartite Graphs", arXiv:2608.17227 (arXiv:2608.17227v1),
   https://arxiv.org/abs/2608.17227v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Eulerian
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Trails

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions and Basic Properties for Tripartite 5-Cycle Decompositions

Foundational definitions and structural lemmas for $5$-cycle decompositions of finite graphs,
complete tripartite graphs, and the Mahmoodian–Mirzakhani admissibility conditions.

## Main declarations

* `Papers.arxiv_2608_17227.HasFiveCycleDecomposition`: existence of a partition of `G.edgeSet`
  into edge-disjoint $5$-cycles.
* `Papers.arxiv_2608_17227.IsFiveCycleDecomp`: predicate for a concrete indexed family of
  $5$-cycles decomposing `G`.
* `Papers.arxiv_2608_17227.HasFiveCycleDecomposition.hasCycleDecomposition`: every $5$-cycle
  decomposition yields a cycle decomposition (`SimpleGraph.HasCycleDecomposition`).
* `Papers.arxiv_2608_17227.IsFiveCycleDecomp.map_iso`,
  `Papers.arxiv_2608_17227.hasFiveCycleDecomposition_iff_of_iso`: transfer of $5$-cycle
  decompositions along graph isomorphisms.
* `Papers.arxiv_2608_17227.IsFiveCycleDecomp.even_degree`,
  `Papers.arxiv_2608_17227.HasFiveCycleDecomposition.even_degree`: every vertex of a
  $5$-cycle-decomposable finite graph has even degree.
* `Papers.arxiv_2608_17227.IsFiveCycleDecomp.card_edgeFinset_eq`,
  `Papers.arxiv_2608_17227.HasFiveCycleDecomposition.five_dvd_card_edgeFinset`: edge count of
  a $5$-cycle decomposition is `5 * k`.
* `Papers.arxiv_2608_17227.hasFiveCycleDecomposition_of_cover_and_card`,
  `Papers.arxiv_2608_17227.card_edgeFinset_eq_of_iso`,
  `Papers.arxiv_2608_17227.fiveWalk_isCycle`: generic cover-and-count sufficiency criterion for
  $5$-cycle decompositions.
* `Papers.arxiv_2608_17227.TripartitePart`,
  `Papers.arxiv_2608_17227.completeTripartiteGraph`: canonical `Fin 3`-indexed carrier for
  $K_{r,s,t}$ via `SimpleGraph.completeMultipartiteGraphFin ![r, s, t]`.
* `Papers.arxiv_2608_17227.completeTripartiteGraphSwap01`,
  `Papers.arxiv_2608_17227.completeTripartiteGraphSwap12`,
  `Papers.arxiv_2608_17227.completeTripartiteGraphIsoCompleteMultipartite`,
  `Papers.arxiv_2608_17227.completeTripartiteGraphIsoOfCardEq`: graph isomorphisms for permuting
  parts and relabeling by finite types of matching cardinalities.
* `Papers.arxiv_2608_17227.degree_completeTripartiteGraph`,
  `Papers.arxiv_2608_17227.card_edgeFinset_completeTripartiteGraph`: vertex degrees and edge
  cardinality of `completeTripartiteGraph r s t`.
* `Papers.arxiv_2608_17227.IsMahmoodianMirzakhaniAdmissible`,
  `Papers.arxiv_2608_17227.isMahmoodianMirzakhaniAdmissible_of_le`,
  `Papers.arxiv_2608_17227.boundary_mul_eq_iff_rat`,
  `Papers.arxiv_2608_17227.boundary_five_dvd`,
  `Papers.arxiv_2608_17227.boundary_eq_left_iff`,
  `Papers.arxiv_2608_17227.boundary_eq_right_iff`: the Mahmoodian–Mirzakhani necessary
  conditions and boundary equalities.
* `Papers.arxiv_2608_17227.forcedSingletonA`, `Papers.arxiv_2608_17227.forcedSingletonB`,
  `Papers.arxiv_2608_17227.forcedSingletonC`,
  `Papers.arxiv_2608_17227.ten_mul_forcedSingletonA`,
  `Papers.arxiv_2608_17227.ten_mul_forcedSingletonB`,
  `Papers.arxiv_2608_17227.ten_mul_forcedSingletonC`: forced singleton-type counts in any
  $5$-cycle decomposition of $K_{r,s,t}$.

## Source correspondence

Anchored to `tripartite_5_cycle.tex` (arXiv:2608.17227v1):

* Section 1, lines 63–80 (`(1)`–`(3)`): `HasFiveCycleDecomposition`, `IsFiveCycleDecomp`,
  `IsMahmoodianMirzakhaniAdmissible`.
* Section 1, lines 83–92: `boundary_eq_left_iff`, `boundary_eq_right_iff`.
* Section 1, lines 138–164 (`(5)`–`(6)`): `forcedSingletonA`, `forcedSingletonB`,
  `forcedSingletonC`, `ten_mul_forcedSingletonA`, `ten_mul_forcedSingletonB`,
  `ten_mul_forcedSingletonC`.
* Section 4, lines 459–461: `boundary_five_dvd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17227

open SimpleGraph Finset

section FiveCycleDecomposition

/-- A simple graph `G` admits a $5$-cycle decomposition if `G.edgeSet` is partitioned by finitely
many pairwise edge-disjoint cycles of length `5`. -/
@[expose] def HasFiveCycleDecomposition {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
    (∀ i, (c i).IsCycle ∧ (c i).length = 5) ∧
      Pairwise (fun i j ↦ Disjoint (c i).edgeSet (c j).edgeSet) ∧
      (⋃ i, (c i).edgeSet) = G.edgeSet

/-- Definitional expansion of `HasFiveCycleDecomposition`. -/
theorem hasFiveCycleDecomposition_def {V : Type*} (G : SimpleGraph V) :
    HasFiveCycleDecomposition G =
      ∃ (k : ℕ) (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
        (∀ i, (c i).IsCycle ∧ (c i).length = 5) ∧
          Pairwise (fun i j ↦ Disjoint (c i).edgeSet (c j).edgeSet) ∧
          (⋃ i, (c i).edgeSet) = G.edgeSet :=
  rfl

/-- Logical characterization of `HasFiveCycleDecomposition`. -/
@[simp, grind =]
theorem hasFiveCycleDecomposition_iff {V : Type*} (G : SimpleGraph V) :
    HasFiveCycleDecomposition G ↔
      ∃ (k : ℕ) (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
        (∀ i, (c i).IsCycle ∧ (c i).length = 5) ∧
          Pairwise (fun i j ↦ Disjoint (c i).edgeSet (c j).edgeSet) ∧
          (⋃ i, (c i).edgeSet) = G.edgeSet :=
  Iff.rfl

/-- Predicate expressing that an indexed family of closed walks `c i` based at `u i` forms a
$5$-cycle decomposition of `G`. -/
@[expose] def IsFiveCycleDecomp {V : Type*} (G : SimpleGraph V) {k : ℕ} (u : Fin k → V)
    (c : ∀ i, G.Walk (u i) (u i)) : Prop :=
  (∀ i, (c i).IsCycle ∧ (c i).length = 5) ∧
    Pairwise (fun i j ↦ Disjoint (c i).edgeSet (c j).edgeSet) ∧
    (⋃ i, (c i).edgeSet) = G.edgeSet

/-- Definitional expansion of `IsFiveCycleDecomp`. -/
theorem isFiveCycleDecomp_def {V : Type*} (G : SimpleGraph V) {k : ℕ} (u : Fin k → V)
    (c : ∀ i, G.Walk (u i) (u i)) :
    IsFiveCycleDecomp G u c =
      ((∀ i, (c i).IsCycle ∧ (c i).length = 5) ∧
        Pairwise (fun i j ↦ Disjoint (c i).edgeSet (c j).edgeSet) ∧
        (⋃ i, (c i).edgeSet) = G.edgeSet) :=
  rfl

/-- Logical characterization of `IsFiveCycleDecomp`. -/
@[simp, grind =]
theorem isFiveCycleDecomp_iff {V : Type*} (G : SimpleGraph V) {k : ℕ} (u : Fin k → V)
    (c : ∀ i, G.Walk (u i) (u i)) :
    IsFiveCycleDecomp G u c ↔
      (∀ i, (c i).IsCycle ∧ (c i).length = 5) ∧
        Pairwise (fun i j ↦ Disjoint (c i).edgeSet (c j).edgeSet) ∧
        (⋃ i, (c i).edgeSet) = G.edgeSet :=
  Iff.rfl

/-- `G` admits a $5$-cycle decomposition if and only if there exists a family witnessing
`IsFiveCycleDecomp`. -/
theorem hasFiveCycleDecomposition_iff_exists_isFiveCycleDecomp {V : Type*} (G : SimpleGraph V) :
    HasFiveCycleDecomposition G ↔
      ∃ (k : ℕ) (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)), IsFiveCycleDecomp G u c :=
  Iff.rfl

/-- Every $5$-cycle decomposition of `G` yields a cycle decomposition in the sense of
`SimpleGraph.HasCycleDecomposition`. -/
theorem HasFiveCycleDecomposition.hasCycleDecomposition {V : Type*} {G : SimpleGraph V}
    (h : HasFiveCycleDecomposition G) : G.HasCycleDecomposition := by
  rcases h with ⟨k, u, c, hcyc, hdisj, hunion⟩
  exact SimpleGraph.hasCycleDecomposition_iff.mpr ⟨k, u, c, fun i ↦ (hcyc i).1, hdisj, hunion⟩

/-- The empty graph admits the empty $5$-cycle decomposition. -/
theorem hasFiveCycleDecomposition_bot {V : Type*} :
    HasFiveCycleDecomposition (⊥ : SimpleGraph V) := by
  refine ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
  simp

/-- Any simple graph on a subsingleton vertex type admits a $5$-cycle decomposition. -/
theorem HasFiveCycleDecomposition.of_subsingleton {V : Type*} (G : SimpleGraph V)
    [Subsingleton V] : HasFiveCycleDecomposition G := by
  rw [Subsingleton.elim G ⊥]
  exact hasFiveCycleDecomposition_bot

/-- Transfer of a $5$-cycle decomposition along a graph isomorphism `e : G ≃g H`. -/
theorem IsFiveCycleDecomp.map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} {u : Fin k → V} {c : ∀ i, G.Walk (u i) (u i)}
    (hc : IsFiveCycleDecomp G u c) :
    IsFiveCycleDecomp H (e ∘ u) (fun i ↦ (c i).map e.toHom) := by
  rw [isFiveCycleDecomp_iff] at hc ⊢
  rcases hc with ⟨hcyc, hdisj, hunion⟩
  have hinj : Function.Injective e.toHom := e.injective
  refine ⟨fun i ↦ ⟨(Walk.isCycle_map_iff_of_injective hinj).mpr (hcyc i).1, ?_⟩, ?_, ?_⟩
  · rw [Walk.length_map, (hcyc i).2]
  · intro i j hij
    rw [Walk.edgeSet_map, Walk.edgeSet_map, Set.disjoint_left]
    rintro _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, heq⟩
    have he₁₂ : e₁ = e₂ := Sym2.map.injective e.injective heq.symm
    exact Set.disjoint_left.mp (hdisj hij) he₁ (he₁₂ ▸ he₂)
  · simp_rw [Walk.edgeSet_map]
    rw [← Set.image_iUnion, hunion]
    ext f
    refine ⟨?_, fun hf ↦ ?_⟩
    · rintro ⟨f', hf', rfl⟩
      exact e.toHom.map_mem_edgeSet hf'
    · refine ⟨f.map e.symm, e.symm.map_mem_edgeSet_iff.mpr hf, ?_⟩
      simp [Sym2.map_map]

/-- Existence of a $5$-cycle decomposition is preserved and reflected by graph isomorphisms. -/
theorem hasFiveCycleDecomposition_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : HasFiveCycleDecomposition G ↔ HasFiveCycleDecomposition H := by
  constructor
  · rintro ⟨k, u, c, hc⟩
    exact ⟨k, e ∘ u, fun i ↦ (c i).map e.toHom,
      IsFiveCycleDecomp.map_iso e ((isFiveCycleDecomp_iff G u c).mpr hc)⟩
  · rintro ⟨k, u, c, hc⟩
    exact ⟨k, e.symm ∘ u, fun i ↦ (c i).map e.symm.toHom,
      IsFiveCycleDecomp.map_iso e.symm ((isFiveCycleDecomp_iff H u c).mpr hc)⟩

/-- In a finite graph admitting a $5$-cycle decomposition, every vertex has even degree. -/
theorem IsFiveCycleDecomp.even_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {u : Fin k → V} {c : ∀ i, G.Walk (u i) (u i)}
    (hc : IsFiveCycleDecomp G u c) (v : V) : Even (G.degree v) := by
  classical
  rw [isFiveCycleDecomp_iff] at hc
  rcases hc with ⟨hcyc, hdisj, hunion⟩
  let E : Fin k → Finset (Sym2 V) := fun i ↦ ((hcyc i).1.isTrail.edgesFinset).filter (v ∈ ·)
  have hE_disj : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint E := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e hei hej
    rw [Finset.mem_filter] at hei hej
    exact Set.disjoint_left.mp (hdisj hij) hei.1 hej.1
  have hInc : G.incidenceFinset v = Finset.univ.disjiUnion E hE_disj := by
    ext e
    rw [incidenceFinset_eq_filter, Finset.mem_filter, mem_edgeFinset, ← hunion, Set.mem_iUnion,
      Finset.mem_disjiUnion]
    constructor
    · rintro ⟨⟨i, hi⟩, hve⟩
      exact ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hi, hve⟩⟩
    · rintro ⟨i, _, hi⟩
      rw [Finset.mem_filter] at hi
      exact ⟨⟨i, hi.1⟩, hi.2⟩
  have hEvenE : ∀ i : Fin k, Even #(E i) := fun i ↦ by
    have htr := (hcyc i).1.isTrail
    have hev := (htr.even_countP_edges_iff v).mpr (fun h ↦ (h rfl).elim)
    simpa [E, Finset.card_def, Multiset.countP_eq_card_filter,
      List.countP_eq_length_filter] using hev
  rw [← card_incidenceFinset_eq_degree, hInc, Finset.card_disjiUnion]
  exact Finset.sum_induction _ (fun n : ℕ ↦ Even n) (fun _ _ ha hb ↦ ha.add hb) Even.zero
    fun i _ ↦ hEvenE i

/-- Every vertex of a finite graph admitting a $5$-cycle decomposition has even degree. -/
theorem HasFiveCycleDecomposition.even_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : HasFiveCycleDecomposition G) (v : V) : Even (G.degree v) := by
  obtain ⟨k, u, c, hc⟩ :=
    (hasFiveCycleDecomposition_iff_exists_isFiveCycleDecomp G).mp hG
  exact IsFiveCycleDecomp.even_degree hc v

/-- A graph decomposed into `k` $5$-cycles has `5 * k` edges. -/
theorem IsFiveCycleDecomp.card_edgeFinset_eq {V : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} {u : Fin k → V} {c : ∀ i, G.Walk (u i) (u i)}
    (hc : IsFiveCycleDecomp G u c) : #G.edgeFinset = 5 * k := by
  rw [isFiveCycleDecomp_iff] at hc
  rcases hc with ⟨hcyc, hdisj, hunion⟩
  let E : Fin k → Finset (Sym2 V) := fun i ↦ (hcyc i).1.isTrail.edgesFinset
  have hdisjE : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint E := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e hei hej
    exact Set.disjoint_left.mp (hdisj hij) hei hej
  have hEq : G.edgeFinset = Finset.univ.disjiUnion E hdisjE := by
    ext e
    simp only [mem_edgeFinset, Finset.mem_disjiUnion, Finset.mem_univ, true_and]
    rw [← hunion, Set.mem_iUnion]
    rfl
  rw [hEq, Finset.card_disjiUnion]
  have hcard : ∀ i : Fin k, #(E i) = 5 := fun i ↦ by
    simpa [E] using (hcyc i).2
  simp [hcard, mul_comm]

/-- If a finite-edge graph has a $5$-cycle decomposition, then `5` divides `#G.edgeFinset`. -/
theorem HasFiveCycleDecomposition.five_dvd_card_edgeFinset {V : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : HasFiveCycleDecomposition G) : 5 ∣ #G.edgeFinset := by
  obtain ⟨k, u, c, hc⟩ :=
    (hasFiveCycleDecomposition_iff_exists_isFiveCycleDecomp G).mp hG
  exact ⟨k, IsFiveCycleDecomp.card_edgeFinset_eq hc⟩

private lemma walk_edgeSet_congr {V I : Type*} {G : SimpleGraph V} {u : I → V}
    (c : ∀ ι, G.Walk (u ι) (u ι)) {ι₁ ι₂ : I} (h : ι₁ = ι₂) :
    (c ι₁).edgeSet = (c ι₂).edgeSet := by
  subst h
  rfl

/-- Graph isomorphisms preserve finite edge counts. -/
theorem card_edgeFinset_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj] (e : H ≃g G) :
    G.edgeFinset.card = H.edgeFinset.card := by
  classical
  symm
  refine Finset.card_bij (fun f _ ↦ f.map e) ?_ ?_ ?_
  · intro f hf
    rw [mem_edgeFinset] at hf ⊢
    rcases f with ⟨u, v⟩
    simpa [Sym2.map_mk] using e.map_rel_iff.mpr hf
  · intro f₁ _ f₂ _ h
    exact Sym2.map.injective e.injective h
  · intro f hf
    rw [mem_edgeFinset] at hf
    refine ⟨f.map e.symm, ?_, ?_⟩
    · rw [mem_edgeFinset]
      rcases f with ⟨u, v⟩
      simpa [Sym2.map_mk] using e.symm.map_rel_iff.mpr hf
    · simp [Sym2.map_map]

/-- Five distinct adjacent vertices `p₀, p₁, p₂, p₃, p₄` form a $5$-cycle in `G`. -/
theorem fiveWalk_isCycle {V : Type*} {G : SimpleGraph V}
    {p₀ p₁ p₂ p₃ p₄ : V} (h₀₁ : G.Adj p₀ p₁) (h₁₂ : G.Adj p₁ p₂)
    (h₂₃ : G.Adj p₂ p₃) (h₃₄ : G.Adj p₃ p₄) (h₄₀ : G.Adj p₄ p₀)
    (hnodup : [p₁, p₂, p₃, p₄, p₀].Nodup) :
    (Walk.cons h₀₁ (Walk.cons h₁₂ (Walk.cons h₂₃
      (Walk.cons h₃₄ (Walk.cons h₄₀ Walk.nil))))).IsCycle ∧
    (Walk.cons h₀₁ (Walk.cons h₁₂ (Walk.cons h₂₃
      (Walk.cons h₃₄ (Walk.cons h₄₀ Walk.nil))))).length = 5 := by
  refine ⟨Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by simp⟩, rfl⟩
  rw [Walk.isPath_def]
  exact hnodup

/-- Any finite family of `I` $5$-cycles covering `G.edgeSet` whose count satisfies
`G.edgeFinset.card = 5 * Fintype.card I` is automatically edge-disjoint, hence forms a
$5$-cycle decomposition of `G`. -/
theorem hasFiveCycleDecomposition_of_cover_and_card {V I : Type*}
    {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [Fintype I] (u : I → V) (c : ∀ ι, G.Walk (u ι) (u ι))
    (hcyc : ∀ ι, (c ι).IsCycle ∧ (c ι).length = 5)
    (hcov : ∀ e ∈ G.edgeSet, ∃ ι, e ∈ (c ι).edgeSet)
    (hcard : G.edgeFinset.card = 5 * Fintype.card I) :
    HasFiveCycleDecomposition G := by
  classical
  let eIdx : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let u' : Fin (Fintype.card I) → V := u ∘ eIdx
  let c' : ∀ i, G.Walk (u' i) (u' i) := fun i ↦ c (eIdx i)
  have hcyc' : ∀ i, (c' i).IsCycle ∧ (c' i).length = 5 := fun i ↦ hcyc (eIdx i)
  let slotType :=
    Σ i : Fin (Fintype.card I), {e : Sym2 V // e ∈ (hcyc' i).1.isTrail.edgesFinset}
  let slotToEdge : slotType → G.edgeFinset := fun ⟨i, ⟨e, he⟩⟩ ↦
    ⟨e, mem_edgeFinset.mpr ((c' i).edges_subset_edgeSet (by simpa using he))⟩
  have hcard_slot : Fintype.card slotType = Fintype.card G.edgeFinset := by
    rw [Fintype.card_sigma]
    have hslot_i : ∀ i : Fin (Fintype.card I),
        Fintype.card {e : Sym2 V // e ∈ (hcyc' i).1.isTrail.edgesFinset} = 5 := fun i ↦ by
      rw [Fintype.card_coe]
      simpa using (hcyc' i).2
    simp only [hslot_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Fintype.card_coe]
    rw [mul_comm, ← hcard]
  have hsurj : Function.Surjective slotToEdge := by
    rintro ⟨e, he⟩
    obtain ⟨ι, hmem⟩ := hcov e (mem_edgeFinset.mp he)
    have heq : (c' (eIdx.symm ι)).edgeSet = (c ι).edgeSet :=
      walk_edgeSet_congr c (eIdx.apply_symm_apply ι)
    have hmem' : e ∈ (c' (eIdx.symm ι)).edgeSet := heq ▸ hmem
    refine ⟨⟨eIdx.symm ι, ⟨e, ?_⟩⟩, rfl⟩
    simpa [Walk.mem_edgeSet] using hmem'
  have hbij : Function.Bijective slotToEdge :=
    (Fintype.bijective_iff_surjective_and_card slotToEdge).mpr ⟨hsurj, hcard_slot⟩
  refine (hasFiveCycleDecomposition_iff G).mpr ⟨Fintype.card I, u', c', hcyc', ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro e hei hej
    have hei' : e ∈ (hcyc' i).1.isTrail.edgesFinset := by simpa [Walk.mem_edgeSet] using hei
    have hej' : e ∈ (hcyc' j).1.isTrail.edgesFinset := by simpa [Walk.mem_edgeSet] using hej
    have hsinj := @hbij.1 ⟨i, ⟨e, hei'⟩⟩ ⟨j, ⟨e, hej'⟩⟩ (Subtype.ext rfl)
    exact hij (congrArg Sigma.fst hsinj)
  · ext e
    rw [Set.mem_iUnion]
    refine ⟨fun ⟨i, he⟩ ↦ (c' i).edgeSet_subset_edgeSet he, fun he ↦ ?_⟩
    obtain ⟨ι, hmem⟩ := hcov e he
    have heq : (c' (eIdx.symm ι)).edgeSet = (c ι).edgeSet :=
      walk_edgeSet_congr c (eIdx.apply_symm_apply ι)
    exact ⟨eIdx.symm ι, heq ▸ hmem⟩

end FiveCycleDecomposition

section CompleteTripartiteGraph

/-- Partite set `Fin (![r, s, t] i)` for part index `i : Fin 3` in $K_{r,s,t}$. -/
abbrev TripartitePart (r s t : ℕ) (i : Fin 3) : Type :=
  Fin (![r, s, t] i)

/-- The complete tripartite graph `K_{r, s, t}` via `SimpleGraph.completeMultipartiteGraphFin`. -/
abbrev completeTripartiteGraph (r s t : ℕ) :
    SimpleGraph (Σ i : Fin 3, TripartitePart r s t i) :=
  SimpleGraph.completeMultipartiteGraphFin ![r, s, t]

/-- `completeTripartiteGraph r s t` coincides with
`SimpleGraph.completeMultipartiteGraphFin ![r, s, t]`. -/
theorem completeTripartiteGraph_eq_completeMultipartiteGraphFin (r s t : ℕ) :
    completeTripartiteGraph r s t = SimpleGraph.completeMultipartiteGraphFin ![r, s, t] :=
  rfl

/-- Adjacency characterization for `completeTripartiteGraph`. -/
@[grind =]
theorem completeTripartiteGraph_adj {r s t : ℕ}
    {u v : Σ i : Fin 3, TripartitePart r s t i} :
    (completeTripartiteGraph r s t).Adj u v ↔ u.1 ≠ v.1 :=
  Iff.rfl

/-- Graph isomorphism swapping the first two parts of `completeTripartiteGraph r s t`. -/
def completeTripartiteGraphSwap01 (r s t : ℕ) :
    completeTripartiteGraph r s t ≃g completeTripartiteGraph s r t where
  toFun
    | ⟨0, x⟩ => ⟨1, x⟩
    | ⟨1, y⟩ => ⟨0, y⟩
    | ⟨2, z⟩ => ⟨2, z⟩
  invFun
    | ⟨0, y⟩ => ⟨1, y⟩
    | ⟨1, x⟩ => ⟨0, x⟩
    | ⟨2, z⟩ => ⟨2, z⟩
  left_inv := by rintro ⟨i, x⟩; fin_cases i <;> rfl
  right_inv := by rintro ⟨i, x⟩; fin_cases i <;> rfl
  map_rel_iff' := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem completeTripartiteGraphSwap01_zero (r s t : ℕ) (x : Fin r) :
    completeTripartiteGraphSwap01 r s t ⟨0, x⟩ = ⟨1, x⟩ := by
  rfl

@[simp]
theorem completeTripartiteGraphSwap01_one (r s t : ℕ) (y : Fin s) :
    completeTripartiteGraphSwap01 r s t ⟨1, y⟩ = ⟨0, y⟩ := by
  rfl

@[simp]
theorem completeTripartiteGraphSwap01_two (r s t : ℕ) (z : Fin t) :
    completeTripartiteGraphSwap01 r s t ⟨2, z⟩ = ⟨2, z⟩ := by
  rfl

@[simp]
theorem completeTripartiteGraphSwap01_symm_zero (r s t : ℕ) (y : Fin s) :
    (completeTripartiteGraphSwap01 r s t).symm ⟨0, y⟩ = ⟨1, y⟩ := by
  rfl

@[simp]
theorem completeTripartiteGraphSwap01_symm_one (r s t : ℕ) (x : Fin r) :
    (completeTripartiteGraphSwap01 r s t).symm ⟨1, x⟩ = ⟨0, x⟩ := by
  rfl

@[simp]
theorem completeTripartiteGraphSwap01_symm_two (r s t : ℕ) (z : Fin t) :
    (completeTripartiteGraphSwap01 r s t).symm ⟨2, z⟩ = ⟨2, z⟩ := by
  rfl

/-- Graph isomorphism swapping the last two parts of `completeTripartiteGraph r s t`. -/
def completeTripartiteGraphSwap12 (r s t : ℕ) :
    completeTripartiteGraph r s t ≃g completeTripartiteGraph r t s where
  toFun
    | ⟨0, x⟩ => ⟨0, x⟩
    | ⟨1, y⟩ => ⟨2, y⟩
    | ⟨2, z⟩ => ⟨1, z⟩
  invFun
    | ⟨0, x⟩ => ⟨0, x⟩
    | ⟨1, z⟩ => ⟨2, z⟩
    | ⟨2, y⟩ => ⟨1, y⟩
  left_inv := by rintro ⟨i, x⟩; fin_cases i <;> rfl
  right_inv := by rintro ⟨i, x⟩; fin_cases i <;> rfl
  map_rel_iff' := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem completeTripartiteGraphSwap12_zero (r s t : ℕ) (x : Fin r) :
    completeTripartiteGraphSwap12 r s t ⟨0, x⟩ = ⟨0, x⟩ := by
  rfl

@[simp]
theorem completeTripartiteGraphSwap12_one (r s t : ℕ) (y : Fin s) :
    completeTripartiteGraphSwap12 r s t ⟨1, y⟩ = ⟨2, y⟩ := by
  rfl

@[simp]
theorem completeTripartiteGraphSwap12_two (r s t : ℕ) (z : Fin t) :
    completeTripartiteGraphSwap12 r s t ⟨2, z⟩ = ⟨1, z⟩ := by
  rfl

@[simp]
theorem completeTripartiteGraphSwap12_symm_zero (r s t : ℕ) (x : Fin r) :
    (completeTripartiteGraphSwap12 r s t).symm ⟨0, x⟩ = ⟨0, x⟩ := by
  rfl

@[simp]
theorem completeTripartiteGraphSwap12_symm_one (r s t : ℕ) (z : Fin t) :
    (completeTripartiteGraphSwap12 r s t).symm ⟨1, z⟩ = ⟨2, z⟩ := by
  rfl

@[simp]
theorem completeTripartiteGraphSwap12_symm_two (r s t : ℕ) (y : Fin s) :
    (completeTripartiteGraphSwap12 r s t).symm ⟨2, y⟩ = ⟨1, y⟩ := by
  rfl

section CardIso

universe u

/-- Graph isomorphism from `completeTripartiteGraph r s t` to `completeMultipartiteGraph V`
for any `Fin 3`-indexed family of finite types `V` of cardinalities `r`, `s`, `t`. -/
noncomputable def completeTripartiteGraphIsoCompleteMultipartite {r s t : ℕ}
    {V : Fin 3 → Type u} [Fintype (V 0)] [Fintype (V 1)] [Fintype (V 2)]
    (h0 : Fintype.card (V 0) = r) (h1 : Fintype.card (V 1) = s)
    (h2 : Fintype.card (V 2) = t) :
    completeTripartiteGraph r s t ≃g completeMultipartiteGraph V where
  toFun
    | ⟨0, x⟩ => ⟨0, (Fintype.equivFinOfCardEq h0).symm x⟩
    | ⟨1, y⟩ => ⟨1, (Fintype.equivFinOfCardEq h1).symm y⟩
    | ⟨2, z⟩ => ⟨2, (Fintype.equivFinOfCardEq h2).symm z⟩
  invFun
    | ⟨0, x⟩ => ⟨0, Fintype.equivFinOfCardEq h0 x⟩
    | ⟨1, y⟩ => ⟨1, Fintype.equivFinOfCardEq h1 y⟩
    | ⟨2, z⟩ => ⟨2, Fintype.equivFinOfCardEq h2 z⟩
  left_inv := by
    rintro ⟨⟨_ | _ | _ | _, hi⟩, x⟩
    · exact congrArg (Sigma.mk 0) (Equiv.apply_symm_apply _ x)
    · exact congrArg (Sigma.mk 1) (Equiv.apply_symm_apply _ x)
    · exact congrArg (Sigma.mk 2) (Equiv.apply_symm_apply _ x)
    · omega
  right_inv := by
    rintro ⟨⟨_ | _ | _ | _, hi⟩, x⟩
    · exact congrArg (Sigma.mk 0) (Equiv.symm_apply_apply _ x)
    · exact congrArg (Sigma.mk 1) (Equiv.symm_apply_apply _ x)
    · exact congrArg (Sigma.mk 2) (Equiv.symm_apply_apply _ x)
    · omega
  map_rel_iff' := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem completeTripartiteGraphIsoCompleteMultipartite_zero {r s t : ℕ}
    {V : Fin 3 → Type u} [Fintype (V 0)] [Fintype (V 1)] [Fintype (V 2)]
    (h0 : Fintype.card (V 0) = r) (h1 : Fintype.card (V 1) = s)
    (h2 : Fintype.card (V 2) = t) (x : Fin r) :
    completeTripartiteGraphIsoCompleteMultipartite h0 h1 h2 ⟨0, x⟩ =
      ⟨0, (Fintype.equivFinOfCardEq h0).symm x⟩ := by
  rfl

@[simp]
theorem completeTripartiteGraphIsoCompleteMultipartite_one {r s t : ℕ}
    {V : Fin 3 → Type u} [Fintype (V 0)] [Fintype (V 1)] [Fintype (V 2)]
    (h0 : Fintype.card (V 0) = r) (h1 : Fintype.card (V 1) = s)
    (h2 : Fintype.card (V 2) = t) (y : Fin s) :
    completeTripartiteGraphIsoCompleteMultipartite h0 h1 h2 ⟨1, y⟩ =
      ⟨1, (Fintype.equivFinOfCardEq h1).symm y⟩ := by
  rfl

@[simp]
theorem completeTripartiteGraphIsoCompleteMultipartite_two {r s t : ℕ}
    {V : Fin 3 → Type u} [Fintype (V 0)] [Fintype (V 1)] [Fintype (V 2)]
    (h0 : Fintype.card (V 0) = r) (h1 : Fintype.card (V 1) = s)
    (h2 : Fintype.card (V 2) = t) (z : Fin t) :
    completeTripartiteGraphIsoCompleteMultipartite h0 h1 h2 ⟨2, z⟩ =
      ⟨2, (Fintype.equivFinOfCardEq h2).symm z⟩ := by
  rfl

@[simp]
theorem completeTripartiteGraphIsoCompleteMultipartite_symm_zero {r s t : ℕ}
    {V : Fin 3 → Type u} [Fintype (V 0)] [Fintype (V 1)] [Fintype (V 2)]
    (h0 : Fintype.card (V 0) = r) (h1 : Fintype.card (V 1) = s)
    (h2 : Fintype.card (V 2) = t) (x : V 0) :
    (completeTripartiteGraphIsoCompleteMultipartite h0 h1 h2).symm ⟨0, x⟩ =
      ⟨0, Fintype.equivFinOfCardEq h0 x⟩ := by
  rfl

@[simp]
theorem completeTripartiteGraphIsoCompleteMultipartite_symm_one {r s t : ℕ}
    {V : Fin 3 → Type u} [Fintype (V 0)] [Fintype (V 1)] [Fintype (V 2)]
    (h0 : Fintype.card (V 0) = r) (h1 : Fintype.card (V 1) = s)
    (h2 : Fintype.card (V 2) = t) (y : V 1) :
    (completeTripartiteGraphIsoCompleteMultipartite h0 h1 h2).symm ⟨1, y⟩ =
      ⟨1, Fintype.equivFinOfCardEq h1 y⟩ := by
  rfl

@[simp]
theorem completeTripartiteGraphIsoCompleteMultipartite_symm_two {r s t : ℕ}
    {V : Fin 3 → Type u} [Fintype (V 0)] [Fintype (V 1)] [Fintype (V 2)]
    (h0 : Fintype.card (V 0) = r) (h1 : Fintype.card (V 1) = s)
    (h2 : Fintype.card (V 2) = t) (z : V 2) :
    (completeTripartiteGraphIsoCompleteMultipartite h0 h1 h2).symm ⟨2, z⟩ =
      ⟨2, Fintype.equivFinOfCardEq h2 z⟩ := by
  rfl

/-- Graph isomorphism from `completeTripartiteGraph r s t` to `completeMultipartiteGraph ![A, B, C]`
for finite types `A`, `B`, `C` of cardinalities `r`, `s`, `t`. -/
noncomputable def completeTripartiteGraphIsoOfCardEq {r s t : ℕ} {A B C : Type u}
    [Fintype A] [Fintype B] [Fintype C]
    (hA : Fintype.card A = r) (hB : Fintype.card B = s) (hC : Fintype.card C = t) :
    completeTripartiteGraph r s t ≃g completeMultipartiteGraph ![A, B, C] :=
  @completeTripartiteGraphIsoCompleteMultipartite r s t ![A, B, C]
    (inferInstanceAs (Fintype A)) (inferInstanceAs (Fintype B)) (inferInstanceAs (Fintype C))
    hA hB hC

@[simp]
theorem completeTripartiteGraphIsoOfCardEq_zero {r s t : ℕ} {A B C : Type u}
    [Fintype A] [Fintype B] [Fintype C]
    (hA : Fintype.card A = r) (hB : Fintype.card B = s) (hC : Fintype.card C = t) (x : Fin r) :
    completeTripartiteGraphIsoOfCardEq hA hB hC ⟨0, x⟩ =
      ⟨0, (Fintype.equivFinOfCardEq hA).symm x⟩ := by
  rfl

@[simp]
theorem completeTripartiteGraphIsoOfCardEq_one {r s t : ℕ} {A B C : Type u}
    [Fintype A] [Fintype B] [Fintype C]
    (hA : Fintype.card A = r) (hB : Fintype.card B = s) (hC : Fintype.card C = t) (y : Fin s) :
    completeTripartiteGraphIsoOfCardEq hA hB hC ⟨1, y⟩ =
      ⟨1, (Fintype.equivFinOfCardEq hB).symm y⟩ := by
  rfl

@[simp]
theorem completeTripartiteGraphIsoOfCardEq_two {r s t : ℕ} {A B C : Type u}
    [Fintype A] [Fintype B] [Fintype C]
    (hA : Fintype.card A = r) (hB : Fintype.card B = s) (hC : Fintype.card C = t) (z : Fin t) :
    completeTripartiteGraphIsoOfCardEq hA hB hC ⟨2, z⟩ =
      ⟨2, (Fintype.equivFinOfCardEq hC).symm z⟩ := by
  rfl

@[simp]
theorem completeTripartiteGraphIsoOfCardEq_symm_zero {r s t : ℕ} {A B C : Type u}
    [Fintype A] [Fintype B] [Fintype C]
    (hA : Fintype.card A = r) (hB : Fintype.card B = s) (hC : Fintype.card C = t) (x : A) :
    (completeTripartiteGraphIsoOfCardEq hA hB hC).symm ⟨0, x⟩ =
      ⟨0, Fintype.equivFinOfCardEq hA x⟩ := by
  rfl

@[simp]
theorem completeTripartiteGraphIsoOfCardEq_symm_one {r s t : ℕ} {A B C : Type u}
    [Fintype A] [Fintype B] [Fintype C]
    (hA : Fintype.card A = r) (hB : Fintype.card B = s) (hC : Fintype.card C = t) (y : B) :
    (completeTripartiteGraphIsoOfCardEq hA hB hC).symm ⟨1, y⟩ =
      ⟨1, Fintype.equivFinOfCardEq hB y⟩ := by
  rfl

@[simp]
theorem completeTripartiteGraphIsoOfCardEq_symm_two {r s t : ℕ} {A B C : Type u}
    [Fintype A] [Fintype B] [Fintype C]
    (hA : Fintype.card A = r) (hB : Fintype.card B = s) (hC : Fintype.card C = t) (z : C) :
    (completeTripartiteGraphIsoOfCardEq hA hB hC).symm ⟨2, z⟩ =
      ⟨2, Fintype.equivFinOfCardEq hC z⟩ := by
  rfl

end CardIso

/-- Degree of any vertex in `completeTripartiteGraph r s t`. -/
theorem degree_completeTripartiteGraph (r s t : ℕ)
    (u : Σ i : Fin 3, TripartitePart r s t i) :
    (completeTripartiteGraph r s t).degree u =
      match u.1 with
      | 0 => s + t
      | 1 => r + t
      | 2 => r + s := by
  rw [SimpleGraph.degree_completeMultipartiteGraphFin, Fin.sum_univ_three]
  rcases u with ⟨⟨_ | _ | _ | _, hi⟩, x⟩
  · change r + s + t - r = s + t; omega
  · change r + s + t - s = r + t; omega
  · change r + s + t - t = r + s; omega
  · omega

@[simp]
theorem degree_completeTripartiteGraph_zero (r s t : ℕ) (x : TripartitePart r s t 0) :
    (completeTripartiteGraph r s t).degree ⟨0, x⟩ = s + t :=
  degree_completeTripartiteGraph r s t ⟨0, x⟩

@[simp]
theorem degree_completeTripartiteGraph_one (r s t : ℕ) (y : TripartitePart r s t 1) :
    (completeTripartiteGraph r s t).degree ⟨1, y⟩ = r + t :=
  degree_completeTripartiteGraph r s t ⟨1, y⟩

@[simp]
theorem degree_completeTripartiteGraph_two (r s t : ℕ) (z : TripartitePart r s t 2) :
    (completeTripartiteGraph r s t).degree ⟨2, z⟩ = r + s :=
  degree_completeTripartiteGraph r s t ⟨2, z⟩

/-- The number of edges of `completeTripartiteGraph r s t` is `r * s + r * t + s * t`. -/
theorem card_edgeFinset_completeTripartiteGraph (r s t : ℕ) :
    #(completeTripartiteGraph r s t).edgeFinset = r * s + r * t + s * t := by
  have hsum := sum_degrees_eq_twice_card_edges (completeTripartiteGraph r s t)
  rw [Fintype.sum_sigma, Fin.sum_univ_three] at hsum
  simp only [degree_completeTripartiteGraph_zero, degree_completeTripartiteGraph_one,
    degree_completeTripartiteGraph_two, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_fin] at hsum
  dsimp [TripartitePart] at hsum
  have hmul : 2 * #(completeTripartiteGraph r s t).edgeFinset =
      2 * (r * s + r * t + s * t) := by
    linarith
  exact Nat.mul_left_cancel (by decide : 0 < 2) hmul

end CompleteTripartiteGraph

section MahmoodianMirzakhani

/-- The Mahmoodian–Mirzakhani necessary conditions for `K_{r, s, t}` to admit a $5$-cycle
decomposition, stated symmetrically for all three parts. -/
def IsMahmoodianMirzakhaniAdmissible (r s t : ℕ) : Prop :=
  0 < r ∧ 0 < s ∧ 0 < t ∧ (r % 2 = s % 2 ∧ s % 2 = t % 2) ∧
    5 ∣ (r * s + r * t + s * t) ∧
    t * (r + s) ≤ 4 * r * s ∧ s * (r + t) ≤ 4 * r * t ∧ r * (s + t) ≤ 4 * s * t

/-- Definitional expansion of `IsMahmoodianMirzakhaniAdmissible`. -/
theorem isMahmoodianMirzakhaniAdmissible_def (r s t : ℕ) :
    IsMahmoodianMirzakhaniAdmissible r s t =
      (0 < r ∧ 0 < s ∧ 0 < t ∧ (r % 2 = s % 2 ∧ s % 2 = t % 2) ∧
        5 ∣ (r * s + r * t + s * t) ∧
        t * (r + s) ≤ 4 * r * s ∧ s * (r + t) ≤ 4 * r * t ∧ r * (s + t) ≤ 4 * s * t) := by
  rfl

/-- Logical characterization of `IsMahmoodianMirzakhaniAdmissible`. -/
@[simp, grind =]
theorem isMahmoodianMirzakhaniAdmissible_iff (r s t : ℕ) :
    IsMahmoodianMirzakhaniAdmissible r s t ↔
      0 < r ∧ 0 < s ∧ 0 < t ∧ (r % 2 = s % 2 ∧ s % 2 = t % 2) ∧
        5 ∣ (r * s + r * t + s * t) ∧
        t * (r + s) ≤ 4 * r * s ∧ s * (r + t) ≤ 4 * r * t ∧ r * (s + t) ≤ 4 * s * t :=
  Iff.rfl

/-- Swapping the first two part sizes preserves `IsMahmoodianMirzakhaniAdmissible`. -/
theorem IsMahmoodianMirzakhaniAdmissible.swap_01 {r s t : ℕ}
    (h : IsMahmoodianMirzakhaniAdmissible r s t) :
    IsMahmoodianMirzakhaniAdmissible s r t := by
  rw [isMahmoodianMirzakhaniAdmissible_iff] at h ⊢
  rcases h with ⟨hr, hs, ht, ⟨hrs, hst⟩, hdvd, h1, h2, h3⟩
  refine ⟨hs, hr, ht, ⟨hrs.symm, hrs.trans hst⟩, ?_, ?_, h3, h2⟩
  · convert hdvd using 1; ring
  · simpa [add_comm, mul_comm, mul_assoc, mul_left_comm] using h1

/-- Swapping the last two part sizes preserves `IsMahmoodianMirzakhaniAdmissible`. -/
theorem IsMahmoodianMirzakhaniAdmissible.swap_12 {r s t : ℕ}
    (h : IsMahmoodianMirzakhaniAdmissible r s t) :
    IsMahmoodianMirzakhaniAdmissible r t s := by
  rw [isMahmoodianMirzakhaniAdmissible_iff] at h ⊢
  rcases h with ⟨hr, hs, ht, ⟨hrs, hst⟩, hdvd, h1, h2, h3⟩
  refine ⟨hr, ht, hs, ⟨hrs.trans hst, hst.symm⟩, ?_, h2, h1, ?_⟩
  · convert hdvd using 1; ring
  · simpa [add_comm, mul_comm, mul_assoc, mul_left_comm] using h3

/-- When `r ≤ s ≤ t`, the two remaining Mahmoodian–Mirzakhani inequalities follow from
`t * (r + s) ≤ 4 * r * s`. -/
theorem isMahmoodianMirzakhaniAdmissible_of_le {r s t : ℕ}
    (hr : 0 < r) (hrs : r ≤ s) (hst : s ≤ t)
    (hpar : r % 2 = s % 2 ∧ s % 2 = t % 2)
    (hdvd : 5 ∣ (r * s + r * t + s * t))
    (hbound : t * (r + s) ≤ 4 * r * s) :
    IsMahmoodianMirzakhaniAdmissible r s t := by
  refine (isMahmoodianMirzakhaniAdmissible_iff r s t).mpr
    ⟨hr, lt_of_lt_of_le hr hrs, lt_of_lt_of_le hr (hrs.trans hst), hpar, hdvd, hbound, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Equivalence between the rational boundary equation `t = 4rs / (r + s)` and the cleared integer
form `t * (r + s) = 4 * r * s` when `0 < r + s`. -/
theorem boundary_mul_eq_iff_rat {r s t : ℕ} (hrs : 0 < r + s) :
    (t : ℚ) = 4 * (r : ℚ) * s / (r + s) ↔ t * (r + s) = 4 * r * s := by
  have hne : ((r : ℚ) + (s : ℚ)) ≠ 0 := by
    exact_mod_cast hrs.ne'
  rw [eq_div_iff hne]
  exact_mod_cast Iff.rfl

/-- On the boundary `t * (r + s) = 4 * r * s`, the edge count `r * s + r * t + s * t` is
automatically divisible by `5`. -/
theorem boundary_five_dvd {r s t : ℕ} (h : t * (r + s) = 4 * r * s) :
    5 ∣ r * s + r * t + s * t := by
  refine ⟨r * s, ?_⟩
  calc
    r * s + r * t + s * t = r * s + t * (r + s) := by ring
    _ = r * s + 4 * r * s := by rw [h]
    _ = 5 * (r * s) := by ring

/-- When the two smaller parts are equal (`r = s` with `0 < r`), boundary equality forces
`t = 2 * r`. -/
theorem boundary_eq_left_iff {r s t : ℕ} (hrs : r = s) (hr : 0 < r) :
    t * (r + s) = 4 * r * s ↔ t = 2 * r := by
  subst hrs
  have h2r : 0 < 2 * r := by omega
  constructor
  · intro h
    have hmul : t * (2 * r) = (2 * r) * (2 * r) := by linarith
    exact Nat.mul_right_cancel h2r hmul
  · intro h
    rw [h]
    ring

/-- When the two larger parts are equal (`s = t` with `0 < s`), boundary equality forces
`s = 3 * r`. -/
theorem boundary_eq_right_iff {r s t : ℕ} (hst : s = t) (hs : 0 < s) :
    t * (r + s) = 4 * r * s ↔ s = 3 * r := by
  subst hst
  constructor
  · intro h
    have hmul : (r + s) * s = (4 * r) * s := by linarith
    have hsum : r + s = 4 * r := Nat.mul_right_cancel hs hmul
    omega
  · intro h
    rw [h]
    ring

/-- Forced number of $5$-cycles with singleton vertex in part `A` (of size `r`). -/
def forcedSingletonA (r s t : ℕ) : ℤ :=
  (4 * (s : ℤ) * t - r * s - r * t) / 10

/-- Definitional expansion of `forcedSingletonA`. -/
theorem forcedSingletonA_def (r s t : ℕ) :
    forcedSingletonA r s t = (4 * (s : ℤ) * t - r * s - r * t) / 10 := by
  rfl

/-- Forced number of $5$-cycles with singleton vertex in part `B` (of size `s`). -/
def forcedSingletonB (r s t : ℕ) : ℤ :=
  (4 * (r : ℤ) * t - r * s - s * t) / 10

/-- Definitional expansion of `forcedSingletonB`. -/
theorem forcedSingletonB_def (r s t : ℕ) :
    forcedSingletonB r s t = (4 * (r : ℤ) * t - r * s - s * t) / 10 := by
  rfl

/-- Forced number of $5$-cycles with singleton vertex in part `C` (of size `t`). -/
def forcedSingletonC (r s t : ℕ) : ℤ :=
  (4 * (r : ℤ) * s - r * t - s * t) / 10

/-- Definitional expansion of `forcedSingletonC`. -/
theorem forcedSingletonC_def (r s t : ℕ) :
    forcedSingletonC r s t = (4 * (r : ℤ) * s - r * t - s * t) / 10 := by
  rfl

private lemma ten_dvd_of_two_and_five {n : ℤ} (h2 : (2 : ℤ) ∣ n) (h5 : (5 : ℤ) ∣ n) :
    (10 : ℤ) ∣ n := by
  omega

private lemma two_dvd_sub_of_mod_eq (a b c : ℕ) (hbc : b % 2 = c % 2) :
    (2 : ℤ) ∣ 4 * (b : ℤ) * c - a * b - a * c := by
  have hsum : (2 : ℤ) ∣ (b : ℤ) + c := by omega
  rcases hsum with ⟨m, hm⟩
  refine ⟨2 * (b : ℤ) * c - a * m, ?_⟩
  calc
    (4 * (b : ℤ) * c - a * b - a * c : ℤ) = 4 * b * c - a * (b + c) := by ring
    _ = 4 * b * c - a * (2 * m) := by rw [hm]
    _ = 2 * (2 * b * c - a * m) := by ring

/-- Under same-parity and divisibility-by-`5` conditions, `10 * forcedSingletonA r s t` equals
`4st - rs - rt`. -/
theorem ten_mul_forcedSingletonA {r s t : ℕ}
    (hpar : r % 2 = s % 2 ∧ s % 2 = t % 2) (hdvd : 5 ∣ (r * s + r * t + s * t)) :
    10 * forcedSingletonA r s t = 4 * (s : ℤ) * t - r * s - r * t := by
  rw [forcedSingletonA_def]
  have h2 : (2 : ℤ) ∣ 4 * (s : ℤ) * t - r * s - r * t :=
    two_dvd_sub_of_mod_eq r s t hpar.2
  have h5 : (5 : ℤ) ∣ 4 * (s : ℤ) * t - r * s - r * t := by
    rcases hdvd with ⟨k, hk⟩
    refine ⟨(s : ℤ) * t - k, ?_⟩
    have hkz : (r : ℤ) * s + r * t + s * t = 5 * k := by exact_mod_cast hk
    linarith
  exact Int.mul_ediv_cancel' (ten_dvd_of_two_and_five h2 h5)

/-- Under same-parity and divisibility-by-`5` conditions, `10 * forcedSingletonB r s t` equals
`4rt - rs - st`. -/
theorem ten_mul_forcedSingletonB {r s t : ℕ}
    (hpar : r % 2 = s % 2 ∧ s % 2 = t % 2) (hdvd : 5 ∣ (r * s + r * t + s * t)) :
    10 * forcedSingletonB r s t = 4 * (r : ℤ) * t - r * s - s * t := by
  rw [forcedSingletonB_def]
  have h2 : (2 : ℤ) ∣ 4 * (r : ℤ) * t - r * s - s * t := by
    have hrt : r % 2 = t % 2 := hpar.1.trans hpar.2
    have hd := two_dvd_sub_of_mod_eq s r t hrt
    rwa [mul_comm (s : ℤ) (r : ℤ)] at hd
  have h5 : (5 : ℤ) ∣ 4 * (r : ℤ) * t - r * s - s * t := by
    rcases hdvd with ⟨k, hk⟩
    refine ⟨(r : ℤ) * t - k, ?_⟩
    have hkz : (r : ℤ) * s + r * t + s * t = 5 * k := by exact_mod_cast hk
    linarith
  exact Int.mul_ediv_cancel' (ten_dvd_of_two_and_five h2 h5)

/-- Under same-parity and divisibility-by-`5` conditions, `10 * forcedSingletonC r s t` equals
`4rs - rt - st`. -/
theorem ten_mul_forcedSingletonC {r s t : ℕ}
    (hpar : r % 2 = s % 2 ∧ s % 2 = t % 2) (hdvd : 5 ∣ (r * s + r * t + s * t)) :
    10 * forcedSingletonC r s t = 4 * (r : ℤ) * s - r * t - s * t := by
  rw [forcedSingletonC_def]
  have h2 : (2 : ℤ) ∣ 4 * (r : ℤ) * s - r * t - s * t := by
    have hd := two_dvd_sub_of_mod_eq t r s hpar.1
    rw [mul_comm (t : ℤ) (r : ℤ), mul_comm (t : ℤ) (s : ℤ)] at hd
    exact hd
  have h5 : (5 : ℤ) ∣ 4 * (r : ℤ) * s - r * t - s * t := by
    rcases hdvd with ⟨k, hk⟩
    refine ⟨(r : ℤ) * s - k, ?_⟩
    have hkz : (r : ℤ) * s + r * t + s * t = 5 * k := by exact_mod_cast hk
    linarith
  exact Int.mul_ediv_cancel' (ten_dvd_of_two_and_five h2 h5)

/-- Nonnegativity of `forcedSingletonA r s t` under the admissibility inequality
`r * (s + t) ≤ 4 * s * t`. -/
theorem forcedSingletonA_nonneg {r s t : ℕ}
    (hpar : r % 2 = s % 2 ∧ s % 2 = t % 2) (hdvd : 5 ∣ (r * s + r * t + s * t))
    (hbound : r * (s + t) ≤ 4 * s * t) : 0 ≤ forcedSingletonA r s t := by
  have h10 := ten_mul_forcedSingletonA hpar hdvd
  have hle : (r : ℤ) * (s + t) ≤ 4 * s * t := by exact_mod_cast hbound
  linarith

/-- Nonnegativity of `forcedSingletonB r s t` under the admissibility inequality
`s * (r + t) ≤ 4 * r * t`. -/
theorem forcedSingletonB_nonneg {r s t : ℕ}
    (hpar : r % 2 = s % 2 ∧ s % 2 = t % 2) (hdvd : 5 ∣ (r * s + r * t + s * t))
    (hbound : s * (r + t) ≤ 4 * r * t) : 0 ≤ forcedSingletonB r s t := by
  have h10 := ten_mul_forcedSingletonB hpar hdvd
  have hle : (s : ℤ) * (r + t) ≤ 4 * r * t := by exact_mod_cast hbound
  linarith

/-- Nonnegativity of `forcedSingletonC r s t` under the admissibility inequality
`t * (r + s) ≤ 4 * r * s`. -/
theorem forcedSingletonC_nonneg {r s t : ℕ}
    (hpar : r % 2 = s % 2 ∧ s % 2 = t % 2) (hdvd : 5 ∣ (r * s + r * t + s * t))
    (hbound : t * (r + s) ≤ 4 * r * s) : 0 ≤ forcedSingletonC r s t := by
  have h10 := ten_mul_forcedSingletonC hpar hdvd
  have hle : (t : ℤ) * (r + s) ≤ 4 * r * s := by exact_mod_cast hbound
  linarith

/-- On the boundary `t * (r + s) = 4 * r * s`, the forced count of `C`-singleton cycles is `0`. -/
theorem forcedSingletonC_eq_zero_of_boundary {r s t : ℕ} (h : t * (r + s) = 4 * r * s) :
    forcedSingletonC r s t = 0 := by
  have hz : (t : ℤ) * (r + s) = 4 * r * s := by exact_mod_cast h
  have hnum : 4 * (r : ℤ) * s - r * t - s * t = 0 := by linarith
  rw [forcedSingletonC_def, hnum]
  rfl

/-- Five times the sum of the three forced singleton counts equals `r * s + r * t + s * t`. -/
theorem five_mul_sum_forcedSingleton {r s t : ℕ}
    (hpar : r % 2 = s % 2 ∧ s % 2 = t % 2) (hdvd : 5 ∣ (r * s + r * t + s * t)) :
    5 * (forcedSingletonA r s t + forcedSingletonB r s t + forcedSingletonC r s t) =
      (r : ℤ) * s + r * t + s * t := by
  have hA := ten_mul_forcedSingletonA hpar hdvd
  have hB := ten_mul_forcedSingletonB hpar hdvd
  have hC := ten_mul_forcedSingletonC hpar hdvd
  linarith

/-- Intended-domain witness from the boundary example `K_{35, 65, 91}`: `(35, 65, 91)` is
Mahmoodian–Mirzakhani admissible. -/
theorem isMahmoodianMirzakhaniAdmissible_35_65_91 :
    IsMahmoodianMirzakhaniAdmissible 35 65 91 := by
  refine (isMahmoodianMirzakhaniAdmissible_iff 35 65 91).mpr
    ⟨by omega, by omega, by omega, ⟨rfl, rfl⟩, ⟨2275, rfl⟩, by omega, by omega, by omega⟩

/-- Intended-domain witness from the computational interior case `K_{9, 19, 23}`: `(9, 19, 23)` is
Mahmoodian–Mirzakhani admissible. -/
theorem isMahmoodianMirzakhaniAdmissible_9_19_23 :
    IsMahmoodianMirzakhaniAdmissible 9 19 23 := by
  refine (isMahmoodianMirzakhaniAdmissible_iff 9 19 23).mpr
    ⟨by omega, by omega, by omega, ⟨rfl, rfl⟩, ⟨163, rfl⟩, by omega, by omega, by omega⟩

/-- Negative benchmark: `(1, 1, 2)` satisfies the edge-divisibility and inequality conditions but
fails same parity, hence is not Mahmoodian–Mirzakhani admissible. -/
theorem not_isMahmoodianMirzakhaniAdmissible_1_1_2 :
    ¬ IsMahmoodianMirzakhaniAdmissible 1 1 2 := by
  rw [isMahmoodianMirzakhaniAdmissible_iff]
  intro h
  have hpar := h.2.2.2.1.2
  omega

end MahmoodianMirzakhani

end Papers.arxiv_2608_17227
