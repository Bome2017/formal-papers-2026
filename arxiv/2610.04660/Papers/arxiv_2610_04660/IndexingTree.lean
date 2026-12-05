module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaokun Feng, Hui Lei, Zijian
   Ren, "The asymptotic maximum oriented diameter of graphs", arXiv:2610.04660,
   https://arxiv.org/abs/2610.04660. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04660.Defs
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Combinatorics.SimpleGraph.Dart

/-!
# Degree-3 Indexing Tree and Path-Lifting Correspondence

Formalization of the indexing tree $\mathcal{T}$ constructed from a spanning tree $T$ of a finite
nontrivial connected graph by replacing each vertex $x$ with a path $Q_x$ of length
$\deg_T(x) - 1$ (on $\deg_T(x)$ dart nodes), together with its node and edge counts,
maximum-degree bound $\le 3$, treehood, and unique-path lifting correspondence for
Ai, Feng, Lei, and Ren, *The asymptotic maximum oriented diameter of graphs* (`arXiv:2610.04660`),
verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_04660.dartIdx`: deterministic equivalence between the fiber
  `{d : T.Dart // d.fst = x}` and `Fin (T.degree x)`.
- `Papers.arxiv_2610_04660.repDart`: chosen representative dart `r_x` in the fiber `Q_x`.
- `Papers.arxiv_2610_04660.calT`: the indexing graph $\mathcal{T}$ on `T.Dart`, with adjacency
  characterization `calT_adj_iff`.
- `Papers.arxiv_2610_04660.sum_degrees_tree_eq`, `Papers.arxiv_2610_04660.card_dart_eq`,
  `Papers.arxiv_2610_04660.calT_edgeFinset_card`: node count `2 * n - 2` and edge count
  `2 * n - 3`.
- `Papers.arxiv_2610_04660.calT_degree_le_three`, `Papers.arxiv_2610_04660.calT_isTree`:
  $\mathcal{T}$ is a tree of maximum degree at most `3`.
- `Papers.arxiv_2610_04660.calT_induce_fiber_preconnected`,
  `Papers.arxiv_2610_04660.exists_dart_fst_eq_mem_uniquePath_iff`,
  `Papers.arxiv_2610_04660.dart_mem_uniquePath_of_edge_mem`,
  `Papers.arxiv_2610_04660.reachable_induce_compl_repDart_of_reachable`,
  `Papers.arxiv_2610_04660.not_reachable_induce_compl_of_mem_uniquePath`: path-lifting and
  complement-component bridge lemmas.

## Source correspondence

- `lem:cycle-bags` (`new4__2_.tex:312-338`): `dartIdx`,
  `repDart`, `calT`, `calT_adj_iff`, `calT_degree_le_three`, `calT_isTree`,
  `calT_induce_fiber_preconnected`, `exists_dart_fst_eq_mem_uniquePath_iff`,
  `dart_mem_uniquePath_of_edge_mem`.
- `thm:core` (`new4__2_.tex:456-470`):
  `reachable_induce_compl_repDart_of_reachable`,
  `not_reachable_induce_compl_of_mem_uniquePath`.
- `rem:algorithm` (`new4__2_.tex:506-508`):
  `sum_degrees_tree_eq`, `card_dart_eq`, `calT_edgeFinset_card`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04660

open SimpleGraph Finset

section FiberIndexing

variable {V : Type*}

/-- Deterministic indexing of the darts of `T` with tail `x` by `Fin (T.degree x)`. -/
noncomputable def dartIdx (T : SimpleGraph V) (x : V) [Fintype (T.neighborSet x)] :
    {d : T.Dart // d.fst = x} ≃ Fin (T.degree x) :=
  (T.dartFstEquivNeighborSet x).trans
    ((Fintype.equivFin (T.neighborSet x)).trans (finCongr (T.card_neighborSet_eq_degree x)))

/-- Invariance of `(dartIdx T x ⟨d, hx⟩).1` under tail equality and `Fintype` instances. -/
theorem dartIdx_val_eq {T : SimpleGraph V} {x y : V} [instx : Fintype (T.neighborSet x)]
    [insty : Fintype (T.neighborSet y)] (hxy : x = y) (d : T.Dart) (hx : d.fst = x)
    (hy : d.fst = y) :
    (dartIdx T x ⟨d, hx⟩).1 = (dartIdx T y ⟨d, hy⟩).1 := by
  subst hxy
  cases Subsingleton.elim instx insty
  rfl

/-- Number of darts of `T` with tail `x` equals `T.degree x`. -/
theorem card_dart_fst_eq_degree [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (x : V) :
    Fintype.card {d : T.Dart // d.fst = x} = T.degree x :=
  (Fintype.card_congr (dartIdx T x)).trans (Fintype.card_fin _)

/-- Every vertex in a nontrivial tree has positive degree. -/
theorem isTree_degree_pos [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) (x : V)
    [Fintype (T.neighborSet x)] : 0 < T.degree x := by
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨p⟩ := hT.connected x y
  have hnp : ¬p.Nil := Walk.not_nil_of_ne hy.symm
  exact (p.adj_snd hnp).degree_pos_left

/-- Chosen representative dart `r_x` of `Q_x`, namely the dart at index `0`. -/
noncomputable def repDart [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree)
    [T.LocallyFinite] (x : V) : T.Dart :=
  ((dartIdx T x).symm ⟨0, isTree_degree_pos hT x⟩).1

/-- Definitional equation for `repDart`. -/
theorem repDart_def [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    (x : V) :
    repDart hT x = ((dartIdx T x).symm ⟨0, isTree_degree_pos hT x⟩).1 := by
  rw [repDart]

/-- The representative dart `repDart hT x` has tail `x`. -/
@[simp]
theorem repDart_fst [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    (x : V) : (repDart hT x).fst = x := by
  rw [repDart_def]
  exact ((dartIdx T x).symm ⟨0, isTree_degree_pos hT x⟩).2

/-- The representative dart `repDart hT x` has index `0` in `Q_x`. -/
@[simp]
theorem dartIdx_repDart [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    (x : V) :
    dartIdx T x ⟨repDart hT x, repDart_fst hT x⟩ = ⟨0, isTree_degree_pos hT x⟩ := by
  simp [repDart_def]

/-- `repDart hT` is injective on `V`. -/
theorem repDart_injective [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree)
    [T.LocallyFinite] : Function.Injective (repDart hT) := by
  intro x y hxy
  have hfst := congrArg (fun d : T.Dart ↦ d.fst) hxy
  simpa using hfst

/-- If `x ≠ t.fst`, then `repDart hT x ≠ t`. -/
theorem repDart_ne_of_fst_ne [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree)
    [T.LocallyFinite] {x : V} {t : T.Dart} (hx : x ≠ t.fst) :
    repDart hT x ≠ t := by
  intro heq
  apply hx
  rw [← repDart_fst hT x, heq]

end FiberIndexing

section IndexingGraph

variable {V : Type*}

/-- The indexing graph $\mathcal{T}$ on `T.Dart`: `d₁` and `d₂` are adjacent iff either
`d₂ = d₁.symm` (cross edge between `Q_{d₁.fst}` and `Q_{d₁.snd}`) or `d₁.fst = d₂.fst` and
their indices in `Q_{d₁.fst}` differ by `1`. -/
noncomputable def calT (T : SimpleGraph V) [T.LocallyFinite] : SimpleGraph T.Dart where
  Adj d₁ d₂ :=
    d₂ = d₁.symm ∨
      (d₁.fst = d₂.fst ∧
        ((dartIdx T d₁.fst ⟨d₁, rfl⟩).1 + 1 = (dartIdx T d₂.fst ⟨d₂, rfl⟩).1 ∨
         (dartIdx T d₂.fst ⟨d₂, rfl⟩).1 + 1 = (dartIdx T d₁.fst ⟨d₁, rfl⟩).1))
  symm := ⟨fun d₁ d₂ h ↦ by
    rcases h with rfl | ⟨hfst, h1 | h2⟩
    · exact Or.inl d₁.symm_symm.symm
    · exact Or.inr ⟨hfst.symm, Or.inr h1⟩
    · exact Or.inr ⟨hfst.symm, Or.inl h2⟩⟩
  loopless := ⟨fun d h ↦ by
    rcases h with hsymm | ⟨_, h1 | h2⟩
    · exact d.symm_ne hsymm.symm
    · omega
    · omega⟩

/-- Explicit adjacency characterization in `calT T`. -/
@[simp]
theorem calT_adj_iff (T : SimpleGraph V) [T.LocallyFinite] (d₁ d₂ : T.Dart) :
    (calT T).Adj d₁ d₂ ↔
      d₂ = d₁.symm ∨
        (d₁.fst = d₂.fst ∧
          ((dartIdx T d₁.fst ⟨d₁, rfl⟩).1 + 1 = (dartIdx T d₂.fst ⟨d₂, rfl⟩).1 ∨
           (dartIdx T d₂.fst ⟨d₂, rfl⟩).1 + 1 = (dartIdx T d₁.fst ⟨d₁, rfl⟩).1)) := by
  rw [calT]

/-- Adjacency characterization for two darts lying in the same fiber `Q_x`. -/
theorem calT_adj_same_fst_iff {T : SimpleGraph V} [T.LocallyFinite] {x : V}
    {d₁ d₂ : T.Dart} (h₁ : d₁.fst = x) (h₂ : d₂.fst = x) :
    (calT T).Adj d₁ d₂ ↔
      (dartIdx T x ⟨d₁, h₁⟩).1 + 1 = (dartIdx T x ⟨d₂, h₂⟩).1 ∨
      (dartIdx T x ⟨d₂, h₂⟩).1 + 1 = (dartIdx T x ⟨d₁, h₁⟩).1 := by
  rw [calT_adj_iff]
  constructor
  · rintro (rfl | ⟨_, h12⟩)
    · rw [Dart.fst_symm] at h₂
      exact absurd (h₂.trans h₁.symm) d₁.snd_ne_fst
    · rwa [dartIdx_val_eq h₁ d₁ rfl h₁, dartIdx_val_eq h₂ d₂ rfl h₂] at h12
  · intro h12
    refine Or.inr ⟨h₁.trans h₂.symm, ?_⟩
    rwa [dartIdx_val_eq h₁ d₁ rfl h₁, dartIdx_val_eq h₂ d₂ rfl h₂]

/-- Every dart `d` is adjacent to `d.symm` in `calT T`. -/
theorem calT_adj_symm_self (T : SimpleGraph V) [T.LocallyFinite] (d : T.Dart) :
    (calT T).Adj d d.symm :=
  (calT_adj_iff T d d.symm).mpr (Or.inl rfl)

/-- Decidable adjacency instance for `calT T`. -/
noncomputable instance instDecidableRelCalTAdj (T : SimpleGraph V) [DecidableEq V]
    [T.LocallyFinite] : DecidableRel (calT T).Adj := fun d₁ d₂ ↦
  decidable_of_iff
    (d₂ = d₁.symm ∨
      (d₁.fst = d₂.fst ∧
        ((dartIdx T d₁.fst ⟨d₁, rfl⟩).1 + 1 = (dartIdx T d₂.fst ⟨d₂, rfl⟩).1 ∨
         (dartIdx T d₂.fst ⟨d₂, rfl⟩).1 + 1 = (dartIdx T d₁.fst ⟨d₁, rfl⟩).1)))
    (calT_adj_iff T d₁ d₂).symm

end IndexingGraph

section CountsAndDegree

variable {V : Type*}

/-- Sum of vertex degrees in a finite tree is `2 * |V| - 2`. -/
theorem sum_degrees_tree_eq [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) :
    ∑ x : V, T.degree x = 2 * Fintype.card V - 2 := by
  classical
  have hpos : 1 ≤ Fintype.card V := @Fintype.card_pos V _ hT.connected.nonempty
  have hcard : T.edgeFinset.card + 1 = Fintype.card V := by
    simpa using hT.card_edgeFinset
  rw [T.sum_degrees_eq_twice_card_edges]
  omega

/-- Number of darts in a finite tree is `2 * |V| - 2`. -/
theorem card_dart_eq [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    Fintype.card T.Dart = 2 * Fintype.card V - 2 := by
  rw [T.dart_card_eq_sum_degrees, sum_degrees_tree_eq hT]

private lemma calT_neighborFinset_eq_of_fintype {T : SimpleGraph V} [T.LocallyFinite]
    [DecidableEq V] (d : T.Dart) [Fintype ((calT T).neighborSet d)] :
    ∃ (P Q : Finset T.Dart),
      (calT T).neighborFinset d = insert d.symm (P ∪ Q) ∧
      d.symm ∉ P ∪ Q ∧ Disjoint P Q ∧
      P.card = (if 0 < (dartIdx T d.fst ⟨d, rfl⟩).1 then 1 else 0) ∧
      Q.card = (if (dartIdx T d.fst ⟨d, rfl⟩).1 + 1 < T.degree d.fst then 1 else 0) := by
  classical
  let x : V := d.fst
  let k : ℕ := (dartIdx T x ⟨d, rfl⟩).1
  let P : Finset T.Dart :=
    if h0 : 0 < k then {((dartIdx T x).symm ⟨k - 1, by omega⟩).1} else ∅
  let Q : Finset T.Dart :=
    if hm : k + 1 < T.degree x then {((dartIdx T x).symm ⟨k + 1, hm⟩).1} else ∅
  have hmem_P : ∀ d' : T.Dart, d' ∈ P ↔
      0 < k ∧ ∃ h : d'.fst = x, (dartIdx T x ⟨d', h⟩).1 + 1 = k := by
    intro d'
    by_cases h0 : 0 < k
    · simp only [P, h0, ↓reduceDIte, Finset.mem_singleton, true_and]
      constructor
      · rintro rfl
        refine ⟨((dartIdx T x).symm ⟨k - 1, by omega⟩).2, ?_⟩
        simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
        omega
      · rintro ⟨h, hidx⟩
        have heq : dartIdx T x ⟨d', h⟩ = ⟨k - 1, by omega⟩ :=
          Fin.ext (by simp only; omega)
        have h' := congrArg (fun z ↦ ((dartIdx T x).symm z).1) heq
        simpa using h'
    · simp [P, h0]
  have hmem_Q : ∀ d' : T.Dart, d' ∈ Q ↔
      k + 1 < T.degree x ∧ ∃ h : d'.fst = x, k + 1 = (dartIdx T x ⟨d', h⟩).1 := by
    intro d'
    by_cases hm : k + 1 < T.degree x
    · simp only [Q, hm, ↓reduceDIte, Finset.mem_singleton, true_and]
      constructor
      · rintro rfl
        refine ⟨((dartIdx T x).symm ⟨k + 1, hm⟩).2, ?_⟩
        simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
      · rintro ⟨h, hidx⟩
        have heq : dartIdx T x ⟨d', h⟩ = ⟨k + 1, hm⟩ := Fin.ext hidx.symm
        have h' := congrArg (fun z ↦ ((dartIdx T x).symm z).1) heq
        simpa using h'
    · simp [Q, hm]
  have hnf_eq : (calT T).neighborFinset d = insert d.symm (P ∪ Q) := by
    ext d'
    rw [mem_neighborFinset, calT_adj_iff]
    simp only [Finset.mem_insert, Finset.mem_union, hmem_P, hmem_Q]
    constructor
    · rintro (rfl | ⟨hfst, h1 | h2⟩)
      · exact Or.inl rfl
      · right; right
        have h' : d'.fst = x := hfst.symm
        have hval : (dartIdx T d'.fst ⟨d', rfl⟩).1 = (dartIdx T x ⟨d', h'⟩).1 :=
          dartIdx_val_eq h' d' rfl h'
        have hk : k + 1 = (dartIdx T x ⟨d', h'⟩).1 := by
          simpa [k, x, hval] using h1
        have hlt : (dartIdx T x ⟨d', h'⟩).1 < T.degree x := (dartIdx T x ⟨d', h'⟩).2
        exact ⟨by omega, h', hk⟩
      · right; left
        have h' : d'.fst = x := hfst.symm
        have hval : (dartIdx T d'.fst ⟨d', rfl⟩).1 = (dartIdx T x ⟨d', h'⟩).1 :=
          dartIdx_val_eq h' d' rfl h'
        have hk : (dartIdx T x ⟨d', h'⟩).1 + 1 = k := by
          simpa [k, x, hval] using h2
        exact ⟨by omega, h', hk⟩
    · rintro (rfl | ⟨_, h', hk⟩ | ⟨_, h', hk⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨h'.symm, Or.inr ?_⟩
        have hval : (dartIdx T x ⟨d', h'⟩).1 = (dartIdx T d'.fst ⟨d', rfl⟩).1 :=
          dartIdx_val_eq h'.symm d' h' rfl
        simpa [k, x, hval] using hk
      · refine Or.inr ⟨h'.symm, Or.inl ?_⟩
        have hval : (dartIdx T x ⟨d', h'⟩).1 = (dartIdx T d'.fst ⟨d', rfl⟩).1 :=
          dartIdx_val_eq h'.symm d' h' rfl
        simpa [k, x, hval] using hk
  have hnot : d.symm ∉ P ∪ Q := by
    rw [Finset.mem_union, hmem_P, hmem_Q]
    rintro (⟨_, hfst, _⟩ | ⟨_, hfst, _⟩)
    · exact d.snd_ne_fst hfst
    · exact d.snd_ne_fst hfst
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro d' hdP hdQ
    obtain ⟨_, h1, hk1⟩ := (hmem_P d').mp hdP
    obtain ⟨_, h2, hk2⟩ := (hmem_Q d').mp hdQ
    have : (dartIdx T x ⟨d', h1⟩).1 = (dartIdx T x ⟨d', h2⟩).1 := by
      rw [dartIdx_val_eq rfl d' h1 h2]
    omega
  have hcardP : P.card = if 0 < k then 1 else 0 := by
    by_cases h0 : 0 < k <;> simp [P, h0]
  have hcardQ : Q.card = if k + 1 < T.degree x then 1 else 0 := by
    by_cases hm : k + 1 < T.degree x <;> simp [Q, hm]
  exact ⟨P, Q, hnf_eq, hnot, hdisj, hcardP, hcardQ⟩

/-- Every node of `calT T` has finite neighbor set. -/
theorem calT_neighborSet_finite (T : SimpleGraph V) [T.LocallyFinite] (d : T.Dart) :
    ((calT T).neighborSet d).Finite := by
  classical
  let x : V := d.fst
  let k : ℕ := (dartIdx T x ⟨d, rfl⟩).1
  let P : Set T.Dart :=
    if h0 : 0 < k then {((dartIdx T x).symm ⟨k - 1, by omega⟩).1} else ∅
  let Q : Set T.Dart :=
    if hm : k + 1 < T.degree x then {((dartIdx T x).symm ⟨k + 1, hm⟩).1} else ∅
  have hP : P.Finite := by
    by_cases h0 : 0 < k <;> simp [P, h0]
  have hQ : Q.Finite := by
    by_cases hm : k + 1 < T.degree x <;> simp [Q, hm]
  refine ((Set.finite_singleton d.symm).union (hP.union hQ)).subset ?_
  intro d' hd'
  rw [mem_neighborSet, calT_adj_iff] at hd'
  rcases hd' with rfl | ⟨hfst, h1 | h2⟩
  · exact Set.mem_union_left _ rfl
  · right; right
    have h' : d'.fst = x := hfst.symm
    have hval : (dartIdx T d'.fst ⟨d', rfl⟩).1 = (dartIdx T x ⟨d', h'⟩).1 :=
      dartIdx_val_eq h' d' rfl h'
    have hk : k + 1 = (dartIdx T x ⟨d', h'⟩).1 := by simpa [k, x, hval] using h1
    have hlt : (dartIdx T x ⟨d', h'⟩).1 < T.degree x := (dartIdx T x ⟨d', h'⟩).2
    have hm : k + 1 < T.degree x := by omega
    simp only [Q, hm, ↓reduceDIte, Set.mem_singleton_iff]
    have heq : dartIdx T x ⟨d', h'⟩ = ⟨k + 1, hm⟩ := Fin.ext hk.symm
    simpa using congrArg (fun z ↦ ((dartIdx T x).symm z).1) heq
  · right; left
    have h' : d'.fst = x := hfst.symm
    have hval : (dartIdx T d'.fst ⟨d', rfl⟩).1 = (dartIdx T x ⟨d', h'⟩).1 :=
      dartIdx_val_eq h' d' rfl h'
    have hk : (dartIdx T x ⟨d', h'⟩).1 + 1 = k := by simpa [k, x, hval] using h2
    have h0 : 0 < k := by omega
    simp only [P, h0, ↓reduceDIte, Set.mem_singleton_iff]
    have heq : dartIdx T x ⟨d', h'⟩ = ⟨k - 1, by omega⟩ := Fin.ext (by simp only; omega)
    simpa using congrArg (fun z ↦ ((dartIdx T x).symm z).1) heq

/-- Every node in `calT T` has finite neighborhood, so `calT T` is locally finite. -/
noncomputable instance instLocallyFiniteCalT (T : SimpleGraph V) [T.LocallyFinite] :
    (calT T).LocallyFinite := fun d ↦ (calT_neighborSet_finite T d).fintype

/-- Exact degree of a dart `d` in `calT T`. -/
theorem calT_degree_eq {T : SimpleGraph V} [T.LocallyFinite] (d : T.Dart)
    [Fintype ((calT T).neighborSet d)] :
    (calT T).degree d =
      1 + (if 0 < (dartIdx T d.fst ⟨d, rfl⟩).1 then 1 else 0) +
        (if (dartIdx T d.fst ⟨d, rfl⟩).1 + 1 < T.degree d.fst then 1 else 0) := by
  classical
  obtain ⟨P, Q, hnf, hnot, hdisj, hcardP, hcardQ⟩ := calT_neighborFinset_eq_of_fintype d
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_insert_of_notMem hnot,
    Finset.card_union_of_disjoint hdisj, hcardP, hcardQ]
  omega

/-- Every node of `calT T` has degree at most `3`. -/
theorem calT_degree_le_three {T : SimpleGraph V} [T.LocallyFinite] (d : T.Dart)
    [Fintype ((calT T).neighborSet d)] : (calT T).degree d ≤ 3 := by
  rw [calT_degree_eq d]
  split_ifs <;> omega

/-- `Nat.card` neighbor-set bound corresponding to `calT_degree_le_three`. -/
theorem calT_natCard_neighborSet_le_three {T : SimpleGraph V} [T.LocallyFinite]
    (d : T.Dart) : Nat.card ((calT T).neighborSet d) ≤ 3 := by
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  exact calT_degree_le_three d

private lemma sum_degrees_calT_eq_twice_natCard_edgeSet [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] [T.LocallyFinite] :
    ∑ d : T.Dart, (calT T).degree d = 2 * Nat.card (calT T).edgeSet := by
  classical
  have h := (calT T).sum_degrees_eq_twice_card_edges
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card] at h
  refine Eq.trans (Finset.sum_congr rfl fun d _ ↦ ?_) h
  congr 1
  exact Subsingleton.elim _ _

/-- Number of edges of `calT T` for a finite nontrivial tree `T` is `2 * |V| - 3`. -/
theorem calT_edgeFinset_card [Fintype V] [Nontrivial V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) [Fintype (calT T).edgeSet] :
    (calT T).edgeFinset.card = 2 * Fintype.card V - 3 := by
  classical
  have hcard_eq : (calT T).edgeFinset.card = Nat.card (calT T).edgeSet := by
    rw [edgeFinset_card, Nat.card_eq_fintype_card]
  have htwice : ∑ d : T.Dart, (calT T).degree d = 2 * Nat.card (calT T).edgeSet :=
    sum_degrees_calT_eq_twice_natCard_edgeSet
  have aux_heq : ∀ (x y : V) (h : y = x) (a : Fin (T.degree y)) (i : Fin (T.degree x)),
      a.1 = i.1 → a ≍ i := by
    rintro x _ rfl a i ha
    exact heq_of_eq (Fin.ext ha)
  let eFiber : T.Dart ≃ Σ x : V, Fin (T.degree x) :=
    { toFun := fun d ↦ ⟨d.fst, dartIdx T d.fst ⟨d, rfl⟩⟩
      invFun := fun p ↦ ((dartIdx T p.1).symm p.2).1
      left_inv := fun d ↦ by simp
      right_inv := fun ⟨x, i⟩ ↦ by
        have hfst : ((dartIdx T x).symm i).1.fst = x := ((dartIdx T x).symm i).2
        refine Sigma.ext hfst (aux_heq x _ hfst _ i ?_)
        have hval := dartIdx_val_eq hfst ((dartIdx T x).symm i).1 rfl hfst
        have h0 : (dartIdx T x ⟨((dartIdx T x).symm i).1, hfst⟩).1 = i.1 := by simp
        exact hval.trans h0 }
  have hsum_deg : ∑ d : T.Dart, (calT T).degree d =
      ∑ x : V, ∑ i : Fin (T.degree x),
        (1 + (if 0 < i.1 then 1 else 0) + (if i.1 + 1 < T.degree x then 1 else 0)) := by
    rw [Fintype.sum_equiv eFiber _ (fun p ↦ (calT T).degree (eFiber.symm p))
      (fun d ↦ congrArg (fun z : T.Dart ↦ (calT T).degree z)
        (eFiber.symm_apply_apply d).symm)]
    dsimp only [eFiber]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Equiv.coe_fn_symm_mk]
    rw [calT_degree_eq]
    have hfst : ((dartIdx T x).symm i).1.fst = x := ((dartIdx T x).symm i).2
    have hval := dartIdx_val_eq hfst ((dartIdx T x).symm i).1 rfl hfst
    have h0 : (dartIdx T x ⟨((dartIdx T x).symm i).1, hfst⟩).1 = i.1 := by simp
    have hidx : (dartIdx T ((dartIdx T x).symm i).1.fst
        ⟨((dartIdx T x).symm i).1, rfl⟩).1 = i.1 := hval.trans h0
    rw [hidx, hfst]
  have hinner : ∀ x : V,
      (∑ i : Fin (T.degree x),
        (1 + (if 0 < i.1 then 1 else 0) + (if i.1 + 1 < T.degree x then 1 else 0))) + 2 =
        3 * T.degree x := by
    intro x
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (isTree_degree_pos hT x).ne'
    rw [hm]
    have hs1 : ∑ i : Fin (m + 1), (1 : ℕ) = m + 1 := by simp
    have hs2 : ∑ i : Fin (m + 1), (if 0 < i.1 then (1 : ℕ) else 0) = m := by
      rw [Fin.sum_univ_succ]
      simp
    have hs3 : ∑ i : Fin (m + 1), (if i.1 + 1 < m + 1 then (1 : ℕ) else 0) = m := by
      rw [Fin.sum_univ_castSucc]
      simp
    simp only [Finset.sum_add_distrib, hs1, hs2, hs3]
    omega
  have htot : (∑ d : T.Dart, (calT T).degree d) + 2 * Fintype.card V =
      3 * ∑ x : V, T.degree x := by
    rw [hsum_deg]
    calc
      (∑ x : V, ∑ i : Fin (T.degree x),
          (1 + (if 0 < i.1 then 1 else 0) + (if i.1 + 1 < T.degree x then 1 else 0))) +
          2 * Fintype.card V
        = ∑ x : V, ((∑ i : Fin (T.degree x),
            (1 + (if 0 < i.1 then 1 else 0) + (if i.1 + 1 < T.degree x then 1 else 0))) + 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ = ∑ x : V, 3 * T.degree x := Finset.sum_congr rfl fun x _ ↦ hinner x
      _ = 3 * ∑ x : V, T.degree x := by rw [← Finset.mul_sum]
  have h2le : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hdegV : ∑ x : V, T.degree x = 2 * Fintype.card V - 2 := by
    convert sum_degrees_tree_eq hT
  omega

end CountsAndDegree

section WalkLiftingAndTreehood

variable {V : Type*}

private noncomputable def fiberWalkAdd (T : SimpleGraph V) [T.LocallyFinite] (x : V) :
    ∀ (k i : ℕ) (hik : i + k < T.degree x),
      (calT T).Walk ((dartIdx T x).symm ⟨i, by omega⟩).1
        ((dartIdx T x).symm ⟨i + k, hik⟩).1
  | 0, _, _ => .nil
  | k + 1, i, hik =>
    let d₁ := ((dartIdx T x).symm ⟨i, by omega⟩).1
    let d₂ := ((dartIdx T x).symm ⟨i + 1, by omega⟩).1
    have h₁ : d₁.fst = x := ((dartIdx T x).symm ⟨i, by omega⟩).2
    have h₂ : d₂.fst = x := ((dartIdx T x).symm ⟨i + 1, by omega⟩).2
    have hadj : (calT T).Adj d₁ d₂ := by
      rw [calT_adj_same_fst_iff h₁ h₂]
      left
      simp [d₁, d₂]
    Walk.cons hadj ((fiberWalkAdd T x k (i + 1) (by omega)).copy rfl
      (by congr 2; ext; simp; omega))

private lemma fiberWalkAdd_fst_and_range (T : SimpleGraph V) [T.LocallyFinite] (x : V) :
    ∀ (k i : ℕ) (hik : i + k < T.degree x) {t : T.Dart},
      t ∈ (fiberWalkAdd T x k i hik).support →
        ∃ ht : t.fst = x, i ≤ (dartIdx T x ⟨t, ht⟩).1 ∧ (dartIdx T x ⟨t, ht⟩).1 ≤ i + k
  | 0, i, hik, t, ht => by
    simp only [fiberWalkAdd, Walk.support_nil, List.mem_singleton] at ht
    subst ht
    refine ⟨((dartIdx T x).symm ⟨i, hik⟩).2, ?_⟩
    simp
  | k + 1, i, hik, t, ht => by
    simp only [fiberWalkAdd, Walk.support_cons, List.mem_cons] at ht
    rcases ht with rfl | ht'
    · refine ⟨((dartIdx T x).symm ⟨i, by omega⟩).2, ?_⟩
      simp
    · rw [Walk.support_copy] at ht'
      obtain ⟨htx, hlo, hhi⟩ := fiberWalkAdd_fst_and_range T x k (i + 1) (by omega) ht'
      exact ⟨htx, by omega, by omega⟩

private lemma fiberWalkAdd_isPath (T : SimpleGraph V) [T.LocallyFinite] (x : V) :
    ∀ (k i : ℕ) (hik : i + k < T.degree x), (fiberWalkAdd T x k i hik).IsPath
  | 0, i, hik => Walk.IsPath.nil
  | k + 1, i, hik => by
    simp only [fiberWalkAdd]
    rw [Walk.cons_isPath_iff]
    refine ⟨(Walk.isPath_copy _ _ _).mpr (fiberWalkAdd_isPath T x k (i + 1) (by omega)), ?_⟩
    intro hmem
    rw [Walk.support_copy] at hmem
    obtain ⟨htx, hlo, _⟩ := fiberWalkAdd_fst_and_range T x k (i + 1) (by omega) hmem
    have h0 : (dartIdx T x ⟨((dartIdx T x).symm ⟨i, by omega⟩).1, htx⟩).1 = i := by
      simp
    omega

private noncomputable def fiberWalk {T : SimpleGraph V} [T.LocallyFinite] {x : V}
    {d₁ d₂ : T.Dart} (h₁ : d₁.fst = x) (h₂ : d₂.fst = x) : (calT T).Walk d₁ d₂ :=
  let i₁ := (dartIdx T x ⟨d₁, h₁⟩).1
  let i₂ := (dartIdx T x ⟨d₂, h₂⟩).1
  if hle : i₁ ≤ i₂ then
    (fiberWalkAdd T x (i₂ - i₁) i₁ (by
      have hi₂ : i₂ < T.degree x := (dartIdx T x ⟨d₂, h₂⟩).2
      dsimp only [i₁, i₂] at hle ⊢
      omega)).copy
      (by
        have hfin : (⟨i₁, by have hi₁ : i₁ < T.degree x := (dartIdx T x ⟨d₁, h₁⟩).2; omega⟩ :
            Fin (T.degree x)) = dartIdx T x ⟨d₁, h₁⟩ := Fin.ext rfl
        simp [hfin])
      (by
        have hfin : (⟨i₁ + (i₂ - i₁), by
            have hi₂ : i₂ < T.degree x := (dartIdx T x ⟨d₂, h₂⟩).2
            dsimp only [i₁, i₂] at hle ⊢
            omega⟩ :
            Fin (T.degree x)) = dartIdx T x ⟨d₂, h₂⟩ := Fin.ext (Nat.add_sub_of_le hle)
        simp [hfin])
  else
    ((fiberWalkAdd T x (i₁ - i₂) i₂ (by
      have hi₁ : i₁ < T.degree x := (dartIdx T x ⟨d₁, h₁⟩).2
      dsimp only [i₁, i₂] at hle ⊢
      omega)).reverse).copy
      (by
        have hle' : i₂ ≤ i₁ := Nat.le_of_not_le hle
        have hfin : (⟨i₂ + (i₁ - i₂), by
            have hi₁ : i₁ < T.degree x := (dartIdx T x ⟨d₁, h₁⟩).2
            dsimp only [i₁, i₂] at hle ⊢
            omega⟩ :
            Fin (T.degree x)) = dartIdx T x ⟨d₁, h₁⟩ := Fin.ext (Nat.add_sub_of_le hle')
        simp [hfin])
      (by
        have hfin : (⟨i₂, by have hi₂ : i₂ < T.degree x := (dartIdx T x ⟨d₂, h₂⟩).2; omega⟩ :
            Fin (T.degree x)) = dartIdx T x ⟨d₂, h₂⟩ := Fin.ext rfl
        simp [hfin])

private lemma fiberWalk_fst {T : SimpleGraph V} [T.LocallyFinite] {x : V}
    {d₁ d₂ : T.Dart} (h₁ : d₁.fst = x) (h₂ : d₂.fst = x) {t : T.Dart}
    (ht : t ∈ (fiberWalk h₁ h₂).support) : t.fst = x := by
  dsimp only [fiberWalk] at ht
  split_ifs at ht with hle
  · rw [Walk.support_copy] at ht
    exact (fiberWalkAdd_fst_and_range T x _ _ _ ht).1
  · rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at ht
    exact (fiberWalkAdd_fst_and_range T x _ _ _ ht).1

private lemma fiberWalk_isPath {T : SimpleGraph V} [T.LocallyFinite] {x : V}
    {d₁ d₂ : T.Dart} (h₁ : d₁.fst = x) (h₂ : d₂.fst = x) :
    (fiberWalk h₁ h₂).IsPath := by
  dsimp only [fiberWalk]
  split_ifs with hle
  · exact (Walk.isPath_copy _ _ _).mpr (fiberWalkAdd_isPath T x _ _ _)
  · exact (Walk.isPath_copy _ _ _).mpr (fiberWalkAdd_isPath T x _ _ _).reverse

/-- Each fiber `Q_x = {d : T.Dart | d.fst = x}` induces a preconnected subgraph of `calT T`. -/
theorem calT_induce_fiber_preconnected (T : SimpleGraph V) [T.LocallyFinite] (x : V) :
    ((calT T).induce {d : T.Dart | d.fst = x}).Preconnected := by
  rintro ⟨d₁, h₁⟩ ⟨d₂, h₂⟩
  exact ⟨(fiberWalk h₁ h₂).induce {d : T.Dart | d.fst = x} fun t ht ↦ fiberWalk_fst h₁ h₂ ht⟩

/-- In a nontrivial locally finite tree, each fiber `Q_x` induces a connected subgraph of
`calT T`. -/
theorem calT_induce_fiber_connected [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree)
    [T.LocallyFinite] (x : V) :
    ((calT T).induce {d : T.Dart | d.fst = x}).Connected :=
  (connected_iff _).mpr
    ⟨calT_induce_fiber_preconnected T x, ⟨⟨repDart hT x, repDart_fst hT x⟩⟩⟩

private noncomputable def liftWalk {T : SimpleGraph V} [T.LocallyFinite] :
    ∀ {a b : V} (_ : T.Walk a b) {da db : T.Dart} (_ : da.fst = a) (_ : db.fst = b),
      (calT T).Walk da db
  | _, _, .nil, _da, _db, ha, hb => fiberWalk ha hb
  | a, _, .cons (v := c) hadj q, _da, _db, ha, hb =>
    let eDart : T.Dart := ⟨(a, c), hadj⟩
    have he₁ : eDart.fst = a := rfl
    have hcross : (calT T).Adj eDart eDart.symm := calT_adj_symm_self T eDart
    (fiberWalk ha he₁).append (Walk.cons hcross (liftWalk q (da := eDart.symm) rfl hb))

private lemma liftWalk_fst_mem_support {T : SimpleGraph V} [T.LocallyFinite] :
    ∀ {a b : V} (p : T.Walk a b) {da db : T.Dart} (ha : da.fst = a) (hb : db.fst = b)
      {t : T.Dart}, t ∈ (liftWalk p ha hb).support → t.fst ∈ p.support
  | _, _, .nil, _da, _db, ha, hb, t, ht => by
    simp only [liftWalk] at ht
    simp [fiberWalk_fst ha hb ht]
  | a, _, .cons (v := c) hadj q, _da, _db, ha, hb, t, ht => by
    let eDart : T.Dart := ⟨(a, c), hadj⟩
    change t ∈ ((fiberWalk ha (rfl : eDart.fst = a)).append
      (Walk.cons (calT_adj_symm_self T eDart)
        (liftWalk q (da := eDart.symm) rfl hb))).support at ht
    simp only [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at ht
    simp only [Walk.support_cons, List.mem_cons]
    rcases ht with ht1 | rfl | ht2
    · exact Or.inl (fiberWalk_fst ha rfl ht1)
    · exact Or.inl rfl
    · exact Or.inr (liftWalk_fst_mem_support q (da := eDart.symm) rfl hb ht2)

private lemma exists_dart_fst_eq_mem_liftWalk {T : SimpleGraph V} [T.LocallyFinite] :
    ∀ {a b : V} (p : T.Walk a b) {da db : T.Dart} (ha : da.fst = a) (hb : db.fst = b)
      {x : V}, x ∈ p.support → ∃ t : T.Dart, t.fst = x ∧ t ∈ (liftWalk p ha hb).support
  | _, _, .nil, da, _db, ha, hb, x, hx => by
    simp only [Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨da, ha, Walk.start_mem_support _⟩
  | a, _, .cons (v := c) hadj q, da, _db, ha, hb, x, hx => by
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxq
    · exact ⟨da, ha, Walk.start_mem_support _⟩
    · let eDart : T.Dart := ⟨(a, c), hadj⟩
      obtain ⟨t, htf, hts⟩ := exists_dart_fst_eq_mem_liftWalk q (da := eDart.symm) rfl hb hxq
      refine ⟨t, htf, ?_⟩
      change t ∈ ((fiberWalk ha (rfl : eDart.fst = a)).append
        (Walk.cons (calT_adj_symm_self T eDart)
          (liftWalk q (da := eDart.symm) rfl hb))).support
      simp only [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons]
      exact Or.inr (Or.inr hts)

private lemma isPath_tail_cons {W : Type*} {G : SimpleGraph W} {u v w : W} {h : G.Adj u v}
    {p : G.Walk v w} : (Walk.cons h p).tail.IsPath ↔ p.IsPath := by
  simp [Walk.tail_cons]

private lemma liftWalk_isPath {T : SimpleGraph V} [T.LocallyFinite] :
    ∀ {a b : V} {p : T.Walk a b} (_ : p.IsPath) {da db : T.Dart} (ha : da.fst = a)
      (hb : db.fst = b), (liftWalk p ha hb).IsPath
  | _, _, .nil, _, _da, _db, ha, hb => fiberWalk_isPath ha hb
  | a, _, .cons (v := c) hadj q, hp, _da, _db, ha, hb => by
    rw [Walk.cons_isPath_iff] at hp
    let eDart : T.Dart := ⟨(a, c), hadj⟩
    change ((fiberWalk ha (rfl : eDart.fst = a)).append
      (Walk.cons (calT_adj_symm_self T eDart) (liftWalk q (da := eDart.symm) rfl hb))).IsPath
    rw [Walk.isPath_append, isPath_tail_cons, Walk.support_cons, List.tail_cons]
    refine ⟨fiberWalk_isPath ha rfl, liftWalk_isPath hp.1 (da := eDart.symm) rfl hb, ?_⟩
    rw [List.disjoint_left]
    intro t ht1 ht2
    have htf1 : t.fst = a := fiberWalk_fst ha rfl ht1
    have htf2 : t.fst ∈ q.support := liftWalk_fst_mem_support q (da := eDart.symm) rfl hb ht2
    exact hp.2 (htf1 ▸ htf2)

private lemma dart_mem_liftWalk_of_edge_mem {T : SimpleGraph V} [T.LocallyFinite] :
    ∀ {a b : V} (p : T.Walk a b) {da db : T.Dart} (ha : da.fst = a) (hb : db.fst = b)
      {d : T.Dart}, d.edge ∈ p.edges →
        s(d, d.symm) ∈ (liftWalk p ha hb).edges ∧ d ∈ (liftWalk p ha hb).support
  | _, _, .nil, _, _, _, _, d, hd => by simp at hd
  | a, _, .cons (v := c) hadj q, _da, _db, ha, hb, d, hd => by
    simp only [Walk.edges_cons, List.mem_cons] at hd
    let eDart : T.Dart := ⟨(a, c), hadj⟩
    rcases hd with hdeq | hdq
    · have hcase : d = eDart ∨ d = eDart.symm :=
        (dart_edge_eq_iff d eDart).mp hdeq
      have hedge : s(d, d.symm) = s(eDart, eDart.symm) := by
        rcases hcase with rfl | rfl
        · rfl
        · simp [Sym2.eq_swap]
      refine ⟨?_, ?_⟩
      · change s(d, d.symm) ∈ ((fiberWalk ha (rfl : eDart.fst = a)).append
          (Walk.cons (calT_adj_symm_self T eDart)
            (liftWalk q (da := eDart.symm) rfl hb))).edges
        simp only [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons]
        exact Or.inr (Or.inl hedge)
      · change d ∈ ((fiberWalk ha (rfl : eDart.fst = a)).append
          (Walk.cons (calT_adj_symm_self T eDart)
            (liftWalk q (da := eDart.symm) rfl hb))).support
        simp only [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons]
        rcases hcase with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Walk.start_mem_support _))
    · obtain ⟨hedge, hsupp⟩ := dart_mem_liftWalk_of_edge_mem q (da := eDart.symm) rfl hb hdq
      refine ⟨?_, ?_⟩
      · change s(d, d.symm) ∈ ((fiberWalk ha (rfl : eDart.fst = a)).append
          (Walk.cons (calT_adj_symm_self T eDart)
            (liftWalk q (da := eDart.symm) rfl hb))).edges
        simp only [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons]
        exact Or.inr (Or.inr hedge)
      · change d ∈ ((fiberWalk ha (rfl : eDart.fst = a)).append
          (Walk.cons (calT_adj_symm_self T eDart)
            (liftWalk q (da := eDart.symm) rfl hb))).support
        simp only [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons]
        exact Or.inr (Or.inr hsupp)

private lemma mem_edges_of_symm_mem_liftWalk_edges {T : SimpleGraph V} [T.LocallyFinite] :
    ∀ {a b : V} (p : T.Walk a b) {da db : T.Dart} (ha : da.fst = a) (hb : db.fst = b)
      {d : T.Dart}, s(d, d.symm) ∈ (liftWalk p ha hb).edges → d.edge ∈ p.edges
  | a, _, .nil, _da, _db, ha, hb, d, hd => by
    exfalso
    simp only [liftWalk] at hd
    have hmem1 : d ∈ (fiberWalk ha hb).support :=
      Walk.fst_mem_support_of_mem_edges _ hd
    have hmem2 : d.symm ∈ (fiberWalk ha hb).support :=
      Walk.snd_mem_support_of_mem_edges _ hd
    have hf1 : d.fst = a := fiberWalk_fst ha hb hmem1
    have hf2 : d.symm.fst = a := fiberWalk_fst ha hb hmem2
    exact d.snd_ne_fst (hf2.trans hf1.symm)
  | a, _, .cons (v := c) hadj q, _da, _db, ha, hb, d, hd => by
    let eDart : T.Dart := ⟨(a, c), hadj⟩
    change s(d, d.symm) ∈ ((fiberWalk ha (rfl : eDart.fst = a)).append
      (Walk.cons (calT_adj_symm_self T eDart)
        (liftWalk q (da := eDart.symm) rfl hb))).edges at hd
    simp only [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons] at hd
    simp only [Walk.edges_cons, List.mem_cons]
    rcases hd with hd_fib | hd_cross | hd_q
    · exfalso
      have hmem1 : d ∈ (fiberWalk ha (rfl : eDart.fst = a)).support :=
        Walk.fst_mem_support_of_mem_edges _ hd_fib
      have hmem2 : d.symm ∈ (fiberWalk ha (rfl : eDart.fst = a)).support :=
        Walk.snd_mem_support_of_mem_edges _ hd_fib
      have hf1 : d.fst = a := fiberWalk_fst ha rfl hmem1
      have hf2 : d.symm.fst = a := fiberWalk_fst ha rfl hmem2
      exact d.snd_ne_fst (hf2.trans hf1.symm)
    · left
      have hcase : d = eDart ∨ d = eDart.symm := by
        rcases Sym2.eq_iff.mp hd_cross with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl h1
        · exact Or.inr h1
      rcases hcase with rfl | rfl <;> simp [eDart]
    · exact Or.inr (mem_edges_of_symm_mem_liftWalk_edges q (da := eDart.symm) rfl hb hd_q)

/-- The indexing graph `calT T` is connected for any nontrivial locally finite tree `T`. -/
theorem calT_connected [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite] :
    (calT T).Connected := by
  obtain ⟨v₀⟩ := hT.connected.nonempty
  refine (connected_iff _).mpr ⟨fun d₁ d₂ ↦ ?_, ⟨repDart hT v₀⟩⟩
  exact ⟨liftWalk (hT.uniquePath d₁.fst d₂.fst) rfl rfl⟩

/-- The indexing graph `calT T` is a tree for any finite nontrivial tree `T`. -/
theorem calT_isTree [Finite V] [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree)
    [T.LocallyFinite] : (calT T).IsTree := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine isTree_iff_connected_and_card.mpr ⟨calT_connected hT, ?_⟩
  have h1 : Nat.card (calT T).edgeSet = 2 * Fintype.card V - 3 := by
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
    exact calT_edgeFinset_card hT
  have h2 : Nat.card T.Dart = 2 * Fintype.card V - 2 := by
    rw [Nat.card_eq_fintype_card]
    exact card_dart_eq hT
  have h2le : 2 ≤ Fintype.card V := Fintype.one_lt_card
  omega

/-- Every dart `t` on the unique `calT`-path between `repDart hT a` and `repDart hT b` has tail
`t.fst` on `hT.uniquePath a b`. -/
theorem fst_mem_uniquePath_of_mem_uniquePath [Finite V] [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) [T.LocallyFinite] {a b : V} {t : T.Dart}
    (ht : t ∈ ((calT_isTree hT).uniquePath (repDart hT a) (repDart hT b)).support) :
    t.fst ∈ (hT.uniquePath a b).support := by
  have hlift : (calT_isTree hT).uniquePath (repDart hT a) (repDart hT b) =
      liftWalk (hT.uniquePath a b) (repDart_fst hT a) (repDart_fst hT b) :=
    ((calT_isTree hT).uniquePath_eq_of_isPath
      (liftWalk_isPath (hT.uniquePath_isPath a b) (repDart_fst hT a) (repDart_fst hT b))).symm
  rw [hlift] at ht
  exact liftWalk_fst_mem_support (hT.uniquePath a b) (repDart_fst hT a) (repDart_fst hT b) ht

/-- Path-lifting support correspondence: the unique path between `repDart hT a` and `repDart hT b`
in `calT T` meets `Q_x` iff `x` lies on the unique path between `a` and `b` in `T`. -/
theorem exists_dart_fst_eq_mem_uniquePath_iff [Finite V] [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) [T.LocallyFinite] (a b x : V) :
    (∃ t : T.Dart, t.fst = x ∧
      t ∈ ((calT_isTree hT).uniquePath (repDart hT a) (repDart hT b)).support) ↔
      x ∈ (hT.uniquePath a b).support := by
  have hlift : (calT_isTree hT).uniquePath (repDart hT a) (repDart hT b) =
      liftWalk (hT.uniquePath a b) (repDart_fst hT a) (repDart_fst hT b) :=
    ((calT_isTree hT).uniquePath_eq_of_isPath
      (liftWalk_isPath (hT.uniquePath_isPath a b) (repDart_fst hT a) (repDart_fst hT b))).symm
  rw [hlift]
  constructor
  · rintro ⟨t, rfl, ht⟩
    exact liftWalk_fst_mem_support (hT.uniquePath a b) (repDart_fst hT a) (repDart_fst hT b) ht
  · intro hx
    exact exists_dart_fst_eq_mem_liftWalk (hT.uniquePath a b)
      (repDart_fst hT a) (repDart_fst hT b) hx

/-- If a tree edge `d.edge` lies on `hT.uniquePath a b`, then `d` lies on
`(calT_isTree hT).uniquePath (repDart hT a) (repDart hT b)` and `s(d, d.symm)` is an edge of that
path. -/
theorem dart_mem_uniquePath_of_edge_mem [Finite V] [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) [T.LocallyFinite] {a b : V} {d : T.Dart}
    (hd : d.edge ∈ (hT.uniquePath a b).edges) :
    d ∈ ((calT_isTree hT).uniquePath (repDart hT a) (repDart hT b)).support ∧
      s(d, d.symm) ∈ ((calT_isTree hT).uniquePath (repDart hT a) (repDart hT b)).edges := by
  have hlift : (calT_isTree hT).uniquePath (repDart hT a) (repDart hT b) =
      liftWalk (hT.uniquePath a b) (repDart_fst hT a) (repDart_fst hT b) :=
    ((calT_isTree hT).uniquePath_eq_of_isPath
      (liftWalk_isPath (hT.uniquePath_isPath a b) (repDart_fst hT a) (repDart_fst hT b))).symm
  rw [hlift]
  exact (dart_mem_liftWalk_of_edge_mem (hT.uniquePath a b)
    (repDart_fst hT a) (repDart_fst hT b) hd).symm

/-- Exact edge correspondence for cross edges along lifted unique paths. -/
theorem symm_edge_mem_uniquePath_iff [Finite V] [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) [T.LocallyFinite] {a b : V} {d : T.Dart} :
    s(d, d.symm) ∈ ((calT_isTree hT).uniquePath (repDart hT a) (repDart hT b)).edges ↔
      d.edge ∈ (hT.uniquePath a b).edges := by
  have hlift : (calT_isTree hT).uniquePath (repDart hT a) (repDart hT b) =
      liftWalk (hT.uniquePath a b) (repDart_fst hT a) (repDart_fst hT b) :=
    ((calT_isTree hT).uniquePath_eq_of_isPath
      (liftWalk_isPath (hT.uniquePath_isPath a b) (repDart_fst hT a) (repDart_fst hT b))).symm
  rw [hlift]
  exact ⟨mem_edges_of_symm_mem_liftWalk_edges (hT.uniquePath a b)
      (repDart_fst hT a) (repDart_fst hT b),
    fun hd ↦ (dart_mem_liftWalk_of_edge_mem (hT.uniquePath a b)
      (repDart_fst hT a) (repDart_fst hT b) hd).1⟩

/-- If `x` and `y` lie in the same connected component of `T - t.fst`, then `repDart hT x` and
`repDart hT y` lie in the same connected component of `calT T - t`. -/
theorem reachable_induce_compl_repDart_of_reachable [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) [T.LocallyFinite] {t : T.Dart} {x y : V}
    (hx : x ∈ ({t.fst}ᶜ : Set V)) (hy : y ∈ ({t.fst}ᶜ : Set V))
    (hreach : (T.induce ({t.fst}ᶜ : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    ((calT T).induce ({t}ᶜ : Set T.Dart)).Reachable
      ⟨repDart hT x, repDart_ne_of_fst_ne hT hx⟩
      ⟨repDart hT y, repDart_ne_of_fst_ne hT hy⟩ := by
  obtain ⟨p⟩ := hreach
  let ι : T.induce ({t.fst}ᶜ : Set V) →g T := { toFun := Subtype.val, map_rel' := fun h ↦ h }
  let q : T.Walk x y := p.map ι
  have hq_mem : ∀ z ∈ q.support, z ≠ t.fst := by
    intro z hz
    rw [Walk.support_map] at hz
    rcases List.mem_map.mp hz with ⟨w, _, rfl⟩
    exact w.2
  let w : (calT T).Walk (repDart hT x) (repDart hT y) :=
    liftWalk q (repDart_fst hT x) (repDart_fst hT y)
  have hw_mem : ∀ d ∈ w.support, d ∈ ({t}ᶜ : Set T.Dart) := by
    intro d hd hdt
    subst hdt
    exact hq_mem _ (liftWalk_fst_mem_support q (repDart_fst hT x) (repDart_fst hT y) hd) rfl
  exact ⟨w.induce ({t}ᶜ : Set T.Dart) hw_mem⟩

/-- If `t` lies on the unique `calT`-path between `repDart hT a` and `repDart hT b` (with
`a, b ≠ t.fst`), then `repDart hT a` and `repDart hT b` are separated in `calT T - t`. -/
theorem not_reachable_induce_compl_of_mem_uniquePath [Finite V] [Nontrivial V]
    {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite] {t : T.Dart} {a b : V}
    (ha : a ∈ ({t.fst}ᶜ : Set V)) (hb : b ∈ ({t.fst}ᶜ : Set V))
    (ht : t ∈ ((calT_isTree hT).uniquePath (repDart hT a) (repDart hT b)).support) :
    ¬((calT T).induce ({t}ᶜ : Set T.Dart)).Reachable
      ⟨repDart hT a, repDart_ne_of_fst_ne hT ha⟩
      ⟨repDart hT b, repDart_ne_of_fst_ne hT hb⟩ := by
  classical
  rintro ⟨p⟩
  let ι : (calT T).induce ({t}ᶜ : Set T.Dart) →g calT T :=
    { toFun := Subtype.val, map_rel' := fun h ↦ h }
  have hp_path : (p.toPath.val.map ι).IsPath := p.toPath.property.map Subtype.coe_injective
  have heq : p.toPath.val.map ι = (calT_isTree hT).uniquePath (repDart hT a) (repDart hT b) :=
    (calT_isTree hT).uniquePath_eq_of_isPath hp_path
  rw [← heq, Walk.support_map] at ht
  rcases List.mem_map.mp ht with ⟨z, _, hzt⟩
  exact z.2 hzt

end WalkLiftingAndTreehood

end Papers.arxiv_2610_04660

end
