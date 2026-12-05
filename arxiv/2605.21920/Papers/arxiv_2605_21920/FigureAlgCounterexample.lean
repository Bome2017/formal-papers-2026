module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyi Zhang, Yixin Cao, "Minimum Sum Set
   Cover: Structures and Algorithm", arXiv:2605.21920, https://arxiv.org/abs/2605.21920.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21920.Sunflower

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Section 5b: Counterexample to `Figure alg:main`

This module formalizes the branching algorithm described in `Figure alg:main` (`main.tex:885-920`)
of Zhongyi Zhang and Yixin Cao, *"Minimum Sum Set Cover: Structures and Algorithm"*
(`arXiv:2605.21920`), and proves that Step 3 (removing all isolated vertices of `H - S`) causes
`Figure alg:main` to reject a valid 3-uniform YES-instance.

## Main definitions

- `Papers.«arxiv-2605.21920».nonIsolatedVertices`: vertices incident to at least one edge of `H`.
- `Papers.«arxiv-2605.21920».IsValidSunflowerOracle`: validity predicate for a Step-2.2 sunflower
  oracle returning the core of a `(k - |S| + 1)`-petal sunflower of `H - S`.
- `Papers.«arxiv-2605.21920».FigureAlgMainStep`,
  `Papers.«arxiv-2605.21920».FigureAlgMainAccepts`: exact nondeterministic specification of
  Steps 1–6 of `Figure alg:main` (`main.tex:885-920`).
- `Papers.«arxiv-2605.21920».CexVertex`, `Papers.«arxiv-2605.21920».cexHypergraph`,
  `Papers.«arxiv-2605.21920».cexOracle`: 3-uniform counterexample hypergraph (`508` edges,
  `k = 3`, `w = 550`) and valid Step-2.2 oracle.

## Main results

- `Papers.«arxiv-2605.21920».figure_alg_main_counterexample`: `(cexHypergraph, k = 3, w = 550)`
  is a YES-instance (`cost = 520 ≤ 550` via `⟨v0, v1, v2⟩`), yet `Figure alg:main` rejects it
  because Step 3 removes vertex `v0`, which is isolated in `H - {v1, v2}`.
-/

public section

namespace Papers.arxiv_2605_21920

open scoped Hypergraph

/-- Non-isolated vertices of a hypergraph `H` (`main.tex:904`: removing all isolated vertices of
`H - S` leaves precisely the vertices belonging to at least one hyperedge of `H - S`). -/
def nonIsolatedVertices {V : Type*} (H : Hypergraph V) : Set V :=
  { v ∈ V(H) | ∃ e ∈ E(H), v ∈ e }

/-- Soundness predicate for a Step-2.2 sunflower oracle (`main.tex:898, 930`): whenever
`S ⊆ V(H)`, `S.ncard < k`, and `(deleteVertices H S).size > r * r! * (k - S.ncard)^r`,
`oracle S k` returns a finite core `K` witnessed by a `(k - S.ncard + 1)`-petal sunflower of
hyperedges in `deleteVertices H S`. -/
def IsValidSunflowerOracle {V : Type*} [DecidableEq V] (H : Hypergraph V) (r : ℕ)
    (oracle : Set V → ℕ → Finset V) : Prop :=
  ∀ (S : Set V) (k : ℕ), S ⊆ V(H) → S.ncard < k →
    r * r.factorial * (k - S.ncard) ^ r < (deleteVertices H S).size →
    ∃ P : Finset (Finset V),
      (∀ e ∈ P, (e : Set V) ∈ E(deleteVertices H S)) ∧
      P.card = k - S.ncard + 1 ∧
      Cslib.IsSunflower P (oracle S k)

/-- Exact nondeterministic execution of Steps 2–6 of `Figure alg:main` (`main.tex:885-920`) from
current set `S` with fuel `fuel` (where `fuel = k + 1` suffices since `|S|` strictly increases at
each Step-2.4 branch). -/
def FigureAlgMainStep {V : Type*} [DecidableEq V] (H : Hypergraph V) (hV : V(H).Finite)
    (r k w : ℕ) (oracle : Set V → ℕ → Finset V) : ℕ → Set V → Prop
  | 0, _ => False
  | fuel + 1, S =>
    if r * r.factorial * (k - S.ncard) ^ r < (deleteVertices H S).size ∧ S.ncard ≤ k then
      if S.ncard = k then False
      else
        let K := oracle S k
        if K = ∅ then False
        else ∃ v ∈ K, FigureAlgMainStep H hV r k w oracle fuel (insert v S)
    else
      ∃ (T : Set V) (π : ↥(S ∪ T) ≃ Fin (S ∪ T).ncard),
        T ⊆ nonIsolatedVertices (deleteVertices H S) ∧
        T.ncard ≤ k - S.ncard ∧
        H.IsVertexCover (S ∪ T) ∧
        subsetOrderingCost H hV (S ∪ T) π ≤ w

/-- Acceptance predicate of `Figure alg:main` (`main.tex:885-920`) starting from `S = ∅`
(Step 1). -/
def FigureAlgMainAccepts {V : Type*} [DecidableEq V] (H : Hypergraph V) (hV : V(H).Finite)
    (r k w : ℕ) (oracle : Set V → ℕ → Finset V) : Prop :=
  FigureAlgMainStep H hV r k w oracle (k + 1) ∅

/-- Vertex type for the 3-uniform counterexample hypergraph refuting `Figure alg:main`. -/
inductive CexVertex : Type
  | v0
  | v1
  | v2
  | a (i : Fin 150)
  | b (j : Fin 350)
  | p (t : Fin 4)
  | q (t : Fin 4)
  | c (t : Fin 4)
  | d (t : Fin 4)
  deriving DecidableEq

/-- Explicit equivalence witnessing finiteness of `CexVertex`. -/
def cexVertexEquiv :
    CexVertex ≃ Fin 3 ⊕ Fin 150 ⊕ Fin 350 ⊕ Fin 4 ⊕ Fin 4 ⊕ Fin 4 ⊕ Fin 4 where
  toFun
    | .v0 => Sum.inl 0
    | .v1 => Sum.inl 1
    | .v2 => Sum.inl 2
    | .a i => Sum.inr (Sum.inl i)
    | .b j => Sum.inr (Sum.inr (Sum.inl j))
    | .p t => Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))
    | .q t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))
    | .c t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))))
    | .d t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))))
  invFun
    | Sum.inl ⟨0, _⟩ => .v0
    | Sum.inl ⟨1, _⟩ => .v1
    | Sum.inl ⟨2, _⟩ => .v2
    | Sum.inr (Sum.inl i) => .a i
    | Sum.inr (Sum.inr (Sum.inl j)) => .b j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) => .p t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))) => .q t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))) => .c t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t))))) => .d t
  left_inv := by
    intro v; cases v <;> rfl
  right_inv := by
    rintro (⟨n, hn⟩ | i | j | t | t | t | t)
    · match n, hn with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

instance instFintypeCexVertex : Fintype CexVertex :=
  Fintype.ofEquiv _ cexVertexEquiv.symm

/-- Edge family `E_A`: 150 edges `{v0, v1, a i}`. -/
def cexEdgeA (i : Fin 150) : Finset CexVertex := {.v0, .v1, .a i}

/-- Edge family `E_B`: 350 edges `{v0, v2, b j}`. -/
def cexEdgeB (j : Fin 350) : Finset CexVertex := {.v0, .v2, .b j}

/-- Edge family `E_1`: 4 sunflower petals `{v1, p t, q t}` with core `{v1}`. -/
def cexEdge1 (t : Fin 4) : Finset CexVertex := {.v1, .p t, .q t}

/-- Edge family `E_2`: 4 sunflower petals `{v2, c t, d t}` with core `{v2}`. -/
def cexEdge2 (t : Fin 4) : Finset CexVertex := {.v2, .c t, .d t}

/-- The 3-uniform counterexample hypergraph (`508` edges) refuting `Figure alg:main`. -/
def cexHypergraph : Hypergraph CexVertex where
  vertexSet := Set.univ
  edgeSet :=
    Set.range (fun i : Fin 150 => (cexEdgeA i : Set CexVertex)) ∪
    Set.range (fun j : Fin 350 => (cexEdgeB j : Set CexVertex)) ∪
    Set.range (fun t : Fin 4 => (cexEdge1 t : Set CexVertex)) ∪
    Set.range (fun t : Fin 4 => (cexEdge2 t : Set CexVertex))
  subset_vertexSet_of_mem_edgeSet' := fun _ _ _ _ => trivial

/-- Finiteness of the vertex set of `cexHypergraph`. -/
theorem cexHypergraph_finite : V(cexHypergraph).Finite := Set.finite_univ

private lemma cexEdgeA_injective : Function.Injective cexEdgeA := by
  intro i₁ i₂ h
  have hmem : CexVertex.a i₁ ∈ cexEdgeA i₂ := by
    rw [← h]; simp [cexEdgeA]
  simp only [cexEdgeA, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or] at hmem
  exact CexVertex.a.inj hmem

private lemma cexEdgeB_injective : Function.Injective cexEdgeB := by
  intro j₁ j₂ h
  have hmem : CexVertex.b j₁ ∈ cexEdgeB j₂ := by
    rw [← h]; simp [cexEdgeB]
  simp only [cexEdgeB, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or] at hmem
  exact CexVertex.b.inj hmem

private lemma cexEdge1_injective : Function.Injective cexEdge1 := by
  intro t₁ t₂ h
  have hmem : CexVertex.p t₁ ∈ cexEdge1 t₂ := by
    rw [← h]; simp [cexEdge1]
  simp only [cexEdge1, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
    or_false] at hmem
  exact CexVertex.p.inj hmem

private lemma cexEdge2_injective : Function.Injective cexEdge2 := by
  intro t₁ t₂ h
  have hmem : CexVertex.c t₁ ∈ cexEdge2 t₂ := by
    rw [← h]; simp [cexEdge2]
  simp only [cexEdge2, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
    or_false] at hmem
  exact CexVertex.c.inj hmem

private lemma cexEdge_mem_iff (e : Set CexVertex) :
    e ∈ E(cexHypergraph) ↔
      (∃ i : Fin 150, e = (cexEdgeA i : Set CexVertex)) ∨
      (∃ j : Fin 350, e = (cexEdgeB j : Set CexVertex)) ∨
      (∃ t : Fin 4, e = (cexEdge1 t : Set CexVertex)) ∨
      (∃ t : Fin 4, e = (cexEdge2 t : Set CexVertex)) := by
  change e ∈ Set.range (fun i : Fin 150 => (cexEdgeA i : Set CexVertex)) ∪
    Set.range (fun j : Fin 350 => (cexEdgeB j : Set CexVertex)) ∪
    Set.range (fun t : Fin 4 => (cexEdge1 t : Set CexVertex)) ∪
    Set.range (fun t : Fin 4 => (cexEdge2 t : Set CexVertex)) ↔ _
  simp only [Set.mem_union, Set.mem_range]
  constructor
  · rintro (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl ⟨j, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨t, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨t, rfl⟩))
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
    · exact Or.inl (Or.inr ⟨t, rfl⟩)
    · exact Or.inr ⟨t, rfl⟩

private lemma cex_ranges_disjoint :
    Disjoint (Set.range (fun i : Fin 150 => (cexEdgeA i : Set CexVertex)))
      (Set.range (fun j : Fin 350 => (cexEdgeB j : Set CexVertex))) ∧
    Disjoint
      (Set.range (fun i : Fin 150 => (cexEdgeA i : Set CexVertex)) ∪
        Set.range (fun j : Fin 350 => (cexEdgeB j : Set CexVertex)))
      (Set.range (fun t : Fin 4 => (cexEdge1 t : Set CexVertex))) ∧
    Disjoint
      (Set.range (fun i : Fin 150 => (cexEdgeA i : Set CexVertex)) ∪
        Set.range (fun j : Fin 350 => (cexEdgeB j : Set CexVertex)) ∪
        Set.range (fun t : Fin 4 => (cexEdge1 t : Set CexVertex)))
      (Set.range (fun t : Fin 4 => (cexEdge2 t : Set CexVertex))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    dsimp only at hj
    have hmem : CexVertex.a i ∈ (cexEdgeB j : Set CexVertex) := by rw [hj]; simp [cexEdgeA]
    simp [cexEdgeB] at hmem
  · rw [Set.disjoint_left]
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩) ⟨t, ht⟩
    · dsimp only at ht
      have hmem : CexVertex.p t ∈ (cexEdgeA i : Set CexVertex) := by rw [← ht]; simp [cexEdge1]
      simp [cexEdgeA] at hmem
    · dsimp only at ht
      have hmem : CexVertex.p t ∈ (cexEdgeB j : Set CexVertex) := by rw [← ht]; simp [cexEdge1]
      simp [cexEdgeB] at hmem
  · rw [Set.disjoint_left]
    rintro _ ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨t', rfl⟩) ⟨t, ht⟩
    · dsimp only at ht
      have hmem : CexVertex.c t ∈ (cexEdgeA i : Set CexVertex) := by rw [← ht]; simp [cexEdge2]
      simp [cexEdgeA] at hmem
    · dsimp only at ht
      have hmem : CexVertex.c t ∈ (cexEdgeB j : Set CexVertex) := by rw [← ht]; simp [cexEdge2]
      simp [cexEdgeB] at hmem
    · dsimp only at ht
      have hmem : CexVertex.c t ∈ (cexEdge1 t' : Set CexVertex) := by rw [← ht]; simp [cexEdge2]
      simp [cexEdge1] at hmem

private lemma cexHypergraph_card_three : ∀ e ∈ E(cexHypergraph), e.ncard = 3 := by
  intro e he
  rcases (cexEdge_mem_iff e).mp he with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [Set.ncard_coe_finset]; simp [cexEdgeA]
  · rw [Set.ncard_coe_finset]; simp [cexEdgeB]
  · rw [Set.ncard_coe_finset]; simp [cexEdge1]
  · rw [Set.ncard_coe_finset]; simp [cexEdge2]

private lemma cexHypergraph_hasNonemptyEdges : cexHypergraph.HasNonemptyEdges := by
  intro e he
  have h3 := cexHypergraph_card_three e he
  exact Set.nonempty_of_ncard_ne_zero (by omega)

private lemma cexHypergraph_size : cexHypergraph.size = 508 := by
  obtain ⟨hd1, hd2, hd3⟩ := cex_ranges_disjoint
  have hinjA : Function.Injective (fun i : Fin 150 => (cexEdgeA i : Set CexVertex)) :=
    fun _ _ h => cexEdgeA_injective (Finset.coe_injective h)
  have hinjB : Function.Injective (fun j : Fin 350 => (cexEdgeB j : Set CexVertex)) :=
    fun _ _ h => cexEdgeB_injective (Finset.coe_injective h)
  have hinj1 : Function.Injective (fun t : Fin 4 => (cexEdge1 t : Set CexVertex)) :=
    fun _ _ h => cexEdge1_injective (Finset.coe_injective h)
  have hinj2 : Function.Injective (fun t : Fin 4 => (cexEdge2 t : Set CexVertex)) :=
    fun _ _ h => cexEdge2_injective (Finset.coe_injective h)
  rw [Hypergraph.size_def]
  change (Set.range (fun i : Fin 150 => (cexEdgeA i : Set CexVertex)) ∪
    Set.range (fun j : Fin 350 => (cexEdgeB j : Set CexVertex)) ∪
    Set.range (fun t : Fin 4 => (cexEdge1 t : Set CexVertex)) ∪
    Set.range (fun t : Fin 4 => (cexEdge2 t : Set CexVertex))).ncard = 508
  rw [Set.ncard_union_eq hd3 ((Set.finite_range _).union (Set.finite_range _) |>.union
      (Set.finite_range _)) (Set.finite_range _),
    Set.ncard_union_eq hd2 ((Set.finite_range _).union (Set.finite_range _)) (Set.finite_range _),
    Set.ncard_union_eq hd1 (Set.finite_range _) (Set.finite_range _),
    Set.ncard_range_of_injective hinjA, Set.ncard_range_of_injective hinjB,
    Set.ncard_range_of_injective hinj1, Set.ncard_range_of_injective hinj2,
    Nat.card_fin, Nat.card_fin, Nat.card_fin]

private lemma cexHypergraph_delete_v1_size :
    (deleteVertices cexHypergraph {.v1}).size = 354 := by
  rw [Hypergraph.size_def]
  have hE_eq : E(deleteVertices cexHypergraph {.v1}) =
      Set.range (fun j : Fin 350 => (cexEdgeB j : Set CexVertex)) ∪
      Set.range (fun t : Fin 4 => (cexEdge2 t : Set CexVertex)) := by
    ext e
    rw [mem_deleteVertices_edgeSet_iff, cexEdge_mem_iff, Set.disjoint_singleton_right]
    simp only [Set.mem_union, Set.mem_range]
    constructor
    · rintro ⟨⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩, hnot⟩
      · exfalso; apply hnot; simp [cexEdgeA]
      · exact Or.inl ⟨j, rfl⟩
      · exfalso; apply hnot; simp [cexEdge1]
      · exact Or.inr ⟨t, rfl⟩
    · rintro (⟨j, rfl⟩ | ⟨t, rfl⟩)
      · refine ⟨Or.inr (Or.inl ⟨j, rfl⟩), ?_⟩; simp [cexEdgeB]
      · refine ⟨Or.inr (Or.inr (Or.inr ⟨t, rfl⟩)), ?_⟩; simp [cexEdge2]
  have hdisj : Disjoint (Set.range (fun j : Fin 350 => (cexEdgeB j : Set CexVertex)))
      (Set.range (fun t : Fin 4 => (cexEdge2 t : Set CexVertex))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨j, rfl⟩ ⟨t, ht⟩
    dsimp only at ht
    have hmem : CexVertex.c t ∈ (cexEdgeB j : Set CexVertex) := by rw [← ht]; simp [cexEdge2]
    simp [cexEdgeB] at hmem
  have hinjB : Function.Injective (fun j : Fin 350 => (cexEdgeB j : Set CexVertex)) :=
    fun _ _ h => cexEdgeB_injective (Finset.coe_injective h)
  have hinj2 : Function.Injective (fun t : Fin 4 => (cexEdge2 t : Set CexVertex)) :=
    fun _ _ h => cexEdge2_injective (Finset.coe_injective h)
  rw [hE_eq, Set.ncard_union_eq hdisj (Set.finite_range _) (Set.finite_range _),
    Set.ncard_range_of_injective hinjB, Set.ncard_range_of_injective hinj2,
    Nat.card_fin, Nat.card_fin]

private lemma cexHypergraph_delete_v1_v2_empty :
    E(deleteVertices cexHypergraph {.v1, .v2}) = ∅ := by
  ext e
  simp only [mem_deleteVertices_edgeSet_iff, cexEdge_mem_iff, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro he hdisj
  rcases he with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact Set.disjoint_left.mp hdisj (by simp [cexEdgeA]) (Set.mem_insert _ _)
  · exact Set.disjoint_left.mp hdisj (by simp [cexEdgeB]) (Set.mem_insert_of_mem _ rfl)
  · exact Set.disjoint_left.mp hdisj (by simp [cexEdge1]) (Set.mem_insert _ _)
  · exact Set.disjoint_left.mp hdisj (by simp [cexEdge2]) (Set.mem_insert_of_mem _ rfl)

private def cexPetalFinset1 : Finset (Finset CexVertex) :=
  {cexEdge1 0, cexEdge1 1, cexEdge1 2, cexEdge1 3}

private def cexPetalFinset2 : Finset (Finset CexVertex) :=
  {cexEdge2 0, cexEdge2 1, cexEdge2 2}

private lemma cexPetalFinset1_card : cexPetalFinset1.card = 4 := by
  unfold cexPetalFinset1
  have h01 : cexEdge1 0 ≠ cexEdge1 1 := fun h => by have := cexEdge1_injective h; cases this
  have h02 : cexEdge1 0 ≠ cexEdge1 2 := fun h => by have := cexEdge1_injective h; cases this
  have h03 : cexEdge1 0 ≠ cexEdge1 3 := fun h => by have := cexEdge1_injective h; cases this
  have h12 : cexEdge1 1 ≠ cexEdge1 2 := fun h => by have := cexEdge1_injective h; cases this
  have h13 : cexEdge1 1 ≠ cexEdge1 3 := fun h => by have := cexEdge1_injective h; cases this
  have h23 : cexEdge1 2 ≠ cexEdge1 3 := fun h => by have := cexEdge1_injective h; cases this
  simp [h01, h02, h03, h12, h13, h23]

private lemma cexPetalFinset2_card : cexPetalFinset2.card = 3 := by
  unfold cexPetalFinset2
  have h01 : cexEdge2 0 ≠ cexEdge2 1 := fun h => by have := cexEdge2_injective h; cases this
  have h02 : cexEdge2 0 ≠ cexEdge2 2 := fun h => by have := cexEdge2_injective h; cases this
  have h12 : cexEdge2 1 ≠ cexEdge2 2 := fun h => by have := cexEdge2_injective h; cases this
  simp [h01, h02, h12]

private lemma cexEdge1_inter_eq {t₁ t₂ : Fin 4} (hne : t₁ ≠ t₂) :
    cexEdge1 t₁ ∩ cexEdge1 t₂ = {.v1} := by
  ext x
  simp only [Finset.mem_inter, cexEdge1, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, h2⟩
    · rfl
    · rcases h2 with h | h | h
      · cases h
      · exact absurd (CexVertex.p.inj h) hne
      · cases h
    · rcases h2 with h | h | h
      · cases h
      · cases h
      · exact absurd (CexVertex.q.inj h) hne
  · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩

private lemma cexEdge2_inter_eq {t₁ t₂ : Fin 4} (hne : t₁ ≠ t₂) :
    cexEdge2 t₁ ∩ cexEdge2 t₂ = {.v2} := by
  ext x
  simp only [Finset.mem_inter, cexEdge2, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, h2⟩
    · rfl
    · rcases h2 with h | h | h
      · cases h
      · exact absurd (CexVertex.c.inj h) hne
      · cases h
    · rcases h2 with h | h | h
      · cases h
      · cases h
      · exact absurd (CexVertex.d.inj h) hne
  · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩

private lemma cexPetalFinset1_isSunflower : Cslib.IsSunflower cexPetalFinset1 {.v1} := by
  have hmem : ∀ s ∈ cexPetalFinset1, ∃ t : Fin 4, s = cexEdge1 t := by
    intro s hs
    simp only [cexPetalFinset1, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  refine ⟨fun s hs => by obtain ⟨t, rfl⟩ := hmem s hs; simp [cexEdge1], ?_⟩
  intro s hs s' hs' hne
  obtain ⟨t, rfl⟩ := hmem s hs
  obtain ⟨t', rfl⟩ := hmem s' hs'
  exact cexEdge1_inter_eq (fun h => hne (by subst h; rfl))

private lemma cexPetalFinset2_isSunflower : Cslib.IsSunflower cexPetalFinset2 {.v2} := by
  have hmem : ∀ s ∈ cexPetalFinset2, ∃ t : Fin 4, s = cexEdge2 t := by
    intro s hs
    simp only [cexPetalFinset2, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  refine ⟨fun s hs => by obtain ⟨t, rfl⟩ := hmem s hs; simp [cexEdge2], ?_⟩
  intro s hs s' hs' hne
  obtain ⟨t, rfl⟩ := hmem s hs
  obtain ⟨t', rfl⟩ := hmem s' hs'
  exact cexEdge2_inter_eq (fun h => hne (by subst h; rfl))

private lemma cex_exists_sunflower (S : Set CexVertex) (k : ℕ) (_hS : S ⊆ V(cexHypergraph))
    (_hSk : S.ncard < k)
    (hbig : 3 * Nat.factorial 3 * (k - S.ncard) ^ 3 < (deleteVertices cexHypergraph S).size) :
    ∃ K : Finset CexVertex, ∃ P : Finset (Finset CexVertex),
      (∀ e ∈ P, (e : Set CexVertex) ∈ E(deleteVertices cexHypergraph S)) ∧
      P.card = k - S.ncard + 1 ∧
      Cslib.IsSunflower P K := by
  classical
  have hEfin := (deleteVertices cexHypergraph S).finite_edgeSet_of_finite_vertexSet
    (deleteVertices_finite_vertexSet cexHypergraph_finite S)
  let toFin : Set CexVertex → Finset CexVertex := fun e =>
    (Set.finite_univ.subset (Set.subset_univ e)).toFinset
  have htoFin_coe : ∀ e : Set CexVertex, (toFin e : Set CexVertex) = e := fun e =>
    Set.Finite.coe_toFinset _
  have htoFin_inj : Function.Injective toFin := fun e₁ e₂ h => by
    rw [← htoFin_coe e₁, ← htoFin_coe e₂, h]
  let F : Finset (Finset CexVertex) := hEfin.toFinset.image toFin
  have hF_card : F.card = (deleteVertices cexHypergraph S).size := by
    rw [Finset.card_image_of_injective _ htoFin_inj, Hypergraph.size_def,
      Set.ncard_eq_toFinset_card _ hEfin]
  have hcard : ∀ s ∈ F, s.card ≤ 3 := by
    intro s hs
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    have heE : e ∈ E(cexHypergraph) := (mem_deleteVertices_edgeSet_iff.mp
      ((Set.Finite.mem_toFinset _).mp he)).1
    have h3 := cexHypergraph_card_three e heE
    rw [← Set.ncard_coe_finset, htoFin_coe]
    omega
  have hsun := sunflower_lemma_paper_bound (r := 3) (k := k - S.ncard + 1)
    (by omega) (by omega) F hcard (by simpa [hF_card] using hbig)
  obtain ⟨P, hPF, hPcard, K, hPK⟩ := hsun
  refine ⟨K, P, ?_, hPcard, hPK⟩
  intro s hs
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (hPF hs)
  rw [htoFin_coe]
  exact (Set.Finite.mem_toFinset _).mp he

/-- Concrete sound Step-2.2 sunflower oracle for `cexHypergraph` (`r = 3`):
on `S = ∅` it returns core `{v1}` (witnessed by the 4-petal sunflower `E_1`);
on `S = {v1}` it returns core `{v2}` (witnessed by a 3-petal sunflower from `E_2`);
on all other `(S, k)` meeting the Sunflower Lemma threshold it delegates to
`cex_exists_sunflower`. -/
noncomputable def cexOracle (S : Set CexVertex) (k : ℕ) : Finset CexVertex := by
  classical
  exact
    if S = ∅ ∧ k = 3 then {.v1}
    else if S = {.v1} ∧ k = 3 then {.v2}
    else if h : S ⊆ V(cexHypergraph) ∧ S.ncard < k ∧
        3 * Nat.factorial 3 * (k - S.ncard) ^ 3 < (deleteVertices cexHypergraph S).size then
      Classical.choose (cex_exists_sunflower S k h.1 h.2.1 h.2.2)
    else ∅

private lemma cexOracle_valid : IsValidSunflowerOracle cexHypergraph 3 cexOracle := by
  intro S k hS hSk hbig
  by_cases h1 : S = ∅ ∧ k = 3
  · have hor : cexOracle S k = {.v1} := by
      unfold cexOracle
      simp only [h1, and_self, ↓reduceIte]
    rw [hor]
    rcases h1 with ⟨rfl, rfl⟩
    refine ⟨cexPetalFinset1, ?_, ?_, cexPetalFinset1_isSunflower⟩
    · intro s hs
      simp only [cexPetalFinset1, Finset.mem_insert, Finset.mem_singleton] at hs
      rw [mem_deleteVertices_edgeSet_iff, cexEdge_mem_iff]
      refine ⟨?_, Set.disjoint_right.mpr (by simp)⟩
      rcases hs with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨0, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨1, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨2, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨3, rfl⟩))
    · rw [cexPetalFinset1_card, Set.ncard_empty]
  · by_cases h2 : S = {.v1} ∧ k = 3
    · have hor : cexOracle S k = {.v2} := by
        unfold cexOracle
        rcases h2 with ⟨rfl, rfl⟩
        have hne_emp : ({CexVertex.v1} : Set CexVertex) ≠ ∅ := Set.singleton_ne_empty _
        simp only [hne_emp, false_and, and_self, ↓reduceIte]
      rw [hor]
      rcases h2 with ⟨rfl, rfl⟩
      refine ⟨cexPetalFinset2, ?_, ?_, cexPetalFinset2_isSunflower⟩
      · intro s hs
        simp only [cexPetalFinset2, Finset.mem_insert, Finset.mem_singleton] at hs
        rw [mem_deleteVertices_edgeSet_iff, cexEdge_mem_iff, Set.disjoint_singleton_right]
        rcases hs with rfl | rfl | rfl
        · exact ⟨Or.inr (Or.inr (Or.inr ⟨0, rfl⟩)), by simp [cexEdge2]⟩
        · exact ⟨Or.inr (Or.inr (Or.inr ⟨1, rfl⟩)), by simp [cexEdge2]⟩
        · exact ⟨Or.inr (Or.inr (Or.inr ⟨2, rfl⟩)), by simp [cexEdge2]⟩
      · rw [cexPetalFinset2_card, Set.ncard_singleton]
    · have hcond : S ⊆ V(cexHypergraph) ∧ S.ncard < k ∧
          3 * Nat.factorial 3 * (k - S.ncard) ^ 3 < (deleteVertices cexHypergraph S).size :=
        ⟨hS, hSk, hbig⟩
      have hor : cexOracle S k = Classical.choose (cex_exists_sunflower S k hS hSk hbig) := by
        unfold cexOracle
        simp only [h1, h2, hcond, and_self, ↓reduceIte, ↓reduceDIte]
      rw [hor]
      exact Classical.choose_spec (cex_exists_sunflower S k hS hSk hbig)

private lemma cexHypergraph_sum_edges (f : Set CexVertex → ℕ) :
    ∑ e ∈ (cexHypergraph.finite_edgeSet_of_finite_vertexSet cexHypergraph_finite).toFinset, f e =
      (∑ i : Fin 150, f (cexEdgeA i : Set CexVertex)) +
      (∑ j : Fin 350, f (cexEdgeB j : Set CexVertex)) +
      (∑ t : Fin 4, f (cexEdge1 t : Set CexVertex)) +
      (∑ t : Fin 4, f (cexEdge2 t : Set CexVertex)) := by
  classical
  let sA : Finset (Set CexVertex) :=
    Finset.univ.image (fun i : Fin 150 => (cexEdgeA i : Set CexVertex))
  let sB : Finset (Set CexVertex) :=
    Finset.univ.image (fun j : Fin 350 => (cexEdgeB j : Set CexVertex))
  let s1 : Finset (Set CexVertex) :=
    Finset.univ.image (fun t : Fin 4 => (cexEdge1 t : Set CexVertex))
  let s2 : Finset (Set CexVertex) :=
    Finset.univ.image (fun t : Fin 4 => (cexEdge2 t : Set CexVertex))
  have htoFin : (cexHypergraph.finite_edgeSet_of_finite_vertexSet cexHypergraph_finite).toFinset =
      sA ∪ sB ∪ s1 ∪ s2 := by
    ext e
    rw [Set.Finite.mem_toFinset, cexEdge_mem_iff]
    simp only [Finset.mem_union, sA, sB, s1, s2, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
      · exact Or.inl (Or.inr ⟨t, rfl⟩)
      · exact Or.inr ⟨t, rfl⟩
    · rintro (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩)
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr (Or.inl ⟨j, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨t, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨t, rfl⟩))
  obtain ⟨hd1, hd2, hd3⟩ := cex_ranges_disjoint
  have hd1' : Disjoint sA sB := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [sA, sB, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    exact Set.disjoint_left.mp hd1 h1 h2
  have hd2' : Disjoint (sA ∪ sB) s1 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [Finset.mem_union, sA, sB, s1, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    exact Set.disjoint_left.mp hd2 h1 h2
  have hd3' : Disjoint (sA ∪ sB ∪ s1) s2 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [Finset.mem_union, sA, sB, s1, s2, Finset.mem_image, Finset.mem_univ,
      true_and] at h1 h2
    exact Set.disjoint_left.mp hd3 h1 h2
  rw [htoFin, Finset.sum_union hd3', Finset.sum_union hd2', Finset.sum_union hd1',
    Finset.sum_image (fun _ _ _ _ h => cexEdgeA_injective (Finset.coe_injective h)),
    Finset.sum_image (fun _ _ _ _ h => cexEdgeB_injective (Finset.coe_injective h)),
    Finset.sum_image (fun _ _ _ _ h => cexEdge1_injective (Finset.coe_injective h)),
    Finset.sum_image (fun _ _ _ _ h => cexEdge2_injective (Finset.coe_injective h))]

private lemma cexHypergraph_feasible : IsFeasibleMSSC cexHypergraph 3 550 := by
  rw [isFeasibleMSSC_iff_exists_setCover_ordering cexHypergraph_finite
    cexHypergraph_hasNonemptyEdges]
  let S : Set CexVertex := {.v0, .v1, .v2}
  have hS_card : S.ncard = 3 := by
    have hfin : S = (({.v0, .v1, .v2} : Finset CexVertex) : Set CexVertex) := by
      ext x; simp [S]
    rw [hfin, Set.ncard_coe_finset]
    simp
  let π : ↥S ≃ Fin S.ncard :=
    { toFun := fun v =>
        if v.1 = .v0 then ⟨0, by omega⟩
        else if v.1 = .v1 then ⟨1, by omega⟩
        else ⟨2, by omega⟩
      invFun := fun i =>
        if i.1 = 0 then ⟨.v0, Set.mem_insert _ _⟩
        else if i.1 = 1 then ⟨.v1, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
        else ⟨.v2, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)⟩
      left_inv := fun v => by
        rcases v with ⟨v, hv⟩
        rcases hv with rfl | rfl | rfl <;> rfl
      right_inv := fun ⟨n, hn⟩ => by
        have hn3 : n < 3 := by omega
        match n, hn3 with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl }
  have hS_cov : cexHypergraph.IsVertexCover S := by
    intro e he
    rcases (cexEdge_mem_iff e).mp he with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨.v0, by simp [cexEdgeA], Set.mem_insert _ _⟩
    · exact ⟨.v0, by simp [cexEdgeB], Set.mem_insert _ _⟩
    · exact ⟨.v1, by simp [cexEdge1], Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
    · exact ⟨.v2, by simp [cexEdge2], Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)⟩
  refine ⟨S, Set.subset_univ _, π, hS_cov, by omega, ?_⟩
  rw [subsetOrderingCost_eq_sum, cexHypergraph_sum_edges]
  have hposA : ∀ i : Fin 150, subsetOrderingEdgePos S π (cexEdgeA i : Set CexVertex) ≤ 1 := by
    intro i
    exact subsetOrderingEdgePos_le_of_mem (S := S) (π := π)
      (v := ⟨CexVertex.v0, Set.mem_insert _ _⟩) (by simp [cexEdgeA])
  have hposB : ∀ j : Fin 350, subsetOrderingEdgePos S π (cexEdgeB j : Set CexVertex) ≤ 1 := by
    intro j
    exact subsetOrderingEdgePos_le_of_mem (S := S) (π := π)
      (v := ⟨CexVertex.v0, Set.mem_insert _ _⟩) (by simp [cexEdgeB])
  have hpos1 : ∀ t : Fin 4, subsetOrderingEdgePos S π (cexEdge1 t : Set CexVertex) ≤ 2 := by
    intro t
    exact subsetOrderingEdgePos_le_of_mem (S := S) (π := π)
      (v := ⟨CexVertex.v1, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩) (by simp [cexEdge1])
  have hpos2 : ∀ t : Fin 4, subsetOrderingEdgePos S π (cexEdge2 t : Set CexVertex) ≤ 3 := by
    intro t
    exact subsetOrderingEdgePos_le_of_mem (S := S) (π := π)
      (v := ⟨CexVertex.v2, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)⟩)
      (by simp [cexEdge2])
  have sA : ∑ i : Fin 150, subsetOrderingEdgePos S π (cexEdgeA i : Set CexVertex) ≤ 150 := by
    calc ∑ i : Fin 150, subsetOrderingEdgePos S π (cexEdgeA i : Set CexVertex)
        ≤ ∑ _i : Fin 150, 1 := Finset.sum_le_sum fun i _ => hposA i
      _ = 150 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl
  have sB : ∑ j : Fin 350, subsetOrderingEdgePos S π (cexEdgeB j : Set CexVertex) ≤ 350 := by
    calc ∑ j : Fin 350, subsetOrderingEdgePos S π (cexEdgeB j : Set CexVertex)
        ≤ ∑ _j : Fin 350, 1 := Finset.sum_le_sum fun j _ => hposB j
      _ = 350 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl
  have s1 : ∑ t : Fin 4, subsetOrderingEdgePos S π (cexEdge1 t : Set CexVertex) ≤ 8 := by
    calc ∑ t : Fin 4, subsetOrderingEdgePos S π (cexEdge1 t : Set CexVertex)
        ≤ ∑ _t : Fin 4, 2 := Finset.sum_le_sum fun t _ => hpos1 t
      _ = 8 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl
  have s2 : ∑ t : Fin 4, subsetOrderingEdgePos S π (cexEdge2 t : Set CexVertex) ≤ 12 := by
    calc ∑ t : Fin 4, subsetOrderingEdgePos S π (cexEdge2 t : Set CexVertex)
        ≤ ∑ _t : Fin 4, 3 := Finset.sum_le_sum fun t _ => hpos2 t
      _ = 12 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl
  omega

/-- **Refutation of `Figure alg:main` (`main.tex:885-920`)**: `cexHypergraph` is a finite 3-uniform
hypergraph with nonempty edges such that `(cexHypergraph, k = 3, w = 550)` is a YES-instance
(`IsFeasibleMSSC cexHypergraph 3 550`), and `cexOracle` is a valid Step-2.2 sunflower oracle, yet
`Figure alg:main` rejects `(cexHypergraph, 3, 550)` because Step 3 deletes vertex `v0`, which is
isolated in `H - {v1, v2}`. -/
theorem figure_alg_main_counterexample :
    V(cexHypergraph).Finite ∧
    cexHypergraph.HasNonemptyEdges ∧
    (∀ e ∈ E(cexHypergraph), e.ncard = 3) ∧
    IsFeasibleMSSC cexHypergraph 3 550 ∧
    IsValidSunflowerOracle cexHypergraph 3 cexOracle ∧
    ¬ FigureAlgMainAccepts cexHypergraph cexHypergraph_finite 3 3 550 cexOracle := by
  refine ⟨cexHypergraph_finite, cexHypergraph_hasNonemptyEdges, cexHypergraph_card_three,
    cexHypergraph_feasible, cexOracle_valid, ?_⟩
  intro hacc
  unfold FigureAlgMainAccepts FigureAlgMainStep at hacc
  have hcond0 : 3 * Nat.factorial 3 * (3 - (∅ : Set CexVertex).ncard) ^ 3 <
      (deleteVertices cexHypergraph ∅).size ∧ (∅ : Set CexVertex).ncard ≤ 3 := by
    rw [deleteVertices_empty, cexHypergraph_size, Set.ncard_empty]
    decide
  have hne0 : (∅ : Set CexVertex).ncard ≠ 3 := by simp
  have hor0 : cexOracle ∅ 3 = {.v1} := by
    unfold cexOracle; simp only [and_self, ↓reduceIte]
  simp only [hcond0, and_self, ↓reduceIte, hne0, hor0, Finset.singleton_ne_empty,
    Finset.mem_singleton, exists_eq_left] at hacc
  have hins1 : insert CexVertex.v1 (∅ : Set CexVertex) = {.v1} := by ext x; simp
  rw [hins1] at hacc
  unfold FigureAlgMainStep at hacc
  have h1_card : ({CexVertex.v1} : Set CexVertex).ncard = 1 := Set.ncard_singleton _
  have hcond1 : 3 * Nat.factorial 3 * (3 - ({CexVertex.v1} : Set CexVertex).ncard) ^ 3 <
      (deleteVertices cexHypergraph {.v1}).size ∧ ({CexVertex.v1} : Set CexVertex).ncard ≤ 3 := by
    rw [cexHypergraph_delete_v1_size, h1_card]
    decide
  have hne1 : ({CexVertex.v1} : Set CexVertex).ncard ≠ 3 := by omega
  have hor1 : cexOracle {.v1} 3 = {.v2} := by
    unfold cexOracle
    have hne_emp : ({CexVertex.v1} : Set CexVertex) ≠ ∅ := Set.singleton_ne_empty _
    simp only [hne_emp, false_and, and_self, ↓reduceIte]
  simp only [hcond1, and_self, ↓reduceIte, hne1, hor1, Finset.singleton_ne_empty,
    Finset.mem_singleton, exists_eq_left] at hacc
  have hS2_eq : insert CexVertex.v2 ({CexVertex.v1} : Set CexVertex) = {.v1, .v2} := by
    ext x; simp [or_comm]
  rw [hS2_eq] at hacc
  unfold FigureAlgMainStep at hacc
  have hdel_sz : (deleteVertices cexHypergraph {.v1, .v2}).size = 0 := by
    rw [Hypergraph.size_def, cexHypergraph_delete_v1_v2_empty, Set.ncard_empty]
  have hnot2 : ¬ (3 * Nat.factorial 3 *
      (3 - ({CexVertex.v1, CexVertex.v2} : Set CexVertex).ncard) ^ 3 <
      (deleteVertices cexHypergraph {.v1, .v2}).size ∧
      ({CexVertex.v1, CexVertex.v2} : Set CexVertex).ncard ≤ 3) := by
    rw [hdel_sz]; omega
  simp only [hnot2, ↓reduceIte] at hacc
  obtain ⟨T, π, hT_sub, -, -, hcost⟩ := hacc
  have hT_empty : T = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨-, e, he, -⟩ := hT_sub hx
    rw [cexHypergraph_delete_v1_v2_empty] at he
    exact he
  subst hT_empty
  have hS2_card : (({CexVertex.v1, CexVertex.v2} : Set CexVertex) ∪ ∅).ncard = 2 := by
    rw [Set.union_empty]
    have hfin : ({CexVertex.v1, CexVertex.v2} : Set CexVertex) =
        (({.v1, .v2} : Finset CexVertex) : Set CexVertex) := by
      ext x; simp
    rw [hfin, Set.ncard_coe_finset]
    simp
  let S2 : Set CexVertex := ({CexVertex.v1, CexVertex.v2} : Set CexVertex) ∪ ∅
  have hv1S : CexVertex.v1 ∈ S2 := Or.inl (Set.mem_insert _ _)
  have hv2S : CexVertex.v2 ∈ S2 := Or.inl (Set.mem_insert_of_mem _ rfl)
  have hpos_v1_only : ∀ e : Set CexVertex, CexVertex.v1 ∈ e → CexVertex.v2 ∉ e →
      subsetOrderingEdgePos S2 π e = (π ⟨.v1, hv1S⟩).1 + 1 := by
    intro e h1 h2
    apply le_antisymm
    · exact subsetOrderingEdgePos_le_of_mem (S := S2) (π := π) (v := ⟨CexVertex.v1, hv1S⟩) h1
    · refine le_subsetOrderingEdgePos_of_forall ⟨⟨CexVertex.v1, hv1S⟩, h1⟩ ?_
      rintro ⟨v, hv⟩ hve
      rcases hv with (rfl | rfl) | hnil
      · exact le_rfl
      · exact absurd hve h2
      · cases hnil
  have hpos_v2_only : ∀ e : Set CexVertex, CexVertex.v2 ∈ e → CexVertex.v1 ∉ e →
      subsetOrderingEdgePos S2 π e = (π ⟨.v2, hv2S⟩).1 + 1 := by
    intro e h2 h1
    apply le_antisymm
    · exact subsetOrderingEdgePos_le_of_mem (S := S2) (π := π) (v := ⟨CexVertex.v2, hv2S⟩) h2
    · refine le_subsetOrderingEdgePos_of_forall ⟨⟨CexVertex.v2, hv2S⟩, h2⟩ ?_
      rintro ⟨v, hv⟩ hve
      rcases hv with (rfl | rfl) | hnil
      · exact absurd hve h1
      · exact le_rfl
      · cases hnil
  rw [subsetOrderingCost_eq_sum, cexHypergraph_sum_edges] at hcost
  have hsumA : ∑ i : Fin 150, subsetOrderingEdgePos S2 π (cexEdgeA i : Set CexVertex) =
      150 * ((π ⟨.v1, hv1S⟩).1 + 1) := by
    have h1 : ∀ i : Fin 150, subsetOrderingEdgePos S2 π (cexEdgeA i : Set CexVertex) =
        (π ⟨.v1, hv1S⟩).1 + 1 := fun i =>
      hpos_v1_only _ (by simp [cexEdgeA]) (by simp [cexEdgeA])
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hsumB : ∑ j : Fin 350, subsetOrderingEdgePos S2 π (cexEdgeB j : Set CexVertex) =
      350 * ((π ⟨.v2, hv2S⟩).1 + 1) := by
    have h1 : ∀ j : Fin 350, subsetOrderingEdgePos S2 π (cexEdgeB j : Set CexVertex) =
        (π ⟨.v2, hv2S⟩).1 + 1 := fun j =>
      hpos_v2_only _ (by simp [cexEdgeB]) (by simp [cexEdgeB])
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hsum1 : ∑ t : Fin 4, subsetOrderingEdgePos S2 π (cexEdge1 t : Set CexVertex) =
      4 * ((π ⟨.v1, hv1S⟩).1 + 1) := by
    have h1 : ∀ t : Fin 4, subsetOrderingEdgePos S2 π (cexEdge1 t : Set CexVertex) =
        (π ⟨.v1, hv1S⟩).1 + 1 := fun t =>
      hpos_v1_only _ (by simp [cexEdge1]) (by simp [cexEdge1])
    rw [Finset.sum_congr rfl (fun t _ => h1 t), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hsum2 : ∑ t : Fin 4, subsetOrderingEdgePos S2 π (cexEdge2 t : Set CexVertex) =
      4 * ((π ⟨.v2, hv2S⟩).1 + 1) := by
    have h1 : ∀ t : Fin 4, subsetOrderingEdgePos S2 π (cexEdge2 t : Set CexVertex) =
        (π ⟨.v2, hv2S⟩).1 + 1 := fun t =>
      hpos_v2_only _ (by simp [cexEdge2]) (by simp [cexEdge2])
    rw [Finset.sum_congr rfl (fun t _ => h1 t), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  change (∑ i : Fin 150, subsetOrderingEdgePos S2 π (cexEdgeA i : Set CexVertex)) +
      (∑ j : Fin 350, subsetOrderingEdgePos S2 π (cexEdgeB j : Set CexVertex)) +
      (∑ t : Fin 4, subsetOrderingEdgePos S2 π (cexEdge1 t : Set CexVertex)) +
      (∑ t : Fin 4, subsetOrderingEdgePos S2 π (cexEdge2 t : Set CexVertex)) ≤ 550 at hcost
  rw [hsumA, hsumB, hsum1, hsum2] at hcost
  have hne_val : (π ⟨.v1, hv1S⟩).1 ≠ (π ⟨.v2, hv2S⟩).1 := by
    intro heq
    have h1 : (⟨.v1, hv1S⟩ : ↥S2) = ⟨.v2, hv2S⟩ := π.injective (Fin.ext heq)
    have h2 : CexVertex.v1 = CexVertex.v2 := congrArg Subtype.val h1
    cases h2
  have hlt1 : (π ⟨.v1, hv1S⟩).1 < 2 := by have := (π ⟨.v1, hv1S⟩).2; omega
  have hlt2 : (π ⟨.v2, hv2S⟩).1 < 2 := by have := (π ⟨.v2, hv2S⟩).2; omega
  omega

end Papers.arxiv_2605_21920
