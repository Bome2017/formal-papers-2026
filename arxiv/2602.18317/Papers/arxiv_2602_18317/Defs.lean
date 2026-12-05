module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Édouard Bonnet, Jadwiga Czyżewska, Tomáš
   Masařík, Marcin Pilipczuk, Paweł Rzążewski, "QPTAS for MWIS and finding large sparse induced
   subgraphs in graphs with few independent long holes", arXiv:2602.18317,
   https://arxiv.org/abs/2602.18317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle

import Mathlib.Data.ENat.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Core Graph, BFS, Weight, and Timed-Computation Definitions (`arXiv:2602.18317`)

Defines the graph-theoretic carriers, induced minor models, $s C_t$ cycle unions, weighted
independent set notions, $\gamma$-heaviness, BFS layering, vertical paths, cones, strata, and
step-counted `Cslib.Algorithms.Lean.TimeM` primitives for
*QPTAS for MWIS and finding large sparse induced subgraphs in graphs with few independent long
holes* (`arXiv:2602.18317`).

## Main definitions

* `Papers.arxiv_2602_18317.IsInducedMinorModel`, `IsInducedMinor`, `IsInducedMinorFree`:
  induced minor models and induced-minor freeness.
* `Papers.arxiv_2602_18317.sFoldCycle`: the $s$-fold disjoint union $s C_t$.
* `Papers.arxiv_2602_18317.IsInducedCycleList`, `IsHoleList`, `IsShortestLongHole`:
  concrete induced-cycle and shortest long-hole predicates.
* `Papers.arxiv_2602_18317.vertexSetWeight`, `maxIndepWeight`, `IsGammaHeavy`:
  weighted independent sets and $\gamma$-heavy vertices.
* `Papers.arxiv_2602_18317.setEdist`, `bfsLayer`, `IsVerticalWalk`, `cone`, `coneFiber`,
  `strataUnion`: BFS-layering from a vertex subset, vertical paths, cones, and $D_{a,b}$ strata.
* `Papers.arxiv_2602_18317.IsQuasipolyBound`: quasipolynomial time upper bound predicate,
  together with explicit step-counted `TimeM ℕ` combinators and outcome types.
-/

public section

namespace Papers.arxiv_2602_18317

open SimpleGraph Cslib.Algorithms.Lean

/-! ### 1. Induced Minors, Disjoint Unions of Cycles, and Holes -/

section HolesAndMinors

variable {U V W : Type*}

/-- A family of branch sets `B : W → Set V` is an induced minor model of `H` in `G` if every
branch set is nonempty and induces a connected subgraph of `G`, distinct branch sets are disjoint,
and for distinct `u ≠ v`, `H.Adj u v` iff some edge of `G` connects `B u` to `B v`
(`main.tex:322-324`). -/
def IsInducedMinorModel (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) : Prop :=
  (∀ u, (B u).Nonempty) ∧ (∀ u, (G.induce (B u)).Connected) ∧
    Pairwise (fun u v ↦ Disjoint (B u) (B v)) ∧
    ∀ ⦃u v : W⦄, u ≠ v → (H.Adj u v ↔ ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y)

/-- Characterization of `IsInducedMinorModel`. -/
theorem isInducedMinorModel_iff {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V} :
    IsInducedMinorModel H G B ↔
      (∀ u, (B u).Nonempty) ∧ (∀ u, (G.induce (B u)).Connected) ∧
        Pairwise (fun u v ↦ Disjoint (B u) (B v)) ∧
        ∀ ⦃u v : W⦄, u ≠ v → (H.Adj u v ↔ ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y) :=
  Iff.rfl

/-- Every branch set in an induced minor model is nonempty. -/
theorem IsInducedMinorModel.nonempty {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsInducedMinorModel H G B) (u : W) : (B u).Nonempty := h.1 u

/-- Every branch set in an induced minor model induces a connected subgraph. -/
theorem IsInducedMinorModel.connected {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsInducedMinorModel H G B) (u : W) : (G.induce (B u)).Connected := h.2.1 u

/-- Distinct vertices have disjoint branch sets in an induced minor model. -/
theorem IsInducedMinorModel.disjoint {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsInducedMinorModel H G B) {u v : W} (hne : u ≠ v) : Disjoint (B u) (B v) :=
  h.2.2.1 hne

/-- Adjacency between distinct vertices of `H` matches crossing edges between branch sets. -/
theorem IsInducedMinorModel.adj_iff {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsInducedMinorModel H G B) {u v : W} (hne : u ≠ v) :
    H.Adj u v ↔ ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y :=
  h.2.2.2 hne

/-- Every induced minor model is a `SimpleGraph.IsMinorModel`. -/
theorem IsInducedMinorModel.isMinorModel {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsInducedMinorModel H G B) : SimpleGraph.IsMinorModel H G B :=
  (SimpleGraph.isMinorModel_iff H G B).mpr
    ⟨h.nonempty, h.connected, h.2.2.1, fun _ _ hadj ↦ (h.adj_iff hadj.ne).mp hadj⟩

/-- Composition of induced minor models. -/
theorem IsInducedMinorModel.comp {F : SimpleGraph U} {H : SimpleGraph W} {G : SimpleGraph V}
    {A : U → Set W} {B : W → Set V} (hA : IsInducedMinorModel F H A)
    (hB : IsInducedMinorModel H G B) :
    IsInducedMinorModel F G (fun u ↦ ⋃ w ∈ A u, B w) := by
  have hminor := hA.isMinorModel.comp hB.isMinorModel
  refine ⟨hminor.nonempty, hminor.connected, hminor.2.2.1, fun u v hne ↦ ⟨hminor.exists_adj, ?_⟩⟩
  rintro ⟨x, hx, y, hy, hxy⟩
  rcases Set.mem_iUnion₂.mp hx with ⟨w₁, hw₁, hxw₁⟩
  rcases Set.mem_iUnion₂.mp hy with ⟨w₂, hw₂, hyw₂⟩
  have hw_ne : w₁ ≠ w₂ := fun h ↦ Set.disjoint_left.mp (hA.disjoint hne) hw₁ (h ▸ hw₂)
  exact (hA.adj_iff hne).mpr ⟨w₁, hw₁, w₂, hw₂, (hB.adj_iff hw_ne).mpr ⟨x, hxw₁, y, hyw₂, hxy⟩⟩

/-- `H` is an induced minor of `G` if there exists an induced minor model of `H` in `G`. -/
def IsInducedMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, IsInducedMinorModel H G B

/-- Characterization of `IsInducedMinor`. -/
theorem isInducedMinor_iff {H : SimpleGraph W} {G : SimpleGraph V} :
    IsInducedMinor H G ↔ ∃ B : W → Set V, IsInducedMinorModel H G B :=
  Iff.rfl

/-- `G` is `H`-induced-minor-free if `H` is not an induced minor of `G`. -/
def IsInducedMinorFree (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ¬ IsInducedMinor H G

/-- Characterization of `IsInducedMinorFree`. -/
theorem isInducedMinorFree_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    IsInducedMinorFree G H ↔ ¬ IsInducedMinor H G :=
  Iff.rfl

/-- Every induced subgraph embedding gives an induced minor model via singletons. -/
theorem isInducedMinorModel_of_embedding {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G) :
    IsInducedMinorModel H G (fun u ↦ {f u}) := by
  refine ⟨fun u ↦ Set.singleton_nonempty (f u), fun u ↦ ?_,
    fun _ _ hne ↦ Set.disjoint_singleton.mpr (f.injective.ne hne),
    fun _ _ _ ↦ by simp [f.map_adj_iff]⟩
  rw [connected_iff]
  exact ⟨Preconnected.of_subsingleton, ⟨⟨f u, Set.mem_singleton (f u)⟩⟩⟩

/-- Every induced subgraph embedding exhibits an induced minor. -/
theorem isInducedMinor_of_embedding {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G) :
    IsInducedMinor H G :=
  ⟨fun u ↦ {f u}, isInducedMinorModel_of_embedding f⟩

/-- Transitivity of `IsInducedMinor`. -/
theorem IsInducedMinor.trans {F : SimpleGraph U} {H : SimpleGraph W} {G : SimpleGraph V}
    (hFH : IsInducedMinor F H) (hHG : IsInducedMinor H G) : IsInducedMinor F G :=
  let ⟨_, hA⟩ := hFH; let ⟨_, hB⟩ := hHG; ⟨_, hA.comp hB⟩

/-- Isomorphism invariance of `IsInducedMinor` in the left argument. -/
theorem isInducedMinor_congr_left {H₁ : SimpleGraph U} {H₂ : SimpleGraph W} {G : SimpleGraph V}
    (e : H₁ ≃g H₂) : IsInducedMinor H₁ G ↔ IsInducedMinor H₂ G :=
  ⟨(isInducedMinor_of_embedding e.symm.toEmbedding).trans,
    (isInducedMinor_of_embedding e.toEmbedding).trans⟩

/-- Isomorphism invariance of `IsInducedMinor` in the right argument. -/
theorem isInducedMinor_congr_right {H : SimpleGraph U} {G₁ : SimpleGraph W} {G₂ : SimpleGraph V}
    (e : G₁ ≃g G₂) : IsInducedMinor H G₁ ↔ IsInducedMinor H G₂ :=
  ⟨fun h ↦ h.trans (isInducedMinor_of_embedding e.toEmbedding),
    fun h ↦ h.trans (isInducedMinor_of_embedding e.symm.toEmbedding)⟩

/-- Indexed disjoint union of a family of simple graphs on `Σ i, F i`. -/
def indexedDisjointUnion {ι : Type*} {F : ι → Type*} (G : ∀ i, SimpleGraph (F i)) :
    SimpleGraph (Σ i, F i) where
  Adj x y := ∃ h : x.1 = y.1, (G x.1).Adj x.2 (h ▸ y.2)
  symm.symm := by
    rintro ⟨i, u⟩ ⟨j, v⟩ ⟨h, hadj⟩
    dsimp only at h hadj
    subst h
    exact ⟨rfl, (G i).adj_symm hadj⟩
  loopless := ⟨fun x ⟨_, hadj⟩ ↦ (G x.1).loopless.irrefl x.2 hadj⟩

/-- Adjacency within the same fiber of `indexedDisjointUnion`. -/
theorem indexedDisjointUnion_adj_mk_mk {ι : Type*} {F : ι → Type*}
    (G : ∀ i, SimpleGraph (F i)) (i : ι) (u v : F i) :
    (indexedDisjointUnion G).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (G i).Adj u v := by
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩

/-- Vertices in distinct fibers of `indexedDisjointUnion` are non-adjacent. -/
theorem not_indexedDisjointUnion_adj_of_ne {ι : Type*} {F : ι → Type*}
    (G : ∀ i, SimpleGraph (F i)) {x y : Σ i, F i} (h : x.1 ≠ y.1) :
    ¬ (indexedDisjointUnion G).Adj x y := by
  rintro ⟨heq, _⟩
  exact h heq

/-- The $s$-fold disjoint union $s C_t$ of $t$-vertex cycles. -/
@[expose] def sFoldCycle (s t : ℕ) : SimpleGraph (Σ _ : Fin s, Fin t) :=
  indexedDisjointUnion fun _ : Fin s ↦ SimpleGraph.cycleGraph t

/-- A list of vertices `L` forms an induced cycle in `G` if it has no duplicates, length at least
`3`, and its adjacency relation matches `cycleGraph L.length`. -/
def IsInducedCycleList (G : SimpleGraph V) (L : List V) : Prop :=
  L.Nodup ∧ 3 ≤ L.length ∧
    ∀ i j : Fin L.length, G.Adj L[i] L[j] ↔ (cycleGraph L.length).Adj i j

/-- Characterization of `IsInducedCycleList`. -/
theorem isInducedCycleList_iff {G : SimpleGraph V} {L : List V} :
    IsInducedCycleList G L ↔
      L.Nodup ∧ 3 ≤ L.length ∧
        ∀ i j : Fin L.length, G.Adj L[i] L[j] ↔ (cycleGraph L.length).Adj i j :=
  Iff.rfl

/-- A list `L` represents a long hole of length at least `max t 4` in `G`. -/
def IsHoleList (G : SimpleGraph V) (t : ℕ) (L : List V) : Prop :=
  IsInducedCycleList G L ∧ max t 4 ≤ L.length

/-- Characterization of `IsHoleList`. -/
theorem isHoleList_iff {G : SimpleGraph V} {t : ℕ} {L : List V} :
    IsHoleList G t L ↔ IsInducedCycleList G L ∧ max t 4 ≤ L.length :=
  Iff.rfl

/-- `G` contains a hole of length at least `max t 4`. -/
def HasLongHole (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ L : List V, IsHoleList G t L

/-- Characterization of `HasLongHole`. -/
theorem hasLongHole_iff {G : SimpleGraph V} {t : ℕ} :
    HasLongHole G t ↔ ∃ L : List V, IsHoleList G t L :=
  Iff.rfl

/-- `L` is a shortest hole of length at least `max t 4` in `G`. -/
def IsShortestLongHole (G : SimpleGraph V) (t : ℕ) (L : List V) : Prop :=
  IsHoleList G t L ∧ ∀ L' : List V, IsHoleList G t L' → L.length ≤ L'.length

/-- Characterization of `IsShortestLongHole`. -/
theorem isShortestLongHole_iff {G : SimpleGraph V} {t : ℕ} {L : List V} :
    IsShortestLongHole G t L ↔
      IsHoleList G t L ∧ ∀ L' : List V, IsHoleList G t L' → L.length ≤ L'.length :=
  Iff.rfl

/-- An induced-cycle list `L` yields a graph embedding `cycleGraph L.length ↪g G`. -/
@[expose] def IsInducedCycleList.toEmbedding {G : SimpleGraph V} {L : List V}
    (hL : IsInducedCycleList G L) : cycleGraph L.length ↪g G where
  toFun i := L[i]
  inj' := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL.1).mp hij)
  map_rel_iff' := by
    intro i j
    exact hL.2.2 i j

/-- Evaluation of `IsInducedCycleList.toEmbedding`. -/
theorem IsInducedCycleList.toEmbedding_apply {G : SimpleGraph V} {L : List V}
    (hL : IsInducedCycleList G L) (i : Fin L.length) :
    hL.toEmbedding i = L[i] := rfl

/-- Any induced-cycle list exhibits `HasInducedCycle G L.length`. -/
theorem IsInducedCycleList.hasInducedCycle {G : SimpleGraph V} {L : List V}
    (hL : IsInducedCycleList G L) : G.HasInducedCycle L.length :=
  (hasInducedCycle_iff G L.length).mpr ⟨hL.toEmbedding⟩

/-- Conversely, `HasInducedCycle G k` with `3 ≤ k` gives an induced-cycle list of length `k`. -/
theorem exists_isInducedCycleList_of_hasInducedCycle {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (h : G.HasInducedCycle k) :
    ∃ L : List V, IsInducedCycleList G L ∧ L.length = k := by
  obtain ⟨f⟩ := (hasInducedCycle_iff G k).mp h
  refine ⟨List.ofFn f, ⟨?_, ?_, ?_⟩, List.length_ofFn⟩
  · rw [List.nodup_ofFn]
    exact f.injective
  · simpa [List.length_ofFn] using hk
  · intro i j
    have hi : i.val < k := by simpa [List.length_ofFn] using i.isLt
    have hj : j.val < k := by simpa [List.length_ofFn] using j.isLt
    have hget : (List.ofFn f)[i] = f ⟨i.val, hi⟩ := by simp
    have hget' : (List.ofFn f)[j] = f ⟨j.val, hj⟩ := by simp
    rw [hget, hget', f.map_adj_iff]
    rw [cycleGraph_adj', cycleGraph_adj', Fin.val_sub, Fin.val_sub, Fin.val_sub, Fin.val_sub]
    simp only [List.length_ofFn]

private lemma cycleGraph_tail_connected {t k : ℕ} (ht : 3 ≤ t) (htk : t ≤ k) :
    ((cycleGraph k).induce {j : Fin k | t - 1 ≤ j.val}).Connected := by
  have hmem0 : (⟨t - 1, by omega⟩ : Fin k) ∈ {j : Fin k | t - 1 ≤ j.val} :=
    show t - 1 ≤ t - 1 from le_rfl
  rw [connected_iff]
  refine ⟨?_, ⟨⟨⟨t - 1, by omega⟩, hmem0⟩⟩⟩
  have hreach_base : ∀ (d : ℕ) (hd : t - 1 + d < k),
      ((cycleGraph k).induce {j : Fin k | t - 1 ≤ j.val}).Reachable
        ⟨⟨t - 1, by omega⟩, hmem0⟩ ⟨⟨t - 1 + d, hd⟩, show t - 1 ≤ t - 1 + d by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro hd
      exact Reachable.refl _
    | succ d ih =>
      intro hd
      have hd' : t - 1 + d < k := by omega
      have hstep : ((cycleGraph k).induce {j : Fin k | t - 1 ≤ j.val}).Adj
          ⟨⟨t - 1 + d, hd'⟩, show t - 1 ≤ t - 1 + d by omega⟩
          ⟨⟨t - 1 + (d + 1), hd⟩, show t - 1 ≤ t - 1 + (d + 1) by omega⟩ := by
        change (cycleGraph k).Adj ⟨t - 1 + d, hd'⟩ ⟨t - 1 + (d + 1), hd⟩
        rw [cycleGraph_adj']
        right
        rw [Fin.val_sub]
        have : k - (t - 1 + d) + (t - 1 + (d + 1)) = k + 1 := by omega
        rw [this, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      exact (ih hd').trans hstep.reachable
  intro ⟨x, hx⟩ ⟨y, hy⟩
  have hx_le : t - 1 ≤ x.val := hx
  have hy_le : t - 1 ≤ y.val := hy
  have hx' : x = ⟨t - 1 + (x.val - (t - 1)), by omega⟩ := by ext; dsimp only; omega
  have hy' : y = ⟨t - 1 + (y.val - (t - 1)), by omega⟩ := by ext; dsimp only; omega
  have hrx : ((cycleGraph k).induce {j : Fin k | t - 1 ≤ j.val}).Reachable
      ⟨⟨t - 1, by omega⟩, hmem0⟩ ⟨x, hx⟩ := by
    have := hreach_base (x.val - (t - 1)) (by omega)
    convert this using 1
    exact Subtype.ext hx'
  have hry : ((cycleGraph k).induce {j : Fin k | t - 1 ≤ j.val}).Reachable
      ⟨⟨t - 1, by omega⟩, hmem0⟩ ⟨y, hy⟩ := by
    have := hreach_base (y.val - (t - 1)) (by omega)
    convert this using 1
    exact Subtype.ext hy'
  exact hrx.symm.trans hry

/-- Explicit induced-minor model of `cycleGraph t` inside `cycleGraph k` whenever `1 ≤ t ≤ k`. -/
def cycleMinorBranch (t k : ℕ) (_ht : 1 ≤ t) (htk : t ≤ k) : Fin t → Set (Fin k) :=
  fun i ↦
    if i.val + 1 < t then {⟨i.val, by omega⟩}
    else if t ≤ 2 then {⟨i.val, by omega⟩}
    else {j : Fin k | t - 1 ≤ j.val}

/-- `cycleMinorBranch t k` is an induced-minor model of `cycleGraph t` in `cycleGraph k`
whenever `1 ≤ t ≤ k`. -/
theorem isInducedMinorModel_cycleMinorBranch {t k : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) :
    IsInducedMinorModel (cycleGraph t) (cycleGraph k) (cycleMinorBranch t k ht htk) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    by_cases h1 : i.val + 1 < t
    · rw [show cycleMinorBranch t k ht htk i = {⟨i.val, by omega⟩} by
        unfold cycleMinorBranch; simp [h1]]
      exact Set.singleton_nonempty _
    · by_cases h2 : t ≤ 2
      · rw [show cycleMinorBranch t k ht htk i = {⟨i.val, by omega⟩} by
          unfold cycleMinorBranch; simp [h1, h2]]
        exact Set.singleton_nonempty _
      · rw [show cycleMinorBranch t k ht htk i = {j : Fin k | t - 1 ≤ j.val} by
          unfold cycleMinorBranch; simp [h1, h2]]
        exact ⟨⟨t - 1, by omega⟩, show t - 1 ≤ t - 1 from le_rfl⟩
  · intro i
    by_cases h1 : i.val + 1 < t
    · rw [show cycleMinorBranch t k ht htk i = {⟨i.val, by omega⟩} by
        unfold cycleMinorBranch; simp [h1]]
      rw [connected_iff]
      exact ⟨Preconnected.of_subsingleton, ⟨⟨⟨i.val, by omega⟩, Set.mem_singleton _⟩⟩⟩
    · by_cases h2 : t ≤ 2
      · rw [show cycleMinorBranch t k ht htk i = {⟨i.val, by omega⟩} by
          unfold cycleMinorBranch; simp [h1, h2]]
        rw [connected_iff]
        exact ⟨Preconnected.of_subsingleton, ⟨⟨⟨i.val, by omega⟩, Set.mem_singleton _⟩⟩⟩
      · rw [show cycleMinorBranch t k ht htk i = {j : Fin k | t - 1 ≤ j.val} by
          unfold cycleMinorBranch; simp [h1, h2]]
        exact cycleGraph_tail_connected (by omega) htk
  · intro i j hij
    by_cases h2 : t ≤ 2
    · rw [show cycleMinorBranch t k ht htk i = {⟨i.val, by omega⟩} by
          unfold cycleMinorBranch; split_ifs <;> rfl,
        show cycleMinorBranch t k ht htk j = {⟨j.val, by omega⟩} by
          unfold cycleMinorBranch; split_ifs <;> rfl]
      exact Set.disjoint_singleton.mpr fun heq ↦ hij (Fin.ext (by simpa using heq))
    · by_cases hi : i.val + 1 < t <;> by_cases hj : j.val + 1 < t
      · rw [show cycleMinorBranch t k ht htk i = {⟨i.val, by omega⟩} by
            unfold cycleMinorBranch; simp [hi],
          show cycleMinorBranch t k ht htk j = {⟨j.val, by omega⟩} by
            unfold cycleMinorBranch; simp [hj]]
        exact Set.disjoint_singleton.mpr fun heq ↦ hij (Fin.ext (by simpa using heq))
      · rw [show cycleMinorBranch t k ht htk i = {⟨i.val, by omega⟩} by
            unfold cycleMinorBranch; simp [hi],
          show cycleMinorBranch t k ht htk j = {x : Fin k | t - 1 ≤ x.val} by
            unfold cycleMinorBranch; simp [hj, h2]]
        exact Set.disjoint_singleton_left.mpr fun h ↦ by have : t - 1 ≤ i.val := h; omega
      · rw [show cycleMinorBranch t k ht htk i = {x : Fin k | t - 1 ≤ x.val} by
            unfold cycleMinorBranch; simp [hi, h2],
          show cycleMinorBranch t k ht htk j = {⟨j.val, by omega⟩} by
            unfold cycleMinorBranch; simp [hj]]
        exact Set.disjoint_singleton_right.mpr fun h ↦ by have : t - 1 ≤ j.val := h; omega
      · exfalso; apply hij; ext; omega
  · intro i j hij
    by_cases ht2 : t ≤ 2
    · have hbranch : ∀ a : Fin t, cycleMinorBranch t k ht htk a = {⟨a.val, by omega⟩} := by
        intro a; unfold cycleMinorBranch; split_ifs <;> rfl
      rw [hbranch i, hbranch j]
      simp only [Set.mem_singleton_iff, exists_eq_left]
      by_cases ht1 : t = 1
      · exfalso; apply hij; ext; omega
      · have ht_eq : t = 2 := by omega
        subst ht_eq
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · simp only [cycleGraph_two_eq_top, top_adj, ne_eq, Fin.zero_eta, Fin.mk_one,
            Fin.isValue, zero_ne_one, not_false_eq_true, true_iff]
          rw [cycleGraph_adj']
          right
          rw [Fin.val_sub]
          have : k - 0 + 1 = k + 1 := by omega
          rw [this, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
        · simp only [cycleGraph_two_eq_top, top_adj, ne_eq, Fin.mk_one, Fin.zero_eta,
            Fin.isValue, one_ne_zero, not_false_eq_true, true_iff]
          rw [cycleGraph_adj']
          left
          rw [Fin.val_sub]
          have : k - 0 + 1 = k + 1 := by omega
          rw [this, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
        · exact (hij rfl).elim
    · push Not at ht2
      have hspec : ∀ {a b : Fin t}, a.val < b.val →
          ((cycleGraph t).Adj a b ↔
            ∃ x ∈ cycleMinorBranch t k ht htk a, ∃ y ∈ cycleMinorBranch t k ht htk b,
              (cycleGraph k).Adj x y) := by
        intro a b hab
        have ha_lt : a.val + 1 < t := by omega
        have hba : cycleMinorBranch t k ht htk a = {⟨a.val, by omega⟩} := by
          unfold cycleMinorBranch; simp [ha_lt]
        rw [hba]
        simp only [Set.mem_singleton_iff, exists_eq_left]
        by_cases hb_lt : b.val + 1 < t
        · have hbb : cycleMinorBranch t k ht htk b = {⟨b.val, by omega⟩} := by
            unfold cycleMinorBranch; simp [hb_lt]
          rw [hbb]
          simp only [Set.mem_singleton_iff, exists_eq_left]
          rw [cycleGraph_adj', cycleGraph_adj', Fin.val_sub, Fin.val_sub, Fin.val_sub, Fin.val_sub]
          have h1 : (t - b.val + a.val) % t = t - (b.val - a.val) := by
            have : t - b.val + a.val = t - (b.val - a.val) := by omega
            rw [this]; exact Nat.mod_eq_of_lt (by omega)
          have h2 : (t - a.val + b.val) % t = b.val - a.val := by
            have : t - a.val + b.val = t + (b.val - a.val) := by omega
            rw [this, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
          have h3 : (k - b.val + a.val) % k = k - (b.val - a.val) := by
            have : k - b.val + a.val = k - (b.val - a.val) := by omega
            rw [this]; exact Nat.mod_eq_of_lt (by omega)
          have h4 : (k - a.val + b.val) % k = b.val - a.val := by
            have : k - a.val + b.val = k + (b.val - a.val) := by omega
            rw [this, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
          simp only [h1, h2, h3, h4]
          omega
        · have hb_eq : b.val = t - 1 := by omega
          have hbb : cycleMinorBranch t k ht htk b = {j : Fin k | t - 1 ≤ j.val} := by
            unfold cycleMinorBranch; simp [hb_lt, show ¬ t ≤ 2 by omega]
          rw [hbb]
          constructor
          · intro hadj
            rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub] at hadj
            have h1 : (t - b.val + a.val) % t = a.val + 1 := by
              have : t - b.val + a.val = a.val + 1 := by omega
              rw [this]; exact Nat.mod_eq_of_lt (by omega)
            have h2 : (t - a.val + b.val) % t = t - 1 - a.val := by
              by_cases ha0 : a.val = 0
              · rw [ha0, hb_eq, Nat.sub_zero, Nat.sub_zero, Nat.add_mod_left]
                exact Nat.mod_eq_of_lt (by omega)
              · have h' : t - a.val + b.val = t + (b.val - a.val) := by omega
                rw [h', Nat.add_mod_left]
                have := Nat.mod_eq_of_lt (a := b.val - a.val) (b := t) (by omega)
                omega
            rw [h1, h2] at hadj
            rcases hadj with ha0 | hat
            · refine ⟨⟨k - 1, by omega⟩, show t - 1 ≤ k - 1 by omega, ?_⟩
              rw [cycleGraph_adj', Fin.val_sub]
              left
              have : k - (k - 1) + a.val = 1 := by omega
              rw [this]; exact Nat.mod_eq_of_lt (by omega)
            · refine ⟨⟨t - 1, by omega⟩, show t - 1 ≤ t - 1 from le_rfl, ?_⟩
              rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub]
              right
              have : k - a.val + (t - 1) = k + 1 := by omega
              rw [this, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
          · rintro ⟨y, hy, hadj⟩
            have hy_le : t - 1 ≤ y.val := hy
            rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub] at hadj
            have h1 : (k - y.val + a.val) % k = k - (y.val - a.val) := by
              have : k - y.val + a.val = k - (y.val - a.val) := by omega
              rw [this]; exact Nat.mod_eq_of_lt (by omega)
            have h2 : (k - a.val + y.val) % k = y.val - a.val := by
              have : k - a.val + y.val = k + (y.val - a.val) := by omega
              rw [this, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
            rw [h1, h2] at hadj
            rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub]
            rcases hadj with hwrap | hstep
            · left
              have : t - b.val + a.val = 1 := by omega
              rw [this]; exact Nat.mod_eq_of_lt (by omega)
            · right
              have : t - a.val + b.val = t + 1 := by omega
              rw [this, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact hspec hlt
      · rw [adj_comm]
        constructor
        · intro hadj
          obtain ⟨x, hx, y, hy, hxy⟩ := (hspec hgt).mp hadj
          exact ⟨y, hy, x, hx, hxy.symm⟩
        · rintro ⟨x, hx, y, hy, hxy⟩
          exact (hspec hgt).mpr ⟨y, hy, x, hx, hxy.symm⟩

/-- For all `1 ≤ t ≤ k`, `cycleGraph t` is an induced minor of `cycleGraph k`. -/
theorem isInducedMinor_cycleGraph_of_le {t k : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) :
    IsInducedMinor (cycleGraph t) (cycleGraph k) :=
  ⟨cycleMinorBranch t k ht htk, isInducedMinorModel_cycleMinorBranch ht htk⟩

private lemma fiber_induce_connected {ι : Type*} {F : ι → Type*}
    (G : ∀ i, SimpleGraph (F i)) (r : ι) {S : Set (F r)} (hS : ((G r).induce S).Connected) :
    ((indexedDisjointUnion G).induce (Sigma.mk r '' S)).Connected := by
  let f : ↑S → ↑(Sigma.mk r '' S) := fun x ↦ ⟨⟨r, x.1⟩, ⟨x.1, x.2, rfl⟩⟩
  let g : ↑(Sigma.mk r '' S) → ↑S := fun y ↦
    ⟨(y.2.choose), (y.2.choose_spec).1⟩
  have hfg : ∀ y : ↑(Sigma.mk r '' S), f (g y) = y := by
    intro y
    apply Subtype.ext
    exact y.2.choose_spec.2
  have hgf : ∀ x : ↑S, g (f x) = x := by
    intro x
    apply Subtype.ext
    have hspec := (f x).2.choose_spec.2
    exact eq_of_heq (Sigma.mk.inj_iff.mp hspec).2
  let φ : ((G r).induce S) ≃g ((indexedDisjointUnion G).induce (Sigma.mk r '' S)) :=
    { toFun := f
      invFun := g
      left_inv := hgf
      right_inv := hfg
      map_rel_iff' := by
        intro a b
        exact indexedDisjointUnion_adj_mk_mk G r a.1 b.1 }
  exact φ.connected_iff.mp hS

/-- Contracting an induced-minor model of `sFoldCycle s k` to `sFoldCycle s t` (`1 ≤ t ≤ k`). -/
def contractSFoldCycleModel {s t k : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (B : (Σ _ : Fin s, Fin k) → Set V) : (Σ _ : Fin s, Fin t) → Set V :=
  fun ⟨r, i⟩ ↦ ⋃ j ∈ cycleMinorBranch t k ht htk i, B ⟨r, j⟩

/-- `contractSFoldCycleModel` preserves being an induced-minor model. -/
theorem isInducedMinorModel_contractSFoldCycleModel {G : SimpleGraph V} {s t k : ℕ}
    (ht : 1 ≤ t) (htk : t ≤ k) {B : (Σ _ : Fin s, Fin k) → Set V}
    (hB : IsInducedMinorModel (sFoldCycle s k) G B) :
    IsInducedMinorModel (sFoldCycle s t) G (contractSFoldCycleModel ht htk B) := by
  have hcm := isInducedMinorModel_cycleMinorBranch ht htk
  let Gfam : Fin s → SimpleGraph (Fin k) := fun _ ↦ cycleGraph k
  have hA : IsInducedMinorModel (sFoldCycle s t) (sFoldCycle s k)
      (fun ⟨r, i⟩ ↦ Sigma.mk r '' cycleMinorBranch t k ht htk i) := by
    refine ⟨fun ⟨r, i⟩ ↦ (hcm.nonempty i).image _,
      fun ⟨r, i⟩ ↦ fiber_induce_connected Gfam r (hcm.connected i), ?_, ?_⟩
    · rintro ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ hne
      refine Set.disjoint_left.mpr ?_
      rintro ⟨r, x⟩ ⟨y₁, hy₁, h1⟩ ⟨y₂, hy₂, h2⟩
      cases h1; cases h2
      exact Set.disjoint_left.mp (hcm.disjoint fun h ↦ hne (by subst h; rfl)) hy₁ hy₂
    · rintro ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ hne
      by_cases hr : r₁ = r₂
      · subst hr
        rw [sFoldCycle, indexedDisjointUnion_adj_mk_mk,
          hcm.adj_iff (fun h ↦ hne (by subst h; rfl))]
        constructor
        · rintro ⟨x, hx, y, hy, hxy⟩
          exact ⟨⟨r₁, x⟩, ⟨x, hx, rfl⟩, ⟨r₁, y⟩, ⟨y, hy, rfl⟩,
            (indexedDisjointUnion_adj_mk_mk Gfam r₁ x y).mpr hxy⟩
        · rintro ⟨⟨r', x⟩, ⟨x', hx', h1⟩, ⟨r'', y⟩, ⟨y', hy', h2⟩, hxy⟩
          cases h1; cases h2
          exact ⟨x, hx', y, hy', (indexedDisjointUnion_adj_mk_mk Gfam r₁ x y).mp hxy⟩
      · constructor
        · intro hadj; exact (not_indexedDisjointUnion_adj_of_ne _ hr hadj).elim
        · rintro ⟨⟨r', x⟩, ⟨x', -, h1⟩, ⟨r'', y⟩, ⟨y', -, h2⟩, hxy⟩
          cases h1; cases h2
          exact (not_indexedDisjointUnion_adj_of_ne Gfam hr hxy).elim
  have hcomp := hA.comp hB
  have hEq : (fun u : Σ _ : Fin s, Fin t ↦
      ⋃ w ∈ (Sigma.mk u.1 '' cycleMinorBranch t k ht htk u.2), B w) =
      contractSFoldCycleModel ht htk B := by
    ext ⟨r, i⟩ v
    simp only [contractSFoldCycleModel, Set.mem_iUnion, Set.mem_image, Sigma.exists]
    constructor
    · rintro ⟨r', j, ⟨j', hj', heq⟩, hv⟩; cases heq; exact ⟨j, hj', hv⟩
    · rintro ⟨j, hj, hv⟩; exact ⟨r, j, ⟨j, hj, rfl⟩, hv⟩
  exact hEq ▸ hcomp

/-- Build an induced-minor model of `sFoldCycle s t` from `s` pairwise disjoint and pairwise
non-adjacent induced-cycle lists of length at least `t` (`1 ≤ t`). -/
def modelOfDisjointCycles {s t : ℕ} (ht : 1 ≤ t)
    (Ls : Fin s → List V) (hlen : ∀ r, t ≤ (Ls r).length) :
    (Σ _ : Fin s, Fin t) → Set V :=
  fun ⟨r, i⟩ ↦
    (fun j : Fin (Ls r).length ↦ (Ls r)[j]) '' cycleMinorBranch t (Ls r).length ht (hlen r) i

/-- `modelOfDisjointCycles` is an induced-minor model of `sFoldCycle s t` in `G`. -/
theorem isInducedMinorModel_modelOfDisjointCycles {G : SimpleGraph V} {s t : ℕ} (ht : 1 ≤ t)
    (Ls : Fin s → List V) (hcyc : ∀ r, IsInducedCycleList G (Ls r))
    (hlen : ∀ r, t ≤ (Ls r).length)
    (hdisj : Pairwise fun r₁ r₂ ↦ Disjoint {v | v ∈ Ls r₁} {v | v ∈ Ls r₂})
    (hanti : Pairwise fun r₁ r₂ ↦ ∀ u ∈ Ls r₁, ∀ v ∈ Ls r₂, ¬ G.Adj u v) :
    IsInducedMinorModel (sFoldCycle s t) G (modelOfDisjointCycles ht Ls hlen) := by
  let Ffam : ∀ r : Fin s, SimpleGraph (Fin (Ls r).length) := fun r ↦ cycleGraph (Ls r).length
  let U := indexedDisjointUnion Ffam
  let emb : U ↪g G :=
    { toFun := fun ⟨r, j⟩ ↦ (Ls r)[j]
      inj' := by
        rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ heq
        by_cases hr : r₁ = r₂
        · subst hr
          have hj := (List.Nodup.getElem_inj_iff (hcyc r₁).1).mp heq
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hj))
        · exfalso
          have h1 : (Ls r₁)[j₁] ∈ {v | v ∈ Ls r₁} := List.getElem_mem _
          have h2 : (Ls r₂)[j₂] ∈ {v | v ∈ Ls r₂} := List.getElem_mem _
          have heq' : (Ls r₁)[j₁] = (Ls r₂)[j₂] := heq
          exact Set.disjoint_left.mp (hdisj hr) h1 (heq' ▸ h2)
      map_rel_iff' := by
        rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩
        by_cases hr : r₁ = r₂
        · subst hr
          exact ((hcyc r₁).2.2 j₁ j₂).trans (indexedDisjointUnion_adj_mk_mk Ffam r₁ j₁ j₂).symm
        · constructor
          · intro hadj
            exact (hanti hr _ (List.getElem_mem _) _ (List.getElem_mem _) hadj).elim
          · intro hadj
            exact (not_indexedDisjointUnion_adj_of_ne Ffam hr hadj).elim }
  have hA : IsInducedMinorModel (sFoldCycle s t) U
      (fun ⟨r, i⟩ ↦ Sigma.mk r '' cycleMinorBranch t (Ls r).length ht (hlen r) i) := by
    refine ⟨fun ⟨r, i⟩ ↦ ((isInducedMinorModel_cycleMinorBranch ht (hlen r)).nonempty i).image _,
      fun ⟨r, i⟩ ↦ fiber_induce_connected Ffam r
        ((isInducedMinorModel_cycleMinorBranch ht (hlen r)).connected i), ?_, ?_⟩
    · rintro ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ hne
      refine Set.disjoint_left.mpr ?_
      rintro ⟨r, x⟩ ⟨y₁, hy₁, h1⟩ ⟨y₂, hy₂, h2⟩
      cases h1; cases h2
      have hcm := isInducedMinorModel_cycleMinorBranch ht (hlen r₁)
      exact Set.disjoint_left.mp (hcm.disjoint fun h ↦ hne (by subst h; rfl)) hy₁ hy₂
    · rintro ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ hne
      by_cases hr : r₁ = r₂
      · subst hr
        have hcm := isInducedMinorModel_cycleMinorBranch ht (hlen r₁)
        rw [sFoldCycle, indexedDisjointUnion_adj_mk_mk,
          hcm.adj_iff (fun h ↦ hne (by subst h; rfl))]
        constructor
        · rintro ⟨x, hx, y, hy, hxy⟩
          exact ⟨⟨r₁, x⟩, ⟨x, hx, rfl⟩, ⟨r₁, y⟩, ⟨y, hy, rfl⟩,
            (indexedDisjointUnion_adj_mk_mk Ffam r₁ x y).mpr hxy⟩
        · rintro ⟨⟨r', x⟩, ⟨x', hx', h1⟩, ⟨r'', y⟩, ⟨y', hy', h2⟩, hxy⟩
          cases h1; cases h2
          exact ⟨x', hx', y', hy', (indexedDisjointUnion_adj_mk_mk Ffam r₁ x' y').mp hxy⟩
      · constructor
        · intro hadj; exact (not_indexedDisjointUnion_adj_of_ne _ hr hadj).elim
        · rintro ⟨⟨r', x⟩, ⟨x', -, h1⟩, ⟨r'', y⟩, ⟨y', -, h2⟩, hxy⟩
          cases h1; cases h2
          exact (not_indexedDisjointUnion_adj_of_ne Ffam hr hxy).elim
  have hcomp := hA.comp (isInducedMinorModel_of_embedding emb)
  have hEq : (fun u : Σ _ : Fin s, Fin t ↦
      ⋃ w ∈ (Sigma.mk u.1 '' cycleMinorBranch t (Ls u.1).length ht (hlen u.1) u.2),
        ({emb w} : Set V)) =
      modelOfDisjointCycles ht Ls hlen := by
    ext ⟨r, i⟩ v
    simp only [modelOfDisjointCycles, Set.mem_image, Set.mem_iUnion, Set.mem_singleton_iff,
      Sigma.exists]
    constructor
    · rintro ⟨r', j, ⟨j', hj', heq⟩, rfl⟩; cases heq; exact ⟨j', hj', rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨r, j, ⟨j, hj, rfl⟩, rfl⟩
  exact hEq ▸ hcomp

end HolesAndMinors

/-! ### 2. Weighted Independent Sets and `γ`-Heavy Vertices -/

section GammaHeavy

variable {V : Type*}

/-- Total weight `w(S) = ∑ v ∈ S, w v` of a finite vertex subset `S` (`main.tex:381`). -/
@[expose] def vertexSetWeight (w : V → ℝ) (S : Finset V) : ℝ :=
  ∑ v ∈ S, w v

/-- Maximum weight `α(G, w)` of an independent set in `G` (`main.tex:382`). -/
noncomputable def maxIndepWeight [Fintype V] (G : SimpleGraph V) (w : V → ℝ) : ℝ := by
  classical
  let indeps : Finset (Finset V) :=
    Finset.univ.filter fun I : Finset V ↦ G.IsIndepSet (I : Set V)
  have hne : indeps.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩⟩
  exact indeps.sup' hne (vertexSetWeight w)

/-- Every independent set has weight at most `maxIndepWeight G w`. -/
theorem vertexSetWeight_le_maxIndepWeight [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    vertexSetWeight w I ≤ maxIndepWeight G w := by
  classical
  unfold maxIndepWeight
  exact Finset.le_sup' (vertexSetWeight w) (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩)

/-- Every finite weighted graph attains `maxIndepWeight G w` on some independent set. -/
theorem exists_maxIndepWeight [Fintype V] (G : SimpleGraph V) (w : V → ℝ) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ vertexSetWeight w I = maxIndepWeight G w := by
  classical
  unfold maxIndepWeight
  obtain ⟨I, hI, hEq⟩ := Finset.exists_mem_eq_sup' _ (vertexSetWeight w)
  exact ⟨I, (Finset.mem_filter.mp hI).2, hEq.symm⟩

/-- `maxIndepWeight G w ≥ 0` since `∅` is an independent set of weight `0`. -/
theorem maxIndepWeight_nonneg [Fintype V] (G : SimpleGraph V) (w : V → ℝ) :
    0 ≤ maxIndepWeight G w := by
  have h0 : G.IsIndepSet ((∅ : Finset V) : Set V) := by simp
  simpa [vertexSetWeight] using vertexSetWeight_le_maxIndepWeight (w := w) h0

/-- Weight of `N_G[v] ∩ I` for a finite vertex subset `I`. -/
def closedNbhdWeight (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (w : V → ℝ) (I : Finset V) (v : V) : ℝ :=
  vertexSetWeight w (I.filter fun u ↦ u = v ∨ G.Adj v u)

/-- Sum representation of `closedNbhdWeight`. -/
theorem closedNbhdWeight_eq_sum {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    (w : V → ℝ) (I : Finset V) (v : V) :
    closedNbhdWeight G w I v = ∑ u ∈ I, if u = v ∨ G.Adj v u then w u else 0 := by
  simp only [closedNbhdWeight, vertexSetWeight, Finset.sum_filter]

/-- A vertex `v` is `γ`-heavy with respect to `I` if `w(N_G[v] ∩ I) ≥ γ * w(I)`
(`main.tex:413-414`). -/
def IsGammaHeavy (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (w : V → ℝ) (γ : ℝ) (I : Finset V) (v : V) : Prop :=
  γ * vertexSetWeight w I ≤ closedNbhdWeight G w I v

/-- Characterization of `IsGammaHeavy`. -/
theorem isGammaHeavy_iff {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {w : V → ℝ} {γ : ℝ} {I : Finset V} {v : V} :
    IsGammaHeavy G w γ I v ↔ γ * vertexSetWeight w I ≤ closedNbhdWeight G w I v :=
  Iff.rfl

/-- Nonnegativity of `vertexSetWeight`. -/
theorem vertexSetWeight_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (S : Finset V) :
    0 ≤ vertexSetWeight w S :=
  Finset.sum_nonneg fun v _ ↦ hw v

/-- Monotonicity of `vertexSetWeight` for nonnegative weights. -/
theorem vertexSetWeight_mono {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {S T : Finset V} (h : S ⊆ T) :
    vertexSetWeight w S ≤ vertexSetWeight w T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ ↦ hw x

/-- Subadditivity of `vertexSetWeight` on union for nonnegative weights. -/
theorem vertexSetWeight_union_le [DecidableEq V] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (S T : Finset V) :
    vertexSetWeight w (S ∪ T) ≤ vertexSetWeight w S + vertexSetWeight w T := by
  have h := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := w)
  have hnn : 0 ≤ ∑ x ∈ S ∩ T, w x := Finset.sum_nonneg fun x _ ↦ hw x
  change ∑ x ∈ S ∪ T, w x ≤ ∑ x ∈ S, w x + ∑ x ∈ T, w x
  linarith

/-- Additivity of `vertexSetWeight` on disjoint union. -/
theorem vertexSetWeight_union_of_disjoint [DecidableEq V] {w : V → ℝ} {S T : Finset V}
    (h : Disjoint S T) :
    vertexSetWeight w (S ∪ T) = vertexSetWeight w S + vertexSetWeight w T :=
  Finset.sum_union h

/-- Total weight of the empty vertex set is `0`. -/
@[simp] theorem vertexSetWeight_empty (w : V → ℝ) :
    vertexSetWeight w ∅ = 0 := by
  simp [vertexSetWeight]

/-- Total weight of a singleton `{v}` is `w v`. -/
@[simp] theorem vertexSetWeight_singleton (w : V → ℝ) (v : V) :
    vertexSetWeight w {v} = w v := by
  simp [vertexSetWeight]

/-- Constant-`1` vertex weight equals cardinality. -/
theorem vertexSetWeight_const_one (S : Finset V) :
    vertexSetWeight (fun _ ↦ (1 : ℝ)) S = (S.card : ℝ) := by
  simp [vertexSetWeight]

/-- Congruence of `vertexSetWeight` for functions agreeing on `S`. -/
theorem vertexSetWeight_congr {w₁ w₂ : V → ℝ} {S : Finset V}
    (h : ∀ v ∈ S, w₁ v = w₂ v) :
    vertexSetWeight w₁ S = vertexSetWeight w₂ S :=
  Finset.sum_congr rfl h

/-- Pullback of `vertexSetWeight` along an injective map on `s`. -/
theorem vertexSetWeight_image {ι : Type*} [DecidableEq V] {w : V → ℝ}
    {s : Finset ι} {f : ι → V} (hf : Set.InjOn f s) :
    vertexSetWeight w (s.image f) = vertexSetWeight (w ∘ f) s :=
  Finset.sum_image hf

/-- `vertexSetWeight` on `S.attach` equals `vertexSetWeight w S`. -/
theorem vertexSetWeight_attach (w : V → ℝ) (S : Finset V) :
    vertexSetWeight (fun x : { v // v ∈ S } ↦ w x.1) S.attach = vertexSetWeight w S :=
  Finset.sum_attach S w

/-- Right scalar multiplication of a weight sum equals `vertexSetWeight w S * c`. -/
theorem sum_mul_eq_vertexSetWeight_mul (w : V → ℝ) (S : Finset V) (c : ℝ) :
    ∑ v ∈ S, w v * c = vertexSetWeight w S * c :=
  (Finset.sum_mul S w c).symm

/-- Additivity of `vertexSetWeight` over a pairwise-disjoint `Finset.biUnion`. -/
theorem vertexSetWeight_biUnion_of_pairwiseDisjoint {ι : Type*} [DecidableEq V]
    {w : V → ℝ} {s : Finset ι} {f : ι → Finset V}
    (hdisj : Set.PairwiseDisjoint (s : Set ι) f) :
    vertexSetWeight w (s.biUnion f) = ∑ i ∈ s, vertexSetWeight w (f i) :=
  Finset.sum_biUnion hdisj

/-- Total weight of a pairwise-disjoint `Finset.biUnion` as a `vertexSetWeight` on indices. -/
theorem vertexSetWeight_biUnion_eq_weight {ι : Type*} [DecidableEq V]
    {w : V → ℝ} {s : Finset ι} {f : ι → Finset V}
    (hdisj : Set.PairwiseDisjoint (s : Set ι) f) :
    vertexSetWeight w (s.biUnion f) = vertexSetWeight (fun i ↦ vertexSetWeight w (f i)) s :=
  Finset.sum_biUnion hdisj

/-- Subadditivity of `vertexSetWeight` over a `Finset.biUnion` for nonnegative weights. -/
theorem vertexSetWeight_biUnion_le {ι : Type*} [DecidableEq V] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (S : Finset ι) (f : ι → Finset V) :
    vertexSetWeight w (S.biUnion f) ≤ ∑ i ∈ S, vertexSetWeight w (f i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [vertexSetWeight]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (vertexSetWeight_union_le hw (f a) (s.biUnion f)).trans (add_le_add_right ih _)

/-- `closedNbhdWeight` is nonnegative when weights are nonnegative. -/
theorem closedNbhdWeight_nonneg {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (I : Finset V) (v : V) :
    0 ≤ closedNbhdWeight G w I v :=
  Finset.sum_nonneg fun u _ ↦ hw u

/-- If `v` is not `γ`-heavy with respect to `I`, then `w(N_G[v] ∩ I) ≤ γ * w(I)`. -/
theorem closedNbhdWeight_le_of_not_isGammaHeavy {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] {w : V → ℝ} {γ : ℝ} {I : Finset V} {v : V}
    (h : ¬ IsGammaHeavy G w γ I v) :
    closedNbhdWeight G w I v ≤ γ * vertexSetWeight w I :=
  le_of_not_ge h

/-- If every vertex in a finset `S` is not `γ`-heavy with respect to `I`, then the weight of
`N_G[S] ∩ I` is at most `S.card * γ * w(I)`. -/
theorem vertexSetWeight_closedNbhd_biUnion_le {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {γ : ℝ} {I S : Finset V}
    (hlight : ∀ v ∈ S, ¬ IsGammaHeavy G w γ I v) :
    vertexSetWeight w (I.filter fun u ↦ ∃ v ∈ S, u = v ∨ G.Adj v u) ≤
      (S.card : ℝ) * γ * vertexSetWeight w I := by
  have hsub : (I.filter fun u ↦ ∃ v ∈ S, u = v ∨ G.Adj v u) ⊆
      S.biUnion fun v ↦ I.filter fun u ↦ u = v ∨ G.Adj v u := by
    intro u hu
    simp only [Finset.mem_filter] at hu
    rcases hu.2 with ⟨v, hv, huv⟩
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hu.1, huv⟩⟩
  calc
    vertexSetWeight w (I.filter fun u ↦ ∃ v ∈ S, u = v ∨ G.Adj v u)
      ≤ vertexSetWeight w (S.biUnion fun v ↦ I.filter fun u ↦ u = v ∨ G.Adj v u) :=
        vertexSetWeight_mono hw hsub
    _ ≤ ∑ v ∈ S, closedNbhdWeight G w I v :=
        vertexSetWeight_biUnion_le hw S (fun v ↦ I.filter fun u ↦ u = v ∨ G.Adj v u)
    _ ≤ ∑ _v ∈ S, γ * vertexSetWeight w I :=
        Finset.sum_le_sum fun v hv ↦ closedNbhdWeight_le_of_not_isGammaHeavy (hlight v hv)
    _ = (S.card : ℝ) * γ * vertexSetWeight w I := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end GammaHeavy

/-! ### 3. BFS Layering, Vertical Paths, Cones, and Strata -/

section BFSLayering

variable {V : Type*}

/-- Extended graph distance from a vertex set `A` to `v`. -/
noncomputable def setEdist (G : SimpleGraph V) (A : Set V) (v : V) : ℕ∞ :=
  ⨅ a ∈ A, G.edist a v

/-- The `i`-th BFS layer from `A` in `G`: all vertices at distance `i` from `A`. -/
def bfsLayer (G : SimpleGraph V) (A : Set V) (i : ℕ) : Set V :=
  {v : V | setEdist G A v = (i : ℕ∞)}

/-- `setEdist G A v = 0` iff `v ∈ A`. -/
theorem setEdist_eq_zero_iff {G : SimpleGraph V} {A : Set V} {v : V} :
    setEdist G A v = 0 ↔ v ∈ A := by
  constructor
  · intro h
    by_contra hv
    have h1 : (1 : ℕ∞) ≤ setEdist G A v := by
      refine le_iInf₂ fun a ha ↦ ?_
      have hne : a ≠ v := fun heq ↦ hv (heq ▸ ha)
      have hpos : 0 < G.edist a v := G.edist_pos_of_ne hne
      exact Order.one_le_iff_pos.mpr hpos
    rw [h] at h1
    exact absurd h1 (by decide)
  · intro hv
    exact le_antisymm ((iInf₂_le v hv).trans (by simp)) bot_le

/-- The 0-th BFS layer from `A` is `A` itself. -/
theorem bfsLayer_zero (G : SimpleGraph V) (A : Set V) : bfsLayer G A 0 = A := by
  ext v
  simp only [bfsLayer, Set.mem_ofPred_eq, Nat.cast_zero, setEdist_eq_zero_iff]

/-- Triangle inequality for `setEdist`: adjacent vertices differ in `setEdist` by at most `1`. -/
theorem setEdist_le_add_one_of_adj {G : SimpleGraph V} {A : Set V} {u v : V}
    (hadj : G.Adj u v) : setEdist G A v ≤ setEdist G A u + 1 := by
  simp only [setEdist]
  rw [ENat.iInf_add]
  refine iInf_mono fun a ↦ ?_
  by_cases ha : a ∈ A
  · simp only [ha, iInf_pos]
    calc
      G.edist a v ≤ G.edist a u + G.edist u v := G.edist_triangle
      _ = G.edist a u + 1 := by rw [G.edist_eq_one_iff_adj.mpr hadj]
  · simp [ha]

/-- If `setEdist G A v = i`, there exists `a ∈ A` with `G.edist a v = i`. -/
theorem exists_mem_edist_eq_of_mem_bfsLayer {G : SimpleGraph V} {A : Set V} {i : ℕ} {v : V}
    (hv : v ∈ bfsLayer G A i) : ∃ a ∈ A, G.edist a v = (i : ℕ∞) := by
  have hval : setEdist G A v = (i : ℕ∞) := hv
  by_contra hall
  push Not at hall
  have hge : ((i + 1 : ℕ) : ℕ∞) ≤ setEdist G A v := by
    refine le_iInf₂ fun a ha ↦ ?_
    have hle : (i : ℕ∞) ≤ G.edist a v := hval ▸ iInf₂_le a ha
    have hlt : (i : ℕ∞) < G.edist a v := lt_of_le_of_ne hle (Ne.symm (hall a ha))
    exact Order.add_one_le_of_lt hlt
  rw [hval] at hge
  have : i + 1 ≤ i := ENat.natCast_le_natCast.mp hge
  omega

/-- Every vertex in `bfsLayer G A (i + 1)` has a neighbor in `bfsLayer G A i`. -/
theorem exists_adj_pred_of_mem_bfsLayer {G : SimpleGraph V} {A : Set V} {i : ℕ} {v : V}
    (hv : v ∈ bfsLayer G A (i + 1)) : ∃ u ∈ bfsLayer G A i, G.Adj u v := by
  obtain ⟨a, ha, hed⟩ := exists_mem_edist_eq_of_mem_bfsLayer hv
  have hed_rev : G.edist v a = (i + 1 : ℕ) := by rw [G.edist_comm]; exact hed
  obtain ⟨r, hr⟩ := G.exists_walk_of_edist_eq_coe hed_rev
  cases r with
  | nil => simp at hr
  | @cons _ u _ hvu q' =>
    refine ⟨u, ?_, hvu.symm⟩
    simp only [Walk.length_cons] at hr
    have hqlen : q'.length = i := by omega
    have hle : setEdist G A u ≤ (i : ℕ∞) := by
      calc
        setEdist G A u ≤ G.edist a u := iInf₂_le a ha
        _ = G.edist u a := G.edist_comm
        _ ≤ (q'.length : ℕ∞) := G.edist_le q'
        _ = (i : ℕ∞) := by rw [hqlen]
    have hge : (i : ℕ∞) ≤ setEdist G A u := by
      have htri : setEdist G A v ≤ setEdist G A u + 1 :=
        setEdist_le_add_one_of_adj hvu.symm
      have hv' : setEdist G A v = ((i + 1 : ℕ) : ℕ∞) := hv
      rw [hv', Nat.cast_add, Nat.cast_one] at htri
      cases hsu : setEdist G A u with
      | top => exact le_top
      | coe m =>
        rw [hsu] at htri
        have h' : ((i + 1 : ℕ) : ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) := by
          simpa [Nat.cast_add, Nat.cast_one] using htri
        have : i + 1 ≤ m + 1 := ENat.natCast_le_natCast.mp h'
        exact ENat.natCast_le_natCast.mpr (by omega)
    exact le_antisymm hle hge

/-- In a connected graph with nonempty `A`, every vertex lies in some BFS layer. -/
theorem exists_bfsLayer_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    {A : Set V} (hA : A.Nonempty) (v : V) : ∃ i : ℕ, v ∈ bfsLayer G A i := by
  obtain ⟨a, ha⟩ := hA
  have hne : setEdist G A v ≠ ⊤ := by
    have hle : setEdist G A v ≤ G.edist a v := iInf₂_le a ha
    have ha_ne : G.edist a v ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hconn a v)
    exact ne_top_of_le_ne_top ha_ne hle
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hne
  exact ⟨i, hi⟩

/-- Distinct BFS layers are pairwise disjoint. -/
theorem disjoint_bfsLayer {G : SimpleGraph V} {A : Set V} {i j : ℕ} (hij : i ≠ j) :
    Disjoint (bfsLayer G A i) (bfsLayer G A j) := by
  refine Set.disjoint_left.mpr fun v hi hj ↦ hij ?_
  have : (i : ℕ∞) = (j : ℕ∞) := hi.symm.trans hj
  exact ENat.natCast_inj.mp this

/-- Adjacent vertices in BFS layers `p` and `q` satisfy `q ≤ p + 1`. -/
theorem bfsLayer_adj_le_succ {G : SimpleGraph V} {A : Set V} {p q : ℕ} {u v : V}
    (hu : u ∈ bfsLayer G A p) (hv : v ∈ bfsLayer G A q) (hadj : G.Adj u v) :
    q ≤ p + 1 := by
  have h := setEdist_le_add_one_of_adj (A := A) hadj
  have hu' : setEdist G A u = (p : ℕ∞) := hu
  have hv' : setEdist G A v = (q : ℕ∞) := hv
  rw [hu', hv'] at h
  have h' : (q : ℕ∞) ≤ ((p + 1 : ℕ) : ℕ∞) := by simpa [Nat.cast_add, Nat.cast_one] using h
  exact ENat.natCast_le_natCast.mp h'

/-- A walk `p` from `u` to `v` is a vertical path from layer `i` to layer `j` with respect to `A`
if `i ≤ j`, `p.length = j - i`, and its `k`-th vertex lies in `bfsLayer G A (i + k)` for every
`k ≤ p.length` (`main.tex:613`). -/
def IsVerticalWalk (G : SimpleGraph V) (A : Set V) {u v : V} (p : G.Walk u v) (i j : ℕ) : Prop :=
  i ≤ j ∧ p.length = j - i ∧ ∀ k ≤ p.length, p.getVert k ∈ bfsLayer G A (i + k)

/-- Characterization of `IsVerticalWalk`. -/
theorem isVerticalWalk_iff {G : SimpleGraph V} {A : Set V} {u v : V} {p : G.Walk u v} {i j : ℕ} :
    IsVerticalWalk G A p i j ↔
      i ≤ j ∧ p.length = j - i ∧ ∀ k ≤ p.length, p.getVert k ∈ bfsLayer G A (i + k) :=
  Iff.rfl

private lemma getVert_append_left {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) {k : ℕ} (hk : k ≤ p.length) :
    (p.append q).getVert k = p.getVert k := by
  induction p generalizing k with
  | nil =>
    have hk0 : k = 0 := by simp only [Walk.length_nil, Nat.le_zero] at hk; exact hk
    subst hk0
    simp [Walk.getVert_zero]
  | cons _ p' ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [Walk.cons_append, Walk.getVert_cons_succ]
      exact ih q (by simp only [Walk.length_cons] at hk; omega)

/-- Every vertical walk is a simple path (vertices lie in distinct BFS layers). -/
theorem IsVerticalWalk.isPath {G : SimpleGraph V} {A : Set V} {u v : V} {p : G.Walk u v}
    {i j : ℕ} (h : IsVerticalWalk G A p i j) : p.IsPath := by
  rw [Walk.isPath_def]
  rw [List.nodup_iff_injective_getElem]
  intro a b hab
  have ha : a.val ≤ p.length := by
    have hlt := a.isLt; have hlen := Walk.length_support p; omega
  have hb : b.val ≤ p.length := by
    have hlt := b.isLt; have hlen := Walk.length_support p; omega
  have hva := h.2.2 a.val ha
  have hvb := h.2.2 b.val hb
  have hga : p.support[a.val]'(a.isLt) = p.getVert a.val :=
    (Walk.getVert_eq_support_getElem p ha).symm
  have hgb : p.support[b.val]'(b.isLt) = p.getVert b.val :=
    (Walk.getVert_eq_support_getElem p hb).symm
  have hab' : p.getVert a.val = p.getVert b.val := by
    rw [← hga, ← hgb]
    exact hab
  have heq : ((i + a.val : ℕ) : ℕ∞) = ((i + b.val : ℕ) : ℕ∞) := by
    have ha' : setEdist G A (p.getVert a.val) = ((i + a.val : ℕ) : ℕ∞) := hva
    have hb' : setEdist G A (p.getVert b.val) = ((i + b.val : ℕ) : ℕ∞) := hvb
    rw [← ha', hab', hb']
  have : i + a.val = i + b.val := ENat.natCast_inj.mp heq
  exact Fin.ext (by omega)

/-- Every vertex in `bfsLayer G A j` is reached by a vertical walk from some `x ∈ A`. -/
theorem exists_verticalWalk_of_mem_bfsLayer {G : SimpleGraph V} {A : Set V} {j : ℕ} {v : V}
    (hv : v ∈ bfsLayer G A j) :
    ∃ x ∈ A, ∃ p : G.Walk x v, IsVerticalWalk G A p 0 j := by
  induction j generalizing v with
  | zero =>
    have hvA : v ∈ A := (bfsLayer_zero G A) ▸ hv
    refine ⟨v, hvA, Walk.nil, le_rfl, rfl, fun k hk ↦ ?_⟩
    have hk0 : k = 0 := by simp only [Walk.length_nil, Nat.le_zero] at hk; exact hk
    subst hk0
    simpa [Walk.getVert_zero] using hv
  | succ j ih =>
    obtain ⟨u, hu, huv⟩ := exists_adj_pred_of_mem_bfsLayer hv
    obtain ⟨x, hxA, p, _, hplen, hpv⟩ := ih hu
    refine ⟨x, hxA, p.append (Walk.cons huv Walk.nil), Nat.zero_le _, ?_, ?_⟩
    · simp [Walk.length_append, hplen]
    · intro k hk
      simp only [Walk.length_append, Walk.length_cons, Walk.length_nil, hplen, Nat.sub_zero] at hk
      by_cases hkj : k ≤ j
      · have hkp : k ≤ p.length := by omega
        rw [getVert_append_left p _ hkp]
        simpa using hpv k hkp
      · have hkeq : k = j + 1 := by omega
        subst hkeq
        have hlen_all : (p.append (Walk.cons huv Walk.nil)).length = j + 1 := by
          simp [Walk.length_append, hplen]
        rw [← hlen_all, Walk.getVert_length, hlen_all, Nat.zero_add]
        exact hv

/-- The cone of `v` with respect to the BFS layering from `A` (`main.tex:614`): all vertices
`x ∈ A` with a vertical walk from `x` to `v`. -/
def cone (G : SimpleGraph V) (A : Set V) (v : V) : Set V :=
  {x ∈ A | ∃ j : ℕ, ∃ p : G.Walk x v, IsVerticalWalk G A p 0 j}

/-- Membership characterization of `cone`. -/
theorem mem_cone_iff {G : SimpleGraph V} {A : Set V} {v x : V} :
    x ∈ cone G A v ↔ x ∈ A ∧ ∃ j : ℕ, ∃ p : G.Walk x v, IsVerticalWalk G A p 0 j :=
  Iff.rfl

/-- In a connected graph with nonempty `A`, every vertex has a nonempty cone. -/
theorem cone_nonempty_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    {A : Set V} (hA : A.Nonempty) (v : V) : (cone G A v).Nonempty := by
  obtain ⟨j, hj⟩ := exists_bfsLayer_of_connected hconn hA v
  obtain ⟨x, hxA, p, hp⟩ := exists_verticalWalk_of_mem_bfsLayer hj
  exact ⟨x, hxA, j, p, hp⟩

/-- For `u ∈ A`, `cone G A u = {u}`. -/
theorem cone_eq_singleton_of_mem {G : SimpleGraph V} {A : Set V} {u : V} (hu : u ∈ A) :
    cone G A u = {u} := by
  ext x
  simp only [cone, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, j, p, -, hplen, hpv⟩
    have hj : u ∈ bfsLayer G A j := by
      have := hpv p.length le_rfl
      rwa [Walk.getVert_length, hplen, Nat.zero_add, Nat.sub_zero] at this
    have hu0 : u ∈ bfsLayer G A 0 := (bfsLayer_zero G A).symm ▸ hu
    have hj0 : j = 0 := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_bfsLayer hne) hj hu0
    subst hj0
    cases p with
    | nil => rfl
    | cons _ _ => simp at hplen
  · rintro rfl
    refine ⟨hu, 0, Walk.nil, le_rfl, rfl, fun k hk ↦ ?_⟩
    have hk0 : k = 0 := by simp only [Walk.length_nil, Nat.le_zero] at hk; exact hk
    subst hk0
    simpa [bfsLayer_zero] using hu

/-- `D(u)`: the set of vertices whose cone contains `u` (`main.tex:678`). -/
def coneFiber (G : SimpleGraph V) (A : Set V) (u : V) : Set V :=
  {v : V | u ∈ cone G A v}

/-- Membership characterization of `coneFiber`. -/
theorem mem_coneFiber_iff {G : SimpleGraph V} {A : Set V} {u v : V} :
    v ∈ coneFiber G A u ↔ u ∈ cone G A v :=
  Iff.rfl

/-- `D_{a,b} = ⋃_{k ∈ [0, b)} D(u_{(a + k) mod m})` (`main.tex:682`). -/
def strataUnion (G : SimpleGraph V) {m : ℕ} (hm : 0 < m) (u : Fin m → V) (a b : ℕ) : Set V :=
  ⋃ k ∈ Finset.range b, coneFiber G (Set.range u) (u ⟨(a + k) % m, Nat.mod_lt _ hm⟩)

/-- Membership characterization of `strataUnion`. -/
theorem mem_strataUnion_iff {G : SimpleGraph V} {m : ℕ} (hm : 0 < m) {u : Fin m → V} {a b : ℕ}
    {v : V} :
    v ∈ strataUnion G hm u a b ↔
      ∃ k < b, u ⟨(a + k) % m, Nat.mod_lt _ hm⟩ ∈ cone G (Set.range u) v := by
  simp only [strataUnion, Set.mem_iUnion, Finset.mem_range, mem_coneFiber_iff, exists_prop]

end BFSLayering

/-! ### 4. Quasipolynomial Time Bounds and Step-Counted `TimeM ℕ` Primitives -/

section TimedComputation

/-- A running-time function `T : ℕ → ℕ` is quasipolynomial if there exist constants `c, d : ℕ`
such that `T n ≤ (n + 2) ^ (c * (Nat.log 2 (n + 2)) ^ d + c)` for all `n`. -/
def IsQuasipolyBound (T : ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ n : ℕ, T n ≤ (n + 2) ^ (c * (Nat.log 2 (n + 2)) ^ d + c)

/-- Characterization of `IsQuasipolyBound`. -/
theorem isQuasipolyBound_iff {T : ℕ → ℕ} :
    IsQuasipolyBound T ↔
      ∃ c d : ℕ, ∀ n : ℕ, T n ≤ (n + 2) ^ (c * (Nat.log 2 (n + 2)) ^ d + c) :=
  Iff.rfl

/-- Universe-polymorphic step charge on a `TimeM ℕ` computation. -/
@[expose] def charge {α : Type*} (c : ℕ) (m : TimeM ℕ α) : TimeM ℕ α :=
  ⟨m.ret, c + m.time⟩

/-- Return value of `charge c m`. -/
@[simp] theorem charge_ret {α : Type*} (c : ℕ) (m : TimeM ℕ α) :
    (charge c m).ret = m.ret := rfl

/-- Time cost of `charge c m`. -/
@[simp] theorem charge_time {α : Type*} (c : ℕ) (m : TimeM ℕ α) :
    (charge c m).time = c + m.time := rfl

/-- Universe-polymorphic sequential composition of `TimeM ℕ` computations. -/
@[expose] def seqM {α β : Type*} (m : TimeM ℕ α) (f : α → TimeM ℕ β) : TimeM ℕ β :=
  let r := f m.ret
  ⟨r.ret, m.time + r.time⟩

/-- Return value of `seqM m f`. -/
@[simp] theorem seqM_ret {α β : Type*} (m : TimeM ℕ α) (f : α → TimeM ℕ β) :
    (seqM m f).ret = (f m.ret).ret := rfl

/-- Time cost of `seqM m f`. -/
@[simp] theorem seqM_time {α β : Type*} (m : TimeM ℕ α) (f : α → TimeM ℕ β) :
    (seqM m f).time = m.time + (f m.ret).time := rfl

/-- Step-counted map over a list: executes `f` on each element and charges 1 tick per cons cell. -/
def timedMap {α β : Type*} (f : α → TimeM ℕ β) : List α → TimeM ℕ (List β)
  | [] => ⟨[], 1⟩
  | a :: as =>
    charge 1 (seqM (f a) fun b ↦ seqM (timedMap f as) fun bs ↦ ⟨b :: bs, 0⟩)

/-- Pure result of `timedMap`. -/
theorem timedMap_ret {α β : Type*} (f : α → TimeM ℕ β) (xs : List α) :
    (timedMap f xs).ret = xs.map (fun a ↦ (f a).ret) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [timedMap, charge, seqM, ih]

/-- Time bound for `timedMap` when each element call takes at most `B` steps. -/
theorem timedMap_time_le {α β : Type*} (f : α → TimeM ℕ β) (xs : List α) {B : ℕ}
    (hf : ∀ a ∈ xs, (f a).time ≤ B) :
    (timedMap f xs).time ≤ xs.length * (B + 1) + 1 := by
  induction xs with
  | nil => simp [timedMap]
  | cons a as ih =>
    simp only [timedMap, charge, seqM, add_zero, List.length_cons]
    have h1 := hf a List.mem_cons_self
    have h2 := ih (fun x hx ↦ hf x (List.mem_cons_of_mem a hx))
    have hmul : (as.length + 1) * (B + 1) = as.length * (B + 1) + (B + 1) := Nat.succ_mul _ _
    omega

/-- Step-counted filter over a list. -/
def timedFilter {α : Type*} (p : α → TimeM ℕ Bool) : List α → TimeM ℕ (List α)
  | [] => ⟨[], 1⟩
  | a :: as =>
    charge 1 (seqM (p a) fun keep ↦ seqM (timedFilter p as) fun rest ↦
      ⟨cond keep (a :: rest) rest, 0⟩)

/-- Pure result of `timedFilter`. -/
theorem timedFilter_ret {α : Type*} (p : α → TimeM ℕ Bool) (xs : List α) :
    (timedFilter p xs).ret = xs.filter (fun a ↦ (p a).ret) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [timedFilter, charge, seqM, ih, List.filter_cons]
    cases (p a).ret <;> rfl

/-- Time bound for `timedFilter`. -/
theorem timedFilter_time_le {α : Type*} (p : α → TimeM ℕ Bool) (xs : List α) {B : ℕ}
    (hp : ∀ a ∈ xs, (p a).time ≤ B) :
    (timedFilter p xs).time ≤ xs.length * (B + 1) + 1 := by
  induction xs with
  | nil => simp [timedFilter]
  | cons a as ih =>
    simp only [timedFilter, charge, seqM, add_zero, List.length_cons]
    have h1 := hp a List.mem_cons_self
    have h2 := ih (fun x hx ↦ hp x (List.mem_cons_of_mem a hx))
    have hmul : (as.length + 1) * (B + 1) = as.length * (B + 1) + (B + 1) := Nat.succ_mul _ _
    omega

/-- Step-counted foldl over a list. -/
def timedFoldl {α β : Type*} (f : β → α → TimeM ℕ β) (init : β) : List α → TimeM ℕ β
  | [] => ⟨init, 1⟩
  | a :: as =>
    charge 1 (seqM (f init a) fun acc ↦ timedFoldl f acc as)

/-- Pure result of `timedFoldl`. -/
theorem timedFoldl_ret {α β : Type*} (f : β → α → TimeM ℕ β) (init : β) (xs : List α) :
    (timedFoldl f init xs).ret = xs.foldl (fun b a ↦ (f b a).ret) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons a as ih => simp [timedFoldl, charge, seqM, ih]

/-- Time bound for `timedFoldl`. -/
theorem timedFoldl_time_le {α β : Type*} (f : β → α → TimeM ℕ β) (init : β) (xs : List α)
    {B : ℕ} (hf : ∀ b, ∀ a ∈ xs, (f b a).time ≤ B) :
    (timedFoldl f init xs).time ≤ xs.length * (B + 1) + 1 := by
  induction xs generalizing init with
  | nil => simp [timedFoldl]
  | cons a as ih =>
    simp only [timedFoldl, charge, seqM, List.length_cons]
    have h1 := hf init a List.mem_cons_self
    have h2 := ih (f init a).ret (fun b x hx ↦ hf b x (List.mem_cons_of_mem a hx))
    have hmul : (as.length + 1) * (B + 1) = as.length * (B + 1) + (B + 1) := Nat.succ_mul _ _
    omega

/-- Step-counted flatMap over a list. -/
def timedFlatMap {α β : Type*} (f : α → TimeM ℕ (List β)) : List α → TimeM ℕ (List β)
  | [] => ⟨[], 1⟩
  | a :: as =>
    charge 1 (seqM (f a) fun ys ↦
      charge ys.length (seqM (timedFlatMap f as) fun rest ↦ ⟨ys ++ rest, 0⟩))

/-- Pure result of `timedFlatMap`. -/
theorem timedFlatMap_ret {α β : Type*} (f : α → TimeM ℕ (List β)) (xs : List α) :
    (timedFlatMap f xs).ret = xs.flatMap (fun a ↦ (f a).ret) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [timedFlatMap, charge, seqM, ih]

/-- Time bound for `timedFlatMap`. -/
theorem timedFlatMap_time_le {α β : Type*} (f : α → TimeM ℕ (List β)) (xs : List α)
    {B L : ℕ} (hf : ∀ a ∈ xs, (f a).time ≤ B) (hlen : ∀ a ∈ xs, (f a).ret.length ≤ L) :
    (timedFlatMap f xs).time ≤ xs.length * (B + L + 1) + 1 := by
  induction xs with
  | nil => simp [timedFlatMap]
  | cons a as ih =>
    simp only [timedFlatMap, charge, seqM, add_zero, List.length_cons]
    have h1 := hf a List.mem_cons_self
    have h2 := hlen a List.mem_cons_self
    have h3 := ih (fun x hx ↦ hf x (List.mem_cons_of_mem a hx))
      (fun x hx ↦ hlen x (List.mem_cons_of_mem a hx))
    have hmul : (as.length + 1) * (B + L + 1) = as.length * (B + L + 1) + (B + L + 1) :=
      Nat.succ_mul _ _
    omega

/-- Output of the MWIS QPTAS (`thm:mwis`): either an induced minor model of `s C_t` or an
independent set in `G`. -/
inductive MWISOutcome (V : Type*) (s t : ℕ)
  /-- An induced minor model of `s C_t` in `G`. -/
  | minorModel (B : (Σ _ : Fin s, Fin t) → Set V)
  /-- An independent set in `G`. -/
  | indepSet (I : Finset V)

/-- Output of the weakly hyperfinite packing QPTAS (`thm:hyperfinite`). -/
inductive HyperfiniteOutcome (V : Type*) (s t : ℕ)
  /-- An induced minor model of `s C_t` in `G`. -/
  | minorModel (B : (Σ _ : Fin s, Fin t) → Set V)
  /-- An induced `ℋ`-packing in `G`. -/
  | packing (S : Finset V)

/-- Output of the `(tw ≤ r, ψ)`-MWIS QPTAS (`thm:pack`). -/
inductive PackOutcome (V : Type*) (s t : ℕ)
  /-- An induced minor model of `s C_t` in `G`. -/
  | minorModel (B : (Σ _ : Fin s, Fin t) → Set V)
  /-- A solution `S` with `tw(G[S]) ≤ r` and `G[S] ⊨ ψ`. -/
  | solution (S : Finset V)
  /-- A proof-backed report that no solution exists. -/
  | noSolution

end TimedComputation

end Papers.arxiv_2602_18317

end
