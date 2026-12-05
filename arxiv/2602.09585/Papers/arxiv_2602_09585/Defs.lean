module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryan Sanghi, Anubhav Dhar, Sudeshna Kolay,
   "On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs",
   arXiv:2602.09585 (v1), https://arxiv.org/abs/2602.09585v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Trails
public import PaperLib.Combinatorics.SimpleGraph.QuasiLine
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing

import PaperLib.Combinatorics.SimpleGraph.Eulerian
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Core Definitions and Graph Families for Iterated Line Graphs

This module provides the foundational definitions, isomorphism-invariance lemmas, decidability and
finiteness instances, and concrete finite graph families used across the formalization of
Aryan Sanghi, Anubhav Dhar, and Sudeshna Kolay,
*"On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs"*
(`arXiv:2602.09585v1`), under standard Lean axioms.

## Main declarations

- **Iterated line graphs**: `iterVerts`, `iterLineGraph`, `iterLineGraphZeroIso`,
  `iterLineGraphSuccIso`, `iterLineGraphAddIso`, `iterLineGraphLineGraphIso`, `isoIterLineGraph`,
  `isContained_iterLineGraph`, `isIndContained_iterLineGraph_succ`,
  `isClawFree_iterLineGraph_succ`, `connected_lineGraph`, `connected_iterLineGraph`.
- **Standard graph families**: `IsPathGraph`, `IsCycleGraph`, `IsClawGraph`, `IsTriangleGraph`,
  `IsStarGraph`, `isPathGraph_iff_isTree_and_degree_le_two`,
  `isPathGraph_or_isCycleGraph_of_degree_le_two`, `lineGraph_pathGraph_iso`,
  `lineGraph_cycleGraph_iso`.
- **Eulerian trails, critical edges, and trailing paths**: `IsEulerianCircuitGraph`,
  `HasEulerPath`, `neighborUnion`, `oddVertices`, `evenVertices`, `IsCriticalEdge`,
  `IsNonCriticalEdge`, `criticalEdges`, `nonCriticalEdges`, `IsTrailingPath`, `TrailingPath`,
  `trailingPathStarts`.
- **Maximum degree growth**: `IsProlific`, `isProlific_iff_connected_and_not_path_cycle_claw`,
  `SatisfiesMDGP`, `IsMDGPIndexBound`, `mdgpi`, `IsDeltaVertex`, `IsDeltaPredVertex`,
  `HasDeltaCycle`, `HasDeltaTriangle`, `dgc`, `MaxDegLeFrom`, `IterContainedGe`,
  `IterContainedLe`.
- **Concrete graph families**: `eg0Graph`, `cpGraph`, `g1Graph`, `g21Graph`, `g22Graph`,
  `g3Graph`, `g4Graph`, `IsInG1`, `IsInG2`, `IsInG3`, `IsInH4Prime`, `IsInH4`, `IsInG4`,
  `hsGraph`, `g4PrimeGraph`, `g4DoublePrimeGraph`, `lnGraph`.

## Source correspondence

- `Introduction.tex`, `Euler_trail.tex`, `Maximum_degree.tex`: core definitions, graph family
  predicates, and named witness graphs (`EG_0`, `CP_n`, `G_1`, `G_{2,1,n}`, `G_{2,2,n}`, `G_3`,
  `G_4`, `H_4`, `H_s`, `G_4'`, `G_4''`, `L_n`).

## Formalization Notes

None in this definitions module.
-/

@[expose] public section

namespace Papers.arxiv_2602_09585

open SimpleGraph

/-! ### 1. Iterated Line Graphs -/

section IteratedLineGraphs

universe u v

/-- Mutual pair `(V_k, L^k(G))` used so `iterVerts` and `iterLineGraph` satisfy definitional
unfolding at `0` and `k + 1`. -/
def iterLinePair {V : Type u} (G : SimpleGraph V) : ℕ → Σ W : Type u, SimpleGraph W
  | 0 => ⟨V, G⟩
  | k + 1 =>
    let p := iterLinePair G k
    ⟨↥p.2.edgeSet, p.2.lineGraph⟩

/-- The vertex type `V(L^k(G))` of the `k`-th iterated line graph of `G`. -/
def iterVerts {V : Type u} (G : SimpleGraph V) (k : ℕ) : Type u :=
  (iterLinePair G k).1

/-- The `k`-th iterated line graph `L^k(G)` on `iterVerts G k`. -/
def iterLineGraph {V : Type u} (G : SimpleGraph V) (k : ℕ) : SimpleGraph (iterVerts G k) :=
  (iterLinePair G k).2

/-- Definitional expansion of `iterVerts` at `0`. -/
theorem iterVerts_zero {V : Type u} (G : SimpleGraph V) : iterVerts G 0 = V := rfl

/-- Definitional expansion of `iterVerts` at `k + 1`. -/
theorem iterVerts_succ {V : Type u} (G : SimpleGraph V) (k : ℕ) :
    iterVerts G (k + 1) = ↥(iterLineGraph G k).edgeSet := rfl

/-- Definitional expansion of `iterLineGraph` at `0`. -/
theorem iterLineGraph_zero {V : Type u} (G : SimpleGraph V) : iterLineGraph G 0 = G := rfl

/-- Definitional expansion of `iterLineGraph` at `k + 1`. -/
theorem iterLineGraph_succ {V : Type u} (G : SimpleGraph V) (k : ℕ) :
    iterLineGraph G (k + 1) = (iterLineGraph G k).lineGraph := rfl

/-- Decidable adjacency instance for `G.lineGraph` from `[Fintype V]` and `[DecidableEq V]`. -/
scoped instance instDecidableRelLineGraphAdj {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : DecidableRel G.lineGraph.Adj :=
  fun e₁ e₂ ↦ decidable_of_iff (e₁ ≠ e₂ ∧ ∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V))
    lineGraph_adj_iff_exists.symm

/-- One-step lift of `[Fintype]`, `[DecidableEq]`, and `[DecidableRel Adj]` to `G.lineGraph`. -/
def stepTypeclasses {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] :
    Σ' (_ : Fintype ↥G.edgeSet) (_ : DecidableEq ↥G.edgeSet), DecidableRel G.lineGraph.Adj :=
  ⟨inferInstance, inferInstance, instDecidableRelLineGraphAdj G⟩

/-- Bundled finiteness and decidability typeclasses on `iterVerts G k` and `iterLineGraph G k`,
definitionally equal to the base instances at `k = 0`. -/
def iterTypeclasses {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (k : ℕ) → Σ' (_ : Fintype (iterVerts G k)) (_ : DecidableEq (iterVerts G k)),
      DecidableRel (iterLineGraph G k).Adj
  | 0 => ⟨‹Fintype V›, ‹DecidableEq V›, ‹DecidableRel G.Adj›⟩
  | k + 1 =>
    let inst := iterTypeclasses G k
    @stepTypeclasses (iterVerts G k) inst.1 inst.2.1 (iterLineGraph G k) inst.2.2

/-- Canonical `Fintype` instance on `iterVerts G k`. -/
instance instFintypeIterVerts {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : Fintype (iterVerts G k) :=
  (iterTypeclasses G k).1

/-- Canonical `DecidableEq` instance on `iterVerts G k`. -/
instance instDecidableEqIterVerts {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : DecidableEq (iterVerts G k) :=
  (iterTypeclasses G k).2.1

/-- Canonical `DecidableRel` instance on `(iterLineGraph G k).Adj`. -/
instance instDecidableRelIterLineGraphAdj {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    DecidableRel (iterLineGraph G k).Adj :=
  (iterTypeclasses G k).2.2

/-- Isomorphism `L^0(G) ≃g G`. -/
def iterLineGraphZeroIso {V : Type u} (G : SimpleGraph V) : iterLineGraph G 0 ≃g G :=
  Iso.refl

/-- Isomorphism `L^{k+1}(G) ≃g L(L^k(G))`. -/
def iterLineGraphSuccIso {V : Type u} (G : SimpleGraph V) (k : ℕ) :
    iterLineGraph G (k + 1) ≃g (iterLineGraph G k).lineGraph :=
  Iso.refl

/-- Iterated line graph composition isomorphism `L^{a + b}(G) ≃g L^b(L^a(G))`. -/
def iterLineGraphAddIso {V : Type u} (G : SimpleGraph V) (a : ℕ) :
    (b : ℕ) → iterLineGraph G (a + b) ≃g iterLineGraph (iterLineGraph G a) b
  | 0 => Iso.refl
  | b + 1 => (iterLineGraphAddIso G a b).lineGraph

/-- Shift isomorphism `L^{k + 1}(G) ≃g L^k(L(G))`. -/
def iterLineGraphLineGraphIso {V : Type u} (G : SimpleGraph V) :
    (k : ℕ) → iterLineGraph G (k + 1) ≃g iterLineGraph G.lineGraph k
  | 0 => Iso.refl
  | k + 1 => (iterLineGraphLineGraphIso G k).lineGraph

/-- Graph isomorphisms lift to iterated line graph isomorphisms `L^k(G₁) ≃g L^k(G₂)`. -/
def isoIterLineGraph {V₁ : Type u} {V₂ : Type v} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ ≃g G₂) : (k : ℕ) → iterLineGraph G₁ k ≃g iterLineGraph G₂ k
  | 0 => f
  | k + 1 => (isoIterLineGraph f k).lineGraph

/-- Subgraph containment lifts to iterated line graphs: `G₁ ⊑ G₂ → L^k(G₁) ⊑ L^k(G₂)`. -/
theorem isContained_iterLineGraph {V₁ : Type u} {V₂ : Type v} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (h : G₁ ⊑ G₂) (k : ℕ) :
    iterLineGraph G₁ k ⊑ iterLineGraph G₂ k := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.lineGraph

/-- Subgraph containment lifts to induced containment in positive-order line graphs:
`G₁ ⊑ G₂ → L^{k+1}(G₁) ⊴ L^{k+1}(G₂)`. -/
theorem isIndContained_iterLineGraph_succ {V₁ : Type u} {V₂ : Type v} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (h : G₁ ⊑ G₂) (k : ℕ) :
    iterLineGraph G₁ (k + 1) ⊴ iterLineGraph G₂ (k + 1) :=
  (isContained_iterLineGraph h k).isIndContained_lineGraph

/-- Every iterated line graph of positive order `k + 1` is claw-free. -/
theorem isClawFree_iterLineGraph_succ {V : Type u} (G : SimpleGraph V) (k : ℕ) :
    (iterLineGraph G (k + 1)).IsClawFree :=
  isClawFree_lineGraph (iterLineGraph G k)

private lemma lineGraph_reachable_of_walk {V : Type u} {G : SimpleGraph V} {u₁ u₂ : V}
    (p : G.Walk u₁ u₂) :
    ∀ {e₁ e₂ : G.edgeSet}, u₁ ∈ (e₁ : Sym2 V) → u₂ ∈ (e₂ : Sym2 V) →
      G.lineGraph.Reachable e₁ e₂ := by
  induction p with
  | nil =>
    intro e₁ e₂ h₁ h₂
    by_cases he : e₁ = e₂
    · subst he; exact .rfl
    · exact (lineGraph_adj_iff_exists.mpr ⟨he, _, h₁, h₂⟩).reachable
  | @cons a b c hab q ih =>
    intro e₁ e₂ h₁ h₂
    let em : G.edgeSet := ⟨s(a, b), hab⟩
    have h1m : G.lineGraph.Reachable e₁ em := by
      by_cases he : e₁ = em
      · subst he; exact .rfl
      · exact (lineGraph_adj_iff_exists.mpr ⟨he, a, h₁, Sym2.mem_mk_left a b⟩).reachable
    exact h1m.trans (ih (Sym2.mem_mk_right a b) h₂)

/-- The line graph of a connected simple graph with at least one edge is connected. -/
theorem connected_lineGraph {V : Type u} {G : SimpleGraph V} (hG : G.Connected)
    [Nonempty G.edgeSet] : G.lineGraph.Connected := by
  refine ⟨fun e₁ e₂ ↦ ?_⟩
  rcases e₁ with ⟨⟨u₁, v₁⟩, h₁⟩
  rcases e₂ with ⟨⟨u₂, v₂⟩, h₂⟩
  exact lineGraph_reachable_of_walk (hG u₁ u₂).some
    (Sym2.mem_mk_left u₁ v₁) (Sym2.mem_mk_left u₂ v₂)

/-- If `G` is connected and `G` has at least two vertices, then `G.edgeSet` is nonempty. -/
theorem nonempty_edgeSet_of_connected_nontrivial {V : Type u} {G : SimpleGraph V}
    (hG : G.Connected) [Nontrivial V] : Nonempty G.edgeSet := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hG u v
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ hadj _ => exact ⟨⟨s(u, w), hadj⟩⟩

/-- Any iterated line graph `L^k(G)` of a connected graph `G` with nonempty vertex type
`iterVerts G k` is connected. -/
theorem connected_iterLineGraph {V : Type u} {G : SimpleGraph V} (hG : G.Connected) :
    (k : ℕ) → [Nonempty (iterVerts G k)] → (iterLineGraph G k).Connected
  | 0, _ => hG
  | k + 1, hk => by
    have hk' : Nonempty (iterLineGraph G k).edgeSet := hk
    have hne : Nonempty (iterVerts G k) := by
      obtain ⟨e⟩ := hk'
      rcases e with ⟨⟨u, _⟩, _⟩
      exact ⟨u⟩
    have hconnk : (iterLineGraph G k).Connected := connected_iterLineGraph hG k
    exact @connected_lineGraph _ (iterLineGraph G k) hconnk hk'

end IteratedLineGraphs

/-! ### 2. Standard Graph Family Predicates -/

section StandardFamilies

universe u v

variable {V : Type u} {W : Type v}

/-- `IsPathGraph G` holds when `G` is isomorphic to `SimpleGraph.pathGraph n` for some `n ≥ 1`. -/
def IsPathGraph (G : SimpleGraph V) : Prop :=
  ∃ n ≥ 1, Nonempty (G ≃g SimpleGraph.pathGraph n)

/-- Definitional expansion of `IsPathGraph`. -/
theorem isPathGraph_def (G : SimpleGraph V) :
    IsPathGraph G = ∃ n ≥ 1, Nonempty (G ≃g SimpleGraph.pathGraph n) := rfl

/-- Logical characterization of `IsPathGraph`. -/
@[simp, grind =]
theorem isPathGraph_iff {G : SimpleGraph V} :
    IsPathGraph G ↔ ∃ n ≥ 1, Nonempty (G ≃g SimpleGraph.pathGraph n) := Iff.rfl

/-- `IsCycleGraph G` holds when `G` is isomorphic to `SimpleGraph.cycleGraph n` for some
`n ≥ 3`. -/
def IsCycleGraph (G : SimpleGraph V) : Prop :=
  ∃ n ≥ 3, Nonempty (G ≃g SimpleGraph.cycleGraph n)

/-- Definitional expansion of `IsCycleGraph`. -/
theorem isCycleGraph_def (G : SimpleGraph V) :
    IsCycleGraph G = ∃ n ≥ 3, Nonempty (G ≃g SimpleGraph.cycleGraph n) := rfl

/-- Logical characterization of `IsCycleGraph`. -/
@[simp, grind =]
theorem isCycleGraph_iff {G : SimpleGraph V} :
    IsCycleGraph G ↔ ∃ n ≥ 3, Nonempty (G ≃g SimpleGraph.cycleGraph n) := Iff.rfl

/-- `IsClawGraph G` holds when `G` is isomorphic to the `3`-leaf claw `SimpleGraph.clawGraph 3`. -/
def IsClawGraph (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g SimpleGraph.clawGraph 3)

/-- Definitional expansion of `IsClawGraph`. -/
theorem isClawGraph_def (G : SimpleGraph V) :
    IsClawGraph G = Nonempty (G ≃g SimpleGraph.clawGraph 3) := rfl

/-- Logical characterization of `IsClawGraph`. -/
@[simp, grind =]
theorem isClawGraph_iff {G : SimpleGraph V} :
    IsClawGraph G ↔ Nonempty (G ≃g SimpleGraph.clawGraph 3) := Iff.rfl

/-- `IsTriangleGraph G` holds when `G` is isomorphic to `SimpleGraph.cycleGraph 3`. -/
def IsTriangleGraph (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g SimpleGraph.cycleGraph 3)

/-- Definitional expansion of `IsTriangleGraph`. -/
theorem isTriangleGraph_def (G : SimpleGraph V) :
    IsTriangleGraph G = Nonempty (G ≃g SimpleGraph.cycleGraph 3) := rfl

/-- Logical characterization of `IsTriangleGraph`. -/
@[simp, grind =]
theorem isTriangleGraph_iff {G : SimpleGraph V} :
    IsTriangleGraph G ↔ Nonempty (G ≃g SimpleGraph.cycleGraph 3) := Iff.rfl

/-- `IsStarGraph G` holds when `G` is isomorphic to `SimpleGraph.clawGraph n` for some `n ≥ 1`. -/
def IsStarGraph (G : SimpleGraph V) : Prop :=
  ∃ n ≥ 1, Nonempty (G ≃g SimpleGraph.clawGraph n)

/-- Definitional expansion of `IsStarGraph`. -/
theorem isStarGraph_def (G : SimpleGraph V) :
    IsStarGraph G = ∃ n ≥ 1, Nonempty (G ≃g SimpleGraph.clawGraph n) := rfl

/-- Logical characterization of `IsStarGraph`. -/
@[simp, grind =]
theorem isStarGraph_iff {G : SimpleGraph V} :
    IsStarGraph G ↔ ∃ n ≥ 1, Nonempty (G ≃g SimpleGraph.clawGraph n) := Iff.rfl

/-- Isomorphism invariance of `IsPathGraph`. -/
theorem iso_isPathGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    IsPathGraph G ↔ IsPathGraph H :=
  ⟨fun ⟨n, hn, ⟨e⟩⟩ ↦ ⟨n, hn, ⟨f.symm.trans e⟩⟩, fun ⟨n, hn, ⟨e⟩⟩ ↦ ⟨n, hn, ⟨f.trans e⟩⟩⟩

/-- Isomorphism invariance of `IsCycleGraph`. -/
theorem iso_isCycleGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    IsCycleGraph G ↔ IsCycleGraph H :=
  ⟨fun ⟨n, hn, ⟨e⟩⟩ ↦ ⟨n, hn, ⟨f.symm.trans e⟩⟩, fun ⟨n, hn, ⟨e⟩⟩ ↦ ⟨n, hn, ⟨f.trans e⟩⟩⟩

/-- Isomorphism invariance of `IsClawGraph`. -/
theorem iso_isClawGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    IsClawGraph G ↔ IsClawGraph H :=
  ⟨fun ⟨e⟩ ↦ ⟨f.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨f.trans e⟩⟩

/-- Isomorphism invariance of `IsTriangleGraph`. -/
theorem iso_isTriangleGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    IsTriangleGraph G ↔ IsTriangleGraph H :=
  ⟨fun ⟨e⟩ ↦ ⟨f.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨f.trans e⟩⟩

/-- Isomorphism invariance of `IsStarGraph`. -/
theorem iso_isStarGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    IsStarGraph G ↔ IsStarGraph H :=
  ⟨fun ⟨n, hn, ⟨e⟩⟩ ↦ ⟨n, hn, ⟨f.symm.trans e⟩⟩, fun ⟨n, hn, ⟨e⟩⟩ ↦ ⟨n, hn, ⟨f.trans e⟩⟩⟩

/-- Explicit isomorphism between `clawGraph n` and `completeBipartiteGraph (Fin 1) (Fin n)`. -/
def clawGraphIsoCompleteBipartite (n : ℕ) :
    SimpleGraph.clawGraph n ≃g _root_.completeBipartiteGraph (Fin 1) (Fin n) where
  toFun
    | none => Sum.inl 0
    | some i => Sum.inr i
  invFun
    | Sum.inl _ => none
    | Sum.inr i => some i
  left_inv
    | none => rfl
    | some _ => rfl
  right_inv
    | Sum.inl i => by fin_cases i; rfl
    | Sum.inr _ => rfl
  map_rel_iff' := by
    intro a b
    rcases a with _ | i <;> rcases b with _ | j <;> simp

/-- Explicit isomorphism between `clawGraph 3` and `starGraph (0 : Fin 4)`. -/
def clawGraphThreeIsoStarGraphZero :
    SimpleGraph.clawGraph 3 ≃g SimpleGraph.starGraph (0 : Fin 4) where
  toFun
    | none => 0
    | some i => i.succ
  invFun x := Fin.cases none some x
  left_inv
    | none => rfl
    | some i => by simp
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' := by
    intro a b
    rcases a with _ | i <;> rcases b with _ | j <;> simp [Fin.succ_ne_zero, eq_comm]

/-- A graph is a claw graph if and only if it is isomorphic to `K_{1,3}`. -/
theorem isClawGraph_iff_completeBipartiteGraph {G : SimpleGraph V} :
    IsClawGraph G ↔ Nonempty (G ≃g _root_.completeBipartiteGraph (Fin 1) (Fin 3)) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.trans (clawGraphIsoCompleteBipartite 3)⟩,
    fun ⟨e⟩ ↦ ⟨e.trans (clawGraphIsoCompleteBipartite 3).symm⟩⟩

/-- A graph is a claw graph if and only if it is isomorphic to `starGraph (0 : Fin 4)`. -/
theorem isClawGraph_iff_starGraph_zero {G : SimpleGraph V} :
    IsClawGraph G ↔ Nonempty (G ≃g SimpleGraph.starGraph (0 : Fin 4)) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.trans clawGraphThreeIsoStarGraphZero⟩,
    fun ⟨e⟩ ↦ ⟨e.trans clawGraphThreeIsoStarGraphZero.symm⟩⟩

/-- Every vertex of a path graph `pathGraph n` has degree at most `2`. -/
private lemma degree_pathGraph_le_two (n : ℕ) (v : Fin n) :
    (SimpleGraph.pathGraph n).degree v ≤ 2 := by
  classical
  have hsub : (SimpleGraph.pathGraph n).neighborFinset v ⊆
      ({⟨v.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.isLt⟩,
        ⟨min (v.1 + 1) (n - 1), by omega⟩} : Finset (Fin n)) := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    rcases hw with h | h
    · right; omega
    · left; omega
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))

/-- A finite graph is a path graph if and only if it is a tree with every vertex of degree at
most `2`. -/
theorem isPathGraph_iff_isTree_and_degree_le_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    IsPathGraph G ↔ G.IsTree ∧ ∀ v : V, G.degree v ≤ 2 := by
  refine ⟨fun ⟨n, hn, ⟨e⟩⟩ ↦ ⟨?_, fun v ↦ ?_⟩, fun ⟨hT, hdeg⟩ ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact e.isTree_iff.mpr (SimpleGraph.isTree_pathGraph_add_one m)
  · rw [← e.degree_eq v]
    exact degree_pathGraph_le_two n (e v)
  · have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
    exact ⟨Fintype.card V, hpos, hT.nonempty_iso_pathGraph_of_degree_le_two hdeg⟩

/-- Every finite connected graph with maximum degree at most `2` is either a path graph or a
cycle graph. -/
theorem isPathGraph_or_isCycleGraph_of_degree_le_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hdeg : ∀ v : V, G.degree v ≤ 2) :
    IsPathGraph G ∨ IsCycleGraph G := by
  classical
  by_cases hacyc : G.IsAcyclic
  · exact .inl (isPathGraph_iff_isTree_and_degree_le_two.mpr ⟨⟨hconn, hacyc⟩, hdeg⟩)
  · obtain ⟨u, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hacyc
    have hn : 2 < c.length := hc.three_le_length
    obtain ⟨f⟩ := (SimpleGraph.cycleGraph_isContained_iff hn).mpr ⟨u, c, hc, rfl⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hc.three_le_length
    have hdeg_cyc : ∀ i : Fin c.length, (SimpleGraph.cycleGraph c.length).degree i = 2 := by
      intro i
      let isoC : SimpleGraph.cycleGraph c.length ≃g SimpleGraph.cycleGraph (m + 3) :=
        { toEquiv := (Fin.castOrderIso hm).toEquiv
          map_rel_iff' := fun {a b} ↦ by
            change (SimpleGraph.cycleGraph (m + 3)).Adj (Fin.cast hm a) (Fin.cast hm b) ↔
              (SimpleGraph.cycleGraph c.length).Adj a b
            have hL : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (x y : Fin n₁),
                (SimpleGraph.cycleGraph n₂).Adj (Fin.cast h x) (Fin.cast h y) ↔
                  (SimpleGraph.cycleGraph n₁).Adj x y := by
              rintro n₁ _ rfl x y
              rfl
            exact hL hm a b }
      rw [← isoC.degree_eq i]
      exact SimpleGraph.cycleGraph_degree_three_le
    have hbij_nbr : ∀ i : Fin c.length,
        Function.Bijective (f.mapNeighborSet i) := fun i ↦ by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨(f.mapNeighborSet i).injective, ?_⟩
      rw [SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.card_neighborSet_eq_degree,
        hdeg_cyc i]
      exact le_antisymm (hdeg_cyc i ▸ f.degree_le i) (hdeg (f i))
    have hadj_range : ∀ {i : Fin c.length} {w : V},
        G.Adj (f i) w → ∃ j : Fin c.length, (SimpleGraph.cycleGraph c.length).Adj i j ∧ f j = w :=
      fun {i w} hadj ↦ by
        obtain ⟨j, hj⟩ := (hbij_nbr i).2 ⟨w, hadj⟩
        exact ⟨j.1, j.2, congrArg Subtype.val hj⟩
    have hreach_range : ∀ {a b : V}, G.Walk a b → a ∈ Set.range f → b ∈ Set.range f := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        rintro ⟨i, rfl⟩
        obtain ⟨j, _, hj⟩ := hadj_range hxy
        exact ih ⟨j, hj⟩
    have hsurj : Function.Surjective f := fun v ↦
      hreach_range (hconn (f ⟨0, by omega⟩) v).some ⟨⟨0, by omega⟩, rfl⟩
    let eqv : Fin c.length ≃ V := Equiv.ofBijective f ⟨f.injective, hsurj⟩
    refine .inr ⟨c.length, hc.three_le_length, ⟨Iso.symm ⟨eqv, fun {i j} ↦ ?_⟩⟩⟩
    refine ⟨fun hadj ↦ ?_, fun hadj ↦ f.toHom.map_adj hadj⟩
    obtain ⟨k, hjk, hk⟩ := hadj_range hadj
    rwa [← f.injective hk]

/-- The line graph of `pathGraph (n + 1)` is isomorphic to `pathGraph n`. -/
noncomputable def lineGraph_pathGraph_iso (n : ℕ) :
    (SimpleGraph.pathGraph (n + 1)).lineGraph ≃g SimpleGraph.pathGraph n := by
  let toEdge : Fin n → (SimpleGraph.pathGraph (n + 1)).edgeSet := fun i ↦
    ⟨s(i.castSucc, i.succ), by simp [SimpleGraph.pathGraph_adj]⟩
  have hinj : Function.Injective toEdge := fun i j hij ↦ by
    have h := congrArg Subtype.val hij
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (by simpa [Fin.ext_iff] using h1)
    · exfalso
      have h1' := congrArg Fin.val h1
      have h2' := congrArg Fin.val h2
      simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2'
      omega
  have hsurj : Function.Surjective toEdge := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at he
      rcases he with hab | hba
      · refine ⟨⟨a.1, by omega⟩, Subtype.ext ?_⟩
        rw [Sym2.eq_iff]
        left
        refine ⟨rfl, Fin.ext ?_⟩
        simp [hab]
      · refine ⟨⟨b.1, by omega⟩, Subtype.ext ?_⟩
        rw [Sym2.eq_iff]
        right
        refine ⟨rfl, Fin.ext ?_⟩
        simp [hba]
  let eqv := Equiv.ofBijective toEdge ⟨hinj, hsurj⟩
  refine Iso.symm ⟨eqv, fun {i j} ↦ ?_⟩
  change (SimpleGraph.pathGraph (n + 1)).lineGraph.Adj (toEdge i) (toEdge j) ↔
    (SimpleGraph.pathGraph n).Adj i j
  rw [SimpleGraph.lineGraph_adj_iff_exists, SimpleGraph.pathGraph_adj]
  constructor
  · rintro ⟨hne, v, hv1, hv2⟩
    have hij : i ≠ j := fun h ↦ hne (congrArg toEdge h)
    simp only [toEdge, Sym2.mem_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hv1 hv2
    omega
  · intro h
    have hij : i ≠ j := by intro h'; subst h'; omega
    refine ⟨hinj.ne hij, ?_⟩
    rcases h with hij1 | hji1
    · refine ⟨i.succ, ?_, ?_⟩
      · simp [toEdge]
      · change i.succ ∈ s(j.castSucc, j.succ)
        rw [Sym2.mem_iff]
        left; ext; simp [hij1]
    · refine ⟨j.succ, ?_, ?_⟩
      · change j.succ ∈ s(i.castSucc, i.succ)
        rw [Sym2.mem_iff]
        left; ext; simp [hji1]
      · simp [toEdge]

/-- The line graph of `cycleGraph n` (`n ≥ 3`) is isomorphic to `cycleGraph n`. -/
noncomputable def lineGraph_cycleGraph_iso {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).lineGraph ≃g SimpleGraph.cycleGraph n := by
  have : NeZero n := ⟨by omega⟩
  have h1lt : 1 < n := by omega
  have h1val : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt h1lt
  have hadj1 : ∀ i : Fin n, (SimpleGraph.cycleGraph n).Adj i (i + 1) := fun i ↦ by
    rw [SimpleGraph.cycleGraph_adj']
    right
    simp only [add_sub_cancel_left]
    exact h1val
  let toEdge : Fin n → (SimpleGraph.cycleGraph n).edgeSet :=
    fun i ↦ ⟨s(i, i + 1), hadj1 i⟩
  have hinj : Function.Injective toEdge := fun i j hij ↦ by
    have h := congrArg Subtype.val hij
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have h20 : (1 : Fin n) + 1 = 0 := by
        calc (1 : Fin n) + 1 = (j + 1) + 1 - j := by
              apply eq_sub_of_add_eq
              calc (1 : Fin n) + 1 + j = j + ((1 : Fin n) + 1) := add_comm _ j
                _ = j + 1 + 1 := (add_assoc j 1 1).symm
          _ = j - j := by rw [← h1, h2]
          _ = 0 := sub_self j
      have hv := congrArg Fin.val h20
      rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega : 2 < n), Fin.val_zero] at hv
      omega
  have hsurj : Function.Surjective toEdge := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.cycleGraph_adj'] at he
      rcases he with hab | hba
      · have h1 : a - b = 1 := Fin.ext (hab.trans h1val.symm)
        have ha : a = b + 1 := by
          calc a = (a - b) + b := (sub_add_cancel a b).symm
            _ = 1 + b := by rw [h1]
            _ = b + 1 := add_comm 1 b
        refine ⟨b, Subtype.ext ?_⟩
        change (toEdge b : Sym2 (Fin n)) = s(a, b)
        simp only [toEdge, ← ha, Sym2.eq_swap]
      · have h1 : b - a = 1 := Fin.ext (hba.trans h1val.symm)
        have hb : b = a + 1 := by
          calc b = (b - a) + a := (sub_add_cancel b a).symm
            _ = 1 + a := by rw [h1]
            _ = a + 1 := add_comm 1 a
        refine ⟨a, Subtype.ext ?_⟩
        change (toEdge a : Sym2 (Fin n)) = s(a, b)
        simp only [toEdge, ← hb]
  let eqv := Equiv.ofBijective toEdge ⟨hinj, hsurj⟩
  refine Iso.symm ⟨eqv, fun {i j} ↦ ?_⟩
  change (SimpleGraph.cycleGraph n).lineGraph.Adj (toEdge i) (toEdge j) ↔
    (SimpleGraph.cycleGraph n).Adj i j
  rw [SimpleGraph.lineGraph_adj_iff_exists, SimpleGraph.cycleGraph_adj']
  constructor
  · rintro ⟨hne, v, hv1, hv2⟩
    have hij : i ≠ j := fun h ↦ hne (congrArg toEdge h)
    simp only [toEdge, Sym2.mem_iff] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
    · exact absurd h hij
    · left; rw [h, add_sub_cancel_left]; exact h1val
    · right; rw [← h, add_sub_cancel_left]; exact h1val
    · exact absurd (add_right_cancel h) hij
  · intro h
    have hij : i ≠ j := by
      intro h'; subst h'
      rcases h with h1 | h1 <;> simp at h1
    refine ⟨hinj.ne hij, ?_⟩
    rcases h with hij1 | hji1
    · have h1 : i - j = 1 := Fin.ext (hij1.trans h1val.symm)
      have hi : i = j + 1 := by
        calc i = (i - j) + j := (sub_add_cancel i j).symm
          _ = 1 + j := by rw [h1]
          _ = j + 1 := add_comm 1 j
      refine ⟨i, ?_, ?_⟩ <;> simp [toEdge, hi]
    · have h1 : j - i = 1 := Fin.ext (hji1.trans h1val.symm)
      have hj : j = i + 1 := by
        calc j = (j - i) + i := (sub_add_cancel j i).symm
          _ = 1 + i := by rw [h1]
          _ = i + 1 := add_comm 1 i
      refine ⟨j, ?_, ?_⟩ <;> simp [toEdge, hj]

end StandardFamilies

/-! ### 3. Euler Circuits, Euler Paths, Parity Sets, Critical Edges, and Trailing Paths -/

section EulerAndTrailing

universe u v

variable {V : Type u} {W : Type v}

/-- `IsEulerianCircuitGraph G` holds when `G` is connected and admits a closed Eulerian walk. -/
def IsEulerianCircuitGraph (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∃ (u : V) (p : G.Walk u u), by classical exact p.IsEulerian

/-- Definitional expansion of `IsEulerianCircuitGraph`. -/
theorem isEulerianCircuitGraph_def (G : SimpleGraph V) :
    IsEulerianCircuitGraph G =
      (G.Connected ∧ ∃ (u : V) (p : G.Walk u u), by classical exact p.IsEulerian) := rfl

/-- Logical characterization of `IsEulerianCircuitGraph`. -/
@[simp, grind =]
theorem isEulerianCircuitGraph_iff [DecidableEq V] {G : SimpleGraph V} :
    IsEulerianCircuitGraph G ↔ G.Connected ∧ ∃ (u : V) (p : G.Walk u u), p.IsEulerian := by
  simp only [IsEulerianCircuitGraph]
  exact and_congr_right fun _ ↦
    exists₂_congr fun _ _ ↦ by convert Iff.rfl

/-- A finite graph has an Euler circuit if and only if it is connected and every vertex has even
degree. -/
theorem isEulerianCircuitGraph_iff_forall_even_degree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    IsEulerianCircuitGraph G ↔ G.Connected ∧ ∀ v : V, Even (G.degree v) := by
  classical
  rw [isEulerianCircuitGraph_iff]
  constructor
  · rintro ⟨hconn, hex⟩
    exact ⟨hconn, (exists_vertex_closed_isEulerian_iff.mp hex).2.2⟩
  · rintro ⟨hconn, heven⟩
    have : Nonempty V := hconn.nonempty
    exact ⟨hconn, exists_vertex_closed_isEulerian_iff.mpr ⟨‹_›, hconn.isActiveConnected, heven⟩⟩

/-- Isomorphism invariance of `IsEulerianCircuitGraph`. -/
theorem iso_isEulerianCircuitGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    IsEulerianCircuitGraph G ↔ IsEulerianCircuitGraph H := by
  classical
  simp only [isEulerianCircuitGraph_iff]
  refine and_congr f.connected_iff ⟨?_, ?_⟩
  · rintro ⟨u, p, hp⟩
    refine ⟨f u, p.map f.toHom, fun e he ↦ ?_⟩
    rw [Walk.edges_map]
    induction e using Sym2.ind with | _ a b =>
      obtain ⟨a₀, rfl⟩ := f.surjective a
      obtain ⟨b₀, rfl⟩ := f.surjective b
      have heG : s(a₀, b₀) ∈ G.edgeSet := f.map_adj_iff.mp he
      have hcnt := hp s(a₀, b₀) heG
      change List.count (Sym2.map (⇑f) s(a₀, b₀)) (List.map (Sym2.map (⇑f)) p.edges) = 1
      rwa [List.count_map_of_injective _ _ (Sym2.map.injective f.injective)]
  · rintro ⟨u, p, hp⟩
    refine ⟨f.symm u, p.map f.symm.toHom, fun e he ↦ ?_⟩
    rw [Walk.edges_map]
    induction e using Sym2.ind with | _ a b =>
      obtain ⟨a₀, rfl⟩ := f.symm.surjective a
      obtain ⟨b₀, rfl⟩ := f.symm.surjective b
      have heH : s(a₀, b₀) ∈ H.edgeSet := f.symm.map_adj_iff.mp he
      have hcnt := hp s(a₀, b₀) heH
      change List.count (Sym2.map (⇑f.symm) s(a₀, b₀))
        (List.map (Sym2.map (⇑f.symm)) p.edges) = 1
      rwa [List.count_map_of_injective _ _ (Sym2.map.injective f.symm.injective)]

/-- `HasEulerPath G` holds when `G` is connected and admits an open Eulerian trail between two
distinct vertices `u ≠ v` (Euler circuits are not Euler paths). -/
def HasEulerPath (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∃ (u v : V), u ≠ v ∧ ∃ p : G.Walk u v, by classical exact p.IsEulerian

/-- Definitional expansion of `HasEulerPath`. -/
theorem hasEulerPath_def (G : SimpleGraph V) :
    HasEulerPath G =
      (G.Connected ∧ ∃ (u v : V), u ≠ v ∧ ∃ p : G.Walk u v, by classical exact p.IsEulerian) :=
  rfl

/-- Logical characterization of `HasEulerPath`. -/
@[simp, grind =]
theorem hasEulerPath_iff [DecidableEq V] {G : SimpleGraph V} :
    HasEulerPath G ↔ G.Connected ∧ ∃ (u v : V), u ≠ v ∧ ∃ p : G.Walk u v, p.IsEulerian := by
  simp only [HasEulerPath]
  exact and_congr_right fun _ ↦ exists₂_congr fun _ _ ↦
    and_congr_right fun _ ↦ exists_congr fun _ ↦ by convert Iff.rfl

/-- Isomorphism invariance of `HasEulerPath`. -/
theorem iso_hasEulerPath_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    HasEulerPath G ↔ HasEulerPath H := by
  classical
  simp only [hasEulerPath_iff]
  refine and_congr f.connected_iff ⟨?_, ?_⟩
  · rintro ⟨u, v, huv, p, hp⟩
    refine ⟨f u, f v, f.injective.ne huv, p.map f.toHom, fun e he ↦ ?_⟩
    rw [Walk.edges_map]
    induction e using Sym2.ind with | _ a b =>
      obtain ⟨a₀, rfl⟩ := f.surjective a
      obtain ⟨b₀, rfl⟩ := f.surjective b
      have heG : s(a₀, b₀) ∈ G.edgeSet := f.map_adj_iff.mp he
      have hcnt := hp s(a₀, b₀) heG
      change List.count (Sym2.map (⇑f) s(a₀, b₀)) (List.map (Sym2.map (⇑f)) p.edges) = 1
      rwa [List.count_map_of_injective _ _ (Sym2.map.injective f.injective)]
  · rintro ⟨u, v, huv, p, hp⟩
    refine ⟨f.symm u, f.symm v, f.symm.injective.ne huv, p.map f.symm.toHom, fun e he ↦ ?_⟩
    rw [Walk.edges_map]
    induction e using Sym2.ind with | _ a b =>
      obtain ⟨a₀, rfl⟩ := f.symm.surjective a
      obtain ⟨b₀, rfl⟩ := f.symm.surjective b
      have heH : s(a₀, b₀) ∈ H.edgeSet := f.symm.map_adj_iff.mp he
      have hcnt := hp s(a₀, b₀) heH
      change List.count (Sym2.map (⇑f.symm) s(a₀, b₀))
        (List.map (Sym2.map (⇑f.symm)) p.edges) = 1
      rwa [List.count_map_of_injective _ _ (Sym2.map.injective f.symm.injective)]

/-- Open neighborhood union `N_G(S) = ⋃ v ∈ S, N_G(v)`. -/
def neighborUnion (G : SimpleGraph V) (S : Set V) : Set V :=
  ⋃ v ∈ S, G.neighborSet v

/-- Definitional expansion of `neighborUnion`. -/
theorem neighborUnion_def (G : SimpleGraph V) (S : Set V) :
    neighborUnion G S = ⋃ v ∈ S, G.neighborSet v := rfl

/-- Membership characterization for `neighborUnion`. -/
@[simp, grind =]
theorem mem_neighborUnion_iff {G : SimpleGraph V} {S : Set V} {w : V} :
    w ∈ neighborUnion G S ↔ ∃ v ∈ S, G.Adj v w := by
  simp [neighborUnion]

/-- The finset `ov(G)` of odd-degree vertices of `G`. -/
def oddVertices (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v ↦ Odd (G.degree v)

/-- Definitional expansion of `oddVertices`. -/
theorem oddVertices_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    oddVertices G = Finset.univ.filter fun v ↦ Odd (G.degree v) := rfl

/-- Membership characterization for `oddVertices`. -/
@[simp, grind =]
theorem mem_oddVertices_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} :
    v ∈ oddVertices G ↔ Odd (G.degree v) := by
  simp [oddVertices]

/-- The finset `ev(G)` of even-degree vertices of `G`. -/
def evenVertices (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v ↦ Even (G.degree v)

/-- Definitional expansion of `evenVertices`. -/
theorem evenVertices_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    evenVertices G = Finset.univ.filter fun v ↦ Even (G.degree v) := rfl

/-- Membership characterization for `evenVertices`. -/
@[simp, grind =]
theorem mem_evenVertices_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} :
    v ∈ evenVertices G ↔ Even (G.degree v) := by
  simp [evenVertices]

/-- A finite graph has an Euler path if and only if it is connected and has exactly two
odd-degree vertices. -/
theorem hasEulerPath_iff_card_oddVertices_eq_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    HasEulerPath G ↔ G.Connected ∧ (oddVertices G).card = 2 := by
  classical
  rw [hasEulerPath_iff]
  refine and_congr_right fun hconn ↦ ⟨?_, ?_⟩
  · rintro ⟨u, v, huv, p, hp⟩
    have hset : oddVertices G = {u, v} := by
      ext w
      simp only [mem_oddVertices_iff, Finset.mem_insert, Finset.mem_singleton,
        ← Nat.not_even_iff_odd, hp.even_degree_iff]
      tauto
    rw [hset, Finset.card_pair huv]
  · intro hcard
    obtain ⟨u, v, huv, hpair⟩ := Finset.card_eq_two.mp hcard
    have hset : {w : V | Odd (G.degree w)} = {u, v} := by
      ext w
      have hw : w ∈ oddVertices G ↔ w ∈ ({u, v} : Finset V) := by rw [hpair]
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hw
    obtain ⟨p, hp⟩ := (exists_open_isEulerian_iff huv).mpr ⟨hconn.isActiveConnected, hset⟩
    exact ⟨u, v, huv, p, hp⟩

/-- An edge `e ∈ G.edgeSet` is **critical** if its endpoints have opposite degree parities. -/
def IsCriticalEdge (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ ∃ u v : V, e = s(u, v) ∧ (Odd (G.degree u) ↔ Even (G.degree v))

/-- Definitional expansion of `IsCriticalEdge`. -/
theorem isCriticalEdge_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (e : Sym2 V) :
    IsCriticalEdge G e =
      (e ∈ G.edgeSet ∧ ∃ u v : V, e = s(u, v) ∧ (Odd (G.degree u) ↔ Even (G.degree v))) := rfl

private lemma odd_iff_even_symm {a b : ℕ} :
    (Odd a ↔ Even b) ↔ (Odd b ↔ Even a) := by
  simp only [← Nat.not_even_iff_odd]
  tauto

/-- Characterization of `IsCriticalEdge` on a pair `s(u, v)`. -/
@[simp, grind =]
theorem isCriticalEdge_mk_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    IsCriticalEdge G s(u, v) ↔ G.Adj u v ∧ (Odd (G.degree u) ↔ Even (G.degree v)) := by
  refine ⟨fun ⟨hadj, a, b, heq, hpar⟩ ↦ ⟨hadj, ?_⟩,
    fun ⟨hadj, hpar⟩ ↦ ⟨hadj, u, v, rfl, hpar⟩⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hpar
  · exact odd_iff_even_symm.mp hpar

/-- Decidability of `IsCriticalEdge G`. -/
instance instDecidablePredIsCriticalEdge [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidablePred (IsCriticalEdge G) := fun e ↦
  let p : Sym2 V → Prop := fun e' ↦ e' ∈ G.edgeSet ∧
    Sym2.lift ⟨fun u v ↦ (Odd (G.degree u) ↔ Even (G.degree v)),
      fun _ _ ↦ propext (by simp only [← Nat.not_even_iff_odd]; tauto)⟩ e'
  let instDec : Decidable (p e) :=
    Quot.recOnSubsingleton e fun (a, b) ↦
      inferInstanceAs (Decidable (s(a, b) ∈ G.edgeSet ∧ (Odd (G.degree a) ↔ Even (G.degree b))))
  have hiff : p e ↔ IsCriticalEdge G e := by
    induction e using Sym2.ind with | _ a b =>
      simp [p]
  let _ : Decidable (p e) := instDec
  decidable_of_iff (p e) hiff

/-- An edge `e ∈ G.edgeSet` is **non-critical** if its endpoints have the same degree parity. -/
def IsNonCriticalEdge (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ ¬ IsCriticalEdge G e

/-- Definitional expansion of `IsNonCriticalEdge`. -/
theorem isNonCriticalEdge_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (e : Sym2 V) :
    IsNonCriticalEdge G e = (e ∈ G.edgeSet ∧ ¬ IsCriticalEdge G e) := rfl

/-- Decidability of `IsNonCriticalEdge G`. -/
instance instDecidablePredIsNonCriticalEdge [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidablePred (IsNonCriticalEdge G) := fun e ↦
  inferInstanceAs (Decidable (e ∈ G.edgeSet ∧ ¬ IsCriticalEdge G e))

/-- Characterization of `IsNonCriticalEdge` on a pair `s(u, v)`. -/
@[simp, grind =]
theorem isNonCriticalEdge_mk_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    IsNonCriticalEdge G s(u, v) ↔ G.Adj u v ∧ (Odd (G.degree u) ↔ Odd (G.degree v)) := by
  simp only [IsNonCriticalEdge, mem_edgeSet, isCriticalEdge_mk_iff, not_and,
    ← Nat.not_even_iff_odd]
  tauto

/-- The finset of critical edges of `G`. -/
def criticalEdges (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    Finset (Sym2 V) :=
  G.edgeFinset.filter (IsCriticalEdge G)

/-- Definitional expansion of `criticalEdges`. -/
theorem criticalEdges_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    criticalEdges G = G.edgeFinset.filter (IsCriticalEdge G) := rfl

/-- Membership characterization for `criticalEdges`. -/
@[simp, grind =]
theorem mem_criticalEdges_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {e : Sym2 V} :
    e ∈ criticalEdges G ↔ IsCriticalEdge G e := by
  simp only [criticalEdges, Finset.mem_filter, mem_edgeFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- The finset of non-critical edges of `G`. -/
def nonCriticalEdges (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    Finset (Sym2 V) :=
  G.edgeFinset.filter (IsNonCriticalEdge G)

/-- Definitional expansion of `nonCriticalEdges`. -/
theorem nonCriticalEdges_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    nonCriticalEdges G = G.edgeFinset.filter (IsNonCriticalEdge G) := rfl

/-- Membership characterization for `nonCriticalEdges`. -/
@[simp, grind =]
theorem mem_nonCriticalEdges_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {e : Sym2 V} :
    e ∈ nonCriticalEdges G ↔ IsNonCriticalEdge G e := by
  simp only [nonCriticalEdges, Finset.mem_filter, mem_edgeFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Predicate for a walk `p : G.Walk u v` to be a **trailing path** (`def:trailing-path`):
a simple path of length `≥ 1` starting at a degree-`1` vertex `u`, whose internal vertices all
have degree `2`, and ending at a vertex `v` of even degree `≥ 4`. -/
def IsTrailingPath (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] {u v : V}
    (p : G.Walk u v) : Prop :=
  p.IsPath ∧ 1 ≤ p.length ∧ G.degree u = 1 ∧
    (∀ i, 0 < i → i < p.length → G.degree (p.getVert i) = 2) ∧
    4 ≤ G.degree v ∧ Even (G.degree v)

/-- Definitional expansion of `IsTrailingPath`. -/
theorem isTrailingPath_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] {u v : V}
    (p : G.Walk u v) :
    IsTrailingPath G p =
      (p.IsPath ∧ 1 ≤ p.length ∧ G.degree u = 1 ∧
        (∀ i, 0 < i → i < p.length → G.degree (p.getVert i) = 2) ∧
        4 ≤ G.degree v ∧ Even (G.degree v)) := rfl

/-- Bundled trailing path structure in `G`. -/
structure TrailingPath (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] where
  /-- Start vertex of degree `1`. -/
  startVert : V
  /-- End vertex of even degree `≥ 4`. -/
  endVert : V
  /-- Underlying simple path walk from `startVert` to `endVert`. -/
  walk : G.Walk startVert endVert
  /-- Proof that `walk` satisfies the trailing path conditions. -/
  isTrailing : IsTrailingPath G walk

private lemma trailingPath_getVert_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v₁ v₂ : V} {p₁ : G.Walk u v₁} {p₂ : G.Walk u v₂}
    (hp₁ : IsTrailingPath G p₁) (hp₂ : IsTrailingPath G p₂) :
    ∀ i, i ≤ p₁.length → i ≤ p₂.length → p₁.getVert i = p₂.getVert i := by
  intro i
  induction i using Nat.strong_induction_on with | ind i ih =>
    intro hi₁ hi₂
    rcases i with _ | _ | k
    · simp
    · have h1 := p₁.adj_getVert_succ (by omega : 0 < p₁.length)
      have h2 := p₂.adj_getVert_succ (by omega : 0 < p₂.length)
      simp only [Walk.getVert_zero] at h1 h2
      obtain ⟨_, -, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hp₁.2.2.1
      exact (huniq _ h1).trans (huniq _ h2).symm
    · have hk1 : p₁.getVert (k + 1) = p₂.getVert (k + 1) := ih (k + 1) (by omega)
        (by omega) (by omega)
      have hk0 : p₁.getVert k = p₂.getVert k := ih k (by omega) (by omega) (by omega)
      have hadj1_prev : G.Adj (p₁.getVert (k + 1)) (p₁.getVert k) :=
        (p₁.adj_getVert_succ (by omega : k < p₁.length)).symm
      have hadj1_next : G.Adj (p₁.getVert (k + 1)) (p₁.getVert (k + 2)) :=
        p₁.adj_getVert_succ (by omega : k + 1 < p₁.length)
      have hadj2_next : G.Adj (p₁.getVert (k + 1)) (p₂.getVert (k + 2)) :=
        hk1 ▸ p₂.adj_getVert_succ (by omega : k + 1 < p₂.length)
      have hne1 : p₁.getVert k ≠ p₁.getVert (k + 2) := fun heq ↦ by
        have := hp₁.1.getVert_injOn (by omega : k ≤ p₁.length) hi₁ heq
        omega
      have hne2 : p₁.getVert k ≠ p₂.getVert (k + 2) := fun heq ↦ by
        have h' : p₂.getVert k = p₂.getVert (k + 2) := hk0.symm.trans heq
        have := hp₂.1.getVert_injOn (by omega : k ≤ p₂.length) hi₂ h'
        omega
      have hdeg2 : G.degree (p₁.getVert (k + 1)) = 2 :=
        hp₁.2.2.2.1 (k + 1) (by omega) (by omega)
      classical
      have hpair : G.neighborFinset (p₁.getVert (k + 1)) = {p₁.getVert k, p₁.getVert (k + 2)} :=
        (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨(mem_neighborFinset _ _ _).mpr hadj1_prev,
            Finset.singleton_subset_iff.mpr ((mem_neighborFinset _ _ _).mpr hadj1_next)⟩)
          (by rw [card_neighborFinset_eq_degree, hdeg2, Finset.card_pair hne1])).symm
      have hmem : p₂.getVert (k + 2) ∈ G.neighborFinset (p₁.getVert (k + 1)) :=
        (mem_neighborFinset _ _ _).mpr hadj2_next
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact (hmem.resolve_left hne2.symm).symm

/-- Any two trailing paths starting at the same vertex have the same length, end vertex, and
walk. -/
theorem isTrailingPath_unique [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v₁ v₂ : V} {p₁ : G.Walk u v₁} {p₂ : G.Walk u v₂}
    (hp₁ : IsTrailingPath G p₁) (hp₂ : IsTrailingPath G p₂) :
    v₁ = v₂ ∧ HEq p₁ p₂ := by
  have hlen : p₁.length = p₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hv := trailingPath_getVert_eq hp₁ hp₂ p₁.length le_rfl hlt.le
      rw [Walk.getVert_length] at hv
      have h4 := hp₁.2.2.2.2.1
      have h2 := hp₂.2.2.2.1 p₁.length hp₁.2.1 hlt
      rw [← hv] at h2
      omega
    · have hv := trailingPath_getVert_eq hp₁ hp₂ p₂.length hgt.le le_rfl
      rw [Walk.getVert_length] at hv
      have h4 := hp₂.2.2.2.2.1
      have h2 := hp₁.2.2.2.1 p₂.length hp₂.2.1 hgt
      rw [hv] at h2
      omega
  have hv : v₁ = v₂ := by
    have := trailingPath_getVert_eq hp₁ hp₂ p₁.length le_rfl hlen.le
    rw [Walk.getVert_length, hlen, Walk.getVert_length] at this
    exact this
  subst hv
  refine ⟨rfl, heq_of_eq (Walk.ext_support ?_)⟩
  refine List.ext_getElem (by simpa [Walk.length_support] using hlen) fun i hi₁ hi₂ ↦ ?_
  rw [Walk.support_getElem_eq_getVert, Walk.support_getElem_eq_getVert]
  rw [Walk.length_support] at hi₁ hi₂
  exact trailingPath_getVert_eq hp₁ hp₂ i (by omega) (by omega)

/-- Two `TrailingPath`s with the same `startVert` are equal. -/
theorem TrailingPath.ext_start [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {t₁ t₂ : TrailingPath G} (h : t₁.startVert = t₂.startVert) : t₁ = t₂ := by
  cases t₁ with | mk s₁ e₁ w₁ h₁ =>
  cases t₂ with | mk s₂ e₂ w₂ h₂ =>
  dsimp at h
  subst h
  obtain ⟨rfl, hw⟩ := isTrailingPath_unique h₁ h₂
  cases eq_of_heq hw
  rfl

/-- Predicate stating that `u` is the start vertex of a trailing path in `G`. -/
def HasTrailingPathAt (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (u : V) : Prop :=
  ∃ (v : V) (p : G.Walk u v), IsTrailingPath G p

/-- Definitional expansion of `HasTrailingPathAt`. -/
theorem hasTrailingPathAt_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (u : V) :
    HasTrailingPathAt G u = ∃ (v : V) (p : G.Walk u v), IsTrailingPath G p := rfl

/-- The finset of start vertices admitting a trailing path in `G`, canonically counting the
distinct trailing paths of `G`. -/
noncomputable def trailingPathStarts (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    Finset V := by
  classical exact Finset.univ.filter (HasTrailingPathAt G)

/-- Membership characterization for `trailingPathStarts`. -/
@[simp, grind =]
theorem mem_trailingPathStarts_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} :
    u ∈ trailingPathStarts G ↔ HasTrailingPathAt G u := by
  classical
  simp [trailingPathStarts]

end EulerAndTrailing

/-! ### 4. Maximum Degree Growth Definitions -/

section MaxDegreeGrowth

universe u v

variable {V : Type u} {W : Type v}

/-- A finite graph `G` is **prolific** (`G ∈ 𝒢`) if it is connected, has maximum degree at
least `3`, and has at least `4` edges. -/
def IsProlific (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ 3 ≤ G.maxDegree ∧ 4 ≤ G.edgeFinset.card

/-- Definitional expansion of `IsProlific`. -/
theorem isProlific_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    IsProlific G = (G.Connected ∧ 3 ≤ G.maxDegree ∧ 4 ≤ G.edgeFinset.card) := rfl

/-- Logical characterization of `IsProlific`. -/
@[simp, grind =]
theorem isProlific_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsProlific G ↔ G.Connected ∧ 3 ≤ G.maxDegree ∧ 4 ≤ G.edgeFinset.card := Iff.rfl

/-- Isomorphism invariance of `IsProlific`. -/
theorem iso_isProlific_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H) :
    IsProlific G ↔ IsProlific H := by
  simp only [IsProlific, f.connected_iff, f.maxDegree_eq, f.card_edgeFinset_eq]

/-- A finite graph is prolific if and only if it is connected and not isomorphic to a path,
cycle, or claw (`K_{1,3}`). -/
theorem isProlific_iff_connected_and_not_path_cycle_claw [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    IsProlific G ↔ G.Connected ∧ ¬ IsPathGraph G ∧ ¬ IsCycleGraph G ∧ ¬ IsClawGraph G := by
  classical
  refine ⟨fun ⟨hconn, hdeg, hedge⟩ ↦ ⟨hconn, ?_, ?_, ?_⟩,
    fun ⟨hconn, hnpath, hncycle, hnclaw⟩ ↦ ⟨hconn, ?_, ?_⟩⟩
  · rintro ⟨n, hn, ⟨e⟩⟩
    have hle : G.maxDegree ≤ 2 := G.maxDegree_le_of_forall_degree_le _ fun v ↦ by
      rw [← e.degree_eq v]
      exact degree_pathGraph_le_two n (e v)
    omega
  · rintro ⟨n, hn, ⟨e⟩⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hle : G.maxDegree ≤ 2 := G.maxDegree_le_of_forall_degree_le _ fun v ↦ by
      rw [← e.degree_eq v, SimpleGraph.cycleGraph_degree_three_le]
    omega
  · rintro ⟨e⟩
    have hcard := e.card_edgeFinset_eq
    rw [SimpleGraph.card_edgeFinset_clawGraph] at hcard
    omega
  · by_contra hlt
    have hdeg_le : ∀ v : V, G.degree v ≤ 2 := fun v ↦ (G.degree_le_maxDegree v).trans (by omega)
    rcases isPathGraph_or_isCycleGraph_of_degree_le_two hconn hdeg_le with h | h
    · exact hnpath h
    · exact hncycle h
  · have h3 : 3 ≤ G.maxDegree := by
      by_contra hlt
      have hdeg_le : ∀ v : V, G.degree v ≤ 2 := fun v ↦ (G.degree_le_maxDegree v).trans (by omega)
      rcases isPathGraph_or_isCycleGraph_of_degree_le_two hconn hdeg_le with h | h
      · exact hnpath h
      · exact hncycle h
    by_contra hedge_lt
    have : Nonempty V := hconn.nonempty
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have hv_le : G.degree v ≤ G.edgeFinset.card := G.degree_le_card_edgeFinset v
    have hdeg_v : G.degree v = 3 := by omega
    have hedge_eq : G.edgeFinset.card = 3 := by omega
    have hcard_le : Fintype.card V ≤ 4 := by
      have := hconn.card_vert_le_card_edgeSet_add_one
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        SimpleGraph.card_edgeSet, hedge_eq] at this
      exact this
    have hcard_ge : 4 ≤ Fintype.card V := by
      have := G.degree_lt_card_verts v
      omega
    have hcard_eq : Fintype.card V = 4 := by omega
    have htree : G.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        SimpleGraph.card_edgeSet, hedge_eq, hcard_eq]⟩
    have huniv : G.IsUniversal v := (G.degree_eq_card_sub_one v).mp (by omega)
    have hstar : G = SimpleGraph.starGraph v :=
      SimpleGraph.eq_starGraph_of_isUniversal_of_cliqueFree_three huniv
        htree.isAcyclic.cliqueFree_three
    let eqv : {w : V // w ≠ v} ≃ Fin 3 := Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard_eq])
    let iso : G ≃g SimpleGraph.clawGraph 3 :=
      { toFun := fun w ↦ if hw : w = v then none else some (eqv ⟨w, hw⟩)
        invFun := fun
          | none => v
          | some i => (eqv.symm i).1
        left_inv := fun w ↦ by by_cases hw : w = v <;> simp [hw]
        right_inv := fun
          | none => by simp
          | some i => by simp [(eqv.symm i).2]
        map_rel_iff' := fun {a b} ↦ by
          change (SimpleGraph.clawGraph 3).Adj
              (if ha : a = v then none else some (eqv ⟨a, ha⟩))
              (if hb : b = v then none else some (eqv ⟨b, hb⟩)) ↔ G.Adj a b
          rw [hstar, SimpleGraph.starGraph_adj, SimpleGraph.clawGraph_adj]
          by_cases ha : a = v <;> by_cases hb : b = v
          · simp [ha, hb]
          · simp [ha, hb, Ne.symm]
          · simp [ha, hb]
          · simp [ha, hb, eqv.injective.eq_iff] }
    exact hnclaw ⟨iso⟩

/-- A graph satisfies the **Maximum Degree Growth Property (MDGP)** when
`Δ(L(G)) = 2 * Δ(G) - 2` in `ℤ` (avoiding `ℕ` truncated subtraction at `Δ(G) = 0`). -/
def SatisfiesMDGP (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : Prop :=
  (G.lineGraph.maxDegree : ℤ) = 2 * (G.maxDegree : ℤ) - 2

/-- Definitional expansion of `SatisfiesMDGP`. -/
theorem satisfiesMDGP_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    SatisfiesMDGP G = ((G.lineGraph.maxDegree : ℤ) = 2 * (G.maxDegree : ℤ) - 2) := rfl

/-- Characterization of `SatisfiesMDGP` in `ℕ`. -/
theorem satisfiesMDGP_iff_add_two [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    SatisfiesMDGP G ↔ G.lineGraph.maxDegree + 2 = 2 * G.maxDegree := by
  rw [SatisfiesMDGP]
  omega

/-- Isomorphism invariance of `SatisfiesMDGP`. -/
theorem iso_satisfiesMDGP_iff [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ≃g H) :
    SatisfiesMDGP G ↔ SatisfiesMDGP H := by
  classical
  simp only [SatisfiesMDGP]
  rw [f.maxDegree_eq, f.lineGraph.maxDegree_eq]

/-- `IsMDGPIndexBound G K` holds when for all `k ≥ K + 1`,
`Δ(L^k(G)) = 2 * Δ(L^{k-1}(G)) - 2` in `ℤ`. -/
def IsMDGPIndexBound (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (K : ℕ) : Prop :=
  ∀ k ≥ K + 1,
    ((iterLineGraph G k).maxDegree : ℤ) = 2 * ((iterLineGraph G (k - 1)).maxDegree : ℤ) - 2

/-- Definitional expansion of `IsMDGPIndexBound`. -/
theorem isMDGPIndexBound_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (K : ℕ) :
    IsMDGPIndexBound G K =
      (∀ k ≥ K + 1,
        ((iterLineGraph G k).maxDegree : ℤ) =
          2 * ((iterLineGraph G (k - 1)).maxDegree : ℤ) - 2) := rfl

/-- Equivalence between `IsMDGPIndexBound G K` and `∀ k ≥ K, SatisfiesMDGP (iterLineGraph G k)`. -/
theorem isMDGPIndexBound_iff_forall_satisfiesMDGP [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {K : ℕ} :
    IsMDGPIndexBound G K ↔ ∀ k ≥ K, SatisfiesMDGP (iterLineGraph G k) := by
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · have h' := h (k + 1) (by omega)
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub] at h'
    have hiso : (iterLineGraph G (k + 1)).maxDegree = (iterLineGraph G k).lineGraph.maxDegree :=
      (iterLineGraphSuccIso G k).maxDegree_eq
    rw [SatisfiesMDGP, ← hiso]
    exact h'
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    have h' := h k' (by omega)
    rw [SatisfiesMDGP] at h'
    have hiso : (iterLineGraph G (k' + 1)).maxDegree = (iterLineGraph G k').lineGraph.maxDegree :=
      (iterLineGraphSuccIso G k').maxDegree_eq
    have hsub : k' + 1 - 1 = k' := by omega
    rw [hsub, hiso]
    exact h'

/-- Monotonicity of `IsMDGPIndexBound` in `K`. -/
theorem IsMDGPIndexBound.mono [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {K₁ K₂ : ℕ} (h : IsMDGPIndexBound G K₁) (hle : K₁ ≤ K₂) :
    IsMDGPIndexBound G K₂ :=
  fun k hk ↦ h k (by omega)

/-- Isomorphism invariance of `IsMDGPIndexBound`. -/
theorem iso_isMDGPIndexBound_iff [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ≃g H) (K : ℕ) :
    IsMDGPIndexBound G K ↔ IsMDGPIndexBound H K := by
  simp only [IsMDGPIndexBound]
  exact forall₂_congr fun k _ ↦ by
    rw [(isoIterLineGraph f k).maxDegree_eq, (isoIterLineGraph f (k - 1)).maxDegree_eq]

/-- The **Maximum Degree Growth Property Index** `mdgpi G`: the smallest `K : ℕ` such that
`Δ(L^k(G)) = 2 * Δ(L^{k-1}(G)) - 2` for all `k ≥ K + 1`. -/
noncomputable def mdgpi (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    ℕ :=
  sInf {K : ℕ | IsMDGPIndexBound G K}

/-- Definitional expansion of `mdgpi`. -/
theorem mdgpi_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    mdgpi G = sInf {K : ℕ | IsMDGPIndexBound G K} := rfl

/-- When an MDGP index bound exists, `mdgpi G` itself is an MDGP index bound. -/
theorem isMDGPIndexBound_mdgpi [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : ∃ K, IsMDGPIndexBound G K) :
    IsMDGPIndexBound G (mdgpi G) :=
  Nat.sInf_mem (s := {K : ℕ | IsMDGPIndexBound G K}) h

/-- Characterization of `mdgpi G ≤ K` when an MDGP index bound exists. -/
theorem mdgpi_le_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : ∃ K, IsMDGPIndexBound G K) {K : ℕ} :
    mdgpi G ≤ K ↔ IsMDGPIndexBound G K :=
  ⟨fun hle ↦ (isMDGPIndexBound_mdgpi h).mono hle, fun hK ↦ Nat.sInf_le hK⟩

/-- Isomorphism invariance of `mdgpi`. -/
theorem iso_mdgpi_eq [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ≃g H) :
    mdgpi G = mdgpi H := by
  simp only [mdgpi]
  congr 1; ext K
  exact iso_isMDGPIndexBound_iff f K

/-- A vertex `v` is a **Δ-vertex** of `G` when `G.degree v = G.maxDegree`. -/
def IsDeltaVertex (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) : Prop :=
  G.degree v = G.maxDegree

/-- Definitional expansion of `IsDeltaVertex`. -/
theorem isDeltaVertex_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    IsDeltaVertex G v = (G.degree v = G.maxDegree) := rfl

/-- A vertex `v` is a **(Δ - 1)-vertex** of `G` when `G.degree v + 1 = G.maxDegree`. -/
def IsDeltaPredVertex (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) : Prop :=
  G.degree v + 1 = G.maxDegree

/-- Definitional expansion of `IsDeltaPredVertex`. -/
theorem isDeltaPredVertex_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    IsDeltaPredVertex G v = (G.degree v + 1 = G.maxDegree) := rfl

/-- Isomorphism invariance of `IsDeltaVertex`. -/
theorem iso_isDeltaVertex_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H) (v : V) :
    IsDeltaVertex G v ↔ IsDeltaVertex H (f v) := by
  simp [IsDeltaVertex, f.degree_eq, f.maxDegree_eq]

/-- Isomorphism invariance of `IsDeltaPredVertex`. -/
theorem iso_isDeltaPredVertex_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H) (v : V) :
    IsDeltaPredVertex G v ↔ IsDeltaPredVertex H (f v) := by
  simp [IsDeltaPredVertex, f.degree_eq, f.maxDegree_eq]

/-- `G` has a **Δ-cycle** if there is a simple cycle in `G` whose vertices all have degree
`G.maxDegree`. -/
def HasDeltaCycle (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ ∀ v ∈ c.support, G.degree v = G.maxDegree

/-- Definitional expansion of `HasDeltaCycle`. -/
theorem hasDeltaCycle_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    HasDeltaCycle G =
      (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ ∀ v ∈ c.support, G.degree v = G.maxDegree) := rfl

/-- `G` has a **Δ-triangle** if there is a simple cycle of length `3` in `G` whose vertices all
have degree `G.maxDegree`. -/
def HasDeltaTriangle (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = 3 ∧ ∀ v ∈ c.support, G.degree v = G.maxDegree

/-- Definitional expansion of `HasDeltaTriangle`. -/
theorem hasDeltaTriangle_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    HasDeltaTriangle G =
      (∃ (u : V) (c : G.Walk u u),
        c.IsCycle ∧ c.length = 3 ∧ ∀ v ∈ c.support, G.degree v = G.maxDegree) := rfl

/-- Every Δ-triangle gives a Δ-cycle. -/
theorem HasDeltaTriangle.hasDeltaCycle [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : HasDeltaTriangle G) : HasDeltaCycle G :=
  let ⟨u, c, hc, _, hdeg⟩ := h
  ⟨u, c, hc, hdeg⟩

/-- A graph has a Δ-triangle if and only if it contains three pairwise adjacent vertices of
degree `G.maxDegree`. -/
theorem hasDeltaTriangle_iff_exists_triple [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    HasDeltaTriangle G ↔
      ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
        G.degree a = G.maxDegree ∧ G.degree b = G.maxDegree ∧ G.degree c = G.maxDegree := by
  classical
  constructor
  · rintro ⟨u, c, _, hlen, hdeg⟩
    refine ⟨c.getVert 0, c.getVert 1, c.getVert 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact c.adj_getVert_succ (by omega)
    · exact c.adj_getVert_succ (by omega)
    · have h3 := c.adj_getVert_succ (by omega : 2 < c.length)
      have hlast : c.getVert 3 = c.getVert 0 := by
        rw [← hlen, Walk.getVert_length, Walk.getVert_zero]
      rwa [hlast] at h3
    · exact hdeg _ (c.getVert_mem_support 0)
    · exact hdeg _ (c.getVert_mem_support 1)
    · exact hdeg _ (c.getVert_mem_support 2)
  · rintro ⟨a, b, c, hab, hbc, hca, ha, hb, hc⟩
    let w : G.Walk a a := .cons hab (.cons hbc (.cons hca .nil))
    have hw_cyc : w.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨?_, ?_⟩
      · simp [hab.ne, hbc.ne, hca.ne, Ne.symm]
      · simp [hab.ne, hbc.ne, hca.ne, Ne.symm]
    refine ⟨a, w, hw_cyc, rfl, fun v hv ↦ ?_⟩
    simp only [w, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact ha

/-- Isomorphism invariance of `HasDeltaCycle`. -/
theorem iso_hasDeltaCycle_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H) :
    HasDeltaCycle G ↔ HasDeltaCycle H := by
  refine ⟨fun ⟨u, c, hc, hdeg⟩ ↦ ⟨f u, c.map f.toHom, hc.map f.injective, fun v hv ↦ ?_⟩,
    fun ⟨u, c, hc, hdeg⟩ ↦ ⟨f.symm u, c.map f.symm.toHom, hc.map f.symm.injective, fun v hv ↦ ?_⟩⟩
  · rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    change H.degree (f w) = H.maxDegree
    rw [f.degree_eq, ← f.maxDegree_eq]
    exact hdeg w hw
  · rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    change G.degree (f.symm w) = G.maxDegree
    rw [f.symm.degree_eq, f.maxDegree_eq]
    exact hdeg w hw

/-- Isomorphism invariance of `HasDeltaTriangle`. -/
theorem iso_hasDeltaTriangle_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H) :
    HasDeltaTriangle G ↔ HasDeltaTriangle H := by
  simp only [hasDeltaTriangle_iff_exists_triple]
  refine ⟨fun ⟨a, b, c, hab, hbc, hca, ha, hb, hc⟩ ↦
      ⟨f a, f b, f c, f.map_adj_iff.mpr hab, f.map_adj_iff.mpr hbc, f.map_adj_iff.mpr hca,
        by simp [f.degree_eq, ← f.maxDegree_eq, ha],
        by simp [f.degree_eq, ← f.maxDegree_eq, hb],
        by simp [f.degree_eq, ← f.maxDegree_eq, hc]⟩,
    fun ⟨a, b, c, hab, hbc, hca, ha, hb, hc⟩ ↦
      ⟨f.symm a, f.symm b, f.symm c, f.symm.map_adj_iff.mpr hab, f.symm.map_adj_iff.mpr hbc,
        f.symm.map_adj_iff.mpr hca,
        by simp [f.symm.degree_eq, f.maxDegree_eq, ha],
        by simp [f.symm.degree_eq, f.maxDegree_eq, hb],
        by simp [f.symm.degree_eq, f.maxDegree_eq, hc]⟩⟩

/-- The **degree growth constant** `dgc(G) : ℚ`, satisfying
`Δ(L^k(G)) = dgc(G) * 2^{k - 4} + 2` for all `k ≥ mdgpi G + 1`. -/
noncomputable def dgc (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : ℚ :=
  (((iterLineGraph G (mdgpi G + 1)).maxDegree : ℚ) - 2) * (2 : ℚ) ^ (4 - ((mdgpi G + 1) : ℤ))

/-- Definitional expansion of `dgc`. -/
theorem dgc_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    dgc G =
      (((iterLineGraph G (mdgpi G + 1)).maxDegree : ℚ) - 2) *
        (2 : ℚ) ^ (4 - ((mdgpi G + 1) : ℤ)) := rfl

/-- Isomorphism invariance of `dgc`. -/
theorem iso_dgc_eq [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ≃g H) :
    dgc G = dgc H := by
  have hidx : mdgpi G = mdgpi H := iso_mdgpi_eq f
  have hdeg : (iterLineGraph G (mdgpi G + 1)).maxDegree =
      (iterLineGraph H (mdgpi H + 1)).maxDegree := by
    rw [hidx]
    exact (isoIterLineGraph f (mdgpi H + 1)).maxDegree_eq
  simp only [dgc, hidx, hdeg]

/-- The comparison relation `G₁ ≤_k G₂`: `Δ(L^r(G₁)) ≤ Δ(L^r(G₂))` for all `r ≥ k`. -/
def MaxDegLeFrom (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (k : ℕ) : Prop :=
  ∀ r ≥ k, (iterLineGraph G₁ r).maxDegree ≤ (iterLineGraph G₂ r).maxDegree

/-- Definitional expansion of `MaxDegLeFrom`. -/
theorem maxDegLeFrom_def (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (k : ℕ) :
    MaxDegLeFrom G₁ G₂ k =
      (∀ r ≥ k, (iterLineGraph G₁ r).maxDegree ≤ (iterLineGraph G₂ r).maxDegree) := rfl

/-- Repaired iterated-containment comparison `G₁ ≤_{x,y} G₂` (`y ≤ x ∧ L^x(G₁) ⊑ L^y(G₂)`). -/
def IterContainedGe (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (x y : ℕ) : Prop :=
  y ≤ x ∧ iterLineGraph G₁ x ⊑ iterLineGraph G₂ y

/-- Definitional expansion of `IterContainedGe`. -/
theorem iterContainedGe_def (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (x y : ℕ) :
    IterContainedGe G₁ G₂ x y = (y ≤ x ∧ iterLineGraph G₁ x ⊑ iterLineGraph G₂ y) := rfl

/-- Literal iterated-containment comparison (`x ≤ y ∧ L^x(G₁) ⊑ L^y(G₂)`). -/
def IterContainedLe (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (x y : ℕ) : Prop :=
  x ≤ y ∧ iterLineGraph G₁ x ⊑ iterLineGraph G₂ y

/-- Definitional expansion of `IterContainedLe`. -/
theorem iterContainedLe_def (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (x y : ℕ) :
    IterContainedLe G₁ G₂ x y = (x ≤ y ∧ iterLineGraph G₁ x ⊑ iterLineGraph G₂ y) := rfl

end MaxDegreeGrowth

end Papers.arxiv_2602_09585
