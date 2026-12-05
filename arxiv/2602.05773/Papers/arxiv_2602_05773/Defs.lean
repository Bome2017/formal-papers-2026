module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yılmaz Arslanoğlu, "A Structural Equivalence of Symmetric TSP to a Constrained Group Steiner Tree
Problem", arXiv:2602.05773 (v1), https://arxiv.org/abs/2602.05773v1. Original paper copyright (c)
2026 Yılmaz Arslanoğlu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Data.Finset.Powerset

/-!
# Core Definitions for the Simplicial Incidence Graph TSP Formulation

This module defines the bipartite simplicial incidence graph $B = (U \cup W, A)$, binary
selections $(x, y, z)$, active incidence subgraph $B'$, local vertex-star subgraphs $H_v$,
admissibility constraints (C1)--(C5), canonical triangle-induced selections, and Hamiltonian
cycles with tour lengths from Sections 1--2 of `arXiv:2602.05773v1`.

## Main declarations

- `Papers.arxiv_2602_05773.TriangleNode`, `Papers.arxiv_2602_05773.EdgeNode`,
  `Papers.arxiv_2602_05773.IncidenceNode`: triangle nodes $U = \binom{V}{3}$, primal edge nodes
  $W = E = \binom{V}{2}$, and their disjoint union $U \cup W$.
- `Papers.arxiv_2602_05773.IsIncident`, `Papers.arxiv_2602_05773.incidentEdges`,
  `Papers.arxiv_2602_05773.incidentEdgesThrough`, `Papers.arxiv_2602_05773.vertexGroup`,
  `Papers.arxiv_2602_05773.incidenceGraph`, `Papers.arxiv_2602_05773.edgeCost`,
  `Papers.arxiv_2602_05773.incidenceProfit`: incidence structure, terminal groups, and weights.
- `Papers.arxiv_2602_05773.Selection`: binary selection $(x, y, z)$ with active subgraph
  `Selection.activeGraph`, local vertex-star subgraph `Selection.localGraph`, local Euler
  characteristic `Selection.localEulerChar`, net weight `Selection.netWeight`, and constraints
  `Selection.SatisfiesC1`--`Selection.SatisfiesC5` and `Selection.IsAdmissible`.
- `Papers.arxiv_2602_05773.selectionOfTriangles`: canonical binary selection induced by a set
  $K \subseteq U$ of triangles.
- `Papers.arxiv_2602_05773.edgeSetGraph`, `Papers.arxiv_2602_05773.Selection.boundaryGraph`,
  `Papers.arxiv_2602_05773.IsCycleOn`, `Papers.arxiv_2602_05773.IsHamiltonianCycle`,
  `Papers.arxiv_2602_05773.tourLength`: primal boundary graph, simple cycles, Hamiltonian
  cycles, and tour length.

## Source correspondence

- Section 1 (`note.tex`, lines 3057--3066): `IsHamiltonianCycle`, `tourLength`.
- Section 2 (`note.tex`, lines 3076--3195): `TriangleNode`, `EdgeNode`, `incidenceGraph`,
  `vertexGroup`, `edgeCost`, `incidenceProfit`, `Selection`, `Selection.netWeight`,
  `Selection.SatisfiesC1`--`Selection.SatisfiesC5`, `Selection.IsAdmissible`.
-/

public section

namespace Papers.arxiv_2602_05773

/-! ### 1. Simplicial Nodes, Incidence Graph, Costs, and Profits -/

/-- A triangle node $t \in U = \binom{V}{3}$, represented as a 3-element finite subset of $V$. -/
abbrev TriangleNode (V : Type*) := {t : Finset V // t.card = 3}

/-- A primal edge node $e \in W = E = \binom{V}{2}$, represented as a 2-element finite subset
of $V$. -/
abbrev EdgeNode (V : Type*) := {e : Finset V // e.card = 2}

/-- A vertex of the bipartite incidence graph $B = (U \cup W, A)$, either a triangle node in $U$
or a primal edge node in $W$. -/
abbrev IncidenceNode (V : Type*) := TriangleNode V ⊕ EdgeNode V

section EdgeConstructors

variable {V : Type*} [DecidableEq V]

/-- Construct the unordered edge node $\{u, v\} \in \binom{V}{2}$ from distinct vertices
$u \neq v$. -/
def mkEdgeNode (u v : V) (h : u ≠ v) : EdgeNode V :=
  ⟨{u, v}, Finset.card_pair h⟩

@[simp, grind =]
theorem mkEdgeNode_val (u v : V) (h : u ≠ v) : (mkEdgeNode u v h).1 = {u, v} := by
  rfl

/-- Membership in the underlying finite set of `mkEdgeNode u v h`. -/
theorem mem_mkEdgeNode {u v w : V} (h : u ≠ v) :
    w ∈ (mkEdgeNode u v h).1 ↔ w = u ∨ w = v := by
  simp

/-- The edge constructor `mkEdgeNode` is symmetric in its two endpoints. -/
theorem mkEdgeNode_comm (u v : V) (h : u ≠ v) :
    mkEdgeNode u v h = mkEdgeNode v u h.symm := by
  ext x
  simp [or_comm]

/-- Construct the triangle node $\{u, v, w\} \in \binom{V}{3}$ from pairwise distinct vertices
$u, v, w$. -/
def mkTriangleNode (u v w : V) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    TriangleNode V :=
  ⟨{u, v, w}, by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hvw]
    simp [huv, huw]⟩

@[simp, grind =]
theorem mkTriangleNode_val (u v w : V) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (mkTriangleNode u v w huv huw hvw).1 = {u, v, w} := by
  rfl

end EdgeConstructors

section Incidence

variable {V : Type*}

/-- Simplicial incidence $(t, e) \in A$ between a triangle node $t \in U$ and an edge node
$e \in W$, holding when $e \subset t$. -/
def IsIncident (t : TriangleNode V) (e : EdgeNode V) : Prop :=
  e.1 ⊆ t.1

/-- Definitional characterization of `IsIncident`. -/
theorem isIncident_def (t : TriangleNode V) (e : EdgeNode V) :
    IsIncident t e ↔ e.1 ⊆ t.1 := by
  rfl

@[simp, grind =]
theorem isIncident_iff (t : TriangleNode V) (e : EdgeNode V) :
    IsIncident t e ↔ e.1 ⊆ t.1 := by
  rfl

/-- Simplicial incidence is decidable when vertex equality is decidable. -/
instance instDecidableIsIncident [DecidableEq V] (t : TriangleNode V) (e : EdgeNode V) :
    Decidable (IsIncident t e) :=
  decidable_of_iff (e.1 ⊆ t.1) (isIncident_iff t e).symm

variable [Fintype V] [DecidableEq V]

/-- The finite set of primal edge nodes incident to a triangle node $t \in U$. -/
def incidentEdges (t : TriangleNode V) : Finset (EdgeNode V) :=
  Finset.univ.filter (IsIncident t)

@[simp, grind =]
theorem mem_incidentEdges {t : TriangleNode V} {e : EdgeNode V} :
    e ∈ incidentEdges t ↔ IsIncident t e := by
  simp [incidentEdges]

/-- Every triangle node $t \in \binom{V}{3}$ is incident to exactly $\binom{3}{2} = 3$ primal
edges. -/
theorem card_incidentEdges (t : TriangleNode V) : (incidentEdges t).card = 3 := by
  have hbij : (incidentEdges t).card = (t.1.powersetCard 2).card := by
    refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
    · intro e he
      rw [mem_incidentEdges, isIncident_iff] at he
      exact Finset.mem_powersetCard.mpr ⟨he, e.2⟩
    · intro e₁ _ e₂ _ h
      exact Subtype.ext h
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨⟨s, hs.2⟩, ?_, rfl⟩
      rw [mem_incidentEdges, isIncident_iff]
      exact hs.1
  rw [hbij, Finset.card_powersetCard, t.2]
  decide

/-- The finite set of primal edge nodes incident to triangle $t$ that pass through city $v$. -/
def incidentEdgesThrough (t : TriangleNode V) (v : V) : Finset (EdgeNode V) :=
  (incidentEdges t).filter (fun e ↦ v ∈ e.1)

@[simp, grind =]
theorem mem_incidentEdgesThrough {t : TriangleNode V} {v : V} {e : EdgeNode V} :
    e ∈ incidentEdgesThrough t v ↔ IsIncident t e ∧ v ∈ e.1 := by
  simp [incidentEdgesThrough]

/-- For every city $v \in t$, exactly 2 of the 3 edges of triangle $t$ pass through $v$. -/
theorem card_incidentEdgesThrough_of_mem {t : TriangleNode V} {v : V} (hv : v ∈ t.1) :
    (incidentEdgesThrough t v).card = 2 := by
  have hbij : (t.1.erase v).card = (incidentEdgesThrough t v).card := by
    refine Finset.card_bij
      (fun u hu ↦ mkEdgeNode v u (Finset.ne_of_mem_erase hu).symm) ?_ ?_ ?_
    · intro u hu
      rw [mem_incidentEdgesThrough, isIncident_iff]
      refine ⟨?_, by simp⟩
      intro x hx
      simp only [mkEdgeNode_val, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hv
      · exact Finset.mem_of_mem_erase hu
    · intro u₁ hu₁ u₂ _ h
      have hset : ({v, u₁} : Finset V) = {v, u₂} := congrArg Subtype.val h
      have hu₁_mem : u₁ ∈ ({v, u₂} : Finset V) := by
        rw [← hset]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁_mem
      rcases hu₁_mem with hvu | h12
      · exact False.elim ((Finset.ne_of_mem_erase hu₁) hvu)
      · exact h12
    · intro e he
      rw [mem_incidentEdgesThrough, isIncident_iff] at he
      rcases he with ⟨het, hve⟩
      have hcard_erase : (e.1.erase v).card = 1 := by
        rw [Finset.card_erase_of_mem hve, e.2]
      rcases Finset.card_eq_one.mp hcard_erase with ⟨u, hu⟩
      have hu_mem : u ∈ e.1.erase v := by
        rw [hu]
        exact Finset.mem_singleton_self u
      have hu_in_t : u ∈ t.1.erase v :=
        Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hu_mem, het (Finset.mem_of_mem_erase hu_mem)⟩
      refine ⟨u, hu_in_t, ?_⟩
      ext x
      have hinsert : insert v (e.1.erase v) = e.1 := Finset.insert_erase hve
      rw [hu] at hinsert
      simp [hinsert]
  rw [← hbij, Finset.card_erase_of_mem hv, t.2]

/-- The group $U(v) = \{t \in U : v \in t\}$ of triangle nodes incident to city $v \in V$. -/
def vertexGroup (v : V) : Finset (TriangleNode V) :=
  Finset.univ.filter (fun t ↦ v ∈ t.1)

@[simp, grind =]
theorem mem_vertexGroup {v : V} {t : TriangleNode V} :
    t ∈ vertexGroup v ↔ v ∈ t.1 := by
  simp [vertexGroup]

end Incidence

section IncidenceGraphAndWeights

variable {V : Type*}

/-- Adjacency relation of the bipartite incidence graph $B = (U \cup W, A)$, connecting a triangle
node $t \in U$ and an edge node $e \in W$ whenever $e \subset t$. -/
def IncidenceAdj : IncidenceNode V → IncidenceNode V → Prop
  | Sum.inl t, Sum.inr e => IsIncident t e
  | Sum.inr e, Sum.inl t => IsIncident t e
  | Sum.inl _, Sum.inl _ => False
  | Sum.inr _, Sum.inr _ => False

/-- The bipartite incidence graph $B = (U \cup W, A)$ on triangle nodes $U = \binom{V}{3}$ and
primal edge nodes $W = \binom{V}{2}$. -/
def incidenceGraph (V : Type*) : SimpleGraph (IncidenceNode V) where
  Adj := IncidenceAdj
  symm := ⟨fun u w ↦ by cases u <;> cases w <;> simp [IncidenceAdj]⟩
  loopless := ⟨fun u ↦ by cases u <;> simp [IncidenceAdj]⟩

@[simp, grind =]
theorem incidenceGraph_adj_inl_inr (t : TriangleNode V) (e : EdgeNode V) :
    (incidenceGraph V).Adj (Sum.inl t) (Sum.inr e) ↔ IsIncident t e := by
  rfl

@[simp, grind =]
theorem incidenceGraph_adj_inr_inl (e : EdgeNode V) (t : TriangleNode V) :
    (incidenceGraph V).Adj (Sum.inr e) (Sum.inl t) ↔ IsIncident t e := by
  rfl

@[simp]
theorem not_incidenceGraph_adj_inl_inl (t₁ t₂ : TriangleNode V) :
    ¬(incidenceGraph V).Adj (Sum.inl t₁) (Sum.inl t₂) := by
  exact not_false

@[simp]
theorem not_incidenceGraph_adj_inr_inr (e₁ e₂ : EdgeNode V) :
    ¬(incidenceGraph V).Adj (Sum.inr e₁) (Sum.inr e₂) := by
  exact not_false

/-- Adjacency in `incidenceGraph V` is decidable when vertex equality is decidable. -/
instance instDecidableRelIncidenceGraphAdj [DecidableEq V] :
    DecidableRel (incidenceGraph V).Adj
  | Sum.inl t, Sum.inr e =>
    decidable_of_iff (IsIncident t e) (incidenceGraph_adj_inl_inr t e).symm
  | Sum.inr e, Sum.inl t =>
    decidable_of_iff (IsIncident t e) (incidenceGraph_adj_inr_inl e t).symm
  | Sum.inl t₁, Sum.inl t₂ => isFalse (not_incidenceGraph_adj_inl_inl t₁ t₂)
  | Sum.inr e₁, Sum.inr e₂ => isFalse (not_incidenceGraph_adj_inr_inr e₁ e₂)

/-- The cost $c(e) = 2 L_e$ assigned to a primal edge node $e \in W$. -/
def edgeCost (L : EdgeNode V → ℝ) (e : EdgeNode V) : ℝ :=
  2 * L e

/-- Definitional equation for `edgeCost`. -/
theorem edgeCost_def (L : EdgeNode V → ℝ) (e : EdgeNode V) :
    edgeCost L e = 2 * L e := by
  rfl

@[simp, grind =]
theorem edgeCost_apply (L : EdgeNode V → ℝ) (e : EdgeNode V) :
    edgeCost L e = 2 * L e := by
  rfl

/-- The profit $p(t, e) = L_e$ assigned to an incidence arc $(t, e) \in A$. -/
def incidenceProfit (L : EdgeNode V → ℝ) (_t : TriangleNode V) (e : EdgeNode V) : ℝ :=
  L e

/-- Definitional equation for `incidenceProfit`. -/
theorem incidenceProfit_def (L : EdgeNode V → ℝ) (t : TriangleNode V) (e : EdgeNode V) :
    incidenceProfit L t e = L e := by
  rfl

@[simp, grind =]
theorem incidenceProfit_apply (L : EdgeNode V → ℝ) (t : TriangleNode V) (e : EdgeNode V) :
    incidenceProfit L t e = L e := by
  rfl

end IncidenceGraphAndWeights

/-! ### 2. Selections, Active Subgraph $B'$, Local Subgraphs $H_v$, and Net Weight $W(B')$ -/

/-- A binary selection $(x, y, z)$ of triangle nodes $x_t \in \{0, 1\}$, edge nodes
$y_e \in \{0, 1\}$, and incidence arcs $z_{t,e} \in \{0, 1\}$ supported on valid incidences
$(t, e) \in A$. -/
@[ext]
structure Selection (V : Type*) where
  /-- Binary indicator $x_t \in \{0, 1\}$ selecting triangle node $t \in U$. -/
  x : TriangleNode V → ℕ
  /-- Binary indicator $y_e \in \{0, 1\}$ selecting edge node $e \in W$. -/
  y : EdgeNode V → ℕ
  /-- Binary indicator $z_{t,e} \in \{0, 1\}$ selecting incidence arc $(t, e) \in A$. -/
  z : TriangleNode V → EdgeNode V → ℕ
  /-- Each triangle indicator $x_t$ takes values in $\{0, 1\}$. -/
  hx : ∀ t, x t = 0 ∨ x t = 1
  /-- Each edge indicator $y_e$ takes values in $\{0, 1\}$. -/
  hy : ∀ e, y e = 0 ∨ y e = 1
  /-- Each incidence indicator $z_{t,e}$ takes values in $\{0, 1\}$. -/
  hz : ∀ t e, z t e = 0 ∨ z t e = 1
  /-- Non-incident pairs $(t, e) \notin A$ carry zero incidence weight. -/
  hz_not_incident : ∀ t e, ¬IsIncident t e → z t e = 0

namespace Selection

section BasicBounds

variable {V : Type*} (S : Selection V)

/-- Every triangle selection indicator satisfies $x_t \le 1$. -/
theorem x_le_one (t : TriangleNode V) : S.x t ≤ 1 := by
  rcases S.hx t with h | h <;> omega

/-- Every edge selection indicator satisfies $y_e \le 1$. -/
theorem y_le_one (e : EdgeNode V) : S.y e ≤ 1 := by
  rcases S.hy e with h | h <;> omega

/-- Every incidence selection indicator satisfies $z_{t,e} \le 1$. -/
theorem z_le_one (t : TriangleNode V) (e : EdgeNode V) : S.z t e ≤ 1 := by
  rcases S.hz t e with h | h <;> omega

/-- A triangle indicator is `0` iff it is not `1`. -/
theorem x_eq_zero_iff (t : TriangleNode V) : S.x t = 0 ↔ S.x t ≠ 1 := by
  rcases S.hx t with h | h <;> omega

/-- A triangle indicator is `1` iff it is nonzero. -/
theorem x_eq_one_iff (t : TriangleNode V) : S.x t = 1 ↔ S.x t ≠ 0 := by
  rcases S.hx t with h | h <;> omega

/-- An edge indicator is `0` iff it is not `1`. -/
theorem y_eq_zero_iff (e : EdgeNode V) : S.y e = 0 ↔ S.y e ≠ 1 := by
  rcases S.hy e with h | h <;> omega

/-- An edge indicator is `1` iff it is nonzero. -/
theorem y_eq_one_iff (e : EdgeNode V) : S.y e = 1 ↔ S.y e ≠ 0 := by
  rcases S.hy e with h | h <;> omega

/-- An incidence indicator is `0` iff it is not `1`. -/
theorem z_eq_zero_iff (t : TriangleNode V) (e : EdgeNode V) : S.z t e = 0 ↔ S.z t e ≠ 1 := by
  rcases S.hz t e with h | h <;> omega

/-- An incidence indicator is `1` iff it is nonzero. -/
theorem z_eq_one_iff_ne_zero (t : TriangleNode V) (e : EdgeNode V) :
    S.z t e = 1 ↔ S.z t e ≠ 0 := by
  rcases S.hz t e with h | h <;> omega

end BasicBounds

section FintypeInstances

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Equality of binary selections on a finite vertex set is decidable. -/
instance instDecidableEq : DecidableEq (Selection V) := fun S₁ S₂ ↦
  decidable_of_iff (S₁.x = S₂.x ∧ S₁.y = S₂.y ∧ S₁.z = S₂.z)
    ⟨fun ⟨hx, hy, hz⟩ ↦ Selection.ext hx hy hz,
     fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩⟩

/-- Finite product carrier encoding binary selections as maps into `Fin 2` vanishing off
incidences. -/
abbrev Carrier (V : Type*) :=
  {f : (TriangleNode V → Fin 2) × (EdgeNode V → Fin 2) × (TriangleNode V → EdgeNode V → Fin 2) //
    ∀ t e, ¬IsIncident t e → (f.2.2 t e).1 = 0}

/-- Equivalence between `Selection V` and the finite product subtype `Selection.Carrier V`. -/
def equivCarrier : Selection V ≃ Carrier V where
  toFun S :=
    ⟨(fun t ↦ ⟨S.x t, Nat.lt_succ_of_le (S.x_le_one t)⟩,
      fun e ↦ ⟨S.y e, Nat.lt_succ_of_le (S.y_le_one e)⟩,
      fun t e ↦ ⟨S.z t e, Nat.lt_succ_of_le (S.z_le_one t e)⟩),
     fun t e h ↦ S.hz_not_incident t e h⟩
  invFun f :=
    { x := fun t ↦ (f.1.1 t).1
      y := fun e ↦ (f.1.2.1 e).1
      z := fun t e ↦ (f.1.2.2 t e).1
      hx := fun t ↦ by have := (f.1.1 t).2; omega
      hy := fun e ↦ by have := (f.1.2.1 e).2; omega
      hz := fun t e ↦ by have := (f.1.2.2 t e).2; omega
      hz_not_incident := f.2 }
  left_inv S := by ext <;> rfl
  right_inv f := by ext <;> rfl

/-- The type of binary selections on a finite vertex set is finite. -/
instance instFintype : Fintype (Selection V) :=
  Fintype.ofEquiv (Carrier V) equivCarrier.symm

end FintypeInstances

section SelectedSubsetsAndWeight

variable {V : Type*} [Fintype V]

/-- The set $K = \{t \in U : x_t = 1\}$ of selected triangle nodes. -/
def selectedTriangles (S : Selection V) : Finset (TriangleNode V) :=
  Finset.univ.filter (fun t ↦ S.x t = 1)

@[simp, grind =]
theorem mem_selectedTriangles {S : Selection V} {t : TriangleNode V} :
    t ∈ S.selectedTriangles ↔ S.x t = 1 := by
  simp [selectedTriangles]

/-- The set $Y = \{e \in W : y_e = 1\}$ of selected primal edge nodes. -/
def selectedEdges (S : Selection V) : Finset (EdgeNode V) :=
  Finset.univ.filter (fun e ↦ S.y e = 1)

@[simp, grind =]
theorem mem_selectedEdges {S : Selection V} {e : EdgeNode V} :
    e ∈ S.selectedEdges ↔ S.y e = 1 := by
  simp [selectedEdges]

/-- For any binary selection $S$, $\sum_{t \in U} x_t = |K|$. -/
theorem sum_x_eq_card_selectedTriangles (S : Selection V) :
    (∑ t : TriangleNode V, S.x t) = S.selectedTriangles.card := by
  have h :
      (∑ t : TriangleNode V, S.x t) =
        ∑ t : TriangleNode V, if S.x t = 1 then 1 else 0 := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rcases S.hx t with h | h <;> simp [h]
  rw [h, Finset.sum_boole, Nat.cast_id]
  rfl

/-- For any binary selection $S$, $\sum_{e \in W} y_e = |Y|$. -/
theorem sum_y_eq_card_selectedEdges (S : Selection V) :
    (∑ e : EdgeNode V, S.y e) = S.selectedEdges.card := by
  have h :
      (∑ e : EdgeNode V, S.y e) =
        ∑ e : EdgeNode V, if S.y e = 1 then 1 else 0 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases S.hy e with h | h <;> simp [h]
  rw [h, Finset.sum_boole, Nat.cast_id]
  rfl

variable [DecidableEq V]

/-- The number $\sum_{t \supset e} z_{t,e}$ of selected incidences at primal edge $e \in W$. -/
def incidentTriangleSum (S : Selection V) (e : EdgeNode V) : ℕ :=
  ∑ t with IsIncident t e, S.z t e

/-- Definitional equation for `incidentTriangleSum`. -/
theorem incidentTriangleSum_def (S : Selection V) (e : EdgeNode V) :
    S.incidentTriangleSum e = ∑ t with IsIncident t e, S.z t e := by
  rfl

/-- The sum of $z_{t,e}$ over all $t \in U$ equals `S.incidentTriangleSum e` since $z_{t,e} = 0$
whenever $e \not\subset t$. -/
theorem sum_z_eq_incidentTriangleSum (S : Selection V) (e : EdgeNode V) :
    (∑ t : TriangleNode V, S.z t e) = S.incidentTriangleSum e := by
  rw [incidentTriangleSum, ← Finset.sum_subset (Finset.subset_univ _)]
  intro t _ ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  exact S.hz_not_incident t e ht

/-- The boundary edge set $\partial K = \{e \in E : \sum_{t \supset e} z_{t,e} = 1\}$. -/
def boundaryEdges (S : Selection V) : Finset (EdgeNode V) :=
  Finset.univ.filter (fun e ↦ S.incidentTriangleSum e = 1)

@[simp, grind =]
theorem mem_boundaryEdges {S : Selection V} {e : EdgeNode V} :
    e ∈ S.boundaryEdges ↔ S.incidentTriangleSum e = 1 := by
  simp [boundaryEdges]

/-- The internal edge set $\{e \in E : \sum_{t \supset e} z_{t,e} = 2\}$ shared by two selected
incidences. -/
def internalEdges (S : Selection V) : Finset (EdgeNode V) :=
  Finset.univ.filter (fun e ↦ S.incidentTriangleSum e = 2)

@[simp, grind =]
theorem mem_internalEdges {S : Selection V} {e : EdgeNode V} :
    e ∈ S.internalEdges ↔ S.incidentTriangleSum e = 2 := by
  simp [internalEdges]

/-- Boundary edges and internal edges of a selection are always disjoint. -/
theorem disjoint_boundaryEdges_internalEdges (S : Selection V) :
    Disjoint S.boundaryEdges S.internalEdges := by
  rw [Finset.disjoint_left]
  intro e hb hi
  rw [mem_boundaryEdges] at hb
  rw [mem_internalEdges] at hi
  omega

/-- The net weight
$W(B') = \sum_{(t,e) \in A} z_{t,e} p(t, e) - \sum_{e \in W} y_e c(e)
= \sum_{(t,e) \in A} z_{t,e} L_e - \sum_{e \in W} y_e (2 L_e)$
of an active selection $S$ under primal edge lengths $L$. -/
def netWeight (L : EdgeNode V → ℝ) (S : Selection V) : ℝ :=
  ∑ t : TriangleNode V, ∑ e ∈ incidentEdges t, (S.z t e : ℝ) * incidenceProfit L t e -
    ∑ e : EdgeNode V, (S.y e : ℝ) * edgeCost L e

/-- Definitional expansion of `netWeight` in terms of primal edge lengths $L_e$. -/
theorem netWeight_def (L : EdgeNode V → ℝ) (S : Selection V) :
    S.netWeight L =
      ∑ t : TriangleNode V, ∑ e ∈ incidentEdges t, (S.z t e : ℝ) * L e -
        ∑ e : EdgeNode V, (S.y e : ℝ) * (2 * L e) := by
  rfl

/-- The subset $K_v = \{t \in K : v \in t\}$ of selected triangles incident to vertex $v$. -/
def selectedTrianglesThrough (S : Selection V) (v : V) : Finset (TriangleNode V) :=
  S.selectedTriangles.filter (fun t ↦ v ∈ t.1)

@[simp, grind =]
theorem mem_selectedTrianglesThrough {S : Selection V} {v : V} {t : TriangleNode V} :
    t ∈ S.selectedTrianglesThrough v ↔ S.x t = 1 ∧ v ∈ t.1 := by
  simp [selectedTrianglesThrough]

/-- The subset $Y_v = \{e \in Y : v \in e\}$ of selected primal edges incident to vertex $v$. -/
def selectedEdgesThrough (S : Selection V) (v : V) : Finset (EdgeNode V) :=
  S.selectedEdges.filter (fun e ↦ v ∈ e.1)

@[simp, grind =]
theorem mem_selectedEdgesThrough {S : Selection V} {v : V} {e : EdgeNode V} :
    e ∈ S.selectedEdgesThrough v ↔ S.y e = 1 ∧ v ∈ e.1 := by
  simp [selectedEdgesThrough]

end SelectedSubsetsAndWeight

section ActiveAndLocalSubgraphs

variable {V : Type*}

/-- Predicate identifying the active nodes of $B'$ selected by $S$: triangle nodes with $x_t = 1$
and edge nodes with $y_e = 1$. -/
def IsActiveNode (S : Selection V) : IncidenceNode V → Prop
  | Sum.inl t => S.x t = 1
  | Sum.inr e => S.y e = 1

@[simp, grind =]
theorem isActiveNode_inl (S : Selection V) (t : TriangleNode V) :
    S.IsActiveNode (Sum.inl t) ↔ S.x t = 1 := by
  rfl

@[simp, grind =]
theorem isActiveNode_inr (S : Selection V) (e : EdgeNode V) :
    S.IsActiveNode (Sum.inr e) ↔ S.y e = 1 := by
  rfl

/-- Active node membership is decidable. -/
instance instDecidablePredIsActiveNode (S : Selection V) : DecidablePred S.IsActiveNode :=
  fun u ↦ by
    cases u with
    | inl t => exact decidable_of_iff (S.x t = 1) (isActiveNode_inl S t).symm
    | inr e => exact decidable_of_iff (S.y e = 1) (isActiveNode_inr S e).symm

/-- The type $V(B')$ of active nodes in the incidence graph under selection $S$. -/
abbrev ActiveNode (S : Selection V) := {u : IncidenceNode V // S.IsActiveNode u}

/-- The active incidence subgraph $B'$ on `S.ActiveNode`, with an edge between active triangle $t$
and active primal edge $e$ whenever $z_{t,e} = 1$. -/
def activeGraph (S : Selection V) : SimpleGraph S.ActiveNode where
  Adj u w :=
    (∃ t e, u.1 = Sum.inl t ∧ w.1 = Sum.inr e ∧ S.z t e = 1) ∨
      (∃ t e, u.1 = Sum.inr e ∧ w.1 = Sum.inl t ∧ S.z t e = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨t, e, hu, hw, hz⟩ | ⟨t, e, hu, hw, hz⟩
    · exact Or.inr ⟨t, e, hw, hu, hz⟩
    · exact Or.inl ⟨t, e, hw, hu, hz⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨t, e, hu, hw, _⟩ | ⟨t, e, hu, hw, _⟩
    · exact Sum.inl_ne_inr (hu.symm.trans hw)
    · exact Sum.inl_ne_inr (hw.symm.trans hu)⟩

/-- Characterization of adjacency in `S.activeGraph`. -/
theorem activeGraph_adj_iff (S : Selection V) (u w : S.ActiveNode) :
    S.activeGraph.Adj u w ↔
      (∃ t e, u.1 = Sum.inl t ∧ w.1 = Sum.inr e ∧ S.z t e = 1) ∨
        (∃ t e, u.1 = Sum.inr e ∧ w.1 = Sum.inl t ∧ S.z t e = 1) := by
  rfl

@[simp]
theorem activeGraph_adj_inl_inr_iff (S : Selection V) {t : TriangleNode V} {e : EdgeNode V}
    (ht : S.IsActiveNode (Sum.inl t)) (he : S.IsActiveNode (Sum.inr e)) :
    S.activeGraph.Adj ⟨Sum.inl t, ht⟩ ⟨Sum.inr e, he⟩ ↔ S.z t e = 1 := by
  constructor
  · rintro (⟨t', e', hu, hw, hz⟩ | ⟨_, _, hu, _, _⟩)
    · injection hu with htu; injection hw with hew; subst htu hew; exact hz
    · cases hu
  · intro hz; exact Or.inl ⟨t, e, rfl, rfl, hz⟩

@[simp]
theorem activeGraph_adj_inr_inl_iff (S : Selection V) {e : EdgeNode V} {t : TriangleNode V}
    (he : S.IsActiveNode (Sum.inr e)) (ht : S.IsActiveNode (Sum.inl t)) :
    S.activeGraph.Adj ⟨Sum.inr e, he⟩ ⟨Sum.inl t, ht⟩ ↔ S.z t e = 1 := by
  rw [SimpleGraph.adj_comm, activeGraph_adj_inl_inr_iff]

@[simp]
theorem not_activeGraph_adj_inl_inl (S : Selection V) {t₁ t₂ : TriangleNode V}
    (ht₁ : S.IsActiveNode (Sum.inl t₁)) (ht₂ : S.IsActiveNode (Sum.inl t₂)) :
    ¬S.activeGraph.Adj ⟨Sum.inl t₁, ht₁⟩ ⟨Sum.inl t₂, ht₂⟩ := by
  rintro (⟨_, _, _, h, _⟩ | ⟨_, _, h, _, _⟩) <;> cases h

@[simp]
theorem not_activeGraph_adj_inr_inr (S : Selection V) {e₁ e₂ : EdgeNode V}
    (he₁ : S.IsActiveNode (Sum.inr e₁)) (he₂ : S.IsActiveNode (Sum.inr e₂)) :
    ¬S.activeGraph.Adj ⟨Sum.inr e₁, he₁⟩ ⟨Sum.inr e₂, he₂⟩ := by
  rintro (⟨_, _, h, _, _⟩ | ⟨_, _, _, h, _⟩) <;> cases h

/-- Adjacency in `S.activeGraph` is decidable. -/
instance instDecidableRelActiveGraphAdj (S : Selection V) :
    DecidableRel S.activeGraph.Adj := fun ⟨u, hu⟩ ⟨w, hw⟩ ↦ by
  cases u with
  | inl t =>
    cases w with
    | inl t' => exact isFalse (not_activeGraph_adj_inl_inl S hu hw)
    | inr e => exact decidable_of_iff (S.z t e = 1) (activeGraph_adj_inl_inr_iff S hu hw).symm
  | inr e =>
    cases w with
    | inl t => exact decidable_of_iff (S.z t e = 1) (activeGraph_adj_inr_inl_iff S hu hw).symm
    | inr e' => exact isFalse (not_activeGraph_adj_inr_inr S hu hw)

/-- Predicate identifying the vertices of the local incidence subgraph $H_v$: selected triangles
and selected edges incident to city $v$. -/
def IsLocalNode (S : Selection V) (v : V) : IncidenceNode V → Prop
  | Sum.inl t => S.x t = 1 ∧ v ∈ t.1
  | Sum.inr e => S.y e = 1 ∧ v ∈ e.1

@[simp, grind =]
theorem isLocalNode_inl (S : Selection V) (v : V) (t : TriangleNode V) :
    S.IsLocalNode v (Sum.inl t) ↔ S.x t = 1 ∧ v ∈ t.1 := by
  rfl

@[simp, grind =]
theorem isLocalNode_inr (S : Selection V) (v : V) (e : EdgeNode V) :
    S.IsLocalNode v (Sum.inr e) ↔ S.y e = 1 ∧ v ∈ e.1 := by
  rfl

/-- Local node membership is decidable when vertex equality is decidable. -/
instance instDecidablePredIsLocalNode [DecidableEq V] (S : Selection V) (v : V) :
    DecidablePred (S.IsLocalNode v) := fun u ↦ by
  cases u with
  | inl t => exact decidable_of_iff (S.x t = 1 ∧ v ∈ t.1) (isLocalNode_inl S v t).symm
  | inr e => exact decidable_of_iff (S.y e = 1 ∧ v ∈ e.1) (isLocalNode_inr S v e).symm

/-- The vertex type $V(H_v)$ of the active local incidence subgraph at city $v$. -/
abbrev LocalNode (S : Selection V) (v : V) := {u : IncidenceNode V // S.IsLocalNode v u}

/-- Every local node at city $v$ is an active node of $B'$. -/
theorem IsLocalNode.isActiveNode {S : Selection V} {v : V} {u : IncidenceNode V}
    (h : S.IsLocalNode v u) : S.IsActiveNode u := by
  cases u <;> exact h.1

/-- Canonical inclusion $V(H_v) \hookrightarrow V(B')$ of local nodes at $v$ into active nodes. -/
def localToActive (S : Selection V) (v : V) (u : S.LocalNode v) : S.ActiveNode :=
  ⟨u.1, u.2.isActiveNode⟩

@[simp]
theorem localToActive_val (S : Selection V) (v : V) (u : S.LocalNode v) :
    (S.localToActive v u).1 = u.1 := by
  rfl

/-- The inclusion `S.localToActive v` is injective. -/
theorem localToActive_injective (S : Selection V) (v : V) :
    Function.Injective (S.localToActive v) := by
  intro u₁ u₂ h
  exact Subtype.ext (congrArg (fun x : S.ActiveNode ↦ x.1) h)

/-- The active local incidence subgraph $H_v$, defined as the subgraph of $B'$ induced by selected
triangles and edges incident to city $v$. -/
def localGraph (S : Selection V) (v : V) : SimpleGraph (S.LocalNode v) :=
  S.activeGraph.comap (S.localToActive v)

@[simp]
theorem localGraph_adj_iff (S : Selection V) (v : V) (u w : S.LocalNode v) :
    (S.localGraph v).Adj u w ↔ S.activeGraph.Adj (S.localToActive v u) (S.localToActive v w) := by
  rfl

/-- Adjacency in `S.localGraph v` is decidable. -/
instance instDecidableRelLocalGraphAdj (S : Selection V) (v : V) :
    DecidableRel (S.localGraph v).Adj := fun u w ↦
  decidable_of_iff (S.activeGraph.Adj (S.localToActive v u) (S.localToActive v w))
    (localGraph_adj_iff S v u w).symm

/-- Graph embedding $H_v \hookrightarrow B'$ of the local incidence subgraph at $v$ as an induced
subgraph of the active graph. -/
def localGraphEmbedding (S : Selection V) (v : V) : S.localGraph v ↪g S.activeGraph :=
  SimpleGraph.Embedding.comap ⟨S.localToActive v, S.localToActive_injective v⟩ S.activeGraph

/-- The local Euler characteristic $\chi(H_v) = |V(H_v)| - |E(H_v)|$ of the active local incidence
subgraph $H_v$ at city $v$. -/
noncomputable def localEulerChar [Fintype V] [DecidableEq V] (S : Selection V) (v : V) : ℤ :=
  (Fintype.card (S.LocalNode v) : ℤ) - ((S.localGraph v).edgeFinset.card : ℤ)

/-- Definitional equation for `localEulerChar`. -/
theorem localEulerChar_def [Fintype V] [DecidableEq V] (S : Selection V) (v : V) :
    S.localEulerChar v =
      (Fintype.card (S.LocalNode v) : ℤ) - ((S.localGraph v).edgeFinset.card : ℤ) := by
  rfl

end ActiveAndLocalSubgraphs

/-! ### 3. Admissibility Constraints (C1)--(C5) -/

section Constraints

variable {V : Type*}

/-- Constraint (C4) (Global connectivity): the active incidence subgraph $B'$ is a tree. -/
def SatisfiesC4 (S : Selection V) : Prop :=
  S.activeGraph.IsTree

/-- Definitional characterization of constraint (C4). -/
theorem satisfiesC4_def (S : Selection V) :
    S.SatisfiesC4 ↔ S.activeGraph.IsTree := by
  rfl

variable [Fintype V]

/-- Constraint (C3) (Global Euler counts / node cardinalities):
$\sum_{t \in U} x_t = n - 2$ and $\sum_{e \in W} y_e = 2n - 3$, where $n = |V|$. -/
def SatisfiesC3 (S : Selection V) : Prop :=
  (∑ t, S.x t = Fintype.card V - 2) ∧ (∑ e, S.y e = 2 * Fintype.card V - 3)

/-- Definitional characterization of constraint (C3). -/
theorem satisfiesC3_def (S : Selection V) :
    S.SatisfiesC3 ↔
      (∑ t, S.x t = Fintype.card V - 2) ∧ (∑ e, S.y e = 2 * Fintype.card V - 3) := by
  rfl

variable [DecidableEq V]

/-- Constraint (C1) (Incidence linking / terminal node degrees):
$z_{t,e} \le y_e$, $z_{t,e} \le x_t$, and $\sum_{e \subset t} z_{t,e} = 3 x_t$. -/
def SatisfiesC1 (S : Selection V) : Prop :=
  (∀ t e, S.z t e ≤ S.y e) ∧
    (∀ t e, S.z t e ≤ S.x t) ∧
    (∀ t, ∑ e ∈ incidentEdges t, S.z t e = 3 * S.x t)

/-- Definitional characterization of constraint (C1). -/
theorem satisfiesC1_def (S : Selection V) :
    S.SatisfiesC1 ↔
      (∀ t e, S.z t e ≤ S.y e) ∧
        (∀ t e, S.z t e ≤ S.x t) ∧
        (∀ t, ∑ e ∈ incidentEdges t, S.z t e = 3 * S.x t) := by
  rfl

/-- Constraint (C2) (Manifold regularity / Steiner node degrees):
$y_e \le \sum_{t \supset e} z_{t,e} \le 2 y_e$ for every primal edge $e \in W$. -/
def SatisfiesC2 (S : Selection V) : Prop :=
  ∀ e, S.y e ≤ S.incidentTriangleSum e ∧ S.incidentTriangleSum e ≤ 2 * S.y e

/-- Definitional characterization of constraint (C2). -/
theorem satisfiesC2_def (S : Selection V) :
    S.SatisfiesC2 ↔ ∀ e, S.y e ≤ S.incidentTriangleSum e ∧ S.incidentTriangleSum e ≤ 2 * S.y e := by
  rfl

/-- Constraint (C5) (Local connectivity / Steiner groups): for every city $v \in V$, the active
local incidence subgraph $H_v$ has Euler characteristic $\chi(H_v) = |V(H_v)| - |E(H_v)| = 1$. -/
def SatisfiesC5 (S : Selection V) : Prop :=
  ∀ v : V, S.localEulerChar v = 1

/-- Definitional characterization of constraint (C5). -/
theorem satisfiesC5_def (S : Selection V) :
    S.SatisfiesC5 ↔ ∀ v : V, S.localEulerChar v = 1 := by
  rfl

/-- A binary selection $S$ is admissible if it satisfies constraints (C1)--(C5). -/
def IsAdmissible (S : Selection V) : Prop :=
  S.SatisfiesC1 ∧ S.SatisfiesC2 ∧ S.SatisfiesC3 ∧ S.SatisfiesC4 ∧ S.SatisfiesC5

/-- Definitional characterization of `IsAdmissible`. -/
theorem isAdmissible_def (S : Selection V) :
    S.IsAdmissible ↔
      S.SatisfiesC1 ∧ S.SatisfiesC2 ∧ S.SatisfiesC3 ∧ S.SatisfiesC4 ∧ S.SatisfiesC5 := by
  rfl

end Constraints

end Selection

/-! ### 4. Triangle-Induced Selections and Primal Cycles -/

section SelectionOfTriangles

variable {V : Type*} [DecidableEq V]

/-- Canonical binary selection induced by a set $K \subseteq U$ of triangles:
$x_t = 1 \iff t \in K$, $y_e = 1 \iff \exists t \in K, e \subset t$, and
$z_{t,e} = 1 \iff t \in K \land e \subset t$. -/
def selectionOfTriangles (K : Finset (TriangleNode V)) : Selection V where
  x t := if t ∈ K then 1 else 0
  y e := if ∃ t ∈ K, IsIncident t e then 1 else 0
  z t e := if t ∈ K ∧ IsIncident t e then 1 else 0
  hx t := by split_ifs <;> simp
  hy e := by split_ifs <;> simp
  hz t e := by split_ifs <;> simp
  hz_not_incident t e h := ite_eq_right_iff.mpr (fun h' ↦ False.elim (h h'.2))

@[simp, grind =]
theorem selectionOfTriangles_x (K : Finset (TriangleNode V)) (t : TriangleNode V) :
    (selectionOfTriangles K).x t = if t ∈ K then 1 else 0 := by
  rfl

@[simp, grind =]
theorem selectionOfTriangles_y (K : Finset (TriangleNode V)) (e : EdgeNode V) :
    (selectionOfTriangles K).y e = if ∃ t ∈ K, IsIncident t e then 1 else 0 := by
  rfl

@[simp, grind =]
theorem selectionOfTriangles_z (K : Finset (TriangleNode V)) (t : TriangleNode V)
    (e : EdgeNode V) :
    (selectionOfTriangles K).z t e = if t ∈ K ∧ IsIncident t e then 1 else 0 := by
  rfl

@[simp, grind =]
theorem selectionOfTriangles_selectedTriangles [Fintype V] (K : Finset (TriangleNode V)) :
    (selectionOfTriangles K).selectedTriangles = K := by
  ext t
  simp

/-- A primal edge $e$ is selected in `selectionOfTriangles K` if and only if $e \subset t$ for some
$t \in K$. -/
theorem mem_selectionOfTriangles_selectedEdges [Fintype V] (K : Finset (TriangleNode V))
    (e : EdgeNode V) :
    e ∈ (selectionOfTriangles K).selectedEdges ↔ ∃ t ∈ K, IsIncident t e := by
  simp [Selection.mem_selectedEdges, selectionOfTriangles_y]

end SelectionOfTriangles

section HamiltonianCycles

variable {V : Type*}

/-- The simple graph on $V$ determined by a set $C \subseteq \binom{V}{2}$ of primal edges. -/
def edgeSetGraph [DecidableEq V] (C : Finset (EdgeNode V)) : SimpleGraph V where
  Adj u v := ∃ h : u ≠ v, mkEdgeNode u v h ∈ C
  symm := ⟨fun _ _ ⟨h, hmem⟩ ↦ ⟨h.symm, by rwa [mkEdgeNode_comm]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

@[simp, grind =]
theorem edgeSetGraph_adj_iff [DecidableEq V] (C : Finset (EdgeNode V)) (u v : V) :
    (edgeSetGraph C).Adj u v ↔ ∃ h : u ≠ v, mkEdgeNode u v h ∈ C := by
  rfl

/-- Adjacency in `edgeSetGraph C` is decidable when vertex equality is decidable. -/
instance instDecidableRelEdgeSetGraphAdj [DecidableEq V] (C : Finset (EdgeNode V)) :
    DecidableRel (edgeSetGraph C).Adj := fun u v ↦
  decidable_of_iff (∃ h : u ≠ v, mkEdgeNode u v h ∈ C) (edgeSetGraph_adj_iff C u v).symm

/-- The primal boundary graph on $V$ whose edges are `S.boundaryEdges`. -/
def Selection.boundaryGraph [Fintype V] [DecidableEq V] (S : Selection V) : SimpleGraph V :=
  edgeSetGraph S.boundaryEdges

/-- Definitional equation for `Selection.boundaryGraph`. -/
theorem Selection.boundaryGraph_def [Fintype V] [DecidableEq V] (S : Selection V) :
    S.boundaryGraph = edgeSetGraph S.boundaryEdges := by
  rfl

/-- Cyclic successor $i \mapsto (i + 1) \bmod m$ on `Fin m` for $m \ge 3$. -/
def cycleStep {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Value of the cyclic successor `cycleStep hm i` in `ℕ`. -/
@[simp, grind =]
theorem cycleStep_val {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (cycleStep hm i).1 = (i.1 + 1) % m := by
  rfl

/-- For $m \ge 3$, the cyclic successor `cycleStep hm i` is never equal to `i`. -/
theorem cycleStep_ne_self {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : cycleStep hm i ≠ i := by
  intro h
  have hval : (i.1 + 1) % m = i.1 := congrArg Fin.val h
  by_cases hlt : i.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hlt] at hval
    omega
  · have heq : i.1 + 1 = m := by
      have := i.2
      omega
    rw [heq, Nat.mod_self] at hval
    omega

/-- The cyclic successor `cycleStep hm` on `Fin m` is injective. -/
theorem cycleStep_injective {m : ℕ} (hm : 3 ≤ m) : Function.Injective (cycleStep hm) := by
  intro i j h
  have hval : (i.1 + 1) % m = (j.1 + 1) % m := congrArg Fin.val h
  ext
  have hi := i.2
  have hj := j.2
  by_cases hi' : i.1 + 1 < m <;> by_cases hj' : j.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hval
    omega
  · have hjm : j.1 + 1 = m := by omega
    rw [Nat.mod_eq_of_lt hi', hjm, Nat.mod_self] at hval
    omega
  · have him : i.1 + 1 = m := by omega
    rw [him, Nat.mod_self, Nat.mod_eq_of_lt hj'] at hval
    omega
  · omega

/-- The set of $m$ primal edges $\{\{\sigma(i), \sigma(i + 1 \bmod m)\} : i \in \mathrm{Fin}\ m\}$
forming a simple cycle of length $m \ge 3$ given an injective vertex ordering
$\sigma : \mathrm{Fin}\ m \hookrightarrow V$. -/
def cycleEdgesOfInj [DecidableEq V] {m : ℕ} (hm : 3 ≤ m) (σ : Fin m → V)
    (hσ : Function.Injective σ) : Finset (EdgeNode V) :=
  Finset.univ.image (fun i : Fin m ↦
    mkEdgeNode (σ i) (σ (cycleStep hm i)) (hσ.ne (cycleStep_ne_self hm i).symm))

/-- Definitional equation for `cycleEdgesOfInj`. -/
theorem cycleEdgesOfInj_def [DecidableEq V] {m : ℕ} (hm : 3 ≤ m) (σ : Fin m → V)
    (hσ : Function.Injective σ) :
    cycleEdgesOfInj hm σ hσ =
      Finset.univ.image (fun i : Fin m ↦
        mkEdgeNode (σ i) (σ (cycleStep hm i)) (hσ.ne (cycleStep_ne_self hm i).symm)) := by
  rfl

/-- A set of primal edges $C \subseteq \binom{V}{2}$ is a simple cycle on vertex subset
$A \subseteq V$ if $A$ has size $m \ge 3$ and $C$ is the cycle edge set of a bijection
$\sigma : \mathrm{Fin}\ m \to A$. -/
def IsCycleOn [DecidableEq V] (A : Finset V) (C : Finset (EdgeNode V)) : Prop :=
  ∃ (m : ℕ) (hm : 3 ≤ m) (σ : Fin m → V) (hσ : Function.Injective σ),
    Finset.univ.image σ = A ∧ C = cycleEdgesOfInj hm σ hσ

/-- Definitional characterization of `IsCycleOn`. -/
theorem isCycleOn_def [DecidableEq V] (A : Finset V) (C : Finset (EdgeNode V)) :
    IsCycleOn A C ↔
      ∃ (m : ℕ) (hm : 3 ≤ m) (σ : Fin m → V) (hσ : Function.Injective σ),
        Finset.univ.image σ = A ∧ C = cycleEdgesOfInj hm σ hσ := by
  rfl

/-- A set of primal edges $C \subseteq \binom{V}{2}$ is a Hamiltonian cycle on $V$ if it is a
simple cycle visiting every vertex of $V$. -/
def IsHamiltonianCycle [Fintype V] [DecidableEq V] (C : Finset (EdgeNode V)) : Prop :=
  IsCycleOn Finset.univ C

/-- Definitional characterization of `IsHamiltonianCycle`. -/
theorem isHamiltonianCycle_def [Fintype V] [DecidableEq V] (C : Finset (EdgeNode V)) :
    IsHamiltonianCycle C ↔ IsCycleOn Finset.univ C := by
  rfl

/-- The tour length $L(C) = \sum_{e \in C} L_e$ of an edge set $C \subseteq \binom{V}{2}$. -/
def tourLength (L : EdgeNode V → ℝ) (C : Finset (EdgeNode V)) : ℝ :=
  ∑ e ∈ C, L e

/-- Definitional equation for `tourLength`. -/
theorem tourLength_def (L : EdgeNode V → ℝ) (C : Finset (EdgeNode V)) :
    tourLength L C = ∑ e ∈ C, L e := by
  rfl

end HamiltonianCycles

end Papers.arxiv_2602_05773
end
