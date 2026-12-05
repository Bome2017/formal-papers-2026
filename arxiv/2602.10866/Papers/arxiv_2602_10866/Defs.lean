module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Léo Baty, Axel Parmentier, "Managing delay
   in tail assignment: from minimum turn time to stochastic routing at Air France",
   arXiv:2602.10866v1, https://arxiv.org/abs/2602.10866v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Fintype.Option

/-!
# Activity Schedules, Connection Digraphs, and Route Preprocessing

This module formalizes Section 2.1 and Section 2.2 of Baty and Parmentier (`arXiv:2602.10866v1`)
under standard Lean axioms:

1. **Connection vertices and activity schedules**: the augmented vertex carrier `ConnVertex V`
   adjoining `source` and `sink` terminals to an activity schedule `ActivitySchedule I V K`, and
   the connection digraph `ActivitySchedule.connectionDigraph` with directed acyclicity.
2. **Preprocessing equivalences**: mandatory-connection sparsification `sparsifyMandatory` and
   aircraft-specific subdigraphs `aircraftSubdigraph`, together with exact walk-lifting and
   decision-level equivalences.
3. **Feasible routes and set-partitioning decisions**: aircraft routes `AircraftRoute`, activity
   visitation `routeVisits`, unique prefix extraction on acyclic route digraphs, full schedule
   partitioning `IsFeasibleDecision`, and reduction to flight-leg partitioning.

## Main declarations

- `Papers.arxiv_2602_10866.ConnVertex`, `Papers.arxiv_2602_10866.ActivitySchedule`
- `Papers.arxiv_2602_10866.ActivitySchedule.connectionDigraph`,
  `Papers.arxiv_2602_10866.ActivitySchedule.isAcyclic_connectionDigraph`
- `Papers.arxiv_2602_10866.ActivitySchedule.sparsifyMandatory`,
  `Papers.arxiv_2602_10866.ActivitySchedule.mandatoryConn_arrow_of_mem_vertices`,
  `Papers.arxiv_2602_10866.isFeasibleDecision_sparsifyMandatory_iff`
- `Papers.arxiv_2602_10866.ActivitySchedule.aircraftSubdigraph`,
  `Papers.arxiv_2602_10866.ActivitySchedule.aircraftSubdigraph_walk_iff`
- `Papers.arxiv_2602_10866.AircraftRoute`, `Papers.arxiv_2602_10866.routeVisits`,
  `Papers.arxiv_2602_10866.IsFeasibleDecision`,
  `Papers.arxiv_2602_10866.isFeasibleDecision_iff_legs_partition`,
  `Papers.arxiv_2602_10866.isFeasibleDecision_aircraftSubdigraph_iff`

## Source correspondence

- `main.tex`, Section 2.1 (`main.tex:121–134`):
  `ActivitySchedule`, `ActivitySchedule.allMaintenances`, `ActivitySchedule.eq_of_mem_maintenances`.
- `main.tex`, Section 2.2, eq. (1) (`main.tex:135–172`), Remark 4
  (`main.tex:444–448`), and Remark 7 (`main.tex:934–937`): `ConnVertex`, `connectionDigraph`,
  `isAcyclic_connectionDigraph`, `sparsifyMandatory`, `mandatoryConn_arrow_of_mem_vertices`,
  `isFeasibleDecision_sparsifyMandatory_iff`, `aircraftSubdigraph`, `aircraftSubdigraph_walk_iff`,
  `AircraftRoute`, `IsFeasibleDecision`, `isFeasibleDecision_iff_legs_partition`,
  `isFeasibleDecision_aircraftSubdigraph_iff`.

## Formalization Notes

None.
-/

public section

open Function Relation

namespace Papers.arxiv_2602_10866

/-! ### 1. Connection Graph Vertices -/

/-- Vertex type of a tail-assignment connection digraph, adjoining dummy `source` and `sink`
terminals to the activity type `V`. -/
inductive ConnVertex (V : Type*) where
  /-- Dummy origin vertex preceding every route's first activity. -/
  | source : ConnVertex V
  /-- Scheduled activity vertex wrapping `v : V`. -/
  | act (v : V) : ConnVertex V
  /-- Dummy destination vertex following every route's final activity. -/
  | sink : ConnVertex V
  deriving DecidableEq

/-- Canonical equivalence between `ConnVertex V` and `Option (Option V)`. -/
def ConnVertex.optionOptionEquiv (V : Type*) : ConnVertex V ≃ Option (Option V) where
  toFun | .source => none | .act v => some (some v) | .sink => some none
  invFun | none => .source | some (some v) => .act v | some none => .sink
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with _ | (_ | v) <;> rfl

@[simp] theorem ConnVertex.optionOptionEquiv_symm_none (V : Type*) :
    (ConnVertex.optionOptionEquiv V).symm none = .source := by rfl
@[simp] theorem ConnVertex.optionOptionEquiv_symm_some_none (V : Type*) :
    (ConnVertex.optionOptionEquiv V).symm (some none) = .sink := by rfl
@[simp] theorem ConnVertex.optionOptionEquiv_symm_some_some {V : Type*} (v : V) :
    (ConnVertex.optionOptionEquiv V).symm (some (some v)) = .act v := by rfl

/-- Finite enumeration of `ConnVertex V` from `Fintype V`. -/
instance instFintypeConnVertex {V : Type*} [Fintype V] : Fintype (ConnVertex V) :=
  Fintype.ofEquiv (Option (Option V)) (ConnVertex.optionOptionEquiv V).symm

/-- Finiteness of `ConnVertex V` from `Finite V`. -/
instance instFiniteConnVertex {V : Type*} [Finite V] : Finite (ConnVertex V) :=
  Finite.of_equiv (Option (Option V)) (ConnVertex.optionOptionEquiv V).symm

theorem ConnVertex.act_inj {V : Type*} {u v : V} :
    (ConnVertex.act u : ConnVertex V) = .act v ↔ u = v := (ConnVertex.act.injEq u v).to_iff
theorem ConnVertex.source_ne_act {V : Type*} (v : V) :
    (ConnVertex.source : ConnVertex V) ≠ .act v := nofun
theorem ConnVertex.act_ne_source {V : Type*} (v : V) :
    (ConnVertex.act v : ConnVertex V) ≠ .source := nofun
theorem ConnVertex.act_ne_sink {V : Type*} (v : V) :
    (ConnVertex.act v : ConnVertex V) ≠ .sink := nofun
theorem ConnVertex.sink_ne_act {V : Type*} (v : V) :
    (ConnVertex.sink : ConnVertex V) ≠ .act v := nofun
theorem ConnVertex.source_ne_sink {V : Type*} :
    (ConnVertex.source : ConnVertex V) ≠ .sink := nofun
theorem ConnVertex.sink_ne_source {V : Type*} :
    (ConnVertex.sink : ConnVertex V) ≠ .source := nofun

/-! ### 2. Directed Walk Utilities on Digraphs -/

/-- The vertex list of any `ArrowWalk` equals the list of arrow tails followed by its target. -/
theorem arrowWalk_vertices_eq_map_source_append {W : Type*} {Q : W → W → Type*} {x y : W}
    (p : TauCeti.ArrowWalk Q x y) : p.vertices = p.arrows.map (fun a ↦ a.1) ++ [y] := by
  induction p with
  | nil => rw [TauCeti.ArrowWalk.vertices_nil, TauCeti.ArrowWalk.arrows_nil]; rfl
  | @cons w z q e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.arrows_cons, List.concat_eq_append,
      List.map_append, ih]
    simp

/-- Every non-terminal vertex `y ≠ z` visited by a walk `p : x ⟶ z` in `G` has an outgoing arrow
in `p.arrows` whose head is also visited by `p`. -/
theorem exists_outgoing_arrow_of_mem_vertices_of_ne {W : Type*} {G : Digraph W}
    {x z y : W} (p : TauCeti.ArrowWalk G.AdjHom x z) (hy : y ∈ p.vertices) (hne : y ≠ z) :
    ∃ (y' : W) (h : G.Adj y y'), ⟨y, y', ⟨h⟩⟩ ∈ p.arrows ∧ y' ∈ p.vertices := by
  have hy_map : y ∈ p.arrows.map (fun a ↦ a.1) := by
    rw [arrowWalk_vertices_eq_map_source_append p, List.mem_append, List.mem_singleton] at hy
    exact hy.resolve_right hne
  obtain ⟨⟨y₀, y', e⟩, hmem, hy₀⟩ := List.mem_map.mp hy_map
  subst hy₀
  refine ⟨y', e.down, hmem, ?_⟩
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨y₀, y', e⟩, hmem, rfl⟩)

/-- Every non-initial vertex `y ≠ x` visited by a walk `p : x ⟶ z` in `G` has an incoming arrow
in `p.arrows` whose tail is also visited by `p`. -/
theorem exists_incoming_arrow_of_mem_vertices_of_ne {W : Type*} {G : Digraph W}
    {x z y : W} (p : TauCeti.ArrowWalk G.AdjHom x z) (hy : y ∈ p.vertices) (hne : y ≠ x) :
    ∃ (u : W) (h : G.Adj u y), ⟨u, y, ⟨h⟩⟩ ∈ p.arrows ∧ u ∈ p.vertices := by
  have hy_map : y ∈ p.arrows.map (fun a ↦ a.2.1) := by
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.mem_cons] at hy
    exact hy.resolve_left hne
  obtain ⟨⟨u, y₀, e⟩, hmem, hy₀⟩ := List.mem_map.mp hy_map
  subst hy₀
  exact ⟨u, e.down, hmem, TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows p hmem⟩

private lemma list_eq_of_nodup_map {α β : Type*} {f : α → β} {l : List α}
    (hnodup : (l.map f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hfeq : f a = f b) :
    a = b := by
  induction l with
  | nil => cases ha
  | cons c cs ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp ha with rfl | hacs <;> rcases List.mem_cons.mp hb with rfl | hbcs
    · rfl
    · exact (hnodup.1 (hfeq ▸ List.mem_map.mpr ⟨b, hbcs, rfl⟩)).elim
    · exact (hnodup.1 (hfeq.symm ▸ List.mem_map.mpr ⟨a, hacs, rfl⟩)).elim
    · exact ih hnodup.2 hacs hbcs

/-- On an acyclic digraph `G`, arrows in `p.arrows` are uniquely determined by their tail vertex. -/
theorem arrow_eq_of_mem_arrows_source_eq {W : Type*} {G : Digraph W} (hG : G.IsAcyclic)
    {x z : W} (p : TauCeti.ArrowWalk G.AdjHom x z) {a b : Σ u v, G.AdjHom u v}
    (ha : a ∈ p.arrows) (hb : b ∈ p.arrows) (hsrc : a.1 = b.1) : a = b := by
  have hnodup : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp (hG.isPath_arrowWalk p)
  rw [arrowWalk_vertices_eq_map_source_append] at hnodup
  exact list_eq_of_nodup_map (List.nodup_append.mp hnodup).1 ha hb hsrc

/-- On an acyclic digraph `G`, arrows in `p.arrows` are uniquely determined by their head vertex. -/
theorem arrow_eq_of_mem_arrows_target_eq {W : Type*} {G : Digraph W} (hG : G.IsAcyclic)
    {x z : W} (p : TauCeti.ArrowWalk G.AdjHom x z) {a b : Σ u v, G.AdjHom u v}
    (ha : a ∈ p.arrows) (hb : b ∈ p.arrows) (htgt : a.2.1 = b.2.1) : a = b := by
  have hnodup : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp (hG.isPath_arrowWalk p)
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows] at hnodup
  exact list_eq_of_nodup_map (List.nodup_cons.mp hnodup).2 ha hb htgt

private lemma list_prefix_eq_of_nodup_append {α : Type*} {l₁ r₁ l₂ r₂ : List α} {v : α}
    (hnodup : (l₁ ++ v :: r₁).Nodup) (heq : l₁ ++ v :: r₁ = l₂ ++ v :: r₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      rw [List.nil_append, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, heq₂⟩
      rw [List.nil_append, List.nodup_cons] at hnodup
      exact (hnodup.1 (heq₂ ▸ List.mem_append_right bs List.mem_cons_self)).elim
  | cons a as ih =>
    cases l₂ with
    | nil =>
      rw [List.cons_append, List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, heq₂⟩
      rw [List.cons_append, List.nodup_cons] at hnodup
      exact (hnodup.1 (List.mem_append_right as List.mem_cons_self)).elim
    | cons b bs =>
      rw [List.cons_append, List.cons_append, List.cons.injEq] at heq
      rw [List.cons_append, List.nodup_cons] at hnodup
      exact congrArg₂ List.cons heq.1 (ih hnodup.2 heq.2)

/-- On an acyclic digraph `G`, if a walk factors at `v` in two ways `p₁.comp s₁ = p₂.comp s₂`
with `p₁, p₂ : x ⟶ v`, then the prefix walks coincide: `p₁ = p₂`. -/
theorem prefix_walk_unique_of_comp_eq {W : Type*} {G : Digraph W} (hG : G.IsAcyclic)
    {x v z : W} {p₁ p₂ : TauCeti.ArrowWalk G.AdjHom x v}
    {s₁ s₂ : TauCeti.ArrowWalk G.AdjHom v z} (heq : p₁.comp s₁ = p₂.comp s₂) : p₁ = p₂ := by
  have hnodup : (p₁.comp s₁).vertices.Nodup :=
    (TauCeti.ArrowWalk.isPath_def _).mp (hG.isPath_arrowWalk _)
  have hv := congrArg TauCeti.ArrowWalk.vertices heq
  rw [TauCeti.ArrowWalk.vertices_comp, TauCeti.ArrowWalk.vertices_comp] at hv
  rw [TauCeti.ArrowWalk.vertices_comp] at hnodup
  have hs₁ := TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows s₁
  have hs₂ := TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows s₂
  rw [hs₁] at hnodup; rw [hs₁, hs₂] at hv
  have hdrop : p₁.vertices.dropLast = p₂.vertices.dropLast :=
    list_prefix_eq_of_nodup_append hnodup hv
  have hp₁ : p₁.vertices = p₁.vertices.dropLast ++ [v] := by
    rw [arrowWalk_vertices_eq_map_source_append p₁]; simp
  have hp₂ : p₂.vertices = p₂.vertices.dropLast ++ [v] := by
    rw [arrowWalk_vertices_eq_map_source_append p₂]; simp
  exact TauCeti.ArrowWalk.vertices_injective (hp₁.trans (hdrop ▸ hp₂.symm))

/-- Lift a walk `q` in `D` to a spanning subdigraph `H ≤ D` when all arrows of `q` belong to `H`. -/
theorem exists_liftSubdigraphWalk {W : Type*} {H D : Digraph W} (hle : H ≤ D) {x y : W}
    (q : TauCeti.ArrowWalk D.AdjHom x y) (hq : ∀ a ∈ q.arrows, H.Adj a.1 a.2.1) :
    ∃ p : TauCeti.ArrowWalk H.AdjHom x y,
      Digraph.Hom.mapArrowWalk (⟨id, fun h ↦ hle h⟩ : H.Hom D) p = q := by
  induction q with
  | nil => exact ⟨.nil x, rfl⟩
  | @cons w z q' e ih =>
    obtain ⟨p', hp'⟩ := ih fun a ha ↦ hq a (by
      rw [TauCeti.ArrowWalk.arrows_cons]; exact List.mem_append_left _ ha)
    have he : H.Adj w z := hq ⟨w, z, e⟩ (by
      rw [TauCeti.ArrowWalk.arrows_cons]; exact List.mem_append_right _ (by simp))
    refine ⟨p'.cons ⟨he⟩, ?_⟩
    change TauCeti.ArrowWalk.cons
      (Digraph.Hom.mapArrowWalk (⟨id, fun h ↦ hle h⟩ : H.Hom D) p') ⟨hle he⟩ =
        TauCeti.ArrowWalk.cons q' e
    rw [hp']; cases e; rfl

/-! ### 3. Activity Schedule, Connection Digraph, and Preprocessing -/

/-- Activity schedule over fleet `I`, activities `V`, and airports `K`, partitioning `V` into
flight legs and pairwise-disjoint per-aircraft maintenance sets with scheduled times, airports,
turn times, initial aircraft activities, and mandatory connections. -/
@[ext]
structure ActivitySchedule (I V K : Type*) where
  /-- Subset of activities corresponding to commercial flight legs. -/
  legs : Set V
  /-- Scheduled mandatory maintenance activities assigned to each aircraft `i : I`. -/
  maintenances : I → Set V
  /-- Flight legs are disjoint from every aircraft's maintenance set. -/
  disjoint_legs_maintenances : ∀ i, Disjoint legs (maintenances i)
  /-- Distinct aircraft have disjoint scheduled maintenance sets. -/
  pairwise_disjoint_maintenances : Pairwise fun i j ↦ Disjoint (maintenances i) (maintenances j)
  /-- Every activity in `V` is either a flight leg or a maintenance of some aircraft. -/
  mem_legs_or_maintenances : ∀ v : V, v ∈ legs ∨ ∃ i : I, v ∈ maintenances i
  /-- Departure airport of each activity. -/
  depAirport : V → K
  /-- Arrival airport of each activity. -/
  arrAirport : V → K
  /-- Every maintenance activity starts and ends at the same airport. -/
  maintenance_airport_eq : ∀ i m, m ∈ maintenances i → depAirport m = arrAirport m
  /-- Scheduled departure time of each activity. -/
  schedDep : V → ℝ
  /-- Scheduled arrival time of each activity. -/
  schedArr : V → ℝ
  /-- Every activity has strictly positive scheduled duration. -/
  schedDep_lt_schedArr : ∀ v, schedDep v < schedArr v
  /-- Minimum turn time required before operating each activity in the connection graph. -/
  minTurnTime : V → ℝ
  /-- Minimum turn times are non-negative. -/
  minTurnTime_nonneg : ∀ v, 0 ≤ minTurnTime v
  /-- Scheduled turn time used in operational arrival-to-departure delay propagation. -/
  schedTurnTime : V → ℝ
  /-- Known initial activity assigned to each aircraft at the start of the planning horizon. -/
  firstActivity : I → V
  /-- Pairs of consecutive activities forming mandatory operational connections. -/
  mandatoryConns : Set (V × V)

namespace ActivitySchedule

variable {I V K : Type*} (S : ActivitySchedule I V K)

/-- Union of scheduled maintenance activities across all aircraft in the fleet. -/
def allMaintenances : Set V := ⋃ i : I, S.maintenances i

lemma allMaintenances_def : S.allMaintenances = ⋃ i : I, S.maintenances i := by rfl

@[simp, grind =]
theorem mem_allMaintenances_iff {v : V} : v ∈ S.allMaintenances ↔ ∃ i : I, v ∈ S.maintenances i :=
  by simp [allMaintenances_def]

/-- Flight legs and all maintenances are disjoint. -/
theorem disjoint_legs_allMaintenances : Disjoint S.legs S.allMaintenances := by
  rw [allMaintenances_def]; exact Set.disjoint_iUnion_right.mpr S.disjoint_legs_maintenances

/-- Flight legs and maintenances exhaust the entire activity type `V`. -/
theorem legs_union_allMaintenances_eq_univ : S.legs ∪ S.allMaintenances = Set.univ := by
  rw [allMaintenances_def]
  exact Set.eq_univ_of_forall fun v ↦ (S.mem_legs_or_maintenances v).imp_right Set.mem_iUnion.mpr

/-- No flight leg belongs to any aircraft's maintenance set. -/
theorem not_mem_maintenances_of_mem_legs {v : V} (hv : v ∈ S.legs) (i : I) :
    v ∉ S.maintenances i := Set.disjoint_left.mp (S.disjoint_legs_maintenances i) hv

/-- No maintenance activity is a flight leg. -/
theorem not_mem_legs_of_mem_maintenances {i : I} {m : V} (hm : m ∈ S.maintenances i) :
    m ∉ S.legs := Set.disjoint_right.mp (S.disjoint_legs_maintenances i) hm

/-- Every maintenance activity belongs to a unique aircraft in the fleet. -/
theorem eq_of_mem_maintenances {i j : I} {m : V} (hi : m ∈ S.maintenances i)
    (hj : m ∈ S.maintenances j) : i = j := by
  by_contra hne; exact Set.disjoint_left.mp (S.pairwise_disjoint_maintenances hne) hi hj

/-- Finite set of all flight legs in `S` when `[Fintype V]`. -/
noncomputable def legsFinset [Fintype V] : Finset V := by
  classical exact Finset.univ.filter (fun v ↦ v ∈ S.legs)

@[simp, grind =]
theorem mem_legsFinset [Fintype V] {v : V} : v ∈ S.legsFinset ↔ v ∈ S.legs := by
  classical simp [legsFinset]

/-- Finite set of scheduled maintenances of aircraft `i` in `S` when `[Fintype V]`. -/
noncomputable def maintenancesFinset [Fintype V] (i : I) : Finset V := by
  classical exact Finset.univ.filter (fun v ↦ v ∈ S.maintenances i)

@[simp, grind =]
theorem mem_maintenancesFinset [Fintype V] {i : I} {v : V} :
    v ∈ S.maintenancesFinset i ↔ v ∈ S.maintenances i := by
  classical simp [maintenancesFinset]

/-- Connection digraph on `ConnVertex V`, containing `(source, sink)`, `(source, act v)`,
`(act u, sink)`, and airport- and minimum-turn-compatible transitions `(act u, act v)`. -/
def connectionDigraph : Digraph (ConnVertex V) where
  Adj
    | .source, .source => False
    | .source, .act _ => True
    | .source, .sink => True
    | .act u, .act v =>
        S.arrAirport u = S.depAirport v ∧ S.schedArr u + S.minTurnTime v ≤ S.schedDep v
    | .act _, .sink => True
    | .act _, .source => False
    | .sink, _ => False

/-- Explicit four-case characterization of adjacency in `S.connectionDigraph`. -/
theorem connectionDigraph_adj_def (x y : ConnVertex V) :
    S.connectionDigraph.Adj x y ↔
      (x = .source ∧ y = .sink) ∨ (∃ v, x = .source ∧ y = .act v) ∨
      (∃ u, x = .act u ∧ y = .sink) ∨ ∃ u v, x = .act u ∧ y = .act v ∧
        S.arrAirport u = S.depAirport v ∧ S.schedArr u + S.minTurnTime v ≤ S.schedDep v := by
  cases x <;> cases y <;> simp [connectionDigraph]

@[simp] theorem connectionDigraph_adj_source_act (v : V) :
    S.connectionDigraph.Adj .source (.act v) := by trivial
@[simp] theorem connectionDigraph_adj_act_sink (u : V) :
    S.connectionDigraph.Adj (.act u) .sink := by trivial
@[simp] theorem connectionDigraph_adj_source_sink :
    S.connectionDigraph.Adj .source .sink := by trivial
@[simp, grind =] theorem connectionDigraph_adj_act_act (u v : V) :
    S.connectionDigraph.Adj (.act u) (.act v) ↔
      S.arrAirport u = S.depAirport v ∧ S.schedArr u + S.minTurnTime v ≤ S.schedDep v := by rfl
@[simp] theorem not_connectionDigraph_adj_sink (y : ConnVertex V) :
    ¬ S.connectionDigraph.Adj .sink y := by cases y <;> simp [connectionDigraph]
@[simp] theorem not_connectionDigraph_adj_to_source (x : ConnVertex V) :
    ¬ S.connectionDigraph.Adj x .source := by cases x <;> simp [connectionDigraph]

/-- Any activity-to-activity connection in `S.connectionDigraph` strictly increases `schedDep`. -/
theorem schedDep_lt_of_connectionDigraph_adj {u v : V}
    (h : S.connectionDigraph.Adj (.act u) (.act v)) : S.schedDep u < S.schedDep v := by
  rw [connectionDigraph_adj_act_act] at h
  exact lt_of_lt_of_le (S.schedDep_lt_schedArr u)
    (le_trans (le_add_of_nonneg_right (S.minTurnTime_nonneg v)) h.2)

/-- `ConnVertex.source` is a source vertex of `S.connectionDigraph`. -/
theorem isSource_connectionDigraph_source : S.connectionDigraph.IsSource .source :=
  Digraph.isSource_iff.mpr S.not_connectionDigraph_adj_to_source

/-- `ConnVertex.sink` is a sink vertex of `S.connectionDigraph`. -/
theorem isSink_connectionDigraph_sink : S.connectionDigraph.IsSink .sink :=
  Digraph.isSink_iff.mpr S.not_connectionDigraph_adj_sink

private lemma transGen_connectionDigraph_cases {x y : ConnVertex V}
    (ht : TransGen S.connectionDigraph.Adj x y) :
    (x = .source ∧ y ≠ .source) ∨
      ∃ u, x = .act u ∧ (y = .sink ∨ ∃ v, y = .act v ∧ S.schedDep u < S.schedDep v) := by
  induction ht with
  | @single z hadj =>
    cases x with
    | source => exact .inl ⟨rfl, fun h ↦ S.not_connectionDigraph_adj_to_source .source (h ▸ hadj)⟩
    | act u =>
      cases z with
      | source => exact (S.not_connectionDigraph_adj_to_source _ hadj).elim
      | act v => exact .inr ⟨u, rfl, .inr ⟨v, rfl, S.schedDep_lt_of_connectionDigraph_adj hadj⟩⟩
      | sink => exact .inr ⟨u, rfl, .inl rfl⟩
    | sink => exact (S.not_connectionDigraph_adj_sink _ hadj).elim
  | @tail w z _ hadj ih =>
    rcases ih with ⟨rfl, _⟩ | ⟨u, rfl, rfl | ⟨v, rfl, huv⟩⟩
    · exact .inl ⟨rfl, fun h ↦ S.not_connectionDigraph_adj_to_source w (h ▸ hadj)⟩
    · exact (S.not_connectionDigraph_adj_sink z hadj).elim
    · cases z with
      | source => exact (S.not_connectionDigraph_adj_to_source _ hadj).elim
      | act v' =>
        exact .inr ⟨u, rfl, .inr ⟨v', rfl,
          huv.trans (S.schedDep_lt_of_connectionDigraph_adj hadj)⟩⟩
      | sink => exact .inr ⟨u, rfl, .inl rfl⟩

/-- Positive-length reachability between activities in any `D ≤ S.connectionDigraph` strictly
increases scheduled departure time. -/
theorem schedDep_lt_of_transGen {D : Digraph (ConnVertex V)} (hD : D ≤ S.connectionDigraph)
    {u v : V} (ht : TransGen D.Adj (.act u) (.act v)) : S.schedDep u < S.schedDep v := by
  rcases S.transGen_connectionDigraph_cases (TransGen.mono hD _ _ ht) with
    ⟨h, _⟩ | ⟨u', hu', hsink | ⟨v', hv', hlt⟩⟩
  · cases h
  · cases hsink
  · cases hu'; cases hv'; exact hlt

/-- The connection digraph `S.connectionDigraph` is directed acyclic. -/
theorem isAcyclic_connectionDigraph : S.connectionDigraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]; intro x hxx
  rcases S.transGen_connectionDigraph_cases hxx with ⟨rfl, hne⟩ | ⟨u, rfl, hsink | ⟨v, hv, hlt⟩⟩
  · exact hne rfl
  · cases hsink
  · cases hv; exact lt_irrefl _ hlt

/-- Mandatory-connection sparsification of `D`, deleting all outgoing arcs `(act u, y)` with
`y ≠ act v` whenever `(u, v) ∈ S.mandatoryConns`. -/
def sparsifyMandatory (D : Digraph (ConnVertex V)) : Digraph (ConnVertex V) where
  Adj x y := D.Adj x y ∧ ∀ u v, x = .act u → (u, v) ∈ S.mandatoryConns → y = .act v

lemma sparsifyMandatory_def (D : Digraph (ConnVertex V)) :
    S.sparsifyMandatory D =
      ⟨fun x y ↦ D.Adj x y ∧ ∀ u v, x = .act u → (u, v) ∈ S.mandatoryConns → y = .act v⟩ := by rfl

@[simp, grind =]
theorem sparsifyMandatory_adj (D : Digraph (ConnVertex V)) (x y : ConnVertex V) :
    (S.sparsifyMandatory D).Adj x y ↔
      D.Adj x y ∧ ∀ u v, x = .act u → (u, v) ∈ S.mandatoryConns → y = .act v := by rfl

/-- Mandatory-connection sparsification yields a spanning subdigraph of `D`. -/
theorem sparsifyMandatory_le (D : Digraph (ConnVertex V)) : S.sparsifyMandatory D ≤ D :=
  fun _ _ h ↦ h.1

/-- Canonical inclusion homomorphism from `S.sparsifyMandatory D` into `D`. -/
abbrev sparsifyMandatoryHom (D : Digraph (ConnVertex V)) : (S.sparsifyMandatory D).Hom D :=
  ⟨id, fun h ↦ S.sparsifyMandatory_le D h⟩

/-- Mandatory-connection sparsification preserves directed acyclicity. -/
theorem isAcyclic_sparsifyMandatory {D : Digraph (ConnVertex V)} (hD : D.IsAcyclic) :
    (S.sparsifyMandatory D).IsAcyclic := hD.anti (S.sparsifyMandatory_le D)

/-- In `S.sparsifyMandatory D`, any `source`-to-`sink` walk visiting `act u` for a mandatory
connection `(u, v) ∈ S.mandatoryConns` traverses `(act u, act v)` and visits `act v`. -/
theorem mandatoryConn_arrow_of_mem_vertices {D : Digraph (ConnVertex V)} {u v : V}
    (huv : (u, v) ∈ S.mandatoryConns)
    (p : TauCeti.ArrowWalk (S.sparsifyMandatory D).AdjHom .source .sink)
    (hu : ConnVertex.act u ∈ p.vertices) :
    (∃ h : (S.sparsifyMandatory D).Adj (.act u) (.act v), ⟨.act u, .act v, ⟨h⟩⟩ ∈ p.arrows) ∧
      ConnVertex.act v ∈ p.vertices := by
  obtain ⟨y', h, hmem, hy'⟩ :=
    exists_outgoing_arrow_of_mem_vertices_of_ne p hu (ConnVertex.act_ne_sink u)
  have hy_eq : y' = .act v := (S.sparsifyMandatory_adj D _ _).mp h |>.2 u v rfl huv
  subst hy_eq; exact ⟨⟨h, hmem⟩, hy'⟩

/-- Aircraft-specific preprocessed subdigraph `D^i` of `D`, removing arcs incident to other
aircraft's maintenances, arcs incompatible with starting at `S.firstActivity i`, and arcs that
bypass any scheduled maintenance `m ∈ S.maintenances i`. -/
def aircraftSubdigraph (D : Digraph (ConnVertex V)) (i : I) : Digraph (ConnVertex V) where
  Adj x y :=
    D.Adj x y ∧ (∀ j ≠ i, ∀ m ∈ S.maintenances j, x ≠ .act m ∧ y ≠ .act m) ∧
    ((x = .source → y = .act (S.firstActivity i)) ∧
      (y = .act (S.firstActivity i) → x = .source)) ∧
    ∀ m ∈ S.maintenances i,
      ¬ (x ≠ .act m ∧ y ≠ .act m ∧
          (x = .source ∨ ∃ u, x = .act u ∧ S.schedDep u < S.schedDep m) ∧
          (y = .sink ∨ ∃ w, y = .act w ∧ S.schedDep m ≤ S.schedDep w))

lemma aircraftSubdigraph_def (D : Digraph (ConnVertex V)) (i : I) :
    S.aircraftSubdigraph D i =
      ⟨fun x y ↦ D.Adj x y ∧ (∀ j ≠ i, ∀ m ∈ S.maintenances j, x ≠ .act m ∧ y ≠ .act m) ∧
        ((x = .source → y = .act (S.firstActivity i)) ∧
          (y = .act (S.firstActivity i) → x = .source)) ∧
        ∀ m ∈ S.maintenances i,
          ¬ (x ≠ .act m ∧ y ≠ .act m ∧
              (x = .source ∨ ∃ u, x = .act u ∧ S.schedDep u < S.schedDep m) ∧
              (y = .sink ∨ ∃ w, y = .act w ∧ S.schedDep m ≤ S.schedDep w))⟩ := by rfl

@[simp, grind =]
theorem aircraftSubdigraph_adj (D : Digraph (ConnVertex V)) (i : I) (x y : ConnVertex V) :
    (S.aircraftSubdigraph D i).Adj x y ↔
      D.Adj x y ∧ (∀ j ≠ i, ∀ m ∈ S.maintenances j, x ≠ .act m ∧ y ≠ .act m) ∧
      ((x = .source → y = .act (S.firstActivity i)) ∧
        (y = .act (S.firstActivity i) → x = .source)) ∧
      ∀ m ∈ S.maintenances i,
        ¬ (x ≠ .act m ∧ y ≠ .act m ∧
            (x = .source ∨ ∃ u, x = .act u ∧ S.schedDep u < S.schedDep m) ∧
            (y = .sink ∨ ∃ w, y = .act w ∧ S.schedDep m ≤ S.schedDep w)) := by rfl

/-- `S.aircraftSubdigraph D i` is a spanning subdigraph of `D`. -/
theorem aircraftSubdigraph_le (D : Digraph (ConnVertex V)) (i : I) :
    S.aircraftSubdigraph D i ≤ D := fun x y h ↦ ((S.aircraftSubdigraph_adj D i x y).mp h).1

/-- Canonical inclusion homomorphism from `S.aircraftSubdigraph D i` into `D`. -/
abbrev aircraftSubdigraphHom (D : Digraph (ConnVertex V)) (i : I) :
    (S.aircraftSubdigraph D i).Hom D := ⟨id, fun h ↦ S.aircraftSubdigraph_le D i h⟩

/-- `S.aircraftSubdigraph D i` is acyclic whenever `D ≤ S.connectionDigraph`. -/
theorem isAcyclic_aircraftSubdigraph {D : Digraph (ConnVertex V)} (hD : D ≤ S.connectionDigraph)
    (i : I) : (S.aircraftSubdigraph D i).IsAcyclic :=
  S.isAcyclic_connectionDigraph.anti ((S.aircraftSubdigraph_le D i).trans hD)

/-- `ConnVertex.source` is a source of `S.aircraftSubdigraph D i` when `D ≤ S.connectionDigraph`. -/
theorem isSource_aircraftSubdigraph_source {D : Digraph (ConnVertex V)}
    (hD : D ≤ S.connectionDigraph) (i : I) : (S.aircraftSubdigraph D i).IsSource .source :=
  S.isSource_connectionDigraph_source.anti ((S.aircraftSubdigraph_le D i).trans hD)

/-- `ConnVertex.sink` is a sink of `S.aircraftSubdigraph D i` when `D ≤ S.connectionDigraph`. -/
theorem isSink_aircraftSubdigraph_sink {D : Digraph (ConnVertex V)}
    (hD : D ≤ S.connectionDigraph) (i : I) : (S.aircraftSubdigraph D i).IsSink .sink :=
  S.isSink_connectionDigraph_sink.anti ((S.aircraftSubdigraph_le D i).trans hD)

private lemma head_arrows_fst {W : Type*} {Q : W → W → Type*} {x y : W}
    (p : TauCeti.ArrowWalk Q x y) {a : Σ u v, Q u v} {rest : List (Σ u v, Q u v)}
    (ha : p.arrows = a :: rest) : a.1 = x := by
  induction p generalizing a rest with
  | nil => simp [TauCeti.ArrowWalk.arrows_nil] at ha
  | @cons w z q e ih =>
    rw [TauCeti.ArrowWalk.arrows_cons] at ha
    cases hq : TauCeti.ArrowWalk.arrows q with
    | nil =>
      rw [hq, List.nil_append, List.cons.injEq] at ha
      have hx : x = w :=
        @Quiver.Path.eq_of_length_zero W ⟨Q⟩ x w q (TauCeti.ArrowWalk.arrows_eq_nil_iff.mp hq)
      exact (congrArg Sigma.fst ha.1).symm.trans hx.symm
    | cons b bs =>
      rw [hq, List.cons_append, List.cons.injEq] at ha; exact ha.1 ▸ ih hq

/-- Every `source`-to-`sink` walk in `S.aircraftSubdigraph D i` takes its first step to
`ConnVertex.act (S.firstActivity i)`. -/
theorem aircraftSubdigraph_walk_first_step {D : Digraph (ConnVertex V)} {i : I}
    (p : TauCeti.ArrowWalk (S.aircraftSubdigraph D i).AdjHom .source .sink) :
    p.vertices.tail.head? = some (.act (S.firstActivity i)) := by
  rw [← TauCeti.ArrowWalk.map_target_arrows]
  obtain ⟨a, rest, ha⟩ := List.exists_cons_of_ne_nil
    (TauCeti.ArrowWalk.arrows_ne_nil p ConnVertex.source_ne_sink)
  have hadj := (S.aircraftSubdigraph_adj D i a.1 a.2.1).mp a.2.2.down
  rw [ha, List.map_cons, List.head?_cons, hadj.2.2.1.1 (head_arrows_fst p ha)]

/-- Every `source`-to-`sink` walk in `S.aircraftSubdigraph D i` visits `S.firstActivity i`. -/
theorem aircraftSubdigraph_walk_visits_firstActivity {D : Digraph (ConnVertex V)} {i : I}
    (p : TauCeti.ArrowWalk (S.aircraftSubdigraph D i).AdjHom .source .sink) :
    ConnVertex.act (S.firstActivity i) ∈ p.vertices :=
  List.mem_of_mem_tail (List.mem_of_head? (S.aircraftSubdigraph_walk_first_step p))

/-- No `source`-to-`sink` walk in `S.aircraftSubdigraph D i` visits a maintenance of `j ≠ i`. -/
theorem aircraftSubdigraph_walk_not_visits_other_maintenance {D : Digraph (ConnVertex V)} {i j : I}
    (hj : j ≠ i) {m : V} (hm : m ∈ S.maintenances j)
    (p : TauCeti.ArrowWalk (S.aircraftSubdigraph D i).AdjHom .source .sink) :
    ConnVertex.act m ∉ p.vertices := by
  intro hmem
  obtain ⟨y', hadj, -, -⟩ :=
    exists_outgoing_arrow_of_mem_vertices_of_ne p hmem (ConnVertex.act_ne_sink m)
  exact (((S.aircraftSubdigraph_adj D i _ _).mp hadj).2.1 j hj m hm).1 rfl

/-- Every `source`-to-`sink` walk in `S.aircraftSubdigraph D i` (for `D ≤ S.connectionDigraph`)
visits every scheduled maintenance `m ∈ S.maintenances i`. -/
theorem aircraftSubdigraph_walk_visits_maintenance {D : Digraph (ConnVertex V)}
    (hD : D ≤ S.connectionDigraph) {i : I} {m : V} (hm : m ∈ S.maintenances i)
    (p : TauCeti.ArrowWalk (S.aircraftSubdigraph D i).AdjHom .source .sink) :
    ConnVertex.act m ∈ p.vertices := by
  by_contra hnot
  let C : Set (ConnVertex V) :=
    {x | x = .source ∨ ∃ u, x = .act u ∧ S.schedDep u < S.schedDep m}
  have hs : ConnVertex.source ∈ C := Or.inl rfl
  have ht : ConnVertex.sink ∉ C := by rintro (h | ⟨_, h, -⟩) <;> exact nomatch h
  obtain ⟨x, y, e, he, hxC, hyC⟩ :=
    TauCeti.ArrowWalk.exists_mem_arrows_source_mem_target_notMem p hs ht
  have hx_mem : x ∈ p.vertices := TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows p he
  have hy_mem : y ∈ p.vertices := by
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨x, y, e⟩, he, rfl⟩)
  have hadj := (S.aircraftSubdigraph_adj D i x y).mp e.down
  have hy_after : y = .sink ∨ ∃ w, y = .act w ∧ S.schedDep m ≤ S.schedDep w := by
    cases y with
    | source => exact (S.not_connectionDigraph_adj_to_source x (hD hadj.1)).elim
    | act w => exact .inr ⟨w, rfl, not_lt.mp fun hlt ↦ hyC (.inr ⟨w, rfl, hlt⟩)⟩
    | sink => exact .inl rfl
  exact hadj.2.2.2 m hm ⟨fun h ↦ hnot (h ▸ hx_mem), fun h ↦ hnot (h ▸ hy_mem), hxC, hy_after⟩

private lemma transGen_of_mem_vertices_ne_target {W : Type*} {D : Digraph W} {x y z : W}
    (p : TauCeti.ArrowWalk D.AdjHom x z) (hy : y ∈ p.vertices) (hne : y ≠ z) :
    TransGen D.Adj y z := by
  induction p with
  | nil => simp only [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hy; exact (hne hy).elim
  | @cons w t q e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hy
    rcases hy with hyq | rfl
    · rcases eq_or_ne y w with rfl | hyw
      · exact .single e.down
      · exact (ih hyq hyw).tail e.down
    · exact (hne rfl).elim

private lemma transGen_of_mem_vertices_ne_source {W : Type*} {D : Digraph W} {x y z : W}
    (p : TauCeti.ArrowWalk D.AdjHom x z) (hy : y ∈ p.vertices) (hne : y ≠ x) :
    TransGen D.Adj x y := by
  induction p generalizing y with
  | nil => simp only [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hy; exact (hne hy).elim
  | @cons w t q e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hy
    rcases hy with hyq | rfl
    · exact ih hyq hne
    · rcases eq_or_ne w x with rfl | hwx
      · exact .single e.down
      · refine (ih ?_ hwx).tail e.down
        rw [arrowWalk_vertices_eq_map_source_append]; exact List.mem_append_right _ (by simp)

/-- Exact preprocessing walk equivalence: for `D ≤ S.connectionDigraph`, a `source`-to-`sink` walk
`q` in `D` lifts to `S.aircraftSubdigraph D i` if and only if its first step goes to
`S.firstActivity i`, it visits all maintenances of aircraft `i`, and it visits no maintenance of
any other aircraft `j ≠ i`. -/
theorem aircraftSubdigraph_walk_iff {D : Digraph (ConnVertex V)} (hD : D ≤ S.connectionDigraph)
    (i : I) (q : TauCeti.ArrowWalk D.AdjHom .source .sink) :
    (∃ p : TauCeti.ArrowWalk (S.aircraftSubdigraph D i).AdjHom .source .sink,
        (S.aircraftSubdigraphHom D i).mapArrowWalk p = q) ↔
      q.vertices.tail.head? = some (.act (S.firstActivity i)) ∧
        (∀ m ∈ S.maintenances i, ConnVertex.act m ∈ q.vertices) ∧
        ∀ j ≠ i, ∀ m ∈ S.maintenances j, ConnVertex.act m ∉ q.vertices := by
  constructor
  · rintro ⟨p, rfl⟩
    have hv : ((S.aircraftSubdigraphHom D i).mapArrowWalk p).vertices = p.vertices := by
      rw [Digraph.Hom.vertices_mapArrowWalk]; exact List.map_id _
    exact ⟨hv ▸ S.aircraftSubdigraph_walk_first_step p,
      fun m hm ↦ hv ▸ S.aircraftSubdigraph_walk_visits_maintenance hD hm p,
      fun j hj m hm ↦ hv ▸ S.aircraftSubdigraph_walk_not_visits_other_maintenance hj hm p⟩
  · rintro ⟨hfirst, hmaint, hother⟩
    have hnodup : q.vertices.Nodup :=
      (TauCeti.ArrowWalk.isPath_def q).mp
        ((S.isAcyclic_connectionDigraph.anti hD).isPath_arrowWalk q)
    obtain ⟨a₀, rest, ha₀⟩ := List.exists_cons_of_ne_nil
      (TauCeti.ArrowWalk.arrows_ne_nil q ConnVertex.source_ne_sink)
    have ha₀_fst : a₀.1 = .source := head_arrows_fst q ha₀
    have ha₀_snd : a₀.2.1 = .act (S.firstActivity i) := by
      rw [← TauCeti.ArrowWalk.map_target_arrows, ha₀, List.map_cons, List.head?_cons,
        Option.some.injEq] at hfirst
      exact hfirst
    have hnodup_src : (q.arrows.map (fun a ↦ a.1)).Nodup := by
      rw [arrowWalk_vertices_eq_map_source_append] at hnodup; exact (List.nodup_append.mp hnodup).1
    have hnodup_tgt : (q.arrows.map (fun a ↦ a.2.1)).Nodup := by
      rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows] at hnodup
      exact (List.nodup_cons.mp hnodup).2
    refine exists_liftSubdigraphWalk (S.aircraftSubdigraph_le D i) q ?_
    rintro ⟨x, y, e⟩ hmem
    have hx_mem : x ∈ q.vertices := TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows q hmem
    have hy_mem : y ∈ q.vertices := by
      rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨x, y, e⟩, hmem, rfl⟩)
    rw [S.aircraftSubdigraph_adj]
    refine ⟨e.down, fun j hj m hm ↦ ⟨fun h ↦ hother j hj m hm (h ▸ hx_mem),
      fun h ↦ hother j hj m hm (h ▸ hy_mem)⟩, ⟨?_, ?_⟩, ?_⟩
    · rintro rfl
      rw [ha₀, List.map_cons, List.nodup_cons] at hnodup_src
      rcases List.mem_cons.mp (ha₀ ▸ hmem) with rfl | hrest
      · exact ha₀_snd
      · exact (hnodup_src.1 (ha₀_fst ▸ List.mem_map.mpr ⟨_, hrest, rfl⟩)).elim
    · intro hy_eq
      rw [ha₀, List.map_cons, List.nodup_cons] at hnodup_tgt
      rcases List.mem_cons.mp (ha₀ ▸ hmem) with rfl | hrest
      · exact ha₀_fst
      · exact (hnodup_tgt.1 (ha₀_snd ▸ hy_eq ▸ List.mem_map.mpr ⟨_, hrest, rfl⟩)).elim
    · rintro m hm ⟨hxm, hym, hx_before, hy_after⟩
      obtain ⟨q₁, q₂, hq_eq⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows hmem
      have hm_mem : ConnVertex.act m ∈ q.vertices := hmaint m hm
      rw [hq_eq, TauCeti.ArrowWalk.vertices_comp, TauCeti.ArrowWalk.vertices_nil_cons_comp,
        List.mem_append, List.mem_cons] at hm_mem
      rcases hm_mem with hm₁ | rfl | hm₂
      · have htr := transGen_of_mem_vertices_ne_target q₁ (List.dropLast_subset _ hm₁) hxm.symm
        rcases hx_before with rfl | ⟨u, rfl, hlt⟩
        · obtain ⟨z, -, hzs⟩ := TransGen.tail'_iff.mp htr
          exact S.not_connectionDigraph_adj_to_source z (hD hzs)
        · exact lt_asymm hlt (S.schedDep_lt_of_transGen hD htr)
      · exact hxm rfl
      · have htr := transGen_of_mem_vertices_ne_source q₂ hm₂ hym.symm
        rcases hy_after with rfl | ⟨w, rfl, hle⟩
        · obtain ⟨z, hsz, -⟩ := TransGen.head'_iff.mp htr
          exact S.not_connectionDigraph_adj_sink z (hD hsz)
        · exact not_lt_of_ge hle (S.schedDep_lt_of_transGen hD htr)

end ActivitySchedule

/-! ### 4. Feasible Routes and Tail Assignment Decisions -/

/-- A feasible route for aircraft `i` in `D` is a directed `source`-to-`sink` walk in `D i`. -/
abbrev AircraftRoute {I V : Type*} (D : I → Digraph (ConnVertex V)) (i : I) : Type _ :=
  TauCeti.ArrowWalk (D i).AdjHom .source .sink

/-- Predicate asserting that a `source`-to-`sink` walk `r` visits activity `v : V`. -/
def routeVisits {V : Type*} {G : Digraph (ConnVertex V)}
    (r : TauCeti.ArrowWalk G.AdjHom .source .sink) (v : V) : Prop := ConnVertex.act v ∈ r.vertices

lemma routeVisits_def {V : Type*} {G : Digraph (ConnVertex V)}
    (r : TauCeti.ArrowWalk G.AdjHom .source .sink) (v : V) :
    routeVisits r v = (ConnVertex.act v ∈ r.vertices) := by rfl

@[simp, grind =]
theorem routeVisits_iff {V : Type*} {G : Digraph (ConnVertex V)}
    {r : TauCeti.ArrowWalk G.AdjHom .source .sink} {v : V} :
    routeVisits r v ↔ ConnVertex.act v ∈ r.vertices := by rfl

/-- Pushing a route along a spanning subdigraph inclusion `(⟨id, h⟩ : H.Hom D)` preserves
`routeVisits` for every activity `v : V`. -/
theorem routeVisits_mapArrowWalk_id {V : Type*} {H D : Digraph (ConnVertex V)} (hle : H ≤ D)
    (r : TauCeti.ArrowWalk H.AdjHom .source .sink) (v : V) :
    routeVisits (Digraph.Hom.mapArrowWalk (⟨id, fun h ↦ hle h⟩ : H.Hom D) r) v ↔
      routeVisits r v := by
  rw [routeVisits_iff, routeVisits_iff, Digraph.Hom.vertices_mapArrowWalk]
  change ConnVertex.act v ∈ List.map id r.vertices ↔ _
  rw [List.map_id]

private lemma mem_arrows_mapArrowWalk_id {W : Type*} {H D : Digraph W} (hle : H ≤ D)
    {a b x y : W} {h : H.Adj x y} (p : TauCeti.ArrowWalk H.AdjHom a b)
    (hmem : ⟨x, y, ⟨h⟩⟩ ∈ p.arrows) :
    ⟨x, y, ⟨hle h⟩⟩ ∈
      (Digraph.Hom.mapArrowWalk (⟨id, fun h' ↦ hle h'⟩ : H.Hom D) p).arrows := by
  induction p with
  | nil => simp [TauCeti.ArrowWalk.arrows_nil] at hmem
  | @cons w z q e ih =>
    rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hmem
    change _ ∈ TauCeti.ArrowWalk.arrows
      (TauCeti.ArrowWalk.cons
        (Digraph.Hom.mapArrowWalk (⟨id, fun h' ↦ hle h'⟩ : H.Hom D) q) ⟨hle e.down⟩)
    rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
    rcases hmem with hq | heq
    · exact Or.inl (ih hq)
    · have hx : x = w := congrArg Sigma.fst heq
      have hy : y = z := congrArg (fun t ↦ t.2.1) heq
      subst hx hy; exact Or.inr rfl

/-- A fleet routing assignment `routes` is a feasible tail-assignment decision if every activity in
`V` is visited by the route of a unique aircraft. -/
def IsFeasibleDecision {I V : Type*} (D : I → Digraph (ConnVertex V))
    (routes : ∀ i : I, AircraftRoute D i) : Prop := ∀ v : V, ∃! i : I, routeVisits (routes i) v

lemma isFeasibleDecision_def {I V : Type*} (D : I → Digraph (ConnVertex V))
    (routes : ∀ i : I, AircraftRoute D i) :
    IsFeasibleDecision D routes = ∀ v : V, ∃! i : I, routeVisits (routes i) v := by rfl

@[simp, grind =]
theorem isFeasibleDecision_iff {I V : Type*} {D : I → Digraph (ConnVertex V)}
    {routes : ∀ i : I, AircraftRoute D i} :
    IsFeasibleDecision D routes ↔ ∀ v : V, ∃! i : I, routeVisits (routes i) v := by rfl

/-- Exact mandatory-connection preprocessing equivalence at the decision level: on acyclic route
digraphs `D i`, a feasible decision `routes` lifts to `fun i ↦ S.sparsifyMandatory (D i)` if and
only if every mandatory connection `(u, v) ∈ S.mandatoryConns` is traversed as an arc by some
aircraft's route. -/
theorem isFeasibleDecision_sparsifyMandatory_iff {I V K : Type*} (S : ActivitySchedule I V K)
    {D : I → Digraph (ConnVertex V)} (hacyc : ∀ i, (D i).IsAcyclic)
    {routes : ∀ i : I, AircraftRoute D i} (hfeas : IsFeasibleDecision D routes) :
    (∃ routes' : ∀ i : I, AircraftRoute (fun i ↦ S.sparsifyMandatory (D i)) i,
        ∀ i, (S.sparsifyMandatoryHom (D i)).mapArrowWalk (routes' i) = routes i) ↔
      ∀ u v : V, (u, v) ∈ S.mandatoryConns →
        ∃ (i : I) (h : (D i).Adj (.act u) (.act v)),
          ⟨.act u, .act v, ⟨h⟩⟩ ∈ (routes i).arrows := by
  constructor
  · rintro ⟨routes', hmap⟩ u v huv
    obtain ⟨i, hi, -⟩ := hfeas u
    have hu' : ConnVertex.act u ∈ (routes' i).vertices := by
      have hv := routeVisits_mapArrowWalk_id (S.sparsifyMandatory_le (D i)) (routes' i) u
      exact (hmap i ▸ hv).mp hi
    obtain ⟨⟨h', hmem'⟩, -⟩ := S.mandatoryConn_arrow_of_mem_vertices huv (routes' i) hu'
    refine ⟨i, (S.sparsifyMandatory_le (D i)) h', ?_⟩
    rw [← hmap i]
    exact mem_arrows_mapArrowWalk_id (S.sparsifyMandatory_le (D i)) (routes' i) hmem'
  · intro hmand
    have hlift : ∀ i : I, ∃ p : AircraftRoute (fun j ↦ S.sparsifyMandatory (D j)) i,
        (S.sparsifyMandatoryHom (D i)).mapArrowWalk p = routes i := by
      intro i
      refine exists_liftSubdigraphWalk (S.sparsifyMandatory_le (D i)) (routes i) ?_
      rintro ⟨x, y, e⟩ hmem
      rw [S.sparsifyMandatory_adj]
      refine ⟨e.down, ?_⟩
      rintro u v rfl huv
      obtain ⟨j, h_uv, hmem_j⟩ := hmand u v huv
      have hi_u : routeVisits (routes i) u :=
        TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows (routes i) hmem
      have hj_u : routeVisits (routes j) u :=
        TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows (routes j) hmem_j
      obtain ⟨k, _, hk_uniq⟩ := hfeas u
      have hij : j = i := (hk_uniq j hj_u).trans (hk_uniq i hi_u).symm
      subst hij
      have ha_eq := arrow_eq_of_mem_arrows_source_eq (hacyc j) (routes j) hmem hmem_j rfl
      exact congrArg (fun t ↦ t.2.1) ha_eq
    exact ⟨fun i ↦ (hlift i).choose, fun i ↦ (hlift i).choose_spec⟩

/-- When each aircraft's route visits all of its own scheduled maintenances and none of any other
aircraft's maintenances, partitioning `V` is equivalent to partitioning `S.legs`. -/
theorem isFeasibleDecision_iff_legs_partition {I V K : Type*} (S : ActivitySchedule I V K)
    {D : I → Digraph (ConnVertex V)} {routes : ∀ i : I, AircraftRoute D i}
    (hm_mem : ∀ i : I, ∀ m ∈ S.maintenances i, routeVisits (routes i) m)
    (hm_not : ∀ i j : I, j ≠ i → ∀ m ∈ S.maintenances j, ¬ routeVisits (routes i) m) :
    IsFeasibleDecision D routes ↔ ∀ ℓ ∈ S.legs, ∃! i : I, routeVisits (routes i) ℓ := by
  rw [isFeasibleDecision_iff]
  refine ⟨fun h ℓ _ ↦ h ℓ, fun hlegs v ↦ ?_⟩
  rcases S.mem_legs_or_maintenances v with hv | ⟨i, hi⟩
  · exact hlegs v hv
  · refine ⟨i, hm_mem i v hi, fun j hj ↦ ?_⟩
    by_contra hne; exact hm_not j i (Ne.symm hne) v hi hj

/-- On preprocessed aircraft subdigraphs `fun i ↦ S.aircraftSubdigraph (G i) i` with
`G i ≤ S.connectionDigraph`, full schedule feasibility is equivalent to flight-leg partitioning. -/
theorem isFeasibleDecision_aircraftSubdigraph_iff {I V K : Type*} (S : ActivitySchedule I V K)
    {G : I → Digraph (ConnVertex V)} (hG : ∀ i, G i ≤ S.connectionDigraph)
    (routes : ∀ i : I, AircraftRoute (fun i ↦ S.aircraftSubdigraph (G i) i) i) :
    IsFeasibleDecision (fun i ↦ S.aircraftSubdigraph (G i) i) routes ↔
      ∀ ℓ ∈ S.legs, ∃! i : I, routeVisits (routes i) ℓ :=
  isFeasibleDecision_iff_legs_partition S
    (fun i _ hm ↦ S.aircraftSubdigraph_walk_visits_maintenance (hG i) hm (routes i))
    (fun i _ hj _ hm ↦ S.aircraftSubdigraph_walk_not_visits_other_maintenance hj hm (routes i))

end Papers.arxiv_2602_10866
