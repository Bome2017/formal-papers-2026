module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryosuke Mizuno, "New lower bounds for the
   degree/diameter problem via interaction with a browser-accessible LLM", arXiv:2606.15860
   (v1), https://arxiv.org/abs/2606.15860v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2606_15860.VoltageLift
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Regular

import Mathlib.Tactic.FinCases

/-!
# The 144-Vertex Voltage-Lift Controller (`arXiv:2606.15860v1`, Appendix A.5)

This module formalizes Appendix A.5 of Ryosuke Mizuno, *New lower
bounds for the degree/diameter problem via interaction with a browser-accessible LLM*
(`arXiv:2606.15860v1`), constructing the 6-vertex, 12-edge 4-regular base multigraph `B`, its
`(ZMod 4 × ZMod 6)`-valued voltage assignment, and the resulting 144-vertex regular voltage lift
controller `C = B^γ` under standard Lean axioms:

- **Base multigraph and voltage assignment**: `baseMultigraph` on `Fin 6`
  with edge type `Fin 12`, proved loopless, connected, and 4-regular, together with `baseVoltage`
  into `ZMod 4 × ZMod 6`.
- **144-vertex controller lift**: `controllerMultigraph`, `controllerGraph`, decidable adjacency,
  vertex count `card_controllerVertex` (`144`), explicit inverse-consistent 4-symbol dart labeling
  `controllerLabeling`, 4-regularity, closed-walk connectivity via `(0, 5)` and `(1, 2)`,
  condition `(A.0)` for `s = 5`, and the exact-NB-5 controller theorem.

## Main declarations

- `Papers.arxiv_2606_15860.baseMultigraph`, `Papers.arxiv_2606_15860.baseVoltage`
- `Papers.arxiv_2606_15860.controllerMultigraph`, `Papers.arxiv_2606_15860.controllerGraph`
- `Papers.arxiv_2606_15860.card_controllerVertex`
- `Papers.arxiv_2606_15860.controllerLabeling`
- `Papers.arxiv_2606_15860.controllerGraph_isRegularOfDegree_four`
- `Papers.arxiv_2606_15860.controllerGraph_connected`
- `Papers.arxiv_2606_15860.baseMultigraph_exists_nb5_walk_of_voltage`
- `Papers.arxiv_2606_15860.controllerGraph_isExactNBController_five`
-/

public section

namespace Papers.arxiv_2606_15860

open scoped Graph

/-! ### 1. Six-Vertex Base Multigraph and `C_4 × C_6` Voltage Assignment -/

/-- Forward endpoint pair `(u, v)` and `(ZMod 4 × ZMod 6)` voltage for each of the 12 base edges
of `B`. -/
def baseEdgeEntry (e : Fin 12) : Fin 6 × Fin 6 × (ZMod 4 × ZMod 6) :=
  match e.val with
  | 0 => (0, 2, (1, 0))
  | 1 => (0, 3, (2, 4))
  | 2 => (0, 4, (2, 0))
  | 3 => (0, 4, (2, 5))
  | 4 => (1, 2, (1, 2))
  | 5 => (1, 3, (3, 5))
  | 6 => (1, 5, (1, 1))
  | 7 => (1, 5, (1, 0))
  | 8 => (2, 4, (2, 2))
  | 9 => (2, 5, (1, 5))
  | 10 => (3, 4, (1, 5))
  | _ => (3, 5, (3, 1))

private theorem baseEdgeEntry_ne (e : Fin 12) :
    (baseEdgeEntry e).1 ≠ (baseEdgeEntry e).2.1 := by
  fin_cases e <;> decide

/-- Two-element boundary map `Fin 12 → {p : Sym2 (Fin 6) // ¬ p.IsDiag}` defining `B`. -/
def baseBoundary (e : Fin 12) : {p : Sym2 (Fin 6) // ¬ p.IsDiag} :=
  ⟨s((baseEdgeEntry e).1, (baseEdgeEntry e).2.1),
    fun h ↦ baseEdgeEntry_ne e (Sym2.mk_isDiag_iff.mp h)⟩

@[simp]
theorem baseBoundary_coe (e : Fin 12) :
    (baseBoundary e).1 = s((baseEdgeEntry e).1, (baseEdgeEntry e).2.1) := by
  rfl

/-- Concrete 6-vertex, 12-edge loopless base multigraph `B`. -/
def baseMultigraph : Graph (Fin 6) (Fin 12) :=
  multigraphOfBoundary baseBoundary

@[simp]
theorem vertexSet_baseMultigraph : V(baseMultigraph) = Set.univ := by
  simp [baseMultigraph]

@[simp]
theorem edgeSet_baseMultigraph : E(baseMultigraph) = Set.univ := by
  simp [baseMultigraph]

@[simp]
theorem isLink_baseMultigraph_iff (e : Fin 12) (u v : Fin 6) :
    baseMultigraph.IsLink e u v ↔
      s((baseEdgeEntry e).1, (baseEdgeEntry e).2.1) = s(u, v) := by
  simp [baseMultigraph]

/-- `baseMultigraph` is loopless. -/
instance instLooplessBaseMultigraph : baseMultigraph.Loopless := by
  dsimp only [baseMultigraph]
  infer_instance

theorem baseMultigraph_loopless : baseMultigraph.Loopless :=
  inferInstance

/-- Finset of the four incident edges at each vertex of `baseMultigraph`. -/
def baseIncidentFinset (u : Fin 6) : Finset (Fin 12) :=
  match u.val with
  | 0 => {0, 1, 2, 3}
  | 1 => {4, 5, 6, 7}
  | 2 => {0, 4, 8, 9}
  | 3 => {1, 5, 10, 11}
  | 4 => {2, 3, 8, 10}
  | _ => {6, 7, 9, 11}

theorem mem_incidenceSet_baseMultigraph_iff (u : Fin 6) (e : Fin 12) :
    e ∈ baseMultigraph.incidenceSet u ↔ e ∈ baseIncidentFinset u := by
  change (∃ v : Fin 6, baseMultigraph.IsLink e u v) ↔ e ∈ baseIncidentFinset u
  simp only [isLink_baseMultigraph_iff]
  revert e
  fin_cases u <;> decide

theorem incidenceSet_baseMultigraph_eq (u : Fin 6) :
    baseMultigraph.incidenceSet u = (baseIncidentFinset u : Set (Fin 12)) := by
  ext e
  exact mem_incidenceSet_baseMultigraph_iff u e

/-- Every vertex of `baseMultigraph` has degree 4. -/
theorem baseMultigraph_degree (u : Fin 6) : baseMultigraph.degree u = 4 := by
  have hfin : (baseMultigraph.incidenceSet u).Finite := Set.toFinite _
  have hloop : baseMultigraph.loopSet u = ∅ := by
    ext e
    simp
  rw [Graph.degree_eq_ncard_add_ncard hfin, hloop, Set.ncard_empty, add_zero,
    incidenceSet_baseMultigraph_eq, Set.ncard_coe_finset]
  fin_cases u <;> decide

/-- `baseMultigraph` is 4-regular (`Graph.IsRegularOfDegree 4`). -/
theorem baseMultigraph_isRegularOfDegree_four : baseMultigraph.IsRegularOfDegree 4 := by
  rw [Graph.isRegularOfDegree_def]
  intro u _
  rw [incidenceSet_baseMultigraph_eq, Set.encard_coe_eq_coe_finsetCard]
  norm_cast
  fin_cases u <;> decide

/-- Every vertex of `baseMultigraph` is reachable from `0`. -/
theorem baseMultigraph_reachable_zero (v : Fin 6) : baseMultigraph.Reachable 0 v := by
  have h02 : baseMultigraph.IsLink 0 0 2 := by simp [baseEdgeEntry]
  have h03 : baseMultigraph.IsLink 1 0 3 := by simp [baseEdgeEntry]
  have h04 : baseMultigraph.IsLink 2 0 4 := by simp [baseEdgeEntry]
  have h21 : baseMultigraph.IsLink 4 2 1 := by simp [baseEdgeEntry, Sym2.eq_swap]
  have h25 : baseMultigraph.IsLink 9 2 5 := by simp [baseEdgeEntry]
  fin_cases v
  · exact Graph.Reachable.refl (by simp)
  · exact (Graph.Walk.cons 0 h02 (.cons 4 h21 .nil)).reachable (by simp)
  · exact h02.reachable
  · exact h03.reachable
  · exact h04.reachable
  · exact (Graph.Walk.cons 0 h02 (.cons 9 h25 .nil)).reachable (by simp)

/-- `baseMultigraph` is connected. -/
theorem baseMultigraph_connected : baseMultigraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, by simp⟩, fun x y _ _ ↦ ?_⟩
  exact (baseMultigraph_reachable_zero x).symm.trans (baseMultigraph_reachable_zero y)

/-- Concrete `(ZMod 4 × ZMod 6)`-valued voltage assignment on `baseMultigraph`: assigns `+v` on
the forward orientation `(u_e, e, v_e)` and `-v` on the reverse orientation `(v_e, e, u_e)`. -/
def baseVoltage : VoltageAssignment baseMultigraph (ZMod 4 × ZMod 6) where
  toFun d :=
    if d.src = (baseEdgeEntry d.edge).1 then (baseEdgeEntry d.edge).2.2
    else -(baseEdgeEntry d.edge).2.2
  map_reverse d := by
    have hlink := (isLink_baseMultigraph_iff d.edge d.src d.dst).mp d.isLink
    have hne := baseEdgeEntry_ne d.edge
    rcases Sym2.eq_iff.mp hlink with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [DirectedEdge.src_reverse, ← h1, ← h2, hne.symm]
    · simp [DirectedEdge.src_reverse, ← h1, ← h2, hne.symm]

theorem baseVoltage_apply (d : DirectedEdge baseMultigraph) :
    baseVoltage d =
      if d.src = (baseEdgeEntry d.edge).1 then (baseEdgeEntry d.edge).2.2
      else -(baseEdgeEntry d.edge).2.2 := by
  rfl

/-- Regular voltage lift multigraph `C = B^γ` on `Fin 6 × (ZMod 4 × ZMod 6)`. -/
def controllerMultigraph :
    Graph (Fin 6 × (ZMod 4 × ZMod 6)) (VoltageLiftEdge baseVoltage) :=
  voltageLift baseMultigraph baseVoltage

/-- Simple undirected 144-vertex controller graph `C` on `Fin 6 × (ZMod 4 × ZMod 6)`. -/
def controllerGraph : SimpleGraph (Fin 6 × (ZMod 4 × ZMod 6)) :=
  voltageLiftSimpleGraph baseMultigraph baseVoltage

/-- Number of vertices of the controller graph is `6 * 4 * 6 = 144`. -/
theorem card_controllerVertex :
    Fintype.card (Fin 6 × (ZMod 4 × ZMod 6)) = 144 := by
  simp [Fintype.card_prod, ZMod.card]

/-! ### 2. Four-Port Decomposition, Decidable Adjacency, and Parallel-Voltage Distinctness -/

/-- Decomposition of the 24 directed edges of `baseMultigraph` into 4 outgoing ports
`[a, a⁻¹, b, b⁻¹]` at each vertex `u : Fin 6`, returning `(edge, dst, voltage)`. -/
def basePort (u : Fin 6) (t : Fin 4) : Fin 12 × Fin 6 × (ZMod 4 × ZMod 6) :=
  match u.val, t.val with
  | 0, 0 => (0, 2, (1, 0)) | 0, 1 => (2, 4, (2, 0))
  | 0, 2 => (1, 3, (2, 4)) | 0, _ => (3, 4, (2, 5))
  | 1, 0 => (5, 3, (3, 5)) | 1, 1 => (6, 5, (1, 1))
  | 1, 2 => (4, 2, (1, 2)) | 1, _ => (7, 5, (1, 0))
  | 2, 0 => (9, 5, (1, 5)) | 2, 1 => (0, 0, (3, 0))
  | 2, 2 => (8, 4, (2, 2)) | 2, _ => (4, 1, (3, 4))
  | 3, 0 => (10, 4, (1, 5)) | 3, 1 => (5, 1, (1, 1))
  | 3, 2 => (11, 5, (3, 1)) | 3, _ => (1, 0, (2, 2))
  | 4, 0 => (2, 0, (2, 0)) | 4, 1 => (10, 3, (3, 1))
  | 4, 2 => (3, 0, (2, 1)) | 4, _ => (8, 2, (2, 4))
  | _, 0 => (6, 1, (3, 5)) | _, 1 => (9, 2, (3, 1))
  | _, 2 => (7, 1, (3, 0)) | _, _ => (11, 3, (1, 5))

private theorem basePort_isLink (u : Fin 6) (t : Fin 4) :
    baseMultigraph.IsLink (basePort u t).1 u (basePort u t).2.1 := by
  rw [isLink_baseMultigraph_iff]
  fin_cases u <;> fin_cases t <;> decide

/-- Directed edge of `baseMultigraph` corresponding to port `t : Fin 4` at vertex `u : Fin 6`. -/
def basePortDirectedEdge (u : Fin 6) (t : Fin 4) : DirectedEdge baseMultigraph :=
  ⟨u, (basePort u t).1, (basePort u t).2.1, basePort_isLink u t⟩

@[simp]
theorem baseVoltage_basePortDirectedEdge (u : Fin 6) (t : Fin 4) :
    baseVoltage (basePortDirectedEdge u t) = (basePort u t).2.2 := by
  rw [baseVoltage_apply]
  fin_cases u <;> fin_cases t <;> decide

private theorem exists_port_of_directedEdge (d : DirectedEdge baseMultigraph) :
    ∃ t : Fin 4, d = basePortDirectedEdge d.src t := by
  rcases d with ⟨src, edge, dst, hLink⟩
  have hsym := (isLink_baseMultigraph_iff edge src dst).mp hLink
  have hdec : ∀ (s d' : Fin 6) (e : Fin 12),
      s((baseEdgeEntry e).1, (baseEdgeEntry e).2.1) = s(s, d') →
      ∃ t : Fin 4, (basePort s t).1 = e ∧ (basePort s t).2.1 = d' := by
    intro s
    fin_cases s <;> decide
  rcases hdec src dst edge hsym with ⟨t, he, hd⟩
  exact ⟨t, DirectedEdge.ext rfl he.symm hd.symm⟩

/-- Adjacency in `controllerGraph` characterized via the 4 outgoing ports at `p.1`. -/
theorem controllerGraph_adj_iff_port (p q : Fin 6 × (ZMod 4 × ZMod 6)) :
    controllerGraph.Adj p q ↔
      ∃ t : Fin 4, (basePort p.1 t).2.1 = q.1 ∧ q.2 = p.2 + (basePort p.1 t).2.2 := by
  dsimp only [controllerGraph]
  rw [voltageLiftSimpleGraph_adj_iff]
  constructor
  · rintro ⟨d, hsrc, hdst, hq⟩
    rcases exists_port_of_directedEdge d with ⟨t, hd⟩
    refine ⟨t, ?_, ?_⟩
    · have hd_dst : d.dst = (basePort d.src t).2.1 := congrArg DirectedEdge.dst hd
      rw [← hsrc, ← hd_dst, hdst]
    · rw [hd, baseVoltage_basePortDirectedEdge, hsrc] at hq
      exact hq
  · rintro ⟨t, hdst, hq⟩
    exact ⟨basePortDirectedEdge p.1 t, rfl, hdst,
      by rw [baseVoltage_basePortDirectedEdge]; exact hq⟩

/-- Computable `DecidableRel` instance for `controllerGraph.Adj`. -/
instance instDecidableRelControllerGraphAdj : DecidableRel controllerGraph.Adj := fun p q ↦
  decidable_of_iff
    (∃ t : Fin 4, (basePort p.1 t).2.1 = q.1 ∧ q.2 = p.2 + (basePort p.1 t).2.2)
    (controllerGraph_adj_iff_port p q).symm

/-- Distinct outgoing ports from the same base vertex never share both destination and voltage. -/
private theorem basePort_inj_of_dst_voltage {u : Fin 6} {t₁ t₂ : Fin 4}
    (hdst : (basePort u t₁).2.1 = (basePort u t₂).2.1)
    (hγ : (basePort u t₁).2.2 = (basePort u t₂).2.2) :
    t₁ = t₂ := by
  revert t₁ t₂ hdst hγ
  fin_cases u <;> decide

/-- Parallel directed edges of `baseMultigraph` always carry distinct voltages. -/
theorem baseVoltage_eq_of_src_eq_of_dst_eq {d₁ d₂ : DirectedEdge baseMultigraph}
    (hsrc : d₁.src = d₂.src) (hdst : d₁.dst = d₂.dst)
    (hγ : baseVoltage d₁ = baseVoltage d₂) :
    d₁ = d₂ := by
  rcases exists_port_of_directedEdge d₁ with ⟨t₁, hd₁⟩
  rcases exists_port_of_directedEdge d₂ with ⟨t₂, hd₂⟩
  have hdst' : (basePort d₁.src t₁).2.1 = (basePort d₁.src t₂).2.1 := by
    have h1 : d₁.dst = (basePort d₁.src t₁).2.1 := congrArg DirectedEdge.dst hd₁
    have h2 : d₂.dst = (basePort d₂.src t₂).2.1 := congrArg DirectedEdge.dst hd₂
    rw [← h1, hdst, h2, hsrc]
  have hγ' : (basePort d₁.src t₁).2.2 = (basePort d₁.src t₂).2.2 := by
    have v1 := hγ
    rw [hd₁, hd₂, baseVoltage_basePortDirectedEdge, baseVoltage_basePortDirectedEdge,
      ← hsrc] at v1
    exact v1
  have ht : t₁ = t₂ := basePort_inj_of_dst_voltage hdst' hγ'
  rw [hd₁, hd₂, hsrc, ht]

private def portInv (s : Fin 4) : Fin 4 :=
  match s.val with
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | _ => 2

private theorem fourSymbolAlphabet_inv_eq_portInv (s : Fin 4) :
    fourSymbolAlphabet.inv s = portInv s := by
  fin_cases s <;> simp [portInv]

/-- Explicit inverse-consistent dart labeling of `controllerGraph` over `fourSymbolAlphabet`
induced by the two oriented Hamiltonian 6-cycles on `baseMultigraph`. -/
noncomputable def controllerLabeling :
    InverseConsistentLabeling controllerGraph fourSymbolAlphabet where
  label d := Classical.choose ((controllerGraph_adj_iff_port d.fst d.snd).mp d.adj)
  bijective_out := by
    rintro ⟨u, h⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq
      dsimp only at heq
      have hspec₁ := Classical.choose_spec ((controllerGraph_adj_iff_port (u, h) q₁).mp hq₁)
      have hspec₂ := Classical.choose_spec ((controllerGraph_adj_iff_port (u, h) q₂).mp hq₂)
      rw [heq] at hspec₁
      exact Subtype.ext (Prod.ext (hspec₁.1.symm.trans hspec₂.1) (hspec₁.2.trans hspec₂.2.symm))
    · intro t
      have hadj : controllerGraph.Adj (u, h) ((basePort u t).2.1, h + (basePort u t).2.2) :=
        (controllerGraph_adj_iff_port _ _).mpr ⟨t, rfl, rfl⟩
      refine ⟨⟨((basePort u t).2.1, h + (basePort u t).2.2), hadj⟩, ?_⟩
      dsimp only
      have hspec := Classical.choose_spec ((controllerGraph_adj_iff_port _ _).mp hadj)
      exact basePort_inj_of_dst_voltage hspec.1 (add_left_cancel hspec.2.symm)
  label_symm := by
    rintro ⟨⟨⟨u, h₁⟩, ⟨v, h₂⟩⟩, hadj⟩
    have hspec := Classical.choose_spec ((controllerGraph_adj_iff_port (u, h₁) (v, h₂)).mp hadj)
    set t := Classical.choose ((controllerGraph_adj_iff_port (u, h₁) (v, h₂)).mp hadj)
    have hsymSpec := Classical.choose_spec
      ((controllerGraph_adj_iff_port (v, h₂) (u, h₁)).mp hadj.symm)
    set t' := Classical.choose ((controllerGraph_adj_iff_port (v, h₂) (u, h₁)).mp hadj.symm)
    dsimp only at hspec hsymSpec
    have hrev : ∀ (x : Fin 6) (s : Fin 4),
        (basePort (basePort x s).2.1 (portInv s)).2.1 = x ∧
          (basePort (basePort x s).2.1 (portInv s)).2.2 = -(basePort x s).2.2 := by
      intro x s
      fin_cases x <;> fin_cases s <;> decide
    rcases hrev u t with ⟨hrevDst, hrevVolt⟩
    rw [hspec.1, ← fourSymbolAlphabet_inv_eq_portInv] at hrevDst hrevVolt
    apply basePort_inj_of_dst_voltage (hsymSpec.1.trans hrevDst.symm)
    have hcancel : h₂ + (basePort v t').2.2 = h₂ + -(basePort u t).2.2 := by
      rw [← hsymSpec.2, hspec.2, add_neg_cancel_right]
    exact (add_left_cancel hcancel).trans hrevVolt.symm

/-! ### 3. Regularity and Closed-Walk Connectivity -/

/-- `controllerGraph` is 4-regular. -/
theorem controllerGraph_isRegularOfDegree_four : controllerGraph.IsRegularOfDegree 4 := by
  let _ : DecidableRel (voltageLiftSimpleGraph baseMultigraph baseVoltage).Adj :=
    instDecidableRelControllerGraphAdj
  exact isRegularOfDegree_voltageLiftSimpleGraph_of_unique baseVoltage
    (fun _ _ ↦ baseVoltage_eq_of_src_eq_of_dst_eq) baseMultigraph_degree

/-- Closed walk `0 →[e₃] 4 →[e₂⁻¹] 0` in `baseMultigraph` with net voltage `(0, 5)`. -/
def closedWalkC6 : baseMultigraph.Walk 0 0 :=
  .cons (y := 4) 3 (by simp [baseEdgeEntry])
    (.cons (y := 0) 2 (by simp [baseEdgeEntry, Sym2.eq_swap]) .nil)

@[simp]
theorem voltageSum_closedWalkC6 :
    voltageSum baseVoltage closedWalkC6 = (0, 5) := by
  simp only [closedWalkC6, voltageSum_cons, voltageSum_nil, baseVoltage_apply]
  decide

/-- Closed walk `0 →[e₀] 2 →[e₈] 4 →[e₂⁻¹] 0` in `baseMultigraph` with net voltage `(1, 2)`. -/
def closedWalkMixed : baseMultigraph.Walk 0 0 :=
  .cons (y := 2) 0 (by simp [baseEdgeEntry])
    (.cons (y := 4) 8 (by simp [baseEdgeEntry])
      (.cons (y := 0) 2 (by simp [baseEdgeEntry, Sym2.eq_swap]) .nil))

@[simp]
theorem voltageSum_closedWalkMixed :
    voltageSum baseVoltage closedWalkMixed = (1, 2) := by
  simp only [closedWalkMixed, voltageSum_cons, voltageSum_nil, baseVoltage_apply]
  decide

/-- Closed walks based at `0` in `baseMultigraph` generate all of `ZMod 4 × ZMod 6`. -/
theorem closedWalkVoltageSubgroup_baseVoltage_eq_top :
    closedWalkVoltageSubgroup baseVoltage 0 = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨a, b⟩ _
  let S := closedWalkVoltageSubgroup baseVoltage 0
  have h05 : ((0, 5) : ZMod 4 × ZMod 6) ∈ S :=
    (mem_closedWalkVoltageSubgroup_iff baseVoltage 0 _).mpr ⟨closedWalkC6, voltageSum_closedWalkC6⟩
  have h12 : ((1, 2) : ZMod 4 × ZMod 6) ∈ S :=
    (mem_closedWalkVoltageSubgroup_iff baseVoltage 0 _).mpr
      ⟨closedWalkMixed, voltageSum_closedWalkMixed⟩
  have h01 : ((0, 1) : ZMod 4 × ZMod 6) ∈ S := by
    have heq : -((0, 5) : ZMod 4 × ZMod 6) = (0, 1) := by decide
    rw [← heq]
    exact S.neg_mem h05
  have h10 : ((1, 0) : ZMod 4 × ZMod 6) ∈ S := by
    have heq : ((1, 2) : ZMod 4 × ZMod 6) - (0, 1) - (0, 1) = (1, 0) := by decide
    rw [← heq]
    exact S.sub_mem (S.sub_mem h12 h01) h01
  have hdecomp : a.val • ((1, 0) : ZMod 4 × ZMod 6) + b.val • ((0, 1) : ZMod 4 × ZMod 6) =
      (a, b) := by
    ext <;> simp
  rw [← hdecomp]
  exact S.add_mem (S.nsmul_mem h10 a.val) (S.nsmul_mem h01 b.val)

/-- `controllerGraph` is connected. -/
theorem controllerGraph_connected : controllerGraph.Connected :=
  connected_voltageLiftSimpleGraph_of_closedWalkVoltageSubgroup_eq_top
    baseVoltage 0 baseMultigraph_reachable_zero closedWalkVoltageSubgroup_baseVoltage_eq_top

/-! ### 4. Condition `(A.0)` for `s = 5` and Exact-NB-5 Controller Property -/

private def nb5PortPack (i j : Fin 6) : UInt64 × UInt64 × UInt64 × UInt64 :=
  match i.val, j.val with
  | 0, 0 => (0xff2a62989a6a98a, 0x8a4292242320d80, 0xc01950c00c55976, 0x5f25f374df3dd5c)
  | 0, 1 => (0x09a982618262226, 0x0260300f22c0a09, 0x7db765659f354d7, 0x771fc735cf3f4ff)
  | 0, 2 => (0x662a5896275aa36, 0x3603383c9958323, 0x3315555dd7cc0f0, 0xfdd7d5fdffd7f77)
  | 0, 3 => (0x5755f5ddf7d5fd7, 0x999a666b7ddffff, 0x09d680d98329425, 0xc249cc0c3c0340f)
  | 0, 4 => (0x222080a80a28882, 0x99667080005995a, 0x760d63d9992749f, 0x0ffcc370fc3343d)
  | 0, 5 => (0x56336254975a673, 0xdc0d963c350dd70, 0x22a0aa8a82a20aa, 0x2020008802020a0)
  | 1, 0 => (0x771fc735cf3f4ff, 0x09a982618262226, 0x0260300f22c0a09, 0x7db765659f354d7)
  | 1, 1 => (0x269aa62bfca98a6, 0x08c83602290a489, 0x031565db0065430, 0x37cf75717c97cdd)
  | 1, 2 => (0xdffff999a666b7d, 0x2942509d680d983, 0x0340fc249cc0c3c, 0xd5fd75755f5ddf7)
  | 1, 3 => (0x3c0cc5555775f30, 0xddff75f57f7ff5f, 0x8d998a962589d6a, 0xc8cd80ce0f26560)
  | 1, 4 => (0xa8a82a20aa22a0a, 0x08802020a020200, 0x254975a67356336, 0x63c350dd70dc0d9)
  | 1, 5 => (0x99c200016656a65, 0x358f66649d27dd8, 0xf30dc3f0cd0f43f, 0x8202a028a220888)
  | 2, 0 => (0x3f0f30dc3f731c3, 0x088822a0a08a82a, 0x59a080200066569, 0x58ccda5c9727e76)
  | 2, 1 => (0xf333ccceaa2a8a2, 0x0a0202020a02802, 0x568d935a952549d, 0xc94dc8d4350f5d8)
  | 2, 2 => (0x3fe6a6a9a2aa4f7, 0x60089026980c988, 0x3008c03003564c8, 0xd95cf354dd571dc)
  | 2, 3 => (0x7365765d659f576, 0x7cfdc35cdf3d4fd, 0x608a90a4268258a, 0x2632028c23830ca)
  | 2, 4 => (0x57d755f5ddf7557, 0x7ffffa6669999f7, 0xd80a58948d5a160, 0x700d809cf003dc8)
  | 2, 5 => (0x25a8d5a962d8899, 0x68c0d83dca66025, 0x0f0335555dd74cc, 0x5fddf7d5fdff577)
  | 3, 0 => (0x028020a0202020a, 0x2549d568d935a95, 0x0f5d8c94dc8d435, 0x2a8a2f333ccceaa)
  | 3, 1 => (0x82008001995a566, 0x3369725c9f9d963, 0x3cc370fdcc70cfc, 0x208a82822a0a822)
  | 3, 2 => (0x28c23830ca26320, 0x65d659f57673657, 0x35cdf3d4fd7cfdc, 0x0a4268258a608a9)
  | 3, 3 => (0x68aa93dcff9a9aa, 0xa60326218022409, 0x00d59320c02300c, 0x3755c7736573cd5)
  | 3, 4 => (0x25a8d5a962d8899, 0x68c0d83dca66025, 0x0f0335555dd74cc, 0x5fddf7d5fdff577)
  | 3, 5 => (0x721c0360273c00f, 0x55d5f5d57d777dd, 0x7ddffffe999a666, 0x583602962523568)
  | 4, 0 => (0xdf55f5fdd7775fd, 0x265a96259a5a8a5, 0x234cc999ca09e8d, 0xcc1555d6330cc0f)
  | 4, 1 => (0xf77fd77dffdffd7, 0x368d8894256989c, 0x700f20da0d035c2, 0x5757d755f5dd557)
  | 4, 2 => (0x2280a0202080a00, 0x959698d55a561d8, 0x25c9d0dc3d5c970, 0xcccf333eaa8aa28)
  | 4, 3 => (0xdcb70cd89fc343f, 0x2a82a0a20a82220, 0x208020026569599, 0x733d8598958dc35)
  | 4, 4 => (0xa25f373e6837cff, 0x025886808c83029, 0x9d4c20c83008c03, 0x5d99d5f1dc354f5)
  | 4, 5 => (0x8c80c20e03098c8, 0x97556d595ccd657, 0x3f573dcdcd35cdd, 0x98a602a48926898)
  | 5, 0 => (0x0da0d035c2700f2, 0x755f5dd5575757d, 0x77dffdffd7f77fd, 0x894256989c368d8)
  | 5, 1 => (0x03f30555758cc33, 0x7f77d57d7f75ddd, 0x294996a5896696a, 0xa348d3326672827)
  | 5, 2 => (0xdcb70cd89fc343f, 0x2a82a0a20a82220, 0x208020026569599, 0x733d8598958dc35)
  | 5, 3 => (0x5a6355695876256, 0x274370f5725c097, 0x3cccfaaa2a8a333, 0x02808082028008a)
  | 5, 4 => (0xcd65797556d595c, 0x35cdd3f573dcdcd, 0x2689898a602a489, 0x098c88c80c20e03)
  | _, _ => (0x9a0df3fe897cdcf, 0x2320c0a409621a0, 0x0c02300e7530832, 0x770d53d5766757c)

private def nb5PortCode (i j : Fin 6) (a : Fin 4) (b : Fin 6) : UInt64 :=
  let row := nb5PortPack i j
  let w := match a.val with
    | 0 => row.1
    | 1 => row.2.1
    | 2 => row.2.2.1
    | _ => row.2.2.2
  (w >>> (10 * b.val).toUInt64) &&& 0x3ff

private def portAtShift (c : UInt64) (s : UInt64) : Fin 4 :=
  match ((c >>> s) &&& 3).toNat with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 3

/-- Boolean verifier checking whether a 5-port sequence `(p₀, p₁, p₂, p₃, p₄)` from `i` defines a
5-step nonbacktracking walk in `baseMultigraph` ending at `j` with voltage sum `h`. -/
private def checkPortWalk5 (i j : Fin 6) (h : ZMod 4 × ZMod 6)
    (p₀ p₁ p₂ p₃ p₄ : Fin 4) : Bool :=
  let s₀ := basePort i p₀
  let s₁ := basePort s₀.2.1 p₁
  let s₂ := basePort s₁.2.1 p₂
  let s₃ := basePort s₂.2.1 p₃
  let s₄ := basePort s₃.2.1 p₄
  (s₀.1 != s₁.1) && (s₁.1 != s₂.1) && (s₂.1 != s₃.1) && (s₃.1 != s₄.1) &&
    (s₄.2.1 == j) && (s₀.2.2 + (s₁.2.2 + (s₂.2.2 + (s₃.2.2 + (s₄.2.2 + 0)))) == h)

private theorem exists_nb5_walk_of_checkPortWalk5 {i j : Fin 6} {h : ZMod 4 × ZMod 6}
    {p₀ p₁ p₂ p₃ p₄ : Fin 4}
    (hok : checkPortWalk5 i j h p₀ p₁ p₂ p₃ p₄ = true) :
    ∃ p : baseMultigraph.Walk i j,
      p.length = 5 ∧ IsNonbacktrackingMultigraphWalk p ∧ voltageSum baseVoltage p = h := by
  dsimp only [checkPortWalk5] at hok
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hne₀, hne₁⟩, hne₂⟩, hne₃⟩, hdst⟩, hsum⟩
  let u₁ := (basePort i p₀).2.1
  let u₂ := (basePort u₁ p₁).2.1
  let u₃ := (basePort u₂ p₂).2.1
  let u₄ := (basePort u₃ p₃).2.1
  let u₅ := (basePort u₄ p₄).2.1
  let w : baseMultigraph.Walk i u₅ :=
    .cons (basePort i p₀).1 (basePort_isLink i p₀)
      (.cons (basePort u₁ p₁).1 (basePort_isLink u₁ p₁)
        (.cons (basePort u₂ p₂).1 (basePort_isLink u₂ p₂)
          (.cons (basePort u₃ p₃).1 (basePort_isLink u₃ p₃)
            (.cons (basePort u₄ p₄).1 (basePort_isLink u₄ p₄) .nil))))
  refine ⟨w.copy rfl hdst, ?_, ?_, ?_⟩
  · simp [w]
  · rw [isNonbacktrackingMultigraphWalk_copy, isNonbacktrackingMultigraphWalk_iff]
    simp only [w, Graph.Walk.edges_cons, Graph.Walk.edges_nil, List.isChain_cons_cons,
      List.isChain_singleton, and_true]
    exact ⟨hne₀, hne₁, hne₂, hne₃⟩
  · rw [voltageSum_copy]
    simp only [w, voltageSum_cons, voltageSum_nil]
    have hv₀ : baseVoltage ⟨i, (basePort i p₀).1, u₁, basePort_isLink i p₀⟩ =
        (basePort i p₀).2.2 := baseVoltage_basePortDirectedEdge i p₀
    have hv₁ : baseVoltage ⟨u₁, (basePort u₁ p₁).1, u₂, basePort_isLink u₁ p₁⟩ =
        (basePort u₁ p₁).2.2 := baseVoltage_basePortDirectedEdge u₁ p₁
    have hv₂ : baseVoltage ⟨u₂, (basePort u₂ p₂).1, u₃, basePort_isLink u₂ p₂⟩ =
        (basePort u₂ p₂).2.2 := baseVoltage_basePortDirectedEdge u₂ p₂
    have hv₃ : baseVoltage ⟨u₃, (basePort u₃ p₃).1, u₄, basePort_isLink u₃ p₃⟩ =
        (basePort u₃ p₃).2.2 := baseVoltage_basePortDirectedEdge u₃ p₃
    have hv₄ : baseVoltage ⟨u₄, (basePort u₄ p₄).1, u₅, basePort_isLink u₄ p₄⟩ =
        (basePort u₄ p₄).2.2 := baseVoltage_basePortDirectedEdge u₄ p₄
    rw [hv₀, hv₁, hv₂, hv₃, hv₄]
    exact hsum

private def checkCodeFor (i j : Fin 6) (a : Fin 4) (b : Fin 6) : Bool :=
  let c := nb5PortCode i j a b
  checkPortWalk5 i j (a.val, b.val)
    (portAtShift c 0) (portAtShift c 2) (portAtShift c 4) (portAtShift c 6) (portAtShift c 8)

private theorem checkCodeFor_all (i j : Fin 6) :
    ∀ (a : Fin 4) (b : Fin 6), checkCodeFor i j a b = true := by
  fin_cases i <;> fin_cases j <;> decide

/-- Every ordered base pair `(i, j)` and group element `h : ZMod 4 × ZMod 6` is realized by a
length-5 nonbacktracking walk from `i` to `j` in `baseMultigraph` with voltage sum `h`. -/
theorem baseMultigraph_exists_nb5_walk_of_voltage
    (i j : Fin 6) (h : ZMod 4 × ZMod 6) :
    ∃ p : baseMultigraph.Walk i j,
      p.length = 5 ∧ IsNonbacktrackingMultigraphWalk p ∧ voltageSum baseVoltage p = h := by
  let a : Fin 4 := ⟨h.1.val, ZMod.val_lt h.1⟩
  let b : Fin 6 := ⟨h.2.val, ZMod.val_lt h.2⟩
  have hh : ((a.val : ZMod 4), (b.val : ZMod 6)) = h := by
    ext <;> simp [a, b]
  rw [← hh]
  exact exists_nb5_walk_of_checkPortWalk5 (checkCodeFor_all i j a b)

/-- `controllerGraph` is an exact-NB-5 controller. -/
theorem controllerGraph_isExactNBController_five :
    IsExactNBController controllerGraph 5 :=
  isExactNBController_voltageLiftSimpleGraph_of_unique baseVoltage
    (fun _ _ ↦ baseVoltage_eq_of_src_eq_of_dst_eq)
    baseMultigraph_exists_nb5_walk_of_voltage

/-- The regular voltage lift multigraph `controllerMultigraph` is simple: `baseMultigraph` is
loopless and the only parallel base edge pairs (`{2, 3}` and `{6, 7}`) carry distinct voltages. -/
theorem controllerMultigraph_simple :
    controllerMultigraph.Simple :=
  (simple_voltageLift_iff baseVoltage).mpr
    (fun _ _ ↦ baseVoltage_eq_of_src_eq_of_dst_eq)

/-- Combined 144-vertex controller properties: `controllerMultigraph` is simple, and
`controllerGraph` is 4-regular, connected, and an exact-NB-5 controller. -/
theorem controllerGraph_properties :
    controllerMultigraph.Simple ∧
      controllerGraph.IsRegularOfDegree 4 ∧
      controllerGraph.Connected ∧
      IsExactNBController controllerGraph 5 :=
  ⟨controllerMultigraph_simple,
    controllerGraph_isRegularOfDegree_four,
    controllerGraph_connected,
    controllerGraph_isExactNBController_five⟩

end Papers.arxiv_2606_15860
