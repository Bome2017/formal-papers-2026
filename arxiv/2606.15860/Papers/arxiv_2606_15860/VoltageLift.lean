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

public import PaperLib.Combinatorics.Graph.Degree
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2606_15860.Defs

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Regular Voltage Lifts and the Coset Walk-Lifting Lemma (`arXiv:2606.15860v1`)

This module formalizes the walk and covering-graph theory of Appendix A.1 and Appendix A.2 of
Ryosuke Mizuno, *New lower bounds for the degree/diameter problem via interaction with a
browser-accessible LLM* (`arXiv:2606.15860v1`), stated on canonical `Mathlib`, `TauCeti`, and
`PaperLib` graph carriers under standard Lean axioms:

- **Simple-graph nonbacktracking walk characterization**: equivalence between
  consecutive-edge distinctness (`e_{i+1} ≠ e_i`) and the three-vertex non-reversal condition
  `v_{i+1} ≠ v_{i-1}` along `SimpleGraph.Walk`.
- **Walk voltage algebra and lifting** (`\S A.2`): additivity and orientation-negation of
  `voltageSum`, walk lifting `liftWalk` into `voltageLift B γ` preserving walk length, projected
  base edges, and nonbacktracking, and the coset walk-lifting lemma.
- **Simple regular voltage lifts** (`\S A.2`, `\S A.5`): necessary condition from
  `(voltageLift B γ).Simple` on parallel directed base edges, preservation of nonbacktracking
  walks and vertex degrees in `voltageLiftSimpleGraph B γ`, and connectivity from base
  reachability together with closed-walk voltage generation.

## Main declarations

- `Papers.arxiv_2606_15860.isNonbacktrackingSimpleWalk_cons_cons_iff`
- `Papers.arxiv_2606_15860.isNonbacktrackingSimpleWalk_iff_support`
- `Papers.arxiv_2606_15860.isNonbacktrackingSimpleWalk_iff_getVert`
- `Papers.arxiv_2606_15860.liftWalk`
- `Papers.arxiv_2606_15860.exists_nb_multigraphWalk_voltageLift_of_forall_voltageSum`
- `Papers.arxiv_2606_15860.isExactNBController_voltageLiftSimpleGraph`
- `Papers.arxiv_2606_15860.isRegularOfDegree_voltageLiftSimpleGraph_of_forall_degree`
- `Papers.arxiv_2606_15860.connected_voltageLiftSimpleGraph_of_closedWalkVoltageSubgroup_eq_top`
-/

public section

namespace Papers.arxiv_2606_15860

open scoped Graph

/-! ### 1. Simple-Graph Nonbacktracking Walk Characterization (`\S A.1`) -/

section SimpleWalkCharacterization

variable {V E : Type*}

/-- Copying endpoints of a multigraph walk preserves nonbacktracking. -/
theorem isNonbacktrackingMultigraphWalk_copy {B : Graph V E} {u v u' v' : V}
    (p : B.Walk u v) (hu : u = u') (hv : v = v') :
    IsNonbacktrackingMultigraphWalk (p.copy hu hv) ↔ IsNonbacktrackingMultigraphWalk p := by
  simp [isNonbacktrackingMultigraphWalk_iff]

/-- Copying endpoints of a simple-graph walk preserves nonbacktracking. -/
theorem isNonbacktrackingSimpleWalk_copy {C : SimpleGraph V} {u v u' v' : V}
    (p : C.Walk u v) (hu : u = u') (hv : v = v') :
    IsNonbacktrackingSimpleWalk (p.copy hu hv) ↔ IsNonbacktrackingSimpleWalk p := by
  simp [isNonbacktrackingSimpleWalk_iff]

/-- In a simple graph, two consecutive edges `u - v - w` do not backtrack (`s(u, v) ≠ s(v, w)`)
if and only if `u ≠ w`. -/
theorem isNonbacktrackingSimpleWalk_cons_cons_iff {C : SimpleGraph V} {u v w z : V}
    (h₁ : C.Adj u v) (h₂ : C.Adj v w) (p : C.Walk w z) :
    IsNonbacktrackingSimpleWalk (.cons h₁ (.cons h₂ p)) ↔
      u ≠ w ∧ IsNonbacktrackingSimpleWalk (.cons h₂ p) := by
  rw [isNonbacktrackingSimpleWalk_cons_cons]
  refine and_congr_left' (not_congr ?_)
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨huv, -⟩ | ⟨huw, -⟩)
    · exact absurd huv h₁.ne
    · exact huw
  · intro huw
    exact Or.inr ⟨huw, rfl⟩

/-- A walk `p` in a simple graph is nonbacktracking if and only if no two vertices at distance two
in its support list coincide. -/
theorem isNonbacktrackingSimpleWalk_iff_support {C : SimpleGraph V} {u v : V}
    (p : C.Walk u v) :
    IsNonbacktrackingSimpleWalk p ↔
      ∀ (i : ℕ) (hi : i + 2 < p.support.length),
        p.support[i + 2]'hi ≠ p.support[i]'(by omega) := by
  induction p with
  | nil =>
    simp
  | @cons u v z h₁ q ih =>
    cases q with
    | nil =>
      simp
    | @cons v w z h₂ r =>
      rw [isNonbacktrackingSimpleWalk_cons_cons_iff, ih]
      constructor
      · rintro ⟨huw, hrest⟩ i hi
        cases i with
        | zero =>
          simpa using huw.symm
        | succ j =>
          have hj : j + 2 < (SimpleGraph.Walk.cons h₂ r).support.length := by
            simp only [SimpleGraph.Walk.support_cons, List.length_cons] at hi ⊢
            omega
          simpa using hrest j hj
      · intro hall
        refine ⟨?_, fun j hj ↦ ?_⟩
        · have h0 : 0 + 2 < (SimpleGraph.Walk.cons h₁ (.cons h₂ r)).support.length := by simp
          simpa using (hall 0 h0).symm
        · have hj' : (j + 1) + 2 < (SimpleGraph.Walk.cons h₁ (.cons h₂ r)).support.length := by
            simp only [SimpleGraph.Walk.support_cons, List.length_cons] at hj ⊢
            omega
          simpa using hall (j + 1) hj'

/-- Vertex-indexed nonbacktracking characterization for simple graphs: `p` is nonbacktracking if
and only if `p.getVert (i + 1) ≠ p.getVert (i - 1)` for all `1 ≤ i < p.length`. -/
theorem isNonbacktrackingSimpleWalk_iff_getVert {C : SimpleGraph V} {u v : V}
    (p : C.Walk u v) :
    IsNonbacktrackingSimpleWalk p ↔
      ∀ i : ℕ, 1 ≤ i → i < p.length → p.getVert (i + 1) ≠ p.getVert (i - 1) := by
  rw [isNonbacktrackingSimpleWalk_iff_support]
  constructor
  · intro h i hi₁ hi₂
    have hlen : (i - 1) + 2 < p.support.length := by
      rw [p.length_support]
      omega
    have hbound : (i - 1) + 2 ≤ p.length := by
      rw [p.length_support] at hlen
      omega
    have h1 : p.getVert (i + 1) = p.support[(i - 1) + 2]'hlen := by
      have hidx : i + 1 = (i - 1) + 2 := by omega
      rw [hidx, SimpleGraph.Walk.getVert_eq_support_getElem p hbound]
    have h2 : p.getVert (i - 1) = p.support[i - 1]'(by omega) := by
      rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
    rw [h1, h2]
    exact h (i - 1) hlen
  · intro h k hk
    have hk_len : k + 1 < p.length := by
      rw [p.length_support] at hk
      omega
    have hneq := h (k + 1) (by omega) hk_len
    have h1 : p.getVert ((k + 1) + 1) = p.support[k + 2]'hk := by
      exact SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)
    have h2 : p.getVert ((k + 1) - 1) = p.support[k]'(by omega) := by
      exact SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)
    rwa [h1, h2] at hneq

end SimpleWalkCharacterization

/-! ### 2. Voltage Sums and Walk Lifting in `voltageLift` (`\S A.2`) -/

section VoltageWalkLifting

variable {V E H : Type*}

/-- Copying endpoints of a multigraph walk preserves its `voltageSum`. -/
@[simp]
theorem voltageSum_copy {B : Graph V E} [AddCommGroup H] (γ : VoltageAssignment B H)
    {u v u' v' : V} (p : B.Walk u v) (hu : u = u') (hv : v = v') :
    voltageSum γ (p.copy hu hv) = voltageSum γ p := by
  subst hu hv
  rw [Graph.Walk.copy_rfl_rfl]

/-- Voltage sum of a single-edge walk `h.toWalk`. -/
@[simp]
theorem voltageSum_toWalk {B : Graph V E} [AddCommGroup H] (γ : VoltageAssignment B H)
    {e : E} {u v : V} (h : B.IsLink e u v) :
    voltageSum γ h.toWalk = γ ⟨u, e, v, h⟩ := by
  rw [Graph.IsLink.toWalk_eq_cons, voltageSum_cons, voltageSum_nil, add_zero]

/-- Voltage sum is additive under walk concatenation. -/
@[simp]
theorem voltageSum_append {B : Graph V E} [AddCommGroup H] (γ : VoltageAssignment B H)
    {u v w : V} (p : B.Walk u v) (q : B.Walk v w) :
    voltageSum γ (p.append q) = voltageSum γ p + voltageSum γ q := by
  induction p with
  | nil =>
    simp
  | cons e h rest ih =>
    simp [ih, add_assoc]

/-- Reversing a walk negates its voltage sum. -/
@[simp]
theorem voltageSum_reverse {B : Graph V E} [AddCommGroup H] (γ : VoltageAssignment B H)
    {u v : V} (p : B.Walk u v) :
    voltageSum γ p.reverse = -voltageSum γ p := by
  induction p with
  | nil =>
    simp
  | @cons x y z e h rest ih =>
    rw [Graph.Walk.reverse_cons, voltageSum_append, ih, voltageSum_toWalk]
    have hrev :
        (⟨y, e, x, h.symm⟩ : DirectedEdge B) = (⟨x, e, y, h⟩ : DirectedEdge B).reverse := by
      ext <;> simp
    rw [hrev, VoltageAssignment.apply_reverse, voltageSum_cons, neg_add_rev, add_comm]

/-- Canonical lift of a base walk `p : B.Walk u v` from initial fiber element `h₀ : H` into the
regular voltage lift multigraph `voltageLift B γ`, ending at `(v, h₀ + voltageSum γ p)`. -/
def liftWalk {B : Graph V E} [AddCommGroup H] (γ : VoltageAssignment B H) :
    {u v : V} → (p : B.Walk u v) → (h₀ : H) →
      (voltageLift B γ).Walk (u, h₀) (v, h₀ + voltageSum γ p)
  | _, _, .nil, h₀ =>
    Graph.Walk.nil.copy rfl (by rw [voltageSum_nil, add_zero])
  | u, _, .cons (y := w) e h rest, h₀ =>
    have hLink : (voltageLift B γ).IsLink
        (VoltageLiftEdge.mk γ ⟨u, e, w, h⟩ h₀) (u, h₀) (w, h₀ + γ ⟨u, e, w, h⟩) := by
      rw [isLink_voltageLift_iff, VoltageLiftEdge.ends_mk]
    (Graph.Walk.cons (VoltageLiftEdge.mk γ ⟨u, e, w, h⟩ h₀) hLink
      (liftWalk γ rest (h₀ + γ ⟨u, e, w, h⟩))).copy rfl
      (by rw [voltageSum_cons, add_assoc])

@[simp]
theorem edges_liftWalk_nil {B : Graph V E} [AddCommGroup H] (γ : VoltageAssignment B H)
    (u : V) (h₀ : H) : (liftWalk γ (.nil : B.Walk u u) h₀).edges = [] := by
  simp [liftWalk]

@[simp]
theorem edges_liftWalk_cons {B : Graph V E} [AddCommGroup H] (γ : VoltageAssignment B H)
    {u w v : V} (e : E) (h : B.IsLink e u w) (rest : B.Walk w v) (h₀ : H) :
    (liftWalk γ (.cons e h rest) h₀).edges =
      VoltageLiftEdge.mk γ ⟨u, e, w, h⟩ h₀ ::
        (liftWalk γ rest (h₀ + γ ⟨u, e, w, h⟩)).edges := by
  simp [liftWalk]

/-- Lifting a base walk preserves its length. -/
@[simp]
theorem length_liftWalk {B : Graph V E} [AddCommGroup H] (γ : VoltageAssignment B H)
    {u v : V} (p : B.Walk u v) (h₀ : H) : (liftWalk γ p h₀).length = p.length := by
  induction p generalizing h₀ with
  | nil => simp [liftWalk]
  | cons _ _ _ ih => simp [liftWalk, ih]

/-- Projecting the lifted edges of `liftWalk γ p h₀` via `VoltageLiftEdge.baseEdge` recovers
`p.edges`. -/
@[simp]
theorem map_baseEdge_edges_liftWalk {B : Graph V E} [AddCommGroup H]
    (γ : VoltageAssignment B H) {u v : V} (p : B.Walk u v) (h₀ : H) :
    (liftWalk γ p h₀).edges.map VoltageLiftEdge.baseEdge = p.edges := by
  induction p generalizing h₀ with
  | nil => simp
  | cons _ _ _ ih => simp [ih]

/-- Projecting the vertex support of `liftWalk γ p h₀` onto `V` recovers `p.support`. -/
@[simp]
theorem map_fst_support_liftWalk {B : Graph V E} [AddCommGroup H]
    (γ : VoltageAssignment B H) {u v : V} (p : B.Walk u v) (h₀ : H) :
    (liftWalk γ p h₀).support.map Prod.fst = p.support := by
  induction p generalizing h₀ with
  | nil => simp [liftWalk]
  | cons _ _ _ ih => simp [liftWalk, ih]

private theorem isChain_ne_of_map {α β : Type*} (f : α → β) :
    ∀ {l : List α}, (l.map f).IsChain (· ≠ ·) → l.IsChain (· ≠ ·)
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | a :: b :: rest, h => by
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons] at h
    exact List.isChain_cons_cons.mpr ⟨fun hab ↦ h.1 (congrArg f hab), isChain_ne_of_map f h.2⟩

/-- Lifting a nonbacktracking walk in `B` yields a nonbacktracking walk in `voltageLift B γ`. -/
theorem isNonbacktrackingMultigraphWalk_liftWalk {B : Graph V E} [AddCommGroup H]
    (γ : VoltageAssignment B H) {u v : V} {p : B.Walk u v} (h₀ : H)
    (hp : IsNonbacktrackingMultigraphWalk p) :
    IsNonbacktrackingMultigraphWalk (liftWalk γ p h₀) := by
  rw [isNonbacktrackingMultigraphWalk_iff] at hp ⊢
  rw [← map_baseEdge_edges_liftWalk γ p h₀] at hp
  exact isChain_ne_of_map VoltageLiftEdge.baseEdge hp

/-- When `B` is loopless, `liftWalk γ p h₀` is nonbacktracking if and only if `p` is
nonbacktracking. -/
theorem isNonbacktrackingMultigraphWalk_liftWalk_iff {B : Graph V E} [B.Loopless]
    [AddCommGroup H] (γ : VoltageAssignment B H) {u v : V} (p : B.Walk u v) (h₀ : H) :
    IsNonbacktrackingMultigraphWalk (liftWalk γ p h₀) ↔ IsNonbacktrackingMultigraphWalk p := by
  refine ⟨?_, isNonbacktrackingMultigraphWalk_liftWalk γ h₀⟩
  induction p generalizing h₀ with
  | nil =>
    intro _
    exact isNonbacktrackingMultigraphWalk_nil _
  | @cons u w v e₁ h₁ rest ih =>
    cases rest with
    | nil =>
      intro _
      exact isNonbacktrackingMultigraphWalk_singleton e₁ h₁
    | @cons w z v e₂ h₂ tail =>
      intro hnb
      rw [isNonbacktrackingMultigraphWalk_iff, edges_liftWalk_cons, edges_liftWalk_cons,
        List.isChain_cons_cons] at hnb
      rw [isNonbacktrackingMultigraphWalk_cons_cons]
      have htail : IsNonbacktrackingMultigraphWalk
          (liftWalk γ (.cons e₂ h₂ tail) (h₀ + γ ⟨u, e₁, w, h₁⟩)) := by
        rw [isNonbacktrackingMultigraphWalk_iff, edges_liftWalk_cons]
        exact hnb.2
      refine ⟨?_, ih (h₀ + γ ⟨u, e₁, w, h₁⟩) htail⟩
      intro heq
      subst heq
      rcases B.eq_or_eq_of_isLink_of_isLink h₁ h₂.symm with huz | huw
      · subst huz
        apply hnb.1
        have hrev :
            (⟨w, e₁, u, h₂⟩ : DirectedEdge B) = (⟨u, e₁, w, h₁⟩ : DirectedEdge B).reverse := by
          ext <;> simp
        rw [hrev, VoltageLiftEdge.mk_reverse]
      · exact absurd huw h₁.ne

/-- Coset walk-lifting lemma: if for every ordered pair `(i, j)` of base vertices and every group
element `h : H` there exists a length-`s` nonbacktracking walk in `B` from `i` to `j` with voltage
sum `h`, then every ordered pair `(c, d)` of vertices in `voltageLift B γ` is joined by a
nonbacktracking walk of length `s`. (Generalizes the hypothesis `1 ≤ s`, which is automatic when
`V` or `H` is nontrivial and not needed in the proof.) -/
theorem exists_nb_multigraphWalk_voltageLift_of_forall_voltageSum
    {B : Graph V E} [AddCommGroup H]
    (γ : VoltageAssignment B H) {s : ℕ}
    (hA0 : ∀ (i j : V) (h : H), ∃ p : B.Walk i j,
      p.length = s ∧ IsNonbacktrackingMultigraphWalk p ∧ voltageSum γ p = h)
    (c d : V × H) :
    ∃ q : (voltageLift B γ).Walk c d,
      q.length = s ∧ IsNonbacktrackingMultigraphWalk q := by
  rcases c with ⟨i, h₁⟩
  rcases d with ⟨j, h₂⟩
  rcases hA0 i j (h₂ - h₁) with ⟨p, hp_len, hp_nb, hp_sum⟩
  refine ⟨(liftWalk γ p h₁).copy rfl (by rw [hp_sum, add_sub_cancel]), ?_, ?_⟩
  · rw [Graph.Walk.length_copy, length_liftWalk, hp_len]
  · rw [isNonbacktrackingMultigraphWalk_copy]
    exact isNonbacktrackingMultigraphWalk_liftWalk γ h₁ hp_nb

end VoltageWalkLifting

/-! ### 3. Simple-Graph Bridge, Degree Preservation, and Connectivity (`\S A.2`, `\S A.5`) -/

section SimpleVoltageLift

variable {V E H : Type*}

/-- Canonical lift of a base walk `p : B.Walk u v` directly into `voltageLiftSimpleGraph B γ`. -/
def liftSimpleWalk {B : Graph V E} [B.Loopless] [AddCommGroup H]
    (γ : VoltageAssignment B H) :
    {u v : V} → (p : B.Walk u v) → (h₀ : H) →
      (voltageLiftSimpleGraph B γ).Walk (u, h₀) (v, h₀ + voltageSum γ p)
  | _, _, .nil, h₀ =>
    SimpleGraph.Walk.nil.copy rfl (by rw [voltageSum_nil, add_zero])
  | u, _, .cons (y := w) e h rest, h₀ =>
    have hAdj : (voltageLiftSimpleGraph B γ).Adj (u, h₀) (w, h₀ + γ ⟨u, e, w, h⟩) :=
      (voltageLiftSimpleGraph_adj_iff B γ _ _).mpr ⟨⟨u, e, w, h⟩, rfl, rfl, rfl⟩
    (SimpleGraph.Walk.cons hAdj
      (liftSimpleWalk γ rest (h₀ + γ ⟨u, e, w, h⟩))).copy rfl
      (by rw [voltageSum_cons, add_assoc])

@[simp]
theorem length_liftSimpleWalk {B : Graph V E} [B.Loopless] [AddCommGroup H]
    (γ : VoltageAssignment B H) {u v : V} (p : B.Walk u v) (h₀ : H) :
    (liftSimpleWalk γ p h₀).length = p.length := by
  induction p generalizing h₀ with
  | nil =>
    simp [liftSimpleWalk]
  | cons e h rest ih =>
    simp [liftSimpleWalk, ih]

/-- Every link `(voltageLift B γ).IsLink e p q` arises from a directed base edge `d` from `p.1`
to `q.1` satisfying `q.2 = p.2 + γ d` and `e = VoltageLiftEdge.mk γ d p.2`. -/
theorem exists_directedEdge_of_isLink_voltageLift {B : Graph V E} [AddCommGroup H]
    (γ : VoltageAssignment B H)
    {e : VoltageLiftEdge γ} {p q : V × H} (hLink : (voltageLift B γ).IsLink e p q) :
    ∃ d : DirectedEdge B,
      d.src = p.1 ∧ d.dst = q.1 ∧ q.2 = p.2 + γ d ∧ e = VoltageLiftEdge.mk γ d p.2 := by
  rcases VoltageLiftEdge.exists_mk γ e with ⟨d, h, rfl⟩
  rw [isLink_voltageLift_iff, VoltageLiftEdge.ends_mk, Sym2.eq_iff] at hLink
  rcases hLink with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · rcases Prod.ext_iff.mp hp with ⟨hsrc, hh⟩
    rcases Prod.ext_iff.mp hq with ⟨hdst, hq2⟩
    dsimp only at hsrc hh hdst hq2
    refine ⟨d, hsrc, hdst, ?_, by rw [hh]⟩
    rw [← hq2, hh]
  · rcases Prod.ext_iff.mp hp with ⟨hsrc, hh⟩
    rcases Prod.ext_iff.mp hq with ⟨hdst, hp2⟩
    dsimp only at hsrc hh hdst hp2
    refine ⟨d.reverse, ?_, ?_, ?_, ?_⟩
    · rw [DirectedEdge.src_reverse, hdst]
    · rw [DirectedEdge.dst_reverse, hsrc]
    · rw [← hh, ← hp2, VoltageAssignment.apply_reverse, add_neg_cancel_right]
    · rw [← hp2, VoltageLiftEdge.mk_reverse]

/-- Every regular voltage lift of a loopless multigraph `B` is loopless. -/
instance instLooplessVoltageLift {B : Graph V E} [B.Loopless] [AddCommGroup H]
    (γ : VoltageAssignment B H) :
    (voltageLift B γ).Loopless where
  not_isLoopAt e x hLoop := by
    rcases exists_directedEdge_of_isLink_voltageLift γ hLoop with ⟨d, hsrc, hdst, -, -⟩
    exact d.isLink.ne (hsrc.trans hdst.symm)

/-- Adjacency equivalence between `voltageLift B γ` and `voltageLiftSimpleGraph B γ`. -/
theorem voltageLift_adj_iff {B : Graph V E} [B.Loopless] [AddCommGroup H]
    (γ : VoltageAssignment B H) (p q : V × H) :
    (voltageLift B γ).Adj p q ↔ (voltageLiftSimpleGraph B γ).Adj p q := by
  rw [voltageLiftSimpleGraph_adj_iff]
  constructor
  · rintro ⟨e, hLink⟩
    rcases exists_directedEdge_of_isLink_voltageLift γ hLink with ⟨d, hsrc, hdst, hq, -⟩
    exact ⟨d, hsrc, hdst, hq⟩
  · rintro ⟨d, hsrc, hdst, hq⟩
    refine ⟨VoltageLiftEdge.mk γ d p.2, ?_⟩
    rw [isLink_voltageLift_iff, VoltageLiftEdge.ends_mk]
    have hp : (d.src, p.2) = p := Prod.ext hsrc rfl
    have hq' : (d.dst, p.2 + γ d) = q := Prod.ext hdst hq.symm
    rw [hp, hq']

/-- If `(voltageLift B γ).Simple` holds on a loopless base multigraph `B`, then no two distinct
directed edges with the same source and destination carry equal voltages. -/
theorem eq_of_src_eq_of_dst_eq_of_voltage_eq {B : Graph V E} [B.Loopless] [AddCommGroup H]
    (γ : VoltageAssignment B H) (hSimple : (voltageLift B γ).Simple)
    {d₁ d₂ : DirectedEdge B} (hsrc : d₁.src = d₂.src) (hdst : d₁.dst = d₂.dst)
    (hγ : γ d₁ = γ d₂) :
    d₁ = d₂ := by
  have hLink₁ : (voltageLift B γ).IsLink (VoltageLiftEdge.mk γ d₁ 0)
      (d₁.src, 0) (d₁.dst, γ d₁) := by
    rw [isLink_voltageLift_iff, VoltageLiftEdge.ends_mk, zero_add]
  have hLink₂ : (voltageLift B γ).IsLink (VoltageLiftEdge.mk γ d₂ 0)
      (d₁.src, 0) (d₁.dst, γ d₁) := by
    rw [isLink_voltageLift_iff, VoltageLiftEdge.ends_mk, hsrc, hdst, hγ, zero_add]
  have heq := hSimple.eq_of_isLink hLink₁ hLink₂
  rcases (VoltageLiftEdge.mk_eq_mk_iff γ d₁ d₂ 0 0).mp heq with ⟨hd, -⟩ | ⟨hd, -⟩
  · exact hd
  · exfalso
    have : d₁.src = d₁.dst := by
      rw [hsrc, hd, DirectedEdge.src_reverse]
    exact d₁.isLink.ne this

/-- Simplicity criterion for `voltageLift B γ` on a loopless base multigraph `B`: no two distinct
directed base edges with the same endpoints carry equal voltages. -/
theorem simple_voltageLift_iff {B : Graph V E} [B.Loopless] [AddCommGroup H]
    (γ : VoltageAssignment B H) :
    (voltageLift B γ).Simple ↔
      ∀ d₁ d₂ : DirectedEdge B,
        d₁.src = d₂.src → d₁.dst = d₂.dst → γ d₁ = γ d₂ → d₁ = d₂ := by
  constructor
  · intro hSimple d₁ d₂ hsrc hdst hγ
    exact eq_of_src_eq_of_dst_eq_of_voltage_eq γ hSimple hsrc hdst hγ
  · intro hUnique
    refine { toLoopless := inferInstance, eq_of_isLink := ?_ }
    intro e₁ e₂ p q hLink₁ hLink₂
    rcases exists_directedEdge_of_isLink_voltageLift γ hLink₁ with
      ⟨d₁, hsrc₁, hdst₁, hq₁, rfl⟩
    rcases exists_directedEdge_of_isLink_voltageLift γ hLink₂ with
      ⟨d₂, hsrc₂, hdst₂, hq₂, rfl⟩
    have hγ : γ d₁ = γ d₂ := add_left_cancel (hq₁.symm.trans hq₂)
    rw [hUnique d₁ d₂ (hsrc₁.trans hsrc₂.symm) (hdst₁.trans hdst₂.symm) hγ]

/-- Graph isomorphism between `(voltageLift B γ).toSimpleGraph` and `voltageLiftSimpleGraph B γ`. -/
def voltageLiftToSimpleGraphIso {B : Graph V E} [B.Loopless] [AddCommGroup H]
    (γ : VoltageAssignment B H) :
    (voltageLift B γ).toSimpleGraph ≃g voltageLiftSimpleGraph B γ where
  toEquiv :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, by simp⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    rw [Graph.toSimpleGraph_adj_iff]
    exact (voltageLift_adj_iff γ p q).symm

/-- Translation of a multigraph walk in `voltageLift B γ` into `voltageLiftSimpleGraph B γ`. -/
def toVoltageLiftSimpleWalk {B : Graph V E} [B.Loopless] [AddCommGroup H]
    (γ : VoltageAssignment B H) :
    {c d : V × H} → (voltageLift B γ).Walk c d → (voltageLiftSimpleGraph B γ).Walk c d
  | _, _, .nil => .nil
  | c, _, .cons (y := m) e h rest =>
    .cons ((voltageLift_adj_iff γ c m).mp ⟨e, h⟩)
      (toVoltageLiftSimpleWalk γ rest)

@[simp]
theorem length_toVoltageLiftSimpleWalk {B : Graph V E} [B.Loopless] [AddCommGroup H]
    (γ : VoltageAssignment B H) {c d : V × H} (q : (voltageLift B γ).Walk c d) :
    (toVoltageLiftSimpleWalk γ q).length = q.length := by
  induction q with
  | nil => simp [toVoltageLiftSimpleWalk]
  | cons _ _ _ ih => simp [toVoltageLiftSimpleWalk, ih]

theorem isNonbacktrackingSimpleWalk_toVoltageLiftSimpleWalk_iff
    {B : Graph V E} [B.Loopless] [AddCommGroup H] (γ : VoltageAssignment B H)
    (hSimple : (voltageLift B γ).Simple) {c d : V × H} (q : (voltageLift B γ).Walk c d) :
    IsNonbacktrackingSimpleWalk (toVoltageLiftSimpleWalk γ q) ↔
      IsNonbacktrackingMultigraphWalk q := by
  induction q with
  | nil =>
    simp [toVoltageLiftSimpleWalk]
  | @cons u v z e₁ h₁ rest ih =>
    cases rest with
    | nil =>
      simp [toVoltageLiftSimpleWalk]
    | @cons v w z e₂ h₂ tail =>
      simp only [toVoltageLiftSimpleWalk] at ih ⊢
      rw [isNonbacktrackingSimpleWalk_cons_cons_iff, isNonbacktrackingMultigraphWalk_cons_cons]
      refine and_congr ?_ ih
      refine ⟨fun huw heq ↦ ?_, fun hne huw ↦ ?_⟩
      · subst heq
        rcases (voltageLift B γ).eq_or_eq_of_isLink_of_isLink h₁ h₂.symm with huw' | huv
        · exact huw huw'
        · exact absurd huv h₁.ne
      · subst huw
        exact hne (hSimple.eq_of_isLink h₁ h₂.symm)

/-- When no two distinct parallel directed base edges carry equal voltages, lifting a
nonbacktracking base walk into `voltageLiftSimpleGraph B γ` preserves nonbacktracking. -/
theorem isNonbacktrackingSimpleWalk_liftSimpleWalk_of_unique {B : Graph V E} [B.Loopless]
    [AddCommGroup H] (γ : VoltageAssignment B H)
    (hUnique : ∀ d₁ d₂ : DirectedEdge B,
      d₁.src = d₂.src → d₁.dst = d₂.dst → γ d₁ = γ d₂ → d₁ = d₂)
    {u v : V} {p : B.Walk u v} (h₀ : H) (hp : IsNonbacktrackingMultigraphWalk p) :
    IsNonbacktrackingSimpleWalk (liftSimpleWalk γ p h₀) := by
  induction p generalizing h₀ with
  | nil =>
    simp [liftSimpleWalk]
  | @cons u w v e₁ h₁ rest ih =>
    cases rest with
    | nil =>
      simp [liftSimpleWalk]
    | @cons w z v e₂ h₂ tail =>
      rw [isNonbacktrackingMultigraphWalk_cons_cons] at hp
      have ih' := ih (h₀ + γ ⟨u, e₁, w, h₁⟩) hp.2
      dsimp only [liftSimpleWalk] at ih' ⊢
      rw [isNonbacktrackingSimpleWalk_copy, SimpleGraph.Walk.copy_cons,
        isNonbacktrackingSimpleWalk_cons_cons_iff]
      refine ⟨?_, ?_⟩
      · intro heq
        have hzu : z = u := congrArg Prod.fst heq.symm
        have hvolt : h₀ + γ ⟨u, e₁, w, h₁⟩ + γ ⟨w, e₂, z, h₂⟩ = h₀ :=
          congrArg Prod.snd heq.symm
        apply hp.1
        rw [add_assoc] at hvolt
        have hsum : γ ⟨u, e₁, w, h₁⟩ + γ ⟨w, e₂, z, h₂⟩ = 0 :=
          add_left_cancel (hvolt.trans (add_zero h₀).symm)
        have hd :
            (⟨u, e₁, w, h₁⟩ : DirectedEdge B) = (⟨w, e₂, z, h₂⟩ : DirectedEdge B).reverse := by
          apply hUnique _ _ (by simp [hzu]) (by simp)
          rw [VoltageAssignment.apply_reverse, eq_neg_of_add_eq_zero_left hsum]
        exact (congrArg DirectedEdge.edge hd).trans (DirectedEdge.edge_reverse _)
      · rw [isNonbacktrackingSimpleWalk_copy] at ih'
        rw [isNonbacktrackingSimpleWalk_iff] at ih' ⊢
        simpa using ih'

/-- When `(voltageLift B γ).Simple` holds, lifting a nonbacktracking base walk directly into
`voltageLiftSimpleGraph B γ` preserves nonbacktracking. -/
theorem isNonbacktrackingSimpleWalk_liftSimpleWalk {B : Graph V E} [B.Loopless]
    [AddCommGroup H] (γ : VoltageAssignment B H) (hSimple : (voltageLift B γ).Simple)
    {u v : V} {p : B.Walk u v} (h₀ : H) (hp : IsNonbacktrackingMultigraphWalk p) :
    IsNonbacktrackingSimpleWalk (liftSimpleWalk γ p h₀) :=
  isNonbacktrackingSimpleWalk_liftSimpleWalk_of_unique γ
    (fun _ _ ↦ eq_of_src_eq_of_dst_eq_of_voltage_eq γ hSimple) h₀ hp

/-- Exact-NB-`s` controller criterion from parallel-voltage distinctness and base walk voltage
surjectivity. -/
theorem isExactNBController_voltageLiftSimpleGraph_of_unique
    {B : Graph V E} [B.Loopless] [AddCommGroup H]
    (γ : VoltageAssignment B H)
    (hUnique : ∀ d₁ d₂ : DirectedEdge B,
      d₁.src = d₂.src → d₁.dst = d₂.dst → γ d₁ = γ d₂ → d₁ = d₂)
    {s : ℕ}
    (hA0 : ∀ (i j : V) (h : H), ∃ p : B.Walk i j,
      p.length = s ∧ IsNonbacktrackingMultigraphWalk p ∧ voltageSum γ p = h) :
    IsExactNBController (voltageLiftSimpleGraph B γ) s := by
  rw [isExactNBController_iff]
  rintro ⟨i, h₁⟩ ⟨j, h₂⟩
  rcases hA0 i j (h₂ - h₁) with ⟨p, hp_len, hp_nb, hp_sum⟩
  refine ⟨(liftSimpleWalk γ p h₁).copy rfl (by rw [hp_sum, add_sub_cancel]), ?_, ?_⟩
  · rw [SimpleGraph.Walk.length_copy, length_liftSimpleWalk, hp_len]
  · rw [isNonbacktrackingSimpleWalk_copy]
    exact isNonbacktrackingSimpleWalk_liftSimpleWalk_of_unique γ hUnique h₁ hp_nb

/-- Exact-NB-`s` controller criterion for `voltageLiftSimpleGraph B γ`: when
`(voltageLift B γ).Simple` holds and every ordered base pair realizes every group element as the
voltage sum of a length-`s` nonbacktracking walk, `voltageLiftSimpleGraph B γ` is an exact-NB-`s`
controller. -/
theorem isExactNBController_voltageLiftSimpleGraph
    {B : Graph V E} [B.Loopless] [AddCommGroup H]
    (γ : VoltageAssignment B H)
    (hSimple : (voltageLift B γ).Simple) {s : ℕ}
    (hA0 : ∀ (i j : V) (h : H), ∃ p : B.Walk i j,
      p.length = s ∧ IsNonbacktrackingMultigraphWalk p ∧ voltageSum γ p = h) :
    IsExactNBController (voltageLiftSimpleGraph B γ) s :=
  isExactNBController_voltageLiftSimpleGraph_of_unique γ
    (fun _ _ ↦ eq_of_src_eq_of_dst_eq_of_voltage_eq γ hSimple) hA0

/-- In a loopless multigraph `B`, outgoing directed edges at `u` correspond bijectively to
incident undirected edges in `B.incidenceSet u`. -/
noncomputable def directedEdgeFromEquivIncidenceSet {B : Graph V E} [B.Loopless] (u : V) :
    {d : DirectedEdge B // d.src = u} ≃ B.incidenceSet u where
  toFun := fun ⟨d, hd⟩ ↦ ⟨d.edge, ⟨d.dst, hd ▸ d.isLink⟩⟩
  invFun e := ⟨⟨u, e.1, Classical.choose e.2, Classical.choose_spec e.2⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨src, edge, dst, hLink⟩, rfl⟩
    ext
    · rfl
    · rfl
    · dsimp only
      have hspec : B.IsLink edge src (Classical.choose ⟨dst, hLink⟩) :=
        Classical.choose_spec ⟨dst, hLink⟩
      rcases B.eq_or_eq_of_isLink_of_isLink hspec.symm hLink with hloop | hdst
      · exact absurd hloop.symm hspec.ne
      · exact hdst
  right_inv := by
    rintro ⟨e, he⟩
    rfl

/-- Bijection between `(voltageLiftSimpleGraph B γ).neighborSet p` and outgoing directed edges
from `p.1` when parallel directed edges have distinct voltages. -/
noncomputable def neighborSetVoltageLiftEquivDirectedEdgeFrom_of_unique
    {B : Graph V E} [B.Loopless] [AddCommGroup H] (γ : VoltageAssignment B H)
    (hUnique : ∀ d₁ d₂ : DirectedEdge B,
      d₁.src = d₂.src → d₁.dst = d₂.dst → γ d₁ = γ d₂ → d₁ = d₂) (p : V × H) :
    (voltageLiftSimpleGraph B γ).neighborSet p ≃ {d : DirectedEdge B // d.src = p.1} :=
  Equiv.symm <| Equiv.ofBijective
    (fun d : {d : DirectedEdge B // d.src = p.1} ↦
      ⟨(d.1.dst, p.2 + γ d.1),
        (voltageLiftSimpleGraph_adj_iff B γ p _).mpr ⟨d.1, d.2, rfl, rfl⟩⟩)
    ⟨by
      rintro ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ heq
      have hval := congrArg Subtype.val heq
      exact Subtype.ext (hUnique d₁ d₂ (hd₁.trans hd₂.symm) (congrArg Prod.fst hval)
        (add_left_cancel (congrArg Prod.snd hval))),
     by
      rintro ⟨⟨v, h'⟩, hadj⟩
      rcases (voltageLiftSimpleGraph_adj_iff B γ p (v, h')).mp hadj with ⟨d, hsrc, hdst, hh'⟩
      exact ⟨⟨d, hsrc⟩, Subtype.ext (Prod.ext hdst hh'.symm)⟩⟩

/-- Degree preservation under parallel-voltage distinctness. -/
theorem degree_voltageLiftSimpleGraph_of_unique
    {B : Graph V E} [B.Loopless] [Finite E] [AddCommGroup H]
    (γ : VoltageAssignment B H) [(voltageLiftSimpleGraph B γ).LocallyFinite]
    (hUnique : ∀ d₁ d₂ : DirectedEdge B,
      d₁.src = d₂.src → d₁.dst = d₂.dst → γ d₁ = γ d₂ → d₁ = d₂) (p : V × H) :
    (voltageLiftSimpleGraph B γ).degree p = B.degree p.1 := by
  have hfin : (B.incidenceSet p.1).Finite := Set.toFinite _
  have hloop : B.loopSet p.1 = ∅ := by ext; simp
  have hequiv := (neighborSetVoltageLiftEquivDirectedEdgeFrom_of_unique γ hUnique p).trans
    (directedEdgeFromEquivIncidenceSet p.1)
  rw [Graph.degree_eq_ncard_add_ncard hfin, hloop, Set.ncard_empty, add_zero,
    ← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    ← Nat.card_coe_set_eq, Nat.card_congr hequiv]

/-- Degree preservation for simple regular voltage lifts: at every lifted vertex `p : V × H`,
`(voltageLiftSimpleGraph B γ).degree p = B.degree p.1`. -/
theorem degree_voltageLiftSimpleGraph {B : Graph V E} [B.Loopless] [Finite E] [AddCommGroup H]
    (γ : VoltageAssignment B H) [(voltageLiftSimpleGraph B γ).LocallyFinite]
    (hSimple : (voltageLift B γ).Simple) (p : V × H) :
    (voltageLiftSimpleGraph B γ).degree p = B.degree p.1 :=
  degree_voltageLiftSimpleGraph_of_unique γ
    (fun _ _ ↦ eq_of_src_eq_of_dst_eq_of_voltage_eq γ hSimple) p

/-- Regularity preservation under parallel-voltage distinctness. -/
theorem isRegularOfDegree_voltageLiftSimpleGraph_of_unique
    {B : Graph V E} [B.Loopless] [Finite E] [AddCommGroup H]
    (γ : VoltageAssignment B H) [(voltageLiftSimpleGraph B γ).LocallyFinite]
    (hUnique : ∀ d₁ d₂ : DirectedEdge B,
      d₁.src = d₂.src → d₁.dst = d₂.dst → γ d₁ = γ d₂ → d₁ = d₂)
    {ρ : ℕ} (hdeg : ∀ u : V, B.degree u = ρ) :
    (voltageLiftSimpleGraph B γ).IsRegularOfDegree ρ := fun p ↦ by
  rw [degree_voltageLiftSimpleGraph_of_unique γ hUnique p, hdeg p.1]

/-- If `B` is a loopless `ρ`-regular multigraph (`∀ u : V, B.degree u = ρ`) and
`(voltageLift B γ).Simple` holds, then `voltageLiftSimpleGraph B γ` is `ρ`-regular. -/
theorem isRegularOfDegree_voltageLiftSimpleGraph_of_forall_degree
    {B : Graph V E} [B.Loopless] [Finite E] [AddCommGroup H]
    (γ : VoltageAssignment B H) [(voltageLiftSimpleGraph B γ).LocallyFinite]
    (hSimple : (voltageLift B γ).Simple) {ρ : ℕ} (hdeg : ∀ u : V, B.degree u = ρ) :
    (voltageLiftSimpleGraph B γ).IsRegularOfDegree ρ :=
  isRegularOfDegree_voltageLiftSimpleGraph_of_unique γ
    (fun _ _ ↦ eq_of_src_eq_of_dst_eq_of_voltage_eq γ hSimple) hdeg

/-- Subgroup of `H` consisting of all voltage sums of closed walks in `B` based at `u₀`. -/
def closedWalkVoltageSubgroup {B : Graph V E} [AddCommGroup H]
    (γ : VoltageAssignment B H) (u₀ : V) : AddSubgroup H where
  carrier := {h : H | ∃ c : B.Walk u₀ u₀, voltageSum γ c = h}
  zero_mem' := ⟨.nil, voltageSum_nil γ u₀⟩
  add_mem' := by rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁.append c₂, voltageSum_append γ c₁ c₂⟩
  neg_mem' := by rintro _ ⟨c, rfl⟩; exact ⟨c.reverse, voltageSum_reverse γ c⟩

@[simp]
theorem mem_closedWalkVoltageSubgroup_iff {B : Graph V E} [AddCommGroup H]
    (γ : VoltageAssignment B H) (u₀ : V) (h : H) :
    h ∈ closedWalkVoltageSubgroup γ u₀ ↔ ∃ c : B.Walk u₀ u₀, voltageSum γ c = h := Iff.rfl

/-- If every vertex of `B` is reachable from `u₀` and closed walks based at `u₀` generate all of
`H`, then `voltageLiftSimpleGraph B γ` is connected. -/
theorem connected_voltageLiftSimpleGraph_of_closedWalkVoltageSubgroup_eq_top
    {B : Graph V E} [B.Loopless] [AddCommGroup H] (γ : VoltageAssignment B H) (u₀ : V)
    (hReach : ∀ v : V, B.Reachable u₀ v) (hGen : closedWalkVoltageSubgroup γ u₀ = ⊤) :
    (voltageLiftSimpleGraph B γ).Connected := by
  have : Nonempty (V × H) := ⟨(u₀, 0)⟩
  refine SimpleGraph.Connected.mk ?_
  have hFromOrigin : ∀ p : V × H, (voltageLiftSimpleGraph B γ).Reachable (u₀, 0) p := by
    rintro ⟨v, k⟩
    refine (hReach v).elim fun p ↦ ?_
    have hmem : k - voltageSum γ p ∈ closedWalkVoltageSubgroup γ u₀ := by rw [hGen]; trivial
    rcases (mem_closedWalkVoltageSubgroup_iff γ u₀ _).mp hmem with ⟨c, hc⟩
    exact ⟨(liftSimpleWalk γ (c.append p) 0).copy rfl
      (by rw [zero_add, voltageSum_append, hc, sub_add_cancel])⟩
  exact fun p q ↦ (hFromOrigin p).symm.trans (hFromOrigin q)

end SimpleVoltageLift

end Papers.arxiv_2606_15860
