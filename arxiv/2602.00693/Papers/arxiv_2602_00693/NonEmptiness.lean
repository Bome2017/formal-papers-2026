module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Nurisso, Pierrick Leroy, Giovanni
   Petri, Francesco Vaccarino, "Topology and Geometry of the Learning Space of ReLU Networks:
   Connectivity and Singularities", arXiv:2602.00693 (v1), https://arxiv.org/abs/2602.00693.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00693.Defs
public import PaperLib.Geometry.RealAlgebraic.CoaxialQuadric

import Mathlib.Tactic.Linarith

/-!
# Non-Emptiness and Coaxial Quadric Connectedness of Feed-Forward Invariant Sets

This module establishes the universal non-emptiness of the invariant set $\mathcal{H}_G(c)$ for
every feed-forward DAG neural network `G` and balance vector `c`, together with its coaxial quadric
connectedness criterion and non-bottleneck edge-deletion stability.

1. **Coaxial non-emptiness criterion**: `nonempty_invariantSet_iff_mem_columnCone` lifts
   López de Medrano's Proposition 4.1 (`Matrix.nonempty_coaxialQuadricSet_iff`) to
   `invariantSet G c`.
2. **Constructive path-adjustment proof**: `walkIndicator` builds edge indicator vectors along
   directed walks `TauCeti.ArrowWalk`, `reducedIncidenceMatrix_mulVec_walkIndicator` computes their
   telescoping net balance, and `exists_nonneg_supported_adjustment` adjusts any initial edge flow
   node-by-node using walks from `G.inputs` or to `G.outputs` (including edge-restricted and
   single-edge-avoiding variants `exists_nonneg_avoiding_edge_adjustment`). Applying this to
   `x₀ = 1` proves `columnCone_reducedIncidenceMatrix_eq_univ` and `nonempty_invariantSet`.
3. **Edge deletion and connectedness**: `deleteEdgeDigraph` and `deletedInvariantSet` express
   single-edge deletion $\mathcal{H}_{G_{-e}}(c)$, yielding
   `isConnected_invariantSet_iff_forall_mem_columnCone_deleteCol`,
   `isConnected_invariantSet_iff_forall_nonempty_deleted`, and
   `isPathConnected_invariantSet_iff_isConnected` via López de Medrano's Proposition 4.7.
4. **Non-bottleneck edge deletion**: `deleteEdgeDAG` shows that deleting an edge `(u, w)` with
   `u ∉ outBottlenecks G` and `w ∉ inBottlenecks G` preserves all `FeedForwardDAG` axioms, yielding
   `mem_columnCone_deleteCol_of_not_bottleneck`.

## Main declarations

- `Papers.arxiv_2602_00693.nonempty_invariantSet_iff_mem_columnCone`
- `Papers.arxiv_2602_00693.walkIndicator`,
  `Papers.arxiv_2602_00693.reducedIncidenceMatrix_mulVec_walkIndicator`
- `Papers.arxiv_2602_00693.exists_nonneg_supported_single_adjustment`,
  `Papers.arxiv_2602_00693.exists_nonneg_avoiding_edge_adjustment`,
  `Papers.arxiv_2602_00693.exists_nonneg_supported_adjustment`
- `Papers.arxiv_2602_00693.exists_nonneg_mulVec_eq`,
  `Papers.arxiv_2602_00693.columnCone_reducedIncidenceMatrix_eq_univ`,
  `Papers.arxiv_2602_00693.nonempty_invariantSet`
- `Papers.arxiv_2602_00693.deleteEdgeDigraph`,
  `Papers.arxiv_2602_00693.extendZeroEdge`,
  `Papers.arxiv_2602_00693.deletedInvariantSet`,
  `Papers.arxiv_2602_00693.isConnected_invariantSet_iff_forall_mem_columnCone_deleteCol`,
  `Papers.arxiv_2602_00693.isConnected_invariantSet_iff_forall_nonempty_deleted`,
  `Papers.arxiv_2602_00693.isPathConnected_invariantSet_iff_isConnected`
- `Papers.arxiv_2602_00693.deleteEdgeDAG`,
  `Papers.arxiv_2602_00693.mem_columnCone_deleteCol_of_not_bottleneck`

## Source correspondence

- `main.tex` (`arXiv:2602.00693v1`):
  - Section 3.1 (`prop:non-empty`, L300–302): `nonempty_invariantSet`.
  - Section 3.2 (`prop:connected_general_old`, L323–325):
    `isConnected_invariantSet_iff_forall_nonempty_deleted`.
  - Appendix C (`prop:non-empty_general`, L606–612): `nonempty_invariantSet_iff_mem_columnCone`.
  - Appendix C (`proof:non-empty`, L625–671): `walkIndicator`,
    `reducedIncidenceMatrix_mulVec_walkIndicator`, `exists_nonneg_mulVec_eq`,
    `columnCone_reducedIncidenceMatrix_eq_univ`.
  - Appendix D (`prop:connected_general`, L689–695):
    `isConnected_invariantSet_iff_forall_mem_columnCone_deleteCol`,
    `isPathConnected_invariantSet_iff_isConnected`.
  - Appendix D.2a (`lem:flow_connected`, Case 1, L830): `deleteEdgeDAG`,
    `mem_columnCone_deleteCol_of_not_bottleneck`.
  - Appendix D.2a (`lem:flow_connected`, Case 2, L871–885 support):
    `exists_nonneg_avoiding_edge_adjustment`, `exists_nonneg_supported_adjustment`.
-/

public section

namespace Papers.arxiv_2602_00693

open Finset Matrix Relation Set

section CoaxialNonEmptiness

universe u
variable {V : Type u}

/-- The invariant set `invariantSet G c` is nonempty if and only if `c` lies in the column cone
of `reducedIncidenceMatrix G`. -/
theorem nonempty_invariantSet_iff_mem_columnCone [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ) :
    (invariantSet G c).Nonempty ↔ c ∈ Matrix.columnCone (reducedIncidenceMatrix G) := by
  rw [invariantSet_def]
  exact Matrix.nonempty_coaxialQuadricSet_iff

end CoaxialNonEmptiness

section WalkAdjustment

universe u
variable {V : Type u}

/-- Edge-incidence vector of a directed walk `p` in `G`, accumulating `+1` at each traversed
edge. Since `G` is acyclic, every walk is a simple path and `walkIndicator G p` assigns `1` to
each traversed edge and `0` elsewhere. -/
noncomputable def walkIndicator [DecidableEq V] (G : FeedForwardDAG V) {s : V} :
    ∀ {t : V}, TauCeti.ArrowWalk G.graph.AdjHom s t → Edge G → ℝ
  | _, @Quiver.Path.nil _ .(_) _ => 0
  | _, @Quiver.Path.cons _ .(_) _ _ _ q e =>
      walkIndicator G q + Pi.single (⟨_, _, e.down⟩ : Edge G) 1

/-- The indicator vector of a length-zero walk is zero. -/
@[simp]
theorem walkIndicator_nil [DecidableEq V] (G : FeedForwardDAG V) (s : V) :
    walkIndicator G (TauCeti.ArrowWalk.nil s) = 0 := by
  rfl

/-- Extending a walk by an arrow `e` adds `Pi.single ⟨t, w, e.down⟩ 1` to `walkIndicator`. -/
@[simp]
theorem walkIndicator_cons [DecidableEq V] (G : FeedForwardDAG V) {s t w : V}
    (q : TauCeti.ArrowWalk G.graph.AdjHom s t) (e : G.graph.AdjHom t w) :
    walkIndicator G (TauCeti.ArrowWalk.cons q e) =
      walkIndicator G q + Pi.single (⟨t, w, e.down⟩ : Edge G) 1 := by
  rfl

/-- Every entry of `walkIndicator G p` is nonnegative. -/
theorem walkIndicator_nonneg [DecidableEq V] (G : FeedForwardDAG V) {s t : V}
    (p : TauCeti.ArrowWalk G.graph.AdjHom s t) (e : Edge G) :
    0 ≤ walkIndicator G p e := by
  induction p with
  | nil => simp
  | cons q e' ih =>
    rw [walkIndicator_cons, Pi.add_apply]
    refine add_nonneg ih ?_
    rw [Pi.single_apply]
    split_ifs <;> norm_num

private lemma sigma_adjHom_eq_iff (G : FeedForwardDAG V) (e : Edge G) {x y : V}
    (e' : G.graph.AdjHom x y) :
    (⟨e.src, e.dst, ⟨e.adj⟩⟩ : Σ u w, G.graph.AdjHom u w) = ⟨x, y, e'⟩ ↔
      e = ⟨x, y, e'.down⟩ := by
  constructor
  · intro h
    exact Edge.ext (congrArg Sigma.fst h) (congrArg (fun a ↦ a.2.1) h)
  · rintro rfl
    rfl

/-- `walkIndicator G p` vanishes on every edge not traversed by `p`. -/
theorem walkIndicator_eq_zero_of_not_mem_arrows [DecidableEq V] (G : FeedForwardDAG V)
    {s t : V} (p : TauCeti.ArrowWalk G.graph.AdjHom s t) {e : Edge G}
    (hne : (⟨e.src, e.dst, ⟨e.adj⟩⟩ : Σ u w, G.graph.AdjHom u w) ∉
      TauCeti.ArrowWalk.arrows p) :
    walkIndicator G p e = 0 := by
  induction p with
  | nil => simp
  | @cons x y q e' ih =>
    rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton, not_or] at hne
    have hne_edge : e ≠ ⟨x, y, e'.down⟩ := (sigma_adjHom_eq_iff G e e').not.mp hne.2
    rw [walkIndicator_cons, Pi.add_apply, ih hne.1, Pi.single_eq_of_ne hne_edge, zero_add]

/-- Because `G` is acyclic, every directed walk is a simple path and `walkIndicator G p` equals
`1` on every traversed edge. -/
theorem walkIndicator_eq_one_of_mem_arrows [DecidableEq V] (G : FeedForwardDAG V)
    {s t : V} (p : TauCeti.ArrowWalk G.graph.AdjHom s t) {e : Edge G}
    (hmem : (⟨e.src, e.dst, ⟨e.adj⟩⟩ : Σ u w, G.graph.AdjHom u w) ∈
      TauCeti.ArrowWalk.arrows p) :
    walkIndicator G p e = 1 := by
  induction p with
  | nil => simp at hmem
  | @cons x y q e' ih =>
    have hnodup : (TauCeti.ArrowWalk.arrows (TauCeti.ArrowWalk.cons q e')).Nodup :=
      (G.acyclic.isPath_arrowWalk (TauCeti.ArrowWalk.cons q e')).nodup_arrows
    rw [TauCeti.ArrowWalk.arrows_cons] at hnodup hmem
    have hnotin : (⟨x, y, e'⟩ : Σ u w, G.graph.AdjHom u w) ∉ TauCeti.ArrowWalk.arrows q := by
      rw [List.nodup_append] at hnodup
      exact fun hq ↦ hnodup.2.2 ⟨x, y, e'⟩ hq ⟨x, y, e'⟩ (List.mem_singleton_self _) rfl
    rw [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hq | heq
    · have hne_sig : (⟨e.src, e.dst, ⟨e.adj⟩⟩ : Σ u w, G.graph.AdjHom u w) ≠ ⟨x, y, e'⟩ :=
        fun h ↦ hnotin (h ▸ hq)
      have hne_edge : e ≠ ⟨x, y, e'.down⟩ := (sigma_adjHom_eq_iff G e e').not.mp hne_sig
      rw [walkIndicator_cons, Pi.add_apply, ih hq, Pi.single_eq_of_ne hne_edge, add_zero]
    · have hnot_q : (⟨e.src, e.dst, ⟨e.adj⟩⟩ : Σ u w, G.graph.AdjHom u w) ∉
          TauCeti.ArrowWalk.arrows q := heq ▸ hnotin
      have heq_edge : e = ⟨x, y, e'.down⟩ := (sigma_adjHom_eq_iff G e e').mp heq
      rw [walkIndicator_cons, Pi.add_apply, walkIndicator_eq_zero_of_not_mem_arrows G q hnot_q,
        heq_edge, Pi.single_eq_same, zero_add]

/-- Every entry of `walkIndicator G p` is either `0` or `1`. -/
theorem walkIndicator_eq_zero_or_one [DecidableEq V] (G : FeedForwardDAG V) {s t : V}
    (p : TauCeti.ArrowWalk G.graph.AdjHom s t) (e : Edge G) :
    walkIndicator G p e = 0 ∨ walkIndicator G p e = 1 := by
  by_cases hmem : (⟨e.src, e.dst, ⟨e.adj⟩⟩ : Σ u w, G.graph.AdjHom u w) ∈
      TauCeti.ArrowWalk.arrows p
  · exact Or.inr (walkIndicator_eq_one_of_mem_arrows G p hmem)
  · exact Or.inl (walkIndicator_eq_zero_of_not_mem_arrows G p hmem)

/-- If every arrow traversed by `p` lies in `E_allow`, then `walkIndicator G p` vanishes outside
`E_allow`. -/
theorem walkIndicator_eq_zero_of_arrows_subset [DecidableEq V] (G : FeedForwardDAG V)
    (E_allow : Set (Edge G)) {s t : V} (p : TauCeti.ArrowWalk G.graph.AdjHom s t)
    (hp : ∀ a ∈ TauCeti.ArrowWalk.arrows p, (⟨a.1, a.2.1, a.2.2.down⟩ : Edge G) ∈ E_allow)
    {e : Edge G} (he : e ∉ E_allow) :
    walkIndicator G p e = 0 :=
  walkIndicator_eq_zero_of_not_mem_arrows G p fun hmem ↦ he (hp _ hmem)

/-- If `p` avoids the edge `e*`, then `walkIndicator G p e* = 0`. -/
theorem walkIndicator_eq_zero_of_not_mem [DecidableEq V] (G : FeedForwardDAG V)
    (e_star : Edge G) {s t : V} (p : TauCeti.ArrowWalk G.graph.AdjHom s t)
    (hp : ∀ a ∈ TauCeti.ArrowWalk.arrows p, (a.1, a.2.1) ≠ (e_star.src, e_star.dst)) :
    walkIndicator G p e_star = 0 :=
  walkIndicator_eq_zero_of_arrows_subset G {e : Edge G | e ≠ e_star} p
    (fun a ha heq ↦ hp a ha (by rw [← heq])) (fun h ↦ h rfl)

/-- Telescoping incidence-balance identity for `walkIndicator G p`: multiplying
`reducedIncidenceMatrix G` by `walkIndicator G p` yields `+1` at `t`, `-1` at `s`, and `0` at all
other hidden neurons. -/
theorem reducedIncidenceMatrix_mulVec_walkIndicator [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) {s t : V} (p : TauCeti.ArrowWalk G.graph.AdjHom s t)
    (v : Hidden G) :
    (reducedIncidenceMatrix G *ᵥ walkIndicator G p) v =
      (if v.val = t then (1 : ℝ) else 0) - (if v.val = s then 1 else 0) := by
  induction p with
  | nil => simp
  | @cons x y q e ih =>
    let e₀ : Edge G := ⟨x, y, e.down⟩
    have hsingle : (reducedIncidenceMatrix G *ᵥ Pi.single e₀ (1 : ℝ)) v =
        (if v.val = y then (1 : ℝ) else 0) - (if v.val = x then 1 else 0) := by
      rw [Matrix.mulVec_single_one, Matrix.col_apply, reducedIncidenceMatrix_apply]
    rw [walkIndicator_cons, Matrix.mulVec_add, Pi.add_apply, ih, hsingle]
    ring

/-- Adding `δ • walkIndicator G p` shifts `reducedIncidenceMatrix G *ᵥ x` by `+δ` at `t` (if
hidden), `-δ` at `s` (if hidden), and `0` everywhere else. -/
theorem reducedIncidenceMatrix_mulVec_add_smul_walkIndicator [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (x : Edge G → ℝ) (δ : ℝ) {s t : V}
    (p : TauCeti.ArrowWalk G.graph.AdjHom s t) (v : Hidden G) :
    (reducedIncidenceMatrix G *ᵥ (x + δ • walkIndicator G p)) v =
      (reducedIncidenceMatrix G *ᵥ x) v +
        δ * ((if v.val = t then (1 : ℝ) else 0) - (if v.val = s then 1 else 0)) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    reducedIncidenceMatrix_mulVec_walkIndicator]

/-- A walk from `G.inputs` to a hidden neuron `v` has net reduced incidence `Pi.single v 1`. -/
theorem reducedIncidenceMatrix_mulVec_walkIndicator_from_inputs [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) {s : V} (hs : s ∈ G.inputs) (v : Hidden G)
    (p : TauCeti.ArrowWalk G.graph.AdjHom s v.val) :
    reducedIncidenceMatrix G *ᵥ walkIndicator G p = Pi.single v 1 := by
  ext w
  have hws : w.val ≠ s := fun heq ↦ w.notMem_inputs (heq ▸ hs)
  rw [reducedIncidenceMatrix_mulVec_walkIndicator, Pi.single_apply]
  by_cases hwv : w = v
  · subst hwv
    simp [hws]
  · have hne : w.val ≠ v.val := fun h ↦ hwv (Hidden.ext h)
    simp [hwv, hne, hws]

/-- A walk from a hidden neuron `v` to `G.outputs` has net reduced incidence `Pi.single v (-1)`.
-/
theorem reducedIncidenceMatrix_mulVec_walkIndicator_to_outputs [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (v : Hidden G) {t : V} (ht : t ∈ G.outputs)
    (p : TauCeti.ArrowWalk G.graph.AdjHom v.val t) :
    reducedIncidenceMatrix G *ᵥ walkIndicator G p = Pi.single v (-1) := by
  ext w
  have hwt : w.val ≠ t := fun heq ↦ w.notMem_outputs (heq ▸ ht)
  rw [reducedIncidenceMatrix_mulVec_walkIndicator, Pi.single_apply]
  by_cases hwv : w = v
  · subst hwv
    simp [hwt]
  · have hne : w.val ≠ v.val := fun h ↦ hwv (Hidden.ext h)
    simp [hwv, hne, hwt]

/-- Single-neuron flow adjustment supported on an allowed edge subset `E_allow`: if `u` admits
an allowed walk from `G.inputs` (when `0 < d`) or to `G.outputs` (when `d < 0`), then there is a
nonnegative flow `δ` supported on `E_allow` realizing net balance `Pi.single u d`. -/
theorem exists_nonneg_supported_single_adjustment [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (E_allow : Set (Edge G)) (u : Hidden G) (d : ℝ)
    (h_in : 0 < d → ∃ s ∈ G.inputs, ∃ p : TauCeti.ArrowWalk G.graph.AdjHom s u.val,
      ∀ a ∈ TauCeti.ArrowWalk.arrows p, (⟨a.1, a.2.1, a.2.2.down⟩ : Edge G) ∈ E_allow)
    (h_out : d < 0 → ∃ t ∈ G.outputs, ∃ p : TauCeti.ArrowWalk G.graph.AdjHom u.val t,
      ∀ a ∈ TauCeti.ArrowWalk.arrows p, (⟨a.1, a.2.1, a.2.2.down⟩ : Edge G) ∈ E_allow) :
    ∃ δ : Edge G → ℝ,
      (∀ e, 0 ≤ δ e) ∧
      (∀ e, e ∉ E_allow → δ e = 0) ∧
      reducedIncidenceMatrix G *ᵥ δ = Pi.single u d := by
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · obtain ⟨t, ht, p, hp⟩ := h_out hd
    refine ⟨(-d) • walkIndicator G p, ?_, ?_, ?_⟩
    · intro e
      exact mul_nonneg (neg_nonneg.mpr hd.le) (walkIndicator_nonneg G p e)
    · intro e he
      simp [walkIndicator_eq_zero_of_arrows_subset G E_allow p hp he]
    · rw [Matrix.mulVec_smul, reducedIncidenceMatrix_mulVec_walkIndicator_to_outputs G u ht p]
      ext w
      simp [Pi.single_apply]
  · refine ⟨0, fun _ ↦ le_rfl, fun _ _ ↦ rfl, ?_⟩
    rw [Matrix.mulVec_zero]
    ext w
    simp [Pi.single_apply]
  · obtain ⟨s, hs, p, hp⟩ := h_in hd
    refine ⟨d • walkIndicator G p, ?_, ?_, ?_⟩
    · intro e
      exact mul_nonneg hd.le (walkIndicator_nonneg G p e)
    · intro e he
      simp [walkIndicator_eq_zero_of_arrows_subset G E_allow p hp he]
    · rw [Matrix.mulVec_smul, reducedIncidenceMatrix_mulVec_walkIndicator_from_inputs G hs u p]
      ext w
      simp [Pi.single_apply]

/-- Single-neuron flow adjustment avoiding a designated edge `e*`: if `u` admits a walk from
`G.inputs` avoiding `e*` (when `0 < d`) or to `G.outputs` avoiding `e*` (when `d < 0`), then there
is a nonnegative flow `δ` with `δ e* = 0` and `reducedIncidenceMatrix G *ᵥ δ = Pi.single u d`. -/
theorem exists_nonneg_avoiding_edge_adjustment [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (e_star : Edge G) (u : Hidden G) (d : ℝ)
    (h_in : 0 < d → ∃ s ∈ G.inputs, ∃ p : TauCeti.ArrowWalk G.graph.AdjHom s u.val,
      ∀ a ∈ TauCeti.ArrowWalk.arrows p, (a.1, a.2.1) ≠ (e_star.src, e_star.dst))
    (h_out : d < 0 → ∃ t ∈ G.outputs, ∃ p : TauCeti.ArrowWalk G.graph.AdjHom u.val t,
      ∀ a ∈ TauCeti.ArrowWalk.arrows p, (a.1, a.2.1) ≠ (e_star.src, e_star.dst)) :
    ∃ δ : Edge G → ℝ,
      (∀ e, 0 ≤ δ e) ∧
      δ e_star = 0 ∧
      reducedIncidenceMatrix G *ᵥ δ = Pi.single u d := by
  let E_allow : Set (Edge G) := {e : Edge G | e ≠ e_star}
  obtain ⟨δ, hnonneg, hsupp, hmul⟩ :=
    exists_nonneg_supported_single_adjustment G E_allow u d
      (fun hd ↦ by
        obtain ⟨s, hs, p, hp⟩ := h_in hd
        exact ⟨s, hs, p, fun a ha heq ↦ hp a ha (by rw [← heq])⟩)
      (fun hd ↦ by
        obtain ⟨t, ht, p, hp⟩ := h_out hd
        exact ⟨t, ht, p, fun a ha heq ↦ hp a ha (by rw [← heq])⟩)
  exact ⟨δ, hnonneg, hsupp e_star (fun h ↦ h rfl), hmul⟩

/-- Multi-node flow adjustment on a finite subset `U : Finset (Hidden G)` using only edges in
`E_allow`: starting from any `x₀ : Edge G → ℝ`, if every `u ∈ U` has an allowed walk from
`G.inputs` (when `(reducedIncidenceMatrix G *ᵥ x₀) u < c u`) and to `G.outputs` (when
`c u < (reducedIncidenceMatrix G *ᵥ x₀) u`), then there exists `x ≥ x₀` agreeing with `x₀` outside
`E_allow`, matching `c` on `U`, and preserving `reducedIncidenceMatrix G *ᵥ x₀` outside `U`. -/
theorem exists_nonneg_supported_adjustment [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (E_allow : Set (Edge G)) (U : Finset (Hidden G))
    (x₀ : Edge G → ℝ) (c : Hidden G → ℝ)
    (h_in : ∀ u ∈ U, (reducedIncidenceMatrix G *ᵥ x₀) u < c u →
      ∃ s ∈ G.inputs, ∃ p : TauCeti.ArrowWalk G.graph.AdjHom s u.val,
        ∀ a ∈ TauCeti.ArrowWalk.arrows p, (⟨a.1, a.2.1, a.2.2.down⟩ : Edge G) ∈ E_allow)
    (h_out : ∀ u ∈ U, c u < (reducedIncidenceMatrix G *ᵥ x₀) u →
      ∃ t ∈ G.outputs, ∃ p : TauCeti.ArrowWalk G.graph.AdjHom u.val t,
        ∀ a ∈ TauCeti.ArrowWalk.arrows p, (⟨a.1, a.2.1, a.2.2.down⟩ : Edge G) ∈ E_allow) :
    ∃ x : Edge G → ℝ,
      (∀ e, x₀ e ≤ x e) ∧
      (∀ e, e ∉ E_allow → x e = x₀ e) ∧
      (∀ u ∈ U, (reducedIncidenceMatrix G *ᵥ x) u = c u) ∧
      (∀ w : Hidden G, w ∉ U →
        (reducedIncidenceMatrix G *ᵥ x) w = (reducedIncidenceMatrix G *ᵥ x₀) w) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    exact ⟨x₀, fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ _ ↦ rfl⟩
  | @insert u S hu ih =>
    obtain ⟨x₁, hx₁_le, hx₁_supp, hx₁_U, hx₁_out⟩ := ih
      (fun v hv ↦ h_in v (Finset.mem_insert_of_mem hv))
      (fun v hv ↦ h_out v (Finset.mem_insert_of_mem hv))
    have hx₁_u : (reducedIncidenceMatrix G *ᵥ x₁) u = (reducedIncidenceMatrix G *ᵥ x₀) u :=
      hx₁_out u hu
    let d : ℝ := c u - (reducedIncidenceMatrix G *ᵥ x₁) u
    have hd_pos : 0 < d → (reducedIncidenceMatrix G *ᵥ x₀) u < c u := by
      intro hd; dsimp [d] at hd; linarith
    have hd_neg : d < 0 → c u < (reducedIncidenceMatrix G *ᵥ x₀) u := by
      intro hd; dsimp [d] at hd; linarith
    obtain ⟨δ, hδ_nonneg, hδ_supp, hδ_mul⟩ := exists_nonneg_supported_single_adjustment G E_allow
      u d (fun hd ↦ h_in u (Finset.mem_insert_self u S) (hd_pos hd))
      (fun hd ↦ h_out u (Finset.mem_insert_self u S) (hd_neg hd))
    refine ⟨x₁ + δ, fun e ↦ ?_, fun e he ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · exact le_trans (hx₁_le e) (le_add_of_nonneg_right (hδ_nonneg e))
    · rw [Pi.add_apply, hx₁_supp e he, hδ_supp e he, add_zero]
    · rw [Matrix.mulVec_add, Pi.add_apply, hδ_mul]
      rcases Finset.mem_insert.mp hw with rfl | hwS
      · simp [d]
      · have hne : w ≠ u := fun h ↦ hu (h ▸ hwS)
        rw [Pi.single_eq_of_ne hne, add_zero, hx₁_U w hwS]
    · rw [Finset.mem_insert, not_or] at hw
      rw [Matrix.mulVec_add, Pi.add_apply, hδ_mul, Pi.single_eq_of_ne hw.1, add_zero,
        hx₁_out w hw.2]

/-- Constructive flow existence: starting from `x₀ = 1` and adjusting node-by-node along walks
from `inputs` or to `outputs`, every `c : Hidden G → ℝ` admits `x ≥ 0` with
`reducedIncidenceMatrix G *ᵥ x = c`. -/
theorem exists_nonneg_mulVec_eq [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    (c : Hidden G → ℝ) :
    ∃ x : Edge G → ℝ, (∀ e, 0 ≤ x e) ∧ reducedIncidenceMatrix G *ᵥ x = c := by
  obtain ⟨x, hx_le, _, hx_eq, _⟩ := exists_nonneg_supported_adjustment G Set.univ Finset.univ
    (fun _ ↦ 1) c
    (fun u _ _ ↦ by
      obtain ⟨s, hs, ⟨p⟩⟩ := G.exists_walk_from_inputs u.val u.notMem_inputs u.notMem_outputs
      exact ⟨s, hs, p, fun _ _ ↦ trivial⟩)
    (fun u _ _ ↦ by
      obtain ⟨t, ht, ⟨p⟩⟩ := G.exists_walk_to_outputs u.val u.notMem_inputs u.notMem_outputs
      exact ⟨t, ht, p, fun _ _ ↦ trivial⟩)
  exact ⟨x, fun e ↦ le_trans zero_le_one (hx_le e), funext fun u ↦ hx_eq u (Finset.mem_univ u)⟩

/-- The column cone of `reducedIncidenceMatrix G` is the entire space `Hidden G → ℝ`. -/
theorem columnCone_reducedIncidenceMatrix_eq_univ [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) :
    Matrix.columnCone (reducedIncidenceMatrix G) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun c ↦
    Matrix.mem_columnCone_iff.mpr (exists_nonneg_mulVec_eq G c)

/-- Every feed-forward DAG neural network has a nonempty invariant set `invariantSet G c` for
every balance vector `c : Hidden G → ℝ`. -/
theorem nonempty_invariantSet [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    (c : Hidden G → ℝ) :
    (invariantSet G c).Nonempty :=
  (nonempty_invariantSet_iff_mem_columnCone G c).mpr
    (by rw [columnCone_reducedIncidenceMatrix_eq_univ]; trivial)

end WalkAdjustment

section EdgeDeletionAndConnectedness

universe u
variable {V : Type u}

/-- Directed graph obtained from `G.graph` by deleting the single directed edge `e`. -/
def deleteEdgeDigraph (G : FeedForwardDAG V) (e : Edge G) : Digraph V where
  Adj u w := G.graph.Adj u w ∧ (u, w) ≠ (e.src, e.dst)

/-- Definitional unfolding of `deleteEdgeDigraph`. -/
theorem deleteEdgeDigraph_def (G : FeedForwardDAG V) (e : Edge G) :
    deleteEdgeDigraph G e = ⟨fun u w ↦ G.graph.Adj u w ∧ (u, w) ≠ (e.src, e.dst)⟩ := by
  rfl

/-- Adjacency characterization for `deleteEdgeDigraph G e`. -/
@[simp, grind =]
theorem deleteEdgeDigraph_adj (G : FeedForwardDAG V) (e : Edge G) (u w : V) :
    (deleteEdgeDigraph G e).Adj u w ↔ G.graph.Adj u w ∧ (u, w) ≠ (e.src, e.dst) := by
  rfl

/-- `deleteEdgeDigraph G e` is a spanning subdigraph of `G.graph`. -/
theorem deleteEdgeDigraph_le (G : FeedForwardDAG V) (e : Edge G) :
    deleteEdgeDigraph G e ≤ G.graph :=
  fun _ _ h ↦ h.1

/-- Deleting an edge preserves directed acyclicity. -/
theorem deleteEdgeDigraph_isAcyclic (G : FeedForwardDAG V) (e : Edge G) :
    (deleteEdgeDigraph G e).IsAcyclic :=
  G.acyclic.anti (deleteEdgeDigraph_le G e)

/-- Extending a vector on `{e' : Edge G // e' ≠ e}` by `0` at the deleted edge `e`. -/
def extendZeroEdge [DecidableEq V] (G : FeedForwardDAG V) (e : Edge G)
    (y : {e' : Edge G // e' ≠ e} → ℝ) : Edge G → ℝ :=
  fun e' ↦ if h : e' = e then 0 else y ⟨e', h⟩

/-- Definitional unfolding of `extendZeroEdge`. -/
theorem extendZeroEdge_def [DecidableEq V] (G : FeedForwardDAG V) (e : Edge G)
    (y : {e' : Edge G // e' ≠ e} → ℝ) :
    extendZeroEdge G e y = fun e' ↦ if h : e' = e then 0 else y ⟨e', h⟩ := by
  rfl

/-- `extendZeroEdge G e y` vanishes at the deleted edge `e`. -/
@[simp]
theorem extendZeroEdge_self [DecidableEq V] (G : FeedForwardDAG V) (e : Edge G)
    (y : {e' : Edge G // e' ≠ e} → ℝ) :
    extendZeroEdge G e y e = 0 := by
  simp [extendZeroEdge_def]

/-- `extendZeroEdge G e y` agrees with `y` on every remaining edge `e' ≠ e`. -/
@[simp]
theorem extendZeroEdge_of_ne [DecidableEq V] (G : FeedForwardDAG V) (e : Edge G)
    (y : {e' : Edge G // e' ≠ e} → ℝ) {e' : Edge G} (hne : e' ≠ e) :
    extendZeroEdge G e y e' = y ⟨e', hne⟩ := by
  simp [extendZeroEdge_def, hne]

private lemma mulVec_deleteCol_reducedIncidenceMatrix [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (e : Edge G) (y : {e' : Edge G // e' ≠ e} → ℝ) :
    Matrix.deleteCol (reducedIncidenceMatrix G) e *ᵥ y =
      reducedIncidenceMatrix G *ᵥ extendZeroEdge G e y := by
  ext v
  calc
    (Matrix.deleteCol (reducedIncidenceMatrix G) e *ᵥ y) v
        = ∑ e' : {e' : Edge G // e' ≠ e}, reducedIncidenceMatrix G v e'.1 * y e' := by
            simp [Matrix.mulVec, dotProduct]
    _ = ∑ e' : {e' : Edge G // e' ≠ e},
          reducedIncidenceMatrix G v e'.1 * extendZeroEdge G e y e'.1 := by
          refine Finset.sum_congr rfl fun e' _ ↦ ?_
          rw [extendZeroEdge_of_ne G e y e'.2]
    _ = ∑ e' ∈ Finset.univ.erase e,
          reducedIncidenceMatrix G v e' * extendZeroEdge G e y e' :=
          (Finset.sum_subtype (Finset.univ.erase e) (p := (· ≠ e)) (fun _ ↦ by simp)
            (fun e' ↦ reducedIncidenceMatrix G v e' * extendZeroEdge G e y e')).symm
    _ = ∑ e' : Edge G, reducedIncidenceMatrix G v e' * extendZeroEdge G e y e' := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), extendZeroEdge_self, mul_zero,
            zero_add]
    _ = (reducedIncidenceMatrix G *ᵥ extendZeroEdge G e y) v := rfl

/-- The invariant set after deleting edge `e`, realized as the coaxial quadric intersection of
`Matrix.deleteCol (reducedIncidenceMatrix G) e`. -/
noncomputable def deletedInvariantSet [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    (e : Edge G) (c : Hidden G → ℝ) : Set ({e' : Edge G // e' ≠ e} → ℝ) :=
  Matrix.coaxialQuadricSet (Matrix.deleteCol (reducedIncidenceMatrix G) e) c

/-- Definitional unfolding of `deletedInvariantSet`. -/
theorem deletedInvariantSet_def [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    (e : Edge G) (c : Hidden G → ℝ) :
    deletedInvariantSet G e c =
      Matrix.coaxialQuadricSet (Matrix.deleteCol (reducedIncidenceMatrix G) e) c := by
  rfl

/-- Membership characterization for `deletedInvariantSet G e c`. -/
@[simp, grind =]
theorem mem_deletedInvariantSet_iff [Fintype V] [DecidableEq V] {G : FeedForwardDAG V}
    {e : Edge G} {c : Hidden G → ℝ} {θ : {e' : Edge G // e' ≠ e} → ℝ} :
    θ ∈ deletedInvariantSet G e c ↔
      Matrix.deleteCol (reducedIncidenceMatrix G) e *ᵥ (fun j ↦ θ j ^ 2) = c :=
  Matrix.mem_coaxialQuadricSet_iff

/-- Membership in `deletedInvariantSet G e c` is equivalent to membership of the zero-extension
`extendZeroEdge G e θ` in `invariantSet G c`. -/
theorem mem_deletedInvariantSet_iff_mem_invariantSet [Fintype V] [DecidableEq V]
    {G : FeedForwardDAG V} {e : Edge G} {c : Hidden G → ℝ} {θ : {e' : Edge G // e' ≠ e} → ℝ} :
    θ ∈ deletedInvariantSet G e c ↔ extendZeroEdge G e θ ∈ invariantSet G c := by
  have hsq : extendZeroEdge G e (fun j ↦ θ j ^ 2) = fun e' ↦ extendZeroEdge G e θ e' ^ 2 := by
    ext e'
    by_cases h : e' = e
    · simp [h]
    · simp [h]
  rw [mem_deletedInvariantSet_iff, mulVec_deleteCol_reducedIncidenceMatrix, hsq,
    mem_invariantSet_iff]

/-- Coordinate-balance characterization of `deletedInvariantSet G e c` via incoming minus
outgoing squared edge sums over `E \ {e}`. -/
theorem mem_deletedInvariantSet_iff_forall_sum [Fintype V] [DecidableEq V]
    {G : FeedForwardDAG V} {e : Edge G} {c : Hidden G → ℝ} {θ : {e' : Edge G // e' ≠ e} → ℝ} :
    θ ∈ deletedInvariantSet G e c ↔
      ∀ v : Hidden G,
        (∑ e' ∈ Finset.univ.filter (fun e' : {j : Edge G // j ≠ e} ↦ e'.1.dst = v.val),
            θ e' ^ 2) -
          (∑ e' ∈ Finset.univ.filter (fun e' : {j : Edge G // j ≠ e} ↦ e'.1.src = v.val),
            θ e' ^ 2) = c v := by
  rw [mem_deletedInvariantSet_iff, funext_iff]
  refine forall_congr' fun v ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.deleteCol_apply, reducedIncidenceMatrix_apply,
    sub_mul, one_mul, zero_mul, ite_mul, Finset.sum_sub_distrib, Finset.sum_filter, eq_comm]

/-- Non-emptiness of `deletedInvariantSet G e c` is equivalent to the existence of a point in
`invariantSet G c` vanishing on edge `e`. -/
theorem nonempty_deletedInvariantSet_iff_exists_zero [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (e : Edge G) (c : Hidden G → ℝ) :
    (deletedInvariantSet G e c).Nonempty ↔ ∃ θ ∈ invariantSet G c, θ e = 0 := by
  rw [deletedInvariantSet_def, invariantSet_def]
  exact Matrix.nonempty_coaxialQuadricSet_deleteCol_iff

/-- Connectedness of `invariantSet G c` is equivalent to `c` lying in the column cone of every
single-column deletion of `reducedIncidenceMatrix G`. -/
theorem isConnected_invariantSet_iff_forall_mem_columnCone_deleteCol [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ) :
    IsConnected (invariantSet G c) ↔
      ∀ e : Edge G, c ∈ Matrix.columnCone (Matrix.deleteCol (reducedIncidenceMatrix G) e) := by
  rw [invariantSet_def, Matrix.isConnected_coaxialQuadricSet_iff,
    columnCone_reducedIncidenceMatrix_eq_univ]
  simp

/-- Connectedness of `invariantSet G c` is equivalent to non-emptiness of
`deletedInvariantSet G e c` for every edge `e : Edge G`. -/
theorem isConnected_invariantSet_iff_forall_nonempty_deleted [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ) :
    IsConnected (invariantSet G c) ↔
      ∀ e : Edge G, (deletedInvariantSet G e c).Nonempty := by
  rw [isConnected_invariantSet_iff_forall_mem_columnCone_deleteCol]
  refine forall_congr' fun e ↦ ?_
  rw [deletedInvariantSet_def, Matrix.nonempty_coaxialQuadricSet_iff]

/-- Every connected invariant set `invariantSet G c` is path-connected. -/
theorem isPathConnected_invariantSet_iff_isConnected [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ) :
    IsPathConnected (invariantSet G c) ↔ IsConnected (invariantSet G c) := by
  rw [invariantSet_def]
  exact Matrix.isPathConnected_coaxialQuadricSet_iff_isConnected

end EdgeDeletionAndConnectedness

section NonBottleneckDeletion

universe u
variable {V : Type u}

/-- Deleting an edge `e` whose source is not an out-bottleneck and whose target is not an
in-bottleneck produces a valid `FeedForwardDAG V`. -/
def deleteEdgeDAG [Fintype V] (G : FeedForwardDAG V) (e : Edge G)
    (hsrc : ∀ h1 h2, (⟨e.src, h1, h2⟩ : Hidden G) ∉ outBottlenecks G)
    (hdst : ∀ h1 h2, (⟨e.dst, h1, h2⟩ : Hidden G) ∉ inBottlenecks G) :
    FeedForwardDAG V where
  graph := deleteEdgeDigraph G e
  inputs := G.inputs
  outputs := G.outputs
  acyclic := deleteEdgeDigraph_isAcyclic G e
  disjoint_inputs_outputs := G.disjoint_inputs_outputs
  isSource_of_mem_inputs := fun _ hv ↦
    (G.isSource_of_mem_inputs _ hv).anti (deleteEdgeDigraph_le G e)
  isSink_of_mem_outputs := fun _ hv ↦
    (G.isSink_of_mem_outputs _ hv).anti (deleteEdgeDigraph_le G e)
  exists_in_of_mem_hidden := by
    intro v hvi hvo
    by_cases hve : v = e.dst
    · by_contra hnone
      push Not at hnone
      have hinSet : G.graph.inNeighborSet v = {e.src} := by
        ext u
        rw [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff]
        constructor
        · intro huv
          by_contra hne
          exact hnone u ⟨huv, fun heq ↦ hne (congrArg Prod.fst heq)⟩
        · rintro rfl
          exact hve ▸ e.adj
      have hdeg : G.graph.inDegree v = 1 := by
        rw [Digraph.inDegree_def, hinSet, Set.ncard_singleton]
      exact hdst (hve ▸ hvi) (hve ▸ hvo) (mem_inBottlenecks_iff.mpr (hve ▸ hdeg))
    · obtain ⟨u, huv⟩ := G.exists_in_of_mem_hidden v hvi hvo
      exact ⟨u, huv, fun heq ↦ hve (congrArg Prod.snd heq)⟩
  exists_out_of_mem_hidden := by
    intro v hvi hvo
    by_cases hve : v = e.src
    · by_contra hnone
      push Not at hnone
      have houtSet : G.graph.outNeighborSet v = {e.dst} := by
        ext w
        rw [Digraph.mem_outNeighborSet_iff, Set.mem_singleton_iff]
        constructor
        · intro hvw
          by_contra hne
          exact hnone w ⟨hvw, fun heq ↦ hne (congrArg Prod.snd heq)⟩
        · rintro rfl
          exact hve ▸ e.adj
      have hdeg : G.graph.outDegree v = 1 := by
        rw [Digraph.outDegree_def, houtSet, Set.ncard_singleton]
      exact hsrc (hve ▸ hvi) (hve ▸ hvo) (mem_outBottlenecks_iff.mpr (hve ▸ hdeg))
    · obtain ⟨w, hvw⟩ := G.exists_out_of_mem_hidden v hvi hvo
      exact ⟨w, hvw, fun heq ↦ hve (congrArg Prod.fst heq)⟩

/-- Underlying digraph of `deleteEdgeDAG G e hsrc hdst`. -/
@[simp]
theorem deleteEdgeDAG_graph [Fintype V] (G : FeedForwardDAG V) (e : Edge G)
    (hsrc : ∀ h1 h2, (⟨e.src, h1, h2⟩ : Hidden G) ∉ outBottlenecks G)
    (hdst : ∀ h1 h2, (⟨e.dst, h1, h2⟩ : Hidden G) ∉ inBottlenecks G) :
    (deleteEdgeDAG G e hsrc hdst).graph = deleteEdgeDigraph G e := by
  rfl

/-- Input neuron set of `deleteEdgeDAG G e hsrc hdst`. -/
@[simp]
theorem deleteEdgeDAG_inputs [Fintype V] (G : FeedForwardDAG V) (e : Edge G)
    (hsrc : ∀ h1 h2, (⟨e.src, h1, h2⟩ : Hidden G) ∉ outBottlenecks G)
    (hdst : ∀ h1 h2, (⟨e.dst, h1, h2⟩ : Hidden G) ∉ inBottlenecks G) :
    (deleteEdgeDAG G e hsrc hdst).inputs = G.inputs := by
  rfl

/-- Output neuron set of `deleteEdgeDAG G e hsrc hdst`. -/
@[simp]
theorem deleteEdgeDAG_outputs [Fintype V] (G : FeedForwardDAG V) (e : Edge G)
    (hsrc : ∀ h1 h2, (⟨e.src, h1, h2⟩ : Hidden G) ∉ outBottlenecks G)
    (hdst : ∀ h1 h2, (⟨e.dst, h1, h2⟩ : Hidden G) ∉ inBottlenecks G) :
    (deleteEdgeDAG G e hsrc hdst).outputs = G.outputs := by
  rfl

/-- Canonical bijection between hidden neurons of `deleteEdgeDAG G e hsrc hdst` and `Hidden G`.
-/
def deleteEdgeHiddenEquiv [Fintype V] (G : FeedForwardDAG V) (e : Edge G)
    (hsrc : ∀ h1 h2, (⟨e.src, h1, h2⟩ : Hidden G) ∉ outBottlenecks G)
    (hdst : ∀ h1 h2, (⟨e.dst, h1, h2⟩ : Hidden G) ∉ inBottlenecks G) :
    Hidden (deleteEdgeDAG G e hsrc hdst) ≃ Hidden G where
  toFun v := ⟨v.val, v.notMem_inputs, v.notMem_outputs⟩
  invFun v := ⟨v.val, v.notMem_inputs, v.notMem_outputs⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `deleteEdgeHiddenEquiv` preserves the underlying vertex in `V`. -/
@[simp]
theorem deleteEdgeHiddenEquiv_apply_val [Fintype V] (G : FeedForwardDAG V) (e : Edge G)
    (hsrc : ∀ h1 h2, (⟨e.src, h1, h2⟩ : Hidden G) ∉ outBottlenecks G)
    (hdst : ∀ h1 h2, (⟨e.dst, h1, h2⟩ : Hidden G) ∉ inBottlenecks G)
    (v : Hidden (deleteEdgeDAG G e hsrc hdst)) :
    (deleteEdgeHiddenEquiv G e hsrc hdst v).val = v.val := by
  rfl

/-- `(deleteEdgeHiddenEquiv G e hsrc hdst).symm` preserves the underlying vertex in `V`. -/
@[simp]
theorem deleteEdgeHiddenEquiv_symm_apply_val [Fintype V] (G : FeedForwardDAG V) (e : Edge G)
    (hsrc : ∀ h1 h2, (⟨e.src, h1, h2⟩ : Hidden G) ∉ outBottlenecks G)
    (hdst : ∀ h1 h2, (⟨e.dst, h1, h2⟩ : Hidden G) ∉ inBottlenecks G)
    (v : Hidden G) :
    ((deleteEdgeHiddenEquiv G e hsrc hdst).symm v).val = v.val := by
  rfl

/-- Canonical bijection between edges of `deleteEdgeDAG G e hsrc hdst` and
`{e' : Edge G // e' ≠ e}`. -/
def deleteEdgeEdgeEquiv [Fintype V] (G : FeedForwardDAG V) (e : Edge G)
    (hsrc : ∀ h1 h2, (⟨e.src, h1, h2⟩ : Hidden G) ∉ outBottlenecks G)
    (hdst : ∀ h1 h2, (⟨e.dst, h1, h2⟩ : Hidden G) ∉ inBottlenecks G) :
    Edge (deleteEdgeDAG G e hsrc hdst) ≃ {e' : Edge G // e' ≠ e} where
  toFun e' := ⟨⟨e'.src, e'.dst, e'.adj.1⟩, fun heq ↦
    e'.adj.2 (Prod.ext (congrArg Edge.src heq) (congrArg Edge.dst heq))⟩
  invFun e' := ⟨e'.1.src, e'.1.dst, ⟨e'.1.adj, fun heq ↦
    e'.2 (Edge.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq))⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `deleteEdgeEdgeEquiv` preserves the edge source vertex. -/
@[simp]
theorem deleteEdgeEdgeEquiv_apply_src [Fintype V] (G : FeedForwardDAG V) (e : Edge G)
    (hsrc : ∀ h1 h2, (⟨e.src, h1, h2⟩ : Hidden G) ∉ outBottlenecks G)
    (hdst : ∀ h1 h2, (⟨e.dst, h1, h2⟩ : Hidden G) ∉ inBottlenecks G)
    (e' : Edge (deleteEdgeDAG G e hsrc hdst)) :
    (deleteEdgeEdgeEquiv G e hsrc hdst e').1.src = e'.src := by
  rfl

/-- `deleteEdgeEdgeEquiv` preserves the edge destination vertex. -/
@[simp]
theorem deleteEdgeEdgeEquiv_apply_dst [Fintype V] (G : FeedForwardDAG V) (e : Edge G)
    (hsrc : ∀ h1 h2, (⟨e.src, h1, h2⟩ : Hidden G) ∉ outBottlenecks G)
    (hdst : ∀ h1 h2, (⟨e.dst, h1, h2⟩ : Hidden G) ∉ inBottlenecks G)
    (e' : Edge (deleteEdgeDAG G e hsrc hdst)) :
    (deleteEdgeEdgeEquiv G e hsrc hdst e').1.dst = e'.dst := by
  rfl

/-- `(deleteEdgeEdgeEquiv G e hsrc hdst).symm` preserves the edge source vertex. -/
@[simp]
theorem deleteEdgeEdgeEquiv_symm_apply_src [Fintype V] (G : FeedForwardDAG V) (e : Edge G)
    (hsrc : ∀ h1 h2, (⟨e.src, h1, h2⟩ : Hidden G) ∉ outBottlenecks G)
    (hdst : ∀ h1 h2, (⟨e.dst, h1, h2⟩ : Hidden G) ∉ inBottlenecks G)
    (e' : {e' : Edge G // e' ≠ e}) :
    ((deleteEdgeEdgeEquiv G e hsrc hdst).symm e').src = e'.1.src := by
  rfl

/-- `(deleteEdgeEdgeEquiv G e hsrc hdst).symm` preserves the edge destination vertex. -/
@[simp]
theorem deleteEdgeEdgeEquiv_symm_apply_dst [Fintype V] (G : FeedForwardDAG V) (e : Edge G)
    (hsrc : ∀ h1 h2, (⟨e.src, h1, h2⟩ : Hidden G) ∉ outBottlenecks G)
    (hdst : ∀ h1 h2, (⟨e.dst, h1, h2⟩ : Hidden G) ∉ inBottlenecks G)
    (e' : {e' : Edge G // e' ≠ e}) :
    ((deleteEdgeEdgeEquiv G e hsrc hdst).symm e').dst = e'.1.dst := by
  rfl

/-- Under `deleteEdgeHiddenEquiv` and `deleteEdgeEdgeEquiv`, the reduced incidence matrix of
`deleteEdgeDAG G e hsrc hdst` coincides with `Matrix.deleteCol (reducedIncidenceMatrix G) e`. -/
theorem reducedIncidenceMatrix_deleteEdgeDAG_apply [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (e : Edge G)
    (hsrc : ∀ h1 h2, (⟨e.src, h1, h2⟩ : Hidden G) ∉ outBottlenecks G)
    (hdst : ∀ h1 h2, (⟨e.dst, h1, h2⟩ : Hidden G) ∉ inBottlenecks G)
    (v' : Hidden (deleteEdgeDAG G e hsrc hdst)) (e' : Edge (deleteEdgeDAG G e hsrc hdst)) :
    reducedIncidenceMatrix (deleteEdgeDAG G e hsrc hdst) v' e' =
      Matrix.deleteCol (reducedIncidenceMatrix G) e
        (deleteEdgeHiddenEquiv G e hsrc hdst v')
        (deleteEdgeEdgeEquiv G e hsrc hdst e') := by
  simp [reducedIncidenceMatrix_apply, Matrix.deleteCol_apply]

/-- Deleting an edge whose source is not an out-bottleneck and whose target is not an
in-bottleneck keeps every balance vector `c` in `Matrix.columnCone (Matrix.deleteCol _ e)`. -/
theorem mem_columnCone_deleteCol_of_not_bottleneck [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (e : Edge G)
    (hsrc : ∀ h1 h2, (⟨e.src, h1, h2⟩ : Hidden G) ∉ outBottlenecks G)
    (hdst : ∀ h1 h2, (⟨e.dst, h1, h2⟩ : Hidden G) ∉ inBottlenecks G)
    (c : Hidden G → ℝ) :
    c ∈ Matrix.columnCone (Matrix.deleteCol (reducedIncidenceMatrix G) e) := by
  let G' := deleteEdgeDAG G e hsrc hdst
  let c' : Hidden G' → ℝ := fun v' ↦ c (deleteEdgeHiddenEquiv G e hsrc hdst v')
  obtain ⟨x', hx'_nonneg, hx'_mul⟩ := exists_nonneg_mulVec_eq G' c'
  let eqE := deleteEdgeEdgeEquiv G e hsrc hdst
  let eqV := deleteEdgeHiddenEquiv G e hsrc hdst
  refine Matrix.mem_columnCone_iff.mpr
    ⟨fun j ↦ x' (eqE.symm j), fun j ↦ hx'_nonneg (eqE.symm j), ?_⟩
  ext v
  let v' := eqV.symm v
  have hmul : (Matrix.deleteCol (reducedIncidenceMatrix G) e *ᵥ fun j ↦ x' (eqE.symm j)) v =
      (reducedIncidenceMatrix G' *ᵥ x') v' := by
    simp only [Matrix.mulVec, dotProduct]
    calc
      ∑ j : {e' : Edge G // e' ≠ e},
          Matrix.deleteCol (reducedIncidenceMatrix G) e v j * x' (eqE.symm j)
          = ∑ j : {e' : Edge G // e' ≠ e},
              reducedIncidenceMatrix G' v' (eqE.symm j) * x' (eqE.symm j) := by
            refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * x' (eqE.symm j)) ?_
            have hentry := reducedIncidenceMatrix_deleteEdgeDAG_apply G e hsrc hdst v' (eqE.symm j)
            rw [eqV.apply_symm_apply, eqE.apply_symm_apply] at hentry
            exact hentry.symm
      _ = ∑ e' : Edge G', reducedIncidenceMatrix G' v' e' * x' e' :=
            Equiv.sum_comp eqE.symm (fun e' ↦ reducedIncidenceMatrix G' v' e' * x' e')
  rw [hmul, hx'_mul]
  exact congrArg c (eqV.apply_symm_apply v)

/-- Non-emptiness of `deletedInvariantSet G e c` whenever `e` connects neither an out-bottleneck
source nor an in-bottleneck target. -/
theorem nonempty_deletedInvariantSet_of_not_bottleneck [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (e : Edge G)
    (hsrc : ∀ h1 h2, (⟨e.src, h1, h2⟩ : Hidden G) ∉ outBottlenecks G)
    (hdst : ∀ h1 h2, (⟨e.dst, h1, h2⟩ : Hidden G) ∉ inBottlenecks G)
    (c : Hidden G → ℝ) :
    (deletedInvariantSet G e c).Nonempty := by
  rw [deletedInvariantSet_def, Matrix.nonempty_coaxialQuadricSet_iff]
  exact mem_columnCone_deleteCol_of_not_bottleneck G e hsrc hdst c

end NonBottleneckDeletion

end Papers.arxiv_2602_00693
