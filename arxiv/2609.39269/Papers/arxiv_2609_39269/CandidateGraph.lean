module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Helber, Oliver Bachtler, Tom
   Wüllner, "Optimal Refinement in Dynamic Discretisation Discovery for Continuous-Time Service
   Network Design", arXiv:2609.39269, https://arxiv.org/abs/2609.39269. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39269.TimeExpandedGraph
public import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Int.LeastGreatest

/-!
# Candidate Graph, Marking Rule, and Preprocessing for $D_\mathcal{W}$

This module formalizes Section 4.4 of the paper (`sections/refinement.tex`):

- The candidate graph $D_\mathcal{W}^\uparrow$ (`CandReachable`, `candVertices`, `candGraph`,
  `candStarts`, `candBoundaries`) and explicit layer-by-layer Algorithm 1
  (`constructCandidateGraph`), proving exact equivalence, containment $D_\mathcal{W} \subseteq
  D_\mathcal{W}^\uparrow$, acyclicity, start/boundary characterisations, and tight work bounds
  (`candgraph-contains-exgraph`).
- Arc characterisation in $D_\mathcal{W}^\uparrow$ (`arcs-in-exgraph`:
  `teGraph_adj_iff_exists_candWalk`).
- Capacity $\mathrm{cap}(w)$ (`candCap`) and requirement $\mathrm{req}(w)$ (`candReq`) in `ℕ∞`,
  exact achievement theorems, and the marking rule (`marking-rule`:
  `teGraph_adj_iff_marking_rule`).
- Dynamic programming recurrences (`cap-req-recurrences`: `candCap_of_mem_candStarts`,
  `candCap_of_not_mem_candStarts`, `candReq_of_mem_candBoundaries`,
  `candReq_of_not_mem_candBoundaries`), Algorithm 2 (`constructTimeExpandedGraph`), exactness
  with $D_\mathcal{W}$, and linear work bounds.
- Preprocessing bounds $t_{\max}(u)$ (`tMax`) and $t_{\min}(u)$ (`tMin`), pruning soundness, and
  strongly connected component condensation `S.dispatchGraph.condensation`.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2609_39269

open TauCeti

universe u v

variable {V : Type u} {K : Type v} [Fintype V] [Fintype K] [Nonempty K] {I : SNDInstance V K}

/-! ### Private Walk Helpers -/

private def walkCast {α : Type*} {D : Digraph α} {a b a' b' : α}
    (ha : a = a') (hb : b = b') (P : ArrowWalk D.AdjHom a b) : ArrowWalk D.AdjHom a' b' :=
  ha ▸ hb ▸ P

private lemma walkVertex_of_walk_eq {α : Type*} {D : Digraph α} {a b : α}
    {p q : ArrowWalk D.AdjHom a b} (h : p = q) (i : ℕ) (hi : i ≤ p.length) :
    walkVertex p i hi = walkVertex q i (h ▸ hi) := by subst h; rfl

private lemma cons_comp_eq {α : Type*} {D : Digraph α} {a b c d : α}
    (p₁ : ArrowWalk D.AdjHom a b) (e : D.AdjHom b c) (p₂ : ArrowWalk D.AdjHom c d) :
    (p₁.cons e).comp p₂ = p₁.comp (((ArrowWalk.nil b).cons e).comp p₂) :=
  arrowWalk_comp_assoc p₁ ((ArrowWalk.nil b).cons e) p₂

private lemma walkVertex_cons_of_le {α : Type*} {D : Digraph α} {u t x : α}
    (W : ArrowWalk D.AdjHom u t) (e : D.AdjHom t x) {i : ℕ}
    (hi : i ≤ W.length) (hi' : i ≤ (W.cons e).length) :
    walkVertex (W.cons e) i hi' = walkVertex W i hi := by
  rw [walkVertex_def, walkSplit_cons_of_le W e hi hi', walkVertex_def]

private lemma walkVertex_comp_left {α : Type*} {D : Digraph α} {a b c : α}
    (p : ArrowWalk D.AdjHom a b) (q : ArrowWalk D.AdjHom b c) {i : ℕ}
    (hi : i ≤ p.length) (hi' : i ≤ (p.comp q).length) :
    walkVertex (p.comp q) i hi' = walkVertex p i hi := by
  set sp := walkSplit p i hi
  rw [walkVertex_def, walkSplit_unique (W := p.comp q) (i := i)
    ⟨sp.mid, sp.pref, sp.suff.comp q, sp.pref_length,
      by rw [← arrowWalk_comp_assoc, sp.comp_eq]⟩ hi', walkVertex_def]

private lemma walkVertex_comp_right {α : Type*} {D : Digraph α} {a b c : α}
    (p : ArrowWalk D.AdjHom a b) (q : ArrowWalk D.AdjHom b c) {j : ℕ}
    (hj : j ≤ q.length) (hj' : p.length + j ≤ (p.comp q).length) :
    walkVertex (p.comp q) (p.length + j) hj' = walkVertex q j hj := by
  set sq := walkSplit q j hj
  rw [walkVertex_def, walkSplit_unique (W := p.comp q) (i := p.length + j)
    ⟨sq.mid, p.comp sq.pref, sq.suff, by rw [arrowWalk_length_comp, sq.pref_length],
      by rw [arrowWalk_comp_assoc, sq.comp_eq]⟩ hj', walkVertex_def]

private lemma length_eq_zero_of_outNeighborSet_empty {α : Type*} {D : Digraph α} {a b : α}
    (P : ArrowWalk D.AdjHom a b) (hemp : D.outNeighborSet a = ∅) : P.length = 0 := by
  by_contra hne
  have hadj := walkVertex_adj P 0 (Nat.pos_of_ne_zero hne); rw [walkVertex_zero] at hadj
  have hm : walkVertex P 1 (Nat.pos_of_ne_zero hne) ∈ D.outNeighborSet a := by
    rw [Digraph.outNeighborSet_def]; exact hadj
  rw [hemp] at hm; exact hm

private def mapWalkOfLe {α : Type*} {D₁ D₂ : Digraph α} (hle : ∀ x y, D₁.Adj x y → D₂.Adj x y) :
    ∀ {a b : α}, ArrowWalk D₁.AdjHom a b → ArrowWalk D₂.AdjHom a b
  | _, _, @Quiver.Path.nil _ .(_) _ => ArrowWalk.nil _
  | _, _, @Quiver.Path.cons _ .(_) _ _ _ P e => (mapWalkOfLe hle P).cons ⟨hle _ _ e.down⟩

private lemma mapWalkOfLe_length {α : Type*} {D₁ D₂ : Digraph α}
    (hle : ∀ x y, D₁.Adj x y → D₂.Adj x y) {a b : α} (P : ArrowWalk D₁.AdjHom a b) :
    (mapWalkOfLe hle P).length = P.length := by
  let : Quiver α := ⟨D₁.AdjHom⟩
  induction P with
  | nil => simp [mapWalkOfLe]
  | cons Q e ih =>
    change (mapWalkOfLe hle (ArrowWalk.cons Q e)).length = ArrowWalk.length (Q := D₁.AdjHom) Q + 1
    simp only [mapWalkOfLe]; change (mapWalkOfLe hle Q).length + 1 = _; rw [ih]

private lemma mapWalkOfLe_comp {α : Type*} {D₁ D₂ : Digraph α}
    (hle : ∀ x y, D₁.Adj x y → D₂.Adj x y) {a b c : α}
    (P : ArrowWalk D₁.AdjHom a b) (Q : ArrowWalk D₁.AdjHom b c) :
    mapWalkOfLe hle (P.comp Q) = (mapWalkOfLe hle P).comp (mapWalkOfLe hle Q) := by
  let : Quiver α := ⟨D₁.AdjHom⟩
  induction Q with
  | nil => simp [mapWalkOfLe]
  | cons Q e ih =>
    change mapWalkOfLe hle ((P.comp Q).cons e) =
      (mapWalkOfLe hle P).comp (mapWalkOfLe hle (ArrowWalk.cons Q e))
    simp only [mapWalkOfLe, ih]; rfl

private lemma mapWalkOfLe_walkVertex {α : Type*} {D₁ D₂ : Digraph α}
    (hle : ∀ x y, D₁.Adj x y → D₂.Adj x y) {a b : α} (P : ArrowWalk D₁.AdjHom a b)
    (i : ℕ) (hi : i ≤ (mapWalkOfLe hle P).length) :
    walkVertex (mapWalkOfLe hle P) i hi =
      walkVertex P i (by simpa [mapWalkOfLe_length] using hi) := by
  set s := walkSplit P i (by simpa [mapWalkOfLe_length] using hi)
  rw [walkVertex_def, walkSplit_unique (W := mapWalkOfLe hle P) (i := i)
    ⟨s.mid, mapWalkOfLe hle s.pref, mapWalkOfLe hle s.suff,
      by rw [mapWalkOfLe_length, s.pref_length],
      by rw [← mapWalkOfLe_comp, s.comp_eq]⟩ hi, walkVertex_def]

private lemma exists_walk_of_reflTransGen {α : Type*} {D : Digraph α} {a b : α}
    (h : Relation.ReflTransGen D.Adj a b) : Nonempty (ArrowWalk D.AdjHom a b) := by
  induction h with
  | refl => exact ⟨ArrowWalk.nil a⟩
  | tail _ hadj ih => exact ih.elim fun p => ⟨p.cons ⟨hadj⟩⟩

private lemma exists_pos_walk_of_transGen {α : Type*} {D : Digraph α} {a b : α}
    (h : Relation.TransGen D.Adj a b) : ∃ p : ArrowWalk D.AdjHom a b, 0 < p.length := by
  induction h with
  | single hadj => exact ⟨(ArrowWalk.nil a).cons ⟨hadj⟩, Nat.succ_pos 0⟩
  | tail _ hadj ih => exact ih.elim fun p _ => ⟨p.cons ⟨hadj⟩, Nat.succ_pos _⟩

private lemma transGen_of_pos_walk {α : Type*} {D : Digraph α} {a b : α}
    (p : ArrowWalk D.AdjHom a b) (hp : 0 < p.length) : Relation.TransGen D.Adj a b := by
  let : Quiver α := ⟨D.AdjHom⟩
  induction p with
  | nil => simp at hp
  | cons q e ih =>
    cases q with
    | nil => exact Relation.TransGen.single e.down
    | cons _ _ => exact (ih (Nat.succ_pos _)).tail e.down

private lemma exists_split_of_mem_vertices {α : Type*} {D : Digraph α} {a b x : α}
    (W : ArrowWalk D.AdjHom a b) (hx : x ∈ W.vertices) :
    ∃ (W₁ : ArrowWalk D.AdjHom a x) (W₂ : ArrowWalk D.AdjHom x b), W = W₁.comp W₂ := by
  let : Quiver α := ⟨D.AdjHom⟩
  induction W with
  | nil =>
    change x ∈ (ArrowWalk.nil (Q := D.AdjHom) a).vertices at hx
    simp only [ArrowWalk.vertices_nil, List.mem_singleton] at hx
    subst hx; exact ⟨ArrowWalk.nil x, ArrowWalk.nil x, rfl⟩
  | cons q e ih =>
    change x ∈ (ArrowWalk.cons q e).vertices at hx
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · obtain ⟨W₁, W₂, hq⟩ := ih hx
      exact ⟨W₁, W₂.cons e, by change ArrowWalk.cons q e = (W₁.comp W₂).cons e; rw [hq]⟩
    · exact ⟨ArrowWalk.cons q e, ArrowWalk.nil _, rfl⟩

private def walkPow {α : Type*} {D : Digraph α} {a : α} (cy : ArrowWalk D.AdjHom a a) :
    ℕ → ArrowWalk D.AdjHom a a
  | 0 => ArrowWalk.nil a
  | n + 1 => (walkPow cy n).comp cy

private lemma walkDuration_pos_of_length_pos {S : SNDSolution I} {u v : V × K}
    (W : ArrowWalk S.dispatchGraph.AdjHom u v) (hpos : 0 < W.length) : 0 < I.walkDuration W := by
  cases W with
  | nil => simp at hpos
  | cons _ e =>
    rw [SNDInstance.walkDuration_cons]
    have := I.travelTime_pos _ _ (S.dispatchGraph_adj_network e.down); omega

private lemma walkDuration_walkPow {S : SNDSolution I} {u : V × K}
    (cy : ArrowWalk S.dispatchGraph.AdjHom u u) (n : ℕ) :
    I.walkDuration (walkPow cy n) = n * I.walkDuration cy := by
  induction n with
  | zero => simp [walkPow]
  | succ n ih => rw [walkPow, I.walkDuration_comp, ih, Nat.succ_mul]

/-! ### 1. Candidate Graph $D_\mathcal{W}^\uparrow$ and Algorithm 1 -/

/-- Inductive reachability predicate defining $V(D_\mathcal{W}^\uparrow)$: starts from base
copies $(u, \underline{t}(u))$ for $u \in V(D_S)$ and expands any reached node with nonpositive
lateness along outgoing arcs whose target has strictly positive slack consumption. -/
inductive CandReachable (S : SNDSolution I) : (V × K) × ℕ → Prop
  | base (u : V × K) (hu : u ∈ S.dispatchVertices) : CandReachable S (u, I.edt u.2 u.1)
  | step {w : (V × K) × ℕ} {u' : V × K} (hw : CandReachable S w) (hlat : I.lateness w ≤ 0)
      (hadj : S.dispatchGraph.Adj w.1 u')
      (hslack : 0 < I.slackConsumption (u', w.2 + I.travelTime w.1.1 u'.1)) :
      CandReachable S (u', w.2 + I.travelTime w.1.1 u'.1)

/-- Vertex set $V(D_\mathcal{W}^\uparrow)$ of the candidate graph. -/
def candVertices (S : SNDSolution I) : Set ((V × K) × ℕ) := {w | CandReachable S w}

@[simp] lemma mem_candVertices_iff (S : SNDSolution I) (w : (V × K) × ℕ) :
    w ∈ candVertices S ↔ CandReachable S w := by rfl

/-- The candidate graph $D_\mathcal{W}^\uparrow$ on `(V × K) × ℕ`. -/
def candGraph (S : SNDSolution I) : Digraph ((V × K) × ℕ) where
  Adj w w' := w ∈ candVertices S ∧ I.lateness w ≤ 0 ∧ S.dispatchGraph.Adj w.1 w'.1 ∧
    w'.2 = w.2 + I.travelTime w.1.1 w'.1.1 ∧ 0 < I.slackConsumption w'

@[simp] lemma candGraph_adj_iff (S : SNDSolution I) (w w' : (V × K) × ℕ) :
    (candGraph S).Adj w w' ↔ w ∈ candVertices S ∧ I.lateness w ≤ 0 ∧
      S.dispatchGraph.Adj w.1 w'.1 ∧ w'.2 = w.2 + I.travelTime w.1.1 w'.1.1 ∧
      0 < I.slackConsumption w' := by rfl

/-- Initial timed nodes $\mathcal{S}' = \{w \in V(D_\mathcal{W}^\uparrow) : \Delta_S(w) = 0\}$. -/
def candStarts (S : SNDSolution I) : Set ((V × K) × ℕ) :=
  {w | w ∈ candVertices S ∧ I.slackConsumption w = 0}

@[simp] lemma mem_candStarts_iff (S : SNDSolution I) (w : (V × K) × ℕ) :
    w ∈ candStarts S ↔ w ∈ candVertices S ∧ I.slackConsumption w = 0 := by rfl

/-- Boundary timed nodes $\mathcal{B}' = \{w \in V(D_\mathcal{W}^\uparrow) : \Delta_L(w) > 0\}$. -/
def candBoundaries (S : SNDSolution I) : Set ((V × K) × ℕ) :=
  {w | w ∈ candVertices S ∧ 0 < I.lateness w}

@[simp] lemma mem_candBoundaries_iff (S : SNDSolution I) (w : (V × K) × ℕ) :
    w ∈ candBoundaries S ↔ w ∈ candVertices S ∧ 0 < I.lateness w := by rfl

lemma candStarts_subset_candVertices (S : SNDSolution I) : candStarts S ⊆ candVertices S :=
  fun _ hw => hw.1

lemma candBoundaries_subset_candVertices (S : SNDSolution I) :
    candBoundaries S ⊆ candVertices S := fun _ hw => hw.1

lemma base_mem_candStarts {S : SNDSolution I} {u : V × K} (hu : u ∈ S.dispatchVertices) :
    (u, I.edt u.2 u.1) ∈ candStarts S := ⟨CandReachable.base u hu, by simp⟩

lemma fst_mem_dispatchVertices_of_mem_candVertices {S : SNDSolution I} {w : (V × K) × ℕ}
    (hw : w ∈ candVertices S) : w.1 ∈ S.dispatchVertices := by
  cases hw with | base _ hu => exact hu | step _ _ ha _ => exact S.dispatchGraph_adj_mem_right ha

lemma slackConsumption_nonneg_of_mem_candVertices {S : SNDSolution I} {w : (V × K) × ℕ}
    (hw : w ∈ candVertices S) : 0 ≤ I.slackConsumption w := by
  cases hw with | base _ _ => simp | step _ _ _ hslack => exact le_of_lt hslack

lemma candGraph_adj_spec {S : SNDSolution I} {w w' : (V × K) × ℕ} (h : (candGraph S).Adj w w') :
    w ∈ candVertices S ∧ w' ∈ candVertices S ∧ I.lateness w ≤ 0 ∧
      S.dispatchGraph.Adj w.1 w'.1 ∧ w'.2 = w.2 + I.travelTime w.1.1 w'.1.1 ∧
      w.2 < w'.2 ∧ 0 < I.slackConsumption w' := by
  rcases (candGraph_adj_iff S w w').mp h with ⟨hw, hlat, hadj, htime, hslack⟩
  have hpos := I.travelTime_pos _ _ (S.dispatchGraph_adj_network hadj)
  have hw' : w' ∈ candVertices S := by
    have hstep := CandReachable.step hw hlat hadj (by rwa [← htime])
    have heq : (w'.1, w.2 + I.travelTime w.1.1 w'.1.1) = w' := Prod.ext rfl htime.symm
    rwa [heq] at hstep
  exact ⟨hw, hw', hlat, hadj, htime, by omega, hslack⟩

/-- Along any walk in `candGraph S`, the time component increases by at least the walk length. -/
theorem candGraph_walk_time_le {S : SNDSolution I} {w₀ w₁ : (V × K) × ℕ}
    (P : ArrowWalk (candGraph S).AdjHom w₀ w₁) : w₀.2 + P.length ≤ w₁.2 := by
  let : Quiver ((V × K) × ℕ) := ⟨(candGraph S).AdjHom⟩
  induction P with
  | nil => simp
  | cons Q e ih =>
    have := (candGraph_adj_spec e.down).2.2.2.2.2.1
    change w₀.2 + (ArrowWalk.length (Q := (candGraph S).AdjHom) Q + 1) ≤ _; omega

/-- The candidate graph $D_\mathcal{W}^\uparrow$ is acyclic because time strictly increases along
every arc. -/
theorem candGraph_isAcyclic (S : SNDSolution I) : (candGraph S).IsAcyclic := by
  rw [Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero]
  intro w P; have := candGraph_walk_time_le P; omega

lemma mem_candStarts_or_exists_inNeighbor {S : SNDSolution I} {w : (V × K) × ℕ}
    (hw : w ∈ candVertices S) : w ∈ candStarts S ∨ ∃ w₀, (candGraph S).Adj w₀ w := by
  cases hw with
  | base _ hu => exact Or.inl (base_mem_candStarts hu)
  | step hw₀ hlat hadj hslack =>
    exact Or.inr ⟨_, (candGraph_adj_iff S _ _).mpr ⟨hw₀, hlat, hadj, rfl, hslack⟩⟩

/-- Start characterisation in $D_\mathcal{W}^\uparrow$: a candidate node has no incoming arcs iff
it belongs to $\mathcal{S}'$. -/
theorem inNeighborSet_candGraph_eq_empty_iff {S : SNDSolution I} {w : (V × K) × ℕ}
    (hw : w ∈ candVertices S) : (candGraph S).inNeighborSet w = ∅ ↔ w ∈ candStarts S := by
  refine ⟨fun hemp => ?_, fun hs => ?_⟩
  · rcases mem_candStarts_or_exists_inNeighbor hw with hs | ⟨w₀, hadj⟩
    · exact hs
    · have hm : w₀ ∈ (candGraph S).inNeighborSet w := by rw [Digraph.inNeighborSet_def]; exact hadj
      rw [hemp] at hm; exact False.elim hm
  · ext w₀
    simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hadj; have := (candGraph_adj_spec hadj).2.2.2.2.2.2; have := hs.2; omega

/-- A candidate node lies in $\mathcal{S}'$ iff it is a base copy $(u, \underline{t}(u))$ with
$u \in V(D_S)$. -/
theorem mem_candStarts_iff_eq_base {S : SNDSolution I} (w : (V × K) × ℕ) :
    w ∈ candStarts S ↔ ∃ u ∈ S.dispatchVertices, w = (u, I.edt u.2 u.1) := by
  refine ⟨fun ⟨hw, hsc⟩ => ?_, fun ⟨_, hu, h⟩ => h ▸ base_mem_candStarts hu⟩
  rw [SNDInstance.slackConsumption_def] at hsc
  exact ⟨w.1, fst_mem_dispatchVertices_of_mem_candVertices hw, Prod.ext rfl (by omega)⟩

/-- Boundary nodes $\mathcal{B}'$ have no outgoing arcs in $D_\mathcal{W}^\uparrow$. -/
theorem outNeighborSet_candGraph_eq_empty_of_mem_candBoundaries {S : SNDSolution I}
    {w : (V × K) × ℕ} (hw : w ∈ candBoundaries S) : (candGraph S).outNeighborSet w = ∅ := by
  ext w'
  simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hadj; have := (candGraph_adj_spec hadj).2.2.1; have := hw.2; omega

lemma exists_walk_from_candStarts {S : SNDSolution I} {w : (V × K) × ℕ} (hw : w ∈ candVertices S) :
    ∃ (w₀ : (V × K) × ℕ) (_ : ArrowWalk (candGraph S).AdjHom w₀ w), w₀ ∈ candStarts S := by
  induction hw with
  | base u hu => exact ⟨(u, I.edt u.2 u.1), ArrowWalk.nil _, base_mem_candStarts hu⟩
  | step hw₀ hlat hadj hslack ih =>
    obtain ⟨w₀, P, hs⟩ := ih
    exact ⟨w₀, P.cons ⟨(candGraph_adj_iff S _ _).mpr ⟨hw₀, hlat, hadj, rfl, hslack⟩⟩, hs⟩

/-! ### Explicit Algorithm 1 (`constructCandidateGraph`) -/

/-- Explicit finite-set graph representation returned by Algorithms 1 and 2. -/
structure CandidateGraphState (V : Type u) (K : Type v) where
  /-- Constructed timed vertices. -/
  verts : Finset ((V × K) × ℕ)
  /-- Constructed timed directed arcs. -/
  arcs : Finset (((V × K) × ℕ) × ((V × K) × ℕ))

/-- Initial state of Algorithm 1: base copies $\{(u, \underline{t}(u)) : u \in V(D_S)\}$ and no
arcs. -/
noncomputable def candInitState (S : SNDSolution I) : CandidateGraphState V K := by
  classical
  exact { verts := (Finset.univ.filter (fun u : V × K => u ∈ S.dispatchVertices)).image
            (fun u => (u, I.edt u.2 u.1)), arcs := ∅ }

/-- One time-layer expansion step of Algorithm 1 at time `t`. -/
noncomputable def candExpandLayer (S : SNDSolution I) (st : CandidateGraphState V K) (t : ℕ) :
    CandidateGraphState V K := by
  classical
  let layer := st.verts.filter (fun w => w.2 = t ∧ I.lateness w ≤ 0)
  let newArcs : Finset (((V × K) × ℕ) × ((V × K) × ℕ)) :=
    layer.biUnion fun w =>
      (Finset.univ.filter (fun u' : V × K => S.dispatchGraph.Adj w.1 u' ∧
        0 < I.slackConsumption (u', w.2 + I.travelTime w.1.1 u'.1))).image
        (fun u' => (w, (u', w.2 + I.travelTime w.1.1 u'.1)))
  exact { verts := st.verts ∪ newArcs.image Prod.snd, arcs := st.arcs ∪ newArcs }

/-- Iterative execution of Algorithm 1 across time layers `0, 1, ..., k - 1`. -/
noncomputable def candRunSteps (S : SNDSolution I) : ℕ → CandidateGraphState V K
  | 0 => candInitState S
  | k + 1 => candExpandLayer S (candRunSteps S k) k

/-- Algorithm 1 (`constructCandidateGraph`): expands layers $t = 0, \dots, H - 1$ to build
$D_\mathcal{W}^\uparrow$. -/
noncomputable def constructCandidateGraph (S : SNDSolution I) : CandidateGraphState V K :=
  candRunSteps S I.horizon

lemma constructCandidateGraph_def (S : SNDSolution I) :
    constructCandidateGraph S = candRunSteps S I.horizon := by rfl

private lemma mem_candInitState_verts_iff (S : SNDSolution I) (w : (V × K) × ℕ) :
    w ∈ (candInitState S).verts ↔ ∃ u ∈ S.dispatchVertices, w = (u, I.edt u.2 u.1) := by
  classical
  simp only [candInitState, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩, fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩⟩

private lemma mem_candExpandLayer_arcs_iff (S : SNDSolution I) (st : CandidateGraphState V K)
    (t : ℕ) (e : ((V × K) × ℕ) × ((V × K) × ℕ)) :
    e ∈ (candExpandLayer S st t).arcs ↔ e ∈ st.arcs ∨
      (e.1 ∈ st.verts ∧ e.1.2 = t ∧ I.lateness e.1 ≤ 0 ∧ S.dispatchGraph.Adj e.1.1 e.2.1 ∧
       e.2.2 = e.1.2 + I.travelTime e.1.1.1 e.2.1.1 ∧ 0 < I.slackConsumption e.2) := by
  classical
  rcases e with ⟨w, w'⟩
  simp only [candExpandLayer, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | ⟨_, ⟨hw₁, ht₁, hlat₁⟩, _, ⟨hadj, hslack⟩, heq⟩
    · exact Or.inl h
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact Or.inr ⟨hw₁, ht₁, hlat₁, hadj, rfl, hslack⟩
  · rcases h with h | ⟨hw, ht, hlat, hadj, htime, hslack⟩
    · exact Or.inl h
    · have heq : (w'.1, w.2 + I.travelTime w.1.1 w'.1.1) = w' := Prod.ext rfl htime.symm
      exact Or.inr ⟨w, ⟨hw, ht, hlat⟩, w'.1, ⟨hadj, by rwa [heq]⟩, Prod.ext rfl heq⟩

private lemma mem_candExpandLayer_verts_iff (S : SNDSolution I) (st : CandidateGraphState V K)
    (t : ℕ) (w' : (V × K) × ℕ) :
    w' ∈ (candExpandLayer S st t).verts ↔ w' ∈ st.verts ∨
      ∃ w ∈ st.verts, w.2 = t ∧ I.lateness w ≤ 0 ∧ S.dispatchGraph.Adj w.1 w'.1 ∧
        w'.2 = w.2 + I.travelTime w.1.1 w'.1.1 ∧ 0 < I.slackConsumption w' := by
  classical
  simp only [candExpandLayer, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | ⟨⟨_, _⟩, ⟨w, ⟨hw, ht, hlat⟩, _, ⟨hadj, hslack⟩, heq⟩, rfl⟩
    · exact Or.inl h
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact Or.inr ⟨w, hw, ht, hlat, hadj, rfl, hslack⟩
  · rcases h with h | ⟨w, hw, ht, hlat, hadj, htime, hslack⟩
    · exact Or.inl h
    · have heq : (w'.1, w.2 + I.travelTime w.1.1 w'.1.1) = w' := Prod.ext rfl htime.symm
      exact Or.inr ⟨(w, w'), ⟨w, ⟨hw, ht, hlat⟩, w'.1, ⟨hadj, by rwa [heq]⟩,
        Prod.ext rfl heq⟩, rfl⟩

private lemma candRunSteps_invariant (S : SNDSolution I) (k : ℕ) :
    (∀ w ∈ (candRunSteps S k).verts, w ∈ candVertices S) ∧
    (∀ e ∈ (candRunSteps S k).arcs, (candGraph S).Adj e.1 e.2 ∧ e.1.2 < k) ∧
    (∀ w ∈ candVertices S,
      (I.slackConsumption w = 0 ∨ ∃ w₀, (candGraph S).Adj w₀ w ∧ w₀.2 < k) →
      w ∈ (candRunSteps S k).verts) ∧
    (∀ w w', (candGraph S).Adj w w' → w.2 < k → (w, w') ∈ (candRunSteps S k).arcs) := by
  induction k with
  | zero =>
    refine ⟨fun w hw => ?_, fun _ h => by simp [candRunSteps, candInitState] at h,
      fun w hw h => ?_, fun _ _ _ h => by omega⟩
    · rcases (mem_candInitState_verts_iff S w).mp hw with ⟨u, hu, rfl⟩
      exact CandReachable.base u hu
    · rcases h with hsc | ⟨_, -, hlt⟩
      · exact (mem_candInitState_verts_iff S w).mpr ((mem_candStarts_iff_eq_base w).mp ⟨hw, hsc⟩)
      · omega
  | succ k ih =>
    rcases ih with ⟨ihv, iha, ihvc, ihac⟩
    have mem_at_k : ∀ w ∈ candVertices S, w.2 = k → w ∈ (candRunSteps S k).verts := fun w hw htk =>
      ihvc w hw <| (mem_candStarts_or_exists_inNeighbor hw).elim (fun hs => Or.inl hs.2)
        (fun ⟨w₀, ha⟩ => Or.inr ⟨w₀, ha, by have := (candGraph_adj_spec ha).2.2.2.2.2.1; omega⟩)
    refine ⟨fun w' hw' => ?_, fun e he => ?_, fun w' hw' hcond => ?_, fun w w' hadj hlt => ?_⟩
    · rw [candRunSteps, mem_candExpandLayer_verts_iff] at hw'
      rcases hw' with h | ⟨w, hw, -, hlat, hadj, htime, hslack⟩
      · exact ihv w' h
      · exact (candGraph_adj_spec ((candGraph_adj_iff S w w').mpr
          ⟨ihv w hw, hlat, hadj, htime, hslack⟩)).2.1
    · rw [candRunSteps, mem_candExpandLayer_arcs_iff] at he
      rcases he with h | ⟨hw, ht, hlat, hadj, htime, hslack⟩
      · exact ⟨(iha e h).1, Nat.lt_succ_of_lt (iha e h).2⟩
      · exact ⟨(candGraph_adj_iff S e.1 e.2).mpr ⟨ihv e.1 hw, hlat, hadj, htime, hslack⟩, by omega⟩
    · rw [candRunSteps, mem_candExpandLayer_verts_iff]
      rcases hcond with hsc | ⟨w, hadj, hlt⟩
      · exact Or.inl (ihvc w' hw' (Or.inl hsc))
      · by_cases hk : w.2 < k
        · exact Or.inl (ihvc w' hw' (Or.inr ⟨w, hadj, hk⟩))
        · rcases (candGraph_adj_iff S w w').mp hadj with ⟨hw, hlat, hadjD, htime, hslack⟩
          exact Or.inr ⟨w, mem_at_k w hw (by omega), by omega, hlat, hadjD, htime, hslack⟩
    · rw [candRunSteps, mem_candExpandLayer_arcs_iff]
      by_cases hk : w.2 < k
      · exact Or.inl (ihac w w' hadj hk)
      · have hwk : w.2 = k := by omega
        rcases (candGraph_adj_iff S w w').mp hadj with ⟨hw, hlat, hadjD, htime, hslack⟩
        exact Or.inr ⟨mem_at_k w hw hwk, hwk, hlat, hadjD, htime, hslack⟩

/-- Algorithm 1 computes the exact vertex set $V(D_\mathcal{W}^\uparrow)$. -/
theorem mem_constructCandidateGraph_verts_iff (S : SNDSolution I) (w : (V × K) × ℕ) :
    w ∈ (constructCandidateGraph S).verts ↔ w ∈ candVertices S := by
  obtain ⟨hv, -, hvc, -⟩ := candRunSteps_invariant S I.horizon
  refine ⟨hv w, fun hw => hvc w hw ?_⟩
  rcases mem_candStarts_or_exists_inNeighbor hw with hs | ⟨w₀, hadj⟩
  · exact Or.inl hs.2
  · have hlat := (candGraph_adj_spec hadj).2.2.1; have hlt := I.ldt_lt_horizon w₀.1.2 w₀.1.1
    rw [SNDInstance.lateness_def] at hlat; exact Or.inr ⟨w₀, hadj, by omega⟩

/-- Algorithm 1 computes the exact arc set $A(D_\mathcal{W}^\uparrow)$. -/
theorem mem_constructCandidateGraph_arcs_iff (S : SNDSolution I) (w w' : (V × K) × ℕ) :
    (w, w') ∈ (constructCandidateGraph S).arcs ↔ (candGraph S).Adj w w' := by
  obtain ⟨-, ha, -, hac⟩ := candRunSteps_invariant S I.horizon
  refine ⟨fun h => (ha (w, w') h).1, fun hadj => ?_⟩
  have hlat := (candGraph_adj_spec hadj).2.2.1; have hlt := I.ldt_lt_horizon w.1.2 w.1.1
  rw [SNDInstance.lateness_def] at hlat; exact hac w w' hadj (by omega)

/-! ### Lemma `candgraph-contains-exgraph` and Complexity Bounds -/

lemma walkTimedNode_mem_candVertices_of_isMinimalTooLong {S : SNDSolution I} {u v : V × K}
    {W : ArrowWalk S.dispatchGraph.AdjHom u v} (hW : S.IsMinimalTooLong W) :
    ∀ (i : ℕ) (hi : i ≤ W.length), I.walkTimedNode W i hi ∈ candVertices S
  | 0, hi => by
    rw [I.walkTimedNode_zero]; rw [SNDSolution.isMinimalTooLong_def] at hW
    exact CandReachable.base u ((S.isDispatchWalk_iff W).mp hW.1)
  | i + 1, hi => by
    have ih := walkTimedNode_mem_candVertices_of_isMinimalTooLong hW i (Nat.le_of_succ_le hi)
    have hlat := lateness_prefix_nonpos_of_isMinimalTooLong hW i hi
    have hadj : S.dispatchGraph.Adj (I.walkTimedNode W i (Nat.le_of_succ_le hi)).1
        (walkVertex W (i + 1) hi) := by
      rw [SNDInstance.walkTimedNode_def]; exact walkVertex_adj W i hi
    have hprops := isMinimalTooLong_lateness_and_slackConsumption hW
    have hsc : 0 < I.slackConsumption (I.walkTimedNode W (i + 1) hi) := by
      have h1 := hprops.1; have h2 := hprops.2.2.2 (i + 1) (Nat.succ_pos i) hi; omega
    have hnode : (walkVertex W (i + 1) hi,
        (I.walkTimedNode W i (Nat.le_of_succ_le hi)).2 +
          I.travelTime (I.walkTimedNode W i (Nat.le_of_succ_le hi)).1.1
            (walkVertex W (i + 1) hi).1) = I.walkTimedNode W (i + 1) hi := by
      rw [SNDInstance.walkTimedNode_def, SNDInstance.walkTimedNode_def]
      exact Prod.ext rfl (I.walkRealTime_succ W i hi).symm
    have hstep := CandReachable.step ih hlat hadj (by rwa [hnode])
    rwa [hnode] at hstep

/-- Lemma `candgraph-contains-exgraph` (vertex containment):
$V(D_\mathcal{W}) \subseteq V(D_\mathcal{W}^\uparrow)$. -/
theorem teVertices_subset_candVertices (S : SNDSolution I) : teVertices S ⊆ candVertices S := by
  intro w hw; rcases (mem_teVertices_iff S w).mp hw with ⟨p, hp, i, hi, rfl⟩
  exact walkTimedNode_mem_candVertices_of_isMinimalTooLong hp i hi

/-- Lemma `candgraph-contains-exgraph` (arc containment):
$A(D_\mathcal{W}) \subseteq A(D_\mathcal{W}^\uparrow)$. -/
theorem teGraph_le_candGraph (S : SNDSolution I) :
    ∀ w w', (teGraph S).Adj w w' → (candGraph S).Adj w w' := by
  intro w w' hadj; rcases (teGraph_adj_iff S w w').mp hadj with ⟨p, hp, i, hi, rfl, rfl⟩
  have hprops := isMinimalTooLong_lateness_and_slackConsumption hp
  have hsc : 0 < I.slackConsumption (I.walkTimedNode p.walk (i + 1) hi) := by
    have h1 := hprops.1; have h2 := hprops.2.2.2 (i + 1) (Nat.succ_pos i) hi; omega
  rw [candGraph_adj_iff]
  refine ⟨walkTimedNode_mem_candVertices_of_isMinimalTooLong hp i hi.le,
    lateness_prefix_nonpos_of_isMinimalTooLong hp i hi, ?_, ?_, hsc⟩
  · rw [SNDInstance.walkTimedNode_def, SNDInstance.walkTimedNode_def]
    exact walkVertex_adj p.walk i hi
  · rw [SNDInstance.walkTimedNode_def, SNDInstance.walkTimedNode_def]
    exact I.walkRealTime_succ p.walk i hi

/-- The finite set of vertices $V(D_S)$ of the dispatch-node graph. -/
noncomputable def dispatchVertsFinset (S : SNDSolution I) : Finset (V × K) := by
  classical exact Finset.univ.filter (fun u : V × K => u ∈ S.dispatchVertices)

/-- The finite set of arcs $A(D_S)$ of the dispatch-node graph. -/
noncomputable def dispatchArcsFinset (S : SNDSolution I) : Finset ((V × K) × (V × K)) := by
  classical exact Finset.univ.filter (fun e : (V × K) × (V × K) => S.dispatchGraph.Adj e.1 e.2)

/-- The finite set of expanded nodes in Algorithm 1: candidate nodes with $\Delta_L(w) \le 0$. -/
noncomputable def candExpandedNodes (S : SNDSolution I) : Finset ((V × K) × ℕ) := by
  classical exact (constructCandidateGraph S).verts.filter (fun w => I.lateness w ≤ 0)

/-- Every expanded node $w = (u, t)$ in Algorithm 1 satisfies
$0 \le \underline{t}(u) \le t \le \overline{t}(u) < H$. -/
theorem expandedNode_time_bounds {S : SNDSolution I} {w : (V × K) × ℕ}
    (hw : w ∈ candExpandedNodes S) :
    I.edt w.1.2 w.1.1 ≤ w.2 ∧ (w.2 : ℤ) ≤ I.ldt w.1.2 w.1.1 ∧ w.2 < I.horizon := by
  classical
  simp only [candExpandedNodes, Finset.mem_filter] at hw
  have hsc := slackConsumption_nonneg_of_mem_candVertices
    ((mem_constructCandidateGraph_verts_iff S w).mp hw.1)
  have hlat := hw.2; have hlt := I.ldt_lt_horizon w.1.2 w.1.1
  rw [SNDInstance.slackConsumption_def] at hsc; rw [SNDInstance.lateness_def] at hlat; omega

private lemma candExpandedNodes_subset (S : SNDSolution I) :
    candExpandedNodes S ⊆ dispatchVertsFinset S ×ˢ Finset.range I.horizon := by
  classical
  intro w hw; have hb := expandedNode_time_bounds hw
  simp only [candExpandedNodes, Finset.mem_filter] at hw
  rw [Finset.mem_product, Finset.mem_range]
  refine ⟨?_, hb.2.2⟩
  simp only [dispatchVertsFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact fst_mem_dispatchVertices_of_mem_candVertices
    ((mem_constructCandidateGraph_verts_iff S w).mp hw.1)

/-- Tight expanded-node cardinality bound for Algorithm 1: at most $|V(D_S)| \cdot H$. -/
theorem card_candExpandedNodes_le (S : SNDSolution I) :
    (candExpandedNodes S).card ≤ (dispatchVertsFinset S).card * I.horizon :=
  (Finset.card_le_card (candExpandedNodes_subset S)).trans
    (by rw [Finset.card_product, Finset.card_range])

/-- Tight arc cardinality bound for Algorithm 1:
$|A(D_\mathcal{W}^\uparrow)| \le |A(D_S)| \cdot H$. -/
theorem card_constructCandidateGraph_arcs_le (S : SNDSolution I) :
    (constructCandidateGraph S).arcs.card ≤ (dispatchArcsFinset S).card * I.horizon := by
  classical
  let f : ((V × K) × ℕ) × ((V × K) × ℕ) → ((V × K) × (V × K)) × ℕ :=
    fun e => ((e.1.1, e.2.1), e.1.2)
  have hmaps : ∀ e ∈ (constructCandidateGraph S).arcs,
      f e ∈ dispatchArcsFinset S ×ˢ Finset.range I.horizon := by
    intro ⟨w, w'⟩ he
    obtain ⟨_, _, hlat, hadjD, _, _, _⟩ :=
      candGraph_adj_spec ((mem_constructCandidateGraph_arcs_iff S w w').mp he)
    have hlt := I.ldt_lt_horizon w.1.2 w.1.1; rw [SNDInstance.lateness_def] at hlat
    dsimp only [f]; rw [Finset.mem_product, Finset.mem_range]
    refine ⟨?_, by omega⟩
    simp only [dispatchArcsFinset, Finset.mem_filter, Finset.mem_univ, true_and]; exact hadjD
  have hinj : Set.InjOn f ↑(constructCandidateGraph S).arcs := by
    rintro ⟨w₁, w₁'⟩ h₁ ⟨w₂, w₂'⟩ h₂ hfeq
    have hs₁ := candGraph_adj_spec ((mem_constructCandidateGraph_arcs_iff S w₁ w₁').mp h₁)
    have hs₂ := candGraph_adj_spec ((mem_constructCandidateGraph_arcs_iff S w₂ w₂').mp h₂)
    simp only [f, Prod.mk.injEq] at hfeq; rcases hfeq with ⟨⟨hu1, hu2⟩, ht⟩
    exact Prod.ext (Prod.ext hu1 ht)
      (Prod.ext hu2 (by rw [hs₁.2.2.2.2.1, hs₂.2.2.2.2.1, hu1, hu2, ht]))
  exact (Finset.card_le_card_of_injOn f hmaps hinj).trans
    (by rw [Finset.card_product, Finset.card_range])

/-- Tight inner-loop work bound for Algorithm 1: total outgoing-arc examinations across all
expanded nodes is at most $|A(D_S)| \cdot H$. -/
theorem sum_expanded_outDeg_le (S : SNDSolution I) :
    ∑ w ∈ candExpandedNodes S,
      (by classical
        exact (Finset.univ.filter (fun u' : V × K => S.dispatchGraph.Adj w.1 u')).card) ≤
      (dispatchArcsFinset S).card * I.horizon := by
  classical
  have hsum_arcs :
      ∑ u ∈ dispatchVertsFinset S,
        (Finset.univ.filter (fun u' : V × K => S.dispatchGraph.Adj u u')).card =
      (dispatchArcsFinset S).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => (p.1, p.2))
      (fun ⟨u, u'⟩ hp => by
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [dispatchArcsFinset, Finset.mem_filter, Finset.mem_univ, true_and]; exact hp.2)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
      (fun ⟨u, u'⟩ he => by
        simp only [dispatchArcsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at he
        refine ⟨⟨u, u'⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, dispatchVertsFinset, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨S.dispatchGraph_adj_mem_left he, he⟩)
  calc ∑ w ∈ candExpandedNodes S,
        (Finset.univ.filter (fun u' : V × K => S.dispatchGraph.Adj w.1 u')).card
      ≤ ∑ w ∈ dispatchVertsFinset S ×ˢ Finset.range I.horizon,
          (Finset.univ.filter (fun u' : V × K => S.dispatchGraph.Adj w.1 u')).card :=
        Finset.sum_le_sum_of_subset (candExpandedNodes_subset S)
    _ = I.horizon * ∑ u ∈ dispatchVertsFinset S,
          (Finset.univ.filter (fun u' : V × K => S.dispatchGraph.Adj u u')).card := by
        rw [Finset.sum_product]; simp [Finset.sum_const, Finset.card_range, Finset.mul_sum]
    _ = (dispatchArcsFinset S).card * I.horizon := by rw [hsum_arcs, Nat.mul_comm]

/-- Tight vertex cardinality bound for the candidate graph:
$|V(D_\mathcal{W}^\uparrow)| \le |V(D_S)| + |A(D_S)| \cdot H$. -/
theorem card_constructCandidateGraph_verts_le (S : SNDSolution I) :
    (constructCandidateGraph S).verts.card ≤
      (dispatchVertsFinset S).card + (dispatchArcsFinset S).card * I.horizon := by
  classical
  have hsub : (constructCandidateGraph S).verts ⊆
      (candInitState S).verts ∪ (constructCandidateGraph S).arcs.image Prod.snd := by
    intro w hw; rw [Finset.mem_union, mem_candInitState_verts_iff, Finset.mem_image]
    rcases mem_candStarts_or_exists_inNeighbor
      ((mem_constructCandidateGraph_verts_iff S w).mp hw) with hs | ⟨w₀, hadj⟩
    · exact Or.inl ((mem_candStarts_iff_eq_base w).mp hs)
    · exact Or.inr ⟨(w₀, w), (mem_constructCandidateGraph_arcs_iff S w₀ w).mpr hadj, rfl⟩
  exact (Finset.card_le_card hsub).trans <| (Finset.card_union_le _ _).trans <|
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans <|
      Nat.add_le_add_left (card_constructCandidateGraph_arcs_le S) _

/-! ### 2. Projection of Candidate Walks and Corollary `arcs-in-exgraph` -/

section ArcsInExGraph

variable {S : SNDSolution I}

/-- Project a walk $P$ in $D_\mathcal{W}^\uparrow$ to its underlying walk $W_P$ in $D_S$. -/
def projCandWalk : ∀ {w₀ w₁ : (V × K) × ℕ},
    ArrowWalk (candGraph S).AdjHom w₀ w₁ → ArrowWalk S.dispatchGraph.AdjHom w₀.1 w₁.1
  | _, _, @Quiver.Path.nil _ .(_) _ => ArrowWalk.nil _
  | _, _, @Quiver.Path.cons _ .(_) _ _ _ P e =>
      (projCandWalk P).cons ⟨(candGraph_adj_spec e.down).2.2.2.1⟩

@[simp]
lemma projCandWalk_nil (w : (V × K) × ℕ) :
    projCandWalk (ArrowWalk.nil (Q := (candGraph S).AdjHom) w) =
      ArrowWalk.nil (Q := S.dispatchGraph.AdjHom) w.1 := by simp [projCandWalk]

@[simp]
lemma projCandWalk_cons {w₀ w₁ w₂ : (V × K) × ℕ} (P : ArrowWalk (candGraph S).AdjHom w₀ w₁)
    (e : (candGraph S).AdjHom w₁ w₂) :
    projCandWalk (P.cons e) = (projCandWalk P).cons ⟨(candGraph_adj_spec e.down).2.2.2.1⟩ := by
  simp [projCandWalk]

lemma projCandWalk_comp {w₀ w₁ w₂ : (V × K) × ℕ} (P : ArrowWalk (candGraph S).AdjHom w₀ w₁)
    (Q : ArrowWalk (candGraph S).AdjHom w₁ w₂) :
    projCandWalk (P.comp Q) = (projCandWalk P).comp (projCandWalk Q) := by
  let : Quiver ((V × K) × ℕ) := ⟨(candGraph S).AdjHom⟩
  induction Q with
  | nil => simp
  | cons Q e ih =>
    change projCandWalk ((P.comp Q).cons e) =
      (projCandWalk P).comp (projCandWalk (ArrowWalk.cons Q e))
    rw [projCandWalk_cons, projCandWalk_cons, ih]; rfl

@[simp]
theorem projCandWalk_length {w₀ w₁ : (V × K) × ℕ} (P : ArrowWalk (candGraph S).AdjHom w₀ w₁) :
    (projCandWalk P).length = P.length := by
  let : Quiver ((V × K) × ℕ) := ⟨(candGraph S).AdjHom⟩
  induction P with
  | nil => simp
  | cons P e ih =>
    change (projCandWalk (ArrowWalk.cons P e)).length =
      ArrowWalk.length (Q := (candGraph S).AdjHom) P + 1
    rw [projCandWalk_cons]; change (projCandWalk P).length + 1 = _; rw [ih]

private lemma walkSplit_projCandWalk {w₀ w₁ : (V × K) × ℕ}
    (P : ArrowWalk (candGraph S).AdjHom w₀ w₁) (i : ℕ) (hi : i ≤ P.length) :
    walkSplit (projCandWalk P) i (by rw [projCandWalk_length]; exact hi) =
      ⟨(walkSplit P i hi).mid.1, projCandWalk (walkSplit P i hi).pref,
        projCandWalk (walkSplit P i hi).suff,
        by rw [projCandWalk_length, (walkSplit P i hi).pref_length],
        by rw [← projCandWalk_comp, (walkSplit P i hi).comp_eq]⟩ := walkSplit_unique _ _

theorem projCandWalk_time_eq {w₀ w₁ : (V × K) × ℕ} (P : ArrowWalk (candGraph S).AdjHom w₀ w₁) :
    w₁.2 = w₀.2 + I.walkDuration (projCandWalk P) := by
  let : Quiver ((V × K) × ℕ) := ⟨(candGraph S).AdjHom⟩
  induction P with
  | nil => simp
  | cons Q e ih =>
    have hstep := (candGraph_adj_spec e.down).2.2.2.2.1
    change _ = w₀.2 + I.walkDuration (projCandWalk (ArrowWalk.cons Q e))
    rw [projCandWalk_cons, SNDInstance.walkDuration_cons, ← Nat.add_assoc, ← ih]; exact hstep

/-- For any walk in $D_\mathcal{W}^\uparrow$ starting in $\mathcal{S}'$, its `i`-th timed vertex
equals the `i`-th timed node along its projected walk in $D_S$. -/
theorem walkVertex_eq_walkTimedNode_projCandWalk {w₀ w₁ : (V × K) × ℕ}
    (P : ArrowWalk (candGraph S).AdjHom w₀ w₁) (hw₀ : w₀ ∈ candStarts S) (i : ℕ)
    (hi : i ≤ P.length) :
    walkVertex P i hi =
      I.walkTimedNode (projCandWalk P) i (by rw [projCandWalk_length]; exact hi) := by
  have ht0 : w₀.2 = I.edt w₀.1.2 w₀.1.1 := by
    have hsc := hw₀.2; rw [SNDInstance.slackConsumption_def] at hsc; omega
  rw [SNDInstance.walkTimedNode_def, walkVertex_def, SNDInstance.walkRealTime_def,
    walkVertex_def, walkSplit_projCandWalk P i hi]
  refine Prod.ext rfl ?_
  change (walkSplit P i hi).mid.2 = I.realArrivalTime (projCandWalk (walkSplit P i hi).pref)
  rw [I.realArrivalTime_eq_edt_add_walkDuration, ← ht0]
  exact projCandWalk_time_eq (walkSplit P i hi).pref

/-- Corollary `arcs-in-exgraph`: an arc $ww' \in A(D_\mathcal{W}^\uparrow)$ lies in $D_\mathcal{W}$
iff there is an $\mathcal{S}'$–$\mathcal{B}'$ path in $D_\mathcal{W}^\uparrow$ through $ww'$ whose
non-initial nodes all have slack consumption at least the final lateness. -/
theorem teGraph_adj_iff_exists_candWalk {w w' : (V × K) × ℕ} (he : (candGraph S).Adj w w') :
    (teGraph S).Adj w w' ↔
      ∃ (w₀ wₙ : (V × K) × ℕ) (P₁ : ArrowWalk (candGraph S).AdjHom w₀ w)
        (P₂ : ArrowWalk (candGraph S).AdjHom w' wₙ),
        w₀ ∈ candStarts S ∧ wₙ ∈ candBoundaries S ∧
        ∀ (i : ℕ), 0 < i →
          ∀ (hi : i ≤ (P₁.comp (((ArrowWalk.nil w).cons ⟨he⟩).comp P₂)).length),
            I.lateness wₙ ≤
              I.slackConsumption
                (walkVertex (P₁.comp (((ArrowWalk.nil w).cons ⟨he⟩).comp P₂)) i hi) := by
  constructor
  · intro hte
    rcases (teGraph_adj_iff S w w').mp hte with ⟨p, hp, k, hk, hw, hw'⟩
    let P_cand := mapWalkOfLe (teGraph_le_candGraph S)
      (liftWalkToTE S (allMinimalTLPs S) p ((mem_allMinimalTLPs_iff S p).mpr hp))
    have hlen : P_cand.length = p.walk.length := by rw [mapWalkOfLe_length, liftWalkToTE_length]
    have hvk : ∀ (i : ℕ) (hi : i ≤ P_cand.length),
        walkVertex P_cand i hi = I.walkTimedNode p.walk i (by omega) := fun i hi => by
      rw [mapWalkOfLe_walkVertex, liftWalkToTE_walkVertex]
    have hk' : k < P_cand.length := by omega
    have hmid_k : (walkSplit P_cand k hk'.le).mid = w := by rw [← walkVertex_def, hvk k hk'.le, hw]
    have hmid_k1 : (walkSplit P_cand (k + 1) hk').mid = w' := by
      rw [← walkVertex_def, hvk (k + 1) hk', hw']
    let P₁ := walkCast rfl hmid_k (walkSplit P_cand k hk'.le).pref
    let P₂ := walkCast hmid_k1 rfl (walkSplit P_cand (k + 1) hk').suff
    have hp_disp : p.src ∈ S.dispatchVertices := by
      have hp' := hp; rw [SNDSolution.isMinimalTooLong_def] at hp'
      exact (S.isDispatchWalk_iff p.walk).mp hp'.1
    have hwₙ : (p.dst, I.realArrivalTime p.walk) ∈ candBoundaries S :=
      ⟨by have h := walkTimedNode_mem_candVertices_of_isMinimalTooLong hp p.walk.length le_rfl
          rwa [I.walkTimedNode_length] at h,
       by have h := lateness_end_pos_of_isMinimalTooLong hp; rwa [I.walkTimedNode_length] at h⟩
    have hPeq : P₁.comp (((ArrowWalk.nil w).cons ⟨he⟩).comp P₂) = P_cand := by
      have hcast_comp : ∀ {m₁ m₂ : (V × K) × ℕ} (hm₁ : m₁ = w) (hm₂ : m₂ = w')
          (q₁ : ArrowWalk (candGraph S).AdjHom (p.src, I.edt p.src.2 p.src.1) m₁)
          (e' : (candGraph S).AdjHom m₁ m₂)
          (q₂ : ArrowWalk (candGraph S).AdjHom m₂ (p.dst, I.realArrivalTime p.walk)),
          (walkCast rfl hm₁ q₁).comp (((ArrowWalk.nil w).cons ⟨he⟩).comp (walkCast hm₂ rfl q₂)) =
            q₁.comp (((ArrowWalk.nil m₁).cons e').comp q₂) := by
        rintro _ _ rfl rfl _ e' _; cases e'; rfl
      rw [hcast_comp hmid_k hmid_k1 _ ⟨walkSplit_mid_adj P_cand k hk'⟩ _,
        ← walkSplit_suff_eq_cons_comp P_cand k hk', (walkSplit P_cand k hk'.le).comp_eq]
    refine ⟨_, _, P₁, P₂, base_mem_candStarts hp_disp, hwₙ, fun i hi0 hi => ?_⟩
    have hi_cand : i ≤ P_cand.length := hPeq ▸ hi
    rw [walkVertex_of_walk_eq hPeq i hi, hvk i hi_cand]
    have hlat := lateness_le_slackConsumption_of_isMinimalTooLong hp i hi0 (by omega)
    rwa [I.walkTimedNode_length] at hlat
  · rintro ⟨w₀, wₙ, P₁, P₂, hw₀, hwₙ, hslack⟩
    set P := P₁.comp (((ArrowWalk.nil w).cons ⟨he⟩).comp P₂)
    let W := projCandWalk P
    have hlenW : W.length = P.length := projCandWalk_length P
    have hlenP : P.length = P₁.length + (1 + P₂.length) := by
      simp only [P, arrowWalk_length_comp]; rfl
    have hdisp : S.IsDispatchWalk W :=
      (S.isDispatchWalk_iff W).mpr (fst_mem_dispatchVertices_of_mem_candVertices hw₀.1)
    have hnode_eq : ∀ (i : ℕ) (hiW : i ≤ W.length) (hiP : i ≤ P.length),
        I.walkTimedNode W i hiW = walkVertex P i hiP := fun i _ hiP =>
      (walkVertex_eq_walkTimedNode_projCandWalk P hw₀ i hiP).symm
    have hmin : S.IsMinimalTooLong W := by
      rw [isMinimalTooLong_iff_lateness_slackConsumption hdisp]
      refine ⟨fun i hi => ?_, ?_, fun i hi0 hi => ?_⟩
      · rw [hnode_eq i hi.le (by omega)]
        exact (candGraph_adj_spec (walkVertex_adj P i (by omega))).2.2.1
      · rw [hnode_eq W.length le_rfl (by omega),
          walkVertex_eq_of_eq P (by omega) le_rfl hlenW, walkVertex_length]; exact hwₙ.2
      · rw [hnode_eq i hi (by omega), hnode_eq W.length le_rfl (by omega),
          walkVertex_eq_of_eq P (by omega) le_rfl hlenW, walkVertex_length]
        exact hslack i hi0 (by omega)
    let p : SNDInstance.PosWalk S.dispatchGraph := ⟨w₀.1, wₙ.1, W, by omega⟩
    rw [teGraph_adj_iff]
    refine ⟨p, hmin, P₁.length, by change P₁.length < W.length; omega, ?_, ?_⟩
    · rw [hnode_eq P₁.length (by omega) (by omega)]
      exact (walkVertex_of_comp P₁ (((ArrowWalk.nil w).cons ⟨he⟩).comp P₂) rfl
        (by change P₁.length ≤ P.length; omega)).symm
    · rw [hnode_eq (P₁.length + 1) (by omega) (by omega),
        walkVertex_of_walk_eq (cons_comp_eq P₁ ⟨he⟩ P₂).symm (P₁.length + 1)
          (by change P₁.length + 1 ≤ P.length; omega)]
      exact (walkVertex_of_comp (P₁.cons ⟨he⟩) P₂ rfl
        (by rw [arrowWalk_length_comp]; change P₁.length + 1 ≤ (P₁.length + 1) + P₂.length;
            omega)).symm

end ArcsInExGraph

/-! ### 3. Capacity $\mathrm{cap}(w)$ and Requirement $\mathrm{req}(w)$ -/

/-- A node $w$ is *$s$-reachable* if there is an $\mathcal{S}'$–$w$ path in
$D_\mathcal{W}^\uparrow$ whose nodes after the first all have slack consumption at least $s$. -/
def IsSReachable (S : SNDSolution I) (w : (V × K) × ℕ) (s : ℕ) : Prop :=
  ∃ (w₀ : (V × K) × ℕ) (P : ArrowWalk (candGraph S).AdjHom w₀ w), w₀ ∈ candStarts S ∧
    ∀ (i : ℕ), 0 < i → ∀ (hi : i ≤ P.length), (s : ℤ) ≤ I.slackConsumption (walkVertex P i hi)

@[simp]
lemma isSReachable_iff (S : SNDSolution I) (w : (V × K) × ℕ) (s : ℕ) :
    IsSReachable S w s ↔
      ∃ (w₀ : (V × K) × ℕ) (P : ArrowWalk (candGraph S).AdjHom w₀ w), w₀ ∈ candStarts S ∧
        ∀ (i : ℕ), 0 < i → ∀ (hi : i ≤ P.length),
          (s : ℤ) ≤ I.slackConsumption (walkVertex P i hi) := by rfl

/-- Capacity $\mathrm{cap}(w) = \sup \{s \in \mathbb{N} : w \text{ is } s\text{-reachable}\}$ in
`ℕ∞`. -/
noncomputable def candCap (S : SNDSolution I) (w : (V × K) × ℕ) : ℕ∞ :=
  ⨆ (s : ℕ) (_ : IsSReachable S w s), (s : ℕ∞)

lemma candCap_def (S : SNDSolution I) (w : (V × K) × ℕ) :
    candCap S w = ⨆ (s : ℕ) (_ : IsSReachable S w s), (s : ℕ∞) := by rfl

/-- A node $w$ is *$\ell$-extendable* if there is a $w$–$\mathcal{B}'$ path in
$D_\mathcal{W}^\uparrow$ ending at $w_n \in \mathcal{B}'$ with $\Delta_L(w_n) = \ell$ whose nodes
all have slack consumption at least $\ell$. -/
def IsLExtendable (S : SNDSolution I) (w : (V × K) × ℕ) (l : ℕ) : Prop :=
  ∃ (wₙ : (V × K) × ℕ) (P : ArrowWalk (candGraph S).AdjHom w wₙ), wₙ ∈ candBoundaries S ∧
    I.lateness wₙ = (l : ℤ) ∧
    ∀ (i : ℕ) (hi : i ≤ P.length), (l : ℤ) ≤ I.slackConsumption (walkVertex P i hi)

@[simp]
lemma isLExtendable_iff (S : SNDSolution I) (w : (V × K) × ℕ) (l : ℕ) :
    IsLExtendable S w l ↔
      ∃ (wₙ : (V × K) × ℕ) (P : ArrowWalk (candGraph S).AdjHom w wₙ), wₙ ∈ candBoundaries S ∧
        I.lateness wₙ = (l : ℤ) ∧
        ∀ (i : ℕ) (hi : i ≤ P.length), (l : ℤ) ≤ I.slackConsumption (walkVertex P i hi) := by rfl

/-- Requirement $\mathrm{req}(w) = \inf \{\ell \in \mathbb{N} : w \text{ is }
\ell\text{-extendable}\}$ in `ℕ∞` (with $\inf \emptyset = \top$). -/
noncomputable def candReq (S : SNDSolution I) (w : (V × K) × ℕ) : ℕ∞ :=
  ⨅ (l : ℕ) (_ : IsLExtendable S w l), (l : ℕ∞)

lemma candReq_def (S : SNDSolution I) (w : (V × K) × ℕ) :
    candReq S w = ⨅ (l : ℕ) (_ : IsLExtendable S w l), (l : ℕ∞) := by rfl

lemma IsSReachable.anti {S : SNDSolution I} {w : (V × K) × ℕ} {s₁ s₂ : ℕ}
    (h : IsSReachable S w s₂) (hle : s₁ ≤ s₂) : IsSReachable S w s₁ := by
  rcases h with ⟨w₀, P, hw₀, hsc⟩
  exact ⟨w₀, P, hw₀, fun i hi0 hi => le_trans (by exact_mod_cast hle) (hsc i hi0 hi)⟩

lemma isSReachable_of_mem_candStarts {S : SNDSolution I} {w : (V × K) × ℕ} (hw : w ∈ candStarts S)
    (s : ℕ) : IsSReachable S w s := ⟨w, ArrowWalk.nil w, hw, fun _ hi0 hi => by simp at hi; omega⟩

/-- Start nodes have infinite capacity: $\mathrm{cap}(w) = \infty$ for $w \in \mathcal{S}'$. -/
theorem candCap_of_mem_candStarts {S : SNDSolution I} {w : (V × K) × ℕ} (hw : w ∈ candStarts S) :
    candCap S w = ⊤ := by
  rw [candCap_def, eq_top_iff]; refine le_of_forall_lt fun x hx => ?_; lift x to ℕ using hx.ne
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self x))
    (le_iSup₂_of_le (x + 1) (isSReachable_of_mem_candStarts hw (x + 1)) le_rfl)

/-- Start nodes have infinite requirement: $\mathrm{req}(w) = \infty$ for $w \in \mathcal{S}'$. -/
theorem candReq_of_mem_candStarts {S : SNDSolution I} {w : (V × K) × ℕ} (hw : w ∈ candStarts S) :
    candReq S w = ⊤ := by
  rw [candReq_def]; refine le_antisymm le_top (le_iInf₂ fun l ⟨wₙ, P, hwₙ, hlat, hsc⟩ => ?_)
  have hsc0 := hsc 0 (Nat.zero_le _); rw [walkVertex_zero, hw.2] at hsc0; have := hwₙ.2; omega

lemma isSReachable_zero_of_mem_candVertices {S : SNDSolution I} {w : (V × K) × ℕ}
    (hw : w ∈ candVertices S) : IsSReachable S w 0 := by
  obtain ⟨w₀, P, hw₀⟩ := exists_walk_from_candStarts hw
  refine ⟨w₀, P, hw₀, fun i hi0 hi => ?_⟩
  have hpos := (candGraph_adj_spec (walkVertex_adj P (i - 1) (by omega))).2.2.2.2.2.2
  rw [walkVertex_eq_of_eq P (by omega) hi (by omega)] at hpos; exact le_of_lt hpos

lemma le_slackConsumption_of_isSReachable_of_not_mem_candStarts {S : SNDSolution I}
    {w : (V × K) × ℕ} (hns : w ∉ candStarts S) {s : ℕ} (hs : IsSReachable S w s) :
    (s : ℤ) ≤ I.slackConsumption w := by
  rcases hs with ⟨w₀, P, hw₀, hsc⟩
  have hpos : 0 < P.length := by
    cases P with | nil => exact absurd hw₀ hns | cons _ _ => exact Nat.succ_pos _
  have h := hsc P.length hpos le_rfl; rwa [walkVertex_length] at h

/-- For every $w \in V(D_\mathcal{W}^\uparrow) \setminus \mathcal{S}'$, $\mathrm{cap}(w)$ is
finite and attained by an actual $s$-reachable witness. -/
theorem exists_isSReachable_of_mem_candVertices_not_mem_candStarts {S : SNDSolution I}
    {w : (V × K) × ℕ} (hw : w ∈ candVertices S) (hns : w ∉ candStarts S) :
    ∃ s : ℕ, IsSReachable S w s ∧ candCap S w = (s : ℕ∞) := by
  classical
  have hbdd : ∀ s : ℕ, IsSReachable S w s → s ≤ (I.slackConsumption w).toNat := fun s hs => by
    have := le_slackConsumption_of_isSReachable_of_not_mem_candStarts hns hs; omega
  let fin := (Finset.Iic (I.slackConsumption w).toNat).filter (fun s => IsSReachable S w s)
  have hne : fin.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_Iic.mpr (Nat.zero_le _), isSReachable_zero_of_mem_candVertices hw⟩⟩
  let s₀ := fin.max' hne
  have hs₀ : IsSReachable S w s₀ := (Finset.mem_filter.mp (Finset.max'_mem fin hne)).2
  refine ⟨s₀, hs₀, le_antisymm ?_ (by rw [candCap_def]; exact le_iSup₂_of_le s₀ hs₀ le_rfl)⟩
  rw [candCap_def]; exact iSup₂_le fun s hs => Nat.cast_le.mpr
    (Finset.le_max' fin s (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (hbdd s hs), hs⟩))

/-- Any natural number $l \le \mathrm{cap}(w)$ for $w \in V(D_\mathcal{W}^\uparrow)$ witnesses
$l$-reachability of $w$. -/
theorem isSReachable_of_coe_le_candCap {S : SNDSolution I} {w : (V × K) × ℕ}
    (hw : w ∈ candVertices S) {l : ℕ} (hle : (l : ℕ∞) ≤ candCap S w) : IsSReachable S w l := by
  by_cases hs : w ∈ candStarts S
  · exact isSReachable_of_mem_candStarts hs l
  · obtain ⟨s₀, hs₀, hcap⟩ := exists_isSReachable_of_mem_candVertices_not_mem_candStarts hw hs
    rw [hcap, Nat.cast_le] at hle; exact hs₀.anti hle

/-- Whenever $\mathrm{req}(w) < \infty$, the infimum is achieved by an actual $\ell$-extendable
witness. -/
theorem exists_isLExtendable_of_candReq_lt_top {S : SNDSolution I} {w : (V × K) × ℕ}
    (hfin : candReq S w < ⊤) : ∃ l : ℕ, IsLExtendable S w l ∧ candReq S w = (l : ℕ∞) := by
  classical
  have hex : ∃ l : ℕ, IsLExtendable S w l := by
    by_contra hno; push Not at hno
    exact hfin.ne (by
      rw [candReq_def]; exact le_antisymm le_top (le_iInf₂ fun l hl => absurd hl (hno l)))
  refine ⟨Nat.find hex, Nat.find_spec hex, le_antisymm ?_ ?_⟩
  · rw [candReq_def]; exact iInf₂_le _ (Nat.find_spec hex)
  · rw [candReq_def]; exact le_iInf₂ fun l hl => Nat.cast_le.mpr (Nat.find_min' hex hl)

/-! ### 4. Theorem `marking-rule` -/

/-- Theorem `marking-rule`: an arc $ww' \in A(D_\mathcal{W}^\uparrow)$ belongs to $D_\mathcal{W}$
iff $\mathrm{req}(w') < \infty$ and $\mathrm{req}(w') \le \mathrm{cap}(w)$. -/
theorem teGraph_adj_iff_marking_rule {S : SNDSolution I} {w w' : (V × K) × ℕ}
    (he : (candGraph S).Adj w w') :
    (teGraph S).Adj w w' ↔ candReq S w' < ⊤ ∧ candReq S w' ≤ candCap S w := by
  rw [teGraph_adj_iff_exists_candWalk he]
  constructor
  · rintro ⟨w₀, wₙ, P₁, P₂, hw₀, hwₙ, hslack⟩
    set P := P₁.comp (((ArrowWalk.nil w).cons ⟨he⟩).comp P₂)
    have hl_coe : (((I.lateness wₙ).toNat : ℕ) : ℤ) = I.lateness wₙ :=
      Int.toNat_of_nonneg (le_of_lt hwₙ.2)
    let l : ℕ := (I.lateness wₙ).toNat
    have hreach : IsSReachable S w l := ⟨w₀, P₁, hw₀, fun i hi0 hi => by
      have hiP : i ≤ P.length := by simp only [P, arrowWalk_length_comp]; omega
      rw [hl_coe, ← walkVertex_comp_left P₁ (((ArrowWalk.nil w).cons ⟨he⟩).comp P₂) hi hiP]
      exact hslack i hi0 hiP⟩
    have hext : IsLExtendable S w' l := ⟨wₙ, P₂, hwₙ, hl_coe.symm, fun j hj => by
      have hlen : (P₁.cons ⟨he⟩).length + j ≤ P.length := by
        dsimp only [P]; rw [← cons_comp_eq P₁ ⟨he⟩ P₂, arrowWalk_length_comp]; omega
      have hpos : 0 < (P₁.cons ⟨he⟩).length + j := by change 0 < (P₁.length + 1) + j; omega
      have hv : walkVertex P ((P₁.cons ⟨he⟩).length + j) hlen = walkVertex P₂ j hj := by
        rw [walkVertex_of_walk_eq (cons_comp_eq P₁ ⟨he⟩ P₂).symm _ hlen]
        exact walkVertex_comp_right (P₁.cons ⟨he⟩) P₂ hj _
      rw [hl_coe, ← hv]; exact hslack _ hpos hlen⟩
    have hreq_le : candReq S w' ≤ (l : ℕ∞) := by rw [candReq_def]; exact iInf₂_le l hext
    have hcap_ge : (l : ℕ∞) ≤ candCap S w := by
      rw [candCap_def]; exact le_iSup₂_of_le l hreach le_rfl
    exact ⟨lt_of_le_of_lt hreq_le (ENat.natCast_lt_top l), le_trans hreq_le hcap_ge⟩
  · rintro ⟨hfin, hle⟩
    obtain ⟨l, ⟨wₙ, P₂, hwₙ, hlat_eq, hsc₂⟩, hreq_eq⟩ := exists_isLExtendable_of_candReq_lt_top hfin
    rw [hreq_eq] at hle
    obtain ⟨w₀, P₁, hw₀, hsc₁⟩ := isSReachable_of_coe_le_candCap (candGraph_adj_spec he).1 hle
    refine ⟨w₀, wₙ, P₁, P₂, hw₀, hwₙ, fun i hi0 hi => ?_⟩
    by_cases hile : i ≤ P₁.length
    · rw [walkVertex_comp_left P₁ (((ArrowWalk.nil w).cons ⟨he⟩).comp P₂) hile hi, hlat_eq]
      exact hsc₁ i hi0 hile
    · have hj : i - (P₁.length + 1) ≤ P₂.length := by
        have hlen : (P₁.comp (((ArrowWalk.nil w).cons ⟨he⟩).comp P₂)).length =
            P₁.length + (1 + P₂.length) := by simp only [arrowWalk_length_comp]; rfl
        omega
      have hidx : (P₁.cons ⟨he⟩).length + (i - (P₁.length + 1)) = i := by
        change (P₁.length + 1) + (i - (P₁.length + 1)) = i; omega
      rw [walkVertex_of_walk_eq (cons_comp_eq P₁ ⟨he⟩ P₂).symm i hi,
        walkVertex_eq_of_eq _ _ (by rw [hidx]; exact (cons_comp_eq P₁ ⟨he⟩ P₂).symm ▸ hi) hidx.symm,
        walkVertex_comp_right (P₁.cons ⟨he⟩) P₂ hj _, hlat_eq]
      exact hsc₂ _ hj

/-! ### 5. Observation `cap-req-recurrences` and Algorithm 2 (`constructTimeExpandedGraph`) -/

/-- Observation `cap-req-recurrences` (capacity recurrence for non-start nodes):
$\mathrm{cap}(w) = \min\{\Delta_S(w), \sup_{w' \in N^-(w)} \mathrm{cap}(w')\}$ for
$w \in V(D_\mathcal{W}^\uparrow) \setminus \mathcal{S}'$. -/
theorem candCap_of_not_mem_candStarts {S : SNDSolution I} {w : (V × K) × ℕ}
    (hw : w ∈ candVertices S) (hns : w ∉ candStarts S) :
    candCap S w =
      min ((I.slackConsumption w).toNat : ℕ∞)
        (⨆ (w' : (V × K) × ℕ) (_ : w' ∈ (candGraph S).inNeighborSet w), candCap S w') := by
  classical
  refine le_antisymm ?_ ?_
  · rw [candCap_def]
    refine iSup₂_le fun s hs => le_min ?_ ?_
    · have := le_slackConsumption_of_isSReachable_of_not_mem_candStarts hns hs
      exact Nat.cast_le.mpr (by omega)
    · rcases hs with ⟨w₀, P, hw₀, hsc⟩
      let : Quiver ((V × K) × ℕ) := ⟨(candGraph S).AdjHom⟩
      cases P with
      | nil => exact absurd hw₀ hns
      | cons Q e =>
        rename_i w'
        have hmem : w' ∈ (candGraph S).inNeighborSet w := by
          rw [Digraph.inNeighborSet_def]; exact e.down
        have hreach' : IsSReachable S w' s := ⟨w₀, Q, hw₀, fun i hi0 hi => by
          have hi' : i ≤ (ArrowWalk.cons (Q := (candGraph S).AdjHom) Q e).length := by
            change i ≤ ArrowWalk.length (Q := (candGraph S).AdjHom) Q + 1; omega
          rw [← walkVertex_cons_of_le Q e hi hi']; exact hsc i hi0 hi'⟩
        exact le_iSup₂_of_le w' hmem (by rw [candCap_def]; exact le_iSup₂_of_le s hreach' le_rfl)
  · set rhs := min ((I.slackConsumption w).toNat : ℕ∞)
      (⨆ (w' : (V × K) × ℕ) (_ : w' ∈ (candGraph S).inNeighborSet w), candCap S w')
    lift rhs to ℕ using (lt_of_le_of_lt (min_le_left _ _) (ENat.natCast_lt_top _)).ne with s hs_eq
    have hs_le_sc : s ≤ (I.slackConsumption w).toNat :=
      Nat.cast_le.mp (by rw [hs_eq]; exact min_le_left _ _)
    have hs_le_sup : (s : ℕ∞) ≤
        ⨆ (w' : (V × K) × ℕ) (_ : w' ∈ (candGraph S).inNeighborSet w), candCap S w' := by
      rw [hs_eq]; exact min_le_right _ _
    let inFin : Finset ((V × K) × ℕ) :=
      (constructCandidateGraph S).verts.filter (fun w' => (candGraph S).Adj w' w)
    have hmem_inFin : ∀ w', w' ∈ inFin ↔ w' ∈ (candGraph S).inNeighborSet w := fun w' => by
      simp only [inFin, Finset.mem_filter, Digraph.inNeighborSet_def, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨(mem_constructCandidateGraph_verts_iff S w').mpr
        (candGraph_adj_spec h).1, h⟩⟩
    have hne_inFin : inFin.Nonempty := by
      rcases mem_candStarts_or_exists_inNeighbor hw with h | ⟨w', hadj⟩
      · exact absurd h hns
      · exact ⟨w', (hmem_inFin w').mpr (by rw [Digraph.inNeighborSet_def]; exact hadj)⟩
    obtain ⟨w', hw'_mem, hw'_max⟩ := Finset.exists_max_image inFin (candCap S) hne_inFin
    have hadj : (candGraph S).Adj w' w := (hmem_inFin w').mp hw'_mem
    have hsup_le : (⨆ (u : (V × K) × ℕ) (_ : u ∈ (candGraph S).inNeighborSet w), candCap S u) ≤
        candCap S w' := iSup₂_le fun u hu => hw'_max u ((hmem_inFin u).mpr hu)
    obtain ⟨w₀, Q, hw₀, hscQ⟩ :=
      isSReachable_of_coe_le_candCap (candGraph_adj_spec hadj).1 (le_trans hs_le_sup hsup_le)
    have hsc_w := slackConsumption_nonneg_of_mem_candVertices hw
    rw [candCap_def]
    refine le_iSup₂_of_le s ⟨w₀, Q.cons ⟨hadj⟩, hw₀, fun i hi0 hi => ?_⟩ le_rfl
    change i ≤ Q.length + 1 at hi
    by_cases hiQ : i ≤ Q.length
    · rw [walkVertex_cons_of_le Q ⟨hadj⟩ hiQ hi]; exact hscQ i hi0 hiQ
    · rw [walkVertex_eq_of_eq (Q.cons ⟨hadj⟩) hi le_rfl (by change i = Q.length + 1; omega),
        walkVertex_length]; omega

/-- Observation `cap-req-recurrences` (requirement base case for boundary nodes):
$\mathrm{req}(w) = \Delta_L(w)$ for $w \in \mathcal{B}'$ under `S.NoSingleNodeTooLong`. -/
theorem candReq_of_mem_candBoundaries {S : SNDSolution I} (hns : S.NoSingleNodeTooLong)
    {w : (V × K) × ℕ} (hw : w ∈ candBoundaries S) :
    candReq S w = ((I.lateness w).toNat : ℕ∞) := by
  have hlat_coe : (((I.lateness w).toNat : ℕ) : ℤ) = I.lateness w :=
    Int.toNat_of_nonneg (le_of_lt hw.2)
  have hlat_le_sc : I.lateness w ≤ I.slackConsumption w := by
    have hu := (SNDSolution.noSingleNodeTooLong_iff S).mp hns w.1
      (fst_mem_dispatchVertices_of_mem_candVertices hw.1)
    rw [SNDInstance.lateness_def, SNDInstance.slackConsumption_def]; omega
  refine le_antisymm ?_ ?_
  · rw [candReq_def]
    refine iInf₂_le (I.lateness w).toNat ⟨w, ArrowWalk.nil w, hw, hlat_coe.symm, fun i hi => ?_⟩
    cases Nat.le_zero.mp hi; rw [walkVertex_zero, hlat_coe]; exact hlat_le_sc
  · rw [candReq_def]
    refine le_iInf₂ fun l ⟨wₙ, P, _, hlat_eq, _⟩ => ?_
    have hlen0 := length_eq_zero_of_outNeighborSet_empty P
      (outNeighborSet_candGraph_eq_empty_of_mem_candBoundaries hw)
    cases P with | nil => rw [Nat.cast_le]; omega | cons _ _ => simp at hlen0

/-- Observation `cap-req-recurrences` (requirement recurrence for non-boundary nodes):
$\mathrm{req}(w) = \inf \{\mathrm{req}(w') : w' \in N^+(w),\, \mathrm{req}(w') \le \Delta_S(w)\}$
for $w \in V(D_\mathcal{W}^\uparrow) \setminus \mathcal{B}'$. -/
theorem candReq_of_not_mem_candBoundaries {S : SNDSolution I} {w : (V × K) × ℕ}
    (hw : w ∈ candVertices S) (hnb : w ∉ candBoundaries S) :
    candReq S w =
      ⨅ (w' : (V × K) × ℕ) (_ : w' ∈ (candGraph S).outNeighborSet w)
        (_ : candReq S w' ≤ ((I.slackConsumption w).toNat : ℕ∞)), candReq S w' := by
  have hsc_nonneg := slackConsumption_nonneg_of_mem_candVertices hw
  refine le_antisymm ?_ ?_
  · refine le_iInf fun w' => le_iInf fun hw' => le_iInf fun hle => ?_
    obtain ⟨l, ⟨wₙ, P', hwₙ, hlat_eq, hsc'⟩, hreq_eq⟩ :=
      exists_isLExtendable_of_candReq_lt_top (lt_of_le_of_lt hle (ENat.natCast_lt_top _))
    rw [hreq_eq, Nat.cast_le] at hle
    have hadj : (candGraph S).Adj w w' := by rwa [Digraph.outNeighborSet_def] at hw'
    let e1 := (ArrowWalk.nil (Q := (candGraph S).AdjHom) w).cons ⟨hadj⟩
    rw [hreq_eq, candReq_def]
    refine iInf₂_le l ⟨wₙ, e1.comp P', hwₙ, hlat_eq, fun i hi => ?_⟩
    cases i with
    | zero => rw [walkVertex_zero]; omega
    | succ j =>
      have hlen1 : e1.length = 1 := rfl
      have hj : j ≤ P'.length := by
        have hl : (e1.comp P').length = 1 + P'.length := by rw [arrowWalk_length_comp, hlen1]
        omega
      have h1j : e1.length + j ≤ (e1.comp P').length := by rw [arrowWalk_length_comp]; omega
      rw [walkVertex_eq_of_eq (e1.comp P') hi h1j (by rw [hlen1]; omega),
        walkVertex_comp_right e1 P' hj h1j]
      exact hsc' j hj
  · rw [candReq_def]
    refine le_iInf₂ fun l ⟨wₙ, P, hwₙ, hlat_eq, hsc⟩ => ?_
    have hpos : 0 < P.length := by
      cases P with | nil => exact absurd hwₙ hnb | cons _ _ => exact Nat.succ_pos _
    obtain ⟨e, -, hsuff⟩ := walkSplit_step P 0 hpos
    let w' := (walkSplit P 1 hpos).mid
    let P' := (walkSplit P 1 hpos).suff
    have hadj : (candGraph S).Adj w w' := (walkSplit_zero_mid P hpos.le) ▸ e.down
    have hPeq : P = ((ArrowWalk.nil w).cons ⟨hadj⟩).comp P' := by
      have hcast : ∀ {a : (V × K) × ℕ} (ha : a = w) (e₁ : (candGraph S).AdjHom a w')
          (s0 : ArrowWalk (candGraph S).AdjHom a wₙ),
          HEq s0 P → s0 = ((ArrowWalk.nil a).cons e₁).comp P' →
          P = ((ArrowWalk.nil w).cons ⟨hadj⟩).comp P' := by
        rintro _ rfl e₁ _ hs0 hcomp; cases eq_of_heq hs0; cases e₁; exact hcomp
      exact hcast (walkSplit_zero_mid P hpos.le) e (walkSplit P 0 hpos.le).suff
        (walkSplit_zero_suff P hpos.le) hsuff
    have hext' : IsLExtendable S w' l := by
      refine ⟨wₙ, P', hwₙ, hlat_eq, fun j hj => ?_⟩
      let e1 := (ArrowWalk.nil (Q := (candGraph S).AdjHom) w).cons ⟨hadj⟩
      have hjP : e1.length + j ≤ P.length := by
        rw [hPeq, arrowWalk_length_comp]; exact Nat.add_le_add_left hj _
      rw [← walkVertex_comp_right e1 P' hj (hPeq ▸ hjP), ← walkVertex_of_walk_eq hPeq _ hjP]
      exact hsc _ hjP
    have hreq_le : candReq S w' ≤ (l : ℕ∞) := by rw [candReq_def]; exact iInf₂_le l hext'
    have hl_le_sc : (l : ℕ∞) ≤ ((I.slackConsumption w).toNat : ℕ∞) := by
      have hsc0 := hsc 0 (Nat.zero_le _); rw [walkVertex_zero] at hsc0
      exact Nat.cast_le.mpr (by omega)
    exact iInf_le_of_le w' (iInf_le_of_le (by rw [Digraph.outNeighborSet_def]; exact hadj)
      (iInf_le_of_le (le_trans hreq_le hl_le_sc) hreq_le))

/-! ### Algorithm 2 (`constructTimeExpandedGraph`) -/

/-- Algorithm 2 (`constructTimeExpandedGraph`): builds $D_\mathcal{W}^\uparrow$, filters arcs by
$\mathrm{req}(w') < \infty \land \mathrm{req}(w') \le \mathrm{cap}(w)$, and keeps incident
vertices. -/
noncomputable def constructTimeExpandedGraph (S : SNDSolution I) : CandidateGraphState V K := by
  classical
  let cg := constructCandidateGraph S
  let keptArcs := cg.arcs.filter (fun e => candReq S e.2 < ⊤ ∧ candReq S e.2 ≤ candCap S e.1)
  exact { verts := keptArcs.image Prod.fst ∪ keptArcs.image Prod.snd, arcs := keptArcs }

/-- Algorithm 2 computes the exact arc set $A(D_\mathcal{W})$. -/
theorem mem_constructTimeExpandedGraph_arcs_iff (S : SNDSolution I) (w w' : (V × K) × ℕ) :
    (w, w') ∈ (constructTimeExpandedGraph S).arcs ↔ (teGraph S).Adj w w' := by
  classical
  simp only [constructTimeExpandedGraph, Finset.mem_filter, mem_constructCandidateGraph_arcs_iff]
  exact ⟨fun ⟨hc, hm⟩ => (teGraph_adj_iff_marking_rule hc).mpr hm,
    fun ht => let hc := teGraph_le_candGraph S w w' ht
      ⟨hc, (teGraph_adj_iff_marking_rule hc).mp ht⟩⟩

/-- Algorithm 2 computes the exact vertex set $V(D_\mathcal{W})$. -/
theorem mem_constructTimeExpandedGraph_verts_iff (S : SNDSolution I) (w : (V × K) × ℕ) :
    w ∈ (constructTimeExpandedGraph S).verts ↔ w ∈ teVertices S := by
  classical
  have hmem_arcs := mem_constructTimeExpandedGraph_arcs_iff S
  simp only [constructTimeExpandedGraph, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨⟨w₁, w₂⟩, he, rfl⟩ | ⟨⟨w₁, w₂⟩, he, rfl⟩)
    · exact (teGraph_adj_spec ((hmem_arcs w₁ w₂).mp he)).2.2.2.1
    · exact (teGraph_adj_spec ((hmem_arcs w₁ w₂).mp he)).2.2.2.2
  · intro hw
    rcases (mem_teVertices_iff S w).mp hw with ⟨p, hp, i, hi, rfl⟩
    by_cases hilt : i < p.walk.length
    · exact Or.inl ⟨(_, _), (hmem_arcs _ _).mpr
        ((teGraph_adj_iff S _ _).mpr ⟨p, hp, i, hilt, rfl, rfl⟩), rfl⟩
    · have hpos := p.length_pos
      have hj : p.walk.length - 1 < p.walk.length := by omega
      refine Or.inr ⟨(I.walkTimedNode p.walk (p.walk.length - 1) hj.le,
        I.walkTimedNode p.walk i hi), (hmem_arcs _ _).mpr ((teGraph_adj_iff S _ _).mpr
        ⟨p, hp, p.walk.length - 1, hj, rfl, ?_⟩), rfl⟩
      simp only [SNDInstance.walkTimedNode_def, walkVertex_eq_of_eq p.walk hi hj (by omega),
        I.walkRealTime_eq_of_eq p.walk hi hj (by omega)]

/-- Under `S.NoSingleNodeTooLong`, every minimal too-long path $W$ in $D_S$ has all of its timed
nodes and arcs captured by `constructTimeExpandedGraph S`. -/
theorem minimalTooLong_mem_constructTimeExpandedGraph_of_noSingleNodeTooLong {S : SNDSolution I}
    (hns : S.NoSingleNodeTooLong) {u v : V × K} {W : ArrowWalk S.dispatchGraph.AdjHom u v}
    (hW : S.IsMinimalTooLong W) :
    (∀ (i : ℕ) (hi : i ≤ W.length),
      I.walkTimedNode W i hi ∈ (constructTimeExpandedGraph S).verts) ∧
    (∀ (i : ℕ) (hi : i < W.length),
      (I.walkTimedNode W i hi.le, I.walkTimedNode W (i + 1) hi) ∈
        (constructTimeExpandedGraph S).arcs) := by
  let p : SNDInstance.PosWalk S.dispatchGraph :=
    ⟨u, v, W, hW.length_pos_of_noSingleNodeTooLong hns⟩
  exact ⟨fun i hi => (mem_constructTimeExpandedGraph_verts_iff S _).mpr
      ((mem_teVertices_iff S _).mpr ⟨p, hW, i, hi, rfl⟩),
    fun i hi => (mem_constructTimeExpandedGraph_arcs_iff S _ _).mpr
      ((teGraph_adj_iff S _ _).mpr ⟨p, hW, i, hi, rfl, rfl⟩)⟩

/-- Exact arc-examination count for the capacity recurrence: sum of in-degrees over
$V(D_\mathcal{W}^\uparrow)$ equals $|A(D_\mathcal{W}^\uparrow)|$. -/
theorem sum_candGraph_inDeg_eq_card_arcs (S : SNDSolution I) :
    ∑ w ∈ (constructCandidateGraph S).verts,
      (by classical
        exact ((constructCandidateGraph S).verts.filter (fun w' => (candGraph S).Adj w' w)).card) =
      (constructCandidateGraph S).arcs.card := by
  classical
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => (p.2, p.1))
    (fun ⟨w, w'⟩ hp => by
      simp only [Finset.mem_sigma, Finset.mem_filter] at hp
      exact (mem_constructCandidateGraph_arcs_iff S w' w).mpr hp.2.2)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
    (fun ⟨w', w⟩ he => by
      have h := (mem_constructCandidateGraph_arcs_iff S w' w).mp he
      exact ⟨⟨w, w'⟩, by
        simp only [Finset.mem_sigma, Finset.mem_filter, mem_constructCandidateGraph_verts_iff]
        exact ⟨(candGraph_adj_spec h).2.1, (candGraph_adj_spec h).1, h⟩, rfl⟩)

/-- Exact arc-examination count for the requirement recurrence: sum of out-degrees over
$V(D_\mathcal{W}^\uparrow)$ equals $|A(D_\mathcal{W}^\uparrow)|$. -/
theorem sum_candGraph_outDeg_eq_card_arcs (S : SNDSolution I) :
    ∑ w ∈ (constructCandidateGraph S).verts,
      (by classical
        exact ((constructCandidateGraph S).verts.filter (fun w' => (candGraph S).Adj w w')).card) =
      (constructCandidateGraph S).arcs.card := by
  classical
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => (p.1, p.2))
    (fun ⟨w, w'⟩ hp => by
      simp only [Finset.mem_sigma, Finset.mem_filter] at hp
      exact (mem_constructCandidateGraph_arcs_iff S w w').mpr hp.2.2)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
    (fun ⟨w, w'⟩ he => by
      have h := (mem_constructCandidateGraph_arcs_iff S w w').mp he
      exact ⟨⟨w, w'⟩, by
        simp only [Finset.mem_sigma, Finset.mem_filter, mem_constructCandidateGraph_verts_iff]
        exact ⟨(candGraph_adj_spec h).1, (candGraph_adj_spec h).2.1, h⟩, rfl⟩)

/-- Overall linear work bound for Algorithm 2 and Observation `cap-req-recurrences`:
$|V(D_\mathcal{W}^\uparrow)| + |A(D_\mathcal{W}^\uparrow)| \le |V(D_S)| + 2 |A(D_S)| \cdot H$. -/
theorem card_constructCandidateGraph_work_le (S : SNDSolution I) :
    (constructCandidateGraph S).verts.card + (constructCandidateGraph S).arcs.card ≤
      (dispatchVertsFinset S).card + 2 * ((dispatchArcsFinset S).card * I.horizon) := by
  have := card_constructCandidateGraph_verts_le S
  have := card_constructCandidateGraph_arcs_le S; omega

/-- Output size bounds for Algorithm 2. -/
theorem card_constructTimeExpandedGraph_le (S : SNDSolution I) :
    (constructTimeExpandedGraph S).arcs.card ≤ (dispatchArcsFinset S).card * I.horizon ∧
    (constructTimeExpandedGraph S).verts.card ≤ (constructCandidateGraph S).verts.card := by
  classical
  refine ⟨(Finset.card_le_card (Finset.filter_subset _ _)).trans
    (card_constructCandidateGraph_arcs_le S), Finset.card_le_card fun w hw =>
      (mem_constructCandidateGraph_verts_iff S w).mpr
        (teVertices_subset_candVertices S ((mem_constructTimeExpandedGraph_verts_iff S w).mp hw))⟩

/-! ### 6. Preprocessing Bounds ($t_{\max}$, $t_{\min}$) and SCC Condensation -/

/-- Latest real arrival time $t_{\max}(u) \in \mathbb{N} \cup \{\infty\}$ of any dispatch walk
ending at $u$. -/
noncomputable def tMax (S : SNDSolution I) (u : V × K) : ℕ∞ :=
  ⨆ (v : V × K) (W : ArrowWalk S.dispatchGraph.AdjHom v u) (_ : S.IsDispatchWalk W),
    (I.realArrivalTime W : ℕ∞)

lemma tMax_def (S : SNDSolution I) (u : V × K) :
    tMax S u = ⨆ (v : V × K) (W : ArrowWalk S.dispatchGraph.AdjHom v u)
      (_ : S.IsDispatchWalk W), (I.realArrivalTime W : ℕ∞) := by rfl

lemma realArrivalTime_le_tMax {S : SNDSolution I} {v u : V × K}
    (W : ArrowWalk S.dispatchGraph.AdjHom v u) (hW : S.IsDispatchWalk W) :
    (I.realArrivalTime W : ℕ∞) ≤ tMax S u := by
  rw [tMax_def]; exact le_iSup_of_le v (le_iSup₂_of_le W hW le_rfl)

lemma tMax_le_iff {S : SNDSolution I} {u : V × K} (b : ℕ∞) :
    tMax S u ≤ b ↔ ∀ (v : V × K) (W : ArrowWalk S.dispatchGraph.AdjHom v u),
      S.IsDispatchWalk W → (I.realArrivalTime W : ℕ∞) ≤ b := by
  rw [tMax_def]; simp only [iSup_le_iff]

private lemma exists_realArrivalTime_eq_of_tMax_eq_coe {S : SNDSolution I} {u : V × K}
    (hu : u ∈ S.dispatchVertices) {m : ℕ} (hm : tMax S u = (m : ℕ∞)) :
    ∃ (v : V × K) (W : ArrowWalk S.dispatchGraph.AdjHom v u),
      S.IsDispatchWalk W ∧ I.realArrivalTime W = m := by
  cases m with
  | zero =>
    have hnil : S.IsDispatchWalk (ArrowWalk.nil (Q := S.dispatchGraph.AdjHom) u) :=
      (S.isDispatchWalk_iff _).mpr hu
    have hle := realArrivalTime_le_tMax (ArrowWalk.nil u) hnil
    rw [hm, Nat.cast_le] at hle; exact ⟨u, ArrowWalk.nil u, hnil, Nat.le_zero.mp hle⟩
  | succ m' =>
    by_contra hno; push Not at hno
    have hbound : tMax S u ≤ (m' : ℕ∞) := (tMax_le_iff _).mpr fun v W hW => by
      have hle := realArrivalTime_le_tMax W hW; rw [hm, Nat.cast_le] at hle
      have := hno v W hW; exact Nat.cast_le.mpr (by omega)
    rw [hm, Nat.cast_le] at hbound; omega

/-- Earliest required arrival time $t_{\min}(u) \in \mathbb{Z} \cup \{-\infty\}$ for a walk at $u$
to be extendable into a too-long path. -/
noncomputable def tMin (S : SNDSolution I) (u : V × K) : WithBot ℤ := by
  classical
  let vals : Set ℤ := {z | ∃ (v : V × K) (W : ArrowWalk S.dispatchGraph.AdjHom u v),
    S.IsDispatchWalk W ∧ z = I.ldt v.2 v.1 - (I.walkDuration W : ℤ)}
  exact if h : ∃ m : ℤ, m ∈ vals ∧ ∀ z ∈ vals, m ≤ z then (h.choose : WithBot ℤ) else ⊥

lemma tMin_le_of_walk {S : SNDSolution I} {u v : V × K}
    (W : ArrowWalk S.dispatchGraph.AdjHom u v) (hW : S.IsDispatchWalk W) :
    tMin S u ≤ ((I.ldt v.2 v.1 - (I.walkDuration W : ℤ)) : WithBot ℤ) := by
  classical
  unfold tMin; dsimp only; split_ifs with h
  · exact WithBot.coe_le_coe.mpr (h.choose_spec.2 _ ⟨v, W, hW, rfl⟩)
  · exact bot_le

lemma le_tMin_iff {S : SNDSolution I} {u : V × K} (hu : u ∈ S.dispatchVertices) (k : ℤ) :
    (k : WithBot ℤ) ≤ tMin S u ↔ ∀ (v : V × K) (W : ArrowWalk S.dispatchGraph.AdjHom u v),
      S.IsDispatchWalk W → k ≤ I.ldt v.2 v.1 - (I.walkDuration W : ℤ) := by
  classical
  refine ⟨fun hle v W hW => WithBot.coe_le_coe.mp (le_trans hle (tMin_le_of_walk W hW)),
    fun hall => ?_⟩
  let vals : Set ℤ := {z | ∃ (v : V × K) (W : ArrowWalk S.dispatchGraph.AdjHom u v),
    S.IsDispatchWalk W ∧ z = I.ldt v.2 v.1 - (I.walkDuration W : ℤ)}
  have hbdd : ∀ z : ℤ, z ∈ vals → k ≤ z := fun z ⟨v, W, hW, hz⟩ => hz ▸ hall v W hW
  obtain ⟨m, hm_mem, hm_le⟩ := Int.exists_least_of_bdd ⟨k, hbdd⟩
    ⟨I.ldt u.2 u.1, u, ArrowWalk.nil u, (S.isDispatchWalk_iff _).mpr hu, by simp⟩
  unfold tMin; dsimp only; split_ifs with h
  · exact WithBot.coe_le_coe.mpr (hbdd _ h.choose_spec.1)
  · exact absurd ⟨m, hm_mem, hm_le⟩ h

lemma tMin_eq_bot_iff {S : SNDSolution I} {u : V × K} (hu : u ∈ S.dispatchVertices) :
    tMin S u = ⊥ ↔ ∀ M : ℤ, ∃ (v : V × K) (W : ArrowWalk S.dispatchGraph.AdjHom u v),
      S.IsDispatchWalk W ∧ I.ldt v.2 v.1 - (I.walkDuration W : ℤ) < M := by
  constructor
  · intro hbot M; by_contra hno; push Not at hno
    have hle := (le_tMin_iff hu M).mpr hno; rw [hbot] at hle
    exact WithBot.coe_ne_bot (le_bot_iff.mp hle)
  · intro hunb; cases htm : tMin S u with
    | bot => rfl
    | coe k =>
      obtain ⟨v, W, hW, hlt⟩ := hunb k
      have hle := tMin_le_of_walk W hW; rw [htm, WithBot.coe_le_coe] at hle; omega

/-- Extended-integer comparison $a \le b$ between `a : ℕ∞` ($\mathbb{N} \cup \{+\infty\}$) and
`b : WithBot ℤ` ($\mathbb{Z} \cup \{-\infty\}$). -/
def extendedLe (a : ℕ∞) (b : WithBot ℤ) : Prop :=
  match a, b with | (m : ℕ), (n : ℤ) => (m : ℤ) ≤ n | _, _ => False

@[simp] lemma extendedLe_coe_coe (m : ℕ) (n : ℤ) :
    extendedLe (m : ℕ∞) (n : WithBot ℤ) ↔ (m : ℤ) ≤ n := by rfl

@[simp] lemma extendedLe_top_left (b : WithBot ℤ) : extendedLe ⊤ b ↔ False := by cases b <;> rfl

@[simp] lemma extendedLe_bot_right (a : ℕ∞) : extendedLe a ⊥ ↔ False := by cases a <;> rfl

/-- Exact walk-level characterisation of $t_{\max}(u) \le t_{\min}(u)$ for $u \in V(D_S)$. -/
theorem extendedLe_tMax_tMin_iff {S : SNDSolution I} {u : V × K} (hu : u ∈ S.dispatchVertices) :
    extendedLe (tMax S u) (tMin S u) ↔
      ∀ (v₁ v₂ : V × K) (W₁ : ArrowWalk S.dispatchGraph.AdjHom v₁ u)
        (W₂ : ArrowWalk S.dispatchGraph.AdjHom u v₂),
        S.IsDispatchWalk W₁ → S.IsDispatchWalk W₂ →
        (I.realArrivalTime W₁ : ℤ) ≤ I.ldt v₂.2 v₂.1 - (I.walkDuration W₂ : ℤ) := by
  have hnil : S.IsDispatchWalk (ArrowWalk.nil (Q := S.dispatchGraph.AdjHom) u) :=
    (S.isDispatchWalk_iff _).mpr hu
  constructor
  · intro hle v₁ v₂ W₁ W₂ hW₁ hW₂
    cases h1 : tMax S u with
    | top => rw [h1] at hle; exact False.elim ((extendedLe_top_left _).mp hle)
    | coe m =>
      cases h2 : tMin S u with
      | bot => rw [h2] at hle; exact False.elim ((extendedLe_bot_right _).mp hle)
      | coe n =>
        rw [h1, h2] at hle; have hmn : (m : ℤ) ≤ n := hle
        have hm : I.realArrivalTime W₁ ≤ m := Nat.cast_le.mp (h1 ▸ realArrivalTime_le_tMax W₁ hW₁)
        have hn : n ≤ I.ldt v₂.2 v₂.1 - (I.walkDuration W₂ : ℤ) :=
          WithBot.coe_le_coe.mp (h2 ▸ tMin_le_of_walk W₂ hW₂)
        omega
  · intro hall
    have h0 := hall u u (ArrowWalk.nil u) (ArrowWalk.nil u) hnil hnil
    simp only [SNDInstance.realArrivalTime_nil, SNDInstance.walkDuration_nil, Nat.cast_zero,
      sub_zero] at h0
    have hne_top : tMax S u ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top (I.ldt u.2 u.1).toNat) <|
        (tMax_le_iff ((I.ldt u.2 u.1).toNat : ℕ∞)).mpr fun v₁ W₁ hW₁ => by
          have h1 := hall v₁ u W₁ (ArrowWalk.nil u) hW₁ hnil
          simp only [SNDInstance.walkDuration_nil, Nat.cast_zero, sub_zero] at h1
          exact Nat.cast_le.mpr (by omega)
    cases h1 : tMax S u with
    | top => exact absurd h1 hne_top
    | coe m =>
      obtain ⟨v₁, W₁, hW₁, hm_eq⟩ := exists_realArrivalTime_eq_of_tMax_eq_coe hu h1
      have hmin_ge : ((m : ℤ) : WithBot ℤ) ≤ tMin S u :=
        (le_tMin_iff hu m).mpr fun v₂ W₂ hW₂ => hm_eq ▸ hall v₁ v₂ W₁ W₂ hW₁ hW₂
      cases h2 : tMin S u with
      | bot => rw [h2] at hmin_ge; exact absurd (le_bot_iff.mp hmin_ge) WithBot.coe_ne_bot
      | coe n => rw [h2, WithBot.coe_le_coe] at hmin_ge; exact hmin_ge

/-- Preprocessing pruning soundness: if $t_{\max}(u) \le t_{\min}(u)$, then $u$ cannot lie on any
too-long path in $D_S$. -/
theorem not_isTooLong_of_mem_of_tMax_le_tMin {S : SNDSolution I} {u : V × K}
    (hu : u ∈ S.dispatchVertices) (hle : extendedLe (tMax S u) (tMin S u))
    {v₁ v₂ : V × K} {W : ArrowWalk S.dispatchGraph.AdjHom v₁ v₂}
    (hW : S.IsDispatchWalk W) (hmem : u ∈ W.vertices) : ¬ I.IsTooLong W := by
  obtain ⟨W₁, W₂, rfl⟩ := exists_split_of_mem_vertices W hmem
  have hW₁ : S.IsDispatchWalk W₁ := (S.isDispatchWalk_iff W₁).mpr ((S.isDispatchWalk_iff _).mp hW)
  have h12 := (extendedLe_tMax_tMin_iff hu).mp hle v₁ v₂ W₁ W₂ hW₁ ((S.isDispatchWalk_iff _).mpr hu)
  rw [SNDInstance.isTooLong_iff, I.realArrivalTime_comp]; omega

/-- The condensation graph of $D_S$ is acyclic (`Digraph.isAcyclic_condensation`). -/
theorem dispatchGraph_condensation_isAcyclic (S : SNDSolution I) :
    S.dispatchGraph.condensation.IsAcyclic := S.dispatchGraph.isAcyclic_condensation

lemma exists_cycle_at_of_scc_cycle {S : SNDSolution I} {u v : V × K}
    (hscc : @Quiver.StronglyConnectedComponent.mk (V × K) ⟨S.dispatchGraph.AdjHom⟩ v =
      @Quiver.StronglyConnectedComponent.mk (V × K) ⟨S.dispatchGraph.AdjHom⟩ u)
    (cy : ArrowWalk S.dispatchGraph.AdjHom v v) (hcy : 0 < cy.length) :
    ∃ cy' : ArrowWalk S.dispatchGraph.AdjHom u u, 0 < cy'.length := by
  have heq := (Digraph.stronglyConnectedComponent_mk_eq_mk_iff (D := S.dispatchGraph)).mp hscc
  obtain ⟨p⟩ := exists_walk_of_reflTransGen heq.2; obtain ⟨q⟩ := exists_walk_of_reflTransGen heq.1
  exact ⟨p.comp (cy.comp q), by rw [arrowWalk_length_comp, arrowWalk_length_comp]; omega⟩

/-- A vertex in a strongly connected component of $D_S$ containing a directed cycle satisfies
$t_{\max}(u) = \infty$. -/
theorem tMax_eq_top_of_scc_cycle {S : SNDSolution I} {u v : V × K} (hu : u ∈ S.dispatchVertices)
    (hscc : @Quiver.StronglyConnectedComponent.mk (V × K) ⟨S.dispatchGraph.AdjHom⟩ v =
      @Quiver.StronglyConnectedComponent.mk (V × K) ⟨S.dispatchGraph.AdjHom⟩ u)
    (cy : ArrowWalk S.dispatchGraph.AdjHom v v) (hcy : 0 < cy.length) : tMax S u = ⊤ := by
  obtain ⟨cy', hcy'⟩ := exists_cycle_at_of_scc_cycle hscc cy hcy
  have hdur := walkDuration_pos_of_length_pos cy' hcy'
  rw [eq_top_iff]; refine le_of_forall_lt fun x hx => ?_; lift x to ℕ using hx.ne
  have hreal : x < I.realArrivalTime (walkPow cy' (x + 1)) := by
    rw [I.realArrivalTime_eq_edt_add_walkDuration, walkDuration_walkPow]
    have := Nat.le_mul_of_pos_right (x + 1) hdur; omega
  exact lt_of_lt_of_le (Nat.cast_lt.mpr hreal)
    (realArrivalTime_le_tMax _ ((S.isDispatchWalk_iff _).mpr hu))

/-- A vertex in a strongly connected component of $D_S$ containing a directed cycle satisfies
$t_{\min}(u) = -\infty$. -/
theorem tMin_eq_bot_of_scc_cycle {S : SNDSolution I} {u v : V × K} (hu : u ∈ S.dispatchVertices)
    (hscc : @Quiver.StronglyConnectedComponent.mk (V × K) ⟨S.dispatchGraph.AdjHom⟩ v =
      @Quiver.StronglyConnectedComponent.mk (V × K) ⟨S.dispatchGraph.AdjHom⟩ u)
    (cy : ArrowWalk S.dispatchGraph.AdjHom v v) (hcy : 0 < cy.length) : tMin S u = ⊥ := by
  obtain ⟨cy', hcy'⟩ := exists_cycle_at_of_scc_cycle hscc cy hcy
  have hdur := walkDuration_pos_of_length_pos cy' hcy'
  rw [tMin_eq_bot_iff hu]; intro M
  refine ⟨u, walkPow cy' ((I.ldt u.2 u.1 - M).toNat + 1), (S.isDispatchWalk_iff _).mpr hu, ?_⟩
  rw [walkDuration_walkPow]
  have := Nat.le_mul_of_pos_right ((I.ldt u.2 u.1 - M).toNat + 1) hdur; omega

/-- Every node $u \in V(D_S)$ belonging to a strongly connected component of $D_S$ containing a
directed cycle lies on a too-long path in $D_S$. -/
theorem exists_tooLong_of_scc_cycle {S : SNDSolution I} {u v : V × K} (hu : u ∈ S.dispatchVertices)
    (hscc : @Quiver.StronglyConnectedComponent.mk (V × K) ⟨S.dispatchGraph.AdjHom⟩ v =
      @Quiver.StronglyConnectedComponent.mk (V × K) ⟨S.dispatchGraph.AdjHom⟩ u)
    (cy : ArrowWalk S.dispatchGraph.AdjHom v v) (hcy : 0 < cy.length) :
    ∃ W : ArrowWalk S.dispatchGraph.AdjHom u u,
      S.IsDispatchWalk W ∧ u ∈ W.vertices ∧ I.IsTooLong W := by
  obtain ⟨cy', hcy'⟩ := exists_cycle_at_of_scc_cycle hscc cy hcy
  have hdur := walkDuration_pos_of_length_pos cy' hcy'
  refine ⟨walkPow cy' I.horizon, (S.isDispatchWalk_iff _).mpr hu,
    by rw [ArrowWalk.vertices_eq_cons_map_target_arrows]; exact List.mem_cons_self, ?_⟩
  rw [SNDInstance.isTooLong_iff, I.realArrivalTime_eq_edt_add_walkDuration, walkDuration_walkPow]
  have := Nat.le_mul_of_pos_right I.horizon hdur; have := I.ldt_lt_horizon u.2 u.1; omega

/-- Cyclic SCC membership in $D_S$ is equivalent to `TransGen S.dispatchGraph.Adj u u`. -/
theorem exists_scc_cycle_iff_transGen_self {S : SNDSolution I} (u : V × K) :
    (∃ (v : V × K) (cy : ArrowWalk S.dispatchGraph.AdjHom v v),
      @Quiver.StronglyConnectedComponent.mk (V × K) ⟨S.dispatchGraph.AdjHom⟩ v =
        @Quiver.StronglyConnectedComponent.mk (V × K) ⟨S.dispatchGraph.AdjHom⟩ u ∧
      0 < cy.length) ↔ Relation.TransGen S.dispatchGraph.Adj u u := by
  refine ⟨fun ⟨_, cy, hscc, hcy⟩ => ?_, fun htg => ?_⟩
  · obtain ⟨cy', hcy'⟩ := exists_cycle_at_of_scc_cycle hscc cy hcy
    exact transGen_of_pos_walk cy' hcy'
  · obtain ⟨cy, hcy⟩ := exists_pos_walk_of_transGen htg; exact ⟨u, cy, rfl, hcy⟩

/-- Forward propagation recurrence for $t_{\max}(u)$ on $D_S$. -/
theorem tMax_recurrence {S : SNDSolution I} {u : V × K} (hu : u ∈ S.dispatchVertices) :
    tMax S u =
      max (I.edt u.2 u.1 : ℕ∞)
        (⨆ (u' : V × K) (_ : u' ∈ S.dispatchGraph.inNeighborSet u),
          tMax S u' + (I.travelTime u'.1 u.1 : ℕ∞)) := by
  refine le_antisymm ?_ ?_
  · rw [tMax_le_iff]; intro v W hW; cases W with
    | nil => rw [I.realArrivalTime_nil]; exact le_max_left _ _
    | cons Q e =>
      rename_i u'
      have hmem : u' ∈ S.dispatchGraph.inNeighborSet u := by
        rw [Digraph.inNeighborSet_def]; exact e.down
      have hQ : S.IsDispatchWalk Q := (S.isDispatchWalk_iff Q).mpr ((S.isDispatchWalk_iff _).mp hW)
      rw [I.realArrivalTime_cons, Nat.cast_add]
      exact le_trans (add_le_add (realArrivalTime_le_tMax Q hQ) le_rfl)
        (le_trans (le_iSup₂_of_le u' hmem le_rfl) (le_max_right _ _))
  · refine max_le ?_ (iSup₂_le fun u' hu' => ?_)
    · have h := realArrivalTime_le_tMax (ArrowWalk.nil (Q := S.dispatchGraph.AdjHom) u)
        ((S.isDispatchWalk_iff _).mpr hu); rwa [I.realArrivalTime_nil] at h
    · have hadj : S.dispatchGraph.Adj u' u := by rwa [Digraph.inNeighborSet_def] at hu'
      cases ht : tMax S u' with
      | top =>
        rw [top_add]; refine le_of_forall_lt fun x hx => ?_; lift x to ℕ using hx.ne
        by_contra hnot
        have hle' : tMax S u' ≤ (x : ℕ∞) := (tMax_le_iff _).mpr fun v Q hQ => by
          have h1 := (tMax_le_iff _).mp (le_of_not_gt hnot) v (Q.cons ⟨hadj⟩)
            ((S.isDispatchWalk_iff _).mpr ((S.isDispatchWalk_iff Q).mp hQ))
          rw [I.realArrivalTime_cons, Nat.cast_le] at h1; exact Nat.cast_le.mpr (by omega)
        rw [ht] at hle'; exact ENat.natCast_ne_top x (le_antisymm le_top hle')
      | coe m =>
        obtain ⟨v, Q, hQ, hm_eq⟩ :=
          exists_realArrivalTime_eq_of_tMax_eq_coe (S.dispatchGraph_adj_mem_left hadj) ht
        have hstep := realArrivalTime_le_tMax (Q.cons ⟨hadj⟩)
          ((S.isDispatchWalk_iff _).mpr ((S.isDispatchWalk_iff Q).mp hQ))
        rw [I.realArrivalTime_cons, hm_eq, Nat.cast_add] at hstep; exact hstep

end Papers.arxiv_2609_39269
