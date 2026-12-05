module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaojun Chen, Yaokun Feng, Hui
   Lei, Jifu Lin, Zijian Ren, Xiaolin Wang, Ruilin Zheng, "An asymptotically tight bound on
   oriented diameter", arXiv:2610.09648, https://arxiv.org/abs/2610.09648v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09648.Setup
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph
public import TauCeti.Combinatorics.Graph.Orientation.StronglyConnected

/-!
# Cycle-Union Central Subgraph and Strong Orientation (`arXiv:2610.09648`)

This module formalizes `AlignedTrees` and constructs the cycle-union central subgraph `coreGraph`
and its strong orientation `coreOrient` used in Section 2 and
Section 5 of Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng, *"An
asymptotically tight bound on oriented diameter"* (`arXiv:2610.09648`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_09648.DirectedSteps`: ordered edge-step predicate along a multigraph walk.
* `Papers.arxiv_2610_09648.AlignedTrees`: shared aligned-tree structure `(Q, parentX, parentY,
  rankY)` with `qSeg`, `xIdx`, `xWalk`, `yIdx`, `yWalk`, `crossPath`, `cycleWalk`, `coreGraph`,
  `qMinIdx`, `qMaxIdx`, `qSpan`, `IsCoreStep`, and `coreOrient`.
* `Papers.arxiv_2610_09648.outsideComponent_subset_partX_or_partY`: outside components and
  their attachments lie in a single part.

## Source correspondence

* `new.tex`, Section 2 (`\label{lem:central-core}`, lines 77–109)
  and Section 5 (`\label{lem:rebuilt-core}`, lines 501–505).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_09648

open Graph
open scoped Graph Sym2

/-- Ordered edge-step predicate along a multigraph walk `w : G.Walk u v`. -/
@[expose] def DirectedSteps {α β : Type*} {G : Graph α β} (R : β → α → α → Prop) :
    ∀ {u v : α}, G.Walk u v → Prop
  | _, _, .nil => True
  | _, _, .cons' x y _ e _ q => R e x y ∧ DirectedSteps R q

section DirectedWalkSteps
variable {α β : Type*} {G H : Graph α β}

@[simp] lemma directedSteps_nil (R : β → α → α → Prop) (x : α) :
    DirectedSteps R (Walk.nil : G.Walk x x) := True.intro

@[simp] lemma directedSteps_cons (R : β → α → α → Prop) {x y z : α} {e : β}
    (h : G.IsLink e x y) (q : G.Walk y z) :
    DirectedSteps R (Walk.cons e h q) ↔ R e x y ∧ DirectedSteps R q := Iff.rfl

@[simp] lemma directedSteps_toWalk (R : β → α → α → Prop) {x y : α} {e : β} (h : G.IsLink e x y) :
    DirectedSteps R h.toWalk ↔ R e x y := by simp [IsLink.toWalk_eq_cons]

@[simp] lemma directedSteps_copy (R : β → α → α → Prop) {x y x' y' : α} (p : G.Walk x y)
    (hx : x = x') (hy : y = y') : DirectedSteps R (p.copy hx hy) ↔ DirectedSteps R p := by
  subst hx; subst hy; rw [Walk.copy_rfl_rfl]

@[simp] lemma directedSteps_append (R : β → α → α → Prop) {x y z : α} (p : G.Walk x y)
    (q : G.Walk y z) : DirectedSteps R (p.append q) ↔ DirectedSteps R p ∧ DirectedSteps R q := by
  induction p with | nil => simp | cons _ _ _ ih => simp [ih, and_assoc]

@[simp] lemma directedSteps_reverse (R : β → α → α → Prop) {x y : α} (p : G.Walk x y) :
    DirectedSteps R p.reverse ↔ DirectedSteps (fun e a b ↦ R e b a) p := by
  induction p with
  | nil => simp
  | cons _ _ _ ih =>
    rw [Walk.reverse_cons, directedSteps_append, ih, directedSteps_toWalk, directedSteps_cons]
    tauto

lemma directedSteps_mono {R₁ R₂ : β → α → α → Prop} (hR : ∀ e a b, R₁ e a b → R₂ e a b)
    {x y : α} {p : G.Walk x y} (hp : DirectedSteps R₁ p) : DirectedSteps R₂ p := by
  induction p with | nil => trivial | @cons a b _ e _ _ ih => exact ⟨hR e a b hp.1, ih hp.2⟩

lemma directedSteps_takeUntil [DecidableEq α] {R : β → α → α → Prop} {x y a : α} {p : G.Walk x y}
    (hp : DirectedSteps R p) (ha : a ∈ p.support) : DirectedSteps R (p.takeUntil a ha) :=
  ((directedSteps_append R _ _).mp (Walk.takeUntil_append_dropUntil p ha ▸ hp)).1

lemma directedSteps_dropUntil [DecidableEq α] {R : β → α → α → Prop} {x y a : α} {p : G.Walk x y}
    (hp : DirectedSteps R p) (ha : a ∈ p.support) : DirectedSteps R (p.dropUntil a ha) :=
  ((directedSteps_append R _ _).mp (Walk.takeUntil_append_dropUntil p ha ▸ hp)).2

lemma length_of_directedSteps_add_one {f : α → ℕ} {x y : α} {p : G.Walk x y}
    (hp : DirectedSteps (fun _ a b ↦ f a + 1 = f b) p) : f x + p.length = f y := by
  induction p with
  | nil => simp
  | cons _ _ _ ih => rw [Walk.length_cons]; have := hp.1; have := ih hp.2; omega

lemma mem_edges_of_directedSteps {R : β → α → α → Prop} {x y : α} {p : G.Walk x y}
    (hp : DirectedSteps R p) {e : β} (he : e ∈ p.edges) : ∃ a b, G.IsLink e a b ∧ R e a b := by
  induction p with
  | nil => simp at he
  | @cons a b _ _ h _ ih =>
    rw [Walk.edges_cons] at he
    exact (List.mem_cons.mp he).elim (fun h1 ↦ ⟨a, b, h1 ▸ h, h1 ▸ hp.1⟩) (ih hp.2)

@[simp] lemma directedSteps_transfer (R : β → α → α → Prop) (hHG : H ≤ G) {x y : α}
    (p : G.Walk x y) (hp : ∀ e, e ∈ p.edges → e ∈ E(H)) :
    DirectedSteps R (p.transfer hHG hp) ↔ DirectedSteps R p := by
  induction p with
  | nil => simp
  | cons _ _ _ ih => rw [Walk.transfer_cons, directedSteps_cons, directedSteps_cons, ih]

lemma followsOrientation_of_directedSteps {R : β → α → α → Prop} {o : G.Orientation}
    (ho : ∀ (e : E(G)) a b, R e.1 a b → (o.tail e : α) = a ∧ (o.head e : α) = b)
    {x y : α} {p : G.Walk x y} (hp : DirectedSteps R p) : p.FollowsOrientation o := by
  induction p with
  | nil => exact Walk.followsOrientation_nil _
  | @cons a b _ e h _ ih =>
    rw [Walk.followsOrientation_cons]
    exact ⟨(ho ⟨e, h.edge_mem⟩ a b hp.1).1, (ho ⟨e, h.edge_mem⟩ a b hp.1).2, ih hp.2⟩

lemma directedSteps_of_followsOrientation {R : β → α → α → Prop} {o : G.Orientation}
    (ho : ∀ e : E(G), R e.1 (o.tail e : α) (o.head e : α))
    {x y : α} {p : G.Walk x y} (hp : p.FollowsOrientation o) : DirectedSteps R p := by
  induction p with
  | nil => trivial
  | @cons _ _ _ e h _ ih =>
    rw [Walk.followsOrientation_cons] at hp
    have hstep := ho ⟨e, h.edge_mem⟩; rw [hp.1, hp.2.1] at hstep; exact ⟨hstep, ih hp.2.2⟩

end DirectedWalkSteps

private lemma notMem_partY_iff {V : Type*} {G : SimpleGraph V} {p q v : V} :
    v ∉ partY G p q ↔ v ∈ partX G p q := by rw [← notMem_partX_iff, not_not]

private lemma disjoint_partX_partY {V : Type*} {G : SimpleGraph V} {p q v : V}
    (hx : v ∈ partX G p q) (hy : v ∈ partY G p q) : False := (notMem_partX_iff.mpr hy) hx

private lemma exists_cross_isLink_of_walk {V β : Type*} {G : SimpleGraph V} {K : Graph V β}
    {p q a b : V} (w : K.Walk a b) (ha : a ∈ partX G p q) (hb : b ∈ partY G p q) :
    ∃ e x y, K.IsLink e x y ∧ x ∈ partX G p q ∧ y ∈ partY G p q := by
  induction w with
  | nil => exact (disjoint_partX_partY ha hb).elim
  | @cons u v _ e h _ ih =>
    by_cases hv : v ∈ partX G p q
    · exact ih hv hb
    · exact ⟨e, u, v, h, ha, notMem_partX_iff.mp hv⟩

private lemma mem_support_append_of_right {α β : Type*} {K : Graph α β} {a b c z : α}
    {p : K.Walk a b} {q : K.Walk b c} (hz : z ∈ q.support) : z ∈ (p.append q).support := by
  rw [Walk.support_append, List.mem_append]
  exact (q.mem_support_iff.mp hz).elim (fun h ↦ Or.inl (h ▸ p.end_mem_support)) Or.inr

/-- Edge-link helper converting `G.Adj u v` to `(Graph.ofSimpleGraph G).IsLink s(u, v) u v`. -/
lemma isLink_of_adj {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (Graph.ofSimpleGraph G).IsLink s(u, v) u v := by simp [Graph.ofSimpleGraph_isLink, h]

/-- Shared aligned-tree structure `(Q, parentX, parentY, rankY)` used to construct the
cycle-union central subgraph and its strong orientation. -/
structure AlignedTrees {V : Type*} (G : SimpleGraph V) where
  /-- Center vertex `p`. -/ p : V
  /-- Target endpoint `q` of `Q` (`G.dist p q = radNat G`). -/ q : V
  /-- Connectedness of `G`. -/ hG : G.Connected
  /-- Bridgelessness of `G`. -/ hbridge : ∀ e, ¬ G.IsBridge e
  /-- Standing positive-diameter condition `1 ≤ G.diam`. -/ hd : 1 ≤ G.diam
  /-- Standing even-diameter condition `1 ≤ t`. -/
  heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)
  /-- Farthest-vertex condition `G.dist p q = radNat G`. -/ hpq : G.dist p q = radNat G
  /-- Chosen shortest `p`–`q` path `Q`. -/ Q : G.Walk p q
  /-- Geodesic length condition `Q.length = radNat G`. -/ hQ : Q.length = radNat G
  /-- `X`-side parent map towards `p`. -/ parentX : V → V
  /-- `Y`-side tree parent map towards `q`. -/ parentY : V → V
  /-- `Y`-side tree distance/rank towards `q`. -/ rankY : V → ℕ
  /-- Every non-root `x ∈ X` steps to an adjacent vertex in `X` closer to `p`. -/
  parentX_step : ∀ x, x ∈ partX G p q → x ≠ p →
    G.Adj x (parentX x) ∧ G.dist p (parentX x) + 1 = G.dist p x ∧ parentX x ∈ partX G p q
  /-- Along `Q ∩ X`, `parentX` steps backwards along `Q` towards `p`. -/
  parentX_getVert : ∀ i < critIdx G.diam (radNat G), parentX (Q.getVert (i + 1)) = Q.getVert i
  /-- Root rank `rankY q = 0`. -/ rankY_q : rankY q = 0
  /-- Every non-root `y ∈ Y` steps to an adjacent vertex in `Y` of smaller `rankY`. -/
  parentY_step : ∀ y, y ∈ partY G p q → y ≠ q →
    G.Adj y (parentY y) ∧ rankY (parentY y) + 1 = rankY y ∧ parentY y ∈ partY G p q
  /-- Along `Q ∩ Y`, `parentY` steps forwards along `Q` towards `q`. -/
  parentY_getVert : ∀ i, critIdx G.diam (radNat G) + 1 ≤ i → i < radNat G →
    parentY (Q.getVert i) = Q.getVert (i + 1)
  /-- Along `Q ∩ Y`, `rankY (Q_i) = radNat G - i`. -/
  rankY_getVert : ∀ i, critIdx G.diam (radNat G) + 1 ≤ i → i ≤ radNat G →
    rankY (Q.getVert i) = radNat G - i

namespace AlignedTrees

variable {V : Type*} {G : SimpleGraph V}

/-- Critical index `c = t - 1 + ε` on `T.Q`. -/
@[expose] noncomputable def c (_T : AlignedTrees G) : ℕ := critIdx G.diam (radNat G)

lemma c_def (T : AlignedTrees G) : T.c = critIdx G.diam (radNat G) := rfl

private noncomputable def qSegAux (T : AlignedTrees G) (a : ℕ) : ∀ k : ℕ, a + k ≤ radNat G →
    (Graph.ofSimpleGraph G).Walk (T.Q.getVert a) (T.Q.getVert (a + k))
  | 0, _ => .nil
  | k + 1, hk => (T.qSegAux a k (by omega)).append
      (isLink_of_adj (T.Q.adj_getVert_succ (by rw [T.hQ]; omega))).toWalk

private noncomputable def qIdxOf? (T : AlignedTrees G) (v : V) : Option ℕ := by
  classical
  exact if h : ∃ i ≤ radNat G, T.Q.getVert i = v then some (Classical.choose h) else none

private noncomputable def treeIdxAux (T : AlignedTrees G) (par : V → V) : ℕ → V → ℕ
  | 0, v => (T.qIdxOf? v).getD 0
  | d + 1, v => match T.qIdxOf? v with | some i => i | none => T.treeIdxAux par d (par v)

section
variable (T : AlignedTrees G)

/-- The unique critical crossing edge `s(Q_c, Q_{c+1})` on `T.Q`. -/
@[expose] noncomputable def criticalEdge : Sym2 V := s(T.Q.getVert T.c, T.Q.getVert (T.c + 1))

lemma criticalEdge_def : T.criticalEdge = s(T.Q.getVert T.c, T.Q.getVert (T.c + 1)) := rfl

/-- Noncritical crossing pair `(x, y)` with `x ∈ X`, `y ∈ Y`, `G.Adj x y`, and `s(x, y) ≠ e_c`. -/
@[expose] def IsNoncritCross (x y : V) : Prop :=
  x ∈ partX G T.p T.q ∧ y ∈ partY G T.p T.q ∧ G.Adj x y ∧ s(x, y) ≠ T.criticalEdge

@[simp] lemma isNoncritCross_iff (x y : V) : T.IsNoncritCross x y ↔
    x ∈ partX G T.p T.q ∧ y ∈ partY G T.p T.q ∧ G.Adj x y ∧ s(x, y) ≠ T.criticalEdge := Iff.rfl

lemma getVert_inj {i j : ℕ} (hi : i ≤ radNat G) (hj : j ≤ radNat G)
    (heq : T.Q.getVert i = T.Q.getVert j) : i = j := by
  have hpth : T.Q.IsPath := T.Q.isPath_of_length_eq_dist (T.hQ.trans T.hpq.symm)
  rw [T.Q.getVert_eq_support_getElem (T.hQ.symm ▸ hi),
    T.Q.getVert_eq_support_getElem (T.hQ.symm ▸ hj)] at heq
  exact (hpth.support_nodup.getElem_inj_iff (i := i) (j := j)).mp heq

lemma mem_support_Q_iff (u : V) : u ∈ T.Q.support ↔ ∃ i ≤ radNat G, T.Q.getVert i = u := by
  refine ⟨fun hu ↦ ?_, fun ⟨i, _, hi⟩ ↦ hi ▸ T.Q.getVert_mem_support i⟩; classical
  have := List.idxOf_lt_length_of_mem hu; have := T.Q.length_support; have := T.hQ
  exact ⟨T.Q.support.idxOf u, by omega, T.Q.getVert_support_idxOf hu⟩

/-- Geodesic chord-freeness across `(X, Y)`: only `(Q_c, Q_{c+1})` is adjacent across `c`. -/
theorem adj_getVert_eq_crit_of_cross {i j : ℕ} (hi : i ≤ T.c) (hjc : T.c + 1 ≤ j)
    (hjr : j ≤ radNat G) (hadj : G.Adj (T.Q.getVert i) (T.Q.getVert j)) :
    i = T.c ∧ j = T.c + 1 := by
  have hdist := dist_getVert_getVert_of_geodesic T.hG (T.hQ.trans T.hpq.symm)
    (by omega : i ≤ j) (T.hQ.symm ▸ hjr)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at hdist; omega

private lemma qSegAux_props (a k : ℕ) (hk : a + k ≤ radNat G) :
    (T.qSegAux a k hk).length = k ∧
    (T.qSegAux a k hk).support = (List.range (k + 1)).map (fun j ↦ T.Q.getVert (a + j)) ∧
    (T.qSegAux a k hk).edges =
      (List.range k).map (fun j ↦ s(T.Q.getVert (a + j), T.Q.getVert (a + j + 1))) ∧
    DirectedSteps
      (fun e u v ↦ ∃ j < radNat G, u = T.Q.getVert j ∧ v = T.Q.getVert (j + 1) ∧ e = s(u, v))
      (T.qSegAux a k hk) := by
  induction k with
  | zero => simp [qSegAux]
  | succ k ih =>
    obtain ⟨hl, hs, he, hd⟩ := ih (by omega)
    refine ⟨by simp [qSegAux, hl], ?_, ?_, ?_⟩
    · rw [qSegAux, Walk.support_append, hs, List.range_succ (n := k + 1), List.map_append]
      simp [IsLink.toWalk_eq_cons, Nat.add_assoc]
    · rw [qSegAux, Walk.edges_append, he, List.range_succ (n := k), List.map_append]
      simp [IsLink.toWalk_eq_cons, Nat.add_assoc]
    · rw [qSegAux, directedSteps_append, directedSteps_toWalk]
      exact ⟨hd, ⟨a + k, by omega, rfl, rfl, rfl⟩⟩

/-- Subpath segment along `Q` from `Q_a` to `Q_b` (`a ≤ b ≤ radNat G`). -/
noncomputable def qSeg (a b : ℕ) (hab : a ≤ b) (hb : b ≤ radNat G) :
    (Graph.ofSimpleGraph G).Walk (T.Q.getVert a) (T.Q.getVert b) :=
  (T.qSegAux a (b - a) (by omega)).copy rfl (congrArg T.Q.getVert (Nat.add_sub_of_le hab))

@[simp] lemma qSeg_length (a b : ℕ) (hab : a ≤ b) (hb : b ≤ radNat G) :
    (T.qSeg a b hab hb).length = b - a := by
  simp [qSeg, (T.qSegAux_props a (b - a) (by omega)).1]

lemma isPath_qSeg (a b : ℕ) (hab : a ≤ b) (hb : b ≤ radNat G) : (T.qSeg a b hab hb).IsPath := by
  rw [Walk.isPath_def, qSeg, Walk.support_copy, (T.qSegAux_props a (b - a) (by omega)).2.1]
  refine List.Nodup.map_on (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) List.nodup_range
  simp only [List.mem_range] at hj₁ hj₂
  have := T.getVert_inj (by omega : a + j₁ ≤ radNat G) (by omega : a + j₂ ≤ radNat G) heq; omega

lemma mem_support_qSeg_iff (a b : ℕ) (hab : a ≤ b) (hb : b ≤ radNat G) (z : V) :
    z ∈ (T.qSeg a b hab hb).support ↔ ∃ i, a ≤ i ∧ i ≤ b ∧ z = T.Q.getVert i := by
  rw [qSeg, Walk.support_copy, (T.qSegAux_props a (b - a) (by omega)).2.1, List.mem_map]
  simp only [List.mem_range, Nat.lt_succ_iff]
  exact ⟨fun ⟨j, _, hz⟩ ↦ ⟨a + j, by omega, by omega, hz.symm⟩,
    fun ⟨i, hai, _, hz⟩ ↦ ⟨i - a, by omega, by rw [Nat.add_sub_of_le hai, hz]⟩⟩

lemma mem_edges_qSeg_iff (a b : ℕ) (hab : a ≤ b) (hb : b ≤ radNat G) (e : Sym2 V) :
    e ∈ (T.qSeg a b hab hb).edges ↔
      ∃ i, a ≤ i ∧ i < b ∧ e = s(T.Q.getVert i, T.Q.getVert (i + 1)) := by
  rw [qSeg, Walk.edges_copy, (T.qSegAux_props a (b - a) (by omega)).2.2.1, List.mem_map]
  simp only [List.mem_range]
  exact ⟨fun ⟨j, _, he⟩ ↦ ⟨a + j, by omega, by omega, he.symm⟩,
    fun ⟨i, hai, _, he⟩ ↦ ⟨i - a, by omega, by rw [Nat.add_sub_of_le hai, he]⟩⟩

lemma qSeg_directedSteps (a b : ℕ) (hab : a ≤ b) (hb : b ≤ radNat G) :
    DirectedSteps
      (fun e u v ↦ ∃ j < radNat G, u = T.Q.getVert j ∧ v = T.Q.getVert (j + 1) ∧ e = s(u, v))
      (T.qSeg a b hab hb) := by
  rw [qSeg, directedSteps_copy]; exact (T.qSegAux_props a (b - a) (by omega)).2.2.2

private lemma qIdxOf?_eq_some_iff {v : V} {i : ℕ} :
    T.qIdxOf? v = some i ↔ i ≤ radNat G ∧ T.Q.getVert i = v := by
  classical rw [qIdxOf?]; split_ifs with hex
  · simp only [Option.some.injEq]; have hs := Classical.choose_spec hex
    exact ⟨fun h ↦ h ▸ hs, fun ⟨hi, hv⟩ ↦ T.getVert_inj hs.1 hi (hs.2.trans hv.symm)⟩
  · simp only [false_iff]; exact fun ⟨hi, hv⟩ ↦ hex ⟨i, hi, hv⟩

private lemma qIdxOf?_eq_none_iff {v : V} :
    T.qIdxOf? v = none ↔ ¬ ∃ i ≤ radNat G, T.Q.getVert i = v := by
  classical rw [qIdxOf?]; split_ifs with hex <;> simp [hex]

private lemma treeIdxAux_of_onQ (par : V → V) (d : ℕ) {v : V} {i : ℕ}
    (hi : i ≤ radNat G) (hv : T.Q.getVert i = v) : T.treeIdxAux par d v = i := by
  have hq : T.qIdxOf? v = some i := T.qIdxOf?_eq_some_iff.mpr ⟨hi, hv⟩
  cases d <;> simp [treeIdxAux, hq]

end

private noncomputable def treeWalkAux (T : AlignedTrees G) {P : Set V} {r : V} {par : V → V}
    {rk : V → ℕ} (hrQ : ∃ i₀ ≤ radNat G, T.Q.getVert i₀ = r)
    (hpar : ∀ v, v ∈ P → v ≠ r → G.Adj v (par v) ∧ rk (par v) + 1 = rk v ∧ par v ∈ P) :
    ∀ d : ℕ, ∀ v : V, rk v = d → v ∈ P →
      (Graph.ofSimpleGraph G).Walk v (T.Q.getVert (T.treeIdxAux par d v))
  | d, v, hd, hv => by
    classical
    exact if hon : ∃ i ≤ radNat G, T.Q.getVert i = v then
      have heq : v = T.Q.getVert (T.treeIdxAux par d v) := by
        rw [T.treeIdxAux_of_onQ par d (Classical.choose_spec hon).1 (Classical.choose_spec hon).2]
        exact (Classical.choose_spec hon).2.symm
      (Walk.nil : (Graph.ofSimpleGraph G).Walk v v).copy rfl heq
    else match d, hd with
      | 0, hd => False.elim <| by
          obtain ⟨i₀, hi₀, hr⟩ := hrQ
          have := hpar v hv (fun h ↦ hon ⟨i₀, hi₀, h ▸ hr⟩); omega
      | d + 1, hd =>
          have hne : v ≠ r := let ⟨i₀, hi₀, hr⟩ := hrQ; fun h ↦ hon ⟨i₀, hi₀, h ▸ hr⟩
          have hp := hpar v hv hne
          (Walk.cons s(v, par v) (isLink_of_adj hp.1)
            (T.treeWalkAux hrQ hpar d (par v) (by omega) hp.2.2)).copy rfl
            (by simp [treeIdxAux, T.qIdxOf?_eq_none_iff.mpr hon])

section
variable (T : AlignedTrees G)

private lemma treeWalkAux_of_onQ {P : Set V} {r : V} {par : V → V} {rk : V → ℕ}
    (hrQ : ∃ i₀ ≤ radNat G, T.Q.getVert i₀ = r)
    (hpar : ∀ v, v ∈ P → v ≠ r → G.Adj v (par v) ∧ rk (par v) + 1 = rk v ∧ par v ∈ P)
    (d : ℕ) (v : V) (hd : rk v = d) (hv : v ∈ P) (hon : ∃ i ≤ radNat G, T.Q.getVert i = v)
    (heq : v = T.Q.getVert (T.treeIdxAux par d v)) :
    T.treeWalkAux hrQ hpar d v hd hv =
      (Walk.nil : (Graph.ofSimpleGraph G).Walk v v).copy rfl heq := by
  rw [treeWalkAux]; split_ifs; rfl

private lemma treeWalkAux_of_not_onQ {P : Set V} {r : V} {par : V → V} {rk : V → ℕ}
    (hrQ : ∃ i₀ ≤ radNat G, T.Q.getVert i₀ = r)
    (hpar : ∀ v, v ∈ P → v ≠ r → G.Adj v (par v) ∧ rk (par v) + 1 = rk v ∧ par v ∈ P)
    (d : ℕ) (v : V) (hd : rk v = d + 1) (hv : v ∈ P)
    (hon : ¬ ∃ i ≤ radNat G, T.Q.getVert i = v) (hne : v ≠ r)
    (hidx : T.Q.getVert (T.treeIdxAux par d (par v)) =
      T.Q.getVert (T.treeIdxAux par (d + 1) v)) :
    T.treeWalkAux hrQ hpar (d + 1) v hd hv =
      (Walk.cons s(v, par v) (isLink_of_adj (hpar v hv hne).1)
        (T.treeWalkAux hrQ hpar d (par v) (by have := (hpar v hv hne).2.1; omega)
          (hpar v hv hne).2.2)).copy rfl hidx := by
  rw [treeWalkAux]; split_ifs; rfl

private lemma treeWalkAux_edges_congr {P : Set V} {r : V} {par : V → V} {rk : V → ℕ}
    (hrQ : ∃ i₀ ≤ radNat G, T.Q.getVert i₀ = r)
    (hpar : ∀ v, v ∈ P → v ≠ r → G.Adj v (par v) ∧ rk (par v) + 1 = rk v ∧ par v ∈ P)
    {d₁ d₂ : ℕ} (h : d₁ = d₂) (v : V) (hd₁ : rk v = d₁) (hd₂ : rk v = d₂) (hv : v ∈ P) :
    (T.treeWalkAux hrQ hpar d₁ v hd₁ hv).edges =
      (T.treeWalkAux hrQ hpar d₂ v hd₂ hv).edges := by subst h; rfl

private lemma treeWalkAux_props {P : Set V} {r : V} {par : V → V} {rk : V → ℕ}
    (hrQ : ∃ i₀ ≤ radNat G, T.Q.getVert i₀ = r)
    (hpar : ∀ v, v ∈ P → v ≠ r → G.Adj v (par v) ∧ rk (par v) + 1 = rk v ∧ par v ∈ P) :
    ∀ d : ℕ, ∀ v : V, ∀ (hd : rk v = d) (hv : v ∈ P),
      let idx := T.treeIdxAux par d v; let w := T.treeWalkAux hrQ hpar d v hd hv
      idx ≤ radNat G ∧ T.Q.getVert idx ∈ P ∧ rk (T.Q.getVert idx) ≤ d ∧
      w.length = d - rk (T.Q.getVert idx) ∧
      (∀ u ∈ w.support, u ∈ P ∧ (u = T.Q.getVert idx ∨ ¬ ∃ i ≤ radNat G, T.Q.getVert i = u)) ∧
      (∀ u ∈ w.support, rk u ≤ d) ∧ w.IsPath ∧
      DirectedSteps (fun e a b ↦
        a ∈ P ∧ b ∈ P ∧ rk b + 1 = rk a ∧ (¬ ∃ i ≤ radNat G, T.Q.getVert i = a) ∧ e = s(a, b)) w ∧
      (∀ u ∈ w.support, ∀ (hu : u ∈ P),
        T.treeIdxAux par (rk u) u = idx ∧
          (T.treeWalkAux hrQ hpar (rk u) u rfl hu).edges ⊆ w.edges) := by
  intro d; induction d using Nat.strong_induction_on with | ind d ih =>
  intro v hd hv; by_cases hon : ∃ i ≤ radNat G, T.Q.getVert i = v
  · obtain ⟨i, hi, hv_eq⟩ := hon
    have hidx : T.treeIdxAux par d v = i := T.treeIdxAux_of_onQ par d hi hv_eq
    have heq : v = T.Q.getVert (T.treeIdxAux par d v) := by rw [hidx, hv_eq]
    have hw := T.treeWalkAux_of_onQ hrQ hpar d v hd hv ⟨i, hi, hv_eq⟩ heq
    refine ⟨hidx ▸ hi, heq ▸ hv, by rw [← heq]; omega, by simp [hw, ← heq, hd], ?_, ?_,
      by simp [hw, Walk.isPath_def], by simp [hw], ?_⟩
    · intro u hu; simp only [hw, Walk.support_copy, Walk.support_nil, List.mem_singleton] at hu
      subst hu; exact ⟨hv, Or.inl heq⟩
    · intro u hu; simp only [hw, Walk.support_copy, Walk.support_nil, List.mem_singleton] at hu
      subst hu; omega
    · intro u hu huP; simp only [hw, Walk.support_copy, Walk.support_nil, List.mem_singleton] at hu
      subst hu
      have hw' := T.treeWalkAux_of_onQ hrQ hpar (rk u) u rfl huP ⟨i, hi, hv_eq⟩
        (by rw [T.treeIdxAux_of_onQ par (rk u) hi hv_eq, hv_eq])
      exact ⟨by rw [T.treeIdxAux_of_onQ par (rk u) hi hv_eq, hidx], by simp [hw']⟩
  · rcases d with _ | d
    · obtain ⟨i₀, hi₀, hr⟩ := hrQ
      have := hpar v hv (fun h ↦ hon ⟨i₀, hi₀, h ▸ hr⟩); omega
    · have hne : v ≠ r := let ⟨i₀, hi₀, hr⟩ := hrQ; fun h ↦ hon ⟨i₀, hi₀, h ▸ hr⟩
      have hp := hpar v hv hne
      have hidx : T.treeIdxAux par (d + 1) v = T.treeIdxAux par d (par v) := by
        simp [treeIdxAux, T.qIdxOf?_eq_none_iff.mpr hon]
      have hw := T.treeWalkAux_of_not_onQ hrQ hpar d v hd hv hon hne
        (congrArg T.Q.getVert hidx.symm)
      obtain ⟨rle, rmem, rrkQ, rlen, rsup, rrk, rpth, rsteps, rsub⟩ :=
        ih d (Nat.lt_succ_self d) (par v) (by omega) hp.2.2
      have hv_notMem : v ∉ (T.treeWalkAux hrQ hpar d (par v) (by omega) hp.2.2).support :=
        fun hm ↦ by have := rrk v hm; omega
      refine ⟨hidx ▸ rle, hidx ▸ rmem, (hidx ▸ rrkQ).trans (Nat.le_succ d),
        by simp only [hw, Walk.length_copy, Walk.length_cons, rlen, hidx]; omega, ?_, ?_,
        by rw [hw, Walk.isPath_copy, Walk.isPath_cons]; exact ⟨rpth, hv_notMem⟩,
        by rw [hw, directedSteps_copy, directedSteps_cons]
           exact ⟨⟨hv, hp.2.2, hp.2.1, hon, rfl⟩, rsteps⟩, ?_⟩
      · intro u hu; simp only [hw, Walk.support_copy, Walk.support_cons, List.mem_cons] at hu
        rcases hu with rfl | hu <;> [exact ⟨hv, Or.inr hon⟩; exact hidx ▸ rsup u hu]
      · intro u hu; simp only [hw, Walk.support_copy, Walk.support_cons, List.mem_cons] at hu
        rcases hu with rfl | hu <;> [omega; exact (rrk u hu).trans (Nat.le_succ d)]
      · intro u hu huP; simp only [hw, Walk.support_copy, Walk.support_cons, List.mem_cons] at hu
        rcases hu with rfl | hu
        · refine ⟨by rw [hd], ?_⟩; rw [T.treeWalkAux_edges_congr hrQ hpar hd u rfl hd huP]
        · obtain ⟨hidx_u, hsub_u⟩ := rsub u hu huP
          refine ⟨hidx_u.trans hidx.symm, fun e he ↦ ?_⟩
          simp only [hw, Walk.edges_copy, Walk.edges_cons, List.mem_cons]; exact Or.inr (hsub_u he)

private lemma p_onQ : ∃ i₀ ≤ radNat G, T.Q.getVert i₀ = T.p := ⟨0, Nat.zero_le _, by simp⟩

private lemma q_onQ : ∃ i₀ ≤ radNat G, T.Q.getVert i₀ = T.q :=
  ⟨radNat G, le_rfl, by rw [← T.hQ, SimpleGraph.Walk.getVert_length]⟩

/-- Index `λ(x) ≤ c` of the first vertex of `Q` met along the `parentX`-path from `x ∈ X`. -/
noncomputable def xIdx (x : V) : ℕ := T.treeIdxAux T.parentX (G.dist T.p x) x

/-- Simple tree walk in `X` from `Q_{xIdx x}` to `x`. -/
noncomputable def xWalk {x : V} (hx : x ∈ partX G T.p T.q) :
    (Graph.ofSimpleGraph G).Walk (T.Q.getVert (T.xIdx x)) x :=
  (T.treeWalkAux T.p_onQ T.parentX_step (G.dist T.p x) x rfl hx).reverse

lemma xIdx_le_dist {x : V} (hx : x ∈ partX G T.p T.q) : T.xIdx x ≤ G.dist T.p x := by
  have hb := T.treeWalkAux_props T.p_onQ T.parentX_step _ x rfl hx
  have hd := (dist_getVert_of_geodesic T.hG (T.hQ.trans T.hpq.symm) (T.hQ.symm ▸ hb.1)).1
  rw [xIdx, ← hd]; exact hb.2.2.1

lemma xIdx_getVert {i : ℕ} (hi : i ≤ radNat G) : T.xIdx (T.Q.getVert i) = i :=
  T.treeIdxAux_of_onQ T.parentX _ hi rfl

lemma xIdx_parentX {x : V} (hx : x ∈ partX G T.p T.q) (hon : ¬ ∃ i ≤ radNat G, T.Q.getVert i = x) :
    T.xIdx (T.parentX x) = T.xIdx x := by
  have hne : x ≠ T.p := let ⟨i₀, hi₀, hr⟩ := T.p_onQ; fun h ↦ hon ⟨i₀, hi₀, h ▸ hr⟩
  rw [xIdx, xIdx, ← (T.parentX_step x hx hne).2.1]
  simp [treeIdxAux, T.qIdxOf?_eq_none_iff.mpr hon]

lemma xWalk_length {x : V} (hx : x ∈ partX G T.p T.q) :
    (T.xWalk hx).length = G.dist T.p x - T.xIdx x := by
  have hb := T.treeWalkAux_props T.p_onQ T.parentX_step _ x rfl hx
  dsimp only [xWalk, xIdx]; rw [Walk.length_reverse, hb.2.2.2.1,
    (dist_getVert_of_geodesic T.hG (T.hQ.trans T.hpq.symm) (T.hQ.symm ▸ hb.1)).1]

lemma xWalk_support_props {x : V} (hx : x ∈ partX G T.p T.q) {u : V}
    (hu : u ∈ (T.xWalk hx).support) :
    u ∈ partX G T.p T.q ∧ (u = T.Q.getVert (T.xIdx x) ∨ ¬ ∃ i ≤ radNat G, T.Q.getVert i = u) := by
  dsimp only [xWalk, xIdx] at hu ⊢; rw [Walk.support_reverse, List.mem_reverse] at hu
  exact (T.treeWalkAux_props T.p_onQ T.parentX_step _ x rfl hx).2.2.2.2.1 u hu

lemma xWalk_isPath {x : V} (hx : x ∈ partX G T.p T.q) : (T.xWalk hx).IsPath :=
  (Walk.isPath_reverse _).mpr
    (T.treeWalkAux_props T.p_onQ T.parentX_step _ x rfl hx).2.2.2.2.2.2.1

lemma xWalk_directedSteps {x : V} (hx : x ∈ partX G T.p T.q) :
    DirectedSteps (fun e a b ↦
      a ∈ partX G T.p T.q ∧ b ∈ partX G T.p T.q ∧ G.dist T.p a + 1 = G.dist T.p b ∧
        (¬ ∃ i ≤ radNat G, T.Q.getVert i = b) ∧ e = s(a, b)) (T.xWalk hx) := by
  dsimp only [xWalk, xIdx]; rw [directedSteps_reverse]
  refine directedSteps_mono (fun _ a b h ↦ ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.1, ?_⟩)
    (T.treeWalkAux_props T.p_onQ T.parentX_step _ x rfl hx).2.2.2.2.2.2.2.1
  rw [h.2.2.2.2, Sym2.eq_swap]

lemma xWalk_edges_props {x : V} (hx : x ∈ partX G T.p T.q) {e : Sym2 V}
    (he : e ∈ (T.xWalk hx).edges) :
    ∃ a b, a ∈ partX G T.p T.q ∧ b ∈ partX G T.p T.q ∧
      G.dist T.p a + 1 = G.dist T.p b ∧ (¬ ∃ i ≤ radNat G, T.Q.getVert i = b) ∧ e = s(a, b) := by
  obtain ⟨a, b, _, h⟩ := mem_edges_of_directedSteps (T.xWalk_directedSteps hx) he; exact ⟨a, b, h⟩

lemma xWalk_edges_subset_of_mem_support {x u : V} (hx : x ∈ partX G T.p T.q)
    (hu : u ∈ partX G T.p T.q) (hmem : u ∈ (T.xWalk hx).support) :
    T.xIdx u = T.xIdx x ∧ (T.xWalk hu).edges ⊆ (T.xWalk hx).edges := by
  dsimp only [xWalk, xIdx] at hmem ⊢; rw [Walk.support_reverse, List.mem_reverse] at hmem
  obtain ⟨hidx, hsub⟩ :=
    (T.treeWalkAux_props T.p_onQ T.parentX_step _ x rfl hx).2.2.2.2.2.2.2.2 u hmem hu
  refine ⟨hidx, fun e he ↦ ?_⟩; rw [Walk.edges_reverse, List.mem_reverse] at he ⊢; exact hsub he

/-- Index `ν(y) ≥ c + 1` of the first vertex of `Q` met along the `parentY`-path from `y ∈ Y`. -/
noncomputable def yIdx (y : V) : ℕ := T.treeIdxAux T.parentY (T.rankY y) y

/-- Simple tree walk in `Y` from `y` to `Q_{yIdx y}`. -/
noncomputable def yWalk {y : V} (hy : y ∈ partY G T.p T.q) :
    (Graph.ofSimpleGraph G).Walk y (T.Q.getVert (T.yIdx y)) :=
  T.treeWalkAux T.q_onQ T.parentY_step (T.rankY y) y rfl hy

lemma yIdx_le_radNat {y : V} (hy : y ∈ partY G T.p T.q) : T.yIdx y ≤ radNat G :=
  (T.treeWalkAux_props T.q_onQ T.parentY_step _ y rfl hy).1

lemma yIdx_getVert {i : ℕ} (hi : i ≤ radNat G) : T.yIdx (T.Q.getVert i) = i :=
  T.treeIdxAux_of_onQ T.parentY _ hi rfl

lemma yIdx_parentY {y : V} (hy : y ∈ partY G T.p T.q) (hon : ¬ ∃ i ≤ radNat G, T.Q.getVert i = y) :
    T.yIdx (T.parentY y) = T.yIdx y := by
  have hne : y ≠ T.q := let ⟨i₀, hi₀, hr⟩ := T.q_onQ; fun h ↦ hon ⟨i₀, hi₀, h ▸ hr⟩
  rw [yIdx, yIdx, ← (T.parentY_step y hy hne).2.1]
  simp [treeIdxAux, T.qIdxOf?_eq_none_iff.mpr hon]

lemma yWalk_support_props {y : V} (hy : y ∈ partY G T.p T.q) {u : V}
    (hu : u ∈ (T.yWalk hy).support) :
    u ∈ partY G T.p T.q ∧ (u = T.Q.getVert (T.yIdx y) ∨ ¬ ∃ i ≤ radNat G, T.Q.getVert i = u) :=
  (T.treeWalkAux_props T.q_onQ T.parentY_step _ y rfl hy).2.2.2.2.1 u hu

lemma yWalk_isPath {y : V} (hy : y ∈ partY G T.p T.q) : (T.yWalk hy).IsPath :=
  (T.treeWalkAux_props T.q_onQ T.parentY_step _ y rfl hy).2.2.2.2.2.2.1

lemma yWalk_directedSteps {y : V} (hy : y ∈ partY G T.p T.q) :
    DirectedSteps (fun e a b ↦
      a ∈ partY G T.p T.q ∧ b ∈ partY G T.p T.q ∧ T.rankY b + 1 = T.rankY a ∧
        (¬ ∃ i ≤ radNat G, T.Q.getVert i = a) ∧ e = s(a, b)) (T.yWalk hy) :=
  (T.treeWalkAux_props T.q_onQ T.parentY_step _ y rfl hy).2.2.2.2.2.2.2.1

lemma yWalk_edges_props {y : V} (hy : y ∈ partY G T.p T.q) {e : Sym2 V}
    (he : e ∈ (T.yWalk hy).edges) :
    ∃ a b, a ∈ partY G T.p T.q ∧ b ∈ partY G T.p T.q ∧
      T.rankY b + 1 = T.rankY a ∧ (¬ ∃ i ≤ radNat G, T.Q.getVert i = a) ∧ e = s(a, b) := by
  obtain ⟨a, b, _, h⟩ := mem_edges_of_directedSteps (T.yWalk_directedSteps hy) he; exact ⟨a, b, h⟩

lemma yWalk_edges_subset_of_mem_support {y u : V} (hy : y ∈ partY G T.p T.q)
    (hu : u ∈ partY G T.p T.q) (hmem : u ∈ (T.yWalk hy).support) :
    T.yIdx u = T.yIdx y ∧ (T.yWalk hu).edges ⊆ (T.yWalk hy).edges :=
  (T.treeWalkAux_props T.q_onQ T.parentY_step _ y rfl hy).2.2.2.2.2.2.2.2 u hmem hu

/-- Forward simple path `Q_{xIdx x} → x → y → Q_{yIdx y}` for a noncritical crossing pair. -/
noncomputable def crossPath {x y : V} (hxy : T.IsNoncritCross x y) :
    (Graph.ofSimpleGraph G).Walk (T.Q.getVert (T.xIdx x)) (T.Q.getVert (T.yIdx y)) :=
  (T.xWalk hxy.1).append ((isLink_of_adj hxy.2.2.1).toWalk.append (T.yWalk hxy.2.1))

lemma crossPath_support {x y : V} (hxy : T.IsNoncritCross x y) :
    (T.crossPath hxy).support = (T.xWalk hxy.1).support ++ (T.yWalk hxy.2.1).support := by
  simp [crossPath, Walk.support_append, IsLink.toWalk_eq_cons]

lemma crossPath_edges {x y : V} (hxy : T.IsNoncritCross x y) :
    (T.crossPath hxy).edges = (T.xWalk hxy.1).edges ++ s(x, y) :: (T.yWalk hxy.2.1).edges := by
  simp [crossPath, Walk.edges_append, IsLink.toWalk_eq_cons]

theorem crossPath_isPath {x y : V} (hxy : T.IsNoncritCross x y) : (T.crossPath hxy).IsPath := by
  rw [Walk.isPath_def, crossPath_support, List.nodup_append]
  refine ⟨(T.xWalk_isPath hxy.1).support_nodup, (T.yWalk_isPath hxy.2.1).support_nodup, ?_⟩
  intro a ha b hb heq; subst heq
  exact disjoint_partX_partY (T.xWalk_support_props hxy.1 ha).1
    (T.yWalk_support_props hxy.2.1 hb).1

/-- Smallest index `λ` on `Q` met by a noncritical crossing cycle. -/
noncomputable def qMinIdx : ℕ := sInf {i | ∃ x y, T.IsNoncritCross x y ∧ T.xIdx x = i}

/-- Largest index `ν` on `Q` met by a noncritical crossing cycle. -/
noncomputable def qMaxIdx : ℕ := sSup {j | ∃ x y, T.IsNoncritCross x y ∧ T.yIdx y = j}

/-- Length `h = qMaxIdx - qMinIdx` of the subpath `Q ∩ H`. -/
@[expose] noncomputable def qSpan : ℕ := T.qMaxIdx - T.qMinIdx

lemma qSpan_def : T.qSpan = T.qMaxIdx - T.qMinIdx := rfl

lemma qMinIdx_le_xIdx {x y : V} (hxy : T.IsNoncritCross x y) : T.qMinIdx ≤ T.xIdx x :=
  Nat.sInf_le ⟨x, y, hxy, rfl⟩

private lemma bddAbove_yIdxSet : BddAbove {j | ∃ x y, T.IsNoncritCross x y ∧ T.yIdx y = j} :=
  ⟨radNat G, fun _ ⟨_, _, hxy, hj⟩ ↦ hj ▸ T.yIdx_le_radNat hxy.2.1⟩

lemma yIdx_le_qMaxIdx {x y : V} (hxy : T.IsNoncritCross x y) : T.yIdx y ≤ T.qMaxIdx :=
  le_csSup T.bddAbove_yIdxSet ⟨x, y, hxy, rfl⟩

/-- The 4-class directed step rule shared by all cycle walks `cycleWalk hxy`. -/
@[expose] def IsCoreStep (e : Sym2 V) (u v : V) : Prop :=
  e = s(u, v) ∧
    ((u ∈ partX G T.p T.q ∧ v ∈ partX G T.p T.q ∧ G.dist T.p u + 1 = G.dist T.p v ∧
        ¬ ∃ i ≤ radNat G, T.Q.getVert i = v) ∨
     (u ∈ partY G T.p T.q ∧ v ∈ partY G T.p T.q ∧ T.rankY v + 1 = T.rankY u ∧
        ¬ ∃ i ≤ radNat G, T.Q.getVert i = u) ∨
     T.IsNoncritCross u v ∨
     (∃ j < radNat G, u = T.Q.getVert (j + 1) ∧ v = T.Q.getVert j))

@[simp] lemma isCoreStep_iff (e : Sym2 V) (u v : V) :
    T.IsCoreStep e u v ↔
      e = s(u, v) ∧
        ((u ∈ partX G T.p T.q ∧ v ∈ partX G T.p T.q ∧ G.dist T.p u + 1 = G.dist T.p v ∧
            ¬ ∃ i ≤ radNat G, T.Q.getVert i = v) ∨
         (u ∈ partY G T.p T.q ∧ v ∈ partY G T.p T.q ∧ T.rankY v + 1 = T.rankY u ∧
            ¬ ∃ i ≤ radNat G, T.Q.getVert i = u) ∨
         T.IsNoncritCross u v ∨
         (∃ j < radNat G, u = T.Q.getVert (j + 1) ∧ v = T.Q.getVert j)) := Iff.rfl

lemma xWalk_isCoreStep {x : V} (hx : x ∈ partX G T.p T.q) :
    DirectedSteps T.IsCoreStep (T.xWalk hx) :=
  directedSteps_mono (fun _ _ _ h ↦ ⟨h.2.2.2.2, Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩)
    (T.xWalk_directedSteps hx)

lemma yWalk_isCoreStep {y : V} (hy : y ∈ partY G T.p T.q) :
    DirectedSteps T.IsCoreStep (T.yWalk hy) :=
  directedSteps_mono (fun _ _ _ h ↦ ⟨h.2.2.2.2, Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)⟩)
    (T.yWalk_directedSteps hy)

lemma qSeg_reverse_isCoreStep (a b : ℕ) (hab : a ≤ b) (hb : b ≤ radNat G) :
    DirectedSteps T.IsCoreStep (T.qSeg a b hab hb).reverse := by
  rw [directedSteps_reverse]
  refine directedSteps_mono (fun _ _ _ ⟨j, hj, hu, hv, he⟩ ↦ ?_) (T.qSeg_directedSteps a b hab hb)
  subst hu; subst hv; subst he; exact ⟨Sym2.eq_swap, Or.inr (Or.inr (Or.inr ⟨j, hj, rfl, rfl⟩))⟩

lemma crossPath_isCoreStep {x y : V} (hxy : T.IsNoncritCross x y) :
    DirectedSteps T.IsCoreStep (T.crossPath hxy) := by
  rw [crossPath, directedSteps_append, directedSteps_append, directedSteps_toWalk]
  exact ⟨T.xWalk_isCoreStep hxy.1, ⟨rfl, Or.inr (Or.inr (Or.inl hxy))⟩,
    T.yWalk_isCoreStep hxy.2.1⟩

section FiniteGraph
variable [Finite V]

lemma c_lt_radNat : T.c < radNat G := critIdx_lt_radNat T.hG T.heven

lemma criticalEdge_adj : G.Adj (T.Q.getVert T.c) (T.Q.getVert (T.c + 1)) :=
  T.Q.adj_getVert_succ (T.hQ.symm ▸ T.c_lt_radNat)

lemma getVert_mem_partX {i : ℕ} (hi : i ≤ T.c) : T.Q.getVert i ∈ partX G T.p T.q :=
  (getVert_mem_partX_iff T.hG T.heven T.hpq T.hQ (hi.trans T.c_lt_radNat.le)).mpr hi

lemma getVert_mem_partY {i : ℕ} (hic : T.c + 1 ≤ i) (hir : i ≤ radNat G) :
    T.Q.getVert i ∈ partY G T.p T.q :=
  (getVert_mem_partY_iff T.hG T.heven T.hpq T.hQ hir).mpr hic

/-- No noncritical crossing pair `(x, y)` can have both endpoints on `Q`. -/
theorem not_both_onQ_of_isNoncritCross {x y : V} (hxy : T.IsNoncritCross x y)
    (hxQ : ∃ i ≤ radNat G, T.Q.getVert i = x) (hyQ : ∃ j ≤ radNat G, T.Q.getVert j = y) :
    False := by
  rcases hxQ with ⟨i, hi, rfl⟩; rcases hyQ with ⟨j, hj, rfl⟩
  have hic := (getVert_mem_partX_iff T.hG T.heven T.hpq T.hQ hi).mp hxy.1
  have hjc := (getVert_mem_partY_iff T.hG T.heven T.hpq T.hQ hj).mp hxy.2.1
  obtain ⟨rfl, rfl⟩ := T.adj_getVert_eq_crit_of_cross hic hjc hj hxy.2.2.1
  exact hxy.2.2.2 rfl

lemma xIdx_le_c {x : V} (hx : x ∈ partX G T.p T.q) : T.xIdx x ≤ T.c := by
  have hb := T.treeWalkAux_props T.p_onQ T.parentX_step _ x rfl hx
  exact (getVert_mem_partX_iff T.hG T.heven T.hpq T.hQ hb.1).mp hb.2.1

lemma c_add_one_le_yIdx {y : V} (hy : y ∈ partY G T.p T.q) : T.c + 1 ≤ T.yIdx y := by
  have hb := T.treeWalkAux_props T.q_onQ T.parentY_step _ y rfl hy
  exact (getVert_mem_partY_iff T.hG T.heven T.hpq T.hQ hb.1).mp hb.2.1

lemma yWalk_length {y : V} (hy : y ∈ partY G T.p T.q) :
    (T.yWalk hy).length = T.rankY y - (radNat G - T.yIdx y) := by
  have hb := T.treeWalkAux_props T.q_onQ T.parentY_step _ y rfl hy
  have hic := T.c_add_one_le_yIdx hy
  dsimp only [yWalk, yIdx] at hic ⊢; rw [hb.2.2.2.1, T.rankY_getVert _ hic hb.1]

theorem crossPath_length {x y : V} (hxy : T.IsNoncritCross x y) :
    (T.crossPath hxy).length =
      (G.dist T.p x - T.xIdx x) + 1 + (T.rankY y - (radNat G - T.yIdx y)) := by
  rw [crossPath, Walk.length_append, Walk.length_append, T.xWalk_length, T.yWalk_length,
    IsLink.length_toWalk, Nat.add_assoc]

/-- The support of `crossPath hxy` meets `Q.support` exclusively at its two endpoints. -/
theorem mem_crossPath_and_Q_iff {x y : V} (hxy : T.IsNoncritCross x y) (u : V) :
    (u ∈ (T.crossPath hxy).support ∧ u ∈ T.Q.support) ↔
      u = T.Q.getVert (T.xIdx x) ∨ u = T.Q.getVert (T.yIdx y) := by
  rw [crossPath_support, List.mem_append, T.mem_support_Q_iff]
  refine ⟨fun ⟨hsup, hon⟩ ↦ hsup.elim
      (fun hx ↦ Or.inl ((T.xWalk_support_props hxy.1 hx).2.resolve_right (not_not.mpr hon)))
      (fun hy ↦ Or.inr ((T.yWalk_support_props hxy.2.1 hy).2.resolve_right (not_not.mpr hon))),
    fun h ↦ ?_⟩
  rcases h with rfl | rfl
  · exact ⟨Or.inl (T.xWalk hxy.1).start_mem_support,
      T.xIdx x, (T.xIdx_le_c hxy.1).trans T.c_lt_radNat.le, rfl⟩
  · exact ⟨Or.inr (T.yWalk hxy.2.1).end_mem_support, T.yIdx y, T.yIdx_le_radNat hxy.2.1, rfl⟩

private lemma not_qEdge_mem_crossPath {x y : V} (hxy : T.IsNoncritCross x y) {i : ℕ}
    (hi : i < radNat G) : s(T.Q.getVert i, T.Q.getVert (i + 1)) ∉ (T.crossPath hxy).edges := by
  intro hmem; rw [crossPath_edges, List.mem_append, List.mem_cons] at hmem
  rcases hmem with hx | heq | hy
  · obtain ⟨a, b, _, _, _, hb_not, heq⟩ := T.xWalk_edges_props hxy.1 hx
    rcases Sym2.eq_iff.mp heq with ⟨_, hb⟩ | ⟨hb, _⟩
    · exact hb_not ⟨i + 1, hi, hb⟩
    · exact hb_not ⟨i, hi.le, hb⟩
  · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact T.not_both_onQ_of_isNoncritCross hxy ⟨i, hi.le, rfl⟩ ⟨i + 1, hi, rfl⟩
    · exact T.not_both_onQ_of_isNoncritCross hxy ⟨i + 1, hi, rfl⟩ ⟨i, hi.le, rfl⟩
  · obtain ⟨a, b, _, _, _, ha_not, heq⟩ := T.yWalk_edges_props hxy.2.1 hy
    rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, ha⟩
    · exact ha_not ⟨i, hi.le, ha⟩
    · exact ha_not ⟨i + 1, hi, ha⟩

lemma xIdx_lt_yIdx {x y : V} (hx : x ∈ partX G T.p T.q) (hy : y ∈ partY G T.p T.q) :
    T.xIdx x < T.yIdx y := lt_of_le_of_lt (T.xIdx_le_c hx) (T.c_add_one_le_yIdx hy)

/-- Closed cycle `crossPath hxy` followed by the reversed segment of `Q` back to `Q_{xIdx x}`. -/
noncomputable def cycleWalk {x y : V} (hxy : T.IsNoncritCross x y) :
    (Graph.ofSimpleGraph G).Walk (T.Q.getVert (T.xIdx x)) (T.Q.getVert (T.xIdx x)) :=
  (T.crossPath hxy).append
    (T.qSeg (T.xIdx x) (T.yIdx y) (T.xIdx_lt_yIdx hxy.1 hxy.2.1).le
      (T.yIdx_le_radNat hxy.2.1)).reverse

/-- Every `cycleWalk hxy` is a simple cycle in `Graph.ofSimpleGraph G`. -/
theorem cycleWalk_isCycle {x y : V} (hxy : T.IsNoncritCross x y) : (T.cycleWalk hxy).IsCycle := by
  let p := T.crossPath hxy
  let q := (T.qSeg (T.xIdx x) (T.yIdx y) (T.xIdx_lt_yIdx hxy.1 hxy.2.1).le
    (T.yIdx_le_radNat hxy.2.1)).reverse
  have hp : p.IsPath := T.crossPath_isPath hxy
  have hq : q.IsPath := (Walk.isPath_reverse _).mpr (T.isPath_qSeg _ _ _ _)
  refine hp.isCycle_append hq (fun w hwp hwq ↦ ?_) (fun e hep heq ↦ ?_) (Or.inr ?_)
  · have hwq_full := List.mem_of_mem_tail hwq
    rw [Walk.support_reverse, List.mem_reverse, mem_support_qSeg_iff] at hwq_full
    obtain ⟨i, _, _, hwi⟩ := hwq_full
    rcases (T.mem_crossPath_and_Q_iff hxy w).mp
        ⟨List.mem_of_mem_tail hwp, hwi ▸ T.Q.getVert_mem_support i⟩ with heq | heq
    · have hnd := hp.support_nodup; rw [← p.cons_tail_support, List.nodup_cons] at hnd
      rw [heq] at hwp; exact hnd.1 hwp
    · have hnd := hq.support_nodup; rw [← q.cons_tail_support, List.nodup_cons] at hnd
      rw [heq] at hwq; exact hnd.1 hwq
  · rw [Walk.edges_reverse, List.mem_reverse, mem_edges_qSeg_iff] at heq
    obtain ⟨i, _, hib, rfl⟩ := heq
    exact T.not_qEdge_mem_crossPath hxy (lt_of_lt_of_le hib (T.yIdx_le_radNat hxy.2.1)) hep
  · rw [Walk.length_reverse, qSeg_length]; have := T.xIdx_lt_yIdx hxy.1 hxy.2.1; omega

lemma criticalEdge_mem_cycleWalk_edges {x y : V} (hxy : T.IsNoncritCross x y) :
    T.criticalEdge ∈ (T.cycleWalk hxy).edges := by
  rw [cycleWalk, Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse,
    mem_edges_qSeg_iff]
  exact Or.inr ⟨T.c, T.xIdx_le_c hxy.1, T.c_add_one_le_yIdx hxy.2.1, rfl⟩

lemma critVert_mem_cycleWalk_support {x y : V} (hxy : T.IsNoncritCross x y) :
    T.Q.getVert T.c ∈ (T.cycleWalk hxy).support :=
  (T.cycleWalk hxy).mem_support_of_isLink_of_mem_edges
    (isLink_of_adj T.criticalEdge_adj) (T.criticalEdge_mem_cycleWalk_edges hxy)

lemma crossEdge_mem_cycleWalk_edges {x y : V} (hxy : T.IsNoncritCross x y) :
    s(x, y) ∈ (T.cycleWalk hxy).edges := by simp [cycleWalk, Walk.edges_append, crossPath_edges]

lemma cycleWalk_isCoreStep {x y : V} (hxy : T.IsNoncritCross x y) :
    DirectedSteps T.IsCoreStep (T.cycleWalk hxy) := by
  rw [cycleWalk, directedSteps_append]
  exact ⟨T.crossPath_isCoreStep hxy, T.qSeg_reverse_isCoreStep _ _ _ _⟩

/-- Bridgelessness of `G` guarantees at least one noncritical crossing pair `(x, y)`. -/
theorem exists_isNoncritCross : ∃ x y, T.IsNoncritCross x y := by
  have hnb : ¬ G.IsBridge s(T.Q.getVert T.c, T.Q.getVert (T.c + 1)) := T.hbridge T.criticalEdge
  rw [SimpleGraph.isBridge_iff, not_not] at hnb; obtain ⟨w⟩ := hnb
  obtain ⟨e, x, y, he, hx, hy⟩ := exists_cross_isLink_of_walk w.toGraph
    (T.getVert_mem_partX le_rfl) (T.getVert_mem_partY le_rfl T.c_lt_radNat)
  rw [Graph.ofSimpleGraph_isLink] at he; rcases he with ⟨rfl, he⟩
  rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, SimpleGraph.mem_edgeSet,
    Set.mem_singleton_iff] at he
  exact ⟨x, y, hx, hy, he.1, he.2⟩

private def coreVerts : Set V :=
  {v | ∃ x y, ∃ hxy : T.IsNoncritCross x y, v ∈ (T.cycleWalk hxy).support}

private def coreEdges : Set (Sym2 V) :=
  {e | ∃ x y, ∃ hxy : T.IsNoncritCross x y, e ∈ (T.cycleWalk hxy).edges}

/-- Cycle-union central subgraph `H ≤ Graph.ofSimpleGraph G`. -/
noncomputable def coreGraph : Graph V (Sym2 V) :=
  ((Graph.ofSimpleGraph G).induce T.coreVerts).restrict T.coreEdges

theorem coreGraph_le : T.coreGraph ≤ Graph.ofSimpleGraph G :=
  Graph.restrict_le.trans (Graph.induce_le (Set.subset_univ _))

lemma mem_vertexSet_coreGraph_iff {v : V} :
    v ∈ V(T.coreGraph) ↔ ∃ x y, ∃ hxy : T.IsNoncritCross x y, v ∈ (T.cycleWalk hxy).support := by
  simp [coreGraph, coreVerts]

lemma mem_edgeSet_coreGraph_iff {e : Sym2 V} :
    e ∈ E(T.coreGraph) ↔ ∃ x y, ∃ hxy : T.IsNoncritCross x y, e ∈ (T.cycleWalk hxy).edges := by
  have hE : E(T.coreGraph) = T.coreEdges := by
    ext e; simp only [coreGraph, Graph.edgeSet_restrict, Graph.edgeSet_induce, Set.mem_inter_iff,
      and_iff_right_iff_imp]; rintro ⟨x, y, hxy, he⟩
    obtain ⟨a, b, hab⟩ := (Graph.ofSimpleGraph G).exists_isLink_of_mem_edgeSet
      ((T.cycleWalk hxy).edges_subset_edgeSet he)
    exact ⟨a, b, hab,
      ⟨x, y, hxy, (T.cycleWalk hxy).mem_support_of_isLink_of_mem_edges hab he⟩,
      ⟨x, y, hxy, (T.cycleWalk hxy).mem_support_of_isLink_of_mem_edges hab.symm he⟩⟩
  simp [hE, coreEdges]

lemma coreGraph_isLink_iff {e : Sym2 V} {u v : V} :
    T.coreGraph.IsLink e u v ↔ (Graph.ofSimpleGraph G).IsLink e u v ∧ e ∈ E(T.coreGraph) :=
  T.coreGraph_le.isLink_iff'

lemma cycleWalk_edges_subset_coreGraph {x y : V} (hxy : T.IsNoncritCross x y) :
    ∀ e, e ∈ (T.cycleWalk hxy).edges → e ∈ E(T.coreGraph) :=
  fun _ he ↦ T.mem_edgeSet_coreGraph_iff.mpr ⟨x, y, hxy, he⟩

lemma crossPath_edges_subset_coreGraph {x y : V} (hxy : T.IsNoncritCross x y) :
    ∀ e, e ∈ (T.crossPath hxy).edges → e ∈ E(T.coreGraph) :=
  fun e he ↦ T.cycleWalk_edges_subset_coreGraph hxy e (by simp [cycleWalk, he])

/-- Transfer of `cycleWalk hxy` into `T.coreGraph`. -/
noncomputable def coreCycleWalk {x y : V} (hxy : T.IsNoncritCross x y) :
    T.coreGraph.Walk (T.Q.getVert (T.xIdx x)) (T.Q.getVert (T.xIdx x)) :=
  (T.cycleWalk hxy).transfer T.coreGraph_le (T.cycleWalk_edges_subset_coreGraph hxy)

lemma coreCycleWalk_isCycle {x y : V} (hxy : T.IsNoncritCross x y) :
    (T.coreCycleWalk hxy).IsCycle :=
  (Walk.isCycle_transfer T.coreGraph_le _ _).mpr (T.cycleWalk_isCycle hxy)

theorem criticalEdge_mem_coreGraph : T.criticalEdge ∈ E(T.coreGraph) :=
  let ⟨x, y, hxy⟩ := T.exists_isNoncritCross
  T.mem_edgeSet_coreGraph_iff.mpr ⟨x, y, hxy, T.criticalEdge_mem_cycleWalk_edges hxy⟩

theorem coreGraph_isLink_criticalEdge :
    T.coreGraph.IsLink T.criticalEdge (T.Q.getVert T.c) (T.Q.getVert (T.c + 1)) :=
  T.coreGraph_isLink_iff.mpr ⟨isLink_of_adj T.criticalEdge_adj, T.criticalEdge_mem_coreGraph⟩

theorem coreGraph_isLink_of_isNoncritCross {x y : V} (hxy : T.IsNoncritCross x y) :
    T.coreGraph.IsLink s(x, y) x y :=
  T.coreGraph_isLink_iff.mpr ⟨isLink_of_adj hxy.2.2.1,
    T.mem_edgeSet_coreGraph_iff.mpr ⟨x, y, hxy, T.crossEdge_mem_cycleWalk_edges hxy⟩⟩

/-- Every crossing edge of `G` (critical or noncritical) belongs to `T.coreGraph`. -/
theorem coreGraph_isLink_of_cross {x y : V} (hx : x ∈ partX G T.p T.q)
    (hy : y ∈ partY G T.p T.q) (hadj : G.Adj x y) : T.coreGraph.IsLink s(x, y) x y := by
  by_cases hcrit : s(x, y) = T.criticalEdge
  · rcases Sym2.eq_iff.mp hcrit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact T.coreGraph_isLink_criticalEdge
    · exact (disjoint_partX_partY hx (T.getVert_mem_partY le_rfl T.c_lt_radNat)).elim
  · exact T.coreGraph_isLink_of_isNoncritCross ⟨hx, hy, hadj, hcrit⟩

theorem mem_coreGraph_of_cross {x y : V} (hx : x ∈ partX G T.p T.q) (hy : y ∈ partY G T.p T.q)
    (hadj : G.Adj x y) : x ∈ V(T.coreGraph) ∧ y ∈ V(T.coreGraph) :=
  ⟨(T.coreGraph_isLink_of_cross hx hy hadj).left_mem,
    (T.coreGraph_isLink_of_cross hx hy hadj).right_mem⟩

private lemma reachable_critVert {u : V} (hu : u ∈ V(T.coreGraph)) :
    T.coreGraph.Reachable u (T.Q.getVert T.c) := by
  obtain ⟨x, y, hxy, huC⟩ := T.mem_vertexSet_coreGraph_iff.mp hu
  have hs : T.Q.getVert (T.xIdx x) ∈ V(T.coreGraph) :=
    T.mem_vertexSet_coreGraph_iff.mpr ⟨x, y, hxy, (T.cycleWalk hxy).start_mem_support⟩
  exact ((T.coreCycleWalk hxy).reachable_walkGraph_of_mem_support
    (by simpa [coreCycleWalk] using huC)
    (by simpa [coreCycleWalk] using T.critVert_mem_cycleWalk_support hxy)).mono
    ((T.coreCycleWalk hxy).walkGraph_le hs)

/-- `T.coreGraph` is connected because every defining cycle visits `Q_c`. -/
theorem coreGraph_connected : T.coreGraph.Connected :=
  Graph.connected_iff_forall_reachable.mpr
    ⟨⟨T.Q.getVert T.c, T.coreGraph_isLink_criticalEdge.left_mem⟩,
      fun _ _ hu hv ↦ (T.reachable_critVert hu).trans (T.reachable_critVert hv).symm⟩

/-- `T.coreGraph` is bridgeless because every edge lies on a simple cycle `coreCycleWalk hxy`. -/
theorem coreGraph_bridgeless : ∀ e, ¬ T.coreGraph.IsBridge e := by
  intro e hb; obtain ⟨x, y, hxy, heC⟩ := T.mem_edgeSet_coreGraph_iff.mp hb.mem_edgeSet
  exact (Graph.isBridge_iff_forall_cycle_notMem hb.mem_edgeSet).mp hb (T.coreCycleWalk hxy)
    (T.coreCycleWalk_isCycle hxy) (by simpa [coreCycleWalk] using heC)

theorem exists_xIdx_eq_qMinIdx : ∃ x y, T.IsNoncritCross x y ∧ T.xIdx x = T.qMinIdx := by
  obtain ⟨x₀, y₀, hxy₀⟩ := T.exists_isNoncritCross
  have hne : {i | ∃ x y, T.IsNoncritCross x y ∧ T.xIdx x = i}.Nonempty :=
    ⟨T.xIdx x₀, x₀, y₀, hxy₀, rfl⟩
  exact Nat.sInf_mem hne

theorem exists_yIdx_eq_qMaxIdx : ∃ x y, T.IsNoncritCross x y ∧ T.yIdx y = T.qMaxIdx := by
  obtain ⟨x₀, y₀, hxy₀⟩ := T.exists_isNoncritCross
  have hne : {j | ∃ x y, T.IsNoncritCross x y ∧ T.yIdx y = j}.Nonempty :=
    ⟨T.yIdx y₀, x₀, y₀, hxy₀, rfl⟩
  exact Nat.sSup_mem hne T.bddAbove_yIdxSet

theorem qMinIdx_le_c : T.qMinIdx ≤ T.c :=
  let ⟨_, _, hxy, hmin⟩ := T.exists_xIdx_eq_qMinIdx; hmin ▸ T.xIdx_le_c hxy.1

theorem c_add_one_le_qMaxIdx : T.c + 1 ≤ T.qMaxIdx :=
  let ⟨_, _, hxy, hmax⟩ := T.exists_yIdx_eq_qMaxIdx; hmax ▸ T.c_add_one_le_yIdx hxy.2.1

theorem qMaxIdx_le_radNat : T.qMaxIdx ≤ radNat G :=
  let ⟨_, _, hxy, hmax⟩ := T.exists_yIdx_eq_qMaxIdx; hmax ▸ T.yIdx_le_radNat hxy.2.1

theorem one_le_qSpan : 1 ≤ T.qSpan := by
  have := T.qMinIdx_le_c; have := T.c_add_one_le_qMaxIdx; rw [qSpan_def]; omega

theorem qSpan_le_radNat : T.qSpan ≤ radNat G := by
  have := T.qMaxIdx_le_radNat; rw [qSpan_def]; omega

private lemma exists_cross_spanning {i : ℕ} (hlo : T.qMinIdx ≤ i) (hhi : i < T.qMaxIdx) :
    ∃ x y, T.IsNoncritCross x y ∧ T.xIdx x ≤ i ∧ i < T.yIdx y := by
  by_cases hic : i ≤ T.c
  · obtain ⟨x, y, hxy, hmin⟩ := T.exists_xIdx_eq_qMinIdx
    have := T.c_add_one_le_yIdx hxy.2.1; exact ⟨x, y, hxy, by omega, by omega⟩
  · obtain ⟨x, y, hxy, hmax⟩ := T.exists_yIdx_eq_qMaxIdx
    have := T.xIdx_le_c hxy.1; exact ⟨x, y, hxy, by omega, by omega⟩

/-- Exact vertex characterization of `Q ∩ H`. -/
theorem getVert_mem_coreGraph_iff {i : ℕ} (hi : i ≤ radNat G) :
    T.Q.getVert i ∈ V(T.coreGraph) ↔ T.qMinIdx ≤ i ∧ i ≤ T.qMaxIdx := by
  refine ⟨fun hmem ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · obtain ⟨x, y, hxy, hsup⟩ := T.mem_vertexSet_coreGraph_iff.mp hmem
    rw [cycleWalk, Walk.support_append, List.mem_append] at hsup
    have := T.qMinIdx_le_xIdx hxy; have := T.yIdx_le_qMaxIdx hxy
    have := T.xIdx_lt_yIdx hxy.1 hxy.2.1
    rcases hsup with hcp | hrev
    · rcases (T.mem_crossPath_and_Q_iff hxy (T.Q.getVert i)).mp
          ⟨hcp, T.Q.getVert_mem_support i⟩ with heq | heq
      · have := T.getVert_inj hi ((T.xIdx_le_c hxy.1).trans T.c_lt_radNat.le) heq; omega
      · have := T.getVert_inj hi (T.yIdx_le_radNat hxy.2.1) heq; omega
    · have hqr := List.mem_of_mem_tail hrev
      rw [Walk.support_reverse, List.mem_reverse, mem_support_qSeg_iff] at hqr
      obtain ⟨k, _, hky, heq⟩ := hqr
      have := T.getVert_inj hi (hky.trans (T.yIdx_le_radNat hxy.2.1)) heq; omega
  · obtain ⟨x, y, hxy, hxi, hiy⟩ :
        ∃ x y, ∃ _ : T.IsNoncritCross x y, T.xIdx x ≤ i ∧ i ≤ T.yIdx y := by
      rcases lt_or_eq_of_le hhi with hlt | rfl
      · obtain ⟨x, y, hxy, h1, h2⟩ := T.exists_cross_spanning hlo hlt
        exact ⟨x, y, hxy, h1, h2.le⟩
      · obtain ⟨x, y, hxy, hmax⟩ := T.exists_yIdx_eq_qMaxIdx
        have := T.xIdx_le_c hxy.1; have := T.c_add_one_le_qMaxIdx
        exact ⟨x, y, hxy, by omega, hmax.ge⟩
    refine T.mem_vertexSet_coreGraph_iff.mpr ⟨x, y, hxy, mem_support_append_of_right ?_⟩
    rw [Walk.support_reverse, List.mem_reverse, mem_support_qSeg_iff]; exact ⟨i, hxi, hiy, rfl⟩

/-- Exact edge characterization of `Q ∩ H`. -/
theorem getVert_edge_mem_coreGraph_iff {i : ℕ} (hi : i < radNat G) :
    s(T.Q.getVert i, T.Q.getVert (i + 1)) ∈ E(T.coreGraph) ↔ T.qMinIdx ≤ i ∧ i < T.qMaxIdx := by
  refine ⟨fun hmem ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · obtain ⟨x, y, hxy, he⟩ := T.mem_edgeSet_coreGraph_iff.mp hmem
    rw [cycleWalk, Walk.edges_append, List.mem_append] at he
    rcases he with hcp | hrev
    · exact (T.not_qEdge_mem_crossPath hxy hi hcp).elim
    · rw [Walk.edges_reverse, List.mem_reverse, mem_edges_qSeg_iff] at hrev
      obtain ⟨k, _, hky, heq⟩ := hrev
      have hk_le := Nat.succ_le_of_lt (lt_of_lt_of_le hky (T.yIdx_le_radNat hxy.2.1))
      have hik : i = k := by
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact T.getVert_inj hi.le (by omega) h1
        · have := T.getVert_inj hi.le hk_le h1; have := T.getVert_inj hi (by omega) h2; omega
      have := T.qMinIdx_le_xIdx hxy; have := T.yIdx_le_qMaxIdx hxy; omega
  · obtain ⟨x, y, hxy, hxi, hiy⟩ := T.exists_cross_spanning hlo hhi
    refine T.mem_edgeSet_coreGraph_iff.mpr ⟨x, y, hxy, ?_⟩
    rw [cycleWalk, Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse,
      mem_edges_qSeg_iff]
    exact Or.inr ⟨i, hxi, hiy, rfl⟩

private lemma mem_crossPath_of_not_onQ {w : V} (hwH : w ∈ V(T.coreGraph))
    (hon : ¬ ∃ i ≤ radNat G, T.Q.getVert i = w) :
    ∃ x y, ∃ hxy : T.IsNoncritCross x y,
      w ∈ (T.xWalk hxy.1).support ∨ w ∈ (T.yWalk hxy.2.1).support := by
  obtain ⟨x, y, hxy, hsup⟩ := T.mem_vertexSet_coreGraph_iff.mp hwH
  rw [cycleWalk, Walk.support_append, List.mem_append, crossPath_support, List.mem_append] at hsup
  rcases hsup with hxy_sup | hrev
  · exact ⟨x, y, hxy, hxy_sup⟩
  · have hqr := List.mem_of_mem_tail hrev
    rw [Walk.support_reverse, List.mem_reverse, mem_support_qSeg_iff] at hqr
    obtain ⟨i, _, hib, rfl⟩ := hqr
    exact (hon ⟨i, hib.trans (T.yIdx_le_radNat hxy.2.1), rfl⟩).elim

/-- Every retained `X` vertex outside `Q` lies on `xWalk` for some noncritical crossing pair. -/
theorem exists_mem_xWalk_of_mem_coreGraph {u : V} (huH : u ∈ V(T.coreGraph))
    (huX : u ∈ partX G T.p T.q) (hon : ¬ ∃ i ≤ radNat G, T.Q.getVert i = u) :
    ∃ x y, ∃ hxy : T.IsNoncritCross x y, u ∈ (T.xWalk hxy.1).support := by
  obtain ⟨x, y, hxy, hx | hy⟩ := T.mem_crossPath_of_not_onQ huH hon
  · exact ⟨x, y, hxy, hx⟩
  · exact (disjoint_partX_partY huX (T.yWalk_support_props hxy.2.1 hy).1).elim

/-- Every retained `Y` vertex outside `Q` lies on `yWalk` for some noncritical crossing pair. -/
theorem exists_mem_yWalk_of_mem_coreGraph {v : V} (hvH : v ∈ V(T.coreGraph))
    (hvY : v ∈ partY G T.p T.q) (hon : ¬ ∃ i ≤ radNat G, T.Q.getVert i = v) :
    ∃ x y, ∃ hxy : T.IsNoncritCross x y, v ∈ (T.yWalk hxy.2.1).support := by
  obtain ⟨x, y, hxy, hx | hy⟩ := T.mem_crossPath_of_not_onQ hvH hon
  · exact (disjoint_partX_partY (T.xWalk_support_props hxy.1 hx).1 hvY).elim
  · exact ⟨x, y, hxy, hy⟩

/-- Every `x ∈ V(coreGraph) ∩ X` has its entire `xWalk` retained inside `coreGraph`. -/
theorem xWalk_edges_subset_coreGraph {x : V} (hxH : x ∈ V(T.coreGraph))
    (hx : x ∈ partX G T.p T.q) : ∀ e, e ∈ (T.xWalk hx).edges → e ∈ E(T.coreGraph) := by
  by_cases hon : ∃ i ≤ radNat G, T.Q.getVert i = x
  · obtain ⟨i, hi, rfl⟩ := hon
    have hd := (dist_getVert_of_geodesic T.hG (T.hQ.trans T.hpq.symm) (T.hQ.symm ▸ hi)).1
    have hlen : (T.xWalk hx).length = 0 := by
      rw [T.xWalk_length, hd, T.xIdx_getVert hi, Nat.sub_self]
    rw [Walk.length_eq_zero_iff, ← Walk.edges_eq_nil] at hlen; simp [hlen]
  · obtain ⟨x₀, y₀, hxy₀, hmem⟩ := T.exists_mem_xWalk_of_mem_coreGraph hxH hx hon
    exact fun e he ↦ T.crossPath_edges_subset_coreGraph hxy₀ e (by
      rw [crossPath_edges, List.mem_append]
      exact Or.inl ((T.xWalk_edges_subset_of_mem_support hxy₀.1 hx hmem).2 he))

/-- Every `y ∈ V(coreGraph) ∩ Y` has its entire `yWalk` retained inside `coreGraph`. -/
theorem yWalk_edges_subset_coreGraph {y : V} (hyH : y ∈ V(T.coreGraph))
    (hy : y ∈ partY G T.p T.q) : ∀ e, e ∈ (T.yWalk hy).edges → e ∈ E(T.coreGraph) := by
  by_cases hon : ∃ i ≤ radNat G, T.Q.getVert i = y
  · obtain ⟨i, hi, rfl⟩ := hon
    have hic := (getVert_mem_partY_iff T.hG T.heven T.hpq T.hQ hi).mp hy
    have hlen : (T.yWalk hy).length = 0 := by
      rw [T.yWalk_length, T.rankY_getVert i hic hi, T.yIdx_getVert hi, Nat.sub_self]
    rw [Walk.length_eq_zero_iff, ← Walk.edges_eq_nil] at hlen; simp [hlen]
  · obtain ⟨x₀, y₀, hxy₀, hmem⟩ := T.exists_mem_yWalk_of_mem_coreGraph hyH hy hon
    exact fun e he ↦ T.crossPath_edges_subset_coreGraph hxy₀ e (by
      rw [crossPath_edges, List.mem_append, List.mem_cons]
      exact Or.inr (Or.inr ((T.yWalk_edges_subset_of_mem_support hxy₀.2.1 hy hmem).2 he)))

lemma qSeg_reverse_edges_subset_coreGraph (a b : ℕ) (hab : a ≤ b) (hb : b ≤ radNat G)
    (ha : T.qMinIdx ≤ a) (hbmax : b ≤ T.qMaxIdx) :
    ∀ e, e ∈ (T.qSeg a b hab hb).reverse.edges → e ∈ E(T.coreGraph) := by
  intro e he; rw [Walk.edges_reverse, List.mem_reverse, mem_edges_qSeg_iff] at he
  obtain ⟨i, hai, hib, rfl⟩ := he
  exact (T.getVert_edge_mem_coreGraph_iff (lt_of_lt_of_le hib hb)).mpr
    ⟨ha.trans hai, lt_of_lt_of_le hib hbmax⟩

/-- The 4 branches of `IsCoreStep` are pairwise disjoint on any ordered pair `(u, v)`. -/
theorem isCoreStep_branches_disjoint (u v : V) :
    let B₁ := u ∈ partX G T.p T.q ∧ v ∈ partX G T.p T.q ∧ G.dist T.p u + 1 = G.dist T.p v ∧
      ¬ ∃ i ≤ radNat G, T.Q.getVert i = v
    let B₂ := u ∈ partY G T.p T.q ∧ v ∈ partY G T.p T.q ∧ T.rankY v + 1 = T.rankY u ∧
      ¬ ∃ i ≤ radNat G, T.Q.getVert i = u
    let B₃ := T.IsNoncritCross u v
    let B₄ := ∃ j < radNat G, u = T.Q.getVert (j + 1) ∧ v = T.Q.getVert j
    ¬ (B₁ ∧ B₂) ∧ ¬ (B₁ ∧ B₃) ∧ ¬ (B₁ ∧ B₄) ∧ ¬ (B₂ ∧ B₃) ∧ ¬ (B₂ ∧ B₄) ∧ ¬ (B₃ ∧ B₄) :=
  ⟨fun ⟨h1, h2⟩ ↦ disjoint_partX_partY h1.1 h2.1,
   fun ⟨h1, h3⟩ ↦ disjoint_partX_partY h1.2.1 h3.2.1,
   fun ⟨h1, j, hj, _, hv⟩ ↦ h1.2.2.2 ⟨j, hj.le, hv.symm⟩,
   fun ⟨h2, h3⟩ ↦ disjoint_partX_partY h3.1 h2.1,
   fun ⟨h2, j, hj, hu, _⟩ ↦ h2.2.2.2 ⟨j + 1, hj, hu.symm⟩,
   fun ⟨h3, j, hj, hu, hv⟩ ↦
     T.not_both_onQ_of_isNoncritCross h3 ⟨j + 1, hj, hu.symm⟩ ⟨j, hj.le, hv.symm⟩⟩

private lemma not_isCoreStep_both {e : Sym2 V} {u v : V} (huv : T.IsCoreStep e u v)
    (hvu : T.IsCoreStep e v u) : False := by
  have notQ (a b : V) (h1 : T.IsCoreStep e a b)
      (h2 : ∃ j < radNat G, b = T.Q.getVert (j + 1) ∧ a = T.Q.getVert j) : False := by
    obtain ⟨j, hj, hb, ha⟩ := h2
    rcases h1.2 with c1 | c2 | c3 | ⟨k, hk, ha', hb'⟩
    · exact c1.2.2.2 ⟨j + 1, hj, hb.symm⟩
    · exact c2.2.2.2 ⟨j, hj.le, ha.symm⟩
    · exact T.not_both_onQ_of_isNoncritCross c3 ⟨j, hj.le, ha.symm⟩ ⟨j + 1, hj, hb.symm⟩
    · have := T.getVert_inj hj.le hk (ha.symm.trans ha')
      have := T.getVert_inj hj hk.le (hb.symm.trans hb'); omega
  rcases huv.2 with c1 | c2 | c3 | c4
  · rcases hvu.2 with d1 | d2 | d3 | d4 <;>
      [omega; exact disjoint_partX_partY c1.2.1 d2.1;
       exact disjoint_partX_partY c1.1 d3.2.1; exact notQ u v huv d4]
  · rcases hvu.2 with d1 | d2 | d3 | d4 <;>
      [exact disjoint_partX_partY d1.1 c2.2.1; omega;
       exact disjoint_partX_partY d3.1 c2.2.1; exact notQ u v huv d4]
  · rcases hvu.2 with d1 | d2 | d3 | d4 <;>
      [exact disjoint_partX_partY d1.1 c3.2.1; exact disjoint_partX_partY c3.1 d2.2.1;
       exact disjoint_partX_partY d3.1 c3.2.1; exact notQ u v huv d4]
  · exact notQ v u hvu c4

/-- `IsCoreStep` uniquely determines the ordered endpoints `(u, v)` of any edge `e`. -/
theorem isCoreStep_unique {e : Sym2 V} {u₁ v₁ u₂ v₂ : V} (h1 : T.IsCoreStep e u₁ v₁)
    (h2 : T.IsCoreStep e u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ :=
  (Sym2.eq_iff.mp (h1.1.symm.trans h2.1)).elim id
    (fun ⟨hu, hv⟩ ↦ (T.not_isCoreStep_both h1 (hu ▸ hv ▸ h2)).elim)

private lemma exists_isLink_and_isCoreStep (e : E(T.coreGraph)) :
    ∃ p : V × V, T.coreGraph.IsLink e.1 p.1 p.2 ∧ T.IsCoreStep e.1 p.1 p.2 := by
  obtain ⟨x, y, hxy, he⟩ := T.mem_edgeSet_coreGraph_iff.mp e.2
  obtain ⟨u, v, hlinkG, hstep⟩ := mem_edges_of_directedSteps (T.cycleWalk_isCoreStep hxy) he
  exact ⟨(u, v), T.coreGraph_isLink_iff.mpr ⟨hlinkG, e.2⟩, hstep⟩

/-- Strong orientation of `T.coreGraph` assigning each edge its common cycle direction. -/
noncomputable def coreOrient : T.coreGraph.Orientation where
  tail e :=
    let h := Classical.choose_spec (T.exists_isLink_and_isCoreStep e)
    ⟨(Classical.choose (T.exists_isLink_and_isCoreStep e)).1, h.1.left_mem⟩
  head e :=
    let h := Classical.choose_spec (T.exists_isLink_and_isCoreStep e)
    ⟨(Classical.choose (T.exists_isLink_and_isCoreStep e)).2, h.1.right_mem⟩
  isLink e := (Classical.choose_spec (T.exists_isLink_and_isCoreStep e)).1

/-- Every edge of `T.coreGraph` satisfies `IsCoreStep` from its `tail` to its `head`. -/
theorem isCoreStep_coreOrient (e : E(T.coreGraph)) :
    T.IsCoreStep e.1 (T.coreOrient.tail e : V) (T.coreOrient.head e : V) :=
  (Classical.choose_spec (T.exists_isLink_and_isCoreStep e)).2

/-- Exact 4-class characterization of `(tail e, head e)` on `E(T.coreGraph)` with `Q`-index
bounds `qMinIdx ≤ j < qMaxIdx` on reversed `Q` steps. -/
theorem coreOrient_edge_cases (e : E(T.coreGraph)) :
    let u : V := (T.coreOrient.tail e : V); let v : V := (T.coreOrient.head e : V)
    e.1 = s(u, v) ∧
      ((u ∈ partX G T.p T.q ∧ v ∈ partX G T.p T.q ∧ G.dist T.p u + 1 = G.dist T.p v ∧
          ¬ ∃ i ≤ radNat G, T.Q.getVert i = v) ∨
       (u ∈ partY G T.p T.q ∧ v ∈ partY G T.p T.q ∧ T.rankY v + 1 = T.rankY u ∧
          ¬ ∃ i ≤ radNat G, T.Q.getVert i = u) ∨
       T.IsNoncritCross u v ∨
       (∃ j, T.qMinIdx ≤ j ∧ j < T.qMaxIdx ∧ u = T.Q.getVert (j + 1) ∧ v = T.Q.getVert j)) := by
  obtain ⟨heq, hcases⟩ := T.isCoreStep_coreOrient e; refine ⟨heq, ?_⟩
  rcases hcases with c1 | c2 | c3 | ⟨j, hj, hu, hv⟩
  · exact Or.inl c1
  · exact Or.inr (Or.inl c2)
  · exact Or.inr (Or.inr (Or.inl c3))
  · have hmem : s(T.Q.getVert j, T.Q.getVert (j + 1)) ∈ E(T.coreGraph) := by
      have : e.1 = s(T.Q.getVert j, T.Q.getVert (j + 1)) := by rw [heq, hu, hv, Sym2.eq_swap]
      exact this ▸ e.2
    obtain ⟨hlo, hhi⟩ := (T.getVert_edge_mem_coreGraph_iff hj).mp hmem
    exact Or.inr (Or.inr (Or.inr ⟨j, hlo, hhi, hu, hv⟩))

theorem coreOrient_tail_head_of_isCoreStep (e : E(T.coreGraph)) {u v : V}
    (hstep : T.IsCoreStep e.1 u v) :
    (T.coreOrient.tail e : V) = u ∧ (T.coreOrient.head e : V) = v :=
  T.isCoreStep_unique (T.isCoreStep_coreOrient e) hstep

theorem followsOrientation_of_isCoreStep {u v : V} {p : T.coreGraph.Walk u v}
    (hp : DirectedSteps T.IsCoreStep p) : p.FollowsOrientation T.coreOrient :=
  followsOrientation_of_directedSteps (fun e _ _ h ↦ T.coreOrient_tail_head_of_isCoreStep e h) hp

theorem isCoreStep_of_followsOrientation {u v : V} {p : T.coreGraph.Walk u v}
    (hp : p.FollowsOrientation T.coreOrient) : DirectedSteps T.IsCoreStep p :=
  directedSteps_of_followsOrientation T.isCoreStep_coreOrient hp

theorem followsOrientation_transfer {u v : V} (w : (Graph.ofSimpleGraph G).Walk u v)
    (hwE : ∀ e, e ∈ w.edges → e ∈ E(T.coreGraph)) (hwD : DirectedSteps T.IsCoreStep w) :
    (w.transfer T.coreGraph_le hwE).FollowsOrientation T.coreOrient :=
  T.followsOrientation_of_isCoreStep ((directedSteps_transfer _ T.coreGraph_le w hwE).mpr hwD)

theorem coreCycleWalk_followsOrientation {x y : V} (hxy : T.IsNoncritCross x y) :
    (T.coreCycleWalk hxy).FollowsOrientation T.coreOrient :=
  T.followsOrientation_transfer _ _ (T.cycleWalk_isCoreStep hxy)

theorem crossPath_followsOrientation {x y : V} (hxy : T.IsNoncritCross x y) :
    ((T.crossPath hxy).transfer T.coreGraph_le
      (T.crossPath_edges_subset_coreGraph hxy)).FollowsOrientation T.coreOrient :=
  T.followsOrientation_transfer _ _ (T.crossPath_isCoreStep hxy)

theorem xWalk_followsOrientation {x : V} (hxH : x ∈ V(T.coreGraph)) (hx : x ∈ partX G T.p T.q) :
    ((T.xWalk hx).transfer T.coreGraph_le
      (T.xWalk_edges_subset_coreGraph hxH hx)).FollowsOrientation T.coreOrient :=
  T.followsOrientation_transfer _ _ (T.xWalk_isCoreStep hx)

theorem yWalk_followsOrientation {y : V} (hyH : y ∈ V(T.coreGraph)) (hy : y ∈ partY G T.p T.q) :
    ((T.yWalk hy).transfer T.coreGraph_le
      (T.yWalk_edges_subset_coreGraph hyH hy)).FollowsOrientation T.coreOrient :=
  T.followsOrientation_transfer _ _ (T.yWalk_isCoreStep hy)

theorem qSeg_reverse_followsOrientation (a b : ℕ) (hab : a ≤ b) (hb : b ≤ radNat G)
    (ha : T.qMinIdx ≤ a) (hbmax : b ≤ T.qMaxIdx) :
    ((T.qSeg a b hab hb).reverse.transfer T.coreGraph_le
      (T.qSeg_reverse_edges_subset_coreGraph a b hab hb ha hbmax)).FollowsOrientation
      T.coreOrient :=
  T.followsOrientation_transfer _ _ (T.qSeg_reverse_isCoreStep a b hab hb)

/-- `T.coreOrient` is strongly connected on `V(T.coreGraph)`. -/
theorem coreOrient_stronglyConnected :
    @Quiver.IsStronglyConnected V(T.coreGraph) ⟨T.coreOrient.Hom⟩ := by
  classical
  intro u v
  obtain ⟨x₁, y₁, hxy₁, hu₁⟩ := T.mem_vertexSet_coreGraph_iff.mp u.2
  obtain ⟨x₂, y₂, hxy₂, hv₂⟩ := T.mem_vertexSet_coreGraph_iff.mp v.2
  let c₁ := T.coreCycleWalk hxy₁; let c₂ := T.coreCycleWalk hxy₂
  have hs₁ := T.isCoreStep_of_followsOrientation (T.coreCycleWalk_followsOrientation hxy₁)
  have hs₂ := T.isCoreStep_of_followsOrientation (T.coreCycleWalk_followsOrientation hxy₂)
  have hu_mem : u.1 ∈ c₁.support := by simpa [c₁, coreCycleWalk] using hu₁
  have hc₁_mem : T.Q.getVert T.c ∈ c₁.support := by
    simpa [c₁, coreCycleWalk] using T.critVert_mem_cycleWalk_support hxy₁
  have hc₂_mem : T.Q.getVert T.c ∈ c₂.support := by
    simpa [c₂, coreCycleWalk] using T.critVert_mem_cycleWalk_support hxy₂
  have hv_mem : v.1 ∈ c₂.support := by simpa [c₂, coreCycleWalk] using hv₂
  let w₁ := (c₁.dropUntil u.1 hu_mem).append (c₁.takeUntil (T.Q.getVert T.c) hc₁_mem)
  let w₂ := (c₂.dropUntil (T.Q.getVert T.c) hc₂_mem).append (c₂.takeUntil v.1 hv_mem)
  have hw : DirectedSteps T.IsCoreStep (w₁.append w₂) := by
    simp only [w₁, w₂, directedSteps_append]
    exact ⟨⟨directedSteps_dropUntil hs₁ hu_mem, directedSteps_takeUntil hs₁ hc₁_mem⟩,
      ⟨directedSteps_dropUntil hs₂ hc₂_mem, directedSteps_takeUntil hs₂ hv_mem⟩⟩
  exact (T.coreOrient.nonempty_arrowWalk_iff u v).mpr
    ⟨w₁.append w₂, T.followsOrientation_of_isCoreStep hw⟩

/-- Any ambient walk `w` from `u` to `v` whose edges lie in `E(T.coreGraph)` and whose steps
satisfy `T.IsCoreStep` bounds `T.coreOrient.dist` by `w.length`. -/
theorem coreOrient_dist_le_length {u v : V} (hu : u ∈ V(T.coreGraph)) (hv : v ∈ V(T.coreGraph))
    (w : (Graph.ofSimpleGraph G).Walk u v) (hwE : ∀ e, e ∈ w.edges → e ∈ E(T.coreGraph))
    (hwD : DirectedSteps T.IsCoreStep w) : T.coreOrient.dist ⟨u, hu⟩ ⟨v, hv⟩ ≤ w.length := by
  let wH : T.coreGraph.Walk u v := w.transfer T.coreGraph_le hwE
  have hfol : wH.FollowsOrientation T.coreOrient := T.followsOrientation_transfer w hwE hwD
  have hlen : (wH.toOriented hfol hu).length = w.length := by
    rw [Walk.length_toOriented, Walk.length_transfer]
  exact (T.coreOrient.dist_le_length_of_isStronglyConnected T.coreOrient_stronglyConnected
    (wH.toOriented hfol hu)).trans_eq hlen

/-- `T.coreOrient` directs `criticalEdge = s(Q_c, Q_{c+1})` from `Q_{c+1}` to `Q_c`. -/
theorem coreOrient_criticalEdge :
    let e : E(T.coreGraph) := ⟨T.criticalEdge, T.criticalEdge_mem_coreGraph⟩
    (T.coreOrient.tail e : V) = T.Q.getVert (T.c + 1) ∧
      (T.coreOrient.head e : V) = T.Q.getVert T.c :=
  T.coreOrient_tail_head_of_isCoreStep ⟨T.criticalEdge, T.criticalEdge_mem_coreGraph⟩
    ⟨Sym2.eq_swap, Or.inr (Or.inr (Or.inr ⟨T.c, T.c_lt_radNat, rfl, rfl⟩))⟩

/-- `Q_{c+1} → Q_c` is the unique arc of `T.coreOrient` directed from `Y` to `X`. -/
theorem coreOrient_unique_partY_to_partX (e : E(T.coreGraph))
    (htail : (T.coreOrient.tail e : V) ∈ partY G T.p T.q)
    (hhead : (T.coreOrient.head e : V) ∈ partX G T.p T.q) :
    (T.coreOrient.tail e : V) = T.Q.getVert (T.c + 1) ∧
      (T.coreOrient.head e : V) = T.Q.getVert T.c ∧ e.1 = T.criticalEdge := by
  obtain ⟨heq, hcases⟩ := T.isCoreStep_coreOrient e
  rcases hcases with c1 | c2 | c3 | ⟨j, hj, hu, hv⟩
  · exact (disjoint_partX_partY c1.1 htail).elim
  · exact (disjoint_partX_partY hhead c2.2.1).elim
  · exact (disjoint_partX_partY c3.1 htail).elim
  · have hjc1 := (getVert_mem_partY_iff T.hG T.heven T.hpq T.hQ hj).mp (hu ▸ htail)
    have hjc2 := (getVert_mem_partX_iff T.hG T.heven T.hpq T.hQ hj.le).mp (hv ▸ hhead)
    rw [← T.c_def] at hjc1 hjc2; have hj_eq : j = T.c := by omega
    subst hj_eq; exact ⟨hu, hv, by rw [heq, hu, hv, criticalEdge_def, Sym2.eq_swap]⟩

end FiniteGraph
end

end AlignedTrees

/-- For any subgraph `H ≤ Graph.ofSimpleGraph G` whose vertex set contains the endpoints of every
crossing edge of `G`, every connected component `K` of `(Graph.ofSimpleGraph G).deleteVerts V(H)`
together with all its attachments in `V(H)` lies entirely in `partX` or entirely in `partY`. -/
theorem outsideComponent_subset_partX_or_partY {V : Type*} {G : SimpleGraph V} {p q : V}
    {H K : Graph V (Sym2 V)}
    (hcross : ∀ x ∈ partX G p q, ∀ y ∈ partY G p q, G.Adj x y → x ∈ V(H) ∧ y ∈ V(H))
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H))) :
    V(K) ∪ {s ∈ V(H) | ∃ u ∈ V(K), G.Adj u s} ⊆ partX G p q ∨
      V(K) ∪ {s ∈ V(H) | ∃ u ∈ V(K), G.Adj u s} ⊆ partY G p q := by
  have hnotH : ∀ u ∈ V(K), u ∉ V(H) := fun u hu ↦
    ((Graph.vertexSet_deleteVerts _ _) ▸ hK.le.vertexSet_mono hu).2
  have hno_cross : ∀ {a b : V}, K.Reachable a b → a ∈ partX G p q → b ∈ partY G p q → False := by
    intro a b hreach ha hb
    obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hreach
    obtain ⟨_, x, y, hlink, hx, hy⟩ := exists_cross_isLink_of_walk w ha hb
    have hlinkG := hlink.mono (hK.le.trans Graph.deleteVerts_le)
    rw [Graph.ofSimpleGraph_isLink] at hlinkG; rcases hlinkG with ⟨rfl, hadj⟩
    rw [SimpleGraph.mem_edgeSet] at hadj
    exact hnotH x hlink.left_mem (hcross x hx y hy hadj).1
  obtain ⟨v₀, hv₀⟩ := hK.nonempty
  by_cases hv₀X : v₀ ∈ partX G p q
  · refine Or.inl ?_
    have hVK : V(K) ⊆ partX G p q := fun u hu ↦ by
      by_contra huX; exact hno_cross (hK.connected.reachable hv₀ hu) hv₀X (notMem_partX_iff.mp huX)
    rintro z (hzK | ⟨_, u, huK, hadj⟩)
    · exact hVK hzK
    · by_contra hzX; exact hnotH u huK (hcross u (hVK huK) z (notMem_partX_iff.mp hzX) hadj).1
  · refine Or.inr ?_
    have hv₀Y : v₀ ∈ partY G p q := notMem_partX_iff.mp hv₀X
    have hVK : V(K) ⊆ partY G p q := fun u hu ↦ by
      by_contra huY; exact hno_cross (hK.connected.reachable hu hv₀) (notMem_partY_iff.mp huY) hv₀Y
    rintro z (hzK | ⟨_, u, huK, hadj⟩)
    · exact hVK hzK
    · by_contra hzY; exact hnotH u huK (hcross z (notMem_partY_iff.mp hzY) u (hVK huK) hadj.symm).2

/-- Every connected component of `G - V(T.coreGraph)` and all its attachments in `T.coreGraph`
lie entirely in `partX` or entirely in `partY`. -/
theorem AlignedTrees.outsideComponent_subset_partX_or_partY {V : Type*} [Finite V]
    {G : SimpleGraph V} (T : AlignedTrees G) {K : Graph V (Sym2 V)}
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(T.coreGraph))) :
    V(K) ∪ {s ∈ V(T.coreGraph) | ∃ u ∈ V(K), G.Adj u s} ⊆ partX G T.p T.q ∨
      V(K) ∪ {s ∈ V(T.coreGraph) | ∃ u ∈ V(K), G.Adj u s} ⊆ partY G T.p T.q :=
  Papers.arxiv_2610_09648.outsideComponent_subset_partX_or_partY
    (fun _ hx _ hy hadj ↦ T.mem_coreGraph_of_cross hx hy hadj) hK

end Papers.arxiv_2610_09648
