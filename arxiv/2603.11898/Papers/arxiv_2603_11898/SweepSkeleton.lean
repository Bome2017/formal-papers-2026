module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Frank Staals, "On
   strictly output sensitive color frequency reporting", arXiv:2603.11898,
   https://arxiv.org/abs/2603.11898, DOI: https://doi.org/10.46298/dmtcs.17715. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11898.StripPartition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6 Support: Linear-Space Strip-Tree Skeleton and Offline Query Distribution

Provides the reusable `O(n)`-space `s`-ary strip-tree skeleton (`SweepSkel`) and `O(m log n)`
query-distribution routine (`distributeQueriesTimed`) shared by both Section 6 offline algorithms:
* `lem:dominanceOfflineSweep` (`OfflineSweep.lean`, `d ≥ 2`), and
* the 2D 3-sided offline theorem (`OfflineThreeSided.lean`, joint `y`-strip twin-path sweep).

Unlike the static online trees in `TwoDimDominance.lean` / `TradeoffStructure.lean`, `SweepSkel`
stores input points ONLY at `.xLeaf` nodes (zero duplicated `prefPts` lists), achieving linear
`≤ 6 * n + 1` space while supporting `O(log n)` per-query leaf routing without sorting queries.

## Main definitions

* `SweepSkel`, `SweepSkel.size`, `SweepSkel.nodeCount`, `SweepSkel.points`, `SweepSkel.ofRouter`.
* `buildSweepSkelTimed`, `routeSweepQuery`, `distributeQueriesTimed`.
* `SweepSkel.ValidTree`, `SweepSkel.ValidRouter`, `QueryBucketsValid`.

## Main results

* `sweepValid_bounds`, `buildSweepSkelTimed_spec`, `routeSweepQuery_spec`,
  `distributeQueriesTimed_spec`.
-/

public section

namespace Papers.arxiv_2603_11898

/-! ### Linear-Space Strip-Tree Skeleton (`SweepSkel`) -/

/-- Linear-space `s`-ary strip-tree skeleton storing input items ONLY at `.xLeaf` nodes (numbered
sequentially `0, 1, ..., numLeaves - 1` from left to right). -/
public inductive SweepSkel (α γ : Type*) where
  /-- Empty skeleton (no points). -/
  | empty
  /-- Single-coordinate leaf holding items with key `x0` and sequential leaf index `leafId`. -/
  | xLeaf (leafId : ℕ) (x0 : α) (pts : List γ)
  /-- Start of a new `s`-ary strip level (resets `prefAcc := []` during left-to-right DFS). -/
  | level (root : SweepSkel α γ)
  /-- Balanced binary router node splitting strips inside a single `s`-ary level on `splitX`. -/
  | router (splitX : α) (left right : SweepSkel α γ)
  /-- One strip `S_i` inside an `s`-ary level with minimum key `minX` and recursive `child`. -/
  | strip (minX : α) (child : SweepSkel α γ)

/-- Total memory footprint (nodes + leaf items) of a `SweepSkel`. -/
@[expose] public def SweepSkel.size {α γ : Type*} : SweepSkel α γ → ℕ
  | .empty => 1
  | .xLeaf _ _ pts => pts.length + 1
  | .level root => root.size + 1
  | .router _ l r => l.size + r.size + 1
  | .strip _ child => child.size + 1

/-- Total number of structural nodes in a `SweepSkel`. -/
@[expose] public def SweepSkel.nodeCount {α γ : Type*} : SweepSkel α γ → ℕ
  | .empty => 1
  | .xLeaf _ _ _ => 1
  | .level root => root.nodeCount + 1
  | .router _ l r => l.nodeCount + r.nodeCount + 1
  | .strip _ child => child.nodeCount + 1

/-- Node count of `.empty` is `1`. -/
@[simp] public theorem SweepSkel.nodeCount_empty {α γ : Type*} :
    (SweepSkel.empty : SweepSkel α γ).nodeCount = 1 := rfl

/-- Node count of `.xLeaf` is `1`. -/
@[simp] public theorem SweepSkel.nodeCount_xLeaf {α γ : Type*} (lid : ℕ) (x0 : α) (pts : List γ) :
    (SweepSkel.xLeaf lid x0 pts).nodeCount = 1 := rfl

/-- Node count of `.level`. -/
@[simp] public theorem SweepSkel.nodeCount_level {α γ : Type*} (root : SweepSkel α γ) :
    (SweepSkel.level root).nodeCount = root.nodeCount + 1 := rfl

/-- Node count of `.router`. -/
@[simp] public theorem SweepSkel.nodeCount_router {α γ : Type*} (sp : α) (l r : SweepSkel α γ) :
    (SweepSkel.router sp l r).nodeCount = l.nodeCount + r.nodeCount + 1 := rfl

/-- Node count of `.strip`. -/
@[simp] public theorem SweepSkel.nodeCount_strip {α γ : Type*} (minX : α) (child : SweepSkel α γ) :
    (SweepSkel.strip minX child).nodeCount = child.nodeCount + 1 := rfl

/-- All items stored in a `SweepSkel` in left-to-right order. -/
@[expose] public def SweepSkel.points {α γ : Type*} : SweepSkel α γ → List γ
  | .empty => []
  | .xLeaf _ _ pts => pts
  | .level root => root.points
  | .router _ l r => l.points ++ r.points
  | .strip _ child => child.points

/-- Points of `.empty` are empty. -/
@[simp] public theorem SweepSkel.points_empty {α γ : Type*} :
    (SweepSkel.empty : SweepSkel α γ).points = [] := rfl

/-- Points of `.xLeaf`. -/
@[simp] public theorem SweepSkel.points_xLeaf {α γ : Type*} (lid : ℕ) (x0 : α) (pts : List γ) :
    (SweepSkel.xLeaf lid x0 pts).points = pts := rfl

/-- Points of `.level`. -/
@[simp] public theorem SweepSkel.points_level {α γ : Type*} (root : SweepSkel α γ) :
    (SweepSkel.level root).points = root.points := rfl

/-- Points of `.router`. -/
@[simp] public theorem SweepSkel.points_router {α γ : Type*} (sp : α) (l r : SweepSkel α γ) :
    (SweepSkel.router sp l r).points = l.points ++ r.points := rfl

/-- Points of `.strip`. -/
@[simp] public theorem SweepSkel.points_strip {α γ : Type*} (minX : α) (child : SweepSkel α γ) :
    (SweepSkel.strip minX child).points = child.points := rfl

/-- Convert a `RouterTree` of strip subtrees into `.router`/`.strip` nodes of `SweepSkel`. -/
@[expose] public def SweepSkel.ofRouter {α γ : Type*} :
    RouterTree α (SweepSkel α γ) → SweepSkel α γ
  | .leaf _ nd => nd
  | .branch sp l r => .router sp (ofRouter l) (ofRouter r)

/-- Build the strip entries for one `s`-ary level while threading sequential leaf IDs. -/
public def buildSweepStripsTimed {α γ : Type*}
    (buildChild : ℕ → List (KeyRun α γ) → Timed (SweepSkel α γ × ℕ)) :
    ℕ → List (Strip α γ) → Timed (List (α × SweepSkel α γ) × ℕ)
  | nextId, [] => ⟨([], nextId), 1⟩
  | nextId, st :: rest =>
    let rChild := buildChild nextId st.runs
    let rRest := buildSweepStripsTimed buildChild rChild.val.2 rest
    ⟨((st.minKey, .strip st.minKey rChild.val.1) :: rRest.val.1, rRest.val.2),
      rChild.steps + rRest.steps + 1⟩

/-- Recursive `s`-ary strip-tree skeleton builder with explicit depth budget and leaf ID counter. -/
public def buildSweepSkelAux {α γ : Type*} (s : ℕ) :
    ℕ → ℕ → List (KeyRun α γ) → Timed (SweepSkel α γ × ℕ)
  | _, nextId, [] => ⟨(.empty, nextId), 1⟩
  | _, nextId, [r] => ⟨(.xLeaf nextId r.key r.items, nextId + 1), r.items.length + 1⟩
  | 0, nextId, _ :: _ :: _ => ⟨(.empty, nextId), 1⟩
  | depth + 1, nextId, r₁ :: r₂ :: rest =>
    let runs := r₁ :: r₂ :: rest
    let N := (flattenRuns runs).length
    let cap := (N + s - 1) / s
    let rPart := partitionRuns cap runs
    let rEnt := buildSweepStripsTimed (buildSweepSkelAux s depth) nextId rPart.val
    match rEnt.val.1 with
    | [] => ⟨(.empty, rEnt.val.2), rPart.steps + rEnt.steps + 1⟩
    | e :: es =>
      let rRt := RouterTree.ofNonempty (e :: es) (List.cons_ne_nil e es)
      ⟨(.level (SweepSkel.ofRouter rRt.val.1), rEnt.val.2),
        rPart.steps + rEnt.steps + rRt.steps + N + 1⟩

/-- Build a linear-space `s`-ary `SweepSkel` on `P` keyed by `key : γ → α`, returning
`(skel, numLeaves)` in `O(n log n)` steps. -/
public def buildSweepSkelTimed {α γ : Type*} [LinearOrder α] (key : γ → α) (s : ℕ) (P : List γ) :
    Timed (SweepSkel α γ × ℕ) :=
  let rSort := mergeSortTimed key P
  let rGrp := groupByKey key rSort.val
  let depth := Nat.clog s (max 1 P.length)
  let rSkel := buildSweepSkelAux s depth 0 rGrp.val
  ⟨rSkel.val, rSort.steps + rGrp.steps + rSkel.steps⟩

/-! ### Structural Validity Invariants (`ValidTree` & `ValidRouter`) -/

mutual
/-- Structural validity of a `SweepSkel` subtree (`.empty`, `.xLeaf`, or `.level`), tracking
level-depth budget `depth`, fanout `s`, and sequential leaf-ID interval `[id0, id1)`. -/
@[expose] public def SweepSkel.ValidTree {α γ : Type*} [LinearOrder α] (key : γ → α) (s : ℕ) :
    ℕ → ℕ → ℕ → SweepSkel α γ → Prop
  | _, id0, id1, .empty => id0 = id1
  | _, id0, id1, .xLeaf lid x0 pts =>
      lid = id0 ∧ id1 = id0 + 1 ∧ pts ≠ [] ∧ ∀ p ∈ pts, key p = x0
  | 0, _, _, .level _ => False
  | depth + 1, id0, id1, .level root =>
      ∃ rtH strips, 2 ≤ strips ∧ strips ≤ 2 * s ∧ rtH ≤ Nat.clog 2 s + 1 ∧
        SweepSkel.ValidRouter key s depth rtH strips id0 id1 root
  | _, _, _, .router _ _ _ => False
  | _, _, _, .strip _ _ => False
/-- Structural validity of the binary router-tree inside a single `s`-ary `.level` of `SweepSkel`,
tracking child level-depth `depth`, binary router height `rtH`, strip count `strips`, and leaf-ID
interval `[id0, id1)`. -/
@[expose] public def SweepSkel.ValidRouter {α γ : Type*} [LinearOrder α] (key : γ → α) (s : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → SweepSkel α γ → Prop
  | depth, rtH, strips, id0, id1, .strip minX child =>
      rtH = 0 ∧ strips = 1 ∧ SweepSkel.ValidTree key s depth id0 id1 child ∧
        child.points ≠ [] ∧ (∀ p ∈ child.points, minX ≤ key p) ∧
        (∃ p ∈ child.points, key p = minX)
  | depth, rtH, strips, id0, id1, .router sp l r =>
      ∃ hL hR sL sR idm,
        rtH = max hL hR + 1 ∧ strips = sL + sR ∧
        SweepSkel.ValidRouter key s depth hL sL id0 idm l ∧
        SweepSkel.ValidRouter key s depth hR sR idm id1 r ∧
        (∀ p ∈ l.points, key p < sp) ∧
        (∀ p ∈ r.points, sp ≤ key p) ∧
        (∃ p ∈ r.points, key p = sp)
  | _, _, _, _, _, _ => False
end

/-- Validity of `.empty` forces `id0 = id1`. -/
public theorem SweepSkel.ValidTree.empty_eq {α γ : Type*} [LinearOrder α] {key : γ → α}
    {s depth id0 id1 : ℕ} (h : SweepSkel.ValidTree key s depth id0 id1 .empty) : id0 = id1 := h

/-- Exact decomposition `nd.size = nd.points.length + nd.nodeCount`. -/
public theorem SweepSkel.size_eq_points_add_nodes {α γ : Type*} (nd : SweepSkel α γ) :
    nd.size = nd.points.length + nd.nodeCount := by
  induction nd with
  | empty => rfl
  | xLeaf _ _ _ => simp [SweepSkel.size, SweepSkel.points, SweepSkel.nodeCount]
  | level r ih => simp [SweepSkel.size, SweepSkel.points, SweepSkel.nodeCount]; omega
  | router _ l r ihl ihr =>
    simp [SweepSkel.size, SweepSkel.points, SweepSkel.nodeCount]; omega
  | strip _ c ih => simp [SweepSkel.size, SweepSkel.points, SweepSkel.nodeCount]; omega

/-- Basic structural bounds (`id0 ≤ id1`, `id1 - id0 ≤ points.length`, `nodeCount ≤ 5 * L`,
`size ≤ 6 * points.length + 1`) derived simultaneously for `ValidTree` and `ValidRouter`. -/
public theorem sweepValid_bounds {α γ : Type*} [LinearOrder α] {key : γ → α} {s : ℕ}
    (nd : SweepSkel α γ) :
    (∀ {depth id0 id1}, nd.ValidTree key s depth id0 id1 →
      id0 ≤ id1 ∧
        (nd.points = [] ↔ id0 = id1) ∧
        id1 - id0 ≤ nd.points.length ∧
        (id0 < id1 → nd.nodeCount + 4 ≤ 5 * (id1 - id0)) ∧
        nd.size ≤ 6 * nd.points.length + 1) ∧
    (∀ {depth rtH strips id0 id1}, nd.ValidRouter key s depth rtH strips id0 id1 →
      id0 < id1 ∧
        1 ≤ strips ∧
        nd.points ≠ [] ∧
        id1 - id0 ≤ nd.points.length ∧
        nd.nodeCount + 2 * strips + 1 ≤ 5 * (id1 - id0)) := by
  induction nd with
  | empty =>
    refine ⟨fun {depth id0 id1} h ↦ ?_, fun {depth rtH strips id0 id1} h ↦ False.elim h⟩
    dsimp only [SweepSkel.ValidTree] at h; subst h
    exact ⟨le_rfl, by simp [SweepSkel.points], by simp, fun h ↦ by omega,
      by simp [SweepSkel.size]⟩
  | xLeaf lid x0 pts =>
    refine ⟨fun {depth id0 id1} h ↦ ?_, fun {depth rtH strips id0 id1} h ↦ False.elim h⟩
    obtain ⟨rfl, rfl, hne, _⟩ := h
    have hpos : 1 ≤ pts.length := List.length_pos_of_ne_nil hne
    exact ⟨by omega, by simp [SweepSkel.points, hne], by simp [SweepSkel.points]; omega,
      fun _ ↦ by simp [SweepSkel.nodeCount], by simp [SweepSkel.size, SweepSkel.points]; omega⟩
  | level root ih =>
    refine ⟨fun {depth id0 id1} h ↦ ?_, fun {depth rtH strips id0 id1} h ↦ False.elim h⟩
    cases depth with
    | zero => exact False.elim h
    | succ d =>
      obtain ⟨rtH, strips, h2, _, _, hrt⟩ := h
      obtain ⟨hlt, _, hne, hleaf, hnc⟩ := ih.2 hrt
      have hsz := SweepSkel.size_eq_points_add_nodes (.level root)
      simp only [SweepSkel.size, SweepSkel.points, SweepSkel.nodeCount] at hsz ⊢
      refine ⟨le_of_lt hlt, by simp [hne, ne_of_lt hlt], hleaf, fun _ ↦ by omega, by omega⟩
  | strip minX child ih =>
    refine ⟨fun {depth id0 id1} h ↦ False.elim h, fun {depth rtH strips id0 id1} h ↦ ?_⟩
    obtain ⟨rfl, rfl, hch, hne, _, _⟩ := h
    obtain ⟨hle, hiff, hleaf, hnc, _⟩ := ih.1 hch
    have hlt : id0 < id1 := lt_of_le_of_ne hle (fun heq ↦ hne (hiff.mpr heq))
    have hnc' := hnc hlt
    simp only [SweepSkel.points, SweepSkel.nodeCount]
    exact ⟨hlt, le_rfl, hne, hleaf, by omega⟩
  | router sp l r ihl ihr =>
    refine ⟨fun {depth id0 id1} h ↦ False.elim h, fun {depth rtH strips id0 id1} h ↦ ?_⟩
    obtain ⟨hL, hR, sL, sR, idm, rfl, rfl, hvl, hvr, _, _, _⟩ := h
    obtain ⟨hltL, hsL, hneL, hlfL, hncL⟩ := ihl.2 hvl
    obtain ⟨hltR, hsR, _, hlfR, hncR⟩ := ihr.2 hvr
    simp only [SweepSkel.points, SweepSkel.nodeCount, List.length_append]
    exact ⟨lt_trans hltL hltR, by omega, List.append_ne_nil_of_left_ne_nil hneL _,
      by omega, by omega⟩

/-! ### Correctness and Runtime of `buildSweepSkelTimed` -/

private lemma clog_two_mul_le {s : ℕ} : Nat.clog 2 (2 * s) ≤ Nat.clog 2 s + 1 := by
  have hpow : s ≤ 2 ^ Nat.clog 2 s := Nat.le_pow_clog (by decide) s
  have h2 : 2 * s ≤ 2 ^ (Nat.clog 2 s + 1) := by rw [pow_succ']; omega
  exact (Nat.clog_le_iff_le_pow (by decide)).mpr h2

private lemma routerTree_leaves_pos {α γ : Type*} (rt : RouterTree α γ) :
    1 ≤ rt.leaves.length := by
  induction rt with
  | leaf _ _ => simp
  | branch _ l r ihl _ => simp only [RouterTree.leaves_branch, List.length_append]; omega

private lemma ofRouter_valid {α γ : Type*} [LinearOrder α] (key : γ → α) (s depth : ℕ) :
    ∀ (rt : RouterTree α (SweepSkel α γ)),
      rt.Valid →
      ∀ (id0 : ℕ) (ids : List (ℕ × ℕ)) (ss : List (Strip α γ))
        (hlen : rt.leaves.length = ss.length) (hids : ids.length = ss.length),
        ss.Pairwise (fun a b ↦ a.maxKey < b.minKey) →
        (∀ i : Fin ss.length,
          ∃ child, rt.leaves[i.val]'(by have := i.isLt; omega) =
              (ss[i.val].minKey, .strip ss[i.val].minKey child) ∧
            child.ValidTree key s depth
              (ids[i.val]'(by have := i.isLt; omega)).1
              (ids[i.val]'(by have := i.isLt; omega)).2 ∧
            child.points = flattenRuns ss[i.val].runs ∧
            child.points ≠ [] ∧
            (∀ p ∈ child.points, ss[i.val].minKey ≤ key p ∧ key p ≤ ss[i.val].maxKey) ∧
            (∃ p ∈ child.points, key p = ss[i.val].minKey)) →
        (∀ i : Fin ss.length, i.val = 0 →
          (ids[i.val]'(by have := i.isLt; omega)).1 = id0) →
        (∀ i : ℕ, ∀ hi : i + 1 < ss.length,
          (ids[i]'(by omega)).2 = (ids[i + 1]'(by omega)).1) →
        ∀ id1 : ℕ,
          (∀ hne : 0 < ss.length, (ids[ss.length - 1]'(by omega)).2 = id1) →
          (SweepSkel.ofRouter rt).ValidRouter key s depth rt.height ss.length id0 id1 ∧
            (SweepSkel.ofRouter rt).points = flattenStrips ss := by
  intro rt
  induction rt with
  | leaf k nd =>
    intro _ id0 ids ss hlen hids _ hch hfirst _ id1 hlast
    cases ss with
    | nil => simp at hlen
    | cons st tl =>
      cases tl with
      | cons _ _ => simp at hlen
      | nil =>
        have h0 := hch ⟨0, by simp⟩
        obtain ⟨child, hleaf_eq, hval, hpts, hne, hbnd, hmin⟩ := h0
        simp only [RouterTree.leaves_leaf, List.getElem_singleton, Prod.mk.injEq] at hleaf_eq
        rcases hleaf_eq with ⟨rfl, rfl⟩
        have hf := hfirst ⟨0, by simp⟩ rfl
        have hl := hlast (by simp)
        have hsub0 : ([st].length - 1 : ℕ) = 0 := rfl
        simp only [hsub0] at hl
        rw [hf, hl] at hval
        refine ⟨⟨rfl, rfl, hval, hne, fun p hp ↦ (hbnd p hp).1, hmin⟩, ?_⟩
        simp [SweepSkel.ofRouter, hpts]
  | branch sp l r ihl ihr =>
    rintro ⟨hvL, hvR, hL_lt, hR_ge, ⟨vsp, hvsp⟩⟩ id0 ids ss hlen hids hpw hch hfirst hadj id1 hlast
    have hL_pos : 1 ≤ l.leaves.length := routerTree_leaves_pos l
    have hR_pos : 1 ≤ r.leaves.length := routerTree_leaves_pos r
    simp only [RouterTree.leaves_branch, List.length_append] at hlen
    set nL := l.leaves.length
    set ssL := ss.take nL
    set ssR := ss.drop nL
    set idsL := ids.take nL
    set idsR := ids.drop nL
    have hssL_len : ssL.length = nL := by simp [ssL]; omega
    have hssR_len : ssR.length = r.leaves.length := by simp [ssR]; omega
    have hidsL_len : idsL.length = ssL.length := by simp [idsL, hssL_len]; omega
    have hidsR_len : idsR.length = ssR.length := by simp [idsR, hssR_len]; omega
    have hss_eq : ssL ++ ssR = ss := List.take_append_drop nL ss
    have hpw_split := List.pairwise_append.mp (hss_eq.symm ▸ hpw)
    have hidm_lt : nL - 1 < ids.length := by omega
    have hidm_lt' : nL < ids.length := by omega
    set idm := ids[nL - 1].2
    have hidm_eq : ids[nL].1 = idm := by
      have := hadj (nL - 1) (by omega)
      have heq : nL - 1 + 1 = nL := by omega
      simp only [heq] at this; exact this.symm
    have hL_res := ihl hvL id0 idsL ssL (by omega) hidsL_len hpw_split.1
      (fun i ↦ by
        obtain ⟨child, hle, hv, hp, hne, hb, hm⟩ := hch ⟨i.val, by have := i.isLt; omega⟩
        simp only [RouterTree.leaves_branch,
          List.getElem_append_left (show i.val < nL by have := i.isLt; omega)] at hle
        have hss_get : ssL[i.val] = ss[i.val]'(by have := i.isLt; omega) := List.getElem_take
        have hids_get : idsL[i.val]'(by have := i.isLt; omega) =
            ids[i.val]'(by have := i.isLt; omega) := List.getElem_take
        exact ⟨child, by rw [hss_get]; exact hle, by rw [hids_get]; exact hv,
          by rw [hss_get]; exact hp, hne, by rw [hss_get]; exact hb, by rw [hss_get]; exact hm⟩)
      (fun i hi0 ↦ by
        have hids_get : idsL[i.val]'(by have := i.isLt; omega) =
            ids[i.val]'(by have := i.isLt; omega) := List.getElem_take
        rw [hids_get]; exact hfirst ⟨i.val, by have := i.isLt; omega⟩ hi0)
      (fun i hi ↦ by
        have h1 : idsL[i]'(by omega) = ids[i]'(by omega) := List.getElem_take
        have h2 : idsL[i + 1]'(by omega) = ids[i + 1]'(by omega) := List.getElem_take
        rw [h1, h2]; exact hadj i (by omega))
      idm
      (fun _ ↦ by
        have h1 : idsL[ssL.length - 1]'(by omega) = ids[nL - 1]'(by omega) := by
          simp only [idsL, List.getElem_take, hssL_len]
        exact congrArg Prod.snd h1)
    have hR_res := ihr hvR idm idsR ssR (by omega) hidsR_len hpw_split.2.1
      (fun i ↦ by
        obtain ⟨child, hle, hv, hp, hne, hb, hm⟩ := hch ⟨nL + i.val, by have := i.isLt; omega⟩
        simp only [RouterTree.leaves_branch,
          List.getElem_append_right (Nat.le_add_right nL i.val)] at hle
        have hsub : nL + i.val - l.leaves.length = i.val := by dsimp only [nL]; omega
        simp only [hsub] at hle
        have hss_get : ssR[i.val] = ss[nL + i.val]'(by have := i.isLt; omega) := List.getElem_drop
        have hids_get : idsR[i.val]'(by have := i.isLt; omega) =
            ids[nL + i.val]'(by have := i.isLt; omega) := List.getElem_drop
        exact ⟨child, by rw [hss_get]; exact hle, by rw [hids_get]; exact hv,
          by rw [hss_get]; exact hp, hne, by rw [hss_get]; exact hb, by rw [hss_get]; exact hm⟩)
      (fun i hi0 ↦ by
        have hids_get : idsR[i.val]'(by have := i.isLt; omega) =
            ids[nL + i.val]'(by have := i.isLt; omega) := List.getElem_drop
        rw [hids_get]; simp only [hi0, add_zero]; exact hidm_eq)
      (fun i hi ↦ by
        have h1 : idsR[i]'(by omega) = ids[nL + i]'(by omega) := List.getElem_drop
        have h2 : idsR[i + 1]'(by omega) = ids[nL + (i + 1)]'(by omega) := List.getElem_drop
        rw [h1, h2]; exact hadj (nL + i) (by omega))
      id1
      (fun _ ↦ by
        have h1 : idsR[ssR.length - 1]'(by omega) = ids[ss.length - 1]'(by omega) := by
          simp only [idsR, List.getElem_drop]
          congr 1; omega
        rw [h1]; exact hlast (by omega))
    -- Prove geometric split on `sp`: `∀ p ∈ l.points, key p < sp`, `∀ p ∈ r.points, sp ≤ key p`,
    -- and `∃ p ∈ r.points, key p = sp`.
    have hsp_mem : ∃ j : Fin ssR.length, ssR[j.val].minKey = sp := by
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hvsp
      obtain ⟨child, hle, _, _, _, _, _⟩ := hch ⟨nL + j, by omega⟩
      simp only [RouterTree.leaves_branch, List.getElem_append_right (Nat.le_add_right nL j)] at hle
      have hsub : nL + j - l.leaves.length = j := by dsimp only [nL]; omega
      simp only [hsub] at hle
      rw [hget] at hle
      have hss_get : ssR[j]'(by omega) = ss[nL + j]'(by omega) := List.getElem_drop
      exact ⟨⟨j, by omega⟩, by rw [hss_get]; exact (Prod.mk.inj hle).1.symm⟩
    obtain ⟨jSp, hjSp⟩ := hsp_mem
    have hL_lt_sp : ∀ p ∈ (SweepSkel.ofRouter l).points, key p < sp := by
      intro p hp
      rw [hL_res.2] at hp
      simp only [flattenStrips_eq_flattenRuns, flattenStripsRuns_eq_flatten, flattenRuns_eq_flatten,
          List.mem_flatten,
        List.mem_map] at hp
      obtain ⟨its, ⟨run, ⟨rs, ⟨st, hst, rfl⟩, hrun⟩, rfl⟩, hpi⟩ := hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hst
      obtain ⟨child, _, _, hpts, _, hbnd, _⟩ := hch ⟨i, by omega⟩
      have hss_get : ssL[i] = ss[i]'(by omega) := List.getElem_take
      have hp_ch : p ∈ child.points := by
        rw [hpts, ← hss_get]; simp only [flattenRuns_eq_flatten, List.mem_flatten, List.mem_map]
        exact ⟨run.items, ⟨run, hrun, rfl⟩, hpi⟩
      have hle_max := (hbnd p hp_ch).2
      have hlt_r :=
        hpw_split.2.2 ssL[i] (List.getElem_mem hi) ssR[jSp.val] (List.getElem_mem jSp.isLt)
      rw [hss_get, hjSp] at hlt_r
      exact lt_of_le_of_lt hle_max hlt_r
    have hR_ge_sp : ∀ p ∈ (SweepSkel.ofRouter r).points, sp ≤ key p := by
      intro p hp
      rw [hR_res.2] at hp
      simp only [flattenStrips_eq_flattenRuns, flattenStripsRuns_eq_flatten, flattenRuns_eq_flatten,
          List.mem_flatten,
        List.mem_map] at hp
      obtain ⟨its, ⟨run, ⟨rs, ⟨st, hst, rfl⟩, hrun⟩, rfl⟩, hpi⟩ := hp
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hst
      obtain ⟨child, hle, _, hpts, _, hbnd, _⟩ := hch ⟨nL + j, by omega⟩
      simp only [RouterTree.leaves_branch, List.getElem_append_right (Nat.le_add_right nL j)] at hle
      have hsub : nL + j - l.leaves.length = j := by dsimp only [nL]; omega
      simp only [hsub] at hle
      have hss_get : ssR[j] = ss[nL + j]'(by omega) := List.getElem_drop
      have hp_ch : p ∈ child.points := by
        rw [hpts, ← hss_get]; simp only [flattenRuns_eq_flatten, List.mem_flatten, List.mem_map]
        exact ⟨run.items, ⟨run, hrun, rfl⟩, hpi⟩
      have hge_min := (hbnd p hp_ch).1
      have hsp_le : sp ≤ ss[nL + j].minKey := by
        have hmem_r : r.leaves[j]'(by omega) ∈ r.leaves := List.getElem_mem _
        have := hR_ge _ hmem_r
        rw [hle] at this; exact this
      exact le_trans hsp_le hge_min
    have hR_ex_sp : ∃ p ∈ (SweepSkel.ofRouter r).points, key p = sp := by
      obtain ⟨child, _, _, hpts, _, _, ⟨p, hp_ch, hpk⟩⟩ := hch ⟨nL + jSp.val, by omega⟩
      have hss_get : ssR[jSp.val] = ss[nL + jSp.val]'(by omega) := List.getElem_drop
      refine ⟨p, ?_, by rw [hpk, ← hss_get, hjSp]⟩
      rw [hR_res.2]
      rw [hpts, ← hss_get] at hp_ch
      simp only [flattenStrips_eq_flattenRuns, flattenStripsRuns_eq_flatten,
        flattenRuns_eq_flatten, List.mem_flatten, List.mem_map] at hp_ch ⊢
      obtain ⟨its, ⟨run, hrun, rfl⟩, hpi⟩ := hp_ch
      refine ⟨run.items, ⟨run, ?_, rfl⟩, hpi⟩
      exact ⟨ssR[jSp.val].runs, ⟨ssR[jSp.val], List.getElem_mem jSp.isLt, rfl⟩, hrun⟩
    refine ⟨⟨l.height, r.height, ssL.length, ssR.length, idm,
      by simp; omega, by omega,
      hL_res.1, hR_res.1, hL_lt_sp, hR_ge_sp, hR_ex_sp⟩, ?_⟩
    simp only [SweepSkel.ofRouter, SweepSkel.points, hL_res.2, hR_res.2]
    rw [← hss_eq]
    simp

private theorem buildSweepSkelAux_spec {α γ : Type*} [LinearOrder α] (key : γ → α) (s : ℕ)
    (hs : 2 ≤ s) :
    ∀ (depth nextId : ℕ) (runs : List (KeyRun α γ)),
      runs.Pairwise (fun a b ↦ a.key < b.key) →
      (∀ r ∈ runs, r.items ≠ [] ∧ ∀ p ∈ r.items, key p = r.key) →
      (runs.length ≤ 1 ∨ (flattenRuns runs).length ≤ s ^ depth) →
      let res := buildSweepSkelAux s depth nextId runs
      res.val.1.ValidTree key s depth nextId res.val.2 ∧
        res.val.1.points = flattenRuns runs ∧
        res.steps ≤ (depth + 1) * (flattenRuns runs).length * (Nat.clog 2 s + 10) + 1 := by
  intro depth
  induction depth with
  | zero =>
    intro nextId runs _ hruns hbound
    cases runs with
    | nil =>
      refine ⟨rfl, rfl, by simp [buildSweepSkelAux]⟩
    | cons r rest =>
      cases rest with
      | nil =>
        have hrr := hruns r List.mem_cons_self
        refine ⟨⟨rfl, rfl, hrr.1, hrr.2⟩,
          by simp [buildSweepSkelAux], ?_⟩
        simp only [buildSweepSkelAux, flattenRuns_eq_flatten, List.map_singleton,
        List.flatten_singleton]
        nlinarith
      | cons r2 rest2 =>
        have hlen2 : 2 ≤ (flattenRuns (r :: r2 :: rest2)).length := by
          have h1 := List.length_pos_of_ne_nil (hruns r List.mem_cons_self).1
          have h2 := List.length_pos_of_ne_nil
            (hruns r2 (List.mem_cons_of_mem _ List.mem_cons_self)).1
          simp only [flattenRuns_cons, List.length_append]
          omega
        rcases hbound with hle1 | hpow
        · simp at hle1
        · rw [pow_zero] at hpow; omega
  | succ d ih =>
    intro nextId runs hpw hruns hbound
    cases runs with
    | nil =>
      refine ⟨rfl, rfl, by simp [buildSweepSkelAux]⟩
    | cons r1 rest1 =>
      cases rest1 with
      | nil =>
        have hrr := hruns r1 List.mem_cons_self
        refine ⟨⟨rfl, rfl, hrr.1, hrr.2⟩,
          by simp [buildSweepSkelAux], ?_⟩
        simp only [buildSweepSkelAux, flattenRuns_eq_flatten, List.map_singleton,
        List.flatten_singleton]
        have h1 : r1.items.length ≤ (d + 1 + 1) * r1.items.length :=
          Nat.le_mul_of_pos_left _ (by omega)
        have h2 : (d + 1 + 1) * r1.items.length ≤
            (d + 1 + 1) * r1.items.length * (Nat.clog 2 s + 10) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      | cons r2 rest2 =>
        set allRuns := r1 :: r2 :: rest2
        set N := (flattenRuns allRuns).length
        set cap := (N + s - 1) / s
        have hN_ge2 : 2 ≤ N := by
          have h1 := List.length_pos_of_ne_nil (hruns r1 List.mem_cons_self).1
          have h2 := List.length_pos_of_ne_nil
            (hruns r2 (List.mem_cons_of_mem _ List.mem_cons_self)).1
          simp only [N, allRuns, flattenRuns_cons, List.length_append]
          omega
        have hN_pow : N ≤ s ^ (d + 1) := by
          rcases hbound with hle1 | hpow
          · simp [allRuns] at hle1
          · exact hpow
        have hcap_le_pow : cap ≤ s ^ d := by
          have hmul : N + s - 1 < s * (s ^ d + 1) := by
            have hpow_eq : s ^ (d + 1) = s * s ^ d := by rw [pow_succ']
            have hdist : s * (s ^ d + 1) = s * s ^ d + s := by ring
            omega
          have : (N + s - 1) / s < s ^ d + 1 := Nat.div_lt_of_lt_mul hmul
          omega
        have hcap_lt_N : cap < N := by
          have h1 : N + s - 1 < s * N := by
            have h2 : N + s ≤ s * N := by nlinarith
            omega
          exact Nat.div_lt_of_lt_mul h1
        obtain ⟨hp_flat, hp_val, hp_pw, hp_tot, hp_len2s, hp_lenr, hp_st⟩ :=
          partitionRuns_spec s hs allRuns hpw (fun r hr ↦ (hruns r hr).1)
        set ss := (partitionRuns cap allRuns).val
        have hss_ge2 : 2 ≤ ss.length := by
          by_contra hlt2; push Not at hlt2
          cases hss : ss with
          | nil =>
            rw [hss] at hp_flat; simp [allRuns] at hp_flat
          | cons st tl =>
            cases tl with
            | cons _ _ => rw [hss] at hlt2; simp at hlt2
            | nil =>
              have hsv := hp_val st (by rw [hss]; exact List.mem_cons_self)
              have hsr : st.runs = allRuns := by
                rw [hss] at hp_flat
                simpa using hp_flat
              have hlen_gt1 : 1 < st.runs.length := by rw [hsr]; simp [allRuns]
              have hcnt_le : st.count ≤ cap := hsv.2.2.2.2.2.2 hlen_gt1
              have hcnt_eq : st.count = N := by rw [hsv.2.1, hsr]
              omega
        -- Process strip list `ss` sequentially with `buildSweepStripsTimed`!
        have hstrip_aux : ∀ (sub : List (Strip α γ)) (idStart : ℕ),
            (∀ st ∈ sub, StripValid cap st ∧
              ∀ r ∈ st.runs, r.items ≠ [] ∧ ∀ p ∈ r.items, key p = r.key) →
            sub.Pairwise (fun a b ↦ a.maxKey < b.minKey) →
            let res := buildSweepStripsTimed (buildSweepSkelAux s d) idStart sub
            res.val.1.length = sub.length ∧
              res.val.1.Pairwise (fun a b ↦ a.1 < b.1) ∧
              (∃ ids : List (ℕ × ℕ), ids.length = sub.length ∧
                (∀ i : Fin sub.length,
                  ∃ (hres : i.val < res.val.1.length) (hids : i.val < ids.length)
                    (child : SweepSkel α γ),
                    res.val.1[i.val]'hres = (sub[i].minKey, .strip sub[i].minKey child) ∧
                    child.ValidTree key s d (ids[i.val]'hids).1 (ids[i.val]'hids).2 ∧
                    child.points = flattenRuns sub[i].runs ∧
                    child.points ≠ [] ∧
                    (∀ p ∈ child.points, sub[i].minKey ≤ key p ∧ key p ≤ sub[i].maxKey) ∧
                    (∃ p ∈ child.points, key p = sub[i].minKey)) ∧
                (∀ (h0 : 0 < ids.length), (ids[0]'h0).1 = idStart) ∧
                (∀ (i : ℕ) (hi1 : i + 1 < ids.length),
                  (ids[i]'(by omega)).2 = (ids[i + 1]'hi1).1) ∧
                (∀ (hne : 0 < ids.length), (ids[ids.length - 1]'(by omega)).2 = res.val.2)) ∧
              res.steps ≤
                (d + 1) * (flattenStrips sub).length * (Nat.clog 2 s + 10) +
                  2 * sub.length + 1 := by
          intro sub
          induction sub with
          | nil =>
            intro idStart _ _
            refine ⟨rfl, List.Pairwise.nil, ⟨[], rfl, fun i ↦ i.elim0, fun h0 ↦ by simp at h0,
              fun _ hi ↦ by simp at hi, fun hne ↦ by simp at hne⟩, by simp [buildSweepStripsTimed]⟩
          | cons st tl iht =>
            intro idStart hsub hpw_sub
            obtain ⟨hsv, hst_r⟩ := hsub st List.mem_cons_self
            have hbound_st : st.runs.length ≤ 1 ∨ (flattenRuns st.runs).length ≤ s ^ d := by
              by_cases h1 : st.runs.length ≤ 1
              · exact Or.inl h1
              · exact Or.inr (le_trans (hsv.2.1 ▸ hsv.2.2.2.2.2.2 (by omega)) hcap_le_pow)
            obtain ⟨hch_val, hch_pts, hch_st⟩ :=
              ih idStart st.runs hsv.2.2.1 hst_r hbound_st
            set rCh := buildSweepSkelAux s d idStart st.runs
            obtain ⟨htl_len, htl_pw, ⟨idsTl, hidsTl_len, htl_ch, htl_first, htl_adj, htl_last⟩,
                htl_st⟩ :=
              iht rCh.val.2 (fun u hu ↦ hsub u (List.mem_cons_of_mem st hu))
                (List.pairwise_cons.mp hpw_sub).2
            have hch_ne : rCh.val.1.points ≠ [] := by
              rw [hch_pts]
              cases hsr : st.runs with
              | nil => exact absurd hsr hsv.1
              | cons r0 rs0 =>
                simp only [flattenRuns_cons]
                exact List.append_ne_nil_of_left_ne_nil
                  (hst_r r0 (by rw [hsr]; exact List.mem_cons_self)).1 _
            have hch_bnd : ∀ p ∈ rCh.val.1.points, st.minKey ≤ key p ∧ key p ≤ st.maxKey := by
              intro p hp
              rw [hch_pts] at hp
              simp only [flattenRuns_eq_flatten, List.mem_flatten, List.mem_map] at hp
              obtain ⟨its, ⟨run, hrun, rfl⟩, hpi⟩ := hp
              rw [(hst_r run hrun).2 p hpi]
              exact hsv.2.2.2.1 run hrun
            have hch_min : ∃ p ∈ rCh.val.1.points, key p = st.minKey := by
              obtain ⟨run, hrun, hrk⟩ := hsv.2.2.2.2.1
              obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ (hst_r run hrun).1
              refine ⟨p, ?_, by rw [(hst_r run hrun).2 p hp, hrk]⟩
              rw [hch_pts]; simp only [flattenRuns_eq_flatten, List.mem_flatten, List.mem_map]
              exact ⟨run.items, ⟨run, hrun, rfl⟩, hp⟩
            refine ⟨by dsimp only [buildSweepStripsTimed]; exact congrArg (· + 1) htl_len,
              ?_, ?_, ?_⟩
            · simp only [buildSweepStripsTimed, List.pairwise_cons]
              refine ⟨fun e he ↦ ?_, htl_pw⟩
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
              have hj_tl : j < tl.length := by dsimp only [rCh] at htl_len; omega
              obtain ⟨_, _, _, hjeq, _, _, _, _, _⟩ := htl_ch ⟨j, hj_tl⟩
              rw [hjeq]
              have hst_lt := (List.pairwise_cons.mp hpw_sub).1 tl[j] (List.getElem_mem hj_tl)
              have hmin_le : st.minKey ≤ st.maxKey := by
                obtain ⟨run, hrun, hrk⟩ := hsv.2.2.2.2.1
                rw [← hrk]; exact (hsv.2.2.2.1 run hrun).2
              exact lt_of_le_of_lt hmin_le hst_lt
            · refine ⟨(idStart, rCh.val.2) :: idsTl, by simp [hidsTl_len], ?_, ?_, ?_, ?_⟩
              · intro i
                rcases i with ⟨iv, hiv⟩
                cases iv with
                | zero =>
                  exact ⟨by simp [buildSweepStripsTimed], by simp, rCh.val.1, rfl, hch_val,
                    hch_pts, hch_ne, hch_bnd, hch_min⟩
                | succ iv' =>
                  obtain ⟨hr, hi, ch, h1, h2, h3, h4, h5, h6⟩ := htl_ch ⟨iv', by simpa using hiv⟩
                  exact ⟨by simp [buildSweepStripsTimed]; omega, by simp; omega, ch, h1, h2, h3,
                    h4, h5, h6⟩
              · intro _
                simp
              · intro i hi
                cases i with
                | zero =>
                  have h0 : 0 < idsTl.length := by simp at hi; omega
                  simpa using (htl_first h0).symm
                | succ i' =>
                  exact htl_adj i' (by simp at hi; omega)
              · intro _
                by_cases htl0 : idsTl.length = 0
                · have htl_nil : tl = [] := List.eq_nil_of_length_eq_zero (by omega)
                  have h0 : ((idStart, rCh.val.2) :: idsTl).length - 1 = 0 := by simp [htl0]
                  simp only [h0, List.getElem_cons_zero]
                  simp [buildSweepStripsTimed, htl_nil, rCh]
                · have hpos_tl : 0 < idsTl.length := by omega
                  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero htl0
                  have h1 : ((idStart, rCh.val.2) :: idsTl).length - 1 = m + 1 := by simp [hm]
                  simp only [h1, List.getElem_cons_succ]
                  have hlast := htl_last hpos_tl
                  have hm' : idsTl.length - 1 = m := by omega
                  simp only [hm'] at hlast
                  exact hlast
            · have hflat_len : (flattenStrips (st :: tl)).length =
                  (flattenRuns st.runs).length + (flattenStrips tl).length := by
                simp
              simp only [buildSweepStripsTimed, hflat_len, List.length_cons]
              have hmul : (d + 1) * ((flattenRuns st.runs).length + (flattenStrips tl).length) *
                    (Nat.clog 2 s + 10) =
                  (d + 1) * (flattenRuns st.runs).length * (Nat.clog 2 s + 10) +
                  (d + 1) * (flattenStrips tl).length * (Nat.clog 2 s + 10) := by ring
              have hch_st' : (buildSweepSkelAux s d idStart st.runs).steps ≤
                  (d + 1) * (flattenRuns st.runs).length * (Nat.clog 2 s + 10) + 1 := hch_st
              have htl_st' : (buildSweepStripsTimed (buildSweepSkelAux s d)
                  (buildSweepSkelAux s d idStart st.runs).val.2 tl).steps ≤
                  (d + 1) * (flattenStrips tl).length * (Nat.clog 2 s + 10) +
                    2 * tl.length + 1 := htl_st
              omega
        have hsub_all : ∀ st ∈ ss, StripValid cap st ∧
            ∀ r ∈ st.runs, r.items ≠ [] ∧ ∀ p ∈ r.items, key p = r.key := by
          intro st hst
          refine ⟨hp_val st hst, fun r hr ↦ hruns r ?_⟩
          rw [← hp_flat]
          simp only [flattenStripsRuns_eq_flatten, List.mem_flatten, List.mem_map]
          exact ⟨st.runs, ⟨st, hst, rfl⟩, hr⟩
        obtain ⟨hent_len, hent_pw, ⟨ids, hids_len, hent_ch, hent_first, hent_adj, hent_last⟩,
            hent_st⟩ := hstrip_aux ss nextId hsub_all hp_pw
        set rEnt := buildSweepStripsTimed (buildSweepSkelAux s d) nextId ss
        have hent_ne : rEnt.val.1 ≠ [] := by
          intro hnil; rw [hnil] at hent_len; simp at hent_len; omega
        cases hent_eq : rEnt.val.1 with
        | nil => exact absurd hent_eq hent_ne
        | cons e es =>
          set rRt := RouterTree.ofNonempty (e :: es) (List.cons_ne_nil e es)
          obtain ⟨hrt_lv, _, hrt_val, hrt_ht, _, hrt_st⟩ :=
            RouterTree.ofNonempty_spec (e :: es) (List.cons_ne_nil e es) (hent_eq ▸ hent_pw)
          have hrt_res := ofRouter_valid key s d rRt.val.1 hrt_val nextId ids ss
            (by rw [hrt_lv, ← hent_eq]; exact hent_len) hids_len hp_pw
            (fun i ↦ by
              obtain ⟨hres_i, _, child, hle, hv, hp, hne, hb, hm⟩ := hent_ch i
              have hle' : rRt.val.1.leaves[i.val]'(by
                  rw [hrt_lv, ← hent_eq]; exact hres_i) =
                  (ss[i.val].minKey, .strip ss[i.val].minKey child) := by
                have hlv_eq : rRt.val.1.leaves = rEnt.val.1 := hrt_lv.trans hent_eq.symm
                have hget_eq : rRt.val.1.leaves[i.val]'(by rw [hlv_eq]; exact hres_i) =
                    rEnt.val.1[i.val]'hres_i := by
                  have haux : ∀ {l₁ l₂ : List (α × SweepSkel α γ)} (h : l₁ = l₂)
                      (hi : i.val < l₁.length), l₁[i.val] = l₂[i.val]'(h ▸ hi) := by
                    rintro _ _ rfl _; rfl
                  exact haux hlv_eq _
                exact hget_eq.trans hle
              exact ⟨child, hle', hv, hp, hne, hb, hm⟩)
            (fun i hi0 ↦ by simp only [hi0]; exact hent_first (by omega))
            (fun i hi ↦ hent_adj i (by omega)) rEnt.val.2
            (fun hne ↦ by
              have := hent_last (by omega)
              simpa [hids_len] using this)
          have hflat_ss : flattenStrips ss = flattenRuns allRuns := by
            simp only [flattenStrips_eq_flattenRuns, hp_flat]
          have hss_le_2s : ss.length ≤ 2 * s := by omega
          have hrt_ht_le : rRt.val.1.height ≤ Nat.clog 2 s + 1 :=
            le_trans hrt_ht (le_trans (Nat.clog_mono_right 2 (by
              have : (e :: es).length = ss.length := by rw [← hent_eq]; exact hent_len
              omega)) clog_two_mul_le)
          have hruns_le_N : allRuns.length ≤ N :=
            runs_length_le_flatten allRuns fun r hr ↦ (hruns r hr).1
          have hss_le_N : ss.length ≤ N := le_trans hp_lenr hruns_le_N
          have hbuild_eq : buildSweepSkelAux s (d + 1) nextId (r1 :: r2 :: rest2) =
              ⟨(.level (SweepSkel.ofRouter rRt.val.1), rEnt.val.2),
                (partitionRuns cap allRuns).steps + rEnt.steps + rRt.steps + N + 1⟩ := by
            dsimp only [buildSweepSkelAux, allRuns, N, cap, ss, rEnt, rRt] at hent_eq ⊢
            rw [hent_eq]
          rw [hbuild_eq]
          refine ⟨⟨rRt.val.1.height, ss.length, hss_ge2, hss_le_2s, hrt_ht_le, hrt_res.1⟩,
            by simp [hrt_res.2, hflat_ss], ?_⟩
          dsimp only
          have hrt_st_le : rRt.steps ≤ N * (Nat.clog 2 s + 4) := by
            have hl : (e :: es).length = ss.length := by rw [← hent_eq]; exact hent_len
            have hcl : Nat.clog 2 (e :: es).length ≤ Nat.clog 2 s + 1 :=
              le_trans (Nat.clog_mono_right 2 (by omega)) clog_two_mul_le
            have hm := Nat.mul_le_mul (show (e :: es).length ≤ N by omega)
              (show Nat.clog 2 (e :: es).length + 3 ≤ Nat.clog 2 s + 4 by omega)
            have hrt_st' : rRt.steps + 1 ≤ (e :: es).length * (Nat.clog 2 (e :: es).length + 3) :=
              hrt_st
            omega
          have hflat_len : (flattenStrips ss).length = N := by rw [hflat_ss]
          rw [hflat_len] at hent_st
          have hsum_eq :
              (d + 1) * N * (Nat.clog 2 s + 10) + N * (Nat.clog 2 s + 4) + 6 * N =
              (d + 1 + 1) * N * (Nat.clog 2 s + 10) := by ring
          have hp_st' : (partitionRuns cap allRuns).steps ≤ allRuns.length + 1 := hp_st
          have hent_st' : rEnt.steps ≤
              (d + 1) * N * (Nat.clog 2 s + 10) + 2 * ss.length + 1 := hent_st
          omega

/-- Full specification of `buildSweepSkelTimed`: builds a linear-space (`≤ 6 * n + 1`) valid
`SweepSkel` on `P` in `O(n log n)` steps, with `numLeaves ≤ n` and `skel.points.Perm P`. -/
public theorem buildSweepSkelTimed_spec {α γ : Type*} [LinearOrder α] (key : γ → α) (s : ℕ)
    (hs : 2 ≤ s) (P : List γ) :
    let r := buildSweepSkelTimed key s P
    let skel := r.val.1
    let numLeaves := r.val.2
    let depth := Nat.clog s (max 1 P.length)
    skel.ValidTree key s depth 0 numLeaves ∧
      skel.points.Perm P ∧
      numLeaves ≤ P.length ∧
      skel.size ≤ 6 * P.length + 1 ∧
      r.steps ≤ 2 * P.length * Nat.clog 2 P.length +
        (depth + 1) * P.length * (Nat.clog 2 s + 10) + 5 * P.length + 5 := by
  dsimp only [buildSweepSkelTimed]
  have hsort := mergeSortTimed_spec key P
  set sorted := (mergeSortTimed key P).val
  obtain ⟨hflat, hpw, hall, _, hgrp_st⟩ := groupByKey_spec key sorted hsort.2.1
  set runs := (groupByKey key sorted).val
  have hflat_len : (flattenRuns runs).length = P.length := by
    rw [hflat]; exact hsort.1.length_eq
  have hpow : (flattenRuns runs).length ≤ s ^ Nat.clog s (max 1 P.length) := by
    rw [hflat_len]
    exact le_trans (le_max_right 1 P.length) (Nat.le_pow_clog (by omega : 1 < s) (max 1 P.length))
  obtain ⟨hval, hpts, haux_st⟩ :=
    buildSweepSkelAux_spec key s hs (Nat.clog s (max 1 P.length)) 0 runs hpw hall (Or.inr hpow)
  have hperm : (buildSweepSkelAux s (Nat.clog s (max 1 P.length)) 0 runs).val.1.points.Perm P := by
    rw [hpts, hflat]; exact hsort.1
  obtain ⟨_, _, hlf, _, hsz⟩ := (sweepValid_bounds _).1 hval
  rw [hperm.length_eq] at hlf hsz
  rw [hflat_len] at haux_st
  have hsort_len : sorted.length = P.length := hsort.1.length_eq
  have hsort_st := hsort.2.2
  refine ⟨hval, hperm, by omega, hsz, by omega⟩

/-! ### Query Routing (`routeSweepQuery`) and Offline Distribution (`distributeQueriesTimed`) -/

/-- Route a coordinate `qx` down a `SweepSkel` to the leaf index `lid` containing the rightmost
points `≤ qx`, or `none` if `qx` is strictly smaller than every key in the skeleton. -/
public def routeSweepQuery {α γ : Type*} [LinearOrder α] :
    SweepSkel α γ → α → Timed (Option ℕ)
  | .empty, _ => ⟨none, 1⟩
  | .xLeaf lid x0 _, qx => ⟨if x0 ≤ qx then some lid else none, 1⟩
  | .level root, qx =>
    let r := routeSweepQuery root qx
    ⟨r.val, r.steps + 1⟩
  | .router sp l r, qx =>
    if qx < sp then
      let rl := routeSweepQuery l qx
      ⟨rl.val, rl.steps + 1⟩
    else
      let rr := routeSweepQuery r qx
      ⟨rr.val, rr.steps + 1⟩
  | .strip minX child, qx =>
    if qx < minX then ⟨none, 1⟩
    else
      let rc := routeSweepQuery child qx
      ⟨rc.val, rc.steps + 1⟩

/-- Full specification of `routeSweepQuery`: returns `none` iff every item in `nd` has key `> qx`,
returns `some lid` with `id0 ≤ lid < id1` otherwise, and takes `O(depth * log s)` steps. -/
public theorem routeSweepQuery_spec {α γ : Type*} [LinearOrder α] {key : γ → α} {s : ℕ}
    (nd : SweepSkel α γ) (qx : α) :
    (∀ {depth id0 id1}, nd.ValidTree key s depth id0 id1 →
      let res := routeSweepQuery nd qx
      (res.val = none ↔ ∀ p ∈ nd.points, qx < key p) ∧
        (∀ lid, res.val = some lid → id0 ≤ lid ∧ lid < id1) ∧
        res.steps ≤ depth * (Nat.clog 2 s + 4) + 2) ∧
    (∀ {depth rtH strips id0 id1}, nd.ValidRouter key s depth rtH strips id0 id1 →
      let res := routeSweepQuery nd qx
      (res.val = none ↔ ∀ p ∈ nd.points, qx < key p) ∧
        (∀ lid, res.val = some lid → id0 ≤ lid ∧ lid < id1) ∧
        res.steps ≤ rtH + 1 + depth * (Nat.clog 2 s + 4) + 2) := by
  induction nd with
  | empty =>
    refine ⟨fun {depth id0 id1} h ↦ ?_, fun h ↦ False.elim h⟩
    exact ⟨by simp [routeSweepQuery, SweepSkel.points], fun _ h ↦ by simp [routeSweepQuery] at h,
      by simp [routeSweepQuery]⟩
  | xLeaf lid x0 pts =>
    refine ⟨fun {depth id0 id1} h ↦ ?_, fun h ↦ False.elim h⟩
    obtain ⟨rfl, rfl, hne, hall⟩ := h
    dsimp only [routeSweepQuery, SweepSkel.points]
    split_ifs with hle
    · refine ⟨⟨fun h ↦ by simp at h, fun hgt ↦ ?_⟩, fun l hl ↦ by simp at hl; omega, by omega⟩
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
      exact absurd (hall p hp ▸ hgt p hp) (not_lt.mpr hle)
    · exact ⟨⟨fun _ p hp ↦ (hall p hp).symm ▸ lt_of_not_ge hle, fun _ ↦ rfl⟩,
        fun _ h ↦ by simp at h, by omega⟩
  | level root ih =>
    refine ⟨fun {depth id0 id1} h ↦ ?_, fun h ↦ False.elim h⟩
    cases depth with
    | zero => exact False.elim h
    | succ d =>
      obtain ⟨rtH, strips, _, _, hht, hrt⟩ := h
      obtain ⟨hnone, hsome, hst⟩ := ih.2 hrt
      refine ⟨hnone, hsome, ?_⟩
      simp only [routeSweepQuery]
      have hmul : (d + 1) * (Nat.clog 2 s + 4) = d * (Nat.clog 2 s + 4) + (Nat.clog 2 s + 4) := by
        ring
      omega
  | strip minX child ih =>
    refine ⟨fun h ↦ False.elim h, fun {depth rtH strips id0 id1} h ↦ ?_⟩
    obtain ⟨rfl, rfl, hch, _, hge, ⟨p0, hp0, hp0k⟩⟩ := h
    obtain ⟨hnone, hsome, hst⟩ := ih.1 hch
    simp only [routeSweepQuery, SweepSkel.points]
    split_ifs with hlt
    · exact ⟨⟨fun _ p hp ↦ lt_of_lt_of_le hlt (hge p hp), fun _ ↦ rfl⟩,
        fun _ h ↦ by simp at h, by dsimp only; omega⟩
    · refine ⟨⟨fun hn ↦ ?_, fun hall ↦ ?_⟩, hsome, by dsimp only at hst ⊢; omega⟩
      · exact hnone.mp hn
      · exact hnone.mpr hall
  | router sp l r ihl ihr =>
    refine ⟨fun h ↦ False.elim h, fun {depth rtH strips id0 id1} h ↦ ?_⟩
    obtain ⟨hL, hR, sL, sR, idm, rfl, rfl, hvl, hvr, hL_lt, hR_ge, ⟨p0, hp0, hp0k⟩⟩ := h
    obtain ⟨hL_none, hL_some, hL_st⟩ := ihl.2 hvl
    obtain ⟨hR_none, hR_some, hR_st⟩ := ihr.2 hvr
    have hL_lt_id := (sweepValid_bounds l).2 hvl |>.1
    have hR_lt_id := (sweepValid_bounds r).2 hvr |>.1
    simp only [routeSweepQuery, SweepSkel.points]
    split_ifs with hlt
    · refine ⟨⟨fun hn p hp ↦ ?_, fun hall ↦ hL_none.mpr fun p hp ↦
          hall p (List.mem_append.mpr (Or.inl hp))⟩,
        fun lid hl ↦ by have := hL_some lid hl; omega, by dsimp only at hL_st ⊢; omega⟩
      rcases List.mem_append.mp hp with hpL | hpR
      · exact hL_none.mp hn p hpL
      · exact lt_of_lt_of_le hlt (hR_ge p hpR)
    · have hsp_le : sp ≤ qx := le_of_not_gt hlt
      have hR_ne_none : (routeSweepQuery r qx).val ≠ none := by
        intro hn
        exact not_lt.mpr hsp_le (hp0k ▸ hR_none.mp hn p0 hp0)
      refine ⟨⟨fun hn ↦ absurd hn hR_ne_none, fun hall ↦ ?_⟩,
        fun lid hl ↦ by have := hR_some lid hl; omega, by dsimp only at hR_st ⊢; omega⟩
      exact absurd (hp0k ▸ hall p0 (List.mem_append.mpr (Or.inr hp0))) (not_lt.mpr hsp_le)

/-- Distribute indexed queries `Qs` across the `numLeaves` leaf buckets of `skel`, collecting
queries whose `routeSweepQuery` returns `none` into `emptyQs` (streamed immediately as `[]`). -/
public def distributeQueriesAux {α γ γq : Type*} [LinearOrder α] (skel : SweepSkel α γ)
    (qKey : γq → α) :
    List (ℕ × γq) → Array (List (ℕ × γq)) → List (ℕ × γq) →
      Timed (Array (List (ℕ × γq)) × List (ℕ × γq))
  | [], buckets, emptyQs => ⟨(buckets, emptyQs), 1⟩
  | (qid, q) :: rest, buckets, emptyQs =>
    let r := routeSweepQuery skel (qKey q)
    match r.val with
    | none =>
      let recRes := distributeQueriesAux skel qKey rest buckets ((qid, q) :: emptyQs)
      ⟨recRes.val, r.steps + recRes.steps + 1⟩
    | some lid =>
      let buckets' := buckets.modify lid (fun l ↦ (qid, q) :: l)
      let recRes := distributeQueriesAux skel qKey rest buckets' emptyQs
      ⟨recRes.val, r.steps + recRes.steps + 1⟩

/-- Tag a query list with `0`-based indices `[0, 1, ..., Qs.length - 1]`. -/
public def indexQueriesAux {γq : Type*} : ℕ → List γq → Timed (List (ℕ × γq))
  | _, [] => ⟨[], 1⟩
  | i, q :: rest =>
    let r := indexQueriesAux (i + 1) rest
    ⟨(i, q) :: r.val, r.steps + 1⟩

/-- Distribute all queries `Qs` into leaf buckets of `skel` (`O(m log n + numLeaves)` time and
`O(numLeaves + m)` space). -/
public def distributeQueriesTimed {α γ γq : Type*} [LinearOrder α] (skel : SweepSkel α γ)
    (numLeaves : ℕ) (qKey : γq → α) (Qs : List γq) :
    Timed (Array (List (ℕ × γq)) × List (ℕ × γq)) :=
  let rIdx := indexQueriesAux 0 Qs
  let initB := Array.replicate numLeaves ([] : List (ℕ × γq))
  let rDist := distributeQueriesAux skel qKey rIdx.val initB []
  ⟨rDist.val, rIdx.steps + numLeaves + rDist.steps + 1⟩

/-- Total number of queries stored across all leaf buckets of `buckets`. -/
@[expose] public def bucketsQueryCount {γq : Type*} (buckets : Array (List (ℕ × γq))) : ℕ :=
  (buckets.toList.map List.length).sum

private lemma indexQueriesAux_spec {γq : Type*} :
    ∀ (i : ℕ) (Qs : List γq),
      let r := indexQueriesAux i Qs
      r.val.length = Qs.length ∧
        r.steps = Qs.length + 1 ∧
        (r.val.map Prod.fst) = (List.range Qs.length).map (· + i) ∧
        ∀ j : Fin Qs.length, r.val[j.val]? = some (i + j.val, Qs[j]) := by
  intro i Qs
  induction Qs generalizing i with
  | nil =>
    refine ⟨rfl, rfl, rfl, fun j ↦ j.elim0⟩
  | cons q rest ih =>
    obtain ⟨hlen, hst, hfst, hget⟩ := ih (i + 1)
    refine ⟨by simp [indexQueriesAux, hlen], by simp [indexQueriesAux, hst], ?_, ?_⟩
    · simp only [indexQueriesAux, List.map_cons, List.length_cons, List.range_succ_eq_map,
        List.map_map, Function.comp_def, zero_add]
      congr 1
      rw [hfst]
      apply List.map_congr_left; intro k _; omega
    · intro j
      rcases j with ⟨jv, hjv⟩
      cases jv with
      | zero => simp [indexQueriesAux]
      | succ jv' =>
        simp only [indexQueriesAux, List.getElem?_cons_succ]
        have h1 := hget ⟨jv', by simpa using hjv⟩
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1

private lemma array_modify_flatten_perm {β : Type*} (arr : Array (List β)) (idx : ℕ)
    (hidx : idx < arr.size) (x : β) :
    (arr.modify idx (fun l ↦ x :: l)).toList.flatten.Perm (x :: arr.toList.flatten) := by
  have h1 : (arr.modify idx (fun l ↦ x :: l)).toList =
      arr.toList.set idx (x :: arr[idx]) := by
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    have hk_arr : k < arr.size := by simpa using hk2
    by_cases hki : k = idx
    · subst hki; simp
    · simp only [Array.getElem_toList, Array.getElem_modify_of_ne (Ne.symm hki),
        List.getElem_set_ne (Ne.symm hki)]
  rw [h1]
  have hlt : idx < arr.toList.length := by simpa using hidx
  have hsplit := List.take_append_drop idx arr.toList
  have hdrop : arr.toList.drop idx = arr[idx] :: arr.toList.drop (idx + 1) := by
    rw [List.drop_eq_getElem_cons hlt]; rfl
  have hset : arr.toList.set idx (x :: arr[idx]) =
      arr.toList.take idx ++ (x :: arr[idx]) :: arr.toList.drop (idx + 1) := by
    apply List.ext_getElem
    · simp only [List.length_set, List.length_append, List.length_take, List.length_cons,
        List.length_drop]; omega
    · intro k hk1 hk2
      have htk : (arr.toList.take idx).length = idx := List.length_take_of_le (le_of_lt hlt)
      by_cases hkl : k < idx
      · rw [List.getElem_set_ne (ne_of_gt hkl), List.getElem_append_left (by omega),
          List.getElem_take]
      · by_cases hke : k = idx
        · subst hke; simp [htk]
        · rw [List.getElem_set_ne (ne_of_lt (by omega))]
          simp only [List.getElem_append_right (by omega : (arr.toList.take idx).length ≤ k), htk]
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show k - idx ≠ 0 by omega)
          simp only [hm, List.getElem_cons_succ, List.getElem_drop]
          congr 1; omega
  rw [hset, List.flatten_append, List.flatten_cons]
  conv_rhs => rw [← hsplit, hdrop, List.flatten_append, List.flatten_cons]
  rw [List.cons_append]
  exact List.perm_middle

/-- Full specification of `distributeQueriesTimed`: distributes `Qs` into `numLeaves` leaf buckets
in `O(m log n + numLeaves)` steps with exact permutation, routing, and total-count invariants. -/
public theorem distributeQueriesTimed_spec {α γ γq : Type*} [LinearOrder α] {key : γ → α}
    {s depth numLeaves : ℕ} (skel : SweepSkel α γ) (qKey : γq → α)
    (hval : skel.ValidTree key s depth 0 numLeaves) (Qs : List γq) :
    let r := distributeQueriesTimed skel numLeaves qKey Qs
    let buckets := r.val.1
    let emptyQs := r.val.2
    buckets.size = numLeaves ∧
      bucketsQueryCount buckets + emptyQs.length = Qs.length ∧
      r.steps ≤ Qs.length * (depth * (Nat.clog 2 s + 4) + 4) + numLeaves + 3 ∧
      (emptyQs ++ buckets.toList.flatten).Perm (indexQueriesAux 0 Qs).val ∧
      (∀ e ∈ emptyQs, ∀ p ∈ skel.points, qKey e.2 < key p) ∧
      (∀ (lid : Fin numLeaves) (b : List (ℕ × γq)) (e : ℕ × γq),
        buckets[lid.val]? = some b → e ∈ b →
          (routeSweepQuery skel (qKey e.2)).val = some lid.val) := by
  have haux : ∀ (rem : List (ℕ × γq)) (B : Array (List (ℕ × γq))) (E : List (ℕ × γq)),
      B.size = numLeaves →
      (∀ e ∈ E, ∀ p ∈ skel.points, qKey e.2 < key p) →
      (∀ (lid : Fin numLeaves) (b : List (ℕ × γq)) (e : ℕ × γq),
        B[lid.val]? = some b → e ∈ b → (routeSweepQuery skel (qKey e.2)).val = some lid.val) →
      let res := distributeQueriesAux skel qKey rem B E
      res.val.1.size = numLeaves ∧
        res.steps ≤ rem.length * (depth * (Nat.clog 2 s + 4) + 3) + 1 ∧
        (res.val.2 ++ res.val.1.toList.flatten).Perm (rem ++ E ++ B.toList.flatten) ∧
        (∀ e ∈ res.val.2, ∀ p ∈ skel.points, qKey e.2 < key p) ∧
        (∀ (lid : Fin numLeaves) (b : List (ℕ × γq)) (e : ℕ × γq),
          res.val.1[lid.val]? = some b → e ∈ b →
            (routeSweepQuery skel (qKey e.2)).val = some lid.val) := by
    intro rem
    induction rem with
    | nil =>
      intro B E hB hE hBM
      refine ⟨hB, by simp [distributeQueriesAux], by simp [distributeQueriesAux], hE, hBM⟩
    | cons eq rest ih =>
      rcases eq with ⟨qid, q⟩
      intro B E hB hE hBM
      obtain ⟨hnone, hsome, hrt_st⟩ := (routeSweepQuery_spec skel (qKey q)).1 hval
      simp only [distributeQueriesAux]
      cases hrt : (routeSweepQuery skel (qKey q)).val with
      | none =>
        have hE' : ∀ e ∈ (qid, q) :: E, ∀ p ∈ skel.points, qKey e.2 < key p := by
          intro e he
          rcases List.mem_cons.mp he with rfl | htl
          · exact hnone.mp hrt
          · exact hE e htl
        obtain ⟨hB', hst', hperm', hEout, hBout⟩ := ih B ((qid, q) :: E) hB hE' hBM
        refine ⟨hB', ?_, ?_, hEout, hBout⟩
        · simp only [List.length_cons]
          have hmul : (rest.length + 1) * (depth * (Nat.clog 2 s + 4) + 3) =
              rest.length * (depth * (Nat.clog 2 s + 4) + 3) +
              (depth * (Nat.clog 2 s + 4) + 3) := by ring
          omega
        · refine hperm'.trans ?_
          have h1 : (rest ++ (qid, q) :: E ++ B.toList.flatten).Perm
              ((qid, q) :: (rest ++ E ++ B.toList.flatten)) := by
            rw [List.append_assoc, List.append_assoc]
            exact List.perm_middle
          rw [List.cons_append, List.cons_append]
          exact h1
      | some lid =>
        have hlid_lt : lid < numLeaves := (hsome lid hrt).2
        have hlid_B : lid < B.size := hB ▸ hlid_lt
        set B' := B.modify lid (fun l ↦ (qid, q) :: l)
        have hB'_sz : B'.size = numLeaves := by simp [B', hB]
        have hBM' : ∀ (j : Fin numLeaves) (b : List (ℕ × γq)) (e : ℕ × γq),
            B'[j.val]? = some b → e ∈ b → (routeSweepQuery skel (qKey e.2)).val = some j.val := by
          intro j b e hb he
          have hjB : j.val < B.size := hB ▸ j.isLt
          have hjB' : j.val < B'.size := hB'_sz ▸ j.isLt
          rw [Array.getElem?_eq_getElem hjB', Option.some.injEq] at hb
          by_cases hjl : j.val = lid
          · have hget : B'[j.val]'hjB' = (qid, q) :: B[lid]'hlid_B := by
              simp only [B', hjl, Array.getElem_modify_self]
            rw [← hb, hget] at he
            rcases List.mem_cons.mp he with rfl | htl
            · exact hjl ▸ hrt
            · exact hBM j B[j.val] e (Array.getElem?_eq_getElem hjB) (by simpa [hjl] using htl)
          · have hget : B'[j.val]'hjB' = B[j.val]'hjB := by
              simp [B', Array.getElem_modify_of_ne (Ne.symm hjl)]
            rw [← hb, hget] at he
            exact hBM j B[j.val] e (Array.getElem?_eq_getElem hjB) he
        obtain ⟨hBout_sz, hst', hperm', hEout, hBout⟩ := ih B' E hB'_sz hE hBM'
        refine ⟨hBout_sz, ?_, ?_, hEout, hBout⟩
        · simp only [List.length_cons]
          have hmul : (rest.length + 1) * (depth * (Nat.clog 2 s + 4) + 3) =
              rest.length * (depth * (Nat.clog 2 s + 4) + 3) +
              (depth * (Nat.clog 2 s + 4) + 3) := by ring
          dsimp only [B'] at hst'
          omega
        · have hmod_perm := array_modify_flatten_perm B lid hlid_B (qid, q)
          refine hperm'.trans ?_
          have h1 : (rest ++ E ++ B'.toList.flatten).Perm
              (rest ++ E ++ ((qid, q) :: B.toList.flatten)) :=
            List.Perm.append_left _ hmod_perm
          have h2 : (rest ++ E ++ ((qid, q) :: B.toList.flatten)).Perm
              ((qid, q) :: (rest ++ E ++ B.toList.flatten)) := List.perm_middle
          exact h1.trans (by simpa [List.cons_append] using h2)
  dsimp only [distributeQueriesTimed]
  obtain ⟨hidx_len, hidx_st, _, _⟩ := indexQueriesAux_spec 0 Qs
  set initB := Array.replicate numLeaves ([] : List (ℕ × γq))
  have hrep_flat : ∀ n : ℕ, (List.replicate n ([] : List (ℕ × γq))).flatten = [] := by
    intro n; induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, ih]
  have hinit_flat : initB.toList.flatten = [] := by
    simp [initB, hrep_flat]
  obtain ⟨hB_sz, hd_st, hperm, hE_out, hB_out⟩ :=
    haux (indexQueriesAux 0 Qs).val initB [] (by simp [initB])
      (fun _ h ↦ by cases h) (fun lid b e hb he ↦ by
        have hlt : lid.val < initB.size := by simp [initB, lid.isLt]
        rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hb
        simp only [initB, Array.getElem_replicate] at hb; subst hb; cases he)
  rw [hinit_flat, List.append_nil, List.append_nil] at hperm
  have hcnt : bucketsQueryCount (distributeQueriesAux skel qKey (indexQueriesAux 0 Qs).val
      initB []).val.1 +
      (distributeQueriesAux skel qKey (indexQueriesAux 0 Qs).val initB []).val.2.length =
      Qs.length := by
    have hlen_p := hperm.length_eq
    rw [List.length_append, List.length_flatten, hidx_len] at hlen_p
    dsimp only [bucketsQueryCount]
    omega
  refine ⟨hB_sz, hcnt, ?_, hperm, hE_out, hB_out⟩
  rw [hidx_len] at hd_st
  have hmul : Qs.length * (depth * (Nat.clog 2 s + 4) + 4) =
      Qs.length * (depth * (Nat.clog 2 s + 4) + 3) + Qs.length := by ring
  omega

/-! ### Public Semantic API Lemmas for `indexQueriesAux` and `routeSweepQuery` -/

/-- Full semantic specification of `indexQueriesAux` exposed to downstream Section 6 modules. -/
public theorem indexQueriesAux_props {γq : Type*} :
    ∀ (i : ℕ) (Qs : List γq),
      let r := indexQueriesAux i Qs
      let L := r.val
      L.length = Qs.length ∧
        r.steps = Qs.length + 1 ∧
        (L.map Prod.fst).Nodup ∧
        (L.map Prod.snd) = Qs ∧
        (∀ j : Fin Qs.length, (i + j.val, Qs[j]) ∈ L) ∧
        (∀ e ∈ L, ∃ h : e.1 - i < Qs.length, i ≤ e.1 ∧ Qs[e.1 - i]'h = e.2) ∧
        ∀ (f : γq → ℕ), (L.map fun e ↦ f e.2).sum = (Qs.map f).sum := by
  intro i Qs
  induction Qs generalizing i with
  | nil =>
    refine ⟨rfl, rfl, List.nodup_nil, rfl, fun j ↦ j.elim0, fun _ h ↦ (by cases h), fun _ ↦ rfl⟩
  | cons q rest ih =>
    obtain ⟨hlen, hst, hnd, hsnd, hmem, hback, hsum⟩ := ih (i + 1)
    refine ⟨by simp [indexQueriesAux, hlen], by simp [indexQueriesAux, hst], ?_,
      by simp [indexQueriesAux, hsnd], ?_, ?_, ?_⟩
    · simp only [indexQueriesAux, List.map_cons, List.nodup_cons]
      refine ⟨fun h ↦ ?_, hnd⟩
      obtain ⟨e, he, hei⟩ := List.mem_map.mp h
      obtain ⟨_, hle, _⟩ := hback e he
      omega
    · intro j
      rcases j with ⟨jv, hjv⟩
      cases jv with
      | zero => simp [indexQueriesAux]
      | succ jv' =>
        simp only [indexQueriesAux, List.mem_cons]
        right
        have h1 := hmem ⟨jv', by simpa using hjv⟩
        have hadd : i + (jv' + 1) = (i + 1) + jv' := by omega
        simpa [hadd] using h1
    · intro e he
      simp only [indexQueriesAux, List.mem_cons] at he
      rcases he with rfl | htl
      · exact ⟨by simp, le_rfl, by simp⟩
      · obtain ⟨hlt, hle, hget⟩ := hback e htl
        refine ⟨by simp; omega, by omega, ?_⟩
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show e.1 - i ≠ 0 by omega)
        have hm' : e.1 - (i + 1) = m := by omega
        simp only [hm, List.getElem_cons_succ]
        simpa [hm'] using hget
    · intro f
      simp [indexQueriesAux, hsum f]

/-- Routing step through `.level`. -/
public theorem routeSweepQuery_level {α γ : Type*} [LinearOrder α] {root : SweepSkel α γ}
    {qx : α} : (routeSweepQuery (.level root) qx).val = (routeSweepQuery root qx).val := by
  simp [routeSweepQuery]

/-- Routing step descending left at `.router` when `lid < idm`. -/
public theorem routeSweepQuery_router_left {α γ : Type*} [LinearOrder α] {key : γ → α}
    {s depth hR sR idm id1 : ℕ} {sp : α} {l r : SweepSkel α γ}
    (hvr : r.ValidRouter key s depth hR sR idm id1)
    {qx : α} {lid : ℕ} (hlid : lid < idm)
    (hEq : (routeSweepQuery (.router sp l r) qx).val = some lid) :
    qx < sp ∧ (routeSweepQuery l qx).val = some lid := by
  simp only [routeSweepQuery] at hEq
  split_ifs at hEq with hlt
  · exact ⟨hlt, hEq⟩
  · have hbound := ((routeSweepQuery_spec r qx).2 hvr).2.1 lid hEq
    omega

/-- Routing step descending right at `.router` when `idm ≤ lid`. -/
public theorem routeSweepQuery_router_right {α γ : Type*} [LinearOrder α] {key : γ → α}
    {s depth hL sL id0 idm : ℕ} {sp : α} {l r : SweepSkel α γ}
    (hvl : l.ValidRouter key s depth hL sL id0 idm)
    {qx : α} {lid : ℕ} (hlid : idm ≤ lid)
    (hEq : (routeSweepQuery (.router sp l r) qx).val = some lid) :
    sp ≤ qx ∧ (routeSweepQuery r qx).val = some lid := by
  simp only [routeSweepQuery] at hEq
  split_ifs at hEq with hlt
  · have hbound := ((routeSweepQuery_spec l qx).2 hvl).2.1 lid hEq
    omega
  · exact ⟨le_of_not_gt hlt, hEq⟩

/-- Routing step descending through `.strip`. -/
public theorem routeSweepQuery_strip {α γ : Type*} [LinearOrder α] {minX : α}
    {child : SweepSkel α γ} {qx : α} {lid : ℕ}
    (hEq : (routeSweepQuery (.strip minX child) qx).val = some lid) :
    minX ≤ qx ∧ (routeSweepQuery child qx).val = some lid := by
  simp only [routeSweepQuery] at hEq
  split_ifs at hEq with hlt
  exact ⟨le_of_not_gt hlt, hEq⟩

/-- Routing step terminating at `.xLeaf`. -/
public theorem routeSweepQuery_xLeaf {α γ : Type*} [LinearOrder α] {lid0 lid : ℕ} {x0 : α}
    {pts : List γ} {qx : α}
    (hEq : (routeSweepQuery (.xLeaf lid0 x0 pts) qx).val = some lid) :
    x0 ≤ qx ∧ lid0 = lid := by
  simp only [routeSweepQuery] at hEq
  split_ifs at hEq with hle
  exact ⟨hle, Option.some.inj hEq⟩

end Papers.arxiv_2603_11898
