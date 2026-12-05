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

public import Papers.arxiv_2603_11898.TwoDimDominance

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Dimensional Dominance Tradeoff Structure (`thm:tradeoff_dominance_data_structure`)

Formalizes Theorem 3 (`thm:tradeoff_dominance_data_structure`, `main.tex:457-507`) of Glazenburg
and Staals by induction on the dimension `d = m + 2 ≥ 2`:

* Base `m = 0` (`d = 2`): `TwoDimDominanceDS` (`TwoDimDominance.lean`).
* Inductive step `m → m + 1` (`d → d + 1`): a generic `s`-ary strip tree (`HighDimNode`) on
  coordinate `0` storing a `d`-dimensional dominance structure on each prefix projection `L_i'`
  and single-coordinate leaf, routed by balanced `RouterTree`s (`StripPartition.lean`) and
  aggregated via `ColorAcc` (`Defs.lean`).

This yields, for every fixed `d ≥ 2`, `n` colored (optionally weighted) points in `α^d`, and
parameter `2 ≤ s ≤ n`:

* Space `O(n (s log_s n)^{d - 1})`,
* Construction time `O(n log n (s log_s n)^{d - 1})`,
* Query time `O(log n log_s^{d - 2} n + k log_s^{d - 1} n)`.

## Main definitions

* `HighDimNode`, `HighDimNode.buildTimed`, `HighDimNode.query`.
* `DominanceDS`, `DominanceDS.size`, `DominanceDS.buildTimed`, `DominanceDS.query`.

## Main results

* `DominanceDS.buildTimed_spec`: discrete-parameter bounds for all `m : ℕ` (`d = m + 2`) and
  all `2 ≤ s` (used by Section 3 general boxes and Section 5 shallow cuttings).
* `thm_tradeoff_dominance_data_structure_weighted`: weighted/general-order Theorem 3.
* `thm_tradeoff_dominance_data_structure`: unweighted `ℝ^d` (`d ≥ 2`) Theorem 3.
-/

public section

namespace Papers.arxiv_2603_11898

/-! ### Dimension-generic `dropHead` color-weight projection -/

/-- If every point of `P : PointSet (d + 1) φ α W` has coordinate `0` at most `q.corner 0`, then
its `(d + 1)`-dimensional dominance weight equals the `d`-dimensional dominance weight on the
projected point set `P.map ColoredPoint.dropHead`. -/
public theorem colorWeight_map_dropHead {d φ : ℕ} {α W : Type*} [LinearOrder α]
    [AddCommMonoid W] (P : PointSet (d + 1) φ α W) (q : DominanceQuery (d + 1) α)
    (hx : ∀ p ∈ P, p.coord 0 ≤ q.corner 0) (c : Fin φ) :
    colorWeight (P.map ColoredPoint.dropHead) q.dropHead.contains c =
      colorWeight P q.contains c := by
  induction P with
  | nil => simp [colorWeight_nil]
  | cons p ps ih =>
    have hp0 : p.coord 0 ≤ q.corner 0 := hx p List.mem_cons_self
    have hps := ih fun u hu ↦ hx u (List.mem_cons_of_mem _ hu)
    have hq_iff : q.contains p.coord ↔ q.dropHead.contains p.dropHead.coord := by
      simp only [DominanceQuery.contains_iff, DominanceQuery.corner_dropHead,
        ColoredPoint.coord_dropHead, Fin.forall_fin_succ]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hp0, h⟩⟩
    have h1 : p :: ps = [p] ++ ps := rfl
    have h2 : p.dropHead :: ps.map ColoredPoint.dropHead =
        [p.dropHead] ++ ps.map ColoredPoint.dropHead := rfl
    rw [List.map_cons, h2, colorWeight_append, colorWeight_singleton,
      h1, colorWeight_append, colorWeight_singleton, hps]
    congr 1
    have hcol : p.dropHead.color = p.color := rfl
    have hwt : p.dropHead.weight = p.weight := rfl
    rw [hcol, hwt]
    by_cases hc : p.color = c
    · by_cases hq : q.dropHead.contains p.dropHead.coord
      · have hq' : q.contains p.coord := hq_iff.mpr hq
        simp only [hc, hq, hq', and_self, ↓reduceIte]
      · have hq' : ¬ q.contains p.coord := fun h ↦ hq (hq_iff.mp h)
        simp only [hc, hq, hq', false_and, ↓reduceIte]
    · simp only [hc, and_false, ↓reduceIte]

/-! ### Generic `s`-ary strip-tree lifting `HighDimNode` -/

/-- One-dimension strip-tree lift wrapping an arbitrary lower-dimensional data structure `Sub`. -/
public inductive HighDimNode (Sub : Type*) (α : Type*) where
  /-- Empty tree (no points). -/
  | empty
  /-- Single coordinate-`0` leaf storing a lower-dimensional structure on `P.map dropHead`. -/
  | xLeaf (x0 : α) (subDS : Sub)
  /-- Balanced binary router node splitting on coordinate `0`. -/
  | router (splitX : α) (left right : HighDimNode Sub α)
  /-- Strip node storing a lower-dimensional prefix structure `prefDS` on `L_i'` and recursive
  child structure `child` on strip `S_i`. -/
  | strip (minX : α) (prefDS : Sub) (child : HighDimNode Sub α)

/-- Structural size of a `HighDimNode` given the size function `subSize` on embedded structures. -/
@[expose] public def HighDimNode.size {Sub α : Type*} (subSize : Sub → ℕ) :
    HighDimNode Sub α → ℕ
  | .empty => 1
  | .xLeaf _ ds => subSize ds + 1
  | .router _ l r => l.size subSize + r.size subSize + 1
  | .strip _ prefDS child => subSize prefDS + child.size subSize + 1

/-- Convert a `RouterTree` whose leaves are `HighDimNode`s into a single `HighDimNode`. -/
@[expose] public def HighDimNode.ofRouter {Sub α : Type*} :
    RouterTree α (HighDimNode Sub α) → HighDimNode Sub α
  | .leaf _ nd => nd
  | .branch sp l r => .router sp (ofRouter l) (ofRouter r)

/-- Build the list of `(strip.minKey, HighDimNode.strip ...)` entries for one strip level. -/
public def buildHighDimStripsTimed {d φ : ℕ} {α W Sub : Type*}
    (subBuild : PointSet d φ α W → Timed Sub)
    (buildChild : List (KeyRun α (ColoredPoint (d + 1) φ α W)) → Timed (HighDimNode Sub α)) :
    List (Strip α (ColoredPoint (d + 1) φ α W) × List (ColoredPoint (d + 1) φ α W)) →
      Timed (List (α × HighDimNode Sub α))
  | [] => ⟨[], 1⟩
  | (st, prefPts) :: rest =>
    let rPref := subBuild (prefPts.map ColoredPoint.dropHead)
    let rChild := buildChild st.runs
    let rRest := buildHighDimStripsTimed subBuild buildChild rest
    ⟨(st.minKey, .strip st.minKey rPref.val rChild.val) :: rRest.val,
      rPref.steps + rChild.steps + rRest.steps + prefPts.length + 1⟩

/-- Recursive `s`-ary strip-tree construction with explicit depth budget `depth : ℕ`. -/
public def buildHighDimNodeTimed {d φ : ℕ} {α W Sub : Type*}
    (subBuild : PointSet d φ α W → Timed Sub) (s : ℕ) :
    ℕ → List (KeyRun α (ColoredPoint (d + 1) φ α W)) → Timed (HighDimNode Sub α)
  | _, [] => ⟨.empty, 1⟩
  | _, [r] =>
    let rDS := subBuild (r.items.map ColoredPoint.dropHead)
    ⟨.xLeaf r.key rDS.val, rDS.steps + r.items.length + 1⟩
  | 0, _ :: _ :: _ => ⟨.empty, 1⟩
  | depth + 1, r₁ :: r₂ :: rest =>
    let runs := r₁ :: r₂ :: rest
    let N := (flattenRuns runs).length
    let cap := (N + s - 1) / s
    let rPart := partitionRuns cap runs
    let rPref := prefixStrips rPart.val
    let rEnt := buildHighDimStripsTimed subBuild (buildHighDimNodeTimed subBuild s depth) rPref.val
    match rEnt.val with
    | [] => ⟨.empty, rPart.steps + rPref.steps + rEnt.steps + 1⟩
    | e :: es =>
      let rRt := RouterTree.ofNonempty (e :: es) (List.cons_ne_nil e es)
      ⟨HighDimNode.ofRouter rRt.val.1,
        rPart.steps + rPref.steps + rEnt.steps + rRt.steps + N + 1⟩

/-- Build a lifted `(d + 1)`-dimensional dominance tree from a `d`-dimensional builder. -/
public def HighDimNode.buildTimed {d φ : ℕ} {α W Sub : Type*} [LinearOrder α]
    (subBuild : PointSet d φ α W → Timed Sub) (s : ℕ) (P : PointSet (d + 1) φ α W) :
    Timed (HighDimNode Sub α) :=
  let rSort := mergeSortTimed (fun p : ColoredPoint (d + 1) φ α W ↦ p.coord 0) P
  let rGrp := groupByKey (fun p : ColoredPoint (d + 1) φ α W ↦ p.coord 0) rSort.val
  let depth := Nat.clog s (max 1 P.length)
  let rNode := buildHighDimNodeTimed subBuild s depth rGrp.val
  ⟨rNode.val, rSort.steps + rGrp.steps + rNode.steps⟩

/-- Walk a `HighDimNode` along coordinate `0` accumulating `subQuery` answers in `ColorAcc`. -/
public def queryHighDimNode {d φ : ℕ} {α W Sub : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] (subQuery : Sub → DominanceQuery d α → Timed (List (Fin φ × W))) :
    HighDimNode Sub α → DominanceQuery (d + 1) α → ColorAcc φ W → Timed (ColorAcc φ W)
  | .empty, _, acc => ⟨acc, 1⟩
  | .xLeaf x0 ds, q, acc =>
    if x0 ≤ q.corner 0 then
      let r1 := subQuery ds q.dropHead
      let rAcc := acc.addList r1.val
      ⟨rAcc.val, r1.steps + rAcc.steps + 1⟩
    else
      ⟨acc, 1⟩
  | .router splitX l r, q, acc =>
    if splitX ≤ q.corner 0 then
      let rRec := queryHighDimNode subQuery r q acc
      ⟨rRec.val, rRec.steps + 1⟩
    else
      let rRec := queryHighDimNode subQuery l q acc
      ⟨rRec.val, rRec.steps + 1⟩
  | .strip _ prefDS child, q, acc =>
    let r1 := subQuery prefDS q.dropHead
    let rAcc := acc.addList r1.val
    let rRec := queryHighDimNode subQuery child q rAcc.val
    ⟨rRec.val, r1.steps + rAcc.steps + rRec.steps + 1⟩

/-- Answer a `(d + 1)`-dimensional dominance query on a `HighDimNode`. -/
public def HighDimNode.query {d φ : ℕ} {α W Sub : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] (subQuery : Sub → DominanceQuery d α → Timed (List (Fin φ × W)))
    (nd : HighDimNode Sub α) (q : DominanceQuery (d + 1) α) : Timed (List (Fin φ × W)) :=
  let rWalk := queryHighDimNode subQuery nd q (ColorAcc.empty φ W)
  let rRep := rWalk.val.report
  ⟨rRep.val, rWalk.steps + rRep.steps⟩

/-! ### Helper lemmas for `HighDimNode` lifting -/

private theorem highDim_ofRouter_size {Sub α : Type*} (subSize : Sub → ℕ) :
    ∀ (rt : RouterTree α (HighDimNode Sub α)),
      (HighDimNode.ofRouter rt).size subSize =
        ((rt.leaves.map fun p ↦ p.2.size subSize).sum) + (rt.numNodes - rt.leaves.length) ∧
      rt.leaves.length ≤ rt.numNodes := by
  intro rt
  induction rt with
  | leaf _ _ =>
    exact ⟨by simp [HighDimNode.ofRouter], by simp⟩
  | branch _ l r ihl ihr =>
    obtain ⟨hsL, hleL⟩ := ihl
    obtain ⟨hsR, hleR⟩ := ihr
    refine ⟨?_, ?_⟩
    · simp only [HighDimNode.ofRouter, HighDimNode.size, RouterTree.leaves_branch,
        RouterTree.numNodes_branch,
        List.map_append, List.sum_append, List.length_append]
      omega
    · simp only [RouterTree.leaves_branch, RouterTree.numNodes_branch, List.length_append]
      omega

private theorem queryHighDimNode_ofRouter {d φ : ℕ} {α W Sub : Type*} [LinearOrder α]
    [AddCommMonoid W] [DecidableEq W]
    (subQuery : Sub → DominanceQuery d α → Timed (List (Fin φ × W)))
    (q : DominanceQuery (d + 1) α) :
    ∀ (rt : RouterTree α (HighDimNode Sub α)),
      ∀ (acc : ColorAcc φ W),
        let leaf := (rt.route (q.corner 0)).val
        (queryHighDimNode subQuery (HighDimNode.ofRouter rt) q acc).val =
          (queryHighDimNode subQuery leaf.2 q acc).val ∧
        (queryHighDimNode subQuery (HighDimNode.ofRouter rt) q acc).steps ≤
          rt.height + (queryHighDimNode subQuery leaf.2 q acc).steps := by
  intro rt
  induction rt with
  | leaf k nd =>
    intro acc
    exact ⟨rfl, by simp [HighDimNode.ofRouter]⟩
  | branch sp l r ihl ihr =>
    intro acc
    by_cases hsp : sp ≤ q.corner 0
    · have hrt_eq : (RouterTree.route (q.corner 0) (.branch sp l r)).val =
          (RouterTree.route (q.corner 0) r).val := by simp [hsp]
      have hq_eq : queryHighDimNode subQuery (HighDimNode.ofRouter (.branch sp l r)) q acc =
          let rRec := queryHighDimNode subQuery (HighDimNode.ofRouter r) q acc
          ⟨rRec.val, rRec.steps + 1⟩ := by
        simp [HighDimNode.ofRouter, queryHighDimNode, hsp]
      obtain ⟨hv, hst⟩ := ihr acc
      rw [hrt_eq, hq_eq]
      exact ⟨hv, by simp only [RouterTree.height_branch]; omega⟩
    · have hrt_eq : (RouterTree.route (q.corner 0) (.branch sp l r)).val =
          (RouterTree.route (q.corner 0) l).val := by simp [hsp]
      have hq_eq : queryHighDimNode subQuery (HighDimNode.ofRouter (.branch sp l r)) q acc =
          let rRec := queryHighDimNode subQuery (HighDimNode.ofRouter l) q acc
          ⟨rRec.val, rRec.steps + 1⟩ := by
        simp [HighDimNode.ofRouter, queryHighDimNode, hsp]
      obtain ⟨hv, hst⟩ := ihl acc
      rw [hrt_eq, hq_eq]
      exact ⟨hv, by simp only [RouterTree.height_branch]; omega⟩

/-- Query contract for a `HighDimNode` built on `runs` at depth `depth` with fanout `s`. -/
private def HighDimQuerySpec {d φ : ℕ} {α W Sub : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] (subQuery : Sub → DominanceQuery d α → Timed (List (Fin φ × W)))
    (s depth Q0 Q1 : ℕ) (runs : List (KeyRun α (ColoredPoint (d + 1) φ α W)))
    (nd : HighDimNode Sub α) : Prop :=
  ∀ (q : DominanceQuery (d + 1) α) (acc : ColorAcc φ W) (K : ℕ),
    acc.Valid →
    (∀ S : PointSet (d + 1) φ α W, (∀ p ∈ S, p ∈ flattenRuns runs) →
      outputComplexity S q.contains ≤ K) →
    let res := queryHighDimNode subQuery nd q acc
    res.val.Valid ∧
      (∀ c, res.val.totals c = acc.totals c + colorWeight (flattenRuns runs) q.contains c) ∧
      res.steps ≤ (depth + 1) * (Q0 + (Q1 + 1) * K + 2) + depth * (Nat.clog 2 s + 1)

private theorem buildHighDimStripsTimed_spec {d φ : ℕ} {α W Sub : Type*} [LinearOrder α]
    [AddCommMonoid W] [DecidableEq W]
    (subSize : Sub → ℕ)
    (subBuild : PointSet d φ α W → Timed Sub)
    (subQuery : Sub → DominanceQuery d α → Timed (List (Fin φ × W)))
    (s depth N Nmax A B Q0 Q1 : ℕ) (_hA : 1 ≤ A) (_hB : 1 ≤ B) (hN_le : N ≤ Nmax)
    (hsub : ∀ P : PointSet d φ α W, P.length ≤ Nmax →
      let r := subBuild P
      subSize r.val ≤ A * max 1 P.length ∧
      r.steps ≤ B * max 1 P.length ∧
      ∀ q : DominanceQuery d α,
        let res := subQuery r.val q
        CorrectReport P q.contains res.val ∧
        res.steps ≤ Q0 + Q1 * outputComplexity P q.contains)
    (buildChild : List (KeyRun α (ColoredPoint (d + 1) φ α W)) → Timed (HighDimNode Sub α))
    (xs : List (Strip α (ColoredPoint (d + 1) φ α W) × List (ColoredPoint (d + 1) φ α W)))
    (hxs_pref : ∀ p ∈ xs, p.2.length ≤ N)
    (hxs_child : ∀ p ∈ xs,
      let rC := buildChild p.1.runs
      let nc := (flattenRuns p.1.runs).length
      rC.val.size subSize ≤ (depth + 1) * (5 * s * A * nc) ∧
      rC.steps ≤ (depth + 1) * (5 * s * B * nc) ∧
      HighDimQuerySpec subQuery s depth Q0 Q1 p.1.runs rC.val) :
    let r := buildHighDimStripsTimed subBuild buildChild xs
    let totChild := (xs.map fun p ↦ (flattenRuns p.1.runs).length).sum
    r.val.length = xs.length ∧
      r.val.map Prod.fst = xs.map (fun p ↦ p.1.minKey) ∧
      (r.val.map fun p ↦ p.2.size subSize).sum ≤
        xs.length * (A * max 1 N + 1) + (depth + 1) * (5 * s * A * totChild) ∧
      r.steps ≤ xs.length * (B * max 1 N + N + 1) + (depth + 1) * (5 * s * B * totChild) + 1 ∧
      ∀ (i : ℕ) (st : Strip α (ColoredPoint (d + 1) φ α W))
        (prefPts : List (ColoredPoint (d + 1) φ α W))
        (k : α) (nd : HighDimNode Sub α),
        xs[i]? = some (st, prefPts) →
        r.val[i]? = some (k, nd) →
        k = st.minKey ∧
        ∃ prefDS child,
          nd = .strip st.minKey prefDS child ∧
          HighDimQuerySpec subQuery s depth Q0 Q1 st.runs child ∧
          (∀ qd : DominanceQuery d α,
            let res := subQuery prefDS qd
            CorrectReport (prefPts.map ColoredPoint.dropHead) qd.contains res.val ∧
            res.steps ≤ Q0 + Q1 *
              outputComplexity (prefPts.map ColoredPoint.dropHead) qd.contains) := by
  induction xs with
  | nil =>
    refine ⟨rfl, rfl, by simp [buildHighDimStripsTimed], by simp [buildHighDimStripsTimed],
      fun _ _ _ _ _ h _ ↦ by simp at h⟩
  | cons hd tl ih =>
    rcases hd with ⟨st, prefPts⟩
    have hpref_le : prefPts.length ≤ N := hxs_pref (st, prefPts) List.mem_cons_self
    obtain ⟨hc_sz, hc_st, hc_q⟩ := hxs_child (st, prefPts) List.mem_cons_self
    obtain ⟨htl_len, htl_fst, htl_sz, htl_st, htl_idx⟩ :=
      ih (fun p hp ↦ hxs_pref p (List.mem_cons_of_mem _ hp))
         (fun p hp ↦ hxs_child p (List.mem_cons_of_mem _ hp))
    dsimp only at hc_sz hc_st htl_sz htl_st
    have hml : (prefPts.map ColoredPoint.dropHead).length = prefPts.length := List.length_map ..
    obtain ⟨hp_sz, hp_st, hp_q⟩ := hsub (prefPts.map ColoredPoint.dropHead) (by omega)
    rw [hml] at hp_sz hp_st
    have hmax_le : max 1 prefPts.length ≤ max 1 N := by omega
    have hp_sz' : subSize (subBuild (prefPts.map ColoredPoint.dropHead)).val ≤ A * max 1 N :=
      le_trans hp_sz (Nat.mul_le_mul_left A hmax_le)
    have hp_st' : (subBuild (prefPts.map ColoredPoint.dropHead)).steps ≤ B * max 1 N :=
      le_trans hp_st (Nat.mul_le_mul_left B hmax_le)
    refine ⟨by simp [buildHighDimStripsTimed, htl_len], by simp [buildHighDimStripsTimed, htl_fst],
      ?_, ?_, ?_⟩
    · simp only [buildHighDimStripsTimed, List.map_cons, List.sum_cons, HighDimNode.size,
        List.length_cons]
      have h1 : (tl.length + 1) * (A * max 1 N + 1) =
          tl.length * (A * max 1 N + 1) + (A * max 1 N + 1) := by ring
      have h2 : (depth + 1) * (5 * s * A * ((flattenRuns st.runs).length +
          (tl.map fun p ↦ (flattenRuns p.1.runs).length).sum)) =
          (depth + 1) * (5 * s * A * (flattenRuns st.runs).length) +
          (depth + 1) * (5 * s * A * (tl.map fun p ↦ (flattenRuns p.1.runs).length).sum) := by ring
      omega
    · simp only [buildHighDimStripsTimed, List.length_cons, List.map_cons, List.sum_cons]
      have h1 : (tl.length + 1) * (B * max 1 N + N + 1) =
          tl.length * (B * max 1 N + N + 1) + (B * max 1 N + N + 1) := by ring
      have h2 : (depth + 1) * (5 * s * B * ((flattenRuns st.runs).length +
          (tl.map fun p ↦ (flattenRuns p.1.runs).length).sum)) =
          (depth + 1) * (5 * s * B * (flattenRuns st.runs).length) +
          (depth + 1) * (5 * s * B * (tl.map fun p ↦ (flattenRuns p.1.runs).length).sum) := by ring
      omega
    · intro i st' prefPts' k nd hxi hri
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hxi
        simp only [buildHighDimStripsTimed, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hri
        rcases hxi with ⟨rfl, rfl⟩
        rcases hri with ⟨rfl, rfl⟩
        exact ⟨rfl, _, _, rfl, hc_q, hp_q⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hxi
        simp only [buildHighDimStripsTimed, List.getElem?_cons_succ] at hri
        exact htl_idx j st' prefPts' k nd hxi hri

/-- Helper covering the single-run base case `runs = [r₁]` for `buildHighDimNodeTimed`. -/
private theorem buildHighDimNode_singleton_spec {d φ : ℕ} {α W Sub : Type*} [LinearOrder α]
    [AddCommMonoid W] [DecidableEq W]
    (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    (subSize : Sub → ℕ)
    (subBuild : PointSet d φ α W → Timed Sub)
    (subQuery : Sub → DominanceQuery d α → Timed (List (Fin φ × W)))
    (s : ℕ) (hs : 2 ≤ s) (Nmax A B Q0 Q1 : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hsub : ∀ P : PointSet d φ α W, P.length ≤ Nmax →
      let r := subBuild P
      subSize r.val ≤ A * max 1 P.length ∧
      r.steps ≤ B * max 1 P.length ∧
      ∀ q : DominanceQuery d α,
        let res := subQuery r.val q
        CorrectReport P q.contains res.val ∧
        res.steps ≤ Q0 + Q1 * outputComplexity P q.contains)
    (depth : ℕ) (r₁ : KeyRun α (ColoredPoint (d + 1) φ α W))
    (hr1 : r₁.items ≠ [] ∧ ∀ p ∈ r₁.items, p.coord 0 = r₁.key)
    (hNmax : (flattenRuns [r₁]).length ≤ Nmax) :
    let r := buildHighDimNodeTimed subBuild s depth [r₁]
    let N := (flattenRuns [r₁]).length
    ([r₁] = [] → r.val = .empty ∧ r.steps = 1) ∧
    ([r₁] ≠ [] →
      r.val.size subSize ≤ (depth + 1) * (5 * s * A * N) ∧
      r.steps ≤ (depth + 1) * (5 * s * B * N)) ∧
    HighDimQuerySpec subQuery s depth Q0 Q1 [r₁] r.val := by
  have hN_pos : 1 ≤ r₁.items.length := List.length_pos_of_ne_nil hr1.1
  have hflat_eq : flattenRuns [r₁] = r₁.items := by simp
  have hml : (r₁.items.map ColoredPoint.dropHead).length = r₁.items.length := List.length_map ..
  obtain ⟨hs_sz, hs_st, hs_q⟩ := hsub (r₁.items.map ColoredPoint.dropHead)
    (by rw [hml, ← hflat_eq]; exact hNmax)
  rw [hml, max_eq_right hN_pos] at hs_sz hs_st
  refine ⟨(fun h ↦ by cases h), ?_, ?_⟩
  · intro _
    simp only [buildHighDimNodeTimed, HighDimNode.size, hflat_eq]
    have h1 : A * r₁.items.length + 1 ≤ (depth + 1) * (5 * s * A * r₁.items.length) := by
      have hAN : 1 ≤ A * r₁.items.length := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have h2 : 2 * (A * r₁.items.length) ≤ (depth + 1) * (5 * s * A * r₁.items.length) := by
        calc 2 * (A * r₁.items.length) = 1 * (2 * (A * r₁.items.length)) := by ring
          _ ≤ (depth + 1) * ((5 * s) * (A * r₁.items.length)) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
          _ = (depth + 1) * (5 * s * A * r₁.items.length) := by ring
      omega
    have h2 : B * r₁.items.length + r₁.items.length + 1 ≤
        (depth + 1) * (5 * s * B * r₁.items.length) := by
      have hN_le : r₁.items.length ≤ B * r₁.items.length := Nat.le_mul_of_pos_left _ hB
      have hBN : 1 ≤ B * r₁.items.length := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have h3 : 3 * (B * r₁.items.length) ≤ (depth + 1) * (5 * s * B * r₁.items.length) := by
        calc 3 * (B * r₁.items.length) = 1 * (3 * (B * r₁.items.length)) := by ring
          _ ≤ (depth + 1) * ((5 * s) * (B * r₁.items.length)) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
          _ = (depth + 1) * (5 * s * B * r₁.items.length) := by ring
      omega
    exact ⟨by omega, by omega⟩
  · intro q acc K hacc hK
    simp only [buildHighDimNodeTimed]
    unfold queryHighDimNode
    split_ifs with hx
    · obtain ⟨hcorr, hst1⟩ := hs_q q.dropHead
      obtain ⟨hv_a, htot_a, hst_a⟩ := ColorAcc.addList_spec hzero hacc _
      have hcw : ∀ c, colorWeight (r₁.items.map ColoredPoint.dropHead) q.dropHead.contains c =
          colorWeight (flattenRuns [r₁]) q.contains c := by
        intro c; rw [hflat_eq]
        exact colorWeight_map_dropHead r₁.items q (fun p hp ↦ (hr1.2 p hp).symm ▸ hx) c
      have hK_le : outputComplexity (r₁.items.map ColoredPoint.dropHead)
          q.dropHead.contains ≤ K := by
        rw [outputComplexity_congr_colorWeight hcw]
        exact hK (flattenRuns [r₁]) (fun _ h ↦ h)
      refine ⟨hv_a, fun c ↦ ?_, ?_⟩
      · rw [htot_a c, hcorr.sum_filter_eq c, hcw c]
      · dsimp only
        rw [hst_a, hcorr.length_eq]
        have hmul : Q1 * outputComplexity (r₁.items.map ColoredPoint.dropHead) q.dropHead.contains ≤
            Q1 * K := Nat.mul_le_mul_left Q1 hK_le
        have h1 : Q0 + (Q1 + 1) * K + 2 = Q0 + Q1 * K + K + 2 := by ring
        have h2 : Q0 + (Q1 + 1) * K + 2 ≤ (depth + 1) * (Q0 + (Q1 + 1) * K + 2) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
    · have hnone : ∀ p ∈ flattenRuns [r₁], ¬ q.contains p.coord := by
        intro p hp hq
        rw [hflat_eq] at hp
        have hle := hq 0; rw [hr1.2 p hp] at hle; exact hx hle
      exact ⟨hacc, fun c ↦ by rw [colorWeight_eq_zero_of_forall_not hnone c, add_zero],
        by dsimp only
           have : 1 ≤ (depth + 1) * (Q0 + (Q1 + 1) * K + 2) :=
             le_trans (by omega : 1 ≤ Q0 + (Q1 + 1) * K + 2)
               (Nat.le_mul_of_pos_left _ (by omega))
           omega⟩

/-- Master structural induction for `buildHighDimNodeTimed` (one dimension lift `d → d + 1`). -/
private theorem buildHighDimNodeTimed_spec {d φ : ℕ} {α W Sub : Type*} [LinearOrder α]
    [AddCommMonoid W] [DecidableEq W]
    (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    (subSize : Sub → ℕ)
    (subBuild : PointSet d φ α W → Timed Sub)
    (subQuery : Sub → DominanceQuery d α → Timed (List (Fin φ × W)))
    (s : ℕ) (hs : 2 ≤ s) (Nmax G A B Q0 Q1 : ℕ)
    (hG : 1 ≤ G) (hG_clog : Nat.clog 2 (max 1 Nmax) ≤ G)
    (hA : 1 ≤ A) (hB : 10 * G ≤ B)
    (hsub : ∀ P : PointSet d φ α W, P.length ≤ Nmax →
      let r := subBuild P
      subSize r.val ≤ A * max 1 P.length ∧
      r.steps ≤ B * max 1 P.length ∧
      ∀ q : DominanceQuery d α,
        let res := subQuery r.val q
        CorrectReport P q.contains res.val ∧
        res.steps ≤ Q0 + Q1 * outputComplexity P q.contains) :
    ∀ (depth : ℕ) (runs : List (KeyRun α (ColoredPoint (d + 1) φ α W))),
      runs.Pairwise (fun a b ↦ a.key < b.key) →
      (∀ r ∈ runs, r.items ≠ [] ∧ ∀ p ∈ r.items, p.coord 0 = r.key) →
      (flattenRuns runs).length ≤ Nmax →
      (1 < runs.length → (flattenRuns runs).length ≤ s ^ depth) →
      let r := buildHighDimNodeTimed subBuild s depth runs
      let N := (flattenRuns runs).length
      (runs = [] → r.val = .empty ∧ r.steps = 1) ∧
      (runs ≠ [] →
        r.val.size subSize ≤ (depth + 1) * (5 * s * A * N) ∧
        r.steps ≤ (depth + 1) * (5 * s * B * N)) ∧
      HighDimQuerySpec subQuery s depth Q0 Q1 runs r.val := by
  have hB1 : 1 ≤ B := by omega
  intro depth
  induction depth with
  | zero =>
    intro runs hpw hall hNmax hpow
    cases runs with
    | nil =>
      refine ⟨fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ absurd rfl h, ?_⟩
      intro q acc K hacc _
      refine ⟨hacc, fun c ↦ by
        simp only [buildHighDimNodeTimed, queryHighDimNode, flattenRuns_eq_flatten, List.map_nil,
          List.flatten_nil, colorWeight_nil, add_zero],
        by simp [buildHighDimNodeTimed, queryHighDimNode]⟩
    | cons r₁ rest =>
      cases rest with
      | nil =>
        exact buildHighDimNode_singleton_spec hzero subSize subBuild subQuery s hs Nmax A B Q0 Q1
          hA hB1 hsub 0 r₁ (hall r₁ List.mem_cons_self) hNmax
      | cons r₂ rest' =>
        exfalso
        have hle1 : (flattenRuns (r₁ :: r₂ :: rest')).length ≤ 1 := by
          simpa using hpow (by simp)
        have h1 : 1 ≤ r₁.items.length :=
          List.length_pos_of_ne_nil (hall r₁ List.mem_cons_self).1
        have h2 : 1 ≤ r₂.items.length :=
          List.length_pos_of_ne_nil (hall r₂ (List.mem_cons_of_mem _ List.mem_cons_self)).1
        simp only [flattenRuns_cons, List.length_append] at hle1
        omega
  | succ depth ih =>
    intro runs hpw hall hNmax hpow
    cases runs with
    | nil =>
      refine ⟨fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ absurd rfl h, ?_⟩
      intro q acc K hacc _
      refine ⟨hacc, fun c ↦ by
        simp only [buildHighDimNodeTimed, queryHighDimNode, flattenRuns_eq_flatten, List.map_nil,
          List.flatten_nil, colorWeight_nil, add_zero],
        by have : 1 ≤ (depth + 1 + 1) * (Q0 + (Q1 + 1) * K + 2) :=
             le_trans (by omega : 1 ≤ Q0 + (Q1 + 1) * K + 2)
               (Nat.le_mul_of_pos_left _ (by omega))
           simp only [buildHighDimNodeTimed, queryHighDimNode]; omega⟩
    | cons r₁ rest =>
      cases rest with
      | nil =>
        exact buildHighDimNode_singleton_spec hzero subSize subBuild subQuery s hs Nmax A B Q0 Q1
          hA hB1 hsub (depth + 1) r₁ (hall r₁ List.mem_cons_self) hNmax
      | cons r₂ rest' =>
        set runs : List (KeyRun α (ColoredPoint (d + 1) φ α W)) := r₁ :: r₂ :: rest'
        set N := (flattenRuns runs).length
        set cap := (N + s - 1) / s
        have hN_def : (flattenRuns runs).length = N := rfl
        have hcap_def : ((flattenRuns runs).length + s - 1) / s = cap := rfl
        have hN_ge2 : 2 ≤ N := by
          have h1 : 1 ≤ r₁.items.length :=
            List.length_pos_of_ne_nil (hall r₁ List.mem_cons_self).1
          have h2 : 1 ≤ r₂.items.length :=
            List.length_pos_of_ne_nil (hall r₂ (List.mem_cons_of_mem _ List.mem_cons_self)).1
          simp only [N, runs, flattenRuns_cons, List.length_append]
          omega
        have hN_pow : N ≤ s ^ (depth + 1) := hpow (by simp [runs])
        have hcap_le : cap ≤ s ^ depth := by
          have hmul : N + s - 1 < s * (s ^ depth + 1) := by
            have hpow' : s ^ (depth + 1) = s * s ^ depth := by rw [pow_succ']
            have : s * (s ^ depth + 1) = s * s ^ depth + s := by ring
            omega
          have hlt := Nat.div_lt_of_lt_mul hmul
          omega
        obtain ⟨hpart_flat, hpart_val, hpart_pw, hpart_tot, hpart_2s, hpart_runs, hpart_st⟩ :=
          partitionRuns_spec s hs runs hpw (fun r hr ↦ (hall r hr).1)
        rw [hcap_def] at hpart_flat hpart_val hpart_pw hpart_tot hpart_2s hpart_runs hpart_st
        rw [hN_def] at hpart_tot
        set ss := (partitionRuns cap runs).val
        have hflat_ss : flattenStrips ss = flattenRuns runs := by
          simp [flattenStrips_eq_flattenRuns, ss, hpart_flat]
        obtain ⟨hpref_len, hpref_fst, hpref_idx, hpref_st⟩ := prefixStripsAux_spec ss []
        set prefList := (prefixStrips ss).val
        have hpref_len' : prefList.length = ss.length := hpref_len
        have hpref_fst' : prefList.map Prod.fst = ss := hpref_fst
        have hpref_st' : (prefixStrips ss).steps ≤ ss.length * (N + 1) + 1 := by
          simpa [prefixStrips_eq_aux, hflat_ss, hN_def] using hpref_st
        have hss_ne : ss ≠ [] := by
          intro hnil; rw [hnil] at hpart_flat; simp at hpart_flat
        have hruns_le_N : runs.length ≤ N :=
          runs_length_le_flatten runs (fun r hr ↦ (hall r hr).1)
        have hmem_st_run : ∀ st ∈ ss, ∀ r ∈ st.runs, r ∈ runs := by
          intro st hst r hr
          rw [← hpart_flat]
          simp only [flattenStripsRuns_eq_flatten, List.mem_flatten, List.mem_map]
          exact ⟨st.runs, ⟨st, hst, rfl⟩, hr⟩
        have hst_len_le : ∀ st ∈ ss, (flattenRuns st.runs).length ≤ N := by
          intro st hst
          have hcnt : st.count = (flattenRuns st.runs).length := (hpart_val st hst).2.1
          have h1 : st.count ≤ stripsTotalCount ss := by
            have : st.count ∈ ss.map Strip.count := List.mem_map.mpr ⟨st, hst, rfl⟩
            exact List.le_sum_of_mem this
          omega
        have hxs_pref : ∀ p ∈ prefList, p.2.length ≤ N := by
          intro ⟨st, prefPts⟩ hm
          obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hm
          have hget : prefList[i]? = some (st, prefPts) := by
            rw [List.getElem?_eq_getElem hi_lt, hi_eq]
          obtain ⟨_, hplen⟩ := hpref_idx i st prefPts hget
          simpa [hflat_ss, hN_def] using hplen
        have hxs_child : ∀ p ∈ prefList,
            let rC := buildHighDimNodeTimed subBuild s depth p.1.runs
            let nc := (flattenRuns p.1.runs).length
            rC.val.size subSize ≤ (depth + 1) * (5 * s * A * nc) ∧
            rC.steps ≤ (depth + 1) * (5 * s * B * nc) ∧
            HighDimQuerySpec subQuery s depth Q0 Q1 p.1.runs rC.val := by
          intro ⟨st, prefPts⟩ hm
          have hst_ss : st ∈ ss := by
            rw [← hpref_fst']; exact List.mem_map.mpr ⟨(st, prefPts), hm, rfl⟩
          have hv_st := hpart_val st hst_ss
          obtain ⟨_, hne_b, hq_c⟩ :=
            ih st.runs hv_st.2.2.1 (fun r hr ↦ hall r (hmem_st_run st hst_ss r hr))
              (le_trans (hst_len_le st hst_ss) hNmax)
              (fun hgt ↦ by
                have hcnt : st.count = (flattenRuns st.runs).length := hv_st.2.1
                have hcap_st : st.count ≤ cap := hv_st.2.2.2.2.2.2 hgt
                omega)
          obtain ⟨hc1, hc2⟩ := hne_b hv_st.1
          exact ⟨hc1, hc2, hq_c⟩
        obtain ⟨hent_len, hent_fst, hent_sz, hent_st, hent_idx⟩ :=
          buildHighDimStripsTimed_spec subSize subBuild subQuery s depth N Nmax A B Q0 Q1 hA hB1
            hNmax hsub (buildHighDimNodeTimed subBuild s depth) prefList hxs_pref hxs_child
        set ent := (buildHighDimStripsTimed subBuild (buildHighDimNodeTimed subBuild s depth)
          prefList).val
        have hent_ne : ent ≠ [] := by
          intro hnil; have := congrArg List.length hnil
          rw [hent_len, hpref_len'] at this
          exact hss_ne (List.eq_nil_of_length_eq_zero this)
        have htot_child : (prefList.map fun p ↦ (flattenRuns p.1.runs).length).sum = N := by
          have hmap_eq : (prefList.map fun p ↦ (flattenRuns p.1.runs).length) =
              ss.map fun st ↦ (flattenRuns st.runs).length := by
            rw [← hpref_fst', List.map_map]; rfl
          rw [hmap_eq, sum_strip_flatten_length, hflat_ss]
        rw [htot_child] at hent_sz hent_st
        have hent_pw : ent.Pairwise (fun a b ↦ a.1 < b.1) := by
          have h1 : (ent.map Prod.fst).Pairwise (· < ·) := by
            rw [hent_fst]
            have h2 : (prefList.map fun p ↦ p.1.minKey) = ss.map Strip.minKey := by
              rw [← hpref_fst', List.map_map]; rfl
            rw [h2, List.pairwise_map]
            refine hpart_pw.imp_of_mem fun {a b} ha _ hlt ↦ ?_
            have hva := hpart_val a ha
            obtain ⟨r, hr, hrm⟩ := hva.2.2.2.2.1
            have hmin_le_max : a.minKey ≤ a.maxKey := by
              rw [← hrm]; exact (hva.2.2.2.1 r hr).2
            exact lt_of_le_of_lt hmin_le_max hlt
          exact List.pairwise_map.mp h1
        cases hEnt_eq : ent with
        | nil => exact absurd hEnt_eq hent_ne
        | cons e es =>
          obtain ⟨hrt_lv, _, hrt_val, hrt_ht, hrt_nd, hrt_st⟩ :=
            RouterTree.ofNonempty_spec (e :: es) (List.cons_ne_nil e es) (hEnt_eq ▸ hent_pw)
          set rt := (RouterTree.ofNonempty (e :: es) (List.cons_ne_nil e es)).val.1
          obtain ⟨hor_sz, _⟩ := highDim_ofRouter_size subSize rt
          have hlen_ent : (e :: es).length = ss.length := by
            rw [← hEnt_eq, hent_len, hpref_len']
          have hss_le_2s : ss.length ≤ 2 * s := by omega
          have hss_le_N : ss.length ≤ N := le_trans hpart_runs hruns_le_N
          have hbuild_eq : buildHighDimNodeTimed subBuild s (depth + 1) runs =
              ⟨HighDimNode.ofRouter rt,
                (partitionRuns cap runs).steps + (prefixStrips ss).steps +
                (buildHighDimStripsTimed subBuild (buildHighDimNodeTimed subBuild s depth)
                  prefList).steps +
                (RouterTree.ofNonempty (e :: es) (List.cons_ne_nil e es)).steps + N + 1⟩ := by
            unfold buildHighDimNodeTimed
            dsimp only
            change (match ent with
              | [] => (⟨.empty, (partitionRuns cap runs).steps + (prefixStrips ss).steps +
                  (buildHighDimStripsTimed subBuild (buildHighDimNodeTimed subBuild s depth)
                    prefList).steps + 1⟩ : Timed (HighDimNode Sub α))
              | e' :: es' =>
                let rRt := RouterTree.ofNonempty (e' :: es') (List.cons_ne_nil e' es')
                ⟨HighDimNode.ofRouter rRt.val.1,
                  (partitionRuns cap runs).steps + (prefixStrips ss).steps +
                  (buildHighDimStripsTimed subBuild (buildHighDimNodeTimed subBuild s depth)
                    prefList).steps +
                  rRt.steps + N + 1⟩) = _
            rw [hEnt_eq]
          rw [hbuild_eq]
          rw [hpref_len'] at hent_sz hent_st
          refine ⟨(fun h ↦ absurd h (List.cons_ne_nil r₁ (r₂ :: rest'))), ?_, ?_⟩
          · intro _
            have hmaxN : max 1 N = N := max_eq_right (by omega)
            rw [hmaxN] at hent_sz hent_st
            refine ⟨?_, ?_⟩
            · -- Size bound: `(depth + 2) * (5 * s * A * N)`
              rw [hor_sz, hrt_lv, ← hEnt_eq, hrt_nd, hlen_ent]
              have h1 : ss.length * (A * N + 1) + ss.length ≤ 5 * s * A * N := by
                have hE : ss.length * (A * N + 1) + ss.length = ss.length * (A * N + 2) := by ring
                have hA1 : ss.length * (A * N + 2) ≤ (2 * s) * (A * N + 2) :=
                  Nat.mul_le_mul_right _ hss_le_2s
                have hAN2 : 2 ≤ A * N := by
                  calc 2 = 1 * 2 := by ring
                    _ ≤ A * N := Nat.mul_le_mul hA hN_ge2
                have hA2 : (2 * s) * (A * N + 2) ≤ (2 * s) * (2 * (A * N)) :=
                  Nat.mul_le_mul_left _ (by omega)
                have hA3 : (2 * s) * (2 * (A * N)) = 4 * (s * A * N) := by ring
                have hA4 : 5 * s * A * N = 5 * (s * A * N) := by ring
                omega
              have h2 : (depth + 1 + 1) * (5 * s * A * N) =
                  5 * s * A * N + (depth + 1) * (5 * s * A * N) := by ring
              omega
            · -- Build steps bound: `(depth + 2) * (5 * s * B * N)`
              have hcl_ss : Nat.clog 2 ss.length ≤ G :=
                le_trans (Nat.clog_mono_right 2 (by omega)) hG_clog
              have hrt_st' : (RouterTree.ofNonempty (e :: es) (List.cons_ne_nil e es)).steps ≤
                  ss.length * (G + 3) := by
                rw [hlen_ent] at hrt_st
                have : ss.length * (Nat.clog 2 ss.length + 3) ≤ ss.length * (G + 3) :=
                  Nat.mul_le_mul_left _ (by omega)
                omega
              have hlev : (partitionRuns cap runs).steps + (prefixStrips ss).steps +
                  ss.length * (B * N + N + 1) + 1 +
                  (RouterTree.ofNonempty (e :: es) (List.cons_ne_nil e es)).steps + N + 1 ≤
                  5 * s * B * N := by
                have hA1 : ss.length * (B * N + N + 1) ≤ (2 * s) * (B * N + N + 1) :=
                  Nat.mul_le_mul_right _ hss_le_2s
                have hA2 : ss.length * (N + 1) ≤ (2 * s) * (N + 1) :=
                  Nat.mul_le_mul_right _ hss_le_2s
                have hA3 : ss.length * (G + 3) ≤ (2 * s) * (G + 3) :=
                  Nat.mul_le_mul_right _ hss_le_2s
                have hN_le_BN : N ≤ B * N := Nat.le_mul_of_pos_left N hB1
                have hG_le_BN : G + 3 ≤ B * N := by
                  calc G + 3 ≤ 10 * G := by omega
                    _ ≤ B := hB
                    _ = B * 1 := (mul_one B).symm
                    _ ≤ B * N := Nat.mul_le_mul_left B (by omega)
                have h1_le_BN : 1 ≤ B * N := by omega
                have h2N_le_BN : 2 * N ≤ B * N := Nat.mul_le_mul_right N (by omega)
                have hE : (2 * s) * (B * N + N + 1) + (2 * s) * (N + 1) + (2 * s) * (G + 3) +
                    2 * N + 4 ≤ 5 * s * B * N := by
                  have h1 : (2 * s) * (B * N + N + 1) ≤ (2 * s) * (2 * (B * N)) :=
                    Nat.mul_le_mul_left _ (by omega)
                  have h2 : (2 * s) * (N + 1) + (2 * s) * (G + 3) + 2 * N + 4 ≤
                      s * (B * N) := by
                    have hN_B : 2 * N + 4 ≤ 4 * N := by omega
                    have hN1_le : 2 * (N + 1) ≤ 3 * N := by omega
                    have h3N : 3 * (s * N) + 2 * (s * (G + 3)) + 4 * N ≤ s * (B * N) := by
                      have h10 : 10 * G ≤ B := hB
                      have hG3 : 2 * (G + 3) ≤ 8 * G := by omega
                      have hBN_ge : 10 * (s * N) ≤ s * (B * N) := by
                        have hB10 : 10 ≤ B := by omega
                        calc 10 * (s * N) = s * (10 * N) := by ring
                          _ ≤ s * (B * N) := Nat.mul_le_mul_left s (Nat.mul_le_mul_right N hB10)
                      have hsG : 2 * (s * (G + 3)) ≤ 4 * (s * (G * N)) := by
                        have : 2 * (G + 3) ≤ 4 * (G * 2) := by omega
                        have : 2 * (G + 3) ≤ 4 * (G * N) :=
                          le_trans this (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left G hN_ge2))
                        calc 2 * (s * (G + 3)) = s * (2 * (G + 3)) := by ring
                          _ ≤ s * (4 * (G * N)) := Nat.mul_le_mul_left s this
                          _ = 4 * (s * (G * N)) := by ring
                      have hsGN : 10 * (s * (G * N)) ≤ s * (B * N) := by
                        calc 10 * (s * (G * N)) = s * ((10 * G) * N) := by ring
                          _ ≤ s * (B * N) := Nat.mul_le_mul_left s (Nat.mul_le_mul_right N h10)
                      have h4N : 4 * N ≤ 2 * (s * N) := by
                        calc 4 * N = 2 * (2 * N) := by ring
                          _ ≤ 2 * (s * N) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right N hs)
                      have hsN_le : s * N ≤ s * (G * N) :=
                        Nat.mul_le_mul_left s (Nat.le_mul_of_pos_left N hG)
                      omega
                    have hE2 : (2 * s) * (N + 1) = s * (2 * (N + 1)) := by ring
                    have hE3 : (2 * s) * (G + 3) = 2 * (s * (G + 3)) := by ring
                    have hE4 : s * (2 * (N + 1)) ≤ 3 * (s * N) := by
                      calc s * (2 * (N + 1)) ≤ s * (3 * N) := Nat.mul_le_mul_left s hN1_le
                        _ = 3 * (s * N) := by ring
                    omega
                  have h45 : (2 * s) * (2 * (B * N)) + s * (B * N) = 5 * s * B * N := by ring
                  omega
                omega
              have htot_eq : (depth + 1 + 1) * (5 * s * B * N) =
                  5 * s * B * N + (depth + 1) * (5 * s * B * N) := by ring
              dsimp only
              omega
          · -- Query correctness and step bound!
            intro q acc K hacc hK
            obtain ⟨hval_eq, hst_rt⟩ := queryHighDimNode_ofRouter subQuery q rt acc
            set leaf := (rt.route (q.corner 0)).val
            have hleaf_mem : leaf ∈ ent := by
              rw [hEnt_eq, ← hrt_lv]
              by_cases hex : ∃ p ∈ rt.leaves, p.1 ≤ q.corner 0
              · exact (RouterTree.route_spec (q.corner 0) rt hrt_val hex).2.1
              · push Not at hex
                exact (RouterTree.route_lt_all (q.corner 0) rt hrt_val hex).2.1
            obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hleaf_mem
            have hi_ent : ent[i]? = some leaf := by
              rw [List.getElem?_eq_getElem hi_lt, hi_eq]
            have hi_pref_lt : i < prefList.length := by omega
            set p_i := prefList[i]
            have hi_pref : prefList[i]? = some p_i := List.getElem?_eq_getElem hi_pref_lt
            obtain ⟨hk_eq, prefDS, child, hnd_eq, hchild_q, hpref_q⟩ :=
              hent_idx i p_i.1 p_i.2 leaf.1 leaf.2 hi_pref hi_ent
            have hi_ss_lt : i < ss.length := by omega
            have hi_ss : ss[i]? = some p_i.1 := by
              have h1 := congrArg (fun l ↦ l[i]?) hpref_fst'
              rw [List.getElem?_map, hi_pref, Option.map_some] at h1
              exact h1.symm
            obtain ⟨hpi_pref_eq, _⟩ := hpref_idx i p_i.1 p_i.2 hi_pref
            simp only [List.nil_append] at hpi_pref_eq
            rw [hnd_eq] at hval_eq hst_rt
            have hq_strip : queryHighDimNode subQuery (.strip p_i.1.minKey prefDS child) q acc =
                let r1 := subQuery prefDS q.dropHead
                let rAcc := acc.addList r1.val
                let rRec := queryHighDimNode subQuery child q rAcc.val
                ⟨rRec.val, r1.steps + rAcc.steps + rRec.steps + 1⟩ := rfl
            obtain ⟨hcorr1, hst1⟩ := hpref_q q.dropHead
            set r1Val := (subQuery prefDS q.dropHead).val
            obtain ⟨hv_a1, htot_a1, hst_a1⟩ := ColorAcc.addList_spec hzero hacc r1Val
            have hsub_child : ∀ S : PointSet (d + 1) φ α W,
                (∀ p ∈ S, p ∈ flattenRuns p_i.1.runs) → outputComplexity S q.contains ≤ K := by
              intro S hS; apply hK S; intro p hp
              rw [← hflat_ss, flattenStrips_split_at hi_ss]
              exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (hS p hp))))
            obtain ⟨hv_rec, htot_rec, hst_rec⟩ :=
              hchild_q q (acc.addList r1Val).val K hv_a1 hsub_child
            -- Partition proof (right strips strictly > `q.corner 0`, left prefix ≤ `q.corner 0`):
            have hright_zero : ∀ j, i < j → ∀ st_j, ss[j]? = some st_j →
                ∀ p ∈ flattenRuns st_j.runs, q.corner 0 < p.coord 0 := by
              intro j hij st_j hj_ss p hp
              have hst_j_mem : st_j ∈ ss := List.mem_of_getElem? hj_ss
              have hv_j := hpart_val st_j hst_j_mem
              have hp_ge : st_j.minKey ≤ p.coord 0 := by
                simp only [flattenRuns_eq_flatten, List.mem_flatten, List.mem_map] at hp
                rcases hp with ⟨_, ⟨r, hr_s, rfl⟩, hp_r⟩
                have hreq := (hall r (hmem_st_run st_j hst_j_mem r hr_s)).2 p hp_r
                rw [hreq]; exact (hv_j.2.2.2.1 r hr_s).1
              have hj_lt : j < ent.length := by
                have := (List.getElem?_eq_some_iff.mp hj_ss).1; omega
              have hj_key : ent[j].1 = st_j.minKey := by
                have h1 := congrArg (fun l ↦ l[j]?) hent_fst
                have hj_pref : j < prefList.length := by omega
                have h2 := congrArg (fun l ↦ l[j]?) hpref_fst'
                rw [List.getElem?_map, List.getElem?_eq_getElem hj_lt, Option.map_some] at h1
                rw [List.getElem?_map, List.getElem?_eq_getElem hj_pref, Option.map_some] at h1
                rw [List.getElem?_map, List.getElem?_eq_getElem hj_pref, Option.map_some] at h2
                rw [hj_ss] at h2; injection h2 with hpj
                rw [hpj] at h1; exact Option.some.inj h1
              have hj_in_rt : ent[j] ∈ rt.leaves := by
                rw [hrt_lv, ← hEnt_eq]; exact List.getElem_mem hj_lt
              by_cases hex : ∃ u ∈ rt.leaves, u.1 ≤ q.corner 0
              · have hlast := (RouterTree.route_spec (q.corner 0) rt hrt_val hex).1
                have hgt_j : q.corner 0 < ent[j].1 := by
                  by_contra hle_j
                  have hmem_f : ent[j] ∈ rt.leaves.filter fun u ↦ decide (u.1 ≤ q.corner 0) :=
                    List.mem_filter.mpr ⟨hj_in_rt, decide_eq_true (le_of_not_gt hle_j)⟩
                  have hpw_f : (rt.leaves.filter fun u ↦ decide (u.1 ≤ q.corner 0)).Pairwise
                      (fun a b ↦ a.1 < b.1) := by
                    rw [hrt_lv, ← hEnt_eq]; exact hent_pw.filter _
                  have h1 : ent[j].1 ≤ leaf.1 :=
                    pairwise_le_of_getLast _ leaf hpw_f hlast _ hmem_f
                  have h2 : leaf.1 < ent[j].1 := by
                    rw [← hi_eq]
                    exact List.pairwise_iff_getElem.mp hent_pw i j hi_lt hj_lt hij
                  exact not_lt_of_ge h1 h2
                exact lt_of_lt_of_le (hj_key ▸ hgt_j) hp_ge
              · push Not at hex
                exact lt_of_lt_of_le (hj_key ▸ hex ent[j] hj_in_rt) hp_ge
            have hdrop_zero : ∀ p ∈ flattenStrips (ss.drop (i + 1)), ¬ q.contains p.coord := by
              intro p hp hq
              simp only [flattenStrips_eq_flattenRuns, flattenStripsRuns_eq_flatten,
          flattenRuns_eq_flatten, List.mem_flatten,
                List.mem_map] at hp
              rcases hp with ⟨_, ⟨r, ⟨_, ⟨st_j, hst_j_drop, rfl⟩, hr_st⟩, rfl⟩, hp_r⟩
              obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hst_j_drop
              have hk_ss : ss[i + 1 + k]? = some st_j := by
                rw [List.getElem_drop] at hk_eq
                have hlt' : i + 1 + k < ss.length := by
                  simp only [List.length_drop] at hk_lt; omega
                rw [List.getElem?_eq_getElem hlt', hk_eq]
              have hp_in_st : p ∈ flattenRuns st_j.runs := by
                simp only [flattenRuns_eq_flatten, List.mem_flatten, List.mem_map]
                exact ⟨r.items, ⟨r, hr_st, rfl⟩, hp_r⟩
              exact not_lt_of_ge (hq 0) (hright_zero (i + 1 + k) (by omega) st_j hk_ss p hp_in_st)
            have hleft_le : ∀ p ∈ p_i.2, p.coord 0 ≤ q.corner 0 := by
              intro p hp
              rw [hpi_pref_eq] at hp
              by_cases hi0 : i = 0
              · subst hi0; simp at hp
              · have hex : ∃ u ∈ rt.leaves, u.1 ≤ q.corner 0 := by
                  by_contra hno; push Not at hno
                  have hhd := (RouterTree.route_lt_all (q.corner 0) rt hrt_val hno).1
                  rw [hrt_lv, ← hEnt_eq] at hhd
                  have h0_lt : 0 < ent.length := by omega
                  have h0_eq : ent[0] = leaf := by
                    rw [hEnt_eq] at hhd
                    simp only [List.head?_cons, Option.some.injEq] at hhd
                    simp [hEnt_eq, hhd]; rfl
                  have hlt0 : ent[0].1 < ent[i].1 :=
                    List.pairwise_iff_getElem.mp hent_pw 0 i h0_lt hi_lt (by omega)
                  rw [h0_eq, hi_eq] at hlt0; exact lt_irrefl _ hlt0
                have hleaf_le : leaf.1 ≤ q.corner 0 :=
                  (RouterTree.route_spec (q.corner 0) rt hrt_val hex).2.2.1
                simp only [flattenStrips_eq_flattenRuns, flattenStripsRuns_eq_flatten,
          flattenRuns_eq_flatten, List.mem_flatten,
                  List.mem_map] at hp
                rcases hp with ⟨_, ⟨r, ⟨_, ⟨st_h, hst_h_take, rfl⟩, hr_st⟩, rfl⟩, hp_r⟩
                obtain ⟨h, hh_lt, hh_eq⟩ := List.mem_iff_getElem.mp hst_h_take
                have hlt_take : h < i := by simp only [List.length_take] at hh_lt; omega
                have hh_ss_lt : h < ss.length := by omega
                have hh_eq' : ss[h] = st_h := by simpa [List.getElem_take] using hh_eq
                have hst_h_mem : st_h ∈ ss := hh_eq' ▸ List.getElem_mem hh_ss_lt
                have hv_h := hpart_val st_h hst_h_mem
                have hp_le_max : p.coord 0 ≤ st_h.maxKey := by
                  have hreq := (hall r (hmem_st_run st_h hst_h_mem r hr_st)).2 p hp_r
                  rw [hreq]; exact (hv_h.2.2.2.1 r hr_st).2
                have hmax_lt_min : st_h.maxKey < p_i.1.minKey := by
                  have hi_eq_ss : ss[i] = p_i.1 := by
                    simpa [List.getElem?_eq_getElem hi_ss_lt] using hi_ss
                  rw [← hh_eq', ← hi_eq_ss]
                  exact List.pairwise_iff_getElem.mp hpart_pw h i hh_ss_lt hi_ss_lt hlt_take
                exact le_trans (le_of_lt (lt_of_le_of_lt hp_le_max hmax_lt_min))
                  (hk_eq ▸ hleaf_le)
            have hK_pref : outputComplexity (p_i.2.map ColoredPoint.dropHead)
                q.dropHead.contains ≤ K := by
              have hcw_p : ∀ c,
                  colorWeight (p_i.2.map ColoredPoint.dropHead) q.dropHead.contains c =
                  colorWeight p_i.2 q.contains c :=
                fun c ↦ colorWeight_map_dropHead p_i.2 q hleft_le c
              rw [outputComplexity_congr_colorWeight hcw_p]
              apply hK p_i.2; intro p hp
              rw [← hflat_ss, flattenStrips_split_at hi_ss, ← hpi_pref_eq]
              exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hp)))
            have hsplit_cw : ∀ c, colorWeight (flattenRuns runs) q.contains c =
                colorWeight (p_i.2.map ColoredPoint.dropHead) q.dropHead.contains c +
                colorWeight (flattenRuns p_i.1.runs) q.contains c := by
              intro c
              rw [colorWeight_map_dropHead p_i.2 q hleft_le c, ← hflat_ss,
                flattenStrips_split_at hi_ss, ← hpi_pref_eq,
                colorWeight_append, colorWeight_append,
                colorWeight_eq_zero_of_forall_not hdrop_zero c, add_zero]
            refine ⟨?_, ?_, ?_⟩
            · rw [hval_eq, hq_strip]; exact hv_rec
            · intro c
              rw [hval_eq, hq_strip, htot_rec c, htot_a1 c, hcorr1.sum_filter_eq c,
                hsplit_cw c, add_assoc]
            · have hht_le : rt.height ≤ Nat.clog 2 s + 1 := by
                have h2s_le : (e :: es).length ≤ 2 * s := by omega
                have h1 : Nat.clog 2 (e :: es).length ≤ Nat.clog 2 (2 * s) :=
                  Nat.clog_mono_right 2 h2s_le
                have h2 : Nat.clog 2 (2 * s) ≤ Nat.clog 2 s + 1 := by
                  have hp : s ≤ 2 ^ Nat.clog 2 s := Nat.le_pow_clog (by decide) s
                  have hp2 : 2 * s ≤ 2 ^ (Nat.clog 2 s + 1) := by rw [pow_succ']; omega
                  exact (Nat.clog_le_iff_le_pow (by decide)).mpr hp2
                omega
              dsimp only
              rw [hq_strip] at hst_rt
              change (queryHighDimNode subQuery (HighDimNode.ofRouter rt) q acc).steps ≤
                rt.height +
                  ((subQuery prefDS q.dropHead).steps + (acc.addList r1Val).steps +
                    (queryHighDimNode subQuery child q (acc.addList r1Val).val).steps + 1) at hst_rt
              rw [hst_a1, hcorr1.length_eq] at hst_rt
              have hmul : Q1 * outputComplexity (p_i.2.map ColoredPoint.dropHead)
                  q.dropHead.contains ≤ Q1 * K := Nat.mul_le_mul_left Q1 hK_pref
              have hE1 : (depth + 1 + 1) * (Q0 + (Q1 + 1) * K + 2) =
                  (depth + 1) * (Q0 + (Q1 + 1) * K + 2) + (Q0 + Q1 * K + K + 2) := by ring
              have hE2 : (depth + 1) * (Nat.clog 2 s + 1) =
                  depth * (Nat.clog 2 s + 1) + (Nat.clog 2 s + 1) := by ring
              omega

/-- Top-level lifting theorem for `HighDimNode.buildTimed` / `HighDimNode.query`. -/
public theorem HighDimNode.buildTimed_spec {d φ : ℕ} {α W Sub : Type*} [LinearOrder α]
    [AddCommMonoid W] [DecidableEq W]
    (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    (subSize : Sub → ℕ)
    (subBuild : PointSet d φ α W → Timed Sub)
    (subQuery : Sub → DominanceQuery d α → Timed (List (Fin φ × W)))
    (s : ℕ) (hs : 2 ≤ s) (Nmax G L A B Q0 Q1 : ℕ)
    (hG : 1 ≤ G) (hG_clog : Nat.clog 2 (max 1 Nmax) ≤ G)
    (hL : Nat.clog s (max 1 Nmax) + 1 ≤ L)
    (hA : 1 ≤ A) (hB : 10 * G ≤ B)
    (hsub : ∀ P : PointSet d φ α W, P.length ≤ Nmax →
      let r := subBuild P
      subSize r.val ≤ A * max 1 P.length ∧
      r.steps ≤ B * max 1 P.length ∧
      ∀ q : DominanceQuery d α,
        let res := subQuery r.val q
        CorrectReport P q.contains res.val ∧
        res.steps ≤ Q0 + Q1 * outputComplexity P q.contains)
    (P : PointSet (d + 1) φ α W) (hP : P.length ≤ Nmax) :
    let r := HighDimNode.buildTimed subBuild s P
    let ds := r.val
    ds.size subSize ≤ 6 * (s * L) * A * max 1 P.length ∧
      r.steps ≤ 6 * (s * L) * B * max 1 P.length ∧
      ∀ q : DominanceQuery (d + 1) α,
        let res := ds.query subQuery q
        let k := outputComplexity P q.contains
        CorrectReport P q.contains res.val ∧
        res.steps ≤
          (L * (Q0 + Nat.clog 2 s + 3) + 1) + (L * (Q1 + 1) + 1) * k := by
  dsimp only [HighDimNode.buildTimed]
  set n := P.length
  set depth := Nat.clog s (max 1 n)
  have hdepth_le : depth + 1 ≤ L :=
    le_trans (Nat.add_le_add_right (Nat.clog_mono_right s (by omega)) 1) hL
  obtain ⟨hsort_perm, hsort_pw, hsort_st⟩ :=
    mergeSortTimed_spec (fun p : ColoredPoint (d + 1) φ α W ↦ p.coord 0) P
  set sorted := (mergeSortTimed (fun p : ColoredPoint (d + 1) φ α W ↦ p.coord 0) P).val
  obtain ⟨hgrp_flat, hgrp_pw, hgrp_all, _, hgrp_st⟩ :=
    groupByKey_spec (fun p : ColoredPoint (d + 1) φ α W ↦ p.coord 0) sorted hsort_pw
  set runs := (groupByKey (fun p : ColoredPoint (d + 1) φ α W ↦ p.coord 0) sorted).val
  have hlen_sorted : sorted.length = n := hsort_perm.length_eq
  have hlen_runs : (flattenRuns runs).length = n := by rw [hgrp_flat, hlen_sorted]
  have hpow : 1 < runs.length → (flattenRuns runs).length ≤ s ^ depth := fun _ ↦ by
    rw [hlen_runs]
    exact le_trans (le_max_right 1 n) (Nat.le_pow_clog (by omega : 1 < s) (max 1 n))
  obtain ⟨hnd_nil, hnd_ne, hnd_q⟩ :=
    buildHighDimNodeTimed_spec hzero subSize subBuild subQuery s hs Nmax G A B Q0 Q1
      hG hG_clog hA hB hsub depth runs hgrp_pw hgrp_all (by omega) hpow
  set nd := (buildHighDimNodeTimed subBuild s depth runs).val
  have hL1 : 1 ≤ L := by omega
  have hsL_ge2 : 2 ≤ s * L := by
    calc 2 = 2 * 1 := by ring
      _ ≤ s * L := Nat.mul_le_mul hs hL1
  have hB1 : 1 ≤ B := by omega
  have hsz_st :
      nd.size subSize ≤ 5 * (s * L) * A * max 1 n ∧
      (buildHighDimNodeTimed subBuild s depth runs).steps ≤ 5 * (s * L) * B * max 1 n := by
    by_cases hne : runs = []
    · obtain ⟨h1, h2⟩ := hnd_nil hne
      have hnd_e : nd = .empty := h1
      rw [hnd_e, HighDimNode.size]
      have hA_le : 1 ≤ 5 * (s * L) * A * max 1 n := by
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 hsL_ge2) hA)
          (le_max_left 1 n)
        omega
      have hB_le : 1 ≤ 5 * (s * L) * B * max 1 n := by
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 hsL_ge2) hB1)
          (le_max_left 1 n)
        omega
      exact ⟨hA_le, by omega⟩
    · obtain ⟨h1, h2⟩ := hnd_ne hne
      rw [hlen_runs] at h1 h2
      have hA_m : (depth + 1) * (5 * s * A * n) ≤ 5 * (s * L) * A * max 1 n := by
        calc (depth + 1) * (5 * s * A * n) = (5 * s * A) * ((depth + 1) * n) := by ring
          _ ≤ (5 * s * A) * (L * max 1 n) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hdepth_le (le_max_right 1 n))
          _ = 5 * (s * L) * A * max 1 n := by ring
      have hB_m : (depth + 1) * (5 * s * B * n) ≤ 5 * (s * L) * B * max 1 n := by
        calc (depth + 1) * (5 * s * B * n) = (5 * s * B) * ((depth + 1) * n) := by ring
          _ ≤ (5 * s * B) * (L * max 1 n) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hdepth_le (le_max_right 1 n))
          _ = 5 * (s * L) * B * max 1 n := by ring
      exact ⟨le_trans h1 hA_m, le_trans h2 hB_m⟩
  refine ⟨?_, ?_, ?_⟩
  · have : 5 * (s * L) * A * max 1 n ≤ 6 * (s * L) * A * max 1 n := by
      have : 5 ≤ 6 := by decide
      calc 5 * (s * L) * A * max 1 n = 5 * ((s * L) * A * max 1 n) := by ring
        _ ≤ 6 * ((s * L) * A * max 1 n) := Nat.mul_le_mul_right _ this
        _ = 6 * (s * L) * A * max 1 n := by ring
    exact le_trans hsz_st.1 this
  · have hcl_n : Nat.clog 2 n ≤ G :=
      le_trans (Nat.clog_mono_right 2 (by omega)) hG_clog
    have hsort_st' : (mergeSortTimed (fun p : ColoredPoint (d + 1) φ α W ↦ p.coord 0) P).steps ≤
        2 * n * Nat.clog 2 n + max 1 n := hsort_st
    rw [hlen_sorted] at hgrp_st
    have htop : (mergeSortTimed (fun p : ColoredPoint (d + 1) φ α W ↦ p.coord 0) P).steps +
        (groupByKey (fun p : ColoredPoint (d + 1) φ α W ↦ p.coord 0) sorted).steps ≤
        (s * L) * B * max 1 n := by
      have h1 : 2 * n * Nat.clog 2 n ≤ 2 * max 1 n * G :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (le_max_right 1 n)) hcl_n
      have h2 : 6 * n + 6 ≤ 12 * max 1 n * G := by
        have hm1 : 1 ≤ max 1 n := le_max_left 1 n
        have hmn : n ≤ max 1 n := le_max_right 1 n
        have hmG : max 1 n ≤ max 1 n * G := Nat.le_mul_of_pos_right _ hG
        have h12 : 12 * max 1 n * G = 12 * (max 1 n * G) := by ring
        omega
      have h3 : 14 * (max 1 n * G) ≤ (s * L) * B * max 1 n := by
        calc 14 * (max 1 n * G) ≤ 20 * G * max 1 n := by
              have : 14 * (max 1 n * G) = 14 * G * max 1 n := by ring
              have : 14 * G ≤ 20 * G := by omega
              calc 14 * (max 1 n * G) = (14 * G) * max 1 n := by ring
                _ ≤ (20 * G) * max 1 n := Nat.mul_le_mul_right _ this
          _ = 2 * (10 * G) * max 1 n := by ring
          _ ≤ (s * L) * B * max 1 n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hsL_ge2 hB)
      have hE : 2 * max 1 n * G + 12 * max 1 n * G = 14 * (max 1 n * G) := by ring
      omega
    have hE56 : 5 * (s * L) * B * max 1 n + (s * L) * B * max 1 n =
        6 * (s * L) * B * max 1 n := by ring
    omega
  · intro q
    simp only [HighDimNode.query]
    have hK_bound : ∀ S : PointSet (d + 1) φ α W, (∀ p ∈ S, p ∈ flattenRuns runs) →
        outputComplexity S q.contains ≤ outputComplexity P q.contains := by
      intro S hS
      apply outputComplexity_le_of_subset hzero
      intro p hp hq
      exact ⟨hsort_perm.subset (hgrp_flat ▸ hS p hp), hq⟩
    obtain ⟨hv_w, htot_w, hst_w⟩ :=
      hnd_q q (ColorAcc.empty φ W) (outputComplexity P q.contains)
        (ColorAcc.valid_empty φ W) hK_bound
    have htot_P : ∀ c,
        (queryHighDimNode subQuery nd q (ColorAcc.empty φ W)).val.totals c =
          colorWeight P q.contains c := by
      intro c
      rw [htot_w c]
      simp only [ColorAcc.totals_empty, zero_add, hgrp_flat]
      exact colorWeight_perm hsort_perm q.contains c
    obtain ⟨hcorr, hrep_st⟩ := ColorAcc.report_correct hv_w htot_P
    refine ⟨hcorr, ?_⟩
    set k := outputComplexity P q.contains
    have h1 : (depth + 1) * (Q0 + (Q1 + 1) * k + 2) ≤ L * (Q0 + (Q1 + 1) * k + 2) :=
      Nat.mul_le_mul_right _ hdepth_le
    have h2 : depth * (Nat.clog 2 s + 1) ≤ L * (Nat.clog 2 s + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hE : L * (Q0 + (Q1 + 1) * k + 2) + L * (Nat.clog 2 s + 1) + (k + 1) =
        (L * (Q0 + Nat.clog 2 s + 3) + 1) + (L * (Q1 + 1) + 1) * k := by ring
    omega

/-! ### Recursive `d`-dimensional dominance structure (`d = m + 2 ≥ 2`) -/

/-- The `d`-dimensional dominance color frequency reporting data structure for `d = m + 2 ≥ 2`. -/
@[expose] public def DominanceDS : ℕ → ℕ → Type* → Type* → Type _
  | 0, φ, α, W => TwoDimDominanceDS φ α W
  | m + 1, φ, α, W => HighDimNode (DominanceDS m φ α W) α

/-- Structural size of `DominanceDS m`. -/
@[expose] public def DominanceDS.size :
    {m φ : ℕ} → {α W : Type*} → DominanceDS m φ α W → ℕ
  | 0, _, _, _, ds => TwoDimDominanceDS.size ds
  | m + 1, _, _, _, nd => HighDimNode.size (@DominanceDS.size m _ _ _) nd

/-- Build the `(m + 2)`-dimensional dominance data structure with branching parameter `s`. -/
public def DominanceDS.buildTimed :
    (m : ℕ) → {φ : ℕ} → {α W : Type*} → [LinearOrder α] → [AddCommMonoid W] → [DecidableEq W] →
      (s : ℕ) → PointSet (m + 2) φ α W → Timed (DominanceDS m φ α W)
  | 0, _, _, _, _, _, _, s, P => TwoDimDominanceDS.buildTimed s P
  | m + 1, _, _, _, _, _, _, s, P =>
    HighDimNode.buildTimed (DominanceDS.buildTimed m s) s P

/-- Query the `(m + 2)`-dimensional dominance data structure. -/
public def DominanceDS.query :
    {m φ : ℕ} → {α W : Type*} → [LinearOrder α] → [AddCommMonoid W] → [DecidableEq W] →
      DominanceDS m φ α W → DominanceQuery (m + 2) α → Timed (List (Fin φ × W))
  | 0, _, _, _, _, _, _, ds, q => TwoDimDominanceDS.query ds q
  | m + 1, _, _, _, _, _, _, nd, q =>
    HighDimNode.query (@DominanceDS.query m _ _ _ _ _ _) nd q

/-- Discrete additive query-time bound `Q0 m s Nmax` (independent of `k`) for `DominanceDS m`. -/
@[expose] public def domQ0 (s Nmax : ℕ) : ℕ → ℕ
  | 0 =>
    let L := Nat.clog s (max 1 Nmax) + 1
    Nat.clog 2 (4 * L * s * Nmax + 1) + 5 * L + Nat.clog s (max 1 Nmax) * (2 * (Nat.clog 2 s + 1)) +
      2
  | m + 1 =>
    let L := Nat.clog s (max 1 Nmax) + 1
    L * (domQ0 s Nmax m + Nat.clog 2 s + 3) + 1

/-- Discrete per-output-color query-time slope `Q1 m s Nmax` for `DominanceDS m`. -/
@[expose] public def domQ1 (s Nmax : ℕ) : ℕ → ℕ
  | 0 => 2 * (Nat.clog s (max 1 Nmax) + 1) + 1
  | m + 1 =>
    let L := Nat.clog s (max 1 Nmax) + 1
    L * (domQ1 s Nmax m + 1) + 1

/-- Formula for `domQ0 s Nmax 1` (3D additive query bound). -/
public theorem domQ0_one (s Nmax : ℕ) :
    domQ0 s Nmax 1 = (Nat.clog s (max 1 Nmax) + 1) * (Nat.clog 2 (4 * (Nat.clog s (max 1 Nmax) + 1)
      * s * Nmax + 1) + 5 * (Nat.clog s (max 1 Nmax) + 1) +
      Nat.clog s (max 1 Nmax) * (2 * (Nat.clog 2 s + 1)) + 2 + Nat.clog 2 s + 3) + 1 := rfl

/-- Formula for `domQ1 s Nmax 1` (3D per-color query slope). -/
public theorem domQ1_one (s Nmax : ℕ) :
    domQ1 s Nmax 1 = (Nat.clog s (max 1 Nmax) + 1) *
      (2 * (Nat.clog s (max 1 Nmax) + 1) + 2) + 1 := rfl

/-- Master discrete-parameter specification of `DominanceDS.buildTimed m s P` for all `m : ℕ`
(`d = m + 2`), all `2 ≤ s`, and any `P.length ≤ Nmax`. -/
public theorem DominanceDS.buildTimed_spec (m : ℕ) {φ : ℕ} {α W : Type*} [LinearOrder α]
    [AddCommMonoid W] [DecidableEq W]
    (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    (s : ℕ) (hs : 2 ≤ s) (Nmax : ℕ) :
    let L := Nat.clog s (max 1 Nmax) + 1
    let G := max 1 (Nat.clog 2 (max 1 Nmax))
    ∀ P : PointSet (m + 2) φ α W, P.length ≤ Nmax →
      let r := DominanceDS.buildTimed m s P
      let ds := r.val
      ds.size ≤ 36 * 6 ^ m * (s * L) ^ (m + 1) * max 1 P.length ∧
      r.steps ≤ 610 * 6 ^ m * (s * L) ^ (m + 1) * G * max 1 P.length ∧
      ∀ q : DominanceQuery (m + 2) α,
        let res := ds.query q
        CorrectReport P q.contains res.val ∧
        res.steps ≤ domQ0 s Nmax m + domQ1 s Nmax m * outputComplexity P q.contains := by
  induction m with
  | zero =>
    dsimp only
    intro P hP
    dsimp only [DominanceDS.buildTimed, DominanceDS.size, DominanceDS.query, domQ0, domQ1]
    set L := Nat.clog s (max 1 Nmax) + 1
    set G := max 1 (Nat.clog 2 (max 1 Nmax))
    obtain ⟨hsz, hst, hq⟩ := TwoDimDominanceDS.buildTimed_spec hzero s hs P
    have hdepth_le : Nat.clog s (max 1 P.length) + 1 ≤ L :=
      Nat.add_le_add_right (Nat.clog_mono_right s (by omega)) 1
    have hG_le : max 1 (Nat.clog 2 (max 1 P.length)) ≤ G :=
      max_le_max_left 1 (Nat.clog_mono_right 2 (by omega))
    have hsL_ge2 : 2 ≤ s * L := by
      have : 1 ≤ L := by omega
      nlinarith
    have hG_ge1 : 1 ≤ G := le_max_left _ _
    refine ⟨?_, ?_, ?_⟩
    · have h1 : 34 * (Nat.clog s (max 1 P.length) + 1) * s * P.length ≤
          34 * (s * L) * max 1 P.length := by
        have := Nat.mul_le_mul_left (34 * s)
          (Nat.mul_le_mul hdepth_le (le_max_right 1 P.length))
        linarith
      have h2 : 2 ≤ 2 * (s * L) * max 1 P.length := by
        have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hsL_ge2) (le_max_left 1 P.length); omega
      have hE : 36 * 6 ^ 0 * (s * L) ^ (0 + 1) * max 1 P.length =
          34 * (s * L) * max 1 P.length + 2 * (s * L) * max 1 P.length := by ring
      omega
    · have h1 : 600 * (Nat.clog s (max 1 P.length) + 1) * s * P.length *
          max 1 (Nat.clog 2 (max 1 P.length)) ≤ 600 * (s * L) * G * max 1 P.length := by
        have := Nat.mul_le_mul_left (600 * s) (Nat.mul_le_mul
          (Nat.mul_le_mul hdepth_le (le_max_right 1 P.length)) hG_le)
        linarith
      have h2 : 10 ≤ 10 * (s * L) * G * max 1 P.length := by
        have := Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul_left 10 hsL_ge2) hG_ge1) (le_max_left 1 P.length)
        omega
      have hE : 610 * 6 ^ 0 * (s * L) ^ (0 + 1) * G * max 1 P.length =
          600 * (s * L) * G * max 1 P.length + 10 * (s * L) * G * max 1 P.length := by ring
      omega
    · intro q
      obtain ⟨hcorr, hq_st⟩ := hq q
      refine ⟨hcorr, ?_⟩
      set k := outputComplexity P q.contains
      have hcl_loc : Nat.clog 2 (4 * (Nat.clog s (max 1 P.length) + 1) * s * P.length + 1) ≤
          Nat.clog 2 (4 * L * s * Nmax + 1) := by
        apply Nat.clog_mono_right 2
        have := Nat.mul_le_mul_right s hdepth_le
        have := Nat.mul_le_mul (Nat.mul_le_mul_left 4 this) hP
        have hE1 : 4 * (Nat.clog s (max 1 P.length) + 1) * s * P.length =
            4 * ((Nat.clog s (max 1 P.length) + 1) * s) * P.length := by ring
        have hE2 : 4 * L * s * Nmax = 4 * (L * s) * Nmax := by ring
        omega
      have hd_le_N : Nat.clog s (max 1 P.length) ≤ Nat.clog s (max 1 Nmax) :=
        Nat.clog_mono_right s (by omega)
      have hterm1 : (Nat.clog s (max 1 P.length) + 1) * (2 * k + 5) ≤ L * (2 * k + 5) :=
        Nat.mul_le_mul_right _ hdepth_le
      have hterm2 : Nat.clog s (max 1 P.length) * (2 * (Nat.clog 2 s + 1)) ≤
          Nat.clog s (max 1 Nmax) * (2 * (Nat.clog 2 s + 1)) :=
        Nat.mul_le_mul_right _ hd_le_N
      have hE : L * (2 * k + 5) + k = 5 * L + (2 * L + 1) * k := by ring
      omega
  | succ m ih =>
    dsimp only at ih ⊢
    intro P hP
    dsimp only [DominanceDS.buildTimed, DominanceDS.size, DominanceDS.query, domQ0, domQ1]
    set L := Nat.clog s (max 1 Nmax) + 1
    set G := max 1 (Nat.clog 2 (max 1 Nmax))
    have hA : 1 ≤ 36 * 6 ^ m * (s * L) ^ (m + 1) := by
      have : 1 ≤ s * L := by
        have : 1 ≤ L := by omega
        exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hB : 10 * G ≤ 610 * 6 ^ m * (s * L) ^ (m + 1) * G := by
      have h1 : 1 ≤ 6 ^ m * (s * L) ^ (m + 1) := by
        have : 1 ≤ L := by omega
        exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      have h2 : 10 ≤ 610 * (6 ^ m * (s * L) ^ (m + 1)) := by
        have := Nat.mul_le_mul_left 610 h1; omega
      calc 10 * G ≤ (610 * (6 ^ m * (s * L) ^ (m + 1))) * G := Nat.mul_le_mul_right G h2
        _ = 610 * 6 ^ m * (s * L) ^ (m + 1) * G := by ring
    obtain ⟨hsz, hst, hq⟩ :=
      HighDimNode.buildTimed_spec hzero DominanceDS.size (DominanceDS.buildTimed m s)
        DominanceDS.query s hs Nmax G L
        (36 * 6 ^ m * (s * L) ^ (m + 1)) (610 * 6 ^ m * (s * L) ^ (m + 1) * G)
        (domQ0 s Nmax m) (domQ1 s Nmax m)
        (le_max_left _ _) (le_max_right _ _) le_rfl hA hB ih P hP
    refine ⟨?_, ?_, hq⟩
    · have hE : 6 * (s * L) * (36 * 6 ^ m * (s * L) ^ (m + 1)) * max 1 P.length =
          36 * 6 ^ (m + 1) * (s * L) ^ (m + 1 + 1) * max 1 P.length := by ring
      omega
    · have hE : 6 * (s * L) * (610 * 6 ^ m * (s * L) ^ (m + 1) * G) * max 1 P.length =
          610 * 6 ^ (m + 1) * (s * L) ^ (m + 1 + 1) * G * max 1 P.length := by ring
      omega

/-! ### Real-valued asymptotic bounds (`thm:tradeoff_dominance_data_structure`) -/

/-- Explicit real-valued query-time constant `domQ0Const m` for dimension `d = m + 2`. -/
@[expose] public def domQ0Const : ℕ → ℝ
  | 0 => 40
  | m + 1 => 3 * domQ0Const m + 25

/-- Explicit real-valued per-color query slope constant `domQ1Const m` for dimension `d = m + 2`. -/
@[expose] public def domQ1Const : ℕ → ℝ
  | 0 => 7
  | m + 1 => 3 * domQ1Const m + 4

/-- `domQ0Const m` is strictly positive for all `m`. -/
public theorem domQ0Const_pos : ∀ m : ℕ, 0 < domQ0Const m
  | 0 => by norm_num [domQ0Const]
  | m + 1 => by have := domQ0Const_pos m; simp only [domQ0Const]; linarith

/-- `domQ1Const m` is strictly positive for all `m`. -/
public theorem domQ1Const_pos : ∀ m : ℕ, 0 < domQ1Const m
  | 0 => by norm_num [domQ1Const]
  | m + 1 => by have := domQ1Const_pos m; simp only [domQ1Const]; linarith

/-- Real-valued upper bounds for `domQ0` and `domQ1` in terms of `logBase 2 n` and
`logBase s n`. -/
public theorem domQ0_domQ1_real_bounds {s n : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) :
    ∀ m : ℕ,
      (domQ0 s n m : ℝ) ≤ domQ0Const m * logBase 2 n * (logBase s n) ^ m ∧
      (domQ1 s n m : ℝ) ≤ domQ1Const m * (logBase s n) ^ (m + 1) := by
  have hn2 : 2 ≤ n := le_trans hs hsn
  have hmax_n : max 1 n = n := max_eq_right (by omega)
  obtain ⟨hlog_s_ge1, hclog_s_le⟩ := nat_clog_le_two_mul_logBase hs hsn
  obtain ⟨hlog_2_ge1, hclog_2_le⟩ := nat_clog_le_two_mul_logBase (le_refl 2) hn2
  have hcast2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  rw [hcast2] at hlog_2_ge1 hclog_2_le
  have hprod_le := clog_mul_clog_le_four_logBase_two hs hsn
  have hclog_s_le_2 : (Nat.clog s n : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
    exact_mod_cast Nat.clog_anti_left (by decide) hs
  have hclog_2s_le : (Nat.clog 2 s : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
    exact_mod_cast Nat.clog_mono_right 2 hsn
  have hL_le : ((Nat.clog s n + 1 : ℕ) : ℝ) ≤ 3 * logBase s n := by push_cast; linarith
  have hlog_s_pow_ge1 : ∀ k : ℕ, (1 : ℝ) ≤ (logBase s n) ^ k := fun k ↦ one_le_pow₀ hlog_s_ge1
  intro m
  induction m with
  | zero =>
    simp only [domQ0, domQ1, domQ0Const, domQ1Const, hmax_n, pow_zero, mul_one, zero_add, pow_one]
    have hlocR : (Nat.clog 2 (4 * (Nat.clog s n + 1) * s * n + 1) : ℝ) ≤
        3 * (Nat.clog 2 n : ℝ) + 5 := by exact_mod_cast clog_totalOrig_le hs hsn
    have hq0_cast :
        ((Nat.clog 2 (4 * (Nat.clog s n + 1) * s * n + 1) + 5 * (Nat.clog s n + 1) +
          Nat.clog s n * (2 * (Nat.clog 2 s + 1)) + 2 : ℕ) : ℝ) =
        (Nat.clog 2 (4 * (Nat.clog s n + 1) * s * n + 1) : ℝ) + 5 * ((Nat.clog s n : ℝ) + 1) +
          2 * ((Nat.clog s n * Nat.clog 2 s : ℕ) : ℝ) + 2 * (Nat.clog s n : ℝ) + 2 := by
      push_cast; ring
    have hq1_cast : ((2 * (Nat.clog s n + 1) + 1 : ℕ) : ℝ) = 2 * (Nat.clog s n : ℝ) + 3 := by
      push_cast; ring
    rw [hq0_cast, hq1_cast]; exact ⟨by linarith, by linarith⟩
  | succ m ih =>
    obtain ⟨ih0, ih1⟩ := ih
    simp only [domQ0, domQ1, domQ0Const, domQ1Const, hmax_n]
    have hpow_ge1 := hlog_s_pow_ge1 m
    have hpow1_ge1 := hlog_s_pow_ge1 (m + 1)
    refine ⟨?_, ?_⟩
    · have hcast : (((Nat.clog s n + 1) * (domQ0 s n m + Nat.clog 2 s + 3) + 1 : ℕ) : ℝ) =
          ((Nat.clog s n + 1 : ℕ) : ℝ) * ((domQ0 s n m : ℝ) + (Nat.clog 2 s : ℝ) + 3) + 1 := by
        push_cast; ring
      rw [hcast]
      have hinner : (domQ0 s n m : ℝ) + (Nat.clog 2 s : ℝ) + 3 ≤
          (domQ0Const m + 5) * logBase 2 n * (logBase s n) ^ m := by
        have h2 := le_mul_of_one_le_right (show 0 ≤ 5 * logBase 2 n by linarith) hpow_ge1
        linarith
      have hmul := mul_le_mul hL_le hinner (by positivity) (by linarith)
      have h1_le := one_le_mul_of_one_le_of_one_le hlog_2_ge1 hpow1_ge1
      have hE : (3 * logBase s n) * ((domQ0Const m + 5) * logBase 2 n * (logBase s n) ^ m) =
          (3 * domQ0Const m + 15) * logBase 2 n * (logBase s n) ^ (m + 1) := by rw [pow_succ]; ring
      linarith
    · have hcast : (((Nat.clog s n + 1) * (domQ1 s n m + 1) + 1 : ℕ) : ℝ) =
          ((Nat.clog s n + 1 : ℕ) : ℝ) * ((domQ1 s n m : ℝ) + 1) + 1 := by push_cast; ring
      rw [hcast]
      have hinner : (domQ1 s n m : ℝ) + 1 ≤ (domQ1Const m + 1) * (logBase s n) ^ (m + 1) := by
        linarith
      have hmul := mul_le_mul hL_le hinner (by positivity) (by linarith)
      have h1_le := hlog_s_pow_ge1 (m + 2)
      have hE : (3 * logBase s n) * ((domQ1Const m + 1) * (logBase s n) ^ (m + 1)) =
          (3 * domQ1Const m + 3) * (logBase s n) ^ (m + 2) := by rw [pow_succ]; ring
      linarith

/-- **Theorem `thm:tradeoff_dominance_data_structure` (weighted/general-order version)**
(`main.tex:457-507`): For any dimension `d = m + 2 ≥ 2`, any set `P` of `n` colored weighted
points in `α^d` (zero-sum-free `W`), and any parameter `2 ≤ s ≤ n`:
- Space: `O_d(n (s log_s n)^{d - 1})`,
- Preprocessing time: `O_d(n log n (s log_s n)^{d - 1})`,
- Query time: `O_d(log n log_s^{d - 2} n + k log_s^{d - 1} n)`. -/
public theorem thm_tradeoff_dominance_data_structure_weighted
    (m : ℕ) {φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W] [DecidableEq W]
    (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    (P : PointSet (m + 2) φ α W) (s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ P.length) :
    let r := DominanceDS.buildTimed m s P
    let ds := r.val
    (ds.size : ℝ) ≤
        (36 * 18 ^ m * 3 : ℝ) * (P.length : ℝ) * ((s : ℝ) * logBase s P.length) ^ (m + 1) ∧
      (r.steps : ℝ) ≤
        (1220 * 18 ^ m * 3 : ℝ) * (P.length : ℝ) * logBase 2 P.length *
          ((s : ℝ) * logBase s P.length) ^ (m + 1) ∧
      ∀ q : DominanceQuery (m + 2) α,
        let res := ds.query q
        let k := outputComplexity P q.contains
        CorrectReport P q.contains res.val ∧
        (res.steps : ℝ) ≤
          domQ0Const m * logBase 2 P.length * (logBase s P.length) ^ m +
          domQ1Const m * (k : ℝ) * (logBase s P.length) ^ (m + 1) := by
  have hn2 : 2 ≤ P.length := le_trans hs hsn
  have hmax_n : max 1 P.length = P.length := max_eq_right (by omega)
  have hclog2_ge1 : 1 ≤ Nat.clog 2 P.length := by
    have h1 := Nat.clog_mono_right 2 hn2
    have h2 : Nat.clog 2 2 = 1 := by decide
    omega
  have hmax_G : max 1 (Nat.clog 2 P.length) = Nat.clog 2 P.length := max_eq_right hclog2_ge1
  obtain ⟨hsz, hst, hq⟩ := DominanceDS.buildTimed_spec m hzero s hs P.length P le_rfl
  rw [hmax_n] at hsz hst
  rw [hmax_G] at hst
  obtain ⟨hlog_s_ge1, hclog_s_le⟩ := nat_clog_le_two_mul_logBase hs hsn
  obtain ⟨hlog_2_ge1, hclog_2_le⟩ := nat_clog_le_two_mul_logBase (le_refl 2) hn2
  have hcast2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  rw [hcast2] at hlog_2_ge1 hclog_2_le
  have hL_le : ((Nat.clog s P.length + 1 : ℕ) : ℝ) ≤ 3 * logBase s P.length := by
    push_cast; linarith
  have hsL_pow : (((s * (Nat.clog s P.length + 1)) ^ (m + 1) : ℕ) : ℝ) ≤
      (3 : ℝ) ^ (m + 1) * ((s : ℝ) * logBase s P.length) ^ (m + 1) := by
    have h1 : ((s * (Nat.clog s P.length + 1) : ℕ) : ℝ) ≤ 3 * ((s : ℝ) * logBase s P.length) := by
      have hcast : ((s * (Nat.clog s P.length + 1) : ℕ) : ℝ) =
          (s : ℝ) * ((Nat.clog s P.length + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      calc (s : ℝ) * ((Nat.clog s P.length + 1 : ℕ) : ℝ)
          ≤ (s : ℝ) * (3 * logBase s P.length) :=
            mul_le_mul_of_nonneg_left hL_le (Nat.cast_nonneg s)
        _ = 3 * ((s : ℝ) * logBase s P.length) := by ring
    calc (((s * (Nat.clog s P.length + 1)) ^ (m + 1) : ℕ) : ℝ)
        = ((s * (Nat.clog s P.length + 1) : ℕ) : ℝ) ^ (m + 1) := by push_cast; rfl
      _ ≤ (3 * ((s : ℝ) * logBase s P.length)) ^ (m + 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h1 (m + 1)
      _ = (3 : ℝ) ^ (m + 1) * ((s : ℝ) * logBase s P.length) ^ (m + 1) := mul_pow ..
  obtain ⟨hq0_R, hq1_R⟩ := domQ0_domQ1_real_bounds hs hsn m
  have h18 : (18 : ℝ) ^ m = 6 ^ m * 3 ^ m := by
    rw [show (18 : ℝ) = 6 * 3 by norm_num, mul_pow]
  refine ⟨?_, ?_, ?_⟩
  · have hszR : ((DominanceDS.buildTimed m s P).val.size : ℝ) ≤
        (36 * (6 : ℝ) ^ m * (((s * (Nat.clog s P.length + 1)) ^ (m + 1) : ℕ) : ℝ)) *
          (P.length : ℝ) := by
      have hR : ((DominanceDS.buildTimed m s P).val.size : ℝ) ≤
          ((36 * 6 ^ m * (s * (Nat.clog s P.length + 1)) ^ (m + 1) * P.length : ℕ) : ℝ) := by
        exact_mod_cast hsz
      push_cast at hR ⊢; linarith
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsL_pow (by positivity : (0 : ℝ) ≤ 36 * (6 : ℝ) ^ m))
      (Nat.cast_nonneg P.length)
    have hE : 36 * (6 : ℝ) ^ m *
        ((3 : ℝ) ^ (m + 1) * ((s : ℝ) * logBase s P.length) ^ (m + 1)) * (P.length : ℝ) =
        (36 * 18 ^ m * 3 : ℝ) * (P.length : ℝ) * ((s : ℝ) * logBase s P.length) ^ (m + 1) := by
      rw [h18, pow_succ (3 : ℝ) m]; ring
    linarith
  · have hstR : ((DominanceDS.buildTimed m s P).steps : ℝ) ≤
        610 * (6 : ℝ) ^ m *
          ((((s * (Nat.clog s P.length + 1)) ^ (m + 1) : ℕ) : ℝ) * (Nat.clog 2 P.length : ℝ)) *
          (P.length : ℝ) := by
      have hR : ((DominanceDS.buildTimed m s P).steps : ℝ) ≤
          ((610 * 6 ^ m * (s * (Nat.clog s P.length + 1)) ^ (m + 1) *
            Nat.clog 2 P.length * P.length : ℕ) : ℝ) := by exact_mod_cast hst
      push_cast at hR ⊢; linarith
    have hprod := mul_le_mul hsL_pow hclog_2_le (Nat.cast_nonneg _) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 610 * (6 : ℝ) ^ m))
      (Nat.cast_nonneg P.length)
    have hE : 610 * (6 : ℝ) ^ m *
        (((3 : ℝ) ^ (m + 1) * ((s : ℝ) * logBase s P.length) ^ (m + 1)) *
          (2 * logBase 2 P.length)) * (P.length : ℝ) =
        (1220 * 18 ^ m * 3 : ℝ) * (P.length : ℝ) * logBase 2 P.length *
          ((s : ℝ) * logBase s P.length) ^ (m + 1) := by
      rw [h18, pow_succ (3 : ℝ) m]; ring
    linarith
  · intro q
    obtain ⟨hcorr, hq_st⟩ := hq q
    refine ⟨hcorr, ?_⟩
    set k := outputComplexity P q.contains
    have hqR : (((DominanceDS.buildTimed m s P).val.query q).steps : ℝ) ≤
        (domQ0 s P.length m : ℝ) + (domQ1 s P.length m : ℝ) * (k : ℝ) := by
      exact_mod_cast hq_st
    have hk_mul := mul_le_mul_of_nonneg_right hq1_R (Nat.cast_nonneg k)
    linarith

/-- **Theorem `thm:tradeoff_dominance_data_structure`** (`main.tex:457-465`, unweighted `ℝ^d` with
`d = m + 2 ≥ 2`): For any `n` colored points in `ℝ^d` (`d ≥ 2`) and parameter `2 ≤ s ≤ n`, in
`O_d(n log n (s log_s n)^{d - 1})` time we build a data structure of size
`O_d(n (s log_s n)^{d - 1})` answering frequency reporting dominance queries in
`O_d(log n log_s^{d - 2} n + k log_s^{d - 1} n)` time. -/
public theorem thm_tradeoff_dominance_data_structure
    (m : ℕ) {φ : ℕ} (P : PointSet (m + 2) φ ℝ ℕ) (s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ P.length) :
    let r := DominanceDS.buildTimed m s P
    let ds := r.val
    (ds.size : ℝ) ≤
        (36 * 18 ^ m * 3 : ℝ) * (P.length : ℝ) * ((s : ℝ) * logBase s P.length) ^ (m + 1) ∧
      (r.steps : ℝ) ≤
        (1220 * 18 ^ m * 3 : ℝ) * (P.length : ℝ) * logBase 2 P.length *
          ((s : ℝ) * logBase s P.length) ^ (m + 1) ∧
      ∀ q : DominanceQuery (m + 2) ℝ,
        let res := ds.query q
        let k := outputComplexity P q.contains
        CorrectReport P q.contains res.val ∧
        (res.steps : ℝ) ≤
          domQ0Const m * logBase 2 P.length * (logBase s P.length) ^ m +
          domQ1Const m * (k : ℝ) * (logBase s P.length) ^ (m + 1) :=
  thm_tradeoff_dominance_data_structure_weighted m
    (fun _ _ hab ↦ Nat.add_eq_zero_iff.mp hab) P s hs hsn

end Papers.arxiv_2603_11898
