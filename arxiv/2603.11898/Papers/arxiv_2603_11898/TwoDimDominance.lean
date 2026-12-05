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

public import Papers.arxiv_2603_11898.HiveGraph
public import Papers.arxiv_2603_11898.FractionalCascading
public import Papers.arxiv_2603_11898.StripPartition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Dominance Color Frequency Reporting (`lem:2d_dominance`)

Formalizes Lemma 2 (`lem:2d_dominance`, `main.tex:367-451`) of Glazenburg and Staals:
given a set `P` of `n` colored (and optionally weighted) points in `ℝ²` (more generally `α²` for
any `LinearOrder α`) and a branching parameter `2 ≤ s ≤ n`, constructs in `O(n s log n log_s n)`
time a data structure of size `O(n s log_s n)` answering dominance frequency reporting queries in
`O(log n + k log_s n)` time.

The construction pairs a coordinate-grouped `s`-ary strip tree (`StripPartition.lean`, expanded at
each internal node into a binary `RouterTree` so every node has constant degree), 1D hive-graph
structures (`HiveGraph.lean`) on each prefix set `L_i'`, full Chazelle–Guibas fractional cascading
(`FractionalCascading.lean`) linking all 1D top catalogs into a single root BST search plus `O(1)`
per-edge bridge traversal, and the `O(1)`-per-color pointer-machine accumulator `ColorAcc`.

## Main definitions

* `TwoDimNode`: binary-expanded `s`-ary strip tree storing 1D prefix and leaf structures.
* `TwoDimDominanceDS`: full 2D dominance data structure pairing `TwoDimNode` and `CascadedTree`.
* `TwoDimDominanceDS.buildTimed`, `TwoDimDominanceDS.query`.

## Main results

* `lemma_2d_dominance_weighted`: weighted/general-order version of Lemma `lem:2d_dominance`.
* `lemma_2d_dominance`: unweighted `ℝ²` statement of Lemma `lem:2d_dominance` (`main.tex:367-373`).
-/

public section

namespace Papers.arxiv_2603_11898

/-! ### Subset monotonicity for zero-sum-free color weights -/

/-- `colorWeight` recurrence on `x :: xs`. -/
private theorem colorWeight_cons_eq {d φ : ℕ} {α W : Type*} [AddCommMonoid W]
    (x : ColoredPoint d φ α W) (xs : PointSet d φ α W)
    (inQ : (Fin d → α) → Prop) [DecidablePred inQ] (c : Fin φ) :
    colorWeight (x :: xs) inQ c =
      (if inQ x.coord ∧ x.color = c then x.weight else 0) + colorWeight xs inQ c := by
  have h : x :: xs = [x] ++ xs := rfl
  rw [h, colorWeight_append, colorWeight_singleton]

/-- If `W` is zero-sum-free and a point `p ∈ P` has color `c`, satisfies `inQ`, and has nonzero
weight, then `colorWeight P inQ c ≠ 0`. -/
public theorem colorWeight_ne_zero_of_mem {d φ : ℕ} {α W : Type*} [AddCommMonoid W]
    (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    {P : PointSet d φ α W} {inQ : (Fin d → α) → Prop} [DecidablePred inQ]
    {c : Fin φ} {p : ColoredPoint d φ α W} (hp : p ∈ P) (hc : p.color = c) (hq : inQ p.coord)
    (hw : p.weight ≠ 0) : colorWeight P inQ c ≠ 0 := by
  induction P with
  | nil => cases hp
  | cons x xs ih =>
    intro h0
    rw [colorWeight_cons_eq] at h0
    obtain ⟨h1, h2⟩ := hzero _ _ h0
    rcases List.mem_cons.mp hp with rfl | htl
    · simp only [hc, hq, and_self, ↓reduceIte] at h1
      exact hw h1
    · exact ih htl h2

/-- If `colorWeight P inQ c ≠ 0`, there is a point `p ∈ P` of color `c` in `inQ` with nonzero
weight. -/
public theorem exists_mem_of_colorWeight_ne_zero {d φ : ℕ} {α W : Type*} [AddCommMonoid W]
    {P : PointSet d φ α W} {inQ : (Fin d → α) → Prop} [DecidablePred inQ] {c : Fin φ}
    (hne : colorWeight P inQ c ≠ 0) :
    ∃ p ∈ P, p.color = c ∧ inQ p.coord ∧ p.weight ≠ 0 := by
  induction P with
  | nil => simp [colorWeight_nil] at hne
  | cons x xs ih =>
    rw [colorWeight_cons_eq] at hne
    by_cases hhead : (if inQ x.coord ∧ x.color = c then x.weight else 0) = 0
    · rw [hhead, zero_add] at hne
      obtain ⟨p, hp, hpc, hpq, hpw⟩ := ih hne
      exact ⟨p, List.mem_cons_of_mem _ hp, hpc, hpq, hpw⟩
    · split_ifs at hhead with hcond
      · exact ⟨x, List.mem_cons_self, hcond.2, hcond.1, hhead⟩
      · exact absurd rfl hhead

/-- For zero-sum-free `W`, if every point of `P₁` satisfying `inQ₁` belongs to `P₂` and satisfies
`inQ₂`, then `outputComplexity P₁ inQ₁ ≤ outputComplexity P₂ inQ₂`. -/
public theorem outputComplexity_le_of_subset {d φ : ℕ} {α W : Type*} [AddCommMonoid W]
    [DecidableEq W] (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    {P₁ P₂ : PointSet d φ α W}
    {inQ₁ inQ₂ : (Fin d → α) → Prop} [DecidablePred inQ₁] [DecidablePred inQ₂]
    (hsub : ∀ p ∈ P₁, inQ₁ p.coord → p ∈ P₂ ∧ inQ₂ p.coord) :
    outputComplexity P₁ inQ₁ ≤ outputComplexity P₂ inQ₂ := by
  apply outputComplexity_le_of_colorWeight_imp
  intro c hc
  obtain ⟨p, hp1, hpc, hpq1, hpw⟩ := exists_mem_of_colorWeight_ne_zero hc
  obtain ⟨hp2, hpq2⟩ := hsub p hp1 hpq1
  exact colorWeight_ne_zero_of_mem hzero hp2 hpc hpq2 hpw

/-- If every point of `P` has `x`-coordinate `≤ q₀`, then 2D dominance weight equals the 1D
dominance weight on the projected `y`-coordinates `P.map ColoredPoint.dropHead`. -/
public theorem colorWeight_map_dropHead_2d {φ : ℕ} {α W : Type*} [LinearOrder α]
    [AddCommMonoid W] (P : PointSet 2 φ α W) (q : DominanceQuery 2 α)
    (hx : ∀ p ∈ P, p.coord 0 ≤ q.corner 0) (c : Fin φ) :
    colorWeight (P.map ColoredPoint.dropHead) (fun y ↦ y 0 ≤ q.corner 1) c =
      colorWeight P q.contains c := by
  induction P with
  | nil => simp [colorWeight_nil]
  | cons p ps ih =>
    have hp0 : p.coord 0 ≤ q.corner 0 := hx p List.mem_cons_self
    have hps := ih fun u hu ↦ hx u (List.mem_cons_of_mem _ hu)
    have hq_iff : q.contains p.coord ↔ p.coord 1 ≤ q.corner 1 := by
      simp only [DominanceQuery.contains_iff, Fin.forall_fin_two]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hp0, h⟩⟩
    rw [List.map_cons, colorWeight_cons_eq, colorWeight_cons_eq, hps]
    congr 1
    by_cases hc : p.color = c
    · by_cases hy : p.coord 1 ≤ q.corner 1
      · have hq : q.contains p.coord := hq_iff.mpr hy
        simp [hc, hy, hq]
      · have hq : ¬ q.contains p.coord := fun h ↦ hy (hq_iff.mp h)
        simp [hc, hy, hq]
    · simp [hc]

/-- If no point of `P` satisfies `inQ`, then `colorWeight P inQ c = 0`. -/
public theorem colorWeight_eq_zero_of_forall_not {d φ : ℕ} {α W : Type*} [AddCommMonoid W]
    {P : PointSet d φ α W} {inQ : (Fin d → α) → Prop} [DecidablePred inQ]
    (hnone : ∀ p ∈ P, ¬ inQ p.coord) (c : Fin φ) :
    colorWeight P inQ c = 0 := by
  induction P with
  | nil => exact colorWeight_nil inQ c
  | cons p ps ih =>
    have h1 := hnone p List.mem_cons_self
    have h2 := ih fun u hu ↦ hnone u (List.mem_cons_of_mem _ hu)
    rw [colorWeight_cons_eq, h2, add_zero]
    simp [h1]

/-- Summing a `CorrectReport` list filtered by color `c` recovers `colorWeight P inQ c`. -/
public theorem CorrectReport.sum_filter_eq {d φ : ℕ} {α W : Type*} [AddCommMonoid W]
    [DecidableEq W] {P : PointSet d φ α W} {inQ : (Fin d → α) → Prop} [DecidablePred inQ]
    {out : List (Fin φ × W)} (h : CorrectReport P inQ out) (c : Fin φ) :
    ((out.filter fun p ↦ decide (p.1 = c)).map Prod.snd).sum = colorWeight P inQ c := by
  by_cases h0 : colorWeight P inQ c = 0
  · rw [h0]
    have hnil : (out.filter fun p ↦ decide (p.1 = c)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      simp only [decide_eq_true_eq]
      intro hpc
      subst hpc
      obtain ⟨heq, hne⟩ := h.sound p.1 p.2 hp
      exact hne (heq.trans h0)
    rw [hnil]; rfl
  · have hmem : (c, colorWeight P inQ c) ∈ out := h.complete c h0
    have huniq : ∀ p ∈ out, p.1 = c → p = (c, colorWeight P inQ c) := by
      intro ⟨c', w'⟩ hp hc'
      subst hc'
      obtain ⟨heq, _⟩ := h.sound c' w' hp
      rw [heq]
    have haux : ∀ (l : List (Fin φ × W)), (l.map Prod.fst).Nodup →
        (c, colorWeight P inQ c) ∈ l →
        (∀ p ∈ l, p.1 = c → p = (c, colorWeight P inQ c)) →
        (l.filter fun p ↦ decide (p.1 = c)) = [(c, colorWeight P inQ c)] := by
      intro l
      induction l with
      | nil => intro _ hm _; cases hm
      | cons a tl iht =>
        intro hnd hm hu
        simp only [List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.mp hm with rfl | htl
        · have hnil : (tl.filter fun p ↦ decide (p.1 = c)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro p hp
            simp only [decide_eq_true_eq]
            intro hpc
            exact hnd.1 (List.mem_map.mpr ⟨p, hp, hpc⟩)
          simp only [List.filter_cons, decide_true, ↓reduceIte, hnil]
        · have hne_a : a.1 ≠ c := by
            intro ha
            have ha_eq := hu a List.mem_cons_self ha
            have : c ∈ tl.map Prod.fst := List.mem_map.mpr ⟨(c, colorWeight P inQ c), htl, rfl⟩
            exact hnd.1 (ha ▸ this)
          simp only [List.filter_cons, decide_eq_false hne_a]
          exact iht hnd.2 htl (fun p hp ↦ hu p (List.mem_cons_of_mem _ hp))
    rw [haux out h.nodup_colors hmem huniq]
    simp

/-! ### `TwoDimNode` and 1-to-1 `CatalogTree` correspondence -/

/-- Binary-expanded `s`-ary strip tree for 2D dominance queries. -/
public inductive TwoDimNode (φ : ℕ) (α W : Type*) where
  /-- Empty tree (no points). -/
  | empty
  /-- Single `x`-coordinate leaf holding all points with `coord 0 = x0` in a 1D structure. -/
  | xLeaf (x0 : α) (dsY : OneDimDominanceDS φ α W)
  /-- Internal binary router node expanding an `s`-ary node to constant degree `2`. -/
  | router (splitX : α) (left right : TwoDimNode φ α W)
  /-- Strip node storing the 1D structure `prefDS` on left-prefix points `L_i'` and the
  recursive 2D structure `child` on points inside strip `S_i`. -/
  | strip (minX : α) (prefDS : OneDimDominanceDS φ α W) (child : TwoDimNode φ α W)

/-- Structural size of a `TwoDimNode` (nodes + embedded 1D structures). -/
@[expose] public def TwoDimNode.size {φ : ℕ} {α W : Type*} : TwoDimNode φ α W → ℕ
  | .empty => 1
  | .xLeaf _ dsY => dsY.size + 1
  | .router _ l r => l.size + r.size + 1
  | .strip _ prefDS child => prefDS.size + child.size + 1

/-- Extract the 1-to-1 binary `CatalogTree` of 1D top catalogs from a `TwoDimNode`. -/
@[expose] public def TwoDimNode.catalogTree {φ : ℕ} {α W : Type*} :
    TwoDimNode φ α W → CatalogTree α (Option ℕ)
  | .empty => .leaf []
  | .xLeaf _ dsY => .leaf dsY.hive.topCatalog
  | .router _ l r => .node [] l.catalogTree r.catalogTree
  | .strip _ prefDS child => .node prefDS.hive.topCatalog child.catalogTree (.leaf [])

/-- Convert a `RouterTree` whose leaves are `TwoDimNode`s into a single `TwoDimNode`. -/
@[expose] public def TwoDimNode.ofRouter {φ : ℕ} {α W : Type*} :
    RouterTree α (TwoDimNode φ α W) → TwoDimNode φ α W
  | .leaf _ nd => nd
  | .branch sp l r => .router sp (ofRouter l) (ofRouter r)

/-- Build the list of `(strip.minKey, TwoDimNode.strip ...)` entries for one level of the strip
tree, given the recursive child builder `buildChild`. -/
public def buildStripEntriesTimed {φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W]
    (buildChild : List (KeyRun α (ColoredPoint 2 φ α W)) → Timed (TwoDimNode φ α W)) :
    List (Strip α (ColoredPoint 2 φ α W) × List (ColoredPoint 2 φ α W)) →
      Timed (List (α × TwoDimNode φ α W))
  | [] => ⟨[], 1⟩
  | (st, prefPts) :: rest =>
    let rPref := OneDimDominanceDS.buildTimed (prefPts.map ColoredPoint.dropHead)
    let rChild := buildChild st.runs
    let rRest := buildStripEntriesTimed buildChild rest
    ⟨(st.minKey, .strip st.minKey rPref.val rChild.val) :: rRest.val,
      rPref.steps + rChild.steps + rRest.steps + prefPts.length + 1⟩

/-- Recursive `s`-ary strip tree construction on `x`-grouped runs with explicit recursion budget
`depth : ℕ` (guaranteeing structural termination and exact height `≤ depth`). -/
public def buildTwoDimNodeTimed {φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] (s : ℕ) :
    ℕ → List (KeyRun α (ColoredPoint 2 φ α W)) → Timed (TwoDimNode φ α W)
  | _, [] => ⟨.empty, 1⟩
  | _, [r] =>
    let rDS := OneDimDominanceDS.buildTimed (r.items.map ColoredPoint.dropHead)
    ⟨.xLeaf r.key rDS.val, rDS.steps + r.items.length + 1⟩
  | 0, _ :: _ :: _ => ⟨.empty, 1⟩
  | d + 1, r₁ :: r₂ :: rest =>
    let runs := r₁ :: r₂ :: rest
    let N := (flattenRuns runs).length
    let cap := (N + s - 1) / s
    let rPart := partitionRuns cap runs
    let rPref := prefixStrips rPart.val
    let rEnt := buildStripEntriesTimed (buildTwoDimNodeTimed s d) rPref.val
    match rEnt.val with
    | [] => ⟨.empty, rPart.steps + rPref.steps + rEnt.steps + 1⟩
    | e :: es =>
      let rRt := RouterTree.ofNonempty (e :: es) (List.cons_ne_nil e es)
      ⟨TwoDimNode.ofRouter rRt.val.1,
        rPart.steps + rPref.steps + rEnt.steps + rRt.steps + N + 1⟩

/-- Full 2D dominance data structure pairing a `TwoDimNode` tree with its `CascadedTree`. -/
public structure TwoDimDominanceDS (φ : ℕ) (α W : Type*) where
  /-- Binary-expanded `s`-ary strip tree on `x`-coordinates. -/
  root : TwoDimNode φ α W
  /-- Chazelle–Guibas fractional-cascading structure linking all 1D top catalogs on `y`. -/
  cascaded : CascadedTree α (Option ℕ)

/-- Total structural size of `TwoDimDominanceDS`. -/
@[expose] public def TwoDimDominanceDS.size {φ : ℕ} {α W : Type*}
    (ds : TwoDimDominanceDS φ α W) : ℕ :=
  ds.root.size + ds.cascaded.size

/-- Build the 2D dominance data structure for `P` with fanout parameter `s`. -/
public def TwoDimDominanceDS.buildTimed {φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] (s : ℕ) (P : PointSet 2 φ α W) : Timed (TwoDimDominanceDS φ α W) :=
  let rSort := mergeSortTimed (fun p : ColoredPoint 2 φ α W ↦ p.coord 0) P
  let rGrp := groupByKey (fun p : ColoredPoint 2 φ α W ↦ p.coord 0) rSort.val
  let depth := Nat.clog s (max 1 P.length)
  let rNode := buildTwoDimNodeTimed s depth rGrp.val
  let rCasc := CascadedTree.buildTimed rNode.val.catalogTree
  ⟨⟨rNode.val, rCasc.val⟩, rSort.steps + rGrp.steps + rNode.steps + rCasc.steps⟩

/-- Lockstep query walk down `TwoDimNode` and `CascadedNode` using `ColorAcc`. -/
public def queryTwoDimNode {φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] :
    TwoDimNode φ α W → CascadedNode α (Option ℕ) → Option ℕ →
      DominanceQuery 2 α → ColorAcc φ W → Timed (ColorAcc φ W)
  | .empty, _, _, _, acc => ⟨acc, 1⟩
  | .xLeaf x0 dsY, cn, pos, q, acc =>
    if x0 ≤ q.corner 0 then
      let entry := (cn.origPredAt pos).bind Prod.snd
      let r1 := dsY.queryFromEntry entry (q.corner 1)
      let rAcc := acc.addList r1.val
      ⟨rAcc.val, r1.steps + rAcc.steps + 2⟩
    else
      ⟨acc, 1⟩
  | .router splitX l r, .node es cnL cnR, pos, q, acc =>
    if splitX ≤ q.corner 0 then
      let rStep := CascadedNode.stepRight es cnR.entries pos (q.corner 1)
      let rRec := queryTwoDimNode r cnR rStep.val q acc
      ⟨rRec.val, rStep.steps + rRec.steps + 1⟩
    else
      let rStep := CascadedNode.stepLeft es cnL.entries pos (q.corner 1)
      let rRec := queryTwoDimNode l cnL rStep.val q acc
      ⟨rRec.val, rStep.steps + rRec.steps + 1⟩
  | .strip _ prefDS child, cn@(.node es cnL _), pos, q, acc =>
    let entry := (cn.origPredAt pos).bind Prod.snd
    let r1 := prefDS.queryFromEntry entry (q.corner 1)
    let rAcc := acc.addList r1.val
    let rStep := CascadedNode.stepLeft es cnL.entries pos (q.corner 1)
    let rRec := queryTwoDimNode child cnL rStep.val q rAcc.val
    ⟨rRec.val, r1.steps + rAcc.steps + rStep.steps + rRec.steps + 2⟩
  | _, _, _, _, acc => ⟨acc, 1⟩

/-- Answer a 2D dominance query on `TwoDimDominanceDS`: one root BST search on `y`, one lockstep
root-to-leaf walk updating `ColorAcc`, and `O(k)` final report extraction. -/
public def TwoDimDominanceDS.query {φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] (ds : TwoDimDominanceDS φ α W) (q : DominanceQuery 2 α) :
    Timed (List (Fin φ × W)) :=
  let rLoc := ds.cascaded.locateRoot (q.corner 1)
  let rWalk := queryTwoDimNode ds.root ds.cascaded.root rLoc.val q (ColorAcc.empty φ W)
  let rRep := rWalk.val.report
  ⟨rRep.val, rLoc.steps + rWalk.steps + rRep.steps⟩

/-! ### Helper lemmas for `TwoDimNode.ofRouter` -/

private theorem ofRouter_metrics {φ : ℕ} {α W : Type*} [LinearOrder α] :
    ∀ (rt : RouterTree α (TwoDimNode φ α W)),
      (TwoDimNode.ofRouter rt).size =
        ((rt.leaves.map fun p ↦ p.2.size).sum) + (rt.numNodes - rt.leaves.length) ∧
      (TwoDimNode.ofRouter rt).catalogTree.totalOrigSize =
        (rt.leaves.map fun p ↦ p.2.catalogTree.totalOrigSize).sum ∧
      (TwoDimNode.ofRouter rt).catalogTree.numNodes =
        ((rt.leaves.map fun p ↦ p.2.catalogTree.numNodes).sum) +
          (rt.numNodes - rt.leaves.length) ∧
      ((∀ p ∈ rt.leaves, p.2.catalogTree.AllSorted) →
        (TwoDimNode.ofRouter rt).catalogTree.AllSorted) ∧
      rt.leaves.length ≤ rt.numNodes := by
  intro rt
  induction rt with
  | leaf k nd =>
    refine ⟨by simp [TwoDimNode.ofRouter], by simp [TwoDimNode.ofRouter],
      by simp [TwoDimNode.ofRouter], fun h ↦ h (k, nd) (by simp), by simp⟩
  | branch sp l r ihl ihr =>
    obtain ⟨hsL, hoL, hnL, haL, hleL⟩ := ihl
    obtain ⟨hsR, hoR, hnR, haR, hleR⟩ := ihr
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [TwoDimNode.ofRouter, TwoDimNode.size, RouterTree.leaves_branch,
        RouterTree.numNodes_branch,
        List.map_append, List.sum_append, List.length_append]
      omega
    · simp only [TwoDimNode.ofRouter, TwoDimNode.catalogTree, CatalogTree.totalOrigSize_node,
        RouterTree.leaves_branch, List.map_append, List.sum_append, List.length_nil, zero_add]
      omega
    · simp only [TwoDimNode.ofRouter, TwoDimNode.catalogTree, CatalogTree.numNodes_node,
        RouterTree.leaves_branch, RouterTree.numNodes_branch, List.map_append, List.sum_append,
        List.length_append]
      omega
    · intro hall
      apply CatalogTree.AllSorted.node List.Pairwise.nil
      · exact haL fun p hp ↦ hall p (by simp [hp])
      · exact haR fun p hp ↦ hall p (by simp [hp])
    · simp only [RouterTree.leaves_branch, RouterTree.numNodes_branch, List.length_append]
      omega

private theorem queryTwoDimNode_ofRouter {φ : ℕ} {α W : Type*} [LinearOrder α]
    [AddCommMonoid W] [DecidableEq W] (q : DominanceQuery 2 α) :
    ∀ (rt : RouterTree α (TwoDimNode φ α W)), rt.Valid →
      ∀ (cn : CascadedNode α (Option ℕ)),
        CascadedNode.Valid (TwoDimNode.ofRouter rt).catalogTree cn →
        ∀ (pos : Option ℕ), IsExactPredPos cn.entries (q.corner 1) pos →
          ∀ (acc : ColorAcc φ W),
            ∃ (cnLeaf : CascadedNode α (Option ℕ)) (posLeaf : Option ℕ),
              let leaf := (rt.route (q.corner 0)).val
              CascadedNode.Valid leaf.2.catalogTree cnLeaf ∧
              IsExactPredPos cnLeaf.entries (q.corner 1) posLeaf ∧
              (queryTwoDimNode (TwoDimNode.ofRouter rt) cn pos q acc).val =
                (queryTwoDimNode leaf.2 cnLeaf posLeaf q acc).val ∧
              (queryTwoDimNode (TwoDimNode.ofRouter rt) cn pos q acc).steps ≤
                2 * rt.height + (queryTwoDimNode leaf.2 cnLeaf posLeaf q acc).steps := by
  intro rt
  induction rt with
  | leaf k nd =>
    intro _ cn hv_cn pos hpos acc
    exact ⟨cn, pos, hv_cn, hpos, rfl,
      by simp [TwoDimNode.ofRouter]⟩
  | branch sp l r ihl ihr =>
    rintro ⟨hvL, hvR, _, _, _⟩ cn hv_cn pos hpos acc
    simp only [TwoDimNode.ofRouter, TwoDimNode.catalogTree] at hv_cn
    obtain ⟨es, cnL, cnR, rfl, hcnL, hcnR, _, hstepL, hstepR⟩ := hv_cn.elim_node
    by_cases hsp : sp ≤ q.corner 0
    · have hrt_eq : (RouterTree.route (q.corner 0) (.branch sp l r)).val =
          (RouterTree.route (q.corner 0) r).val := by
        simp [hsp]
      have hq_eq : queryTwoDimNode (TwoDimNode.ofRouter (.branch sp l r))
          (.node es cnL cnR) pos q acc =
          let rStep := CascadedNode.stepRight es cnR.entries pos (q.corner 1)
          let rRec := queryTwoDimNode (TwoDimNode.ofRouter r) cnR rStep.val q acc
          ⟨rRec.val, rStep.steps + rRec.steps + 1⟩ := by
        simp [TwoDimNode.ofRouter, queryTwoDimNode, hsp]
      obtain ⟨cnLeaf, posLeaf, hvLf, hpLf, hval, hst⟩ :=
        ihr hvR cnR hcnR (CascadedNode.stepRight es cnR.entries pos (q.corner 1)).val
          (hstepR (q.corner 1) pos hpos) acc
      rw [hrt_eq, hq_eq]
      refine ⟨cnLeaf, posLeaf, hvLf, hpLf, hval, ?_⟩
      dsimp only
      rw [CascadedNode.stepRight_steps]
      simp only [RouterTree.height_branch]
      omega
    · have hrt_eq : (RouterTree.route (q.corner 0) (.branch sp l r)).val =
          (RouterTree.route (q.corner 0) l).val := by
        simp [hsp]
      have hq_eq : queryTwoDimNode (TwoDimNode.ofRouter (.branch sp l r))
          (.node es cnL cnR) pos q acc =
          let rStep := CascadedNode.stepLeft es cnL.entries pos (q.corner 1)
          let rRec := queryTwoDimNode (TwoDimNode.ofRouter l) cnL rStep.val q acc
          ⟨rRec.val, rStep.steps + rRec.steps + 1⟩ := by
        simp [TwoDimNode.ofRouter, queryTwoDimNode, hsp]
      obtain ⟨cnLeaf, posLeaf, hvLf, hpLf, hval, hst⟩ :=
        ihl hvL cnL hcnL (CascadedNode.stepLeft es cnL.entries pos (q.corner 1)).val
          (hstepL (q.corner 1) pos hpos) acc
      rw [hrt_eq, hq_eq]
      refine ⟨cnLeaf, posLeaf, hvLf, hpLf, hval, ?_⟩
      dsimp only
      rw [CascadedNode.stepLeft_steps]
      simp only [RouterTree.height_branch]
      omega

/-! ### Exact per-level induction for `buildStripEntriesTimed` and `buildTwoDimNodeTimed` -/

/-- Exact query contract satisfied by a `TwoDimNode` built on `runs` at depth `depth` with fanout
`s`: for every query `q` and valid `ColorAcc`, lockstep traversal adds the exact `colorWeight` of
`flattenRuns runs` inside `q` in at most `(depth + 1) * (2 * K + 5) + depth * (2 * clog 2 (2s))`
steps (where `K` upper-bounds `outputComplexity` on any subset of `flattenRuns runs` inside `q`). -/
private def TwoDimQuerySpec {φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] (s depth : ℕ) (runs : List (KeyRun α (ColoredPoint 2 φ α W)))
    (nd : TwoDimNode φ α W) : Prop :=
  ∀ (q : DominanceQuery 2 α) (cn : CascadedNode α (Option ℕ)) (pos : Option ℕ)
    (acc : ColorAcc φ W) (K : ℕ),
    CascadedNode.Valid nd.catalogTree cn →
    IsExactPredPos cn.entries (q.corner 1) pos →
    acc.Valid →
    (∀ S : PointSet 2 φ α W, (∀ p ∈ S, p ∈ flattenRuns runs) →
      outputComplexity S q.contains ≤ K) →
    let res := queryTwoDimNode nd cn pos q acc
    res.val.Valid ∧
      (∀ c, res.val.totals c = acc.totals c + colorWeight (flattenRuns runs) q.contains c) ∧
      res.steps ≤ (depth + 1) * (2 * K + 5) + depth * (2 * (Nat.clog 2 s + 1))

private theorem buildStripEntriesTimed_spec {φ : ℕ} {α W : Type*} [LinearOrder α]
    [AddCommMonoid W] [DecidableEq W]
    (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    (s depth N G : ℕ) (hG : 1 ≤ G)
    (buildChild : List (KeyRun α (ColoredPoint 2 φ α W)) → Timed (TwoDimNode φ α W))
    (xs : List (Strip α (ColoredPoint 2 φ α W) × List (ColoredPoint 2 φ α W)))
    (hxs_pref : ∀ p ∈ xs, p.2.length ≤ N ∧ Nat.clog 2 (max 1 p.2.length) ≤ G)
    (hxs_child : ∀ p ∈ xs,
      let rC := buildChild p.1.runs
      let nc := (flattenRuns p.1.runs).length
      rC.val.size ≤ (depth + 1) * (18 * s * nc) ∧
      rC.val.catalogTree.totalOrigSize ≤ (depth + 1) * (4 * s * nc) ∧
      rC.val.catalogTree.numNodes ≤ (depth + 1) * (3 * s * nc) ∧
      rC.val.catalogTree.AllSorted ∧
      rC.steps ≤ (depth + 1) * (500 * s * nc * G) ∧
      TwoDimQuerySpec s depth p.1.runs rC.val) :
    let r := buildStripEntriesTimed buildChild xs
    let totChild := (xs.map fun p ↦ (flattenRuns p.1.runs).length).sum
    r.val.length = xs.length ∧
      r.val.map Prod.fst = xs.map (fun p ↦ p.1.minKey) ∧
      (r.val.map fun p ↦ p.2.size).sum ≤
        xs.length * (6 * N + 2) + (depth + 1) * (18 * s * totChild) ∧
      (r.val.map fun p ↦ p.2.catalogTree.totalOrigSize).sum ≤
        xs.length * (2 * N) + (depth + 1) * (4 * s * totChild) ∧
      (r.val.map fun p ↦ p.2.catalogTree.numNodes).sum ≤
        2 * xs.length + (depth + 1) * (3 * s * totChild) ∧
      (∀ p ∈ r.val, p.2.catalogTree.AllSorted) ∧
      r.steps ≤ xs.length * (200 * N * G + 54) + (depth + 1) * (500 * s * totChild * G) + 1 ∧
      ∀ (i : ℕ) (st : Strip α (ColoredPoint 2 φ α W)) (prefPts : List (ColoredPoint 2 φ α W))
        (k : α) (nd : TwoDimNode φ α W),
        xs[i]? = some (st, prefPts) →
        r.val[i]? = some (k, nd) →
        k = st.minKey ∧
        ∃ prefDS child,
          nd = .strip st.minKey prefDS child ∧
          TwoDimQuerySpec s depth st.runs child ∧
          (∀ qy : α,
            let entry := ((prefDS.hive.topCatalog.filter
              fun p ↦ decide (p.1 ≤ qy)).getLast?).bind Prod.snd
            let res := prefDS.queryFromEntry entry qy
            CorrectReport (prefPts.map ColoredPoint.dropHead) (fun y ↦ y 0 ≤ qy) res.val ∧
            res.steps =
              outputComplexity (prefPts.map ColoredPoint.dropHead) (fun y ↦ y 0 ≤ qy) + 1) := by
  induction xs with
  | nil =>
    refine ⟨rfl, rfl, by simp [buildStripEntriesTimed], by simp [buildStripEntriesTimed],
      by simp [buildStripEntriesTimed], fun _ h ↦ by simp [buildStripEntriesTimed] at h,
      by simp [buildStripEntriesTimed], fun _ _ _ _ _ h _ ↦ by simp at h⟩
  | cons hd tl ih =>
    rcases hd with ⟨st, prefPts⟩
    obtain ⟨hpref_le, hpref_clog⟩ := hxs_pref (st, prefPts) List.mem_cons_self
    dsimp only at hpref_le hpref_clog
    obtain ⟨hc_sz, hc_orig, hc_nd, hc_sort, hc_st, hc_q⟩ :=
      hxs_child (st, prefPts) List.mem_cons_self
    obtain ⟨htl_len, htl_fst, htl_sz, htl_orig, htl_nd, htl_sort, htl_st, htl_idx⟩ :=
      ih (fun p hp ↦ hxs_pref p (List.mem_cons_of_mem _ hp))
         (fun p hp ↦ hxs_child p (List.mem_cons_of_mem _ hp))
    obtain ⟨hp_sz, hp_cat_len, hp_cat_pw, hp_st, hp_entry, _⟩ :=
      lemma_1d_dominance_fc_weighted hzero (prefPts.map ColoredPoint.dropHead)
    simp only [List.length_map] at hp_sz hp_cat_len hp_st
    dsimp only at hc_sz hc_orig hc_nd hc_st htl_sz htl_orig htl_nd htl_st
    have hp_st_le : (OneDimDominanceDS.buildTimed (prefPts.map ColoredPoint.dropHead)).steps +
        prefPts.length + 1 ≤ 200 * N * G + 53 := by
      have h1 : 42 * prefPts.length * Nat.clog 2 (max 1 prefPts.length) ≤ 42 * N * G :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 42 hpref_le) hpref_clog
      have h2 : 105 * prefPts.length ≤ 105 * N * G := by
        calc 105 * prefPts.length ≤ 105 * N := Nat.mul_le_mul_left 105 hpref_le
          _ = 105 * N * 1 := (mul_one _).symm
          _ ≤ 105 * N * G := Nat.mul_le_mul_left _ hG
      have h3 : 42 * N * G + 105 * N * G ≤ 200 * N * G := by
        have : 42 * N * G + 105 * N * G = 147 * (N * G) := by ring
        have : 200 * N * G = 200 * (N * G) := by ring
        omega
      omega
    have hp_sz_le : (OneDimDominanceDS.buildTimed (prefPts.map ColoredPoint.dropHead)).val.size ≤
        6 * N + 1 := by omega
    have hp_cat_le :
        ((OneDimDominanceDS.buildTimed
          (prefPts.map ColoredPoint.dropHead)).val.hive.topCatalog).length ≤ 2 * N := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [buildStripEntriesTimed, htl_len]
    · simp [buildStripEntriesTimed, htl_fst]
    · simp only [buildStripEntriesTimed, List.map_cons, List.sum_cons, TwoDimNode.size,
        List.length_cons]
      have hmul1 : (tl.length + 1) * (6 * N + 2) = tl.length * (6 * N + 2) + (6 * N + 2) := by
        ring
      have hmul2 : (depth + 1) * (18 * s * ((flattenRuns st.runs).length +
          (tl.map fun p ↦ (flattenRuns p.1.runs).length).sum)) =
          (depth + 1) * (18 * s * (flattenRuns st.runs).length) +
          (depth + 1) * (18 * s * (tl.map fun p ↦ (flattenRuns p.1.runs).length).sum) := by ring
      omega
    · simp only [buildStripEntriesTimed, List.map_cons, List.sum_cons, TwoDimNode.catalogTree,
        CatalogTree.totalOrigSize_node, CatalogTree.totalOrigSize_leaf, List.length_nil, add_zero,
        List.length_cons]
      have hmul1 : (tl.length + 1) * (2 * N) = tl.length * (2 * N) + 2 * N := by ring
      have hmul2 : (depth + 1) * (4 * s * ((flattenRuns st.runs).length +
          (tl.map fun p ↦ (flattenRuns p.1.runs).length).sum)) =
          (depth + 1) * (4 * s * (flattenRuns st.runs).length) +
          (depth + 1) * (4 * s * (tl.map fun p ↦ (flattenRuns p.1.runs).length).sum) := by ring
      omega
    · simp only [buildStripEntriesTimed, List.map_cons, List.sum_cons, TwoDimNode.catalogTree,
        CatalogTree.numNodes_node, CatalogTree.numNodes_leaf, List.length_cons]
      have hmul2 : (depth + 1) * (3 * s * ((flattenRuns st.runs).length +
          (tl.map fun p ↦ (flattenRuns p.1.runs).length).sum)) =
          (depth + 1) * (3 * s * (flattenRuns st.runs).length) +
          (depth + 1) * (3 * s * (tl.map fun p ↦ (flattenRuns p.1.runs).length).sum) := by ring
      omega
    · intro p hp
      simp only [buildStripEntriesTimed, List.mem_cons] at hp
      rcases hp with rfl | hmem
      · exact CatalogTree.AllSorted.node hp_cat_pw hc_sort (CatalogTree.AllSorted.leaf .nil)
      · exact htl_sort p hmem
    · simp only [buildStripEntriesTimed, List.length_cons, List.map_cons, List.sum_cons]
      have hmul1 : (tl.length + 1) * (200 * N * G + 54) =
          tl.length * (200 * N * G + 54) + (200 * N * G + 54) := by ring
      have hmul2 : (depth + 1) * (500 * s * ((flattenRuns st.runs).length +
          (tl.map fun p ↦ (flattenRuns p.1.runs).length).sum) * G) =
          (depth + 1) * (500 * s * (flattenRuns st.runs).length * G) +
          (depth + 1) * (500 * s * (tl.map fun p ↦ (flattenRuns p.1.runs).length).sum * G) := by
        ring
      omega
    · intro i st' prefPts' k nd hxi hri
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hxi
        simp only [buildStripEntriesTimed, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hri
        rcases hxi with ⟨rfl, rfl⟩
        rcases hri with ⟨rfl, rfl⟩
        exact ⟨rfl, _, _, rfl, hc_q, hp_entry⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hxi
        simp only [buildStripEntriesTimed, List.getElem?_cons_succ] at hri
        exact htl_idx j st' prefPts' k nd hxi hri

/-- Helper covering the single-run base case `runs = [r₁]` for any `depth : ℕ`. -/
private theorem buildTwoDimNode_singleton_spec {φ : ℕ} {α W : Type*} [LinearOrder α]
    [AddCommMonoid W] [DecidableEq W]
    (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    (s : ℕ) (hs : 2 ≤ s) (Nmax G : ℕ) (hG : 1 ≤ G)
    (hG_clog : Nat.clog 2 (max 1 Nmax) ≤ G) (depth : ℕ)
    (r₁ : KeyRun α (ColoredPoint 2 φ α W))
    (hr1 : r₁.items ≠ [] ∧ ∀ p ∈ r₁.items, p.coord 0 = r₁.key)
    (hNmax : (flattenRuns [r₁]).length ≤ Nmax) :
    let r := buildTwoDimNodeTimed s depth [r₁]
    let N := (flattenRuns [r₁]).length
    ([r₁] = [] → r.val = .empty ∧ r.steps = 1) ∧
    ([r₁] ≠ [] →
      r.val.size ≤ (depth + 1) * (18 * s * N) ∧
      r.val.catalogTree.totalOrigSize ≤ (depth + 1) * (4 * s * N) ∧
      r.val.catalogTree.numNodes ≤ (depth + 1) * (3 * s * N) ∧
      r.steps ≤ (depth + 1) * (500 * s * N * G)) ∧
    r.val.catalogTree.AllSorted ∧
    TwoDimQuerySpec s depth [r₁] r.val := by
  have hN_pos : 1 ≤ r₁.items.length := List.length_pos_of_ne_nil hr1.1
  have hflat_eq : flattenRuns [r₁] = r₁.items := by simp
  obtain ⟨hds_sz, hds_cat, hds_pw, hds_st, hds_ent, _⟩ :=
    lemma_1d_dominance_fc_weighted hzero (r₁.items.map ColoredPoint.dropHead)
  have hml : (r₁.items.map ColoredPoint.dropHead).length = r₁.items.length := List.length_map ..
  rw [hml] at hds_sz hds_cat hds_st
  have hcl : Nat.clog 2 (max 1 r₁.items.length) ≤ G :=
    le_trans (Nat.clog_mono_right 2 (by rw [← hflat_eq]; omega)) hG_clog
  refine ⟨(fun h ↦ by cases h), ?_, ?_, ?_⟩
  · intro _
    simp only [buildTwoDimNodeTimed, TwoDimNode.size, TwoDimNode.catalogTree,
      CatalogTree.totalOrigSize_leaf, CatalogTree.numNodes_leaf, hflat_eq]
    have h1 : 42 * r₁.items.length * Nat.clog 2 (max 1 r₁.items.length) ≤
        42 * r₁.items.length * G := Nat.mul_le_mul_left _ hcl
    have h2 : 105 * r₁.items.length + 53 ≤ 158 * r₁.items.length * G := by
      have hng : r₁.items.length ≤ r₁.items.length * G := Nat.le_mul_of_pos_right _ hG
      have h53 : 53 ≤ 53 * (r₁.items.length * G) := by
        calc 53 = 53 * (1 * 1) := by ring
          _ ≤ 53 * (r₁.items.length * G) :=
            Nat.mul_le_mul_left 53 (Nat.mul_le_mul hN_pos hG)
      have h158 : 158 * r₁.items.length * G =
          105 * (r₁.items.length * G) + 53 * (r₁.items.length * G) := by ring
      omega
    have h3 : 42 * r₁.items.length * G + 158 * r₁.items.length * G =
        200 * r₁.items.length * G := by ring
    have h4 : 200 * r₁.items.length * G ≤ (depth + 1) * (500 * s * r₁.items.length * G) := by
      calc 200 * r₁.items.length * G = 1 * (200 * (r₁.items.length * G)) := by ring
        _ ≤ (depth + 1) * ((500 * s) * (r₁.items.length * G)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
        _ = (depth + 1) * (500 * s * r₁.items.length * G) := by ring
    have h5 : 6 * r₁.items.length + 2 ≤ (depth + 1) * (18 * s * r₁.items.length) := by
      have : 8 * r₁.items.length ≤ (depth + 1) * (18 * s * r₁.items.length) := by
        calc 8 * r₁.items.length = 1 * (8 * r₁.items.length) := by ring
          _ ≤ (depth + 1) * ((18 * s) * r₁.items.length) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
          _ = (depth + 1) * (18 * s * r₁.items.length) := by ring
      omega
    have h6 : 2 * r₁.items.length ≤ (depth + 1) * (4 * s * r₁.items.length) := by
      calc 2 * r₁.items.length = 1 * (2 * r₁.items.length) := by ring
        _ ≤ (depth + 1) * ((4 * s) * r₁.items.length) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
        _ = (depth + 1) * (4 * s * r₁.items.length) := by ring
    have h7 : 1 ≤ (depth + 1) * (3 * s * r₁.items.length) := by
      calc 1 ≤ 1 * (3 * s * 1) := by omega
        _ ≤ (depth + 1) * (3 * s * r₁.items.length) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hN_pos)
    exact ⟨by omega, by omega, by omega, by omega⟩
  · simp only [buildTwoDimNodeTimed, TwoDimNode.catalogTree]
    exact CatalogTree.AllSorted.leaf hds_pw
  · intro q cn pos acc K hv_cn hpos hacc hK
    simp only [buildTwoDimNodeTimed, TwoDimNode.catalogTree] at hv_cn ⊢
    obtain ⟨es, rfl, horig⟩ := hv_cn.elim_leaf
    unfold queryTwoDimNode
    split_ifs with hx
    · have hent : ((CascadedNode.leaf es).origPredAt pos).bind Prod.snd =
          (((OneDimDominanceDS.buildTimed
            (r₁.items.map ColoredPoint.dropHead)).val.hive.topCatalog.filter
              fun p ↦ decide (p.1 ≤ q.corner 1)).getLast?).bind Prod.snd := by
        rw [horig (q.corner 1) pos hpos]
      dsimp only
      rw [hent]
      obtain ⟨hcorr, hst1⟩ := hds_ent (q.corner 1)
      obtain ⟨hv_a, htot_a, hst_a⟩ := ColorAcc.addList_spec hzero hacc _
      have hcw : ∀ c, colorWeight (r₁.items.map ColoredPoint.dropHead)
          (fun y ↦ y 0 ≤ q.corner 1) c = colorWeight (flattenRuns [r₁]) q.contains c := by
        intro c; rw [hflat_eq]
        exact colorWeight_map_dropHead_2d r₁.items q
          (fun p hp ↦ (hr1.2 p hp).symm ▸ hx) c
      have hK_le : outputComplexity (r₁.items.map ColoredPoint.dropHead)
          (fun y ↦ y 0 ≤ q.corner 1) ≤ K := by
        rw [outputComplexity_congr_colorWeight hcw]
        exact hK (flattenRuns [r₁]) (fun _ h ↦ h)
      refine ⟨hv_a, fun c ↦ ?_, ?_⟩
      · rw [htot_a c, hcorr.sum_filter_eq c, hcw c]
      · rw [hst1, hst_a, hcorr.length_eq]
        have : 2 * K + 5 ≤ (depth + 1) * (2 * K + 5) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
    · have hnone : ∀ p ∈ flattenRuns [r₁], ¬ q.contains p.coord := by
        intro p hp hq
        rw [hflat_eq] at hp
        have hle := hq 0; rw [hr1.2 p hp] at hle; exact hx hle
      exact ⟨hacc, fun c ↦ by rw [colorWeight_eq_zero_of_forall_not hnone c, add_zero],
        by dsimp only
           have : 1 ≤ (depth + 1) * (2 * K + 5) :=
             le_trans (by omega : 1 ≤ 2 * K + 5) (Nat.le_mul_of_pos_left _ (by omega))
           omega⟩

/-- Master structural induction on `depth : ℕ` for `buildTwoDimNodeTimed`: proves size,
`catalogTree` metrics, `AllSorted`, build steps, and exact `TwoDimQuerySpec` for any valid run
list obeying `1 < runs.length → N ≤ s ^ depth`. -/
private theorem buildTwoDimNodeTimed_spec {φ : ℕ} {α W : Type*} [LinearOrder α]
    [AddCommMonoid W] [DecidableEq W]
    (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    (s : ℕ) (hs : 2 ≤ s) (Nmax G : ℕ) (hG : 1 ≤ G)
    (hG_clog : Nat.clog 2 (max 1 Nmax) ≤ G) :
    ∀ (depth : ℕ) (runs : List (KeyRun α (ColoredPoint 2 φ α W))),
      runs.Pairwise (fun a b ↦ a.key < b.key) →
      (∀ r ∈ runs, r.items ≠ [] ∧ ∀ p ∈ r.items, p.coord 0 = r.key) →
      (flattenRuns runs).length ≤ Nmax →
      (1 < runs.length → (flattenRuns runs).length ≤ s ^ depth) →
      let r := buildTwoDimNodeTimed s depth runs
      let N := (flattenRuns runs).length
      (runs = [] → r.val = .empty ∧ r.steps = 1) ∧
      (runs ≠ [] →
        r.val.size ≤ (depth + 1) * (18 * s * N) ∧
        r.val.catalogTree.totalOrigSize ≤ (depth + 1) * (4 * s * N) ∧
        r.val.catalogTree.numNodes ≤ (depth + 1) * (3 * s * N) ∧
        r.steps ≤ (depth + 1) * (500 * s * N * G)) ∧
      r.val.catalogTree.AllSorted ∧
      TwoDimQuerySpec s depth runs r.val := by
  intro depth
  induction depth with
  | zero =>
    intro runs hpw hall hNmax hpow
    cases runs with
    | nil =>
      refine ⟨fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ absurd rfl h,
        CatalogTree.AllSorted.leaf .nil, ?_⟩
      intro q cn pos acc K _ _ hacc _
      refine ⟨hacc, fun c ↦ by
        simp only [buildTwoDimNodeTimed, queryTwoDimNode, flattenRuns_eq_flatten, List.map_nil,
          List.flatten_nil, colorWeight_nil, add_zero],
        by simp [buildTwoDimNodeTimed, queryTwoDimNode]⟩
    | cons r₁ rest =>
      cases rest with
      | nil =>
        exact buildTwoDimNode_singleton_spec hzero s hs Nmax G hG hG_clog 0 r₁
          (hall r₁ List.mem_cons_self) hNmax
      | cons r₂ rest' =>
        exfalso
        have hlen_gt : 1 < (r₁ :: r₂ :: rest').length := by simp
        have hle1 : (flattenRuns (r₁ :: r₂ :: rest')).length ≤ 1 := by
          simpa using hpow hlen_gt
        have hr1 : 1 ≤ r₁.items.length :=
          List.length_pos_of_ne_nil (hall r₁ List.mem_cons_self).1
        have hr2 : 1 ≤ r₂.items.length :=
          List.length_pos_of_ne_nil (hall r₂ (List.mem_cons_of_mem _ List.mem_cons_self)).1
        simp only [flattenRuns_cons, List.length_append] at hle1
        omega
  | succ d ih =>
    intro runs hpw hall hNmax hpow
    cases runs with
    | nil =>
      refine ⟨fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ absurd rfl h,
        CatalogTree.AllSorted.leaf .nil, ?_⟩
      intro q cn pos acc K _ _ hacc _
      refine ⟨hacc, fun c ↦ by
        simp only [buildTwoDimNodeTimed, queryTwoDimNode, flattenRuns_eq_flatten, List.map_nil,
          List.flatten_nil, colorWeight_nil, add_zero],
        by have : 1 ≤ (d + 1 + 1) * (2 * K + 5) :=
             le_trans (by omega : 1 ≤ 2 * K + 5) (Nat.le_mul_of_pos_left _ (by omega))
           simp only [buildTwoDimNodeTimed, queryTwoDimNode]; omega⟩
    | cons r₁ rest =>
      cases rest with
      | nil =>
        exact buildTwoDimNode_singleton_spec hzero s hs Nmax G hG hG_clog (d + 1) r₁
          (hall r₁ List.mem_cons_self) hNmax
      | cons r₂ rest' =>
        -- Main `s`-ary strip recursion (`runs` has `≥ 2` runs and `depth = d + 1`)!
        set runs : List (KeyRun α (ColoredPoint 2 φ α W)) := r₁ :: r₂ :: rest'
        set N := (flattenRuns runs).length
        set cap := (N + s - 1) / s
        have hN_def : (flattenRuns runs).length = N := rfl
        have hcap_def : ((flattenRuns runs).length + s - 1) / s = cap := rfl
        have hruns_gt1 : 1 < runs.length := by simp [runs]
        have hN_ge2 : 2 ≤ N := by
          have h1 : 1 ≤ r₁.items.length :=
            List.length_pos_of_ne_nil (hall r₁ List.mem_cons_self).1
          have h2 : 1 ≤ r₂.items.length :=
            List.length_pos_of_ne_nil (hall r₂ (List.mem_cons_of_mem _ List.mem_cons_self)).1
          simp only [N, runs, flattenRuns_cons, List.length_append]
          omega
        have hN_pow : N ≤ s ^ (d + 1) := hpow hruns_gt1
        have hcap_le : cap ≤ s ^ d := by
          have hmul : N + s - 1 < s * (s ^ d + 1) := by
            have hpow' : s ^ (d + 1) = s * s ^ d := by rw [pow_succ']
            have : s * (s ^ d + 1) = s * s ^ d + s := by ring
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
        obtain ⟨hpref_len, hpref_fst, hpref_idx, hpref_st⟩ :=
          prefixStripsAux_spec ss []
        set prefList := (prefixStrips ss).val
        have hpref_len' : prefList.length = ss.length := hpref_len
        have hpref_fst' : prefList.map Prod.fst = ss := hpref_fst
        have hpref_st' : (prefixStrips ss).steps ≤ ss.length * (N + 1) + 1 := by
          simpa [prefixStrips_eq_aux, hflat_ss, hN_def] using hpref_st
        have hss_ne : ss ≠ [] := by
          intro hnil
          rw [hnil] at hpart_flat
          simp at hpart_flat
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
        -- Apply `buildStripEntriesTimed_spec` with `ih`!
        have hxs_pref : ∀ p ∈ prefList, p.2.length ≤ N ∧ Nat.clog 2 (max 1 p.2.length) ≤ G := by
          intro ⟨st, prefPts⟩ hm
          obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hm
          have hget : prefList[i]? = some (st, prefPts) := by
            rw [List.getElem?_eq_getElem hi_lt, hi_eq]
          obtain ⟨_, hplen⟩ := hpref_idx i st prefPts hget
          simp only [List.length_nil, zero_add, hflat_ss, hN_def] at hplen
          have hN_le_Nmax : N ≤ Nmax := hNmax
          have hp_le_Nmax : prefPts.length ≤ Nmax := le_trans hplen hN_le_Nmax
          exact ⟨hplen,
            le_trans (Nat.clog_mono_right 2 (show max 1 prefPts.length ≤ max 1 Nmax by omega))
              hG_clog⟩
        have hxs_child : ∀ p ∈ prefList,
            let rC := buildTwoDimNodeTimed s d p.1.runs
            let nc := (flattenRuns p.1.runs).length
            rC.val.size ≤ (d + 1) * (18 * s * nc) ∧
            rC.val.catalogTree.totalOrigSize ≤ (d + 1) * (4 * s * nc) ∧
            rC.val.catalogTree.numNodes ≤ (d + 1) * (3 * s * nc) ∧
            rC.val.catalogTree.AllSorted ∧
            rC.steps ≤ (d + 1) * (500 * s * nc * G) ∧
            TwoDimQuerySpec s d p.1.runs rC.val := by
          intro ⟨st, prefPts⟩ hm
          have hst_ss : st ∈ ss := by
            rw [← hpref_fst']
            exact List.mem_map.mpr ⟨(st, prefPts), hm, rfl⟩
          have hv_st := hpart_val st hst_ss
          obtain ⟨_, hne_b, hsort_c, hq_c⟩ :=
            ih st.runs hv_st.2.2.1 (fun r hr ↦ hall r (hmem_st_run st hst_ss r hr))
              (le_trans (hst_len_le st hst_ss) hNmax)
              (fun hgt ↦ by
                have hcnt : st.count = (flattenRuns st.runs).length := hv_st.2.1
                have hcap_st : st.count ≤ cap := hv_st.2.2.2.2.2.2 hgt
                omega)
          obtain ⟨hc1, hc2, hc3, hc4⟩ := hne_b hv_st.1
          exact ⟨hc1, hc2, hc3, hsort_c, hc4, hq_c⟩
        obtain ⟨hent_len, hent_fst, hent_sz, hent_orig, hent_nd, hent_sort, hent_st, hent_idx⟩ :=
          buildStripEntriesTimed_spec hzero s d N G hG (buildTwoDimNodeTimed s d) prefList
            hxs_pref hxs_child
        set ent := (buildStripEntriesTimed (buildTwoDimNodeTimed s d) prefList).val
        have hent_ne : ent ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          rw [hent_len, hpref_len'] at this
          exact hss_ne (List.eq_nil_of_length_eq_zero this)
        have htot_child : (prefList.map fun p ↦ (flattenRuns p.1.runs).length).sum = N := by
          have hmap_eq : (prefList.map fun p ↦ (flattenRuns p.1.runs).length) =
              ss.map fun st ↦ (flattenRuns st.runs).length := by
            rw [← hpref_fst', List.map_map]; rfl
          rw [hmap_eq, sum_strip_flatten_length, hflat_ss]
        rw [htot_child] at hent_sz hent_orig hent_nd hent_st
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
        -- Unfold `buildTwoDimNodeTimed` on `d + 1, r₁ :: r₂ :: rest'`!
        cases hEnt_eq : ent with
        | nil => exact absurd hEnt_eq hent_ne
        | cons e es =>
          obtain ⟨hrt_lv, _, hrt_val, hrt_ht, hrt_nd, hrt_st⟩ :=
            RouterTree.ofNonempty_spec (e :: es) (List.cons_ne_nil e es) (hEnt_eq ▸ hent_pw)
          set rt := (RouterTree.ofNonempty (e :: es) (List.cons_ne_nil e es)).val.1
          obtain ⟨hor_sz, hor_orig, hor_nd, hor_sort, _⟩ := ofRouter_metrics rt
          have hlen_ent : (e :: es).length = ss.length := by
            rw [← hEnt_eq, hent_len, hpref_len']
          have hss_le_2s : ss.length ≤ 2 * s := by omega
          have hss_le_N : ss.length ≤ N := le_trans hpart_runs hruns_le_N
          -- Show `buildTwoDimNodeTimed s (d + 1) runs` reduces to `ofRouter rt`!
          have hbuild_eq : buildTwoDimNodeTimed s (d + 1) runs =
              ⟨TwoDimNode.ofRouter rt,
                (partitionRuns cap runs).steps + (prefixStrips ss).steps +
                (buildStripEntriesTimed (buildTwoDimNodeTimed s d) prefList).steps +
                (RouterTree.ofNonempty (e :: es) (List.cons_ne_nil e es)).steps + N + 1⟩ := by
            unfold buildTwoDimNodeTimed
            dsimp only
            change (match ent with
              | [] => (⟨.empty, (partitionRuns cap runs).steps + (prefixStrips ss).steps +
                  (buildStripEntriesTimed (buildTwoDimNodeTimed s d) prefList).steps + 1⟩ :
                  Timed (TwoDimNode φ α W))
              | e' :: es' =>
                let rRt := RouterTree.ofNonempty (e' :: es') (List.cons_ne_nil e' es')
                ⟨TwoDimNode.ofRouter rRt.val.1,
                  (partitionRuns cap runs).steps + (prefixStrips ss).steps +
                  (buildStripEntriesTimed (buildTwoDimNodeTimed s d) prefList).steps +
                  rRt.steps + N + 1⟩) = _
            rw [hEnt_eq]
          rw [hbuild_eq]
          rw [hpref_len'] at hent_sz hent_orig hent_nd hent_st
          refine ⟨(fun h ↦ absurd h (List.cons_ne_nil r₁ (r₂ :: rest'))), ?_, ?_, ?_⟩
          · intro _
            refine ⟨?_, ?_, ?_, ?_⟩
            · -- Size bound: `(d + 2) * (18 * s * N)`
              rw [hor_sz, hrt_lv, ← hEnt_eq, hrt_nd, hlen_ent]
              have h1 : ss.length * (6 * N + 2) + ss.length ≤ 18 * s * N := by
                have hA : ss.length * (6 * N + 3) ≤ (2 * s) * (6 * N + 3) :=
                  Nat.mul_le_mul_right _ hss_le_2s
                have hB : 6 * N + 3 ≤ 9 * N := by omega
                have hC : (2 * s) * (6 * N + 3) ≤ (2 * s) * (9 * N) :=
                  Nat.mul_le_mul_left _ hB
                have hD : (2 * s) * (9 * N) = 18 * s * N := by ring
                have hE : ss.length * (6 * N + 2) + ss.length = ss.length * (6 * N + 3) := by ring
                omega
              have h2 : (d + 1 + 1) * (18 * s * N) = 18 * s * N + (d + 1) * (18 * s * N) := by
                ring
              omega
            · -- `totalOrigSize` bound: `(d + 2) * (4 * s * N)`
              rw [hor_orig, hrt_lv, ← hEnt_eq]
              have h1 : ss.length * (2 * N) ≤ 4 * s * N := by
                calc ss.length * (2 * N) ≤ (2 * s) * (2 * N) := Nat.mul_le_mul_right _ hss_le_2s
                  _ = 4 * s * N := by ring
              have h2 : (d + 1 + 1) * (4 * s * N) = 4 * s * N + (d + 1) * (4 * s * N) := by ring
              omega
            · -- `numNodes` bound: `(d + 2) * (3 * s * N)`
              rw [hor_nd, hrt_lv, ← hEnt_eq, hrt_nd, hlen_ent]
              have h1 : 3 * ss.length ≤ 3 * s * N := by
                calc 3 * ss.length ≤ 3 * (2 * s) := Nat.mul_le_mul_left 3 hss_le_2s
                  _ = 3 * s * 2 := by ring
                  _ ≤ 3 * s * N := Nat.mul_le_mul_left _ hN_ge2
              have h2 : (d + 1 + 1) * (3 * s * N) = 3 * s * N + (d + 1) * (3 * s * N) := by ring
              omega
            · -- Build steps bound: `(d + 2) * (500 * s * N * G)`
              have hcl_ss : Nat.clog 2 ss.length ≤ G :=
                le_trans (Nat.clog_mono_right 2 (by omega)) hG_clog
              have hrt_st' : (RouterTree.ofNonempty (e :: es) (List.cons_ne_nil e es)).steps ≤
                  ss.length * (G + 3) := by
                rw [hlen_ent] at hrt_st
                have : ss.length * (Nat.clog 2 ss.length + 3) ≤ ss.length * (G + 3) :=
                  Nat.mul_le_mul_left _ (by omega)
                omega
              have hlev : (partitionRuns cap runs).steps + (prefixStrips ss).steps +
                  ss.length * (200 * N * G + 54) + 1 +
                  (RouterTree.ofNonempty (e :: es) (List.cons_ne_nil e es)).steps + N + 1 ≤
                  500 * s * N * G := by
                have hA : ss.length * (200 * N * G + 54) ≤ (2 * s) * (200 * N * G + 54) :=
                  Nat.mul_le_mul_right _ hss_le_2s
                have hB : ss.length * (N + 1) ≤ (2 * s) * (N + 1) :=
                  Nat.mul_le_mul_right _ hss_le_2s
                have hC : ss.length * (G + 3) ≤ (2 * s) * (G + 3) :=
                  Nat.mul_le_mul_right _ hss_le_2s
                have hE1 : (2 * s) * (200 * N * G + 54) = 400 * (s * N * G) + 108 * s := by ring
                have hE2 : (2 * s) * (N + 1) = 2 * (s * N) + 2 * s := by ring
                have hE3 : (2 * s) * (G + 3) = 2 * (s * G) + 6 * s := by ring
                have h2s_le : 2 * s ≤ s * N * G := by
                  calc 2 * s = s * 2 * 1 := by ring
                    _ ≤ s * N * G := Nat.mul_le_mul (Nat.mul_le_mul_left s hN_ge2) hG
                have hsN : s * N ≤ s * N * G := Nat.le_mul_of_pos_right _ hG
                have hsG : s * G ≤ s * N * G := by
                  calc s * G = s * 1 * G := by ring
                    _ ≤ s * N * G := Nat.mul_le_mul_right G (Nat.mul_le_mul_left s (by omega))
                have hN_le : N ≤ s * N * G := by
                  calc N = 1 * N * 1 := by ring
                    _ ≤ s * N * G := Nat.mul_le_mul (Nat.mul_le_mul_right N (by omega)) hG
                have h1_le : 1 ≤ s * N * G := by omega
                have h500 : 500 * s * N * G = 500 * (s * N * G) := by ring
                omega
              have htot_eq : (d + 1 + 1) * (500 * s * N * G) =
                  500 * s * N * G + (d + 1) * (500 * s * N * G) := by ring
              dsimp only
              omega
          · exact hor_sort (by rw [hrt_lv, ← hEnt_eq]; exact hent_sort)
          · -- Query correctness & step bound!
            intro q cn pos acc K hv_cn hpos hacc hK
            obtain ⟨cnLeaf, posLeaf, hvLf, hpLf, hval_eq, hst_rt⟩ :=
              queryTwoDimNode_ofRouter q rt hrt_val cn hv_cn pos hpos acc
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
            obtain ⟨hk_eq, prefDS, child, hnd_eq, hchild_q, hpref_ent⟩ :=
              hent_idx i p_i.1 p_i.2 leaf.1 leaf.2 hi_pref hi_ent
            have hi_ss_lt : i < ss.length := by omega
            have hi_ss : ss[i]? = some p_i.1 := by
              have h1 := congrArg (fun l ↦ l[i]?) hpref_fst'
              rw [List.getElem?_map, hi_pref, Option.map_some] at h1
              exact h1.symm
            obtain ⟨hpi_pref_eq, _⟩ := hpref_idx i p_i.1 p_i.2 hi_pref
            simp only [List.nil_append] at hpi_pref_eq
            -- Unfold `queryTwoDimNode` on the strip leaf!
            rw [hnd_eq] at hvLf hval_eq hst_rt
            simp only [TwoDimNode.catalogTree] at hvLf
            obtain ⟨esL, cnC, cnDummy, rfl, hcnC, _, horigL, hstepLC, _⟩ := hvLf.elim_node
            have hq_strip : queryTwoDimNode (.strip p_i.1.minKey prefDS child)
                (.node esL cnC cnDummy) posLeaf q acc =
                let entry := ((CascadedNode.node esL cnC cnDummy).origPredAt posLeaf).bind Prod.snd
                let r1 := prefDS.queryFromEntry entry (q.corner 1)
                let rAcc := acc.addList r1.val
                let rStep := CascadedNode.stepLeft esL cnC.entries posLeaf (q.corner 1)
                let rRec := queryTwoDimNode child cnC rStep.val q rAcc.val
                ⟨rRec.val, r1.steps + rAcc.steps + rStep.steps + rRec.steps + 2⟩ := rfl
            have hent_eq : ((CascadedNode.node esL cnC cnDummy).origPredAt posLeaf).bind Prod.snd =
                ((prefDS.hive.topCatalog.filter
                  fun p ↦ decide (p.1 ≤ q.corner 1)).getLast?).bind Prod.snd := by
              rw [horigL (q.corner 1) posLeaf hpLf]
            obtain ⟨hcorr1, hst1⟩ := hpref_ent (q.corner 1)
            set r1Val := (prefDS.queryFromEntry
              (((prefDS.hive.topCatalog.filter
                fun p ↦ decide (p.1 ≤ q.corner 1)).getLast?).bind Prod.snd) (q.corner 1)).val
            obtain ⟨hv_a1, htot_a1, hst_a1⟩ := ColorAcc.addList_spec hzero hacc r1Val
            have hsub_child : ∀ S : PointSet 2 φ α W,
                (∀ p ∈ S, p ∈ flattenRuns p_i.1.runs) → outputComplexity S q.contains ≤ K := by
              intro S hS
              apply hK S
              intro p hp
              rw [← hflat_ss, flattenStrips_split_at hi_ss]
              exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (hS p hp))))
            obtain ⟨hv_rec, htot_rec, hst_rec⟩ :=
              hchild_q q cnC (CascadedNode.stepLeft esL cnC.entries posLeaf (q.corner 1)).val
                (acc.addList r1Val).val K hcnC (hstepLC (q.corner 1) posLeaf hpLf) hv_a1 hsub_child
            -- Exact partition identity for `colorWeight (flattenRuns runs) q.contains`:
            have hsplit_all :
                (∀ c, colorWeight (flattenRuns runs) q.contains c =
                  colorWeight (p_i.2.map ColoredPoint.dropHead) (fun y ↦ y 0 ≤ q.corner 1) c +
                  colorWeight (flattenRuns p_i.1.runs) q.contains c) ∧
                outputComplexity (p_i.2.map ColoredPoint.dropHead) (fun y ↦ y 0 ≤ q.corner 1) ≤
                  K := by
              -- Both `q₀ < all keys` (`i = 0`) and `leaf.1 ≤ q₀` leave right strips `> q₀`.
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
                    have hle_j' : ent[j].1 ≤ q.corner 0 := le_of_not_gt hle_j
                    have hmem_f : ent[j] ∈ rt.leaves.filter fun u ↦ decide (u.1 ≤ q.corner 0) :=
                      List.mem_filter.mpr ⟨hj_in_rt, decide_eq_true hle_j'⟩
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
                have hgt := hright_zero (i + 1 + k) (by omega) st_j hk_ss p hp_in_st
                exact not_lt_of_ge (hq 0) hgt
              -- Now check `p_i.2 = flattenStrips (ss.take i)`!
              have hleft_le : ∀ p ∈ p_i.2, p.coord 0 ≤ q.corner 0 := by
                intro p hp
                rw [hpi_pref_eq] at hp
                by_cases hi0 : i = 0
                · subst hi0; simp at hp
                · have hex : ∃ u ∈ rt.leaves, u.1 ≤ q.corner 0 := by
                    by_contra hno
                    push Not at hno
                    have hhd := (RouterTree.route_lt_all (q.corner 0) rt hrt_val hno).1
                    rw [hrt_lv, ← hEnt_eq] at hhd
                    have h0_lt : 0 < ent.length := by omega
                    have h0_eq : ent[0] = leaf := by
                      rw [hEnt_eq] at hhd
                      simp only [List.head?_cons, Option.some.injEq] at hhd
                      simp [hEnt_eq, hhd]; rfl
                    have hlt0 : ent[0].1 < ent[i].1 :=
                      List.pairwise_iff_getElem.mp hent_pw 0 i h0_lt hi_lt (by omega)
                    rw [h0_eq, hi_eq] at hlt0
                    exact lt_irrefl _ hlt0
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
                  (fun y ↦ y 0 ≤ q.corner 1) ≤ K := by
                have hcw_p : ∀ c, colorWeight (p_i.2.map ColoredPoint.dropHead)
                    (fun y ↦ y 0 ≤ q.corner 1) c = colorWeight p_i.2 q.contains c :=
                  fun c ↦ colorWeight_map_dropHead_2d p_i.2 q hleft_le c
                rw [outputComplexity_congr_colorWeight hcw_p]
                apply hK p_i.2
                intro p hp
                rw [← hflat_ss, flattenStrips_split_at hi_ss, ← hpi_pref_eq]
                exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hp)))
              refine ⟨fun c ↦ ?_, hK_pref⟩
              rw [colorWeight_map_dropHead_2d p_i.2 q hleft_le c, ← hflat_ss,
                flattenStrips_split_at hi_ss, ← hpi_pref_eq,
                colorWeight_append, colorWeight_append,
                colorWeight_eq_zero_of_forall_not hdrop_zero c, add_zero]
            obtain ⟨hsplit_cw, hK_pref⟩ := hsplit_all
            refine ⟨?_, ?_, ?_⟩
            · rw [hval_eq, hq_strip, hent_eq]; exact hv_rec
            · intro c
              rw [hval_eq, hq_strip, hent_eq, htot_rec c, htot_a1 c, hcorr1.sum_filter_eq c,
                hsplit_cw c, add_assoc]
            · -- Total steps: `2 * rt.height + r1.steps + rAcc.steps + 1 + rRec.steps + 2`!
              have hht_le : rt.height ≤ Nat.clog 2 s + 1 := by
                have h2s_le : (e :: es).length ≤ 2 * s := by omega
                have h1 : Nat.clog 2 (e :: es).length ≤ Nat.clog 2 (2 * s) :=
                  Nat.clog_mono_right 2 h2s_le
                have h2 : Nat.clog 2 (2 * s) ≤ Nat.clog 2 s + 1 := by
                  have hp : s ≤ 2 ^ Nat.clog 2 s := Nat.le_pow_clog (by decide) s
                  have hp2 : 2 * s ≤ 2 ^ (Nat.clog 2 s + 1) := by
                    rw [pow_succ']; omega
                  exact (Nat.clog_le_iff_le_pow (by decide)).mpr hp2
                omega
              dsimp only
              rw [hq_strip, hent_eq] at hst_rt
              dsimp only at hst_rt
              rw [CascadedNode.stepLeft_steps] at hst_rt
              change (queryTwoDimNode (TwoDimNode.ofRouter rt) cn pos q acc).steps ≤
                2 * rt.height +
                  ((prefDS.queryFromEntry
                      (((prefDS.hive.topCatalog.filter
                        fun p ↦ decide (p.1 ≤ q.corner 1)).getLast?).bind Prod.snd)
                      (q.corner 1)).steps +
                    (acc.addList r1Val).steps + 1 +
                    (queryTwoDimNode child cnC
                      (CascadedNode.stepLeft esL cnC.entries posLeaf (q.corner 1)).val
                      q (acc.addList r1Val).val).steps + 2) at hst_rt
              rw [hst1, hst_a1, hcorr1.length_eq] at hst_rt
              have hstep_expand1 : (d + 1 + 1) * (2 * K + 5) =
                  (d + 1) * (2 * K + 5) + (2 * K + 5) := by ring
              have hstep_expand2 : (d + 1) * (2 * (Nat.clog 2 s + 1)) =
                  d * (2 * (Nat.clog 2 s + 1)) + 2 * (Nat.clog 2 s + 1) := by ring
              omega

/-! ### Top-level 2D dominance specification and Lemma `lem:2d_dominance` -/

/-- Exact discrete-parameter specification of `TwoDimDominanceDS.buildTimed` for ANY branching
parameter `s ≥ 2` and ANY point set `P` (including `P.length < s`, used as the base case for
higher-dimensional induction in `TradeoffStructure.lean`). -/
public theorem TwoDimDominanceDS.buildTimed_spec {φ : ℕ} {α W : Type*} [LinearOrder α]
    [AddCommMonoid W] [DecidableEq W]
    (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    (s : ℕ) (hs : 2 ≤ s) (P : PointSet 2 φ α W) :
    let r := TwoDimDominanceDS.buildTimed s P
    let ds := r.val
    let n := P.length
    let depth := Nat.clog s (max 1 n)
    let G := max 1 (Nat.clog 2 (max 1 n))
    ds.size ≤ 34 * (depth + 1) * s * n + 2 ∧
      r.steps ≤ 600 * (depth + 1) * s * n * G + 10 ∧
      ∀ q : DominanceQuery 2 α,
        let res := ds.query q
        let k := outputComplexity P q.contains
        CorrectReport P q.contains res.val ∧
        res.steps ≤
          Nat.clog 2 (4 * (depth + 1) * s * n + 1) +
            (depth + 1) * (2 * k + 5) +
            depth * (2 * (Nat.clog 2 s + 1)) + k + 2 := by
  dsimp only [TwoDimDominanceDS.buildTimed]
  set n := P.length
  set depth := Nat.clog s (max 1 n)
  set G := max 1 (Nat.clog 2 (max 1 n))
  obtain ⟨hsort_perm, hsort_pw, hsort_st⟩ :=
    mergeSortTimed_spec (fun p : ColoredPoint 2 φ α W ↦ p.coord 0) P
  set sorted := (mergeSortTimed (fun p : ColoredPoint 2 φ α W ↦ p.coord 0) P).val
  obtain ⟨hgrp_flat, hgrp_pw, hgrp_all, hgrp_len, hgrp_st⟩ :=
    groupByKey_spec (fun p : ColoredPoint 2 φ α W ↦ p.coord 0) sorted hsort_pw
  set runs := (groupByKey (fun p : ColoredPoint 2 φ α W ↦ p.coord 0) sorted).val
  have hlen_sorted : sorted.length = n := hsort_perm.length_eq
  have hlen_runs : (flattenRuns runs).length = n := by rw [hgrp_flat, hlen_sorted]
  have hpow : 1 < runs.length → (flattenRuns runs).length ≤ s ^ depth := by
    intro _
    rw [hlen_runs]
    exact le_trans (le_max_right 1 n) (Nat.le_pow_clog (by omega : 1 < s) (max 1 n))
  obtain ⟨hnd_nil, hnd_ne, hnd_sort, hnd_q⟩ :=
    buildTwoDimNodeTimed_spec hzero s hs n G (le_max_left _ _) (le_max_right _ _)
      depth runs hgrp_pw hgrp_all (by omega) hpow
  set nd := (buildTwoDimNodeTimed s depth runs).val
  obtain ⟨hc_sz, _, hc_st, hc_val, hc_loc⟩ :=
    CascadedTree.buildTimed_spec nd.catalogTree hnd_sort
  -- Unified metrics covering both `runs = []` (`n = 0`) and `runs ≠ []` (`n ≥ 1`):
  have hmetrics :
      nd.size ≤ (depth + 1) * (18 * s * n) + 1 ∧
      nd.catalogTree.totalOrigSize ≤ (depth + 1) * (4 * s * n) ∧
      nd.catalogTree.numNodes ≤ (depth + 1) * (3 * s * n) + 1 ∧
      (buildTwoDimNodeTimed s depth runs).steps ≤ (depth + 1) * (500 * s * n * G) + 1 := by
    by_cases hne : runs = []
    · obtain ⟨h1, h2⟩ := hnd_nil hne
      have hnd_e : nd = .empty := h1
      rw [hnd_e]
      simp only [TwoDimNode.size, TwoDimNode.catalogTree, CatalogTree.totalOrigSize_leaf,
        CatalogTree.numNodes_leaf, List.length_nil]
      omega
    · obtain ⟨h1, h2, h3, h4⟩ := hnd_ne hne
      rw [hlen_runs] at h1 h2 h3 h4
      exact ⟨by omega, h2, by omega, by omega⟩
  obtain ⟨hm_sz, hm_orig, hm_nd, hm_st⟩ := hmetrics
  refine ⟨?_, ?_, ?_⟩
  · -- Space: `ds.size ≤ 34 * (depth + 1) * s * n + 2`
    simp only [TwoDimDominanceDS.size]
    have h1 : (depth + 1) * (18 * s * n) + 4 * ((depth + 1) * (4 * s * n)) =
        34 * (depth + 1) * s * n := by ring
    omega
  · -- Build time: `r.steps ≤ 600 * (depth + 1) * s * n * G + 10`
    have hG_ge1 : 1 ≤ G := le_max_left _ _
    have hcl_le : Nat.clog 2 n ≤ G :=
      le_trans (Nat.clog_mono_right 2 (le_max_right 1 n)) (le_max_right _ _)
    have hsort_le : 2 * n * Nat.clog 2 n ≤ 2 * (depth + 1) * s * n * G := by
      have h1 : 2 * n * Nat.clog 2 n ≤ 2 * n * G := Nat.mul_le_mul_left _ hcl_le
      have h2 : 2 * n * G ≤ 2 * (depth + 1) * s * n * G := by
        calc 2 * n * G = 2 * 1 * 1 * (n * G) := by ring
          _ ≤ 2 * (depth + 1) * s * (n * G) :=
            Nat.mul_le_mul_right _
              (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega))
          _ = 2 * (depth + 1) * s * n * G := by ring
      omega
    have hn_le : n ≤ (depth + 1) * s * n * G := by
      calc n = 1 * 1 * n * 1 := by ring
        _ ≤ (depth + 1) * s * n * G :=
          Nat.mul_le_mul (Nat.mul_le_mul_right n (Nat.mul_le_mul (by omega) (by omega))) hG_ge1
    have hdsn_le : (depth + 1) * (s * n) ≤ (depth + 1) * s * n * G := by
      calc (depth + 1) * (s * n) = (depth + 1) * s * n * 1 := by ring
        _ ≤ (depth + 1) * s * n * G := Nat.mul_le_mul_left _ hG_ge1
    have hA : (depth + 1) * (500 * s * n * G) = 500 * ((depth + 1) * s * n * G) := by ring
    have hB : 16 * ((depth + 1) * (4 * s * n)) = 64 * ((depth + 1) * (s * n)) := by ring
    have hC : 3 * ((depth + 1) * (3 * s * n)) = 9 * ((depth + 1) * (s * n)) := by ring
    have hD : 600 * (depth + 1) * s * n * G = 600 * ((depth + 1) * s * n * G) := by ring
    have hE2 : 2 * (depth + 1) * s * n * G = 2 * ((depth + 1) * s * n * G) := by ring
    have hsort_st' : (mergeSortTimed (fun p : ColoredPoint 2 φ α W ↦ p.coord 0) P).steps ≤
        2 * n * Nat.clog 2 n + max 1 n := hsort_st
    rw [hlen_sorted] at hgrp_st
    omega
  · -- Query correctness and time bound!
    intro q
    simp only [TwoDimDominanceDS.query]
    obtain ⟨hloc_pos, hloc_st⟩ := hc_loc (q.corner 1)
    have hK_bound : ∀ S : PointSet 2 φ α W, (∀ p ∈ S, p ∈ flattenRuns runs) →
        outputComplexity S q.contains ≤ outputComplexity P q.contains := by
      intro S hS
      apply outputComplexity_le_of_subset hzero
      intro p hp hq
      exact ⟨hsort_perm.subset (hgrp_flat ▸ hS p hp), hq⟩
    obtain ⟨hv_w, htot_w, hst_w⟩ :=
      hnd_q q (CascadedTree.buildTimed nd.catalogTree).val.root
        ((CascadedTree.buildTimed nd.catalogTree).val.locateRoot (q.corner 1)).val
        (ColorAcc.empty φ W) (outputComplexity P q.contains)
        hc_val hloc_pos (ColorAcc.valid_empty φ W) hK_bound
    have htot_P : ∀ c,
        (queryTwoDimNode nd (CascadedTree.buildTimed nd.catalogTree).val.root
          ((CascadedTree.buildTimed nd.catalogTree).val.locateRoot (q.corner 1)).val q
          (ColorAcc.empty φ W)).val.totals c = colorWeight P q.contains c := by
      intro c
      rw [htot_w c]
      simp only [ColorAcc.totals_empty, zero_add, hgrp_flat]
      exact colorWeight_perm hsort_perm q.contains c
    obtain ⟨hcorr, hrep_st⟩ := ColorAcc.report_correct hv_w htot_P
    have hcl_loc : Nat.clog 2 (nd.catalogTree.totalOrigSize + 1) ≤
        Nat.clog 2 (4 * (depth + 1) * s * n + 1) := by
      apply Nat.clog_mono_right 2
      have : (depth + 1) * (4 * s * n) = 4 * (depth + 1) * s * n := by ring
      omega
    refine ⟨hcorr, ?_⟩
    omega

/-- Helper: for `2 ≤ s ≤ n`, `clog 2 (4 * (clog s n + 1) * s * n + 1) ≤ 3 * clog 2 n + 5`. -/
public theorem clog_totalOrig_le {s n : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) :
    Nat.clog 2 (4 * (Nat.clog s n + 1) * s * n + 1) ≤ 3 * Nat.clog 2 n + 5 := by
  have hn2 : 2 ≤ n := le_trans hs hsn
  have hcl_s_le : Nat.clog s n ≤ n := by
    have h2 : n ≤ 2 ^ n := le_of_lt Nat.lt_two_pow_self
    have hs_pow : 2 ^ n ≤ s ^ n := Nat.pow_le_pow_left hs n
    exact (Nat.clog_le_iff_le_pow (by omega : 1 < s)).mpr (le_trans h2 hs_pow)
  have hbound : 4 * (Nat.clog s n + 1) * s * n + 1 ≤ 16 * n ^ 3 := by
    have h1 : Nat.clog s n + 1 ≤ 2 * n := by omega
    have h2 : 4 * (Nat.clog s n + 1) * s * n ≤ 4 * (2 * n) * n * n :=
      Nat.mul_le_mul_right n (Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) hsn)
    have h3 : 4 * (2 * n) * n * n = 8 * n ^ 3 := by ring
    have h4 : 1 ≤ 8 * n ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hpow : 16 * n ^ 3 ≤ 2 ^ (3 * Nat.clog 2 n + 5) := by
    have hnp : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
    have hnp3 : n ^ 3 ≤ (2 ^ Nat.clog 2 n) ^ 3 := Nat.pow_le_pow_left hnp 3
    calc 16 * n ^ 3 ≤ 16 * (2 ^ Nat.clog 2 n) ^ 3 := Nat.mul_le_mul_left 16 hnp3
      _ = 2 ^ 4 * 2 ^ (3 * Nat.clog 2 n) := by rw [← pow_mul, mul_comm (Nat.clog 2 n) 3]; ring
      _ = 2 ^ (3 * Nat.clog 2 n + 4) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ (3 * Nat.clog 2 n + 5) := Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.clog_le_iff_le_pow (by decide)).mpr (le_trans hbound hpow)

/-- **Lemma `lem:2d_dominance` (weighted/general-order version)** (`main.tex:367-451`):
For any set `P` of `n` colored weighted points in `α²` (zero-sum-free `W`) and parameter
`2 ≤ s ≤ n`, `TwoDimDominanceDS.buildTimed s P` constructs in `O(n s log n log_s n)` steps a
data structure of size `O(n s log_s n)` answering every 2D dominance query in
`O(log n + k log_s n)` steps. -/
public theorem lemma_2d_dominance_weighted {φ : ℕ} {α W : Type*} [LinearOrder α]
    [AddCommMonoid W] [DecidableEq W]
    (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    (P : PointSet 2 φ α W) (s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ P.length) :
    let r := TwoDimDominanceDS.buildTimed s P
    let ds := r.val
    (ds.size : ℝ) ≤ 104 * (P.length : ℝ) * (s : ℝ) * logBase s P.length ∧
      (r.steps : ℝ) ≤
        3700 * (P.length : ℝ) * (s : ℝ) * logBase 2 P.length * logBase s P.length ∧
      ∀ q : DominanceQuery 2 α,
        let res := ds.query q
        let k := outputComplexity P q.contains
        CorrectReport P q.contains res.val ∧
        (res.steps : ℝ) ≤ 40 * logBase 2 P.length + 7 * (k : ℝ) * logBase s P.length := by
  have hn2 : 2 ≤ P.length := le_trans hs hsn
  have hmax_n : max 1 P.length = P.length := max_eq_right (by omega)
  have hclog2_ge1 : 1 ≤ Nat.clog 2 P.length := by
    have h1 := Nat.clog_mono_right 2 hn2
    have h2 : Nat.clog 2 2 = 1 := by decide
    omega
  have hmax_G : max 1 (Nat.clog 2 P.length) = Nat.clog 2 P.length := max_eq_right hclog2_ge1
  obtain ⟨hsz, hst, hq⟩ := TwoDimDominanceDS.buildTimed_spec hzero s hs P
  rw [hmax_n] at hsz hst hq
  rw [hmax_G] at hst
  obtain ⟨hlog_s_ge1, hclog_s_le⟩ := nat_clog_le_two_mul_logBase hs hsn
  obtain ⟨hlog_2_ge1, hclog_2_le⟩ := nat_clog_le_two_mul_logBase (le_refl 2) hn2
  rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num] at hlog_2_ge1 hclog_2_le
  have hprod_le := clog_mul_clog_le_four_logBase_two hs hsn
  have hclog_s_le_2 : Nat.clog s P.length ≤ Nat.clog 2 P.length :=
    Nat.clog_anti_left (by decide) hs
  have hns_ge4 : (4 : ℝ) ≤ (P.length : ℝ) * (s : ℝ) := by
    exact_mod_cast (show 4 ≤ P.length * s by nlinarith)
  have hd1_le : ((Nat.clog s P.length + 1 : ℕ) : ℝ) ≤ 3 * logBase s P.length := by
    push_cast; linarith
  refine ⟨?_, ?_, ?_⟩
  · have hmul : (34 * ((Nat.clog s P.length + 1 : ℕ) : ℝ)) * ((P.length : ℝ) * (s : ℝ)) ≤
        (34 * (3 * logBase s P.length)) * ((P.length : ℝ) * (s : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2_le : (2 : ℝ) ≤ 2 * (P.length : ℝ) * (s : ℝ) * logBase s P.length := by nlinarith
    have hcast : ((34 * (Nat.clog s P.length + 1) * s * P.length + 2 : ℕ) : ℝ) =
        (34 * ((Nat.clog s P.length + 1 : ℕ) : ℝ)) * ((P.length : ℝ) * (s : ℝ)) + 2 := by
      push_cast; ring
    have hszR' : ((TwoDimDominanceDS.buildTimed s P).val.size : ℝ) ≤
        ((34 * (Nat.clog s P.length + 1) * s * P.length + 2 : ℕ) : ℝ) := by exact_mod_cast hsz
    linarith
  · have hstR : ((TwoDimDominanceDS.buildTimed s P).steps : ℝ) ≤
        ((600 * (Nat.clog s P.length + 1) * s * P.length * Nat.clog 2 P.length + 10 : ℕ) : ℝ) := by
      exact_mod_cast hst
    have hcast : ((600 * (Nat.clog s P.length + 1) * s * P.length *
        Nat.clog 2 P.length + 10 : ℕ) : ℝ) =
        600 * ((Nat.clog s P.length + 1 : ℕ) : ℝ) * (Nat.clog 2 P.length : ℝ) *
          ((P.length : ℝ) * (s : ℝ)) + 10 := by push_cast; ring
    have hprod_logs : ((Nat.clog s P.length + 1 : ℕ) : ℝ) * (Nat.clog 2 P.length : ℝ) ≤
        (3 * logBase s P.length) * (2 * logBase 2 P.length) :=
      mul_le_mul hd1_le hclog_2_le (Nat.cast_nonneg _) (by linarith)
    have hmul : 600 * (((Nat.clog s P.length + 1 : ℕ) : ℝ) * (Nat.clog 2 P.length : ℝ)) *
        ((P.length : ℝ) * (s : ℝ)) ≤
        600 * ((3 * logBase s P.length) * (2 * logBase 2 P.length)) * ((P.length : ℝ) * (s : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_logs (by norm_num))
        (by positivity)
    have h10_le : (10 : ℝ) ≤
        100 * (P.length : ℝ) * (s : ℝ) * logBase 2 P.length * logBase s P.length := by
      have h1 : (4 : ℝ) ≤ (P.length : ℝ) * (s : ℝ) * logBase 2 P.length := by nlinarith
      nlinarith
    linarith
  · intro q
    obtain ⟨hcorr, hq_st⟩ := hq q
    refine ⟨hcorr, ?_⟩
    set k := outputComplexity P q.contains
    have hloc_le := clog_totalOrig_le hs hsn
    have hq_st' : ((TwoDimDominanceDS.buildTimed s P).val.query q).steps ≤
        (3 * Nat.clog 2 P.length + 5) + (Nat.clog s P.length + 1) * (2 * k + 5) +
          Nat.clog s P.length * (2 * (Nat.clog 2 s + 1)) + k + 2 := by omega
    have hqR : (((TwoDimDominanceDS.buildTimed s P).val.query q).steps : ℝ) ≤
        3 * (Nat.clog 2 P.length : ℝ) + 5 +
          ((Nat.clog s P.length : ℝ) + 1) * (2 * (k : ℝ) + 5) +
          2 * ((Nat.clog s P.length * Nat.clog 2 s : ℕ) : ℝ) +
          2 * (Nat.clog s P.length : ℝ) + (k : ℝ) + 2 := by
      have hR : (((TwoDimDominanceDS.buildTimed s P).val.query q).steps : ℝ) ≤
          (((3 * Nat.clog 2 P.length + 5) + (Nat.clog s P.length + 1) * (2 * k + 5) +
            Nat.clog s P.length * (2 * (Nat.clog 2 s + 1)) + k + 2 : ℕ) : ℝ) := by
        exact_mod_cast hq_st'
      push_cast at hR ⊢; linarith
    have hcs_le_c2 : (Nat.clog s P.length : ℝ) ≤ (Nat.clog 2 P.length : ℝ) := by
      exact_mod_cast hclog_s_le_2
    have hk_term : ((Nat.clog s P.length : ℝ) + 1) * (2 * (k : ℝ)) + (k : ℝ) ≤
        7 * (k : ℝ) * logBase s P.length := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : (Nat.clog s P.length : ℝ) + 1 ≤ 3 * logBase s P.length := by linarith
      nlinarith
    linarith

/-- **Lemma `lem:2d_dominance`** (`main.tex:367-373`, unweighted `ℝ²` color frequency reporting):
Let `P` be a set of `n` colored points in `ℝ²` and `2 ≤ s ≤ n`. In `O(n s log n log_s n)` time we
can construct a data structure of size `O(n s log_s n)` answering dominance frequency reporting
queries in `O(log n + k log_s n)` time. -/
public theorem lemma_2d_dominance {φ : ℕ} (P : PointSet 2 φ ℝ ℕ) (s : ℕ)
    (hs : 2 ≤ s) (hsn : s ≤ P.length) :
    let r := TwoDimDominanceDS.buildTimed s P
    let ds := r.val
    (ds.size : ℝ) ≤ 104 * (P.length : ℝ) * (s : ℝ) * logBase s P.length ∧
      (r.steps : ℝ) ≤
        3700 * (P.length : ℝ) * (s : ℝ) * logBase 2 P.length * logBase s P.length ∧
      ∀ q : DominanceQuery 2 ℝ,
        let res := ds.query q
        let k := outputComplexity P q.contains
        CorrectReport P q.contains res.val ∧
        (res.steps : ℝ) ≤ 40 * logBase 2 P.length + 7 * (k : ℝ) * logBase s P.length :=
  lemma_2d_dominance_weighted (fun _ _ hab ↦ Nat.add_eq_zero_iff.mp hab) P s hs hsn

end Papers.arxiv_2603_11898
