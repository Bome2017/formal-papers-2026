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

public import Papers.arxiv_2603_11898.HiveGraphCore

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 1D Dominance Color Frequency Reporting via Chazelle's Hive Graph

Completes the bottom-to-top sweep construction of Chazelle's (1986) hive graph
(`HiveGraph.buildTimed`) and proves Lemma `lem:1d_dominance_fc` (`main.tex:341-363`) for both
weighted and unweighted 1D dominance color frequency reporting under standard Lean axioms.

## Main definitions

* `hiveSweepStep`, `hiveSweepLoop`, `HiveGraph.buildTimed`: `O(m log m)` sweep construction.
* `OneDimDominanceDS`, `OneDimDominanceDS.buildTimed`, `OneDimDominanceDS.queryFromEntry`,
  `OneDimDominanceDS.query`.

## Main results

* `HiveGraph.buildTimed_spec`: `O(m)` space, `O(m log m)` build time, and exact `O(k)` walk
  correctness after one binary search.
* `lemma_1d_dominance_fc_weighted`, `lemma_1d_dominance_fc`: Lemma `lem:1d_dominance_fc`.
-/

public section

namespace Papers.arxiv_2603_11898

/-- Build the list of bottom intervals for a ray of rank `rk` and left endpoint `xLeft`
given the extracted walls `hitWalls` and the pointer `belowPtr` immediately left of `rk`. -/
private def makeBottomIntervals {α : Type*} (rk : ℕ) (xLeft : α) (belowPtr : Option ℕ) :
    List (ActiveWall α) → List (ActiveWall α)
  | w :: rest => if w.rank = rk then w :: rest else ⟨rk, xLeft, belowPtr⟩ :: w :: rest
  | [] => [⟨rk, xLeft, belowPtr⟩]

/-- Process one ray during the bottom-to-top hive-graph sweep: locate the wall strictly left of
`rk`, extract all active walls with rank `≥ rk`, pair consecutive bottom intervals into new hive
nodes, and reinsert the promoted active walls. -/
public def hiveSweepStep {α β : Type*} (d : ℕ) (rayIdx : ℕ)
    (ray : HStripRay α β) (rk : ℕ)
    (nodes : Array (HiveNode α β)) (wt : WallTree α) :
    Timed (Array (HiveNode α β) × WallTree α) :=
  let rPred := wt.pred d 0 rk
  let rExt := wt.extractFrom d 0 rk
  let belowPtr : Option ℕ := rPred.val.bind ActiveWall.ptr
  let bottomIntervals : List (ActiveWall α) :=
    makeBottomIntervals rk ray.xLeft belowPtr rExt.val.1
  let rPair := pairBottomIntervals rayIdx ray.yVal ray.payload nodes bottomIntervals
  let rIns := WallTree.insertList d 0 rPair.val.2 rExt.val.2
  ⟨(rPair.val.1, rIns.val), rPred.steps + rExt.steps + rPair.steps + rIns.steps⟩

/-- Run the bottom-to-top sweep over `yVal`-sorted rays, looking up each ray's `xLeft` rank
in `rankBST`. -/
public def hiveSweepLoop {α β : Type*} [LinearOrder α] (d : ℕ)
    (rankBST : BalancedBST α ℕ) :
    ℕ → List (HStripRay α β) → Array (HiveNode α β) → WallTree α →
      Timed (Array (HiveNode α β) × WallTree α)
  | _, [], nodes, wt => ⟨(nodes, wt), 1⟩
  | idx, ray :: rest, nodes, wt =>
    let rRk := rankBST.predSearch ray.xLeft
    let rk := (rRk.val.map Prod.snd).getD 0
    let rStep := hiveSweepStep d idx ray rk nodes wt
    let rRest := hiveSweepLoop d rankBST (idx + 1) rest rStep.val.1 rStep.val.2
    ⟨rRest.val, rRk.steps + rStep.steps + rRest.steps⟩

/-- Build Chazelle's hive graph from an arbitrary list of `m` rightward horizontal rays in
`O(m log m)` steps and `O(m)` space. -/
public def HiveGraph.buildTimed {α β : Type*} [LinearOrder α]
    (rays : List (HStripRay α β)) : Timed (HiveGraph α β) :=
  let rSortY := mergeSortTimed HStripRay.yVal rays
  let rSortX := mergeSortTimed id (rays.map HStripRay.xLeft)
  let rUniqX := dedupSortedTimed rSortX.val
  let indexedX := indexList 0 rUniqX.val
  let rRankBST := BalancedBST.ofSortedList indexedX
  let d := Nat.clog 2 (max 1 rUniqX.val.length)
  let rEmpty := WallTree.empty α d
  let rSweep := hiveSweepLoop d rRankBST.val 0 rSortY.val #[] rEmpty.val
  let topCat : List (α × Option ℕ) := rSweep.val.2.toList.map fun w ↦ (w.x, w.ptr)
  let rTopBST := BalancedBST.ofSortedList topCat
  let hg : HiveGraph α β := ⟨rSweep.val.1, topCat, rTopBST.val⟩
  ⟨hg, rSortY.steps + rSortX.steps + rUniqX.steps + rRankBST.steps +
    rEmpty.steps + rSweep.steps + rTopBST.steps + 2 * rays.length + 1⟩

/-- Sweep invariant maintained across rays processed in increasing `yVal` order. -/
private structure SweepInv {α β : Type*} [LinearOrder α] (d : ℕ)
    (rankOf : α → ℕ) (seen : List (HStripRay α β))
    (nodes : Array (HiveNode α β)) (wt : WallTree α) : Prop where
  wt_valid : wt.Valid d 0
  nodes_valid : HiveNodesValid nodes
  wall_rank_eq : ∀ w ∈ wt.toList, w.rank = rankOf w.x
  wall_x_sorted : wt.toList.Pairwise (fun a b ↦ a.x < b.x)
  wall_ptr_lt : ∀ w ∈ wt.toList, ∀ j, w.ptr = some j → j < nodes.size
  trace_correct : ∀ q : α,
    let ptr := wallListLookup wt.toList q
    (HiveGraph.traceFull nodes q nodes.size ptr).map (fun t ↦ (t.2.1, t.2.2)) =
      ((seen.filter fun r ↦ decide (r.xLeft ≤ q)).reverse).map fun r ↦ (r.yVal, r.payload)

/-- One step of `hiveSweepStep` preserves `SweepInv` and obeys our exact 1-line telescoping
potential inequality `newNodes + wt'.length ≤ wt.length + 2` and step bound! -/
private theorem hiveSweepStep_spec {α β : Type*} [LinearOrder α] (d : ℕ)
    (rankOf : α → ℕ)
    (seen : List (HStripRay α β)) (ray : HStripRay α β)
    (nodes : Array (HiveNode α β)) (wt : WallTree α)
    (hinv : SweepInv d rankOf seen nodes wt)
    (hrk_lt : rankOf ray.xLeft < 2 ^ d)
    (hrk_ord : ∀ w ∈ wt.toList, w.x < ray.xLeft ↔ w.rank < rankOf ray.xLeft)
    (hrk_eq : ∀ w ∈ wt.toList, w.x = ray.xLeft ↔ w.rank = rankOf ray.xLeft) :
    let r := hiveSweepStep d seen.length ray (rankOf ray.xLeft) nodes wt
    SweepInv d rankOf (seen ++ [ray]) r.val.1 r.val.2 ∧
      (r.val.1.size - nodes.size) + r.val.2.toList.length ≤ wt.toList.length + 2 ∧
      r.val.1.size ≥ nodes.size ∧
      r.steps ≤ (3 * (wt.toList.length - r.val.2.toList.length + 2) +
        4 * (r.val.1.size - nodes.size) + 8) * (d + 1) := by
  unfold hiveSweepStep
  set rk := rankOf ray.xLeft
  obtain ⟨hpred_val, hpred_st, _⟩ := WallTree.pred_spec rk hinv.wt_valid
  obtain ⟨hwt_rem_val, hext_eq, hrem_eq, hext_st⟩ := WallTree.extractFrom_spec rk hinv.wt_valid
  set leftWalls := wt.toList.filter fun u ↦ decide (u.rank < rk)
  set hitWalls := wt.toList.filter fun u ↦ decide (rk ≤ u.rank)
  have hwt_split : wt.toList = leftWalls ++ hitWalls := by
    have haux : ∀ xs : List (ActiveWall α),
        xs.Pairwise (fun a b ↦ a.rank < b.rank) →
        xs = (xs.filter fun u ↦ decide (u.rank < rk)) ++
          (xs.filter fun u ↦ decide (rk ≤ u.rank)) := by
      intro xs hpw
      induction xs with
      | nil => simp
      | cons u rest ih =>
        rw [List.pairwise_cons] at hpw
        by_cases hlt : u.rank < rk
        · have hnot : ¬ (rk ≤ u.rank) := not_le.mpr hlt
          rw [List.filter_cons, List.filter_cons]
          simp only [decide_eq_true hlt, decide_eq_false hnot, ↓reduceIte, Bool.false_eq_true,
            List.cons_append]
          exact congrArg (List.cons u) (ih hpw.2)
        · have hge : rk ≤ u.rank := le_of_not_gt hlt
          have hall_ge : ∀ v ∈ rest, rk ≤ v.rank :=
            fun v hv ↦ le_trans hge (le_of_lt (hpw.1 v hv))
          have hnil : (rest.filter fun v ↦ decide (v.rank < rk)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro v hv; simp [not_lt.mpr (hall_ge v hv)]
          have hall : (rest.filter fun v ↦ decide (rk ≤ v.rank)) = rest := by
            rw [List.filter_eq_self]
            intro v hv; exact decide_eq_true (hall_ge v hv)
          rw [List.filter_cons, List.filter_cons]
          simp [hlt, hge, hnil, hall]
    exact haux wt.toList (WallTree.toList_pairwise_rank hinv.wt_valid)
  have hlen_split : wt.toList.length = leftWalls.length + hitWalls.length := by
    rw [hwt_split, List.length_append]
  set belowPtr : Option ℕ := (wt.pred d 0 rk).val.bind ActiveWall.ptr
  set bottomIntervals : List (ActiveWall α) :=
    makeBottomIntervals rk ray.xLeft belowPtr (wt.extractFrom d 0 rk).val.1
  -- Properties of `bottomIntervals`
  have hbot_nonempty : bottomIntervals ≠ [] := by
    simp only [bottomIntervals]
    cases (wt.extractFrom d 0 rk).val.1 with
    | nil => simp [makeBottomIntervals]
    | cons w rest => simp only [makeBottomIntervals]; split_ifs <;> simp
  have hbot_len : bottomIntervals.length ≤ hitWalls.length + 1 := by
    simp only [bottomIntervals, hext_eq]
    cases hitWalls with
    | nil => simp [makeBottomIntervals]
    | cons w rest => simp only [makeBottomIntervals]; split_ifs <;> simp
  have hbot_rk_ge : ∀ w ∈ bottomIntervals, rk ≤ w.rank ∧ w.rank < 2 ^ d := by
    intro w hw
    simp only [bottomIntervals, hext_eq] at hw
    cases hhw : hitWalls with
    | nil =>
      rw [hhw] at hw
      simp only [makeBottomIntervals, List.mem_singleton] at hw
      subst hw
      exact ⟨le_rfl, hrk_lt⟩
    | cons w₀ tl =>
      rw [hhw, makeBottomIntervals] at hw
      split_ifs at hw with heq
      · have hmem : w ∈ hitWalls := by rw [hhw]; exact hw
        have hmf := List.mem_filter.mp hmem
        exact ⟨of_decide_eq_true hmf.2,
          by simpa using (WallTree.mem_toList_rank_bounds hinv.wt_valid w hmf.1).2⟩
      · rcases List.mem_cons.mp hw with rfl | htl
        · exact ⟨le_rfl, hrk_lt⟩
        · have hmem : w ∈ hitWalls := by rw [hhw]; exact htl
          have hmf := List.mem_filter.mp hmem
          exact ⟨of_decide_eq_true hmf.2,
            by simpa using (WallTree.mem_toList_rank_bounds hinv.wt_valid w hmf.1).2⟩
  have hbot_pw_rk : bottomIntervals.Pairwise (fun a b ↦ a.rank < b.rank) := by
    have hpw_hit : hitWalls.Pairwise (fun a b ↦ a.rank < b.rank) :=
      (WallTree.toList_pairwise_rank hinv.wt_valid).filter _
    simp only [bottomIntervals, hext_eq]
    cases hhw : hitWalls with
    | nil => simp [makeBottomIntervals]
    | cons w₀ tl =>
      rw [hhw] at hpw_hit
      rw [makeBottomIntervals]
      split_ifs with heq
      · exact hpw_hit
      · rw [List.pairwise_cons]
        refine ⟨?_, hpw_hit⟩
        have hge0 : rk ≤ w₀.rank :=
          of_decide_eq_true (List.mem_filter.mp (show w₀ ∈ hitWalls by
            rw [hhw]; exact List.mem_cons_self)).2
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hbtl
        · exact lt_of_le_of_ne hge0 (Ne.symm heq)
        · exact lt_of_le_of_lt hge0 ((List.pairwise_cons.mp hpw_hit).1 b hbtl)
  have hbot_pw_x : bottomIntervals.Pairwise (fun a b ↦ a.x < b.x) := by
    have hpw_hit_x : hitWalls.Pairwise (fun a b ↦ a.x < b.x) := hinv.wall_x_sorted.filter _
    simp only [bottomIntervals, hext_eq]
    cases hhw : hitWalls with
    | nil => simp [makeBottomIntervals]
    | cons w₀ tl =>
      rw [hhw] at hpw_hit_x
      rw [makeBottomIntervals]
      split_ifs with heq
      · exact hpw_hit_x
      · rw [List.pairwise_cons]
        refine ⟨?_, hpw_hit_x⟩
        intro b hb
        have hmem : b ∈ hitWalls := by rw [hhw]; exact hb
        have hwt_mem : b ∈ wt.toList := (List.mem_filter.mp hmem).1
        have hge : rk ≤ b.rank := of_decide_eq_true (List.mem_filter.mp hmem).2
        have hne : b.rank ≠ rk := by
          rcases List.mem_cons.mp hb with rfl | hbtl
          · exact heq
          · have hpw_hit : hitWalls.Pairwise (fun a b ↦ a.rank < b.rank) :=
              (WallTree.toList_pairwise_rank hinv.wt_valid).filter _
            rw [hhw, List.pairwise_cons] at hpw_hit
            have hlt := hpw_hit.1 b hbtl
            have hge0 : rk ≤ w₀.rank :=
              of_decide_eq_true (List.mem_filter.mp (show w₀ ∈ hitWalls by
                rw [hhw]; exact List.mem_cons_self)).2
            omega
        have hnot_lt : ¬ (b.x < ray.xLeft) := fun hlt ↦
          not_lt_of_ge hge ((hrk_ord b hwt_mem).mp hlt)
        have hnot_eq : b.x ≠ ray.xLeft := fun heqx ↦ hne ((hrk_eq b hwt_mem).mp heqx)
        exact lt_of_le_of_ne (le_of_not_gt hnot_lt) (Ne.symm hnot_eq)
  have hbot_ptr_lt : ∀ w ∈ bottomIntervals, ∀ j, w.ptr = some j → j < nodes.size := by
    intro w hw j hj
    have hbelow_lt : ∀ j', belowPtr = some j' → j' < nodes.size := by
      intro j' hj'
      simp only [belowPtr, hpred_val] at hj'
      cases hlast : leftWalls.getLast? with
      | none => simp [hlast] at hj'
      | some u =>
        rw [hlast] at hj'
        have hu : u ∈ leftWalls := List.mem_of_getLast? hlast
        exact hinv.wall_ptr_lt u (List.mem_filter.mp hu).1 j' hj'
    simp only [bottomIntervals, hext_eq] at hw
    cases hhw : hitWalls with
    | nil =>
      rw [hhw, makeBottomIntervals] at hw
      simp only [List.mem_singleton] at hw
      subst hw
      exact hbelow_lt j hj
    | cons w₀ tl =>
      rw [hhw, makeBottomIntervals] at hw
      split_ifs at hw
      · exact hinv.wall_ptr_lt w (List.mem_filter.mp (show w ∈ hitWalls by
          rw [hhw]; exact hw)).1 j hj
      · rcases List.mem_cons.mp hw with rfl | htl
        · exact hbelow_lt j hj
        · exact hinv.wall_ptr_lt w (List.mem_filter.mp (show w ∈ hitWalls by
            rw [hhw]; exact htl)).1 j hj
  -- Crucial lookup equivalence for `q ≥ ray.xLeft`: `bottomIntervals` matches `wt.toList`
  have hbot_head_x : bottomIntervals.head?.map ActiveWall.x = some ray.xLeft := by
    simp only [bottomIntervals, hext_eq]
    cases hhw : hitWalls with
    | nil => simp [makeBottomIntervals]
    | cons w₀ tl =>
      rw [makeBottomIntervals]
      split_ifs with heq
      · have hw₀_mem : w₀ ∈ wt.toList :=
          (List.mem_filter.mp (show w₀ ∈ hitWalls by rw [hhw]; exact List.mem_cons_self)).1
        simp [(hrk_eq w₀ hw₀_mem).mpr heq]
      · simp
  have hbot_lookup : ∀ q : α, ray.xLeft ≤ q →
      wallListLookup bottomIntervals q = wallListLookup wt.toList q := by
    intro q hxq
    have hleft_all_le : (leftWalls.filter fun u ↦ decide (u.x ≤ q)) = leftWalls := by
      rw [List.filter_eq_self]
      intro u hu
      have hmf := List.mem_filter.mp hu
      have hlt : u.x < ray.xLeft := (hrk_ord u hmf.1).mpr (of_decide_eq_true hmf.2)
      exact decide_eq_true (le_trans (le_of_lt hlt) hxq)
    have hwt_lu : wallListLookup wt.toList q =
        ((leftWalls ++ (hitWalls.filter fun u ↦ decide (u.x ≤ q))).getLast?).bind
          ActiveWall.ptr := by
      rw [wallListLookup_eq_getLast, hwt_split, List.filter_append, hleft_all_le]
    rw [hwt_lu]
    simp only [bottomIntervals, hext_eq]
    cases hhw : hitWalls with
    | nil =>
      simp only [makeBottomIntervals, wallListLookup_eq_getLast, List.filter_cons,
        decide_eq_true hxq, ↓reduceIte, List.filter_nil, List.getLast?_singleton, Option.bind_some,
        List.append_nil]
      simp [belowPtr, hpred_val]
    | cons w₀ tl =>
      have hw₀_mem : w₀ ∈ wt.toList :=
        (List.mem_filter.mp (show w₀ ∈ hitWalls by rw [hhw]; exact List.mem_cons_self)).1
      rw [makeBottomIntervals]
      split_ifs with heq
      · have hw₀x : w₀.x = ray.xLeft := (hrk_eq w₀ hw₀_mem).mpr heq
        have hne : ((w₀ :: tl).filter fun u ↦ decide (u.x ≤ q)) ≠ [] := by
          simp [hw₀x, hxq]
        simp [wallListLookup_eq_getLast, List.getLast?_append_of_ne_nil _ hne]
      · by_cases hhit_ne : ((w₀ :: tl).filter fun u ↦ decide (u.x ≤ q)) = []
        · simp only [wallListLookup_eq_getLast, List.filter_cons, decide_eq_true hxq, ↓reduceIte,
            hhit_ne, List.getLast?_singleton, Option.bind_some, List.append_nil]
          simp [belowPtr, hpred_val]
        · rw [wallListLookup_eq_getLast, List.filter_cons]
          simp only [decide_eq_true hxq, ↓reduceIte]
          rw [List.getLast?_cons_of_ne_nil hhit_ne, List.getLast?_append_of_ne_nil _ hhit_ne]
  -- Apply `pairBottomIntervals_spec` and `pairBottomIntervals_bounds`
  set rPair := pairBottomIntervals seen.length ray.yVal ray.payload nodes bottomIntervals
  obtain ⟨hpair_sz, hpair_2, hpair_st, hpair_pres, hpair_mem⟩ :=
    pairBottomIntervals_bounds seen.length ray.yVal ray.payload nodes bottomIntervals
  obtain ⟨hpair_hv, hpair_pwx, hpair_ptr, hpair_head, hpair_q⟩ :=
    pairBottomIntervals_spec seen.length ray.yVal ray.payload bottomIntervals nodes
      hinv.nodes_valid hbot_pw_x hbot_ptr_lt
  have hnew_pw_rk : rPair.val.2.Pairwise (fun a b ↦ a.rank < b.rank) :=
    pairBottomIntervals_pairwise_rank seen.length ray.yVal ray.payload bottomIntervals nodes
      hbot_pw_rk
  have hnew_rk_lt : ∀ w ∈ rPair.val.2, w.rank < 2 ^ d := fun w hw ↦ by
    obtain ⟨u, hu, hrk', _⟩ := hpair_mem w hw
    rw [hrk']; exact (hbot_rk_ge u hu).2
  have hnew_gt_left : ∀ u ∈ (wt.extractFrom d 0 rk).val.2.toList, ∀ w ∈ rPair.val.2,
      u.rank < w.rank := by
    intro u hu w hw
    rw [hrem_eq] at hu
    have hu_lt : u.rank < rk := of_decide_eq_true (List.mem_filter.mp hu).2
    obtain ⟨v, hv, hrk', _⟩ := hpair_mem w hw
    have hv_ge : rk ≤ v.rank := (hbot_rk_ge v hv).1
    omega
  obtain ⟨hins_val, hins_list, hins_st⟩ :=
    WallTree.insertList_append_spec d rPair.val.2 (wt.extractFrom d 0 rk).val.2
      hwt_rem_val hnew_pw_rk hnew_rk_lt hnew_gt_left
  rw [hrem_eq] at hins_list
  -- Now verify `SweepInv` on `(rPair.val.1, rIns.val)`!
  have hwall_rk_eq' : ∀ w ∈ (WallTree.insertList d 0 rPair.val.2
      (wt.extractFrom d 0 rk).val.2).val.toList, w.rank = rankOf w.x := by
    intro w hw
    rw [hins_list, List.mem_append] at hw
    rcases hw with hl | hr
    · exact hinv.wall_rank_eq w (List.mem_filter.mp hl).1
    · obtain ⟨u, hu, hrk', hx'⟩ := hpair_mem w hr
      rw [hrk', hx']
      simp only [bottomIntervals, hext_eq] at hu
      cases hhw : hitWalls with
      | nil =>
        rw [hhw, makeBottomIntervals] at hu; simp only [List.mem_singleton] at hu; subst hu; rfl
      | cons w₀ tl =>
        rw [hhw, makeBottomIntervals] at hu
        split_ifs at hu
        · exact hinv.wall_rank_eq u (List.mem_filter.mp (show u ∈ hitWalls by
            rw [hhw]; exact hu)).1
        · rcases List.mem_cons.mp hu with rfl | htl
          · rfl
          · exact hinv.wall_rank_eq u (List.mem_filter.mp (show u ∈ hitWalls by
              rw [hhw]; exact htl)).1
  have hwall_x_sorted' : (WallTree.insertList d 0 rPair.val.2
      (wt.extractFrom d 0 rk).val.2).val.toList.Pairwise (fun a b ↦ a.x < b.x) := by
    rw [hins_list, List.pairwise_append]
    refine ⟨hinv.wall_x_sorted.filter _, hpair_pwx, fun a ha b hb ↦ ?_⟩
    have ha_mf := List.mem_filter.mp ha
    have ha_lt : a.x < ray.xLeft := (hrk_ord a ha_mf.1).mpr (of_decide_eq_true ha_mf.2)
    obtain ⟨u, hu, _, hbx⟩ := hpair_mem b hb
    rw [hbx]
    have hu_ge : ray.xLeft ≤ u.x := by
      cases hbi : bottomIntervals with
      | nil => exact absurd hbi hbot_nonempty
      | cons b₀ btl =>
        have hb₀ : b₀.x = ray.xLeft := by
          rw [hbi] at hbot_head_x
          simpa using hbot_head_x
        rw [hbi] at hu hbot_pw_x
        rcases List.mem_cons.mp hu with rfl | hbtl
        · exact le_of_eq hb₀.symm
        · exact le_of_lt (hb₀ ▸ (List.pairwise_cons.mp hbot_pw_x).1 u hbtl)
    exact lt_of_lt_of_le ha_lt hu_ge
  have hwall_ptr_lt' : ∀ w ∈ (WallTree.insertList d 0 rPair.val.2
      (wt.extractFrom d 0 rk).val.2).val.toList, ∀ j, w.ptr = some j → j < rPair.val.1.size := by
    intro w hw j hj
    rw [hins_list, List.mem_append] at hw
    rcases hw with hl | hr
    · have h1 := hinv.wall_ptr_lt w (List.mem_filter.mp hl).1 j hj
      have hsz : rPair.val.1.size = nodes.size + rPair.val.2.length := hpair_sz
      omega
    · exact hpair_ptr w hr j hj
  have htrace' : ∀ q : α,
      (HiveGraph.traceFull rPair.val.1 q rPair.val.1.size
          (wallListLookup (WallTree.insertList d 0 rPair.val.2
            (wt.extractFrom d 0 rk).val.2).val.toList q)).map (fun t ↦ (t.2.1, t.2.2)) =
        (((seen ++ [ray]).filter fun r ↦ decide (r.xLeft ≤ q)).reverse).map
          fun r ↦ (r.yVal, r.payload) := by
    intro q
    rw [hins_list]
    by_cases hxq : ray.xLeft ≤ q
    · -- `ray` IS hit at `q`!
      have hex_bot : ∃ w ∈ bottomIntervals, w.x ≤ q := by
        cases hbi : bottomIntervals with
        | nil => exact absurd hbi hbot_nonempty
        | cons b₀ btl =>
          have hb₀ : b₀.x = ray.xLeft := by
            have h1 : (b₀ :: btl).head?.map ActiveWall.x = some ray.xLeft := hbi ▸ hbot_head_x
            simpa using h1
          exact ⟨b₀, List.mem_cons_self, hb₀.symm ▸ hxq⟩
      obtain ⟨idx, nd, hlu_new, hget_new, _, hyv_new, hpl_new, hnxt_new⟩ := hpair_q q hex_bot
      have hne_new : (rPair.val.2.filter fun u ↦ decide (u.x ≤ q)) ≠ [] := by
        intro hnil
        have : wallListLookup rPair.val.2 q = none := by simp [wallListLookup_eq_getLast, hnil]
        rw [this] at hlu_new; cases hlu_new
      have hlu_app : wallListLookup (leftWalls ++ rPair.val.2) q = some idx := by
        rw [wallListLookup_eq_getLast, List.filter_append,
          List.getLast?_append_of_ne_nil _ hne_new]
        exact hlu_new
      rw [hlu_app]
      have hidx_lt : idx < rPair.val.1.size := (Array.getElem?_eq_some_iff.mp hget_new).1
      have hpos : 0 < rPair.val.1.size := by omega
      have hsz_eq : rPair.val.1.size = (rPair.val.1.size - 1) + 1 := by omega
      conv_lhs => rw [hsz_eq]
      rw [traceFull_succ_some _ _ _ _ hget_new]
      simp only [List.map_cons, hyv_new, hpl_new, hnxt_new, hbot_lookup q hxq]
      -- Now relate `traceFull rPair.val.1` on `wallListLookup wt.toList q` back to `nodes`!
      have hold_bound : ∀ j, wallListLookup wt.toList q = some j →
          j < nodes.size ∧ j < rPair.val.1.size - 1 := by
        intro j hj
        rw [wallListLookup_eq_getLast] at hj
        cases hlast : (wt.toList.filter fun u ↦ decide (u.x ≤ q)).getLast? with
        | none => simp [hlast] at hj
        | some u =>
          rw [hlast] at hj
          have hu_lt := hinv.wall_ptr_lt u (List.mem_filter.mp (List.mem_of_getLast? hlast)).1 j hj
          have hpair_ge : 1 ≤ rPair.val.2.length := by
            have := (hpair_head hbot_nonempty).1
            exact List.length_pos_of_ne_nil this
          have hsz : rPair.val.1.size = nodes.size + rPair.val.2.length := hpair_sz
          exact ⟨hu_lt, by omega⟩
      have hcongr := traceFull_congr hinv.nodes_valid hpair_pres q (rPair.val.1.size - 1)
        (wallListLookup wt.toList q) hold_bound
      have hfuel := traceFull_fuel_irrel hinv.nodes_valid q (rPair.val.1.size - 1) nodes.size
        (wallListLookup wt.toList q) fun j hj ↦ ⟨(hold_bound j hj).2, (hold_bound j hj).1⟩
      rw [hcongr, hfuel, hinv.trace_correct q]
      simp [List.filter_append, hxq]
    · -- `ray` is NOT hit at `q` (`q < ray.xLeft`)!
      have hnew_nil : (rPair.val.2.filter fun u ↦ decide (u.x ≤ q)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu
        obtain ⟨v, hv, _, hux⟩ := hpair_mem u hu
        rw [hux]
        have hv_ge : ray.xLeft ≤ v.x := by
          cases hbi : bottomIntervals with
          | nil => exact absurd hbi hbot_nonempty
          | cons b₀ btl =>
            have hb₀ : b₀.x = ray.xLeft := by rw [hbi] at hbot_head_x; simpa using hbot_head_x
            rw [hbi] at hv hbot_pw_x
            rcases List.mem_cons.mp hv with rfl | hbtl
            · exact le_of_eq hb₀.symm
            · exact le_of_lt (hb₀ ▸ (List.pairwise_cons.mp hbot_pw_x).1 v hbtl)
        simp only [decide_eq_true_eq, not_le]
        exact lt_of_lt_of_le (lt_of_not_ge hxq) hv_ge
      have hhit_nil : (hitWalls.filter fun u ↦ decide (u.x ≤ q)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu
        have hmf := List.mem_filter.mp hu
        have hge : ray.xLeft ≤ u.x := by
          by_contra hlt
          exact not_lt_of_ge (of_decide_eq_true hmf.2) ((hrk_ord u hmf.1).mp (lt_of_not_ge hlt))
        simp only [decide_eq_true_eq, not_le]
        exact lt_of_lt_of_le (lt_of_not_ge hxq) hge
      have hlu_eq : wallListLookup (leftWalls ++ rPair.val.2) q = wallListLookup wt.toList q := by
        rw [wallListLookup_eq_getLast, wallListLookup_eq_getLast, hwt_split, List.filter_append,
          List.filter_append, hnew_nil, hhit_nil]
      rw [hlu_eq]
      have hold_bound : ∀ j, wallListLookup wt.toList q = some j →
          j < nodes.size ∧ j < rPair.val.1.size := by
        intro j hj
        rw [wallListLookup_eq_getLast] at hj
        cases hlast : (wt.toList.filter fun u ↦ decide (u.x ≤ q)).getLast? with
        | none => simp [hlast] at hj
        | some u =>
          rw [hlast] at hj
          have hu_lt := hinv.wall_ptr_lt u (List.mem_filter.mp (List.mem_of_getLast? hlast)).1 j hj
          have hsz : rPair.val.1.size = nodes.size + rPair.val.2.length := hpair_sz
          exact ⟨hu_lt, by omega⟩
      rw [traceFull_congr hinv.nodes_valid hpair_pres q rPair.val.1.size _ hold_bound,
        traceFull_fuel_irrel hinv.nodes_valid q rPair.val.1.size nodes.size _
          (fun j hj ↦ ⟨(hold_bound j hj).2, (hold_bound j hj).1⟩),
        hinv.trace_correct q]
      simp [List.filter_append, hxq]
  -- Assemble the telescoping bound and step bound!
  have hlen_new_wt : (WallTree.insertList d 0 rPair.val.2
      (wt.extractFrom d 0 rk).val.2).val.toList.length = leftWalls.length + rPair.val.2.length := by
    rw [hins_list, List.length_append]
  have hsz_eq_pair : rPair.val.1.size = nodes.size + rPair.val.2.length := hpair_sz
  have h2_pair : 2 * rPair.val.2.length ≤ bottomIntervals.length + 1 := hpair_2
  have hst_pair : rPair.steps ≤ bottomIntervals.length + 1 := hpair_st
  change SweepInv d rankOf (seen ++ [ray]) rPair.val.1
      (WallTree.insertList d 0 rPair.val.2 (wt.extractFrom d 0 rk).val.2).val ∧
    (rPair.val.1.size - nodes.size) +
      (WallTree.insertList d 0 rPair.val.2 (wt.extractFrom d 0 rk).val.2).val.toList.length ≤
      wt.toList.length + 2 ∧
    rPair.val.1.size ≥ nodes.size ∧
    (wt.pred d 0 rk).steps + (wt.extractFrom d 0 rk).steps + rPair.steps +
      (WallTree.insertList d 0 rPair.val.2 (wt.extractFrom d 0 rk).val.2).steps ≤
      (3 * (wt.toList.length -
          (WallTree.insertList d 0 rPair.val.2 (wt.extractFrom d 0 rk).val.2).val.toList.length +
          2) +
        4 * (rPair.val.1.size - nodes.size) + 8) * (d + 1)
  refine ⟨⟨hins_val, hpair_hv, hwall_rk_eq', hwall_x_sorted', hwall_ptr_lt', htrace'⟩,
    by omega, by omega, ?_⟩
  have hpred_le : (wt.pred d 0 rk).steps ≤ 3 * (d + 1) := by omega
  have hext_le : (wt.extractFrom d 0 rk).steps ≤ (2 * hitWalls.length + 2) * (d + 1) := by
    rwa [hext_eq] at hext_st
  have hpair_le : rPair.steps ≤ (hitWalls.length + 2) * (d + 1) := by
    have : rPair.steps ≤ hitWalls.length + 2 := by omega
    exact le_trans this (Nat.le_mul_of_pos_right _ (Nat.succ_pos d))
  have hins_le : (WallTree.insertList d 0 rPair.val.2 (wt.extractFrom d 0 rk).val.2).steps ≤
      (rPair.val.2.length + 1) * (d + 1) := by
    have : rPair.val.2.length * (d + 1) + 1 ≤ (rPair.val.2.length + 1) * (d + 1) := by
      rw [Nat.add_mul, one_mul]; omega
    exact le_trans hins_st this
  calc
    (wt.pred d 0 rk).steps + (wt.extractFrom d 0 rk).steps + rPair.steps +
        (WallTree.insertList d 0 rPair.val.2 (wt.extractFrom d 0 rk).val.2).steps
        ≤ 3 * (d + 1) + (2 * hitWalls.length + 2) * (d + 1) +
          (hitWalls.length + 2) * (d + 1) + (rPair.val.2.length + 1) * (d + 1) := by omega
    _ = (3 + (2 * hitWalls.length + 2) + (hitWalls.length + 2) + (rPair.val.2.length + 1)) *
          (d + 1) := by ring
    _ ≤ (3 * (wt.toList.length -
            (WallTree.insertList d 0 rPair.val.2 (wt.extractFrom d 0 rk).val.2).val.toList.length +
            2) + 4 * (rPair.val.1.size - nodes.size) + 8) * (d + 1) :=
          Nat.mul_le_mul_right _ (by omega)

/-- Loop induction for `hiveSweepLoop`: telescopes the potential bound across all remaining rays. -/
private theorem hiveSweepLoop_spec {α β : Type*} [LinearOrder α] (d : ℕ)
    (rankBST : BalancedBST α ℕ) (rankOf : α → ℕ)
    (hrk_ht : rankBST.height ≤ d + 1) :
    ∀ (rest seen : List (HStripRay α β)) (nodes : Array (HiveNode α β)) (wt : WallTree α),
      SweepInv d rankOf seen nodes wt →
      (∀ r ∈ rest, rankOf r.xLeft < 2 ^ d ∧
        (rankBST.predSearch r.xLeft).val = some (r.xLeft, rankOf r.xLeft)) →
      (∀ x ∈ (seen ++ rest).map HStripRay.xLeft, ∀ y ∈ (seen ++ rest).map HStripRay.xLeft,
        x < y ↔ rankOf x < rankOf y) →
      (∀ w ∈ wt.toList, w.x ∈ seen.map HStripRay.xLeft) →
      let res := hiveSweepLoop d rankBST seen.length rest nodes wt
      SweepInv d rankOf (seen ++ rest) res.val.1 res.val.2 ∧
        (res.val.1.size - nodes.size) + res.val.2.toList.length ≤
          wt.toList.length + 2 * rest.length ∧
        res.val.1.size ≥ nodes.size ∧
        res.steps ≤
          (3 * (wt.toList.length + 2 * rest.length) +
            4 * (res.val.1.size - nodes.size) + 16 * rest.length + 1) * (d + 2) := by
  intro rest
  induction rest with
  | nil =>
    intro seen nodes wt hinv _ _ _
    simp only [hiveSweepLoop, List.append_nil, List.length_nil]
    exact ⟨hinv, by omega, le_rfl, by nlinarith⟩
  | cons ray tl ih =>
    intro seen nodes wt hinv hrest_rk hord_all hwt_mem
    have hray_rk := hrest_rk ray (by simp)
    have hord_wt : ∀ w ∈ wt.toList, w.x < ray.xLeft ↔ w.rank < rankOf ray.xLeft := by
      intro w hw
      rw [hinv.wall_rank_eq w hw]
      exact hord_all w.x (by
        have := hwt_mem w hw
        simp only [List.map_append, List.mem_append]; exact Or.inl this)
        ray.xLeft (by simp)
    have heq_wt : ∀ w ∈ wt.toList, w.x = ray.xLeft ↔ w.rank = rankOf ray.xLeft := by
      intro w hw
      have h1 := hord_wt w hw
      have h2 : ray.xLeft < w.x ↔ rankOf ray.xLeft < w.rank := by
        rw [hinv.wall_rank_eq w hw]
        exact hord_all ray.xLeft (by simp) w.x (by
          have := hwt_mem w hw
          simp only [List.map_append, List.mem_append]; exact Or.inl this)
      constructor
      · intro heq
        rw [heq] at h1 h2
        have hn1 : ¬ (w.rank < rankOf ray.xLeft) := fun h ↦ lt_irrefl _ (h1.mpr h)
        have hn2 : ¬ (rankOf ray.xLeft < w.rank) := fun h ↦ lt_irrefl _ (h2.mpr h)
        omega
      · intro heq
        have hn1 : ¬ (w.x < ray.xLeft) := fun h ↦ lt_irrefl _ (heq ▸ h1.mp h)
        have hn2 : ¬ (ray.xLeft < w.x) := fun h ↦ lt_irrefl _ (heq ▸ h2.mp h)
        exact le_antisymm (le_of_not_gt hn2) (le_of_not_gt hn1)
    obtain ⟨hinv1, htel1, hsz1, hst1⟩ :=
      hiveSweepStep_spec d rankOf seen ray nodes wt hinv
        hray_rk.1 hord_wt heq_wt
    set rStep := hiveSweepStep d seen.length ray (rankOf ray.xLeft) nodes wt
    have hwt1_mem : ∀ w ∈ rStep.val.2.toList, w.x ∈ (seen ++ [ray]).map HStripRay.xLeft := by
      intro w hw
      have hmem_step : w.x ∈ wt.toList.map ActiveWall.x ∨ w.x = ray.xLeft := by
        unfold rStep hiveSweepStep at hw
        obtain ⟨_, hext_eq, hrem_eq, _⟩ :=
          WallTree.extractFrom_spec (rankOf ray.xLeft) hinv.wt_valid
        set bPtr := (wt.pred d 0 (rankOf ray.xLeft)).val.bind ActiveWall.ptr
        set bot := makeBottomIntervals (rankOf ray.xLeft) ray.xLeft bPtr
          (wt.extractFrom d 0 (rankOf ray.xLeft)).val.1
        have hbot_in : ∀ u ∈ bot, u.x ∈ wt.toList.map ActiveWall.x ∨ u.x = ray.xLeft := by
          intro u hu
          simp only [bot, hext_eq] at hu
          cases hhw : wt.toList.filter (fun z ↦ decide (rankOf ray.xLeft ≤ z.rank)) with
          | nil =>
            rw [hhw, makeBottomIntervals] at hu
            simp only [List.mem_singleton] at hu; subst hu; exact Or.inr rfl
          | cons w₀ tl' =>
            rw [hhw, makeBottomIntervals] at hu
            split_ifs at hu
            · left
              have : u ∈ wt.toList.filter (fun z ↦ decide (rankOf ray.xLeft ≤ z.rank)) := by
                rw [hhw]; exact hu
              exact List.mem_map.mpr ⟨u, (List.mem_filter.mp this).1, rfl⟩
            · rcases List.mem_cons.mp hu with rfl | htl'
              · exact Or.inr rfl
              · left
                have : u ∈ wt.toList.filter (fun z ↦ decide (rankOf ray.xLeft ≤ z.rank)) := by
                  rw [hhw]; exact htl'
                exact List.mem_map.mpr ⟨u, (List.mem_filter.mp this).1, rfl⟩
        have hpair_m :=
          (pairBottomIntervals_bounds seen.length ray.yVal ray.payload nodes bot).2.2.2.2
        rcases WallTree.mem_insertList_toList d 0 _ _ w hw with hrem_m | hpair_m'
        · left
          rw [hrem_eq] at hrem_m
          exact List.mem_map.mpr ⟨w, (List.mem_filter.mp hrem_m).1, rfl⟩
        · obtain ⟨u, hu, _, hwx⟩ := hpair_m w hpair_m'
          rw [hwx]
          exact hbot_in u hu
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
      rcases hmem_step with h | h
      · rcases List.mem_map.mp h with ⟨u, hu, hux⟩
        rw [← hux]
        exact Or.inl (hwt_mem u hu)
      · exact Or.inr h
    have hord_next : ∀ x ∈ ((seen ++ [ray]) ++ tl).map HStripRay.xLeft,
        ∀ y ∈ ((seen ++ [ray]) ++ tl).map HStripRay.xLeft,
          x < y ↔ rankOf x < rankOf y := by
      simpa [List.append_assoc] using hord_all
    obtain ⟨hinv2, htel2, hsz2, hst2⟩ := ih (seen ++ [ray]) rStep.val.1 rStep.val.2 hinv1
      (fun r hr ↦ hrest_rk r (List.mem_cons_of_mem _ hr)) hord_next hwt1_mem
    have hrk_eq_val : ((rankBST.predSearch ray.xLeft).val.map Prod.snd).getD 0 =
        rankOf ray.xLeft := by
      rw [hray_rk.2]; rfl
    have hrk_st : (rankBST.predSearch ray.xLeft).steps ≤ d + 2 :=
      le_trans (BalancedBST.predSearch_steps_le _ _) (by omega)
    have hlen_next : (seen ++ [ray]).length = seen.length + 1 := by simp
    set rRest := hiveSweepLoop d rankBST (seen ++ [ray]).length tl rStep.val.1 rStep.val.2
    unfold hiveSweepLoop
    simp only [hrk_eq_val, ← hlen_next]
    change SweepInv d rankOf (seen ++ ray :: tl) rRest.val.1 rRest.val.2 ∧
      (rRest.val.1.size - nodes.size) + rRest.val.2.toList.length ≤
        wt.toList.length + 2 * (ray :: tl).length ∧
      rRest.val.1.size ≥ nodes.size ∧
      (rankBST.predSearch ray.xLeft).steps + rStep.steps + rRest.steps ≤
        (3 * (wt.toList.length + 2 * (ray :: tl).length) +
          4 * (rRest.val.1.size - nodes.size) + 16 * (ray :: tl).length + 1) * (d + 2)
    refine ⟨by simpa [List.append_assoc] using hinv2, by simp; omega, by omega, ?_⟩
    have h1 : rStep.steps ≤
        (3 * (wt.toList.length - rStep.val.2.toList.length + 2) +
          4 * (rStep.val.1.size - nodes.size) + 8) * (d + 2) :=
      le_trans hst1 (Nat.mul_le_mul_left _ (by omega))
    simp only [List.length_cons]
    have hmax_wt : (wt.toList.length - rStep.val.2.toList.length) + rStep.val.2.toList.length ≤
        wt.toList.length + 2 := by omega
    have hsz_split :
        (rStep.val.1.size - nodes.size) + (rRest.val.1.size - rStep.val.1.size) =
          rRest.val.1.size - nodes.size := by omega
    calc
      (rankBST.predSearch ray.xLeft).steps + rStep.steps + rRest.steps
          ≤ (d + 2) +
            (3 * (wt.toList.length - rStep.val.2.toList.length + 2) +
              4 * (rStep.val.1.size - nodes.size) + 8) * (d + 2) +
            (3 * (rStep.val.2.toList.length + 2 * tl.length) +
              4 * (rRest.val.1.size - rStep.val.1.size) + 16 * tl.length + 1) * (d + 2) := by
            omega
      _ = (1 + (3 * (wt.toList.length - rStep.val.2.toList.length + 2) +
              4 * (rStep.val.1.size - nodes.size) + 8) +
            (3 * (rStep.val.2.toList.length + 2 * tl.length) +
              4 * (rRest.val.1.size - rStep.val.1.size) + 16 * tl.length + 1)) * (d + 2) := by
            ring
      _ ≤ (3 * (wt.toList.length + 2 * (tl.length + 1)) +
            4 * (rRest.val.1.size - nodes.size) + 16 * (tl.length + 1) + 1) * (d + 2) :=
            Nat.mul_le_mul_right _ (by omega)

/-- Full specification of Chazelle's hive graph (`HiveGraph.buildTimed`):
- Structural size `≤ 6 * rays.length + 1` (`O(m)` space);
- Build time `≤ 40 * rays.length * Nat.clog 2 (max 1 rays.length) + 100 * rays.length + 50`
  (`O(m log m)`);
- `topCatalog` is strictly increasing in `α` with length `≤ 2 * rays.length`;
- For every query `(q, y0)`, `queryFromEntry` starting at the `topCatalog` predecessor of `q`
  reports the exact permutation of payloads of `{r ∈ rays | r.xLeft ≤ q ∧ y0 < r.yVal}` in
  `result.length + 1` steps! -/
public theorem HiveGraph.buildTimed_spec {α β : Type*} [LinearOrder α]
    (rays : List (HStripRay α β)) :
    let r := HiveGraph.buildTimed rays
    let hg := r.val
    hg.size ≤ 6 * rays.length + 1 ∧
      hg.topCatalog.length ≤ 2 * rays.length ∧
      hg.topCatalog.Pairwise (fun a b ↦ a.1 < b.1) ∧
      r.steps ≤ 40 * rays.length * Nat.clog 2 (max 1 rays.length) + 100 * rays.length + 50 ∧
      (∀ q : α, ∀ y0 : WithTop α,
        let entry := ((hg.topCatalog.filter fun p ↦ decide (p.1 ≤ q)).getLast?).bind Prod.snd
        let res := hg.queryFromEntry entry q y0
        res.val.Perm
          ((rays.filter fun ray ↦ decide (ray.xLeft ≤ q ∧ y0 < ray.yVal)).map HStripRay.payload) ∧
        res.steps = res.val.length + 1) ∧
      (∀ q : α, ∀ y0 : WithTop α,
        let res := hg.query q y0
        res.val.Perm
          ((rays.filter fun ray ↦ decide (ray.xLeft ≤ q ∧ y0 < ray.yVal)).map HStripRay.payload) ∧
        res.steps ≤ Nat.clog 2 (2 * rays.length + 1) + res.val.length + 2) := by
  dsimp only [HiveGraph.buildTimed]
  obtain ⟨hpy, hpwy, hsy⟩ := mergeSortTimed_spec HStripRay.yVal rays
  set rSortY := mergeSortTimed HStripRay.yVal rays
  obtain ⟨hpx, hpwx, hsx⟩ := mergeSortTimed_spec id (rays.map HStripRay.xLeft)
  set rSortX := mergeSortTimed id (rays.map HStripRay.xLeft)
  obtain ⟨hpwu, hmemu, hlenu, hsu⟩ := dedupSortedTimed_spec rSortX.val hpwx
  set rUniqX := dedupSortedTimed rSortX.val
  obtain ⟨hidx_len, hidx_pw, hidx_last, hidx_ord⟩ := indexList_spec rUniqX.val 0 hpwu
  set indexedX := indexList 0 rUniqX.val
  obtain ⟨hrb_list, hrb_sz, hrb_ht, hrb_st⟩ := BalancedBST.ofSortedList_spec indexedX
  set rRankBST := BalancedBST.ofSortedList indexedX
  set d := Nat.clog 2 (max 1 rUniqX.val.length)
  obtain ⟨hemp_val, hemp_list, hemp_st⟩ := WallTree.empty_spec α d 0
  set rEmpty := WallTree.empty α d
  have hu_le : rUniqX.val.length ≤ rays.length := by
    have h1 := hpx.length_eq
    simp only [List.length_map] at h1
    omega
  have hd_le : d ≤ Nat.clog 2 (max 1 rays.length) :=
    Nat.clog_mono_right 2 (by omega)
  have hrb_ht_le : rRankBST.val.height ≤ d + 1 := by
    have h1 : indexedX.length + 1 ≤ 2 * max 1 rUniqX.val.length := by omega
    have h2 : Nat.clog 2 (indexedX.length + 1) ≤ Nat.clog 2 (2 * max 1 rUniqX.val.length) :=
      Nat.clog_mono_right 2 h1
    have h3 : Nat.clog 2 (2 * max 1 rUniqX.val.length) ≤ d + 1 := by
      have hpow : max 1 rUniqX.val.length ≤ 2 ^ d := Nat.le_pow_clog (by decide) _
      exact (Nat.clog_le_iff_le_pow (by decide)).mpr (by rw [pow_succ']; omega)
    exact le_trans hrb_ht (le_trans h2 h3)
  -- Define `rankOf x` via `rRankBST.val.predSearch x`
  let rankOf : α → ℕ := fun x ↦ ((rRankBST.val.predSearch x).val.map Prod.snd).getD 0
  have hmem_uniq : ∀ r ∈ rSortY.val, r.xLeft ∈ rUniqX.val := by
    intro r hr
    rw [hmemu]
    exact hpx.symm.subset (List.mem_map.mpr ⟨r, hpy.subset hr, rfl⟩)
  have hrk_spec : ∀ x ∈ rUniqX.val,
      rankOf x < rUniqX.val.length ∧
      (rRankBST.val.predSearch x).val = some (x, rankOf x) ∧
      (x, rankOf x) ∈ indexedX := by
    intro x hx
    obtain ⟨idx, hlt, _, hlast⟩ := hidx_last x hx
    have hpred : (rRankBST.val.predSearch x).val = some (x, idx) := by
      rw [BalancedBST.predSearch_eq_getLast x rRankBST.val (by rw [hrb_list]; exact hidx_pw),
        hrb_list, hlast]
    have hrk_eq : rankOf x = idx := by simp [rankOf, hpred]
    have hmem_idx : (x, idx) ∈ indexedX :=
      (List.mem_filter.mp (List.mem_of_getLast? hlast)).1
    exact ⟨by omega, by rw [hrk_eq]; exact hpred, by rw [hrk_eq]; exact hmem_idx⟩
  have hrk_pow : ∀ r ∈ rSortY.val, rankOf r.xLeft < 2 ^ d ∧
      (rRankBST.val.predSearch r.xLeft).val = some (r.xLeft, rankOf r.xLeft) := by
    intro r hr
    obtain ⟨hlt, hpred, _⟩ := hrk_spec r.xLeft (hmem_uniq r hr)
    have hpow : max 1 rUniqX.val.length ≤ 2 ^ d := Nat.le_pow_clog (by decide) _
    exact ⟨by omega, hpred⟩
  have hord_all : ∀ x ∈ ([] ++ rSortY.val).map HStripRay.xLeft,
      ∀ y ∈ ([] ++ rSortY.val).map HStripRay.xLeft, x < y ↔ rankOf x < rankOf y := by
    intro x hx y hy
    simp only [List.nil_append, List.mem_map] at hx hy
    rcases hx with ⟨rx, hrx, rfl⟩
    rcases hy with ⟨ry, hry, rfl⟩
    have hx_m := (hrk_spec rx.xLeft (hmem_uniq rx hrx)).2.2
    have hy_m := (hrk_spec ry.xLeft (hmem_uniq ry hry)).2.2
    exact hidx_ord _ hx_m _ hy_m
  have hinv0 : SweepInv d rankOf ([] : List (HStripRay α β)) #[] rEmpty.val := by
    refine ⟨hemp_val, HiveNodesValid.empty, by simp [hemp_list], by simp [hemp_list],
      by simp [hemp_list], fun q ↦ ?_⟩
    rw [hemp_list]
    simp [traceFull_none]
  obtain ⟨hinv_end, htel_end, _, hst_end⟩ :=
    hiveSweepLoop_spec d rRankBST.val rankOf hrb_ht_le rSortY.val []
      #[] rEmpty.val hinv0 hrk_pow hord_all (by simp [hemp_list])
  set rSweep := hiveSweepLoop d rRankBST.val 0 rSortY.val #[] rEmpty.val
  set topCat := rSweep.val.2.toList.map fun w ↦ (w.x, w.ptr)
  obtain ⟨htb_list, htb_sz, htb_ht, htb_st⟩ := BalancedBST.ofSortedList_spec topCat
  set rTopBST := BalancedBST.ofSortedList topCat
  have hlen_sy : rSortY.val.length = rays.length := hpy.length_eq
  have hnodes_le : rSweep.val.1.size + rSweep.val.2.toList.length ≤ 2 * rays.length := by
    have h1 := htel_end
    rw [hemp_list, hlen_sy] at h1
    simpa [rSweep] using h1
  have hcat_pw : topCat.Pairwise (fun a b ↦ a.1 < b.1) := by
    have := hinv_end.wall_x_sorted
    simp only [topCat, List.pairwise_map]
    exact this
  have hcat_pw_le : topCat.Pairwise (fun a b ↦ a.1 ≤ b.1) :=
    hcat_pw.imp fun h ↦ le_of_lt h
  have hcat_len : topCat.length ≤ 2 * rays.length := by
    simp only [topCat, List.length_map]; omega
  -- Helper: `topCat` lookup equals `wallListLookup rSweep.val.2.toList q`
  have hcat_lu : ∀ q : α,
      ((topCat.filter fun p ↦ decide (p.1 ≤ q)).getLast?).bind Prod.snd =
        wallListLookup rSweep.val.2.toList q := by
    intro q
    simp only [topCat, wallListLookup_eq_getLast, List.filter_map]
    have hmap_last : ∀ (ws : List (ActiveWall α)),
        ((ws.map fun w ↦ (w.x, w.ptr)).getLast?).bind Prod.snd =
          ws.getLast?.bind ActiveWall.ptr := by
      intro ws
      induction ws with
      | nil => rfl
      | cons a l ihl =>
        cases l with
        | nil => rfl
        | cons b l' =>
          simp only [List.map_cons, List.getLast?_cons_cons] at ihl ⊢
          exact ihl
    have hfilt_eq :
        List.filter (fun x ↦ decide (x.1 ≤ q))
          (List.map (fun w ↦ (w.x, w.ptr)) rSweep.val.2.toList) =
          (rSweep.val.2.toList.filter fun w ↦ decide (w.x ≤ q)).map fun w ↦ (w.x, w.ptr) := by
      rw [List.filter_map]; rfl
    rw [← List.filter_map, hfilt_eq, hmap_last]
  -- Core query-correctness proof for any `(q, y0)`
  have hwalk_correct : ∀ q : α, ∀ y0 : WithTop α,
      let entry := ((topCat.filter fun p ↦ decide (p.1 ≤ q)).getLast?).bind Prod.snd
      let hg : HiveGraph α β := ⟨rSweep.val.1, topCat, rTopBST.val⟩
      (hg.queryFromEntry entry q y0).val.Perm
        ((rays.filter fun ray ↦ decide (ray.xLeft ≤ q ∧ y0 < ray.yVal)).map HStripRay.payload) ∧
      (hg.queryFromEntry entry q y0).steps = (hg.queryFromEntry entry q y0).val.length + 1 := by
    intro q y0
    set hg : HiveGraph α β := ⟨rSweep.val.1, topCat, rTopBST.val⟩
    set entry := ((topCat.filter fun p ↦ decide (p.1 ≤ q)).getLast?).bind Prod.snd
    have htr := hinv_end.trace_correct q
    simp only [List.nil_append, List.length_nil] at htr
    rw [← hcat_lu q] at htr
    have hpw_tr : (HiveGraph.traceFull hg.nodes q hg.nodes.size entry).Pairwise
        (fun a b ↦ b.2.1 ≤ a.2.1) := by
      have h1 : ((HiveGraph.traceFull hg.nodes q hg.nodes.size entry).map
          fun t ↦ (t.2.1, t.2.2)).Pairwise (fun a b ↦ b.1 ≤ a.1) := by
        rw [htr, List.pairwise_map]
        rw [List.pairwise_reverse]
        exact hpwy.filter _
      rw [List.pairwise_map] at h1
      exact h1
    obtain ⟨hval, hst⟩ := walkDown_eq_of_traceFull_sorted hg q y0 hg.nodes.size entry hpw_tr
    refine ⟨?_, by rw [queryFromEntry_eq]; exact hst⟩
    -- Relate `hval` through `htr` and `hpy`!
    have hmap_filt :
        ((HiveGraph.traceFull hg.nodes q hg.nodes.size entry).filter
          fun t ↦ decide (y0 < t.2.1)).map (fun t ↦ t.2.2) =
        (((HiveGraph.traceFull hg.nodes q hg.nodes.size entry).map
          fun t ↦ (t.2.1, t.2.2)).filter fun p ↦ decide (y0 < p.1)).map Prod.snd := by
      rw [List.filter_map, List.map_map]; rfl
    rw [queryFromEntry_eq, hval, hmap_filt, htr]
    have hfilt_rev :
        ((((rSortY.val.filter fun r ↦ decide (r.xLeft ≤ q)).reverse.map
          fun r ↦ (r.yVal, r.payload)).filter fun p ↦ decide (y0 < p.1)).map Prod.snd) =
        ((rSortY.val.filter fun r ↦ decide (r.xLeft ≤ q ∧ y0 < r.yVal)).reverse).map
          HStripRay.payload := by
      rw [List.filter_map, List.map_map, ← List.filter_reverse, List.filter_filter]
      dsimp only [Function.comp_def]
      have hpred : (fun r : HStripRay α β ↦
          (decide (y0 < r.yVal) && decide (r.xLeft ≤ q))) =
          (fun r : HStripRay α β ↦ decide (r.xLeft ≤ q ∧ y0 < r.yVal)) := by
        funext r
        by_cases h1 : r.xLeft ≤ q <;> by_cases h2 : y0 < r.yVal <;> simp [h1, h2]
      rw [hpred, List.filter_reverse]
    rw [hfilt_rev]
    exact (List.reverse_perm _).map _ |>.trans ((hpy.filter _).map _)
  -- Final bounds
  refine ⟨?_, hcat_len, hcat_pw, ?_, hwalk_correct, ?_⟩
  · -- `hg.size ≤ 6 * rays.length + 1`
    simp only [HiveGraph.size_eq_add]
    have htb_sz' : rTopBST.val.size = topCat.length := htb_sz
    have htc_len : topCat.length = rSweep.val.2.toList.length := List.length_map _
    omega
  · -- Build steps bound
    have hpow_empty : rEmpty.steps ≤ 4 * max 1 rays.length := by
      have hd_bound : 2 ^ d ≤ 2 * max 1 rays.length := by
        by_cases h1 : max 1 rUniqX.val.length = 1
        · have hd0 : d = 0 := by simp [d, h1]
          rw [hd0]; omega
        · have hge2 : 2 ≤ max 1 rUniqX.val.length := by omega
          have hd_pos : 1 ≤ d := by
            have h2 := Nat.clog_mono_right 2 hge2
            have h2eq : Nat.clog 2 2 = 1 := by decide
            omega
          have hlt : 2 ^ (d - 1) < max 1 rUniqX.val.length := by
            by_contra hle
            have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (le_of_not_gt hle)
            omega
          have : 2 ^ d = 2 * 2 ^ (d - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ']
          omega
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
      omega
    have hclog_rays : Nat.clog 2 rays.length ≤ Nat.clog 2 (max 1 rays.length) :=
      Nat.clog_mono_right 2 (by omega)
    have hsy' : rSortY.steps ≤
        2 * rays.length * Nat.clog 2 (max 1 rays.length) + max 1 rays.length := by
      have : 2 * rays.length * Nat.clog 2 rays.length ≤
          2 * rays.length * Nat.clog 2 (max 1 rays.length) :=
        Nat.mul_le_mul_left _ hclog_rays
      omega
    have hsx' : rSortX.steps ≤
        2 * rays.length * Nat.clog 2 (max 1 rays.length) + max 1 rays.length := by
      simp only [List.length_map] at hsx
      have : 2 * rays.length * Nat.clog 2 rays.length ≤
          2 * rays.length * Nat.clog 2 (max 1 rays.length) :=
        Nat.mul_le_mul_left _ hclog_rays
      omega
    have hsu' : rUniqX.steps ≤ rays.length + 1 := by
      rw [hpx.length_eq, List.length_map] at hsu; exact hsu
    have hrb_st' : rRankBST.steps ≤ 2 * rays.length + 1 := by
      have : indexedX.length = rUniqX.val.length := hidx_len
      omega
    have htb_st' : rTopBST.steps ≤ 4 * rays.length + 1 := by omega
    have hst_end' : rSweep.steps ≤
        (30 * rays.length + 1) * (Nat.clog 2 (max 1 rays.length) + 2) := by
      have h1 := hst_end
      rw [hemp_list, hlen_sy] at h1
      simp only [List.length_nil, Array.size_empty, Nat.sub_zero, zero_add] at h1
      have hA : 3 * (2 * rays.length) + 4 * rSweep.val.1.size + 16 * rays.length + 1 ≤
          30 * rays.length + 1 := by omega
      exact le_trans h1 (Nat.mul_le_mul hA (by omega))
    have hprod_expand :
        (30 * rays.length + 1) * (Nat.clog 2 (max 1 rays.length) + 2) ≤
          31 * rays.length * Nat.clog 2 (max 1 rays.length) + 60 * rays.length + 3 := by
      have h1 : (30 * rays.length + 1) * (Nat.clog 2 (max 1 rays.length) + 2) =
          30 * rays.length * Nat.clog 2 (max 1 rays.length) +
            Nat.clog 2 (max 1 rays.length) + 60 * rays.length + 2 := by ring
      have h2 : Nat.clog 2 (max 1 rays.length) ≤
          rays.length * Nat.clog 2 (max 1 rays.length) + 1 := by
        cases hlen : rays.length with
        | zero => simp
        | succ m =>
          have : 1 * Nat.clog 2 (max 1 (m + 1)) ≤ (m + 1) * Nat.clog 2 (max 1 (m + 1)) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
      have h3 : 30 * rays.length * Nat.clog 2 (max 1 rays.length) +
          rays.length * Nat.clog 2 (max 1 rays.length) =
          31 * rays.length * Nat.clog 2 (max 1 rays.length) := by ring
      omega
    have hmax_le : max 1 rays.length ≤ rays.length + 1 := by omega
    have h35_40 :
        2 * rays.length * Nat.clog 2 (max 1 rays.length) +
          2 * rays.length * Nat.clog 2 (max 1 rays.length) +
          31 * rays.length * Nat.clog 2 (max 1 rays.length) ≤
          40 * rays.length * Nat.clog 2 (max 1 rays.length) := by
      have : 2 * rays.length * Nat.clog 2 (max 1 rays.length) +
          2 * rays.length * Nat.clog 2 (max 1 rays.length) +
          31 * rays.length * Nat.clog 2 (max 1 rays.length) =
          35 * rays.length * Nat.clog 2 (max 1 rays.length) := by ring
      have : 35 * rays.length * Nat.clog 2 (max 1 rays.length) ≤
          40 * rays.length * Nat.clog 2 (max 1 rays.length) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  · -- Standalone `query` specification
    intro q y0
    set hg : HiveGraph α β := ⟨rSweep.val.1, topCat, rTopBST.val⟩
    have hpred_eq := BalancedBST.predSearch_eq_getLast q rTopBST.val
      (by rw [htb_list]; exact hcat_pw_le)
    rw [htb_list] at hpred_eq
    have hpred_st := BalancedBST.predSearch_steps_le q rTopBST.val
    obtain ⟨hperm_q, hst_q⟩ := hwalk_correct q y0
    have hht_bound : rTopBST.val.height ≤ Nat.clog 2 (2 * rays.length + 1) :=
      le_trans htb_ht (Nat.clog_mono_right 2 (by omega))
    refine ⟨?_, ?_⟩
    · rw [query_eq]
      change (hg.queryFromEntry ((rTopBST.val.predSearch q).val.bind Prod.snd) q y0).val.Perm _
      rw [hpred_eq]
      exact hperm_q
    · rw [query_eq]
      change (rTopBST.val.predSearch q).steps +
        (hg.queryFromEntry ((rTopBST.val.predSearch q).val.bind Prod.snd) q y0).steps ≤
        Nat.clog 2 (2 * rays.length + 1) +
        (hg.queryFromEntry ((rTopBST.val.predSearch q).val.bind Prod.snd) q y0).val.length + 2
      rw [hpred_eq, hst_q]
      omega

/-! ### Part 4: Lemma `lem:1d_dominance_fc` (weighted and unweighted 1D dominance CFR) -/

/-- Concrete 1D dominance color frequency / weight reporting data structure
(Lemma `lem:1d_dominance_fc`, `main.tex:341-363`). -/
public structure OneDimDominanceDS (φ : ℕ) (α W : Type*) where
  /-- Underlying Chazelle hive graph over the Bozanis rightward horizontal rays. -/
  hive : HiveGraph α (Fin φ × W)

/-- Structural size of `OneDimDominanceDS`. -/
@[expose] public def OneDimDominanceDS.size {φ : ℕ} {α W : Type*}
    (ds : OneDimDominanceDS φ α W) : ℕ := ds.hive.size

/-- Build the 1D dominance data structure in `O(n log n)` steps. -/
public def OneDimDominanceDS.buildTimed {φ : ℕ} {α W : Type*} [LinearOrder α]
    [AddCommMonoid W] [DecidableEq W] (P : PointSet 1 φ α W) :
    Timed (OneDimDominanceDS φ α W) :=
  let rBoz := bozanisRaysTimed P
  let rHive := HiveGraph.buildTimed rBoz.val
  ⟨⟨rHive.val⟩, rBoz.steps + rHive.steps⟩

/-- Query the 1D dominance data structure from a pre-located catalog entry pointer (for
fractional cascading in Lemma 2). -/
public def OneDimDominanceDS.queryFromEntry {φ : ℕ} {α W : Type*} [LinearOrder α]
    (ds : OneDimDominanceDS φ α W) (entry : Option ℕ) (q : α) : Timed (List (Fin φ × W)) :=
  ds.hive.queryFromEntry entry q (WithTop.some q)

/-- Standalone query on `OneDimDominanceDS`: one binary search + `O(k)` additional steps. -/
public def OneDimDominanceDS.query {φ : ℕ} {α W : Type*} [LinearOrder α]
    (ds : OneDimDominanceDS φ α W) (q : DominanceQuery 1 α) : Timed (List (Fin φ × W)) :=
  ds.hive.query (q.corner 0) (WithTop.some (q.corner 0))

/-- Permutation preserves `CorrectReport`. -/
public theorem CorrectReport.of_perm {d φ : ℕ} {α W : Type*} [AddCommMonoid W] [DecidableEq W]
    {P : PointSet d φ α W} {inQ : (Fin d → α) → Prop} [DecidablePred inQ]
    {out₁ out₂ : List (Fin φ × W)} (hperm : out₁.Perm out₂) (h : CorrectReport P inQ out₂) :
    CorrectReport P inQ out₁ := by
  refine ⟨(hperm.map Prod.fst).nodup_iff.mpr h.nodup_colors, ?_, ?_⟩
  · intro c w hmem
    exact h.sound c w (hperm.subset hmem)
  · intro c hne
    exact hperm.symm.subset (h.complete c hne)

/-- **Lemma `lem:1d_dominance_fc` (weighted version)** (`main.tex:341-363`):
For any set `P` of `n` colored weighted points in `α` (with zero-sum-free commutative monoid `W`),
`OneDimDominanceDS.buildTimed P` constructs in `O(n log n)` steps an `O(n)`-space data structure
(`size ≤ 6 * n + 1`) whose top-ceiling catalog has size `≤ 2 * n`, and that answers every 1D
dominance query `(-∞, q]` via one binary search (`≤ clog 2 (2n + 1) + 1` steps) plus `k + 1`
additional steps (and `k + 1` steps total given the catalog predecessor from fractional cascading).
-/
public theorem lemma_1d_dominance_fc_weighted {φ : ℕ} {α W : Type*} [LinearOrder α]
    [AddCommMonoid W] [DecidableEq W] (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    (P : PointSet 1 φ α W) :
    let r := OneDimDominanceDS.buildTimed P
    let ds := r.val
    ds.size ≤ 6 * P.length + 1 ∧
      ds.hive.topCatalog.length ≤ 2 * P.length ∧
      ds.hive.topCatalog.Pairwise (fun a b ↦ a.1 < b.1) ∧
      r.steps ≤ 42 * P.length * Nat.clog 2 (max 1 P.length) + 104 * P.length + 52 ∧
      (∀ q : α,
        let entry := ((ds.hive.topCatalog.filter fun p ↦ decide (p.1 ≤ q)).getLast?).bind Prod.snd
        let res := ds.queryFromEntry entry q
        CorrectReport P (fun x ↦ x 0 ≤ q) res.val ∧
        res.steps = outputComplexity P (fun x ↦ x 0 ≤ q) + 1) ∧
      (∀ q : DominanceQuery 1 α,
        let res := ds.query q
        CorrectReport P q.contains res.val ∧
        res.steps ≤ Nat.clog 2 (2 * P.length + 1) + outputComplexity P q.contains + 2) := by
  dsimp only [OneDimDominanceDS.buildTimed]
  obtain ⟨hboz_len, hboz_st, hboz_corr⟩ := bozanisRaysTimed_spec hzero P
  obtain ⟨hh_sz, hh_cat_len, hh_cat_pw, hh_st, hh_entry, hh_query⟩ :=
    HiveGraph.buildTimed_spec (bozanisRaysTimed P).val
  have hclog_mono : Nat.clog 2 (max 1 (bozanisRaysTimed P).val.length) ≤
      Nat.clog 2 (max 1 P.length) := Nat.clog_mono_right 2 (by omega)
  have hclog_p : Nat.clog 2 P.length ≤ Nat.clog 2 (max 1 P.length) :=
    Nat.clog_mono_right 2 (by omega)
  refine ⟨by simp only [OneDimDominanceDS.size]; omega, by omega, hh_cat_pw, ?_, ?_, ?_⟩
  · have h1 : 40 * (bozanisRaysTimed P).val.length *
        Nat.clog 2 (max 1 (bozanisRaysTimed P).val.length) ≤
        40 * P.length * Nat.clog 2 (max 1 P.length) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hboz_len) hclog_mono
    have h2 : 2 * P.length * Nat.clog 2 P.length ≤
        2 * P.length * Nat.clog 2 (max 1 P.length) :=
      Nat.mul_le_mul_left _ hclog_p
    have hsum42 : 40 * P.length * Nat.clog 2 (max 1 P.length) +
        2 * P.length * Nat.clog 2 (max 1 P.length) =
        42 * P.length * Nat.clog 2 (max 1 P.length) := by ring
    omega
  · intro q
    obtain ⟨hperm, hst⟩ := hh_entry q (WithTop.some q)
    have hcorr : CorrectReport P (fun x ↦ x 0 ≤ q)
        (((HiveGraph.buildTimed (bozanisRaysTimed P).val).val).queryFromEntry
          ((((HiveGraph.buildTimed (bozanisRaysTimed P).val).val).topCatalog.filter
            fun p ↦ decide (p.1 ≤ q)).getLast?.bind Prod.snd) q (WithTop.some q)).val :=
      CorrectReport.of_perm hperm (hboz_corr q)
    exact ⟨hcorr, by rw [OneDimDominanceDS.queryFromEntry, hst, hcorr.length_eq]⟩
  · intro q
    obtain ⟨hperm, hst⟩ := hh_query (q.corner 0) (WithTop.some (q.corner 0))
    have hpred_eq : ∀ x : Fin 1 → α, q.contains x ↔ x 0 ≤ q.corner 0 := fun x ↦ by
      simp [DominanceQuery.contains_iff, Fin.forall_fin_one]
    have hcorr0 : CorrectReport P (fun x ↦ x 0 ≤ q.corner 0)
        ((HiveGraph.buildTimed (bozanisRaysTimed P).val).val.query (q.corner 0)
          (WithTop.some (q.corner 0))).val :=
      CorrectReport.of_perm hperm (hboz_corr (q.corner 0))
    have hcorr : CorrectReport P q.contains
        ((HiveGraph.buildTimed (bozanisRaysTimed P).val).val.query (q.corner 0)
          (WithTop.some (q.corner 0))).val := by
      refine ⟨hcorr0.nodup_colors, ?_, ?_⟩
      · intro c w hmem
        rw [colorWeight_congr_pred P (inQ₁ := q.contains) (inQ₂ := fun x ↦ x 0 ≤ q.corner 0)
          (fun p _ ↦ hpred_eq p.coord)]
        exact hcorr0.sound c w hmem
      · intro c hne
        rw [colorWeight_congr_pred P (inQ₁ := q.contains) (inQ₂ := fun x ↦ x 0 ≤ q.corner 0)
          (fun p _ ↦ hpred_eq p.coord)] at hne ⊢
        exact hcorr0.complete c hne
    have hclog_2 : Nat.clog 2 (2 * (bozanisRaysTimed P).val.length + 1) ≤
        Nat.clog 2 (2 * P.length + 1) := Nat.clog_mono_right 2 (by omega)
    refine ⟨hcorr, ?_⟩
    simp only [OneDimDominanceDS.query]
    rw [hcorr.length_eq] at hst
    omega

/-- **Lemma `lem:1d_dominance_fc`** (`main.tex:341-346`, unweighted color frequency reporting on
`ℝ¹`): for any set `P` of `n` colored points in `ℝ¹`, in `O(n log n)` time we can build an
`O(n)`-space data structure answering dominance color frequency reporting queries using one
binary search (`O(log n)` steps) and `O(k)` additional time. -/
public theorem lemma_1d_dominance_fc {φ : ℕ} (P : PointSet 1 φ ℝ ℕ) :
    let r := OneDimDominanceDS.buildTimed P
    let ds := r.val
    ds.size ≤ 6 * P.length + 1 ∧
      r.steps ≤ 42 * P.length * Nat.clog 2 (max 1 P.length) + 104 * P.length + 52 ∧
      ∀ q : DominanceQuery 1 ℝ,
        let res := ds.query q
        CorrectReport P q.contains res.val ∧
        res.steps ≤ Nat.clog 2 (2 * P.length + 1) + outputComplexity P q.contains + 2 := by
  have h := lemma_1d_dominance_fc_weighted (fun _ _ hab ↦ Nat.add_eq_zero_iff.mp hab) P
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.2⟩

end Papers.arxiv_2603_11898
