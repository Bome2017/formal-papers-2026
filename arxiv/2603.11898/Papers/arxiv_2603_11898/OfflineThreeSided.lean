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

public import Papers.arxiv_2603_11898.OfflineTwinSweep
public import Papers.arxiv_2603_11898.BoxLift

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6: Linear-Space 2D 3-Sided Offline Color Frequency Reporting

Formalizes the unlabeled 2D 3-sided offline theorem (`main.tex:990-997`) of Glazenburg and Staals:
given `n` colored (optionally weighted) points in `ℝ²` (more generally `α²`), `m_q` 3-sided queries
of the form `[x₁, x₂] × (-∞, y]`, and a parameter `2 ≤ s ≤ n`, answers all queries in a streaming
fashion in `O(n log² n * s log_s n + m_q log n + K log_s n)` time using **`O(n + m_q)`** linear
working space (zero `O(K)` buffering).

## Main definitions

* `partitionThreeSided`, `solveThreeSidedRec`, `offlineThreeSided2D`.

## Main results

* `thm_offline_three_sided_2d_weighted` (weighted/general-order 2D 3-sided offline theorem).
* `thm_offline_three_sided_2d` (unweighted `ℝ²`, `main.tex:990-992`).
-/

public section

namespace Papers.arxiv_2603_11898

/-! ### Part 2: Weighted-Median `x`-Tree Recursion (`solveThreeSidedRec`) -/

/-- Partition indexed 3-sided queries around split coordinate `xm` into `(Q_empty, Q_L, Q_mid, Q_R)`
in one linear scan (`Qs.length + 1` steps). -/
public def partitionThreeSided {α : Type*} [LinearOrder α] (xm : α) :
    List (ℕ × ThreeSidedQuery α) →
      Timed (List (ℕ × ThreeSidedQuery α) × List (ℕ × ThreeSidedQuery α) ×
        List (ℕ × ThreeSidedQuery α) × List (ℕ × ThreeSidedQuery α))
  | [] => ⟨([], [], [], []), 1⟩
  | (qid, q) :: rest =>
    let r := partitionThreeSided xm rest
    let (qE, qL, qM, qR) := r.val
    if q.xHi < q.xLo then ⟨((qid, q) :: qE, qL, qM, qR), r.steps + 1⟩
    else if q.xHi < xm then ⟨(qE, (qid, q) :: qL, qM, qR), r.steps + 1⟩
    else if xm < q.xLo then ⟨(qE, qL, qM, (qid, q) :: qR), r.steps + 1⟩
    else ⟨(qE, qL, (qid, q) :: qM, qR), r.steps + 1⟩

private theorem partitionThreeSided_spec {α : Type*} [LinearOrder α] (xm : α)
    (Qs : List (ℕ × ThreeSidedQuery α)) :
    let r := partitionThreeSided xm Qs
    let (qE, qL, qM, qR) := r.val
    r.steps = Qs.length + 1 ∧
      (qE ++ qL ++ qM ++ qR).Perm Qs ∧
      (∀ e ∈ qE, e.2.xHi < e.2.xLo) ∧
      (∀ e ∈ qL, e.2.xLo ≤ e.2.xHi ∧ e.2.xHi < xm) ∧
      (∀ e ∈ qM, e.2.xLo ≤ xm ∧ xm ≤ e.2.xHi) ∧
      (∀ e ∈ qR, e.2.xLo ≤ e.2.xHi ∧ xm < e.2.xLo) := by
  induction Qs with
  | nil =>
    exact ⟨rfl, List.Perm.refl [], fun _ h ↦ (by cases h), fun _ h ↦ (by cases h),
      fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
  | cons a tl ih =>
    rcases a with ⟨qid, q⟩
    obtain ⟨hst, hperm, hE, hL, hM, hR⟩ := ih
    dsimp only [partitionThreeSided]
    split_ifs with h1 h2 h3
    · refine ⟨by simp only [List.length_cons]; omega, ?_, ?_, hL, hM, hR⟩
      · simpa [List.cons_append] using hperm.cons (qid, q)
      · intro e he; rcases List.mem_cons.mp he with rfl | htl
        · exact h1
        · exact hE e htl
    · refine ⟨by simp only [List.length_cons]; omega, ?_, hE, ?_, hM, hR⟩
      · have hmid : ((partitionThreeSided xm tl).val.1 ++
            (qid, q) :: (partitionThreeSided xm tl).val.2.1 ++
            (partitionThreeSided xm tl).val.2.2.1 ++
            (partitionThreeSided xm tl).val.2.2.2).Perm
            ((qid, q) :: ((partitionThreeSided xm tl).val.1 ++
              (partitionThreeSided xm tl).val.2.1 ++
              (partitionThreeSided xm tl).val.2.2.1 ++
              (partitionThreeSided xm tl).val.2.2.2)) := by
          simp only [List.append_assoc]; exact List.perm_middle
        exact hmid.trans (hperm.cons (qid, q))
      · intro e he; rcases List.mem_cons.mp he with rfl | htl
        · exact ⟨le_of_not_gt h1, h2⟩
        · exact hL e htl
    · refine ⟨by simp only [List.length_cons]; omega, ?_, hE, hL, hM, ?_⟩
      · have hmid : ((partitionThreeSided xm tl).val.1 ++
            (partitionThreeSided xm tl).val.2.1 ++
            (partitionThreeSided xm tl).val.2.2.1 ++
            (qid, q) :: (partitionThreeSided xm tl).val.2.2.2).Perm
            ((qid, q) :: ((partitionThreeSided xm tl).val.1 ++
              (partitionThreeSided xm tl).val.2.1 ++
              (partitionThreeSided xm tl).val.2.2.1 ++
              (partitionThreeSided xm tl).val.2.2.2)) := List.perm_middle
        exact hmid.trans (hperm.cons (qid, q))
      · intro e he; rcases List.mem_cons.mp he with rfl | htl
        · exact ⟨le_of_not_gt h1, h3⟩
        · exact hR e htl
    · refine ⟨by simp only [List.length_cons]; omega, ?_, hE, hL, ?_, hR⟩
      · have hmid : ((partitionThreeSided xm tl).val.1 ++
            (partitionThreeSided xm tl).val.2.1 ++
            (qid, q) :: (partitionThreeSided xm tl).val.2.2.1 ++
            (partitionThreeSided xm tl).val.2.2.2).Perm
            ((qid, q) :: ((partitionThreeSided xm tl).val.1 ++
              (partitionThreeSided xm tl).val.2.1 ++
              (partitionThreeSided xm tl).val.2.2.1 ++
              (partitionThreeSided xm tl).val.2.2.2)) := by
          have hL1 := List.append_assoc
            ((partitionThreeSided xm tl).val.1 ++ (partitionThreeSided xm tl).val.2.1)
            ((qid, q) :: (partitionThreeSided xm tl).val.2.2.1)
            (partitionThreeSided xm tl).val.2.2.2
          have hR1 := List.append_assoc
            ((partitionThreeSided xm tl).val.1 ++ (partitionThreeSided xm tl).val.2.1)
            (partitionThreeSided xm tl).val.2.2.1
            (partitionThreeSided xm tl).val.2.2.2
          rw [hL1, List.cons_append, hR1]
          exact List.perm_middle
        exact hmid.trans (hperm.cons (qid, q))
      · intro e he; rcases List.mem_cons.mp he with rfl | htl
        · exact ⟨le_of_not_gt h3, le_of_not_gt h2⟩
        · exact hM e htl

/-- Recursive weighted-median `x`-tree solver for 2D 3-sided offline queries: at each node,
answers crossing queries via ONE joint `twinSweep2D` and destroys the temporary `y`-skeleton
before recursing sequentially into left and right `x`-halves. -/
public def solveThreeSidedRec {φ n' : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] (s : ℕ) (origColor : Array (Fin φ)) :
    ℕ → List (KeyRun α (ColoredPoint 2 n' α W)) → List (ℕ × ThreeSidedQuery α) → ℕ →
      StreamRun (List (ℕ × List (Fin φ × W)))
  | _, _, [], curSpace => ⟨[], 1, curSpace⟩
  | _, [], Qs, curSpace => streamEmptyQueries curSpace Qs
  | 0, runs, Qs, curSpace =>
    -- At depth 0, `(flattenRuns runs).length ≤ 1`; treat all points via a single `twinSweep2D`
    -- (or empty stream if `runs = []`).
    match runs with
    | [] => streamEmptyQueries curSpace Qs
    | mid :: _ =>
      let xm := mid.key
      let rPart := partitionThreeSided xm Qs
      let (qE, qL, qM, qR) := rPart.val
      let rEmpty := streamEmptyQueries curSpace (qE ++ qL ++ qR)
      let tagged := mid.items.map fun p ↦ (true, p)
      let rSkel := buildSweepSkelTimed
        (fun e : Bool × ColoredPoint 2 n' α W ↦ e.2.coord 1) s tagged
      let rDist := distributeQueriesTimed rSkel.val.1 rSkel.val.2
        (fun e : ℕ × ThreeSidedQuery α ↦ e.2.yHi) qM
      let nodeBase := curSpace + tagged.length + rSkel.val.1.size + rSkel.val.2 + qM.length + 2
      let rE2 := streamEmptyQueries nodeBase (rDist.val.2.map Prod.snd)
      let rTw := twinSweep2D origColor rDist.val.1 rSkel.val.1 [] [] [] nodeBase
      ⟨rEmpty.trace ++ rE2.trace ++ rTw.trace,
        rPart.steps + rEmpty.steps + mid.items.length + rSkel.steps + rDist.steps +
          rDist.val.2.length + rE2.steps + rTw.steps + 3,
        max rEmpty.peakSpace (max rE2.peakSpace rTw.peakSpace)⟩
  | depthX + 1, runs, Qs, curSpace =>
    match splitWeightedMedian runs with
    | none => streamEmptyQueries curSpace Qs
    | some (leftRuns, midRun, rightRuns) =>
      let xm := midRun.key
      let rPart := partitionThreeSided xm Qs
      let (qE, qL, qM, qR) := rPart.val
      let rEmpty := streamEmptyQueries curSpace qE
      let pL := flattenRuns leftRuns
      let pR := midRun.items ++ flattenRuns rightRuns
      let tagged := (pL.map fun p ↦ (false, p)) ++ (pR.map fun p ↦ (true, p))
      let rSkel := buildSweepSkelTimed
        (fun e : Bool × ColoredPoint 2 n' α W ↦ e.2.coord 1) s tagged
      let rDist := distributeQueriesTimed rSkel.val.1 rSkel.val.2
        (fun e : ℕ × ThreeSidedQuery α ↦ e.2.yHi) qM
      let nodeBase := curSpace + tagged.length + rSkel.val.1.size + rSkel.val.2 + qM.length + 2
      let rE2 := streamEmptyQueries nodeBase (rDist.val.2.map Prod.snd)
      let rTw := twinSweep2D origColor rDist.val.1 rSkel.val.1 [] [] [] nodeBase
      -- Destroy `tagged`, `rSkel`, `rDist`, and twin stacks before recursing!
      let rLeft := solveThreeSidedRec s origColor depthX leftRuns qL curSpace
      let rRight := solveThreeSidedRec s origColor depthX rightRuns qR curSpace
      ⟨rEmpty.trace ++ rE2.trace ++ rTw.trace ++ rLeft.trace ++ rRight.trace,
        (flattenRuns runs).length + rPart.steps + rEmpty.steps + tagged.length + rSkel.steps +
          rDist.steps + rDist.val.2.length + rE2.steps + rTw.steps + rLeft.steps + rRight.steps + 5,
        max (max rEmpty.peakSpace (max rE2.peakSpace rTw.peakSpace))
          (max rLeft.peakSpace rRight.peakSpace)⟩

/-- Complete `O(n + m)`-space streaming algorithm for 2D 3-sided offline queries. -/
public def offlineThreeSided2D {φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] (s : ℕ) (P : PointSet 2 φ α W) (Qs : List (ThreeSidedQuery α)) :
    StreamRun (List (ℕ × List (Fin φ × W))) :=
  let rComp := compressColorsTimed P
  let cp := rComp.val
  let rSort := mergeSortTimed (fun p : ColoredPoint 2 cp.numColors α W ↦ p.coord 0) cp.points
  let rGrp := groupByKey (fun p : ColoredPoint 2 cp.numColors α W ↦ p.coord 0) rSort.val
  let rIdx := indexQueriesAux 0 Qs
  let depthX := Nat.clog 2 (max 1 cp.points.length)
  -- Static working space: compressed points, x-runs, indexed queries, reusable ColorAcc & buffer:
  let baseSpace :=
    (cp.points.length + cp.origColor.size + 1) + (cp.points.length + 1) +
      (Qs.length + 1) + (3 * cp.numColors + 3)
  let rRec := solveThreeSidedRec s cp.origColor depthX rGrp.val rIdx.val baseSpace
  ⟨rRec.trace, rComp.steps + rSort.steps + rGrp.steps + rIdx.steps + rRec.steps, rRec.peakSpace⟩

/-! ### Correctness, `O(n + m)` Space, and `O(n log² n s log_s n + m log n + K log_s n)` Time -/

private theorem solveThreeSidedRec_spec {φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    (P : PointSet 2 φ α W) (cp : CompressedPointSet 2 φ α W)
    (hcomp : ∀ q : ThreeSidedQuery α,
      outputComplexity cp.points q.contains = outputComplexity P q.contains ∧
      ∀ out : List (Fin cp.numColors × W),
        CorrectReport cp.points q.contains out →
        CorrectReport P q.contains (decompressReport cp.origColor out).val ∧
        (decompressReport cp.origColor out).steps = outputComplexity P q.contains + 1)
    (s Nmax baseSpace : ℕ) (hs : 2 ≤ s) (hN_eq : cp.points.length = Nmax) :
    let D := Nat.clog s (max 1 Nmax)
    let G := max 1 (Nat.clog 2 (max 1 Nmax))
    let C1d := 42 * G + 260
    let Bnode := 2 * G + (D + 1) * (Nat.clog 2 s + 10) + (D * (4 * s) + 1) * C1d + 780
    let Q0 := D * (Nat.clog 2 s + 4) + 2 * Nat.clog 2 (8 * Nmax + 1) +
      14 * (D * (Nat.clog 2 s + 2) + 1) + 20
    let Q1 := 4 * (D + 1) + 3
    let maxPeak := baseSpace + 20 * Nmax + 4 * (D * (Nat.clog 2 s + 2) + 1) + 12
    ∀ (depthX : ℕ) (runs : List (KeyRun α (ColoredPoint 2 cp.numColors α W)))
      (Qs : List (ℕ × ThreeSidedQuery α)),
      runs.Pairwise (fun a b ↦ a.key < b.key) →
      (∀ r ∈ runs, r.items ≠ [] ∧ ∀ p ∈ r.items, p.coord 0 = r.key) →
      (flattenRuns runs).length ≤ Nmax →
      (flattenRuns runs).length ≤ 2 ^ depthX →
      (∀ e ∈ Qs, ∀ c : Fin cp.numColors,
        colorWeight (flattenRuns runs) e.2.contains c = colorWeight cp.points e.2.contains c) →
      let r := solveThreeSidedRec s cp.origColor depthX runs Qs baseSpace
      (r.trace.map Prod.fst).Perm (Qs.map Prod.fst) ∧
        (∀ e ∈ Qs, ∃ out, (e.1, out) ∈ r.trace ∧ CorrectReport P e.2.contains out) ∧
        r.peakSpace ≤ maxPeak + Qs.length ∧
        r.steps ≤ (depthX + 1) * Bnode * (flattenRuns runs).length +
          Qs.length * (Q0 + depthX + 4) +
          Q1 * (Qs.map fun e ↦ outputComplexity P e.2.contains).sum + 1 := by
  dsimp only
  set D := Nat.clog s (max 1 Nmax)
  set G := max 1 (Nat.clog 2 (max 1 Nmax))
  set C1d := 42 * G + 260
  set Bnode := 2 * G + (D + 1) * (Nat.clog 2 s + 10) + (D * (4 * s) + 1) * C1d + 780
  set Q0 := D * (Nat.clog 2 s + 4) + 2 * Nat.clog 2 (8 * Nmax + 1) +
    14 * (D * (Nat.clog 2 s + 2) + 1) + 20
  set Q1 := 4 * (D + 1) + 3
  set maxPeak := baseSpace + 20 * Nmax + 4 * (D * (Nat.clog 2 s + 2) + 1) + 12
  have hzero_transfer : ∀ q : ThreeSidedQuery α,
      (∀ c : Fin cp.numColors, colorWeight cp.points q.contains c = 0) →
      ∀ c : Fin φ, colorWeight P q.contains c = 0 := fun q h0 ↦
    colorWeight_eq_zero_of_compress P cp q.contains (fun out hout ↦ ((hcomp q).2 out hout).1) h0
  -- Helper: evaluate the joint `y`-sweep block for any tagged list `tagged` of length `≤ Nmax` and
  -- crossing queries `qM`.
  have hnode_sweep : ∀ (xm : α) (tagged : List (Bool × ColoredPoint 2 cp.numColors α W))
      (qM : List (ℕ × ThreeSidedQuery α)),
      tagged.length ≤ Nmax →
      (∀ e ∈ tagged, (e.1 = false → e.2.coord 0 < xm) ∧ (e.1 = true → xm ≤ e.2.coord 0)) →
      (∀ e ∈ qM, e.2.xLo ≤ xm ∧ xm ≤ e.2.xHi ∧
        ∀ c : Fin cp.numColors,
          colorWeight (tagged.map Prod.snd) e.2.contains c = colorWeight cp.points e.2.contains c) →
      let rSkel := buildSweepSkelTimed
        (fun e : Bool × ColoredPoint 2 cp.numColors α W ↦ e.2.coord 1) s tagged
      let rDist := distributeQueriesTimed rSkel.val.1 rSkel.val.2
        (fun e : ℕ × ThreeSidedQuery α ↦ e.2.yHi) qM
      let nodeBase := baseSpace + tagged.length + rSkel.val.1.size + rSkel.val.2 + qM.length + 2
      let rE2 := streamEmptyQueries (φ := φ) (W := W) nodeBase (rDist.val.2.map Prod.snd)
      let rTw := twinSweep2D cp.origColor rDist.val.1 rSkel.val.1 [] [] [] nodeBase
      ((rE2.trace ++ rTw.trace).map Prod.fst).Perm (qM.map Prod.fst) ∧
        (∀ e ∈ qM, ∃ out, (e.1, out) ∈ rE2.trace ++ rTw.trace ∧ CorrectReport P e.2.contains out) ∧
        max rE2.peakSpace rTw.peakSpace ≤ maxPeak + qM.length ∧
        rSkel.steps + rDist.steps + rDist.val.2.length + rE2.steps + rTw.steps ≤
          (Bnode - 150) * tagged.length + qM.length * (Q0 - 2) +
            Q1 * (qM.map fun e ↦ outputComplexity P e.2.contains).sum + 130 := by
    intro xm tagged qM htag_len htag_xm hqM_ok
    obtain ⟨hsk_val, hsk_perm, hsk_lf, hsk_sz, hsk_st⟩ :=
      buildSweepSkelTimed_spec
        (fun e : Bool × ColoredPoint 2 cp.numColors α W ↦ e.2.coord 1) s hs tagged
    set skel := (buildSweepSkelTimed
      (fun e : Bool × ColoredPoint 2 cp.numColors α W ↦ e.2.coord 1) s tagged).val.1
    set numLeaves := (buildSweepSkelTimed
      (fun e : Bool × ColoredPoint 2 cp.numColors α W ↦ e.2.coord 1) s tagged).val.2
    obtain ⟨hB_sz, _, hdist_st, hdist_perm, hE_gt, hB_rt⟩ :=
      distributeQueriesTimed_spec skel (fun e : ℕ × ThreeSidedQuery α ↦ e.2.yHi) hsk_val qM
    set buckets := (distributeQueriesTimed skel numLeaves
      (fun e : ℕ × ThreeSidedQuery α ↦ e.2.yHi) qM).val.1
    set emptyQs := (distributeQueriesTimed skel numLeaves
      (fun e : ℕ × ThreeSidedQuery α ↦ e.2.yHi) qM).val.2
    set nodeBase := baseSpace + tagged.length + skel.size + numLeaves + qM.length + 2
    have htag_sk : ∀ e ∈ skel.points,
        (e.1 = false → e.2.coord 0 < xm) ∧ (e.1 = true → xm ≤ e.2.coord 0) :=
      fun e he ↦ htag_xm e (hsk_perm.subset he)
    have hqM_mem : ∀ eRaw ∈ emptyQs ++ buckets.toList.flatten, eRaw.2 ∈ qM := by
      intro eRaw he
      have h1 := hdist_perm.subset he
      obtain ⟨hlt, _, hget⟩ := (indexQueriesAux_props 0 qM).2.2.2.2.2.1 eRaw h1
      rw [← hget]; exact List.getElem_mem hlt
    have hE_zero : ∀ e ∈ emptyQs.map Prod.snd, ∀ c : Fin φ, colorWeight P e.2.contains c = 0 := by
      intro e he
      obtain ⟨eRaw, heRaw, rfl⟩ := List.mem_map.mp he
      apply hzero_transfer eRaw.2.2
      intro c
      have hmem_qM := hqM_mem eRaw (List.mem_append.mpr (Or.inl heRaw))
      rw [← (hqM_ok eRaw.2 hmem_qM).2.2 c, ← colorWeight_perm (hsk_perm.map Prod.snd)]
      apply colorWeight_eq_zero_of_forall_not
      intro p hp hqp
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
      exact not_lt_of_ge hqp.2.2 (hE_gt eRaw heRaw u hu)
    obtain ⟨hE_fst, hE_st, hE_pk, hE_corr⟩ :=
      streamEmptyQueries_spec P ThreeSidedQuery.contains nodeBase (emptyQs.map Prod.snd) hE_zero
    have hB_mid : ∀ (lid : Fin numLeaves) (b : List (ℕ × (ℕ × ThreeSidedQuery α)))
        (e : ℕ × (ℕ × ThreeSidedQuery α)),
        buckets[lid.val]? = some b → e ∈ b →
          e.2.2.xLo ≤ xm ∧ xm ≤ e.2.2.xHi ∧
          ∀ c : Fin cp.numColors,
            colorWeight (skel.points.map Prod.snd) e.2.2.contains c =
              colorWeight cp.points e.2.2.contains c := by
      intro lid b e hb he
      have he_flat : e ∈ buckets.toList.flatten := by
        have hlt : lid.val < buckets.size := by omega
        rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hb
        subst hb
        exact List.mem_flatten.mpr ⟨buckets[lid.val], by simp, he⟩
      have hmem_qM := hqM_mem e (List.mem_append.mpr (Or.inr he_flat))
      obtain ⟨h1, h2, h3⟩ := hqM_ok e.2 hmem_qM
      exact ⟨h1, h2, fun c ↦ by rw [colorWeight_perm (hsk_perm.map Prod.snd)]; exact h3 c⟩
    set d_u := Nat.clog s (max 1 tagged.length)
    have hdu_le : d_u ≤ D := Nat.clog_mono_right s (by omega)
    have hprojL0 : projLeft1D ([] : List (Bool × ColoredPoint 2 cp.numColors α W)) = [] := by
      have h := projLeftRight_length ([] : List (Bool × ColoredPoint 2 cp.numColors α W))
      simp only [List.length_nil] at h
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hprojR0 : projRight1D ([] : List (Bool × ColoredPoint 2 cp.numColors α W)) = [] := by
      have h := projLeftRight_length ([] : List (Bool × ColoredPoint 2 cp.numColors α W))
      simp only [List.length_nil] at h
      exact List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨hTw_fst, hTw_corr, hTw_pk, hTw_st⟩ :=
      (twinSweep2D_spec hzero P cp hcomp xm skel htag_sk buckets numLeaves s d_u nodeBase hB_sz
        hB_rt hB_mid skel).1 le_rfl le_rfl hsk_val [] [] [] [] [] [] 0 nodeBase trivial trivial
        (by rw [hprojL0]; simp) (by rw [hprojR0]; simp) (by simp) (fun _ h ↦ by cases h)
        (fun qy lid _ _ hr ↦ ⟨hr, fun _ h ↦ by cases h⟩) (by simp) (by simp)
        (by simp) (by simp)
        (by simp) (by simp) (by simp)
        (by simp)
    rw [← hB_sz, sliceBuckets_all] at hTw_fst hTw_corr hTw_st
    have hperm_snd : ((emptyQs ++ buckets.toList.flatten).map Prod.snd).Perm qM := by
      rw [← (indexQueriesAux_props 0 qM).2.2.2.1]
      exact hdist_perm.map Prod.snd
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.map_append, hE_fst, hTw_fst, ← List.map_append, ← List.map_append]
      exact hperm_snd.map Prod.fst
    · intro e he
      have he_in := hperm_snd.symm.subset he
      rw [List.map_append] at he_in
      rcases List.mem_append.mp he_in with h1 | h2
      · obtain ⟨out, hout, hcr⟩ := hE_corr e h1
        exact ⟨out, List.mem_append.mpr (Or.inl hout), hcr⟩
      · obtain ⟨out, hout, hcr⟩ := hTw_corr e h2
        exact ⟨out, List.mem_append.mpr (Or.inr hout), hcr⟩
    · rw [hE_pk]
      have hnb_le : nodeBase ≤ baseSpace + 8 * Nmax + qM.length + 3 := by
        dsimp only [nodeBase]; omega
      have hsk_len : skel.points.length ≤ Nmax := by rw [hsk_perm.length_eq]; exact htag_len
      have hd_mul := Nat.mul_le_mul_right (Nat.clog 2 s + 2) hdu_le
      exact max_le (by dsimp only [maxPeak]; omega)
        (le_trans hTw_pk (by dsimp only [maxPeak]; omega))
    · -- Step bound for one node's joint `y`-sweep:
      have hsk_len : skel.points.length = tagged.length := hsk_perm.length_eq
      have hnc_le : skel.nodeCount ≤ 5 * tagged.length + 1 := by
        have h1 := SweepSkel.size_eq_points_add_nodes skel; rw [hsk_len] at h1; omega
      have hGu_le : max 1 (Nat.clog 2 (max 1 skel.points.length)) ≤ G := by
        rw [hsk_len]; exact max_le (le_max_left _ _)
          (le_trans (Nat.clog_mono_right 2 (by omega : max 1 tagged.length ≤ max 1 Nmax))
            (le_max_right _ _))
      have hcl2_le : Nat.clog 2 tagged.length ≤ G :=
        le_trans (Nat.clog_mono_right 2 (by omega : tagged.length ≤ max 1 Nmax)) (le_max_right _ _)
      have hB_len_le : (buckets.toList.flatten.map Prod.snd).length ≤ qM.length := by
        have h := hperm_snd.length_eq; rw [List.map_append, List.length_append] at h; omega
      have hE_len_le : emptyQs.length ≤ qM.length := by
        have h := hperm_snd.length_eq
        rw [List.map_append, List.length_append, List.length_map, List.length_map] at h; omega
      have hK_le : ((buckets.toList.flatten.map Prod.snd).map
            fun e ↦ outputComplexity P e.2.contains).sum ≤
          (qM.map fun e ↦ outputComplexity P e.2.contains).sum := by
        have h1 := (hperm_snd.map fun e ↦ outputComplexity P e.2.contains).sum_eq
        rw [List.map_append, List.map_append, List.sum_append] at h1; omega
      have hTw_Q0 :
          2 * Nat.clog 2 (8 * skel.points.length + 1) + 14 * (d_u * (Nat.clog 2 s + 2) + 1) + 12 ≤
          2 * Nat.clog 2 (8 * Nmax + 1) + 14 * (D * (Nat.clog 2 s + 2) + 1) + 12 := by
        have h1 : Nat.clog 2 (8 * skel.points.length + 1) ≤ Nat.clog 2 (8 * Nmax + 1) :=
          Nat.clog_mono_right 2 (by omega)
        have h2 := Nat.mul_le_mul_right (Nat.clog 2 s + 2) hdu_le
        omega
      have hTw_Q1 : 4 * (d_u + 1) + 3 ≤ Q1 := by dsimp only [Q1]; omega
      have hTw_C1d : 42 * max 1 (Nat.clog 2 (max 1 skel.points.length)) + 260 ≤ C1d := by
        dsimp only [C1d]; omega
      have hTw_build :
          (d_u * (4 * s) + 1) * (42 * max 1 (Nat.clog 2 (max 1 skel.points.length)) + 260) *
            skel.points.length ≤ (D * (4 * s) + 1) * C1d * tagged.length := by
        rw [hsk_len] at hTw_C1d ⊢
        have h1 : d_u * (4 * s) + 1 ≤ D * (4 * s) + 1 := by
          have := Nat.mul_le_mul_right (4 * s) hdu_le; omega
        exact Nat.mul_le_mul_right tagged.length (Nat.mul_le_mul h1 hTw_C1d)
      have hsk_m1 : 2 * tagged.length * Nat.clog 2 tagged.length ≤ 2 * G * tagged.length := by
        have hm := Nat.mul_le_mul_left (2 * tagged.length) hcl2_le
        have hE : 2 * tagged.length * G = 2 * G * tagged.length := by ring
        omega
      have hsk_m2 : (d_u + 1) * tagged.length * (Nat.clog 2 s + 10) ≤
          (D + 1) * (Nat.clog 2 s + 10) * tagged.length := by
        have h1 := Nat.mul_le_mul_right (Nat.clog 2 s + 10) (Nat.add_le_add_right hdu_le 1)
        have h2 := Nat.mul_le_mul_right tagged.length h1
        have hE : (d_u + 1) * tagged.length * (Nat.clog 2 s + 10) =
            (d_u + 1) * (Nat.clog 2 s + 10) * tagged.length := by ring
        omega
      have hdist_m : qM.length * (d_u * (Nat.clog 2 s + 4) + 4) ≤
          qM.length * (D * (Nat.clog 2 s + 4) + 4) :=
        Nat.mul_le_mul_left qM.length
          (by have := Nat.mul_le_mul_right (Nat.clog 2 s + 4) hdu_le; omega)
      have hTw_qm : (buckets.toList.flatten.map Prod.snd).length *
            (2 * Nat.clog 2 (8 * skel.points.length + 1) +
              14 * (d_u * (Nat.clog 2 s + 2) + 1) + 12) ≤
          qM.length * (2 * Nat.clog 2 (8 * Nmax + 1) + 14 * (D * (Nat.clog 2 s + 2) + 1) + 12) :=
        Nat.mul_le_mul hB_len_le hTw_Q0
      have hTw_km : (4 * (d_u + 1) + 3) * ((buckets.toList.flatten.map Prod.snd).map
            fun e ↦ outputComplexity P e.2.contains).sum ≤
          Q1 * (qM.map fun e ↦ outputComplexity P e.2.contains).sum :=
        Nat.mul_le_mul hTw_Q1 hK_le
      simp only [headCatSize_nil, zero_add] at hTw_st
      have hB_sub : Bnode - 150 =
          2 * G + (D + 1) * (Nat.clog 2 s + 10) + (D * (4 * s) + 1) * C1d + 630 := by
        dsimp only [Bnode]; omega
      have hE_B : (Bnode - 150) * tagged.length =
          2 * G * tagged.length + (D + 1) * (Nat.clog 2 s + 10) * tagged.length +
          (D * (4 * s) + 1) * C1d * tagged.length + 630 * tagged.length := by
        rw [hB_sub]; ring
      have hQ_sub : Q0 - 2 =
          D * (Nat.clog 2 s + 4) + 2 * Nat.clog 2 (8 * Nmax + 1) +
          14 * (D * (Nat.clog 2 s + 2) + 1) + 18 := by
        dsimp only [Q0]; omega
      have hE_Q : qM.length * (Q0 - 2) =
          qM.length * (D * (Nat.clog 2 s + 4) + 4) +
          qM.length * (2 * Nat.clog 2 (8 * Nmax + 1) + 14 * (D * (Nat.clog 2 s + 2) + 1) + 12) +
          2 * qM.length := by
        rw [hQ_sub]; ring
      simp only [List.length_map] at hE_st
      change (buildSweepSkelTimed
          (fun e : Bool × ColoredPoint 2 cp.numColors α W ↦ e.2.coord 1) s tagged).steps +
        (distributeQueriesTimed skel numLeaves
          (fun e : ℕ × ThreeSidedQuery α ↦ e.2.yHi) qM).steps +
        emptyQs.length +
        (streamEmptyQueries (φ := φ) (W := W) nodeBase (emptyQs.map Prod.snd)).steps +
        (twinSweep2D cp.origColor buckets skel [] [] [] nodeBase).steps ≤ _
      omega
  -- Now prove the main claim by induction on `depthX`!
  intro depthX
  induction depthX with
  | zero =>
    intro runs Qs hpw hruns hlenN hpow hcw_eq
    cases Qs with
    | nil =>
      refine ⟨List.Perm.refl [], fun _ h ↦ (by cases h),
        by simp only [solveThreeSidedRec, maxPeak]; omega, by simp [solveThreeSidedRec]⟩
    | cons q0 qs0 =>
      set Qall := q0 :: qs0
      cases runs with
      | nil =>
        have hE0 : ∀ e ∈ Qall, ∀ c : Fin φ, colorWeight P e.2.contains c = 0 := fun e he ↦
          hzero_transfer e.2 fun c ↦ by rw [← hcw_eq e he c]; simp [colorWeight_nil]
        obtain ⟨hfst, hst, hpk, hcorr⟩ :=
          streamEmptyQueries_spec P ThreeSidedQuery.contains baseSpace Qall hE0
        dsimp only [Qall]; simp only [solveThreeSidedRec]
        have hq_mul : Qall.length ≤ Qall.length * (Q0 + 0 + 4) :=
          Nat.le_mul_of_pos_right _ (by dsimp only [Q0]; omega)
        refine ⟨by rw [hfst], hcorr, by rw [hpk]; dsimp only [maxPeak]; omega, ?_⟩
        change (streamEmptyQueries (φ := φ) (W := W) baseSpace Qall).steps ≤ _
        rw [hst]
        have hQall_len : (q0 :: qs0).length = Qall.length := rfl
        rw [hQall_len]
        omega
      | cons mid rest =>
        have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons r2 rs2 =>
            have h1 := List.length_pos_of_ne_nil (hruns mid List.mem_cons_self).1
            have h2 := List.length_pos_of_ne_nil
              (hruns r2 (List.mem_cons_of_mem _ List.mem_cons_self)).1
            simp only [flattenRuns_cons, List.length_append, pow_zero] at hpow
            omega
        subst hrest_nil
        have hmid_len : (flattenRuns [mid]).length = mid.items.length := by simp
        obtain ⟨hp_st, hp_perm, hpE, hpL, hpM, hpR⟩ := partitionThreeSided_spec mid.key Qall
        set qE := (partitionThreeSided mid.key Qall).val.1
        set qL := (partitionThreeSided mid.key Qall).val.2.1
        set qM := (partitionThreeSided mid.key Qall).val.2.2.1
        set qR := (partitionThreeSided mid.key Qall).val.2.2.2
        have hELR_zero : ∀ e ∈ qE ++ qL ++ qR, ∀ c : Fin φ, colorWeight P e.2.contains c = 0 := by
          intro e he
          have he_in : e ∈ Qall := hp_perm.subset (by
            rcases List.mem_append.mp he with h1 | h3
            · rcases List.mem_append.mp h1 with h1a | h1b
              · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
                  (List.mem_append.mpr (Or.inl h1a)))))
              · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
                  (List.mem_append.mpr (Or.inr h1b)))))
            · exact List.mem_append.mpr (Or.inr h3))
          apply hzero_transfer e.2
          intro c
          rw [← hcw_eq e he_in c]
          apply colorWeight_eq_zero_of_forall_not
          intro p hp hqp
          have hp_mid : p ∈ mid.items := by simpa using hp
          have hpx : p.coord 0 = mid.key := (hruns mid List.mem_cons_self).2 p hp_mid
          rcases List.mem_append.mp he with h1 | h3
          · rcases List.mem_append.mp h1 with h1a | h1b
            · exact not_lt_of_ge (le_trans hqp.1 hqp.2.1) (hpE e h1a)
            · exact not_lt_of_ge (hpx ▸ hqp.2.1) (hpL e h1b).2
          · exact not_lt_of_ge (hpx ▸ hqp.1) (hpR e h3).2
        obtain ⟨hE_fst, hE_st, hE_pk, hE_corr⟩ :=
          streamEmptyQueries_spec P ThreeSidedQuery.contains baseSpace (qE ++ qL ++ qR) hELR_zero
        set tagged := mid.items.map fun p ↦ (true, p)
        have htag_snd : tagged.map Prod.snd = flattenRuns [mid] := by
          simp [tagged, List.map_map, Function.comp_def]
        have hqM_ok : ∀ e ∈ qM, e.2.xLo ≤ mid.key ∧ mid.key ≤ e.2.xHi ∧
            ∀ c : Fin cp.numColors,
              colorWeight (tagged.map Prod.snd) e.2.contains c =
                colorWeight cp.points e.2.contains c := by
          intro e he
          have he_in : e ∈ Qall := hp_perm.subset
            (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr he))))
          exact ⟨(hpM e he).1, (hpM e he).2, fun c ↦ by rw [htag_snd]; exact hcw_eq e he_in c⟩
        obtain ⟨hSw_perm, hSw_corr, hSw_pk, hSw_st⟩ :=
          hnode_sweep mid.key tagged qM (by simp [tagged]; omega)
            (fun e he ↦ by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
              exact ⟨fun h ↦ (by cases h),
                fun _ ↦ le_of_eq ((hruns mid List.mem_cons_self).2 p hp).symm⟩)
            hqM_ok
        have hsplit_perm : ((qE ++ qL ++ qR) ++ qM).Perm Qall := by
          have h1 : (qE ++ qL ++ qR ++ qM).Perm (qE ++ qL ++ qM ++ qR) := by
            rw [List.append_assoc (qE ++ qL), List.append_assoc (qE ++ qL)]
            exact List.Perm.append_left _ List.perm_append_comm
          exact h1.trans hp_perm
        have hlen_split := hsplit_perm.length_eq
        rw [List.length_append] at hlen_split
        have hK_M : (qM.map fun e ↦ outputComplexity P e.2.contains).sum ≤
            (Qall.map fun e ↦ outputComplexity P e.2.contains).sum := by
          have h1 := (hsplit_perm.map fun e ↦ outputComplexity P e.2.contains).sum_eq
          rw [List.map_append, List.sum_append] at h1; omega
        dsimp only [Qall]; simp only [solveThreeSidedRec]
        have hQall_len : (q0 :: qs0).length = Qall.length := rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [List.append_assoc, List.map_append, hE_fst]
          exact ((List.Perm.append_left _ hSw_perm).trans
            (by rw [← List.map_append]; exact hsplit_perm.map Prod.fst))
        · intro e he
          rcases List.mem_append.mp (hsplit_perm.symm.subset he) with h1 | h2
          · obtain ⟨out, hout, hcr⟩ := hE_corr e h1
            exact ⟨out, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hout))), hcr⟩
          · obtain ⟨out, hout, hcr⟩ := hSw_corr e h2
            rw [List.append_assoc]
            exact ⟨out, List.mem_append.mpr (Or.inr hout), hcr⟩
        · rw [hQall_len]
          change max (streamEmptyQueries (φ := φ) (W := W) baseSpace (qE ++ qL ++ qR)).peakSpace
            (max _ _) ≤ maxPeak + Qall.length
          rw [hE_pk]
          exact max_le (by dsimp only [maxPeak]; omega) (le_trans hSw_pk (by omega))
        · have htag_l : tagged.length = (flattenRuns [mid]).length := by
            simp [tagged]
          have hB_tag : (Bnode - 150) * tagged.length =
              (Bnode - 150) * (flattenRuns [mid]).length := by rw [htag_l]
          have hmul_k := Nat.mul_le_mul_left Q1 hK_M
          have hmul_q : qM.length * (Q0 - 2) + 2 * Qall.length ≤ Qall.length * (Q0 + 0 + 4) := by
            have h1 := Nat.mul_le_mul_right (Q0 - 2) (show qM.length ≤ Qall.length by omega)
            have h2 : Qall.length * (Q0 - 2) + 2 * Qall.length =
                Qall.length * (Q0 - 2 + 2) := by ring
            have h3 : Q0 - 2 + 2 ≤ Q0 + 0 + 4 := by dsimp only [Q0]; omega
            have h4 := Nat.mul_le_mul_left Qall.length h3
            omega
          have hB_l : (Bnode - 150) * (flattenRuns [mid]).length +
                (flattenRuns [mid]).length + 145 ≤
              Bnode * (flattenRuns [mid]).length := by
            have hmid_pos : 1 ≤ (flattenRuns [mid]).length := by
              rw [hmid_len]; exact List.length_pos_of_ne_nil (hruns mid List.mem_cons_self).1
            have h1 : (Bnode - 150) * (flattenRuns [mid]).length +
                150 * (flattenRuns [mid]).length =
                (Bnode - 150 + 150) * (flattenRuns [mid]).length := by ring
            have h2 : Bnode - 150 + 150 = Bnode :=
              Nat.sub_add_cancel (by dsimp only [Bnode]; omega)
            rw [h2] at h1
            omega
          have h1B : (0 + 1) * Bnode = Bnode := one_mul Bnode
          rw [h1B, hQall_len]
          let skelR := buildSweepSkelTimed
            (fun e : Bool × ColoredPoint 2 cp.numColors α W ↦ e.2.coord 1) s tagged
          let distR := distributeQueriesTimed skelR.val.1 skelR.val.2
            (fun e : ℕ × ThreeSidedQuery α ↦ e.2.yHi) qM
          let swBase := baseSpace + tagged.length + skelR.val.1.size + skelR.val.2 + qM.length + 2
          change skelR.steps + distR.steps + distR.val.2.length +
            (streamEmptyQueries (φ := φ) (W := W) swBase (distR.val.2.map Prod.snd)).steps +
            (twinSweep2D cp.origColor distR.val.1 skelR.val.1 [] [] [] swBase).steps ≤ _ at hSw_st
          change (partitionThreeSided mid.key Qall).steps +
            (streamEmptyQueries (φ := φ) (W := W) baseSpace (qE ++ qL ++ qR)).steps +
            mid.items.length + skelR.steps + distR.steps + distR.val.2.length +
            (streamEmptyQueries (φ := φ) (W := W) swBase (distR.val.2.map Prod.snd)).steps +
            (twinSweep2D cp.origColor distR.val.1 skelR.val.1 [] [] [] swBase).steps + 3 ≤
            Bnode * (flattenRuns [mid]).length + Qall.length * (Q0 + 0 + 4) +
              Q1 * (Qall.map fun e ↦ outputComplexity P e.2.contains).sum + 1
          omega
  | succ dX ih =>
    intro runs Qs hpw hruns hlenN hpow hcw_eq
    cases Qs with
    | nil =>
      refine ⟨List.Perm.refl [], fun _ h ↦ (by cases h),
        by simp only [solveThreeSidedRec, maxPeak]; omega, by simp [solveThreeSidedRec]⟩
    | cons q0 qs0 =>
      set Qall := q0 :: qs0
      cases runs with
      | nil =>
        have hE0 : ∀ e ∈ Qall, ∀ c : Fin φ, colorWeight P e.2.contains c = 0 := fun e he ↦
          hzero_transfer e.2 fun c ↦ by rw [← hcw_eq e he c]; simp [colorWeight_nil]
        obtain ⟨hfst, hst, hpk, hcorr⟩ :=
          streamEmptyQueries_spec P ThreeSidedQuery.contains baseSpace Qall hE0
        dsimp only [Qall]; simp only [solveThreeSidedRec]
        have hq_mul : Qall.length ≤ Qall.length * (Q0 + (dX + 1) + 4) :=
          Nat.le_mul_of_pos_right _ (by dsimp only [Q0]; omega)
        refine ⟨by rw [hfst], hcorr, by rw [hpk]; dsimp only [maxPeak]; omega, ?_⟩
        change (streamEmptyQueries (φ := φ) (W := W) baseSpace Qall).steps ≤ _
        rw [hst]
        have hQall_len : (q0 :: qs0).length = Qall.length := rfl
        rw [hQall_len]
        omega
      | cons r0 rs0 =>
        set allRuns := r0 :: rs0
        have hpos_r : 1 ≤ (flattenRuns allRuns).length := by
          have h1 := List.length_pos_of_ne_nil (hruns r0 List.mem_cons_self).1
          simp only [allRuns, flattenRuns_cons, List.length_append]
          omega
        obtain ⟨leftRuns, midRun, rightRuns, hsp, hcat, hL_half, hR_half⟩ :=
          splitWeightedMedian_spec allRuns hpos_r
        have hL_pow : (flattenRuns leftRuns).length ≤ 2 ^ dX := by
          have : 2 ^ (dX + 1) = 2 * 2 ^ dX := by rw [pow_succ']
          omega
        have hR_pow : (flattenRuns rightRuns).length ≤ 2 ^ dX := by
          have : 2 ^ (dX + 1) = 2 * 2 ^ dX := by rw [pow_succ']
          omega
        have hflat_split : flattenRuns allRuns =
            flattenRuns leftRuns ++ midRun.items ++ flattenRuns rightRuns := by
          rw [← hcat]; simp
        have hlen_split : (flattenRuns allRuns).length =
            (flattenRuns leftRuns).length + midRun.items.length +
              (flattenRuns rightRuns).length := by
          rw [hflat_split]; simp only [List.length_append]
        have hpw_cat : (leftRuns ++ midRun :: rightRuns).Pairwise (fun a b ↦ a.key < b.key) :=
          hcat.symm ▸ hpw
        have hpw_split := List.pairwise_append.mp hpw_cat
        have hpw_L := hpw_split.1
        have hpw_MR := List.pairwise_cons.mp hpw_split.2.1
        have hpw_R := hpw_MR.2
        have hruns_L : ∀ r ∈ leftRuns, r.items ≠ [] ∧ ∀ p ∈ r.items, p.coord 0 = r.key :=
          fun r hr ↦ hruns r (hcat ▸ List.mem_append.mpr (Or.inl hr))
        have hruns_M : midRun.items ≠ [] ∧ ∀ p ∈ midRun.items, p.coord 0 = midRun.key :=
          hruns midRun (hcat ▸ List.mem_append.mpr (Or.inr List.mem_cons_self))
        have hruns_R : ∀ r ∈ rightRuns, r.items ≠ [] ∧ ∀ p ∈ r.items, p.coord 0 = r.key :=
          fun r hr ↦ hruns r (hcat ▸ List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hr)))
        have hL_lt_xm : ∀ p ∈ flattenRuns leftRuns, p.coord 0 < midRun.key := by
          intro p hp
          simp only [flattenRuns_eq_flatten, List.mem_flatten, List.mem_map] at hp
          obtain ⟨its, ⟨r, hr, rfl⟩, hpi⟩ := hp
          rw [(hruns_L r hr).2 p hpi]
          exact hpw_split.2.2 r hr midRun List.mem_cons_self
        have hR_gt_xm : ∀ p ∈ flattenRuns rightRuns, midRun.key < p.coord 0 := by
          intro p hp
          simp only [flattenRuns_eq_flatten, List.mem_flatten, List.mem_map] at hp
          obtain ⟨its, ⟨r, hr, rfl⟩, hpi⟩ := hp
          rw [(hruns_R r hr).2 p hpi]
          exact hpw_MR.1 r hr
        obtain ⟨hp_st, hp_perm, hpE, hpL, hpM, hpR⟩ := partitionThreeSided_spec midRun.key Qall
        set qE := (partitionThreeSided midRun.key Qall).val.1
        set qL := (partitionThreeSided midRun.key Qall).val.2.1
        set qM := (partitionThreeSided midRun.key Qall).val.2.2.1
        set qR := (partitionThreeSided midRun.key Qall).val.2.2.2
        have hE_zero : ∀ e ∈ qE, ∀ c : Fin φ, colorWeight P e.2.contains c = 0 := by
          intro e he
          apply hzero_transfer e.2
          intro c
          apply colorWeight_eq_zero_of_forall_not
          intro p _ hqp
          exact not_lt_of_ge (le_trans hqp.1 hqp.2.1) (hpE e he)
        obtain ⟨hE_fst, hE_st, hE_pk, hE_corr⟩ :=
          streamEmptyQueries_spec P ThreeSidedQuery.contains baseSpace qE hE_zero
        set pL := flattenRuns leftRuns
        set pR := midRun.items ++ flattenRuns rightRuns
        set tagged := (pL.map fun p ↦ (false, p)) ++ (pR.map fun p ↦ (true, p))
        have htag_snd : tagged.map Prod.snd = flattenRuns allRuns := by
          simp [tagged, pL, pR, hflat_split, List.map_map, Function.comp_def, List.append_assoc]
        have htag_len : tagged.length = (flattenRuns allRuns).length := by
          have h := congrArg List.length htag_snd; rwa [List.length_map] at h
        have htag_xm : ∀ e ∈ tagged,
            (e.1 = false → e.2.coord 0 < midRun.key) ∧ (e.1 = true → midRun.key ≤ e.2.coord 0) := by
          intro e he
          rcases List.mem_append.mp he with h1 | h2
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
            exact ⟨fun _ ↦ hL_lt_xm p hp, fun h ↦ (by cases h)⟩
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
            refine ⟨fun h ↦ (by cases h), fun _ ↦ ?_⟩
            rcases List.mem_append.mp hp with hm | hr
            · exact le_of_eq (hruns_M.2 p hm).symm
            · exact le_of_lt (hR_gt_xm p hr)
        have hqM_ok : ∀ e ∈ qM, e.2.xLo ≤ midRun.key ∧ midRun.key ≤ e.2.xHi ∧
            ∀ c : Fin cp.numColors,
              colorWeight (tagged.map Prod.snd) e.2.contains c =
                colorWeight cp.points e.2.contains c := by
          intro e he
          have he_in : e ∈ Qall := hp_perm.subset
            (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr he))))
          exact ⟨(hpM e he).1, (hpM e he).2, fun c ↦ by rw [htag_snd]; exact hcw_eq e he_in c⟩
        obtain ⟨hSw_perm, hSw_corr, hSw_pk, hSw_st⟩ :=
          hnode_sweep midRun.key tagged qM (by omega) htag_xm hqM_ok
        -- Recursive hypotheses for `leftRuns` on `qL` and `rightRuns` on `qR`!
        have hcw_L : ∀ e ∈ qL, ∀ c : Fin cp.numColors,
            colorWeight (flattenRuns leftRuns) e.2.contains c =
              colorWeight cp.points e.2.contains c := by
          intro e he c
          have he_in : e ∈ Qall := hp_perm.subset (List.mem_append.mpr (Or.inl
            (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr he))))))
          rw [← hcw_eq e he_in c, hflat_split, colorWeight_append, colorWeight_append]
          have hM0 : colorWeight midRun.items e.2.contains c = 0 :=
            colorWeight_eq_zero_of_forall_not (inQ := e.2.contains)
              (fun p hp hqp ↦ not_lt_of_ge
                (by have hpx : p.coord 0 = midRun.key := hruns_M.2 p hp
                    rw [← hpx]; exact hqp.2.1) (hpL e he).2) c
          have hR0 : colorWeight (flattenRuns rightRuns) e.2.contains c = 0 :=
            colorWeight_eq_zero_of_forall_not (inQ := e.2.contains)
              (fun p hp hqp ↦ not_lt_of_ge (le_trans (le_of_lt (hR_gt_xm p hp)) hqp.2.1)
                (hpL e he).2) c
          rw [hM0, hR0, add_zero, add_zero]
        have hcw_R : ∀ e ∈ qR, ∀ c : Fin cp.numColors,
            colorWeight (flattenRuns rightRuns) e.2.contains c =
              colorWeight cp.points e.2.contains c := by
          intro e he c
          have he_in : e ∈ Qall := hp_perm.subset (List.mem_append.mpr (Or.inr he))
          rw [← hcw_eq e he_in c, hflat_split, colorWeight_append, colorWeight_append]
          have hL0 : colorWeight (flattenRuns leftRuns) e.2.contains c = 0 :=
            colorWeight_eq_zero_of_forall_not (inQ := e.2.contains)
              (fun p hp hqp ↦ not_lt_of_ge (le_trans hqp.1 (le_of_lt (hL_lt_xm p hp)))
                (hpR e he).2) c
          have hM0 : colorWeight midRun.items e.2.contains c = 0 :=
            colorWeight_eq_zero_of_forall_not (inQ := e.2.contains)
              (fun p hp hqp ↦ not_lt_of_ge
                (by have hpx : p.coord 0 = midRun.key := hruns_M.2 p hp
                    rw [← hpx]; exact hqp.1) (hpR e he).2) c
          rw [hL0, hM0, zero_add, zero_add]
        dsimp only [pL] at hlen_split
        have hL_leN : (flattenRuns leftRuns).length ≤ Nmax := by omega
        have hR_leN : (flattenRuns rightRuns).length ≤ Nmax := by omega
        obtain ⟨hL_perm, hL_corr, hL_pk, hL_st⟩ :=
          ih leftRuns qL hpw_L hruns_L hL_leN hL_pow hcw_L
        obtain ⟨hR_perm, hR_corr, hR_pk, hR_st⟩ :=
          ih rightRuns qR hpw_R hruns_R hR_leN hR_pow hcw_R
        -- Combine permutation, correctness, peak space, and step bounds!
        have h4_perm : (qE ++ qM ++ qL ++ qR).Perm Qall := by
          have h1 : (qE ++ qM ++ qL ++ qR).Perm (qE ++ qL ++ qM ++ qR) := by
            apply List.Perm.append_right
            rw [List.append_assoc, List.append_assoc]
            exact List.Perm.append_left _ List.perm_append_comm
          exact h1.trans hp_perm
        have hlen4 := h4_perm.length_eq
        simp only [List.length_append] at hlen4
        have hK4 := (h4_perm.map fun e ↦ outputComplexity P e.2.contains).sum_eq
        simp only [List.map_append, List.sum_append] at hK4
        have hsp' : splitWeightedMedian (r0 :: rs0) = some (leftRuns, midRun, rightRuns) := hsp
        have hQall_len : (q0 :: qs0).length = Qall.length := rfl
        have hall_len : (flattenRuns (r0 :: rs0)).length = (flattenRuns allRuns).length := rfl
        let skelR := buildSweepSkelTimed
          (fun e : Bool × ColoredPoint 2 cp.numColors α W ↦ e.2.coord 1) s tagged
        let distR := distributeQueriesTimed skelR.val.1 skelR.val.2
          (fun e : ℕ × ThreeSidedQuery α ↦ e.2.yHi) qM
        let swBase := baseSpace + tagged.length + skelR.val.1.size + skelR.val.2 + qM.length + 2
        dsimp only [Qall, allRuns]; simp only [solveThreeSidedRec, hsp']
        refine ⟨?_, ?_, ?_, ?_⟩
        · have hmap_eq : (((streamEmptyQueries (φ := φ) (W := W) baseSpace qE).trace ++
              (streamEmptyQueries (φ := φ) (W := W) swBase (distR.val.2.map Prod.snd)).trace ++
              (twinSweep2D cp.origColor distR.val.1 skelR.val.1 [] [] [] swBase).trace ++
              (solveThreeSidedRec s cp.origColor dX leftRuns qL baseSpace).trace ++
              (solveThreeSidedRec s cp.origColor dX rightRuns qR baseSpace).trace).map Prod.fst) =
            (streamEmptyQueries (φ := φ) (W := W) baseSpace qE).trace.map Prod.fst ++
              ((streamEmptyQueries (φ := φ) (W := W) swBase (distR.val.2.map Prod.snd)).trace ++
                (twinSweep2D cp.origColor distR.val.1 skelR.val.1 [] [] [] swBase).trace).map
                  Prod.fst ++
              (solveThreeSidedRec s cp.origColor dX leftRuns qL baseSpace).trace.map Prod.fst ++
              (solveThreeSidedRec s cp.origColor dX rightRuns qR baseSpace).trace.map Prod.fst := by
            simp [List.map_append, List.append_assoc]
          change (((streamEmptyQueries (φ := φ) (W := W) baseSpace qE).trace ++
              (streamEmptyQueries (φ := φ) (W := W) swBase (distR.val.2.map Prod.snd)).trace ++
              (twinSweep2D cp.origColor distR.val.1 skelR.val.1 [] [] [] swBase).trace ++
              (solveThreeSidedRec s cp.origColor dX leftRuns qL baseSpace).trace ++
              (solveThreeSidedRec s cp.origColor dX rightRuns qR baseSpace).trace).map
                Prod.fst).Perm (Qall.map Prod.fst)
          rw [hmap_eq, hE_fst]
          have h1 := ((List.Perm.append_left (qE.map Prod.fst) hSw_perm).append hL_perm).append
            hR_perm
          refine h1.trans ?_
          simpa [List.map_append] using h4_perm.map Prod.fst
        · intro e he
          have he4 := h4_perm.symm.subset he
          simp only [List.mem_append] at he4
          rcases he4 with ((h1 | h2) | h3) | h4
          · obtain ⟨out, hout, hcr⟩ := hE_corr e h1
            refine ⟨out, ?_, hcr⟩
            change (e.1, out) ∈ (streamEmptyQueries (φ := φ) (W := W) baseSpace qE).trace ++
              _ ++ _ ++ _ ++ _
            simp [hout]
          · obtain ⟨out, hout, hcr⟩ := hSw_corr e h2
            refine ⟨out, ?_, hcr⟩
            change (e.1, out) ∈ (streamEmptyQueries (φ := φ) (W := W) baseSpace qE).trace ++
              (streamEmptyQueries (φ := φ) (W := W) _ _).trace ++
              (twinSweep2D cp.origColor _ _ [] [] [] _).trace ++ _ ++ _
            simp only [List.mem_append] at hout ⊢
            rcases hout with h2a | h2b
            · exact Or.inl (Or.inl (Or.inl (Or.inr h2a)))
            · exact Or.inl (Or.inl (Or.inr h2b))
          · obtain ⟨out, hout, hcr⟩ := hL_corr e h3
            refine ⟨out, ?_, hcr⟩
            change (e.1, out) ∈ _ ++ _ ++ _ ++
              (solveThreeSidedRec s cp.origColor dX leftRuns qL baseSpace).trace ++ _
            simp [hout]
          · obtain ⟨out, hout, hcr⟩ := hR_corr e h4
            refine ⟨out, ?_, hcr⟩
            change (e.1, out) ∈ _ ++ _ ++ _ ++ _ ++
              (solveThreeSidedRec s cp.origColor dX rightRuns qR baseSpace).trace
            simp [hout]
        · rw [hQall_len]
          change max (max (streamEmptyQueries (φ := φ) (W := W) baseSpace qE).peakSpace
                (max _ _))
              (max (solveThreeSidedRec s cp.origColor dX leftRuns qL baseSpace).peakSpace
                (solveThreeSidedRec s cp.origColor dX rightRuns qR baseSpace).peakSpace) ≤
            maxPeak + Qall.length
          rw [hE_pk]
          exact max_le (max_le (by dsimp only [maxPeak]; omega) (le_trans hSw_pk (by omega)))
            (max_le (le_trans hL_pk (by omega)) (le_trans hR_pk (by omega)))
        · -- Sum the step bounds across `node`, `leftRuns`, and `rightRuns`!
          have hB_tag : (Bnode - 150) * tagged.length =
              (Bnode - 150) * (flattenRuns allRuns).length := by rw [htag_len]
          have hB_rec : (dX + 1) * Bnode * (flattenRuns leftRuns).length +
                (dX + 1) * Bnode * (flattenRuns rightRuns).length +
                Bnode * (flattenRuns allRuns).length ≤
              (dX + 1 + 1) * Bnode * (flattenRuns allRuns).length := by
            have h1 : (dX + 1) * Bnode * (flattenRuns leftRuns).length +
                (dX + 1) * Bnode * (flattenRuns rightRuns).length =
                (dX + 1) * Bnode * ((flattenRuns leftRuns).length +
                  (flattenRuns rightRuns).length) := by ring
            have h2 := Nat.mul_le_mul_left ((dX + 1) * Bnode)
              (show (flattenRuns leftRuns).length + (flattenRuns rightRuns).length ≤
                (flattenRuns allRuns).length by omega)
            have h3 : (dX + 1) * Bnode * (flattenRuns allRuns).length +
                Bnode * (flattenRuns allRuns).length =
                (dX + 1 + 1) * Bnode * (flattenRuns allRuns).length := by ring
            omega
          have hB_self : (Bnode - 150) * (flattenRuns allRuns).length +
                2 * (flattenRuns allRuns).length + 145 ≤ Bnode * (flattenRuns allRuns).length := by
            have h1 : (Bnode - 150) * (flattenRuns allRuns).length +
                150 * (flattenRuns allRuns).length =
                (Bnode - 150 + 150) * (flattenRuns allRuns).length := by ring
            rw [Nat.sub_add_cancel (by dsimp only [Bnode]; omega)] at h1
            omega
          have hQ_comb : qM.length * (Q0 - 2) + qL.length * (Q0 + dX + 4) +
                qR.length * (Q0 + dX + 4) + Qall.length + qE.length ≤
              Qall.length * (Q0 + (dX + 1) + 4) := by
            have h1 : qM.length * (Q0 - 2) ≤ qM.length * (Q0 + dX + 4) :=
              Nat.mul_le_mul_left qM.length (by omega)
            have h2 : (qM.length + qL.length + qR.length) * (Q0 + dX + 4) =
                qM.length * (Q0 + dX + 4) + qL.length * (Q0 + dX + 4) +
                  qR.length * (Q0 + dX + 4) := by ring
            have h3 : qE.length ≤ qE.length * (Q0 + dX + 4) :=
              Nat.le_mul_of_pos_right _ (by dsimp only [Q0]; omega)
            have h4 : (qE.length + qM.length + qL.length + qR.length) * (Q0 + dX + 4) =
                qE.length * (Q0 + dX + 4) + (qM.length + qL.length + qR.length) * (Q0 + dX + 4) :=
              by ring
            rw [hlen4] at h4
            have h5 : Qall.length * (Q0 + (dX + 1) + 4) =
                Qall.length * (Q0 + dX + 4) + Qall.length := by ring
            omega
          have hK_comb : Q1 * (qM.map fun e ↦ outputComplexity P e.2.contains).sum +
                Q1 * (qL.map fun e ↦ outputComplexity P e.2.contains).sum +
                Q1 * (qR.map fun e ↦ outputComplexity P e.2.contains).sum ≤
              Q1 * (Qall.map fun e ↦ outputComplexity P e.2.contains).sum := by
            have h1 : Q1 * (qM.map fun e ↦ outputComplexity P e.2.contains).sum +
                Q1 * (qL.map fun e ↦ outputComplexity P e.2.contains).sum +
                Q1 * (qR.map fun e ↦ outputComplexity P e.2.contains).sum =
                Q1 * ((qM.map fun e ↦ outputComplexity P e.2.contains).sum +
                  (qL.map fun e ↦ outputComplexity P e.2.contains).sum +
                  (qR.map fun e ↦ outputComplexity P e.2.contains).sum) := by ring
            rw [h1]
            exact Nat.mul_le_mul_left Q1 (by omega)
          rw [hall_len, hQall_len]
          change skelR.steps + distR.steps + distR.val.2.length +
            (streamEmptyQueries (φ := φ) (W := W) swBase (distR.val.2.map Prod.snd)).steps +
            (twinSweep2D cp.origColor distR.val.1 skelR.val.1 [] [] [] swBase).steps ≤ _ at hSw_st
          change (flattenRuns allRuns).length + (partitionThreeSided midRun.key Qall).steps +
            (streamEmptyQueries (φ := φ) (W := W) baseSpace qE).steps +
            tagged.length + skelR.steps + distR.steps + distR.val.2.length +
            (streamEmptyQueries (φ := φ) (W := W) swBase (distR.val.2.map Prod.snd)).steps +
            (twinSweep2D cp.origColor distR.val.1 skelR.val.1 [] [] [] swBase).steps +
            (solveThreeSidedRec s cp.origColor dX leftRuns qL baseSpace).steps +
            (solveThreeSidedRec s cp.origColor dX rightRuns qR baseSpace).steps + 5 ≤
            (dX + 1 + 1) * Bnode * (flattenRuns allRuns).length +
              Qall.length * (Q0 + (dX + 1) + 4) +
              Q1 * (Qall.map fun e ↦ outputComplexity P e.2.contains).sum + 1
          omega

/-- **Unlabeled 2D 3-Sided Offline Theorem (weighted/general-order version)** (`main.tex:990-997`):
Given `n` colored weighted points in `α²` (zero-sum-free `W`), `m_q` 3-sided queries
`[x₁, x₂] × (-∞, y]`, and parameter `2 ≤ s ≤ n`:
- Streamed answers satisfy `OfflineCorrect P ThreeSidedQuery.contains Qs run.trace`,
- Peak working space: `O(n + m_q)` (`≤ 80 * n + 2 * m_q`),
- Runtime: `O(n log² n * s log_s n + m_q log n + K log_s n)`, where `K = ∑ k_q`. -/
public theorem thm_offline_three_sided_2d_weighted {φ : ℕ} {α W : Type*} [LinearOrder α]
    [AddCommMonoid W] [DecidableEq W] (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    (P : PointSet 2 φ α W) (Qs : List (ThreeSidedQuery α))
    (s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ P.length) :
    let run := offlineThreeSided2D s P Qs
    let n := P.length
    let K := totalOutputComplexity P ThreeSidedQuery.contains Qs
    OfflineCorrect P ThreeSidedQuery.contains Qs run.trace ∧
      (run.peakSpace : ℝ) ≤ 80 * (n : ℝ) + 2 * (Qs.length : ℝ) ∧
      (run.steps : ℝ) ≤
        25000 * (n : ℝ) * (logBase 2 n) ^ 2 * ((s : ℝ) * logBase s n) +
        200 * (Qs.length : ℝ) * logBase 2 n +
        25 * (K : ℝ) * logBase s n := by
  have hn2 : 2 ≤ P.length := le_trans hs hsn
  have hmax_n : max 1 P.length = P.length := max_eq_right (by omega)
  have hclog2_ge1 : 1 ≤ Nat.clog 2 P.length := by
    have h1 := Nat.clog_mono_right 2 hn2
    have h2 : Nat.clog 2 2 = 1 := by decide
    omega
  have hmax_G : max 1 (Nat.clog 2 P.length) = Nat.clog 2 P.length := max_eq_right hclog2_ge1
  obtain ⟨hlog_s_ge1, hclog_s_le⟩ := nat_clog_le_two_mul_logBase hs hsn
  obtain ⟨hlog_2_ge1, hclog_2_le⟩ := nat_clog_le_two_mul_logBase (le_refl 2) hn2
  have hcast2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  rw [hcast2] at hlog_2_ge1 hclog_2_le
  have hprod_le : (Nat.clog s P.length : ℝ) * (Nat.clog 2 s : ℝ) ≤ 4 * logBase 2 P.length := by
    simpa only [Nat.cast_mul] using clog_mul_clog_le_four_logBase_two hs hsn
  have hclog_s_le_2 : (Nat.clog s P.length : ℝ) ≤ (Nat.clog 2 P.length : ℝ) := by
    exact_mod_cast Nat.clog_anti_left (by decide) hs
  have hlog2_le_n : logBase 2 P.length ≤ (P.length : ℝ) := logBase_two_le_self (by omega)
  have hL_le : ((Nat.clog s P.length + 1 : ℕ) : ℝ) ≤ 3 * logBase s P.length := by
    push_cast; linarith
  have hs_ge2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  dsimp only [offlineThreeSided2D]
  obtain ⟨hcp_nc, hcp_orig, hcp_len, hcp_st, hcp_q⟩ := compressColorsTimed_spec P
  set cp := (compressColorsTimed P).val
  have hsort := mergeSortTimed_spec (fun p : ColoredPoint 2 cp.numColors α W ↦ p.coord 0) cp.points
  set sorted := (mergeSortTimed (fun p : ColoredPoint 2 cp.numColors α W ↦ p.coord 0) cp.points).val
  obtain ⟨hflat, hpw, hall, _, hgrp_st⟩ :=
    groupByKey_spec (fun p : ColoredPoint 2 cp.numColors α W ↦ p.coord 0) sorted hsort.2.1
  set runs := (groupByKey (fun p : ColoredPoint 2 cp.numColors α W ↦ p.coord 0) sorted).val
  have hruns_perm : (flattenRuns runs).Perm cp.points := by rw [hflat]; exact hsort.1
  have hruns_len : (flattenRuns runs).length = P.length := hruns_perm.length_eq.trans hcp_len
  have hidx_p := indexQueriesAux_props 0 Qs
  have hidx_st : (indexQueriesAux 0 Qs).steps = Qs.length + 1 := hidx_p.2.1
  set depthX := Nat.clog 2 (max 1 cp.points.length)
  have hdX_eq : depthX = Nat.clog 2 P.length := by dsimp only [depthX]; rw [hcp_len, hmax_n]
  set baseSpace := (cp.points.length + cp.origColor.size + 1) + (cp.points.length + 1) +
    (Qs.length + 1) + (3 * cp.numColors + 3)
  have hpowX : (flattenRuns runs).length ≤ 2 ^ depthX := by
    rw [hruns_len, hdX_eq]; exact Nat.le_pow_clog (by decide) P.length
  obtain ⟨hRec_perm, hRec_corr, hRec_pk, hRec_st⟩ :=
    solveThreeSidedRec_spec hzero P cp (fun q ↦ hcp_q q.contains) s P.length baseSpace hs hcp_len
      depthX runs
      (indexQueriesAux 0 Qs).val hpw hall (by omega) hpowX
      (fun _ _ c ↦ colorWeight_perm hruns_perm _ c)
  have hK_eq : ((indexQueriesAux 0 Qs).val.map fun e ↦ outputComplexity P e.2.contains).sum =
      totalOutputComplexity P ThreeSidedQuery.contains Qs :=
    hidx_p.2.2.2.2.2.2 (fun q ↦ outputComplexity P q.contains)
  refine ⟨?_, ?_, ?_⟩
  · -- `OfflineCorrect`:
    refine ⟨?_, ?_, ?_⟩
    · have h1 := hRec_perm.length_eq
      simp only [List.length_map] at h1
      rw [h1, hidx_p.1]
    · exact hRec_perm.nodup_iff.mpr hidx_p.2.2.1
    · intro i
      have hi_mem : (i.val, Qs[i]) ∈ (indexQueriesAux 0 Qs).val := by
        simpa using hidx_p.2.2.2.2.1 i
      exact hRec_corr (i.val, Qs[i]) hi_mem
  · -- Peak working space `≤ 80 * n + 2 * m_q`!
    have hbase_le : baseSpace ≤ 6 * P.length + Qs.length + 6 := by
      dsimp only [baseSpace]; omega
    rw [hidx_p.1, hmax_n] at hRec_pk
    have hd_prod : ((Nat.clog s P.length * (Nat.clog 2 s + 2) : ℕ) : ℝ) ≤
        8 * logBase 2 P.length := by
      have hcast : ((Nat.clog s P.length * (Nat.clog 2 s + 2) : ℕ) : ℝ) =
          (Nat.clog s P.length : ℝ) * (Nat.clog 2 s : ℝ) + 2 * (Nat.clog s P.length : ℝ) := by
        push_cast; ring
      rw [hcast]; linarith
    have hpk_nat : (solveThreeSidedRec s cp.origColor depthX runs
        (indexQueriesAux 0 Qs).val baseSpace).peakSpace ≤
        26 * P.length + 2 * Qs.length + 4 * (Nat.clog s P.length * (Nat.clog 2 s + 2) + 1) + 18 :=
      le_trans hRec_pk (by omega)
    have hpkR : ((solveThreeSidedRec s cp.origColor depthX runs
        (indexQueriesAux 0 Qs).val baseSpace).peakSpace : ℝ) ≤
        26 * (P.length : ℝ) + 2 * (Qs.length : ℝ) +
          4 * (((Nat.clog s P.length * (Nat.clog 2 s + 2) : ℕ) : ℝ) + 1) + 18 := by
      exact_mod_cast hpk_nat
    have hn_R : (2 : ℝ) ≤ (P.length : ℝ) := by exact_mod_cast hn2
    linarith
  · -- Total runtime `≤ 25000 * n log² n * (s log_s n) + 200 * m_q log n + 25 * K log_s n`!
    rw [hruns_len, hidx_p.1, hK_eq, hmax_n, hmax_G, hdX_eq] at hRec_st
    have hsort_len : sorted.length = P.length := hsort.1.length_eq.trans hcp_len
    have hsort_st : (mergeSortTimed (fun p : ColoredPoint 2 cp.numColors α W ↦ p.coord 0)
        cp.points).steps ≤ 2 * P.length * Nat.clog 2 P.length + 3 * P.length + 3 := by
      have h1 := hsort.2.2; rw [hcp_len, hmax_n] at h1; omega
    set D := Nat.clog s P.length
    set G := Nat.clog 2 P.length
    set Bnode := 2 * G + (D + 1) * (Nat.clog 2 s + 10) + (D * (4 * s) + 1) * (42 * G + 260) + 780
    set Q0 := D * (Nat.clog 2 s + 4) + 2 * Nat.clog 2 (8 * P.length + 1) +
      14 * (D * (Nat.clog 2 s + 2) + 1) + 20
    have htot_nat :
        (compressColorsTimed P).steps +
          (mergeSortTimed (fun p : ColoredPoint 2 cp.numColors α W ↦ p.coord 0) cp.points).steps +
          (groupByKey (fun p : ColoredPoint 2 cp.numColors α W ↦ p.coord 0) sorted).steps +
          (indexQueriesAux 0 Qs).steps +
          (solveThreeSidedRec s cp.origColor depthX runs (indexQueriesAux 0 Qs).val baseSpace).steps
        ≤ (4 * P.length * G + (G + 1) * Bnode * P.length + 12 * P.length + 14) +
          Qs.length * (Q0 + G + 5) +
          (4 * (D + 1) + 3) * totalOutputComplexity P ThreeSidedQuery.contains Qs := by
      have hq_dist : Qs.length * (Q0 + G + 4) + Qs.length = Qs.length * (Q0 + G + 5) := by ring
      have h22 : 2 * P.length * G + 2 * P.length * G = 4 * P.length * G := by ring
      rw [hdX_eq]
      omega
    have htotR : (((compressColorsTimed P).steps +
          (mergeSortTimed (fun p : ColoredPoint 2 cp.numColors α W ↦ p.coord 0) cp.points).steps +
          (groupByKey (fun p : ColoredPoint 2 cp.numColors α W ↦ p.coord 0) sorted).steps +
          (indexQueriesAux 0 Qs).steps +
          (solveThreeSidedRec s cp.origColor depthX runs (indexQueriesAux 0 Qs).val
            baseSpace).steps : ℕ) : ℝ) ≤
        (4 * (P.length : ℝ) * (G : ℝ) + ((G + 1 : ℕ) : ℝ) * (Bnode : ℝ) * (P.length : ℝ) +
          12 * (P.length : ℝ) + 14) +
        (Qs.length : ℝ) * ((Q0 : ℝ) + (G : ℝ) + 5) +
        (4 * ((D + 1 : ℕ) : ℝ) + 3) *
          (totalOutputComplexity P ThreeSidedQuery.contains Qs : ℝ) := by
      exact_mod_cast htot_nat
    -- Bound `Bnode`:
    have hsLog_ge2 : (2 : ℝ) ≤ (s : ℝ) * logBase s P.length := by
      have h1 := le_mul_of_one_le_right (Nat.cast_nonneg s) hlog_s_ge1
      linarith
    have hBnode_R : (Bnode : ℝ) ≤
        6000 * logBase 2 P.length * ((s : ℝ) * logBase s P.length) := by
      have hcast : (Bnode : ℝ) =
          2 * (G : ℝ) + ((D + 1 : ℕ) : ℝ) * ((Nat.clog 2 s + 10 : ℕ) : ℝ) +
          ((D * (4 * s) + 1 : ℕ) : ℝ) * (42 * (G : ℝ) + 260) + 780 := by
        dsimp only [Bnode]; push_cast; ring
      rw [hcast]
      have h1 : ((D * (4 * s) + 1 : ℕ) : ℝ) ≤ 9 * ((s : ℝ) * logBase s P.length) := by
        dsimp only [D]; push_cast
        have hm := mul_le_mul_of_nonneg_right hclog_s_le (show (0 : ℝ) ≤ 4 * (s : ℝ) by positivity)
        linarith
      have h2 : 42 * (G : ℝ) + 260 ≤ 344 * logBase 2 P.length := by dsimp only [G]; linarith
      have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hclog2s_le : (Nat.clog 2 s : ℝ) ≤ (s : ℝ) := by
        exact_mod_cast (Nat.clog_le_iff_le_pow (by decide)).mpr (le_of_lt Nat.lt_two_pow_self)
      have h4 : ((D + 1 : ℕ) : ℝ) * ((Nat.clog 2 s + 10 : ℕ) : ℝ) ≤
          (3 * logBase s P.length) * (6 * (s : ℝ)) :=
        mul_le_mul hL_le (by push_cast; linarith) (by positivity) (by positivity)
      have h4' : 18 * (s : ℝ) * logBase s P.length ≤
          18 * (s : ℝ) * logBase s P.length * logBase 2 P.length :=
        le_mul_of_one_le_right (by positivity) hlog_2_ge1
      have hG_big : 2 * (G : ℝ) ≤ 4 * logBase 2 P.length * ((s : ℝ) * logBase s P.length) := by
        have ha : 2 * (G : ℝ) ≤ 4 * logBase 2 P.length := by dsimp only [G]; linarith
        exact le_trans ha (le_mul_of_one_le_right (by positivity) (by linarith))
      have hbase1 : (1 : ℝ) ≤ logBase 2 P.length * ((s : ℝ) * logBase s P.length) :=
        one_le_mul_of_one_le_of_one_le hlog_2_ge1 (by linarith)
      linarith
    have hG1_le : ((G + 1 : ℕ) : ℝ) ≤ 3 * logBase 2 P.length := by
      dsimp only [G]; push_cast; linarith
    have hterm_build :
        4 * (P.length : ℝ) * (G : ℝ) + ((G + 1 : ℕ) : ℝ) * (Bnode : ℝ) * (P.length : ℝ) +
          12 * (P.length : ℝ) + 14 ≤
        25000 * (P.length : ℝ) * (logBase 2 P.length) ^ 2 * ((s : ℝ) * logBase s P.length) := by
      have hm1 := mul_le_mul hG1_le hBnode_R (Nat.cast_nonneg _) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hm1 (Nat.cast_nonneg P.length)
      have hm2E : (3 * logBase 2 P.length) *
          (6000 * logBase 2 P.length * ((s : ℝ) * logBase s P.length)) * (P.length : ℝ) =
          18000 * (P.length : ℝ) * (logBase 2 P.length) ^ 2 * ((s : ℝ) * logBase s P.length) := by
        ring
      rw [hm2E] at hm2
      have hn_R : (2 : ℝ) ≤ (P.length : ℝ) := by exact_mod_cast hn2
      have hlin_le : 4 * (P.length : ℝ) * (G : ℝ) + 12 * (P.length : ℝ) + 14 ≤
          27 * (P.length : ℝ) * logBase 2 P.length := by
        have ha : 4 * (P.length : ℝ) * (G : ℝ) ≤ 4 * (P.length : ℝ) * (2 * logBase 2 P.length) :=
          mul_le_mul_of_nonneg_left hclog_2_le (by positivity)
        have hb : 19 * (P.length : ℝ) ≤ 19 * (P.length : ℝ) * logBase 2 P.length :=
          le_mul_of_one_le_right (by positivity) hlog_2_ge1
        linarith
      have hlin2 : (P.length : ℝ) * logBase 2 P.length ≤
          (P.length : ℝ) * (logBase 2 P.length) ^ 2 * ((s : ℝ) * logBase s P.length) := by
        have h1 : logBase 2 P.length ≤ logBase 2 P.length * logBase 2 P.length :=
          le_mul_of_one_le_right (by positivity) hlog_2_ge1
        have h2 : logBase 2 P.length * logBase 2 P.length ≤
            (logBase 2 P.length) ^ 2 * ((s : ℝ) * logBase s P.length) := by
          rw [sq]; exact le_mul_of_one_le_right (by positivity) (by linarith)
        have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (Nat.cast_nonneg P.length)
        linarith
      have hpos_big : 0 ≤ (P.length : ℝ) * (logBase 2 P.length) ^ 2 *
          ((s : ℝ) * logBase s P.length) := by positivity
      linarith
    -- Bound `Q0 + G + 5`:
    have hcl8 : (Nat.clog 2 (8 * P.length + 1) : ℝ) ≤ 6 * logBase 2 P.length := by
      have h1 : 8 * P.length + 1 ≤ 2 ^ (Nat.clog 2 P.length + 4) := by
        have hp := Nat.le_pow_clog (b := 2) (by decide) P.length
        have hpow : 2 ^ (Nat.clog 2 P.length + 4) = 16 * 2 ^ Nat.clog 2 P.length := by
          rw [pow_add]; norm_num; ring
        omega
      have hcR : (Nat.clog 2 (8 * P.length + 1) : ℝ) ≤ (Nat.clog 2 P.length : ℝ) + 4 := by
        exact_mod_cast (Nat.clog_le_iff_le_pow (by decide)).mpr h1
      linarith
    have hterm_q0 : (Qs.length : ℝ) * ((Q0 : ℝ) + (G : ℝ) + 5) ≤
        200 * (Qs.length : ℝ) * logBase 2 P.length := by
      have hQ0_cast : (Q0 : ℝ) =
          ((D * (Nat.clog 2 s + 4) : ℕ) : ℝ) + 2 * (Nat.clog 2 (8 * P.length + 1) : ℝ) +
          14 * (((D * (Nat.clog 2 s + 2) : ℕ) : ℝ) + 1) + 20 := by
        dsimp only [Q0]; push_cast; ring
      have hd2 : ((D * (Nat.clog 2 s + 2) : ℕ) : ℝ) ≤ 8 * logBase 2 P.length := by
        dsimp only [D]
        have hc : ((Nat.clog s P.length * (Nat.clog 2 s + 2) : ℕ) : ℝ) =
            (Nat.clog s P.length : ℝ) * (Nat.clog 2 s : ℝ) + 2 * (Nat.clog s P.length : ℝ) := by
          push_cast; ring
        rw [hc]; linarith
      have hd4 : ((D * (Nat.clog 2 s + 4) : ℕ) : ℝ) ≤ 12 * logBase 2 P.length := by
        dsimp only [D]
        have hc : ((Nat.clog s P.length * (Nat.clog 2 s + 4) : ℕ) : ℝ) =
            (Nat.clog s P.length : ℝ) * (Nat.clog 2 s : ℝ) + 4 * (Nat.clog s P.length : ℝ) := by
          push_cast; ring
        rw [hc]; linarith
      have h1 : (Q0 : ℝ) + (G : ℝ) + 5 ≤ 200 * logBase 2 P.length := by
        rw [hQ0_cast]; dsimp only [G]; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg Qs.length)
      linarith
    have hterm_q1 : (4 * ((D + 1 : ℕ) : ℝ) + 3) *
          (totalOutputComplexity P ThreeSidedQuery.contains Qs : ℝ) ≤
        25 * (totalOutputComplexity P ThreeSidedQuery.contains Qs : ℝ) * logBase s P.length := by
      have h1 : 4 * ((D + 1 : ℕ) : ℝ) + 3 ≤ 25 * logBase s P.length := by
        dsimp only [D]; linarith
      have h2 := mul_le_mul_of_nonneg_right h1
        (Nat.cast_nonneg (totalOutputComplexity P ThreeSidedQuery.contains Qs))
      linarith
    linarith

/-- **Unlabeled 2D 3-Sided Offline Theorem** (`main.tex:990-992`, unweighted `ℝ²`):
Given `n` colored points in `ℝ²`, `m_q` 3-sided queries `[x₁, x₂] × (-∞, y]`, and parameter
`2 ≤ s ≤ n`, answers all queries in a streaming fashion in
`O(n log² n * s log_s n + m_q log n + K log_s n)` time using `O(n + m_q)` working space. -/
public theorem thm_offline_three_sided_2d {φ : ℕ} (P : PointSet 2 φ ℝ ℕ)
    (Qs : List (ThreeSidedQuery ℝ)) (s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ P.length) :
    let run := offlineThreeSided2D s P Qs
    let n := P.length
    let K := totalOutputComplexity P ThreeSidedQuery.contains Qs
    OfflineCorrect P ThreeSidedQuery.contains Qs run.trace ∧
      (run.peakSpace : ℝ) ≤ 80 * (n : ℝ) + 2 * (Qs.length : ℝ) ∧
      (run.steps : ℝ) ≤
        25000 * (n : ℝ) * (logBase 2 n) ^ 2 * ((s : ℝ) * logBase s n) +
        200 * (Qs.length : ℝ) * logBase 2 n +
        25 * (K : ℝ) * logBase s n :=
  thm_offline_three_sided_2d_weighted (fun _ _ hab ↦ Nat.add_eq_zero_iff.mp hab) P Qs s hs hsn

end Papers.arxiv_2603_11898
