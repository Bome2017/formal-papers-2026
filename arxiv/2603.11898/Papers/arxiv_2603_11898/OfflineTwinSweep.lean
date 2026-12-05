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

public import Papers.arxiv_2603_11898.OfflineSweep2D

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6 Support: Simultaneous Twin-Path `y`-Sweep for 2D 3-Sided Offline Queries

Provides the tagged half-plane projections (`projLeft1D`, `projRight1D`) and the simultaneous
twin-path `y`-sweep (`twinSweep2D`) over a joint `y`-strip `SweepSkel`, maintaining two active
top-down stride-4 `PathFrame` stacks (`stackL` on `OrderDual α`, `stackR` on `α`) and accumulating
both halves of every crossing 3-sided query into ONE shared `ColorAcc` (`O(n_u + m_u)` space,
zero `O(K_u)` buffering).

## Main definitions

* `projLeft1D`, `projRight1D`, `twinSweep2D`.

## Main results

* `projLeftRight_length`, `colorWeight_projLeft_add_projRight`, `twinSweep2D_spec`.
-/

public section

namespace Papers.arxiv_2603_11898

/-! ### Tagged Half-Plane Projections (`projLeft1D` / `projRight1D`) -/

/-- Project `false`-tagged points `(false, p)` to 1D `OrderDual α` points keyed by `toDual p.x`. -/
public def projLeft1D {n' : ℕ} {α W : Type*}
    (xs : List (Bool × ColoredPoint 2 n' α W)) : PointSet 1 n' (OrderDual α) W :=
  xs.filterMap fun e ↦
    if e.1 then none else some ⟨fun _ ↦ OrderDual.toDual (e.2.coord 0), e.2.color, e.2.weight⟩

/-- Project `true`-tagged points `(true, p)` to 1D `α` points keyed by `p.x`. -/
public def projRight1D {n' : ℕ} {α W : Type*}
    (xs : List (Bool × ColoredPoint 2 n' α W)) : PointSet 1 n' α W :=
  xs.filterMap fun e ↦
    if e.1 then some ⟨fun _ ↦ e.2.coord 0, e.2.color, e.2.weight⟩ else none

public theorem projLeftRight_length {n' : ℕ} {α W : Type*}
    (xs : List (Bool × ColoredPoint 2 n' α W)) :
    (projLeft1D xs).length + (projRight1D xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    rcases a with ⟨b, p⟩
    cases b <;> simp [projLeft1D, projRight1D] at ih ⊢ <;> omega

public theorem projLeft1D_append {n' : ℕ} {α W : Type*}
    (xs ys : List (Bool × ColoredPoint 2 n' α W)) :
    projLeft1D (xs ++ ys) = projLeft1D xs ++ projLeft1D ys := by
  simp [projLeft1D]

public theorem projRight1D_append {n' : ℕ} {α W : Type*}
    (xs ys : List (Bool × ColoredPoint 2 n' α W)) :
    projRight1D (xs ++ ys) = projRight1D xs ++ projRight1D ys := by
  simp [projRight1D]

public theorem colorWeight_projLeft_add_projRight {n' : ℕ} {α W : Type*} [LinearOrder α]
    [AddCommMonoid W] (xm : α) (q : ThreeSidedQuery α) (hqL : q.xLo ≤ xm) (hqR : xm ≤ q.xHi)
    (xs : List (Bool × ColoredPoint 2 n' α W))
    (htag : ∀ e ∈ xs, (e.1 = false → e.2.coord 0 < xm) ∧ (e.1 = true → xm ≤ e.2.coord 0))
    (hy : ∀ e ∈ xs, e.2.coord 1 ≤ q.yHi) (c : Fin n') :
    colorWeight (projLeft1D xs) (fun u ↦ u 0 ≤ OrderDual.toDual q.xLo) c +
      colorWeight (projRight1D xs) (fun u ↦ u 0 ≤ q.xHi) c =
      colorWeight (xs.map Prod.snd) q.contains c := by
  induction xs with
  | nil => simp [projLeft1D, projRight1D, colorWeight_nil]
  | cons a tl ih =>
    rcases a with ⟨b, p⟩
    have htag_a := htag (b, p) List.mem_cons_self
    have hy_a : p.coord 1 ≤ q.yHi := hy (b, p) List.mem_cons_self
    have ih' := ih (fun e he ↦ htag e (List.mem_cons_of_mem _ he))
      (fun e he ↦ hy e (List.mem_cons_of_mem _ he))
    have hcons : p :: tl.map Prod.snd = [p] ++ tl.map Prod.snd := rfl
    rw [List.map_cons, hcons, colorWeight_append, colorWeight_singleton]
    cases b with
    | false =>
      have hp_lt : p.coord 0 < xm := htag_a.1 rfl
      have hp_le_xHi : p.coord 0 ≤ q.xHi := le_trans (le_of_lt hp_lt) hqR
      have hiff : q.contains p.coord ↔ OrderDual.toDual (p.coord 0) ≤ OrderDual.toDual q.xLo := by
        simp only [ThreeSidedQuery.contains_iff, OrderDual.toDual_le_toDual]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hp_le_xHi, hy_a⟩⟩
      let pL : ColoredPoint 1 n' (OrderDual α) W :=
        ⟨fun _ ↦ OrderDual.toDual (p.coord 0), p.color, p.weight⟩
      have hL_eq : projLeft1D ((false, p) :: tl) = [pL] ++ projLeft1D tl := rfl
      have hR_eq : projRight1D ((false, p) :: tl) = projRight1D tl := rfl
      rw [hL_eq, hR_eq, colorWeight_append, colorWeight_singleton, add_assoc, ih']
      congr 1
      by_cases hc : p.color = c
      · by_cases hq : OrderDual.toDual (p.coord 0) ≤ OrderDual.toDual q.xLo
        · have hq' : q.contains p.coord := hiff.mpr hq
          simp only [pL, hc, hq, hq', and_self, ↓reduceIte]
        · have hq' : ¬ q.contains p.coord := fun h ↦ hq (hiff.mp h)
          simp only [pL, hc, hq, hq', false_and, ↓reduceIte]
      · simp only [pL, hc, and_false, ↓reduceIte]
    | true =>
      have hp_ge : xm ≤ p.coord 0 := htag_a.2 rfl
      have hp_ge_xLo : q.xLo ≤ p.coord 0 := le_trans hqL hp_ge
      have hiff : q.contains p.coord ↔ p.coord 0 ≤ q.xHi := by
        simp only [ThreeSidedQuery.contains_iff]
        exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨hp_ge_xLo, h, hy_a⟩⟩
      let pR : ColoredPoint 1 n' α W := ⟨fun _ ↦ p.coord 0, p.color, p.weight⟩
      have hL_eq : projLeft1D ((true, p) :: tl) = projLeft1D tl := rfl
      have hR_eq : projRight1D ((true, p) :: tl) = [pR] ++ projRight1D tl := rfl
      rw [hL_eq, hR_eq, colorWeight_append, colorWeight_singleton, add_left_comm, ih']
      congr 1
      by_cases hc : p.color = c
      · by_cases hq : p.coord 0 ≤ q.xHi
        · have hq' : q.contains p.coord := hiff.mpr hq
          simp only [pR, hc, hq, hq', and_self, ↓reduceIte]
        · have hq' : ¬ q.contains p.coord := fun h ↦ hq (hiff.mp h)
          simp only [pR, hc, hq, hq', false_and, ↓reduceIte]
      · simp only [pR, hc, and_false, ↓reduceIte]

/-! ### Part 1: Simultaneous Twin-Path `y`-Sweep (`twinSweep2D`) -/

/-- Twin bottom-up `y`-sweep over a joint `y`-strip `SweepSkel`, maintaining `stackL` (for `P_L`
on `OrderDual α`) and `stackR` (for `P_R'` on `α`) simultaneously and answering both halves of
each crossing query directly into ONE shared `ColorAcc` (zero `O(K)` buffering). -/
public def twinSweep2D {φ n' : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W] [DecidableEq W]
    (origColor : Array (Fin φ))
    (buckets : Array (List (ℕ × (ℕ × ThreeSidedQuery α)))) :
    SweepSkel α (Bool × ColoredPoint 2 n' α W) →
      List (PathFrame n' (OrderDual α) W) → List (PathFrame n' α W) →
      List (Bool × ColoredPoint 2 n' α W) → ℕ →
      StreamRun (List (ℕ × List (Fin φ × W)))
  | .empty, _, _, _, curSpace => ⟨[], 1, curSpace⟩
  | .xLeaf lid _ pts, stackL, stackR, _, curSpace =>
    let pL := projLeft1D pts
    let pR := projRight1D pts
    let rDsL := OneDimDominanceDS.buildTimed pL
    let rDsR := OneDimDominanceDS.buildTimed pR
    let parL := (stackL.head?.map PathFrame.cat).getD #[]
    let parR := (stackR.head?.map PathFrame.cat).getD #[]
    let rCatL := buildPathCatTimed rDsL.val.hive.topCatalog parL
    let rCatR := buildPathCatTimed rDsR.val.hive.topCatalog parR
    let fL : PathFrame n' (OrderDual α) W := ⟨rCatL.val, some rDsL.val⟩
    let fR : PathFrame n' α W := ⟨rCatR.val, some rDsR.val⟩
    let stackL' := fL :: stackL
    let stackR' := fR :: stackR
    let leafSpace := curSpace + fL.size + fR.size
    let b := (buckets[lid]?.getD []).map Prod.snd
    let rAns := answerBucket origColor leafSpace
      (fun q acc ↦
        let r1 := queryActivePath2D stackL' (OrderDual.toDual q.xLo) acc
        let r2 := queryActivePath2D stackR' q.xHi r1.val
        ⟨r2.val, r1.steps + r2.steps⟩) b
    ⟨rAns.trace,
      pts.length + rDsL.steps + rDsR.steps + rCatL.steps + rCatR.steps + b.length + rAns.steps + 3,
      rAns.peakSpace⟩
  | .level root, stackL, stackR, _, curSpace =>
    let r := twinSweep2D origColor buckets root stackL stackR [] curSpace
    ⟨r.trace, r.steps + 1, r.peakSpace⟩
  | .router _ l r, stackL, stackR, prefAcc, curSpace =>
    let parL := (stackL.head?.map PathFrame.cat).getD #[]
    let parR := (stackR.head?.map PathFrame.cat).getD #[]
    let rCatL := buildPathCatTimed ([] : List (OrderDual α × Option ℕ)) parL
    let rCatR := buildPathCatTimed ([] : List (α × Option ℕ)) parR
    let fL : PathFrame n' (OrderDual α) W := ⟨rCatL.val, none⟩
    let fR : PathFrame n' α W := ⟨rCatR.val, none⟩
    let stackL' := fL :: stackL
    let stackR' := fR :: stackR
    let midSpace := curSpace + fL.size + fR.size
    let rL := twinSweep2D origColor buckets l stackL' stackR' prefAcc midSpace
    let lPts := l.points
    let prefR := prefAcc ++ lPts
    let transSpace := midSpace + prefAcc.length + lPts.length + 1
    let rR := twinSweep2D origColor buckets r stackL' stackR' prefR (midSpace + lPts.length)
    ⟨rL.trace ++ rR.trace,
      rCatL.steps + rCatR.steps + rL.steps + prefAcc.length + l.size + rR.steps + 2,
      max (max rL.peakSpace transSpace) rR.peakSpace⟩
  | .strip _ child, stackL, stackR, prefAcc, curSpace =>
    let pL := projLeft1D prefAcc
    let pR := projRight1D prefAcc
    let rDsL := OneDimDominanceDS.buildTimed pL
    let rDsR := OneDimDominanceDS.buildTimed pR
    let parL := (stackL.head?.map PathFrame.cat).getD #[]
    let parR := (stackR.head?.map PathFrame.cat).getD #[]
    let rCatL := buildPathCatTimed rDsL.val.hive.topCatalog parL
    let rCatR := buildPathCatTimed rDsR.val.hive.topCatalog parR
    let fL : PathFrame n' (OrderDual α) W := ⟨rCatL.val, some rDsL.val⟩
    let fR : PathFrame n' α W := ⟨rCatR.val, some rDsR.val⟩
    let rCh := twinSweep2D origColor buckets child (fL :: stackL) (fR :: stackR) []
      (curSpace + fL.size + fR.size)
    ⟨rCh.trace,
      prefAcc.length + rDsL.steps + rDsR.steps + rCatL.steps + rCatR.steps + rCh.steps + 3,
      rCh.peakSpace⟩


public theorem twinSweep2D_spec {φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    (P : PointSet 2 φ α W) (cp : CompressedPointSet 2 φ α W)
    (hcomp : ∀ q : ThreeSidedQuery α,
      outputComplexity cp.points q.contains = outputComplexity P q.contains ∧
      ∀ out : List (Fin cp.numColors × W),
        CorrectReport cp.points q.contains out →
        CorrectReport P q.contains (decompressReport cp.origColor out).val ∧
        (decompressReport cp.origColor out).steps = outputComplexity P q.contains + 1)
    (xm : α)
    (rootSkel : SweepSkel α (Bool × ColoredPoint 2 cp.numColors α W))
    (htag_all : ∀ e ∈ rootSkel.points,
      (e.1 = false → e.2.coord 0 < xm) ∧ (e.1 = true → xm ≤ e.2.coord 0))
    (buckets : Array (List (ℕ × (ℕ × ThreeSidedQuery α))))
    (numLeaves s maxDepth baseSpace : ℕ)
    (hB_sz : buckets.size = numLeaves)
    (hB_rt : ∀ (lid : Fin numLeaves) (b : List (ℕ × (ℕ × ThreeSidedQuery α)))
      (e : ℕ × (ℕ × ThreeSidedQuery α)),
      buckets[lid.val]? = some b → e ∈ b →
        (routeSweepQuery rootSkel e.2.2.yHi).val = some lid.val)
    (hB_mid : ∀ (lid : Fin numLeaves) (b : List (ℕ × (ℕ × ThreeSidedQuery α)))
      (e : ℕ × (ℕ × ThreeSidedQuery α)),
      buckets[lid.val]? = some b → e ∈ b →
        e.2.2.xLo ≤ xm ∧ xm ≤ e.2.2.xHi ∧
        ∀ c : Fin cp.numColors,
          colorWeight (rootSkel.points.map Prod.snd) e.2.2.contains c =
            colorWeight cp.points e.2.2.contains c)
    (nd : SweepSkel α (Bool × ColoredPoint 2 cp.numColors α W)) :
    let Nu := rootSkel.points.length
    let Gu := max 1 (Nat.clog 2 (max 1 Nu))
    let C1d := 42 * Gu + 260
    let Q0 := 2 * Nat.clog 2 (8 * Nu + 1) + 14 * (maxDepth * (Nat.clog 2 s + 2) + 1) + 12
    let Q1 := 4 * (maxDepth + 1) + 3
    let maxPeak := baseSpace + 12 * Nu + 4 * (maxDepth * (Nat.clog 2 s + 2) + 1) + 6
    -- Part 1: `ValidTree`
    (∀ {depth id0 id1 : ℕ}, depth ≤ maxDepth → id1 ≤ numLeaves →
      nd.ValidTree (fun e ↦ e.2.coord 1) s depth id0 id1 →
      ∀ (stL : List (PathFrame cp.numColors (OrderDual α) W))
        (stR : List (PathFrame cp.numColors α W))
        (psL : List (PointSet 1 cp.numColors (OrderDual α) W))
        (psR : List (PointSet 1 cp.numColors α W))
        (ancPts rightPts : List (Bool × ColoredPoint 2 cp.numColors α W))
        (activePref curSpace : ℕ),
        PathStackValid stL psL → PathStackValid stR psR →
        psL.flatten.Perm (projLeft1D ancPts) → psR.flatten.Perm (projRight1D ancPts) →
        (ancPts ++ nd.points ++ rightPts).Perm rootSkel.points →
        (∀ p ∈ ancPts, ∀ u ∈ nd.points, p.2.coord 1 < u.2.coord 1) →
        (∀ qy lid, id0 ≤ lid → lid < id1 →
          (routeSweepQuery rootSkel qy).val = some lid →
          (routeSweepQuery nd qy).val = some lid ∧ ∀ p ∈ rightPts, qy < p.2.coord 1) →
        stL.length + depth * (Nat.clog 2 s + 2) ≤ maxDepth * (Nat.clog 2 s + 2) →
        stR.length + depth * (Nat.clog 2 s + 2) ≤ maxDepth * (Nat.clog 2 s + 2) →
        activeDsCount stL + depth ≤ maxDepth → activeDsCount stR + depth ≤ maxDepth →
        stackDsSize stL + stackDsSize stR ≤
          6 * ancPts.length + activeDsCount stL + activeDsCount stR →
        3 * (stackCatSum stL + stackCatSum stR) + (headCatSize stL + headCatSize stR) ≤
          8 * ancPts.length →
        activePref ≤ ancPts.length →
        curSpace ≤ baseSpace + stackLiveSpace stL + stackLiveSpace stR + activePref →
        let r := twinSweep2D cp.origColor buckets nd stL stR [] curSpace
        let bs := (sliceBuckets buckets id0 id1).map Prod.snd
        r.trace.map Prod.fst = bs.map Prod.fst ∧
          (∀ e ∈ bs, ∃ out, (e.1, out) ∈ r.trace ∧ CorrectReport P e.2.contains out) ∧
          r.peakSpace ≤ maxPeak ∧
          r.steps ≤ headCatSize stL + headCatSize stR +
            (depth * (4 * s) + 1) * C1d * nd.points.length + 120 * nd.nodeCount +
            bs.length * Q0 + Q1 * (bs.map fun e ↦ outputComplexity P e.2.contains).sum) ∧
    -- Part 2: `ValidRouter`
    (∀ {depth rtH strips id0 id1 : ℕ}, depth + 1 ≤ maxDepth →
      rtH ≤ Nat.clog 2 s + 1 → id1 ≤ numLeaves →
      nd.ValidRouter (fun e ↦ e.2.coord 1) s depth rtH strips id0 id1 →
      ∀ (stL : List (PathFrame cp.numColors (OrderDual α) W))
        (stR : List (PathFrame cp.numColors α W))
        (psL : List (PointSet 1 cp.numColors (OrderDual α) W))
        (psR : List (PointSet 1 cp.numColors α W))
        (ancPts prefAcc rightPts : List (Bool × ColoredPoint 2 cp.numColors α W))
        (activePref curSpace M_lvl : ℕ),
        PathStackValid stL psL → PathStackValid stR psR →
        psL.flatten.Perm (projLeft1D ancPts) → psR.flatten.Perm (projRight1D ancPts) →
        (ancPts ++ prefAcc ++ nd.points ++ rightPts).Perm rootSkel.points →
        (∀ p ∈ ancPts, ∀ u ∈ prefAcc ++ nd.points, p.2.coord 1 < u.2.coord 1) →
        (∀ p ∈ prefAcc, ∀ u ∈ nd.points, p.2.coord 1 < u.2.coord 1) →
        (∀ qy lid, id0 ≤ lid → lid < id1 →
          (routeSweepQuery rootSkel qy).val = some lid →
          (routeSweepQuery nd qy).val = some lid ∧ ∀ p ∈ rightPts, qy < p.2.coord 1) →
        prefAcc.length + nd.points.length ≤ M_lvl →
        stL.length + rtH + 1 + depth * (Nat.clog 2 s + 2) ≤ maxDepth * (Nat.clog 2 s + 2) →
        stR.length + rtH + 1 + depth * (Nat.clog 2 s + 2) ≤ maxDepth * (Nat.clog 2 s + 2) →
        activeDsCount stL + depth + 1 ≤ maxDepth → activeDsCount stR + depth + 1 ≤ maxDepth →
        stackDsSize stL + stackDsSize stR ≤
          6 * ancPts.length + activeDsCount stL + activeDsCount stR →
        3 * (stackCatSum stL + stackCatSum stR) + (headCatSize stL + headCatSize stR) ≤
          8 * ancPts.length →
        activePref ≤ ancPts.length →
        curSpace ≤ baseSpace + stackLiveSpace stL + stackLiveSpace stR + activePref +
          prefAcc.length →
        let r := twinSweep2D cp.origColor buckets nd stL stR prefAcc curSpace
        let bs := (sliceBuckets buckets id0 id1).map Prod.snd
        r.trace.map Prod.fst = bs.map Prod.fst ∧
          (∀ e ∈ bs, ∃ out, (e.1, out) ∈ r.trace ∧ CorrectReport P e.2.contains out) ∧
          r.peakSpace ≤ maxPeak ∧
          r.steps ≤ headCatSize stL + headCatSize stR + (2 * strips - 1) * C1d * M_lvl +
            (depth * (4 * s) + 1) * C1d * nd.points.length + 120 * nd.nodeCount +
            bs.length * Q0 + Q1 * (bs.map fun e ↦ outputComplexity P e.2.contains).sum) := by
  dsimp only
  set Nu := rootSkel.points.length
  set Gu := max 1 (Nat.clog 2 (max 1 Nu))
  set C1d := 42 * Gu + 260
  set Q0 := 2 * Nat.clog 2 (8 * Nu + 1) + 14 * (maxDepth * (Nat.clog 2 s + 2) + 1) + 12
  set Q1 := 4 * (maxDepth + 1) + 3
  set maxPeak := baseSpace + 12 * Nu + 4 * (maxDepth * (Nat.clog 2 s + 2) + 1) + 6
  have hmd_le : maxDepth ≤ maxDepth * (Nat.clog 2 s + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  induction nd with
  | empty =>
    refine ⟨fun {depth id0 id1} _ _ hval stL stR _ _ ancPts _ activePref curSpace
        _ _ _ _ hperm _ _ hlenL hlenR hdsL hdsR hdsSz htel hactP hcur ↦ ?_,
      fun _ _ _ hval ↦ False.elim hval⟩
    have hval := hval.empty_eq; subst hval
    have hancN : ancPts.length ≤ Nu := by
      have hl := hperm.length_eq
      simp only [SweepSkel.points_empty, List.length_append, List.length_nil] at hl; omega
    have hliveL := stackLiveSpace_eq stL
    have hliveR := stackLiveSpace_eq stR
    refine ⟨by simp [twinSweep2D, sliceBuckets_self], fun _ h ↦ by simp [sliceBuckets_self] at h,
      by simp only [twinSweep2D, maxPeak]; omega,
      by simp only [twinSweep2D, SweepSkel.nodeCount_empty]; omega⟩
  | xLeaf lid y0 pts =>
    refine ⟨fun {depth id0 id1} hdepth hid1 hval stL stR psL psR ancPts rightPts activePref
        curSpace hstVL hstVR hstPL hstPR hperm hanc_lt hrt_in hlenL hlenR hdsL hdsR hdsSz htel
        hactP hcur ↦ ?_,
      fun _ _ _ hval ↦ False.elim hval⟩
    obtain ⟨rfl, rfl, hpts_ne, hpts_key⟩ := hval
    have hpts_pos : 1 ≤ pts.length := List.length_pos_of_ne_nil hpts_ne
    have htotN : ancPts.length + pts.length ≤ Nu := by
      have hl := hperm.length_eq
      simp only [SweepSkel.points_xLeaf, List.length_append] at hl; omega
    have hlenLR := projLeftRight_length pts
    obtain ⟨h1L_sz, h1L_cat, h1L_pw, h1L_st, _, _⟩ :=
      lemma_1d_dominance_fc_weighted hzero (projLeft1D pts)
    obtain ⟨h1R_sz, h1R_cat, h1R_pw, h1R_st, _, _⟩ :=
      lemma_1d_dominance_fc_weighted hzero (projRight1D pts)
    set rDsL := OneDimDominanceDS.buildTimed (projLeft1D pts)
    set rDsR := OneDimDominanceDS.buildTimed (projRight1D pts)
    set parL := (stL.head?.map PathFrame.cat).getD #[]
    set parR := (stR.head?.map PathFrame.cat).getD #[]
    obtain ⟨hcatL_sz, hcatL_st, _, _⟩ :=
      buildPathCatTimed_spec rDsL.val.hive.topCatalog parL h1L_pw (pathStackValid_head_pw hstVL)
    obtain ⟨hcatR_sz, hcatR_st, _, _⟩ :=
      buildPathCatTimed_spec rDsR.val.hive.topCatalog parR h1R_pw (pathStackValid_head_pw hstVR)
    set rCatL := buildPathCatTimed rDsL.val.hive.topCatalog parL
    set rCatR := buildPathCatTimed rDsR.val.hive.topCatalog parR
    set fL : PathFrame cp.numColors (OrderDual α) W := ⟨rCatL.val, some rDsL.val⟩
    set fR : PathFrame cp.numColors α W := ⟨rCatR.val, some rDsR.val⟩
    set stL' := fL :: stL
    set stR' := fR :: stR
    have hstVL' := push_pathStackValid_some hzero hstVL (projLeft1D pts)
    have hstVR' := push_pathStackValid_some hzero hstVR (projRight1D pts)
    rw [headCatSize_eq stL] at hcatL_sz hcatL_st
    rw [headCatSize_eq stR] at hcatR_sz hcatR_st
    have htel' : 3 * (stackCatSum stL' + stackCatSum stR') +
        (headCatSize stL' + headCatSize stR') ≤ 8 * (ancPts.length + pts.length) := by
      simp only [stL', stR', stackCatSum_cons, headCatSize_cons, fL, fR]; omega
    have hleaf_pk : curSpace + fL.size + fR.size ≤ maxPeak := by
      have hlL := stackLiveSpace_eq stL'
      have hlR := stackLiveSpace_eq stR'
      have hliveL : stackLiveSpace stL' = fL.size + stackLiveSpace stL := rfl
      have hliveR : stackLiveSpace stR' = fR.size + stackLiveSpace stR := rfl
      have hds' : stackDsSize stL' + stackDsSize stR' ≤
          6 * (ancPts.length + pts.length) + (activeDsCount stL + 1) + (activeDsCount stR + 1) := by
        simp only [stL', stR', stackDsSize_cons, fL, fR]; omega
      have hlnL' : stL'.length ≤ maxDepth * (Nat.clog 2 s + 2) + 1 := by
        simp only [stL', List.length_cons]; omega
      have hlnR' : stR'.length ≤ maxDepth * (Nat.clog 2 s + 2) + 1 := by
        simp only [stR', List.length_cons]; omega
      dsimp only [maxPeak]
      omega
    have hid_lt : lid < buckets.size := by omega
    have hb_eq : (buckets[lid]?.getD []).map Prod.snd =
        (sliceBuckets buckets lid (lid + 1)).map Prod.snd := by
      rw [Array.getElem?_eq_getElem hid_lt, Option.getD_some, sliceBuckets_succ buckets lid hid_lt]
    have hsolve : ∀ e ∈ (sliceBuckets buckets lid (lid + 1)).map Prod.snd,
        let r1 := queryActivePath2D stL' (OrderDual.toDual e.2.xLo) (ColorAcc.empty cp.numColors W)
        let r2 := queryActivePath2D stR' e.2.xHi r1.val
        let r := (⟨r2.val, r1.steps + r2.steps⟩ : Timed (ColorAcc cp.numColors W))
        r.val.Valid ∧
        (∀ c : Fin cp.numColors, r.val.totals c = colorWeight cp.points e.2.contains c) ∧
        r.steps ≤ (Q0 - 5) + (Q1 - 3) * outputComplexity cp.points e.2.contains := by
      intro e he
      obtain ⟨eRaw, heRaw, rfl⟩ := List.mem_map.mp he
      have hgetB : buckets[lid]? = some buckets[lid] := Array.getElem?_eq_getElem hid_lt
      have he_b : eRaw ∈ buckets[lid] := by rwa [sliceBuckets_succ buckets lid hid_lt] at heRaw
      have hrt_e : (routeSweepQuery rootSkel eRaw.2.2.yHi).val = some lid :=
        hB_rt ⟨lid, by omega⟩ buckets[lid] eRaw hgetB he_b
      obtain ⟨hqL, hqR, hcw_root⟩ := hB_mid ⟨lid, by omega⟩ buckets[lid] eRaw hgetB he_b
      obtain ⟨hrt_leaf, hright_gt⟩ := hrt_in eRaw.2.2.yHi lid le_rfl (by omega) hrt_e
      obtain ⟨hy0_le, _⟩ := routeSweepQuery_xLeaf hrt_leaf
      obtain ⟨hv1, htot1, hst1⟩ := queryActivePath2D_spec hzero stL' (projLeft1D pts :: psL) hstVL'
        (OrderDual.toDual eRaw.2.2.xLo) (ColorAcc.empty cp.numColors W) (ColorAcc.valid_empty _ _)
      obtain ⟨hv2, htot2, hst2⟩ := queryActivePath2D_spec hzero stR' (projRight1D pts :: psR) hstVR'
        eRaw.2.2.xHi _ hv1
      have hfpL : (projLeft1D pts :: psL).flatten.Perm (projLeft1D (pts ++ ancPts)) := by
        rw [List.flatten_cons, projLeft1D_append]; exact hstPL.append_left _
      have hfpR : (projRight1D pts :: psR).flatten.Perm (projRight1D (pts ++ ancPts)) := by
        rw [List.flatten_cons, projRight1D_append]; exact hstPR.append_left _
      have htag_pa : ∀ u ∈ pts ++ ancPts,
          (u.1 = false → u.2.coord 0 < xm) ∧ (u.1 = true → xm ≤ u.2.coord 0) := by
        intro u hu
        apply htag_all u
        apply hperm.subset
        rcases List.mem_append.mp hu with h1 | h2
        · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h1)))
        · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h2)))
      have hy_pa : ∀ u ∈ pts ++ ancPts, u.2.coord 1 ≤ eRaw.2.2.yHi := by
        intro u hu
        rcases List.mem_append.mp hu with h1 | h2
        · have hu_eq : u.2.coord 1 = y0 := hpts_key u h1
          rw [hu_eq]; exact hy0_le
        · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hpts_ne
          have hv_eq : v.2.coord 1 = y0 := hpts_key v hv
          exact le_trans (le_of_lt (hanc_lt u h2 v hv)) (by rw [hv_eq]; exact hy0_le)
      have hcw_sum : ∀ c : Fin cp.numColors,
          colorWeight (projLeft1D pts :: psL).flatten
              (fun u ↦ u 0 ≤ OrderDual.toDual eRaw.2.2.xLo) c +
            colorWeight (projRight1D pts :: psR).flatten (fun u ↦ u 0 ≤ eRaw.2.2.xHi) c =
            colorWeight cp.points eRaw.2.2.contains c := by
        intro c
        rw [colorWeight_perm hfpL, colorWeight_perm hfpR,
          colorWeight_projLeft_add_projRight xm eRaw.2.2 hqL hqR (pts ++ ancPts) htag_pa hy_pa c,
          ← hcw_root c, ← colorWeight_perm (hperm.map Prod.snd)]
        have hright0 : colorWeight (rightPts.map Prod.snd) eRaw.2.2.contains c = 0 := by
          apply colorWeight_eq_zero_of_forall_not
          intro p hp hqp
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
          exact not_lt_of_ge hqp.2.2 (hright_gt u hu)
        simp only [SweepSkel.points_xLeaf, List.map_append, colorWeight_append, hright0, add_zero]
        rw [add_comm]
      have hkL_le : outputComplexity (projLeft1D pts :: psL).flatten
            (fun u ↦ u 0 ≤ OrderDual.toDual eRaw.2.2.xLo) ≤
          outputComplexity cp.points eRaw.2.2.contains := by
        apply outputComplexity_le_of_colorWeight_imp
        intro c hc h0
        rw [← hcw_sum c] at h0; exact hc (hzero _ _ h0).1
      have hkR_le : outputComplexity (projRight1D pts :: psR).flatten
            (fun u ↦ u 0 ≤ eRaw.2.2.xHi) ≤
          outputComplexity cp.points eRaw.2.2.contains := by
        apply outputComplexity_le_of_colorWeight_imp
        intro c hc h0
        rw [← hcw_sum c] at h0; exact hc (hzero _ _ h0).2
      refine ⟨hv2, fun c ↦ ?_, ?_⟩
      · rw [htot2 c, htot1 c, add_assoc, hcw_sum c]; simp
      · dsimp only
        have hhL : ((stL'.head?.map fun f ↦ f.cat.size).getD 0) = headCatSize stL' := rfl
        have hhR : ((stR'.head?.map fun f ↦ f.cat.size).getD 0) = headCatSize stR' := rfl
        rw [hhL] at hst1; rw [hhR] at hst2
        have hclL : Nat.clog 2 (headCatSize stL' + 1) ≤ Nat.clog 2 (8 * Nu + 1) :=
          Nat.clog_mono_right 2 (by omega)
        have hclR : Nat.clog 2 (headCatSize stR' + 1) ≤ Nat.clog 2 (8 * Nu + 1) :=
          Nat.clog_mono_right 2 (by omega)
        have hlnL' : stL'.length ≤ maxDepth * (Nat.clog 2 s + 2) + 1 := by
          simp only [stL', List.length_cons]; omega
        have hlnR' : stR'.length ≤ maxDepth * (Nat.clog 2 s + 2) + 1 := by
          simp only [stR', List.length_cons]; omega
        have hadsL' : activeDsCount stL' ≤ maxDepth + 1 := by
          simp only [stL', fL, activeDsCount_cons, Option.isSome_some, ↓reduceIte]; omega
        have hadsR' : activeDsCount stR' ≤ maxDepth + 1 := by
          simp only [stR', fR, activeDsCount_cons, Option.isSome_some, ↓reduceIte]; omega
        have hmL := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hadsL') hkL_le
        have hmR := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hadsR') hkR_le
        have hE : 2 * (maxDepth + 1) * outputComplexity cp.points eRaw.2.2.contains +
              2 * (maxDepth + 1) * outputComplexity cp.points eRaw.2.2.contains =
            4 * (maxDepth + 1) * outputComplexity cp.points eRaw.2.2.contains := by ring
        have hQ1_sub : Q1 - 3 = 4 * (maxDepth + 1) := by dsimp only [Q1]; omega
        rw [hQ1_sub]
        dsimp only [Q0]
        omega
    obtain ⟨hfst_a, hpk_a, hst_a, hcorr_a⟩ := answerBucket_spec P ThreeSidedQuery.contains cp hcomp
      (curSpace + fL.size + fR.size) (Q0 - 5) (Q1 - 3)
      (fun q acc ↦
        let r1 := queryActivePath2D stL' (OrderDual.toDual q.xLo) acc
        let r2 := queryActivePath2D stR' q.xHi r1.val
        ⟨r2.val, r1.steps + r2.steps⟩)
      ((sliceBuckets buckets lid (lid + 1)).map Prod.snd) hsolve
    simp only [twinSweep2D, hb_eq]
    refine ⟨hfst_a, hcorr_a, by rw [hpk_a]; exact hleaf_pk, ?_⟩
    have hQ0_eq : Q0 - 5 + 4 + 1 = Q0 := by dsimp only [Q0]; omega
    have hQ1_eq : Q1 - 3 + 3 = Q1 := by dsimp only [Q1]; omega
    rw [hQ1_eq] at hst_a
    have hclL : Nat.clog 2 (max 1 (projLeft1D pts).length) ≤ Gu :=
      le_trans (Nat.clog_mono_right 2 (by omega : max 1 (projLeft1D pts).length ≤ max 1 Nu))
        (le_max_right _ _)
    have hclR : Nat.clog 2 (max 1 (projRight1D pts).length) ≤ Gu :=
      le_trans (Nat.clog_mono_right 2 (by omega : max 1 (projRight1D pts).length ≤ max 1 Nu))
        (le_max_right _ _)
    have h1L' : rDsL.steps ≤ 42 * Gu * (projLeft1D pts).length + 104 * (projLeft1D pts).length + 52
        := by
      have hm := Nat.mul_le_mul_left (42 * (projLeft1D pts).length) hclL
      have hE : 42 * (projLeft1D pts).length * Gu = 42 * Gu * (projLeft1D pts).length := by ring
      omega
    have h1R' : rDsR.steps ≤ 42 * Gu * (projRight1D pts).length + 104 * (projRight1D pts).length +
        52 := by
      have hm := Nat.mul_le_mul_left (42 * (projRight1D pts).length) hclR
      have hE : 42 * (projRight1D pts).length * Gu = 42 * Gu * (projRight1D pts).length := by ring
      omega
    have hsum1d : 42 * Gu * (projLeft1D pts).length + 42 * Gu * (projRight1D pts).length =
        42 * Gu * pts.length := by rw [← Nat.mul_add, hlenLR]
    have hC1d_pts : C1d * pts.length ≤ (depth * (4 * s) + 1) * C1d * pts.length := by
      have := Nat.le_mul_of_pos_left (C1d * pts.length) (Nat.succ_pos (depth * (4 * s)))
      simpa [Nat.mul_assoc] using this
    have hdist : C1d * pts.length = 42 * Gu * pts.length + 260 * pts.length := by
      dsimp only [C1d]; ring
    have hq_dist : ((sliceBuckets buckets lid (lid + 1)).map Prod.snd).length * (Q0 - 5 + 4) +
          ((sliceBuckets buckets lid (lid + 1)).map Prod.snd).length =
        ((sliceBuckets buckets lid (lid + 1)).map Prod.snd).length * Q0 := by
      have h1 : ((sliceBuckets buckets lid (lid + 1)).map Prod.snd).length * (Q0 - 5 + 4) +
          ((sliceBuckets buckets lid (lid + 1)).map Prod.snd).length =
          ((sliceBuckets buckets lid (lid + 1)).map Prod.snd).length * (Q0 - 5 + 4 + 1) := by ring
      rw [h1, hQ0_eq]
    simp only [SweepSkel.points_xLeaf, SweepSkel.nodeCount_xLeaf]
    change pts.length + rDsL.steps + rDsR.steps + rCatL.steps + rCatR.steps +
      ((sliceBuckets buckets lid (lid + 1)).map Prod.snd).length +
      (answerBucket cp.origColor (curSpace + fL.size + fR.size)
        (fun q acc ↦
          let r1 := queryActivePath2D stL' (OrderDual.toDual q.xLo) acc
          let r2 := queryActivePath2D stR' q.xHi r1.val
          ⟨r2.val, r1.steps + r2.steps⟩)
        ((sliceBuckets buckets lid (lid + 1)).map Prod.snd)).steps + 3 ≤ _
    omega
  | level root ih =>
    refine ⟨fun {depth id0 id1} hdepth hid1 hval stL stR psL psR ancPts rightPts activePref
        curSpace hstVL hstVR hstPL hstPR hperm hanc_lt hrt_in hlenL hlenR hdsL hdsR hdsSz htel
        hactP hcur ↦ ?_,
      fun _ _ _ hval ↦ False.elim hval⟩
    cases depth with
    | zero => exact False.elim hval
    | succ d =>
      obtain ⟨rtH, strips, hst2, hst2s, hrtH, hrtVal⟩ := hval
      have hperm' : (ancPts ++ [] ++ root.points ++ rightPts).Perm rootSkel.points := by
        simpa using hperm
      have hmul : (d + 1) * (Nat.clog 2 s + 2) = d * (Nat.clog 2 s + 2) + (Nat.clog 2 s + 2) := by
        ring
      obtain ⟨hfst, hcorr, hpk, hst⟩ := ih.2 hdepth hrtH hid1 hrtVal stL stR psL psR ancPts []
        rightPts activePref curSpace root.points.length hstVL hstVR hstPL hstPR hperm'
        (by simpa using hanc_lt) (fun _ h ↦ by cases h)
        (fun qy lid h1 h2 hr ↦
          let ⟨hlev, hrg⟩ := hrt_in qy lid h1 h2 hr
          ⟨routeSweepQuery_level.symm.trans hlev, hrg⟩)
        (by simp) (by omega) (by omega)
        (by omega) (by omega) hdsSz htel hactP (by simpa using hcur)
      simp only [twinSweep2D, SweepSkel.points_level, SweepSkel.nodeCount_level]
      refine ⟨hfst, hcorr, hpk, ?_⟩
      have hcoeff : (2 * strips - 1) + (d * (4 * s) + 1) ≤ (d + 1) * (4 * s) + 1 := by
        have hm : (d + 1) * (4 * s) = d * (4 * s) + 4 * s := by ring
        omega
      have hcomb : (2 * strips - 1) * C1d * root.points.length +
            (d * (4 * s) + 1) * C1d * root.points.length ≤
          ((d + 1) * (4 * s) + 1) * C1d * root.points.length := by
        have hd : (2 * strips - 1) * C1d * root.points.length +
            (d * (4 * s) + 1) * C1d * root.points.length =
            ((2 * strips - 1) + (d * (4 * s) + 1)) * (C1d * root.points.length) := by ring
        have hm := Nat.mul_le_mul_right (C1d * root.points.length) hcoeff
        have ha : ((d + 1) * (4 * s) + 1) * (C1d * root.points.length) =
            ((d + 1) * (4 * s) + 1) * C1d * root.points.length := by ring
        omega
      omega
  | strip minY child ih =>
    refine ⟨fun _ _ hval ↦ False.elim hval,
      fun {depth rtH strips id0 id1} hdepth hrtH hid1 hval stL stR psL psR ancPts prefAcc rightPts
        activePref curSpace M_lvl hstVL hstVR hstPL hstPR hperm hanc_lt hpref_lt hrt_in hMlvl
        hlenL hlenR hdsL hdsR hdsSz htel hactP hcur ↦ ?_⟩
    obtain ⟨rfl, rfl, hchVal, _, _, _⟩ := hval
    have htotN : ancPts.length + prefAcc.length + child.points.length ≤ Nu := by
      have hl := hperm.length_eq
      simp only [SweepSkel.points_strip, List.length_append] at hl; omega
    have hlenLR := projLeftRight_length prefAcc
    obtain ⟨h1L_sz, h1L_cat, h1L_pw, h1L_st, _, _⟩ :=
      lemma_1d_dominance_fc_weighted hzero (projLeft1D prefAcc)
    obtain ⟨h1R_sz, h1R_cat, h1R_pw, h1R_st, _, _⟩ :=
      lemma_1d_dominance_fc_weighted hzero (projRight1D prefAcc)
    set rDsL := OneDimDominanceDS.buildTimed (projLeft1D prefAcc)
    set rDsR := OneDimDominanceDS.buildTimed (projRight1D prefAcc)
    set parL := (stL.head?.map PathFrame.cat).getD #[]
    set parR := (stR.head?.map PathFrame.cat).getD #[]
    obtain ⟨hcatL_sz, hcatL_st, _, _⟩ :=
      buildPathCatTimed_spec rDsL.val.hive.topCatalog parL h1L_pw (pathStackValid_head_pw hstVL)
    obtain ⟨hcatR_sz, hcatR_st, _, _⟩ :=
      buildPathCatTimed_spec rDsR.val.hive.topCatalog parR h1R_pw (pathStackValid_head_pw hstVR)
    set rCatL := buildPathCatTimed rDsL.val.hive.topCatalog parL
    set rCatR := buildPathCatTimed rDsR.val.hive.topCatalog parR
    set fL : PathFrame cp.numColors (OrderDual α) W := ⟨rCatL.val, some rDsL.val⟩
    set fR : PathFrame cp.numColors α W := ⟨rCatR.val, some rDsR.val⟩
    set stL' := fL :: stL
    set stR' := fR :: stR
    rw [headCatSize_eq stL] at hcatL_sz hcatL_st
    rw [headCatSize_eq stR] at hcatR_sz hcatR_st
    have hstVL' := push_pathStackValid_some hzero hstVL (projLeft1D prefAcc)
    have hstVR' := push_pathStackValid_some hzero hstVR (projRight1D prefAcc)
    have hstPL' : (projLeft1D prefAcc :: psL).flatten.Perm (projLeft1D (prefAcc ++ ancPts)) := by
      rw [List.flatten_cons, projLeft1D_append]; exact hstPL.append_left _
    have hstPR' : (projRight1D prefAcc :: psR).flatten.Perm (projRight1D (prefAcc ++ ancPts)) := by
      rw [List.flatten_cons, projRight1D_append]; exact hstPR.append_left _
    have hperm' : ((prefAcc ++ ancPts) ++ child.points ++ rightPts).Perm rootSkel.points := by
      have h1 : ((prefAcc ++ ancPts) ++ child.points ++ rightPts).Perm
          (ancPts ++ prefAcc ++ child.points ++ rightPts) :=
        (List.perm_append_comm.append_right _).append_right _
      exact h1.trans (by simpa using hperm)
    have hanc_lt' : ∀ p ∈ prefAcc ++ ancPts, ∀ u ∈ child.points, p.2.coord 1 < u.2.coord 1 := by
      intro p hp u hu
      rcases List.mem_append.mp hp with h1 | h2
      · exact hpref_lt p h1 u hu
      · exact hanc_lt p h2 u (List.mem_append.mpr (Or.inr hu))
    have hrt_in' : ∀ qy lid, id0 ≤ lid → lid < id1 →
        (routeSweepQuery rootSkel qy).val = some lid →
        (routeSweepQuery child qy).val = some lid ∧ ∀ p ∈ rightPts, qy < p.2.coord 1 := by
      intro qy lid h1 h2 hr
      obtain ⟨hstr, hrg⟩ := hrt_in qy lid h1 h2 hr
      exact ⟨(routeSweepQuery_strip hstr).2, hrg⟩
    have htel' : 3 * (stackCatSum stL' + stackCatSum stR') +
        (headCatSize stL' + headCatSize stR') ≤ 8 * (prefAcc ++ ancPts).length := by
      simp only [stL', stR', stackCatSum_cons, headCatSize_cons, fL, fR, List.length_append]; omega
    have hdsSz' : stackDsSize stL' + stackDsSize stR' ≤
        6 * (prefAcc ++ ancPts).length + activeDsCount stL' + activeDsCount stR' := by
      simp only [stL', stR', stackDsSize_cons, activeDsCount_cons, fL, fR, Option.isSome_some,
        ↓reduceIte,
        List.length_append]; omega
    have hcur' : curSpace + fL.size + fR.size ≤
        baseSpace + stackLiveSpace stL' + stackLiveSpace stR' + (activePref + prefAcc.length) := by
      have hlL : stackLiveSpace stL' = fL.size + stackLiveSpace stL := rfl
      have hlR : stackLiveSpace stR' = fR.size + stackLiveSpace stR := rfl
      omega
    obtain ⟨hfst, hcorr, hpk, hst⟩ := ih.1 (by omega) hid1 hchVal stL' stR'
      (projLeft1D prefAcc :: psL) (projRight1D prefAcc :: psR) (prefAcc ++ ancPts) rightPts
      (activePref + prefAcc.length) (curSpace + fL.size + fR.size) hstVL' hstVR' hstPL' hstPR'
      hperm' hanc_lt' hrt_in' (by simp only [stL', List.length_cons]; omega)
      (by simp only [stR', List.length_cons]; omega)
      (by simp only [stL', fL, activeDsCount_cons, Option.isSome_some, ↓reduceIte]; omega)
      (by simp only [stR', fR, activeDsCount_cons, Option.isSome_some, ↓reduceIte]; omega)
      hdsSz' htel' (by simp only [List.length_append]; omega) hcur'
    simp only [twinSweep2D, SweepSkel.points_strip, SweepSkel.nodeCount_strip]
    refine ⟨hfst, hcorr, hpk, ?_⟩
    have hclL : Nat.clog 2 (max 1 (projLeft1D prefAcc).length) ≤ Gu :=
      le_trans (Nat.clog_mono_right 2 (by omega : max 1 (projLeft1D prefAcc).length ≤ max 1 Nu))
        (le_max_right _ _)
    have hclR : Nat.clog 2 (max 1 (projRight1D prefAcc).length) ≤ Gu :=
      le_trans (Nat.clog_mono_right 2 (by omega : max 1 (projRight1D prefAcc).length ≤ max 1 Nu))
        (le_max_right _ _)
    have h1L' : rDsL.steps ≤ 42 * Gu * (projLeft1D prefAcc).length +
        104 * (projLeft1D prefAcc).length + 52 := by
      have hm := Nat.mul_le_mul_left (42 * (projLeft1D prefAcc).length) hclL
      have hE : 42 * (projLeft1D prefAcc).length * Gu = 42 * Gu * (projLeft1D prefAcc).length := by
        ring
      omega
    have h1R' : rDsR.steps ≤ 42 * Gu * (projRight1D prefAcc).length +
        104 * (projRight1D prefAcc).length + 52 := by
      have hm := Nat.mul_le_mul_left (42 * (projRight1D prefAcc).length) hclR
      have hE : 42 * (projRight1D prefAcc).length * Gu =
          42 * Gu * (projRight1D prefAcc).length := by
        ring
      omega
    have hsum1d : 42 * Gu * (projLeft1D prefAcc).length + 42 * Gu * (projRight1D prefAcc).length =
        42 * Gu * prefAcc.length := by rw [← Nat.mul_add, hlenLR]
    have hC1d_pref : C1d * prefAcc.length ≤ C1d * M_lvl := Nat.mul_le_mul_left C1d (by omega)
    have hdist : C1d * prefAcc.length = 42 * Gu * prefAcc.length + 260 * prefAcc.length := by
      dsimp only [C1d]; ring
    have hhL : headCatSize stL' = fL.cat.size := rfl
    have hhR : headCatSize stR' = fR.cat.size := rfl
    have hfqL : fL.cat.size = rCatL.val.size := rfl
    have hfqR : fR.cat.size = rCatR.val.size := rfl
    rw [hhL, hhR, hfqL, hfqR] at hst
    have hmul1 : (2 * 1 - 1) * C1d * M_lvl = C1d * M_lvl := by ring
    change prefAcc.length + rDsL.steps + rDsR.steps + rCatL.steps + rCatR.steps +
      (twinSweep2D cp.origColor buckets child stL' stR' [] (curSpace + fL.size + fR.size)).steps +
      3 ≤ _
    rw [hmul1]
    omega
  | router sp l r ihl ihr =>
    refine ⟨fun _ _ hval ↦ False.elim hval,
      fun {depth rtH strips id0 id1} hdepth hrtH hid1 hval stL stR psL psR ancPts prefAcc rightPts
        activePref curSpace M_lvl hstVL hstVR hstPL hstPR hperm hanc_lt hpref_lt hrt_in hMlvl
        hlenL hlenR hdsL hdsR hdsSz htel hactP hcur ↦ ?_⟩
    obtain ⟨hL, hR, sL, sR, idm, rfl, rfl, hvl, hvr, hL_lt, hR_ge, _⟩ := hval
    have hL_b := (sweepValid_bounds l).2 hvl
    have hR_b := (sweepValid_bounds r).2 hvr
    have htotN : ancPts.length + prefAcc.length + l.points.length + r.points.length ≤ Nu := by
      have hl := hperm.length_eq
      simp only [SweepSkel.points_router, List.length_append] at hl; omega
    set parL := (stL.head?.map PathFrame.cat).getD #[]
    set parR := (stR.head?.map PathFrame.cat).getD #[]
    obtain ⟨hcatL_sz, hcatL_st, _, _⟩ :=
      buildPathCatTimed_spec ([] : List (OrderDual α × Option ℕ)) parL
        List.Pairwise.nil (pathStackValid_head_pw hstVL)
    obtain ⟨hcatR_sz, hcatR_st, _, _⟩ :=
      buildPathCatTimed_spec ([] : List (α × Option ℕ)) parR
        List.Pairwise.nil (pathStackValid_head_pw hstVR)
    set rCatL := buildPathCatTimed ([] : List (OrderDual α × Option ℕ)) parL
    set rCatR := buildPathCatTimed ([] : List (α × Option ℕ)) parR
    set fL : PathFrame cp.numColors (OrderDual α) W := ⟨rCatL.val, none⟩
    set fR : PathFrame cp.numColors α W := ⟨rCatR.val, none⟩
    set stL' := fL :: stL
    set stR' := fR :: stR
    rw [headCatSize_eq stL] at hcatL_sz hcatL_st
    rw [headCatSize_eq stR] at hcatR_sz hcatR_st
    simp only [List.length_nil, zero_add] at hcatL_sz hcatL_st hcatR_sz hcatR_st
    have hstVL' := push_pathStackValid_none hstVL
    have hstVR' := push_pathStackValid_none hstVR
    have htel' : 3 * (stackCatSum stL' + stackCatSum stR') +
        (headCatSize stL' + headCatSize stR') ≤ 8 * ancPts.length := by
      simp only [stL', stR', stackCatSum_cons, headCatSize_cons, fL, fR]; omega
    have hdsSz' : stackDsSize stL' + stackDsSize stR' ≤
        6 * ancPts.length + activeDsCount stL' + activeDsCount stR' := by
      simpa [stL', stR', fL, fR] using hdsSz
    have hcurL : curSpace + fL.size + fR.size ≤
        baseSpace + stackLiveSpace stL' + stackLiveSpace stR' + activePref + prefAcc.length := by
      have hlL : stackLiveSpace stL' = fL.size + stackLiveSpace stL := rfl
      have hlR : stackLiveSpace stR' = fR.size + stackLiveSpace stR := rfl
      omega
    have hcurR : curSpace + fL.size + fR.size + l.points.length ≤
        baseSpace + stackLiveSpace stL' + stackLiveSpace stR' + activePref +
          (prefAcc ++ l.points).length := by
      have hlL : stackLiveSpace stL' = fL.size + stackLiveSpace stL := rfl
      have hlR : stackLiveSpace stR' = fR.size + stackLiveSpace stR := rfl
      simp only [List.length_append]; omega
    have htrans_pk : curSpace + fL.size + fR.size + prefAcc.length + l.points.length + 1 ≤
        maxPeak := by
      have hlL := stackLiveSpace_eq stL'
      have hlR := stackLiveSpace_eq stR'
      have hlnL' : stL'.length ≤ maxDepth * (Nat.clog 2 s + 2) := by
        simp only [stL', List.length_cons]; omega
      have hlnR' : stR'.length ≤ maxDepth * (Nat.clog 2 s + 2) := by
        simp only [stR', List.length_cons]; omega
      have hadsL' : activeDsCount stL' ≤ maxDepth := by
        simp only [stL', fL, activeDsCount_cons, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte, zero_add]; omega
      have hadsR' : activeDsCount stR' ≤ maxDepth := by
        simp only [stR', fR, activeDsCount_cons, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte, zero_add]; omega
      dsimp only [maxPeak]
      omega
    have hpermL : (ancPts ++ prefAcc ++ l.points ++ (r.points ++ rightPts)).Perm rootSkel.points :=
      by simpa [List.append_assoc] using hperm
    have hrtL : ∀ qy lid, id0 ≤ lid → lid < idm →
        (routeSweepQuery rootSkel qy).val = some lid →
        (routeSweepQuery l qy).val = some lid ∧
          ∀ p ∈ r.points ++ rightPts, qy < p.2.coord 1 := by
      intro qy lid h1 h2 hr
      obtain ⟨hrt_nd, hrg⟩ := hrt_in qy lid h1 (lt_trans h2 hR_b.1) hr
      obtain ⟨hqy_lt, hrl⟩ := routeSweepQuery_router_left hvr h2 hrt_nd
      refine ⟨hrl, fun p hp ↦ ?_⟩
      rcases List.mem_append.mp hp with hpR | hpOut
      · exact lt_of_lt_of_le hqy_lt (hR_ge p hpR)
      · exact hrg p hpOut
    obtain ⟨hfstL, hcorrL, hpkL, hstL⟩ := ihl.2 hdepth (by omega) (by omega) hvl stL' stR'
      ([] :: psL) ([] :: psR) ancPts prefAcc (r.points ++ rightPts) activePref
      (curSpace + fL.size + fR.size) M_lvl hstVL' hstVR' (by simpa using hstPL)
      (by simpa using hstPR) hpermL
      (fun p hp u hu ↦ hanc_lt p hp u (by
        rcases List.mem_append.mp hu with h1 | h2
        · exact List.mem_append.mpr (Or.inl h1)
        · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl h2)))))
      (fun p hp u hu ↦ hpref_lt p hp u (List.mem_append.mpr (Or.inl hu)))
      hrtL (by simp only [SweepSkel.points_router, List.length_append] at hMlvl; omega)
      (by simp only [stL', List.length_cons]; omega)
      (by simp only [stR', List.length_cons]; omega)
      (by simp only [stL', fL, activeDsCount_cons, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, zero_add]; omega)
      (by simp only [stR', fR, activeDsCount_cons, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, zero_add]; omega)
      hdsSz' htel' hactP hcurL
    have hpermR : (ancPts ++ (prefAcc ++ l.points) ++ r.points ++ rightPts).Perm rootSkel.points :=
      by simpa [List.append_assoc] using hperm
    have hrtR : ∀ qy lid, idm ≤ lid → lid < id1 →
        (routeSweepQuery rootSkel qy).val = some lid →
        (routeSweepQuery r qy).val = some lid ∧ ∀ p ∈ rightPts, qy < p.2.coord 1 := by
      intro qy lid h1 h2 hr
      obtain ⟨hrt_nd, hrg⟩ := hrt_in qy lid (le_trans (le_of_lt hL_b.1) h1) h2 hr
      exact ⟨(routeSweepQuery_router_right hvl h1 hrt_nd).2, hrg⟩
    obtain ⟨hfstR, hcorrR, hpkR, hstR⟩ := ihr.2 hdepth (by omega) hid1 hvr stL' stR'
      ([] :: psL) ([] :: psR) ancPts (prefAcc ++ l.points) rightPts activePref
      (curSpace + fL.size + fR.size + l.points.length) M_lvl hstVL' hstVR' (by simpa using hstPL)
      (by simpa using hstPR) hpermR
      (fun p hp u hu ↦ hanc_lt p hp u (by simpa [List.append_assoc] using hu))
      (fun p hp u hu ↦ by
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hpref_lt p hp1 u (List.mem_append.mpr (Or.inr hu))
        · exact lt_of_lt_of_le (hL_lt p hp2) (hR_ge u hu))
      hrtR (by simp only [SweepSkel.points_router, List.length_append] at hMlvl ⊢; omega)
      (by simp only [stL', List.length_cons]; omega)
      (by simp only [stR', List.length_cons]; omega)
      (by simp only [stL', fL, activeDsCount_cons, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, zero_add]; omega)
      (by simp only [stR', fR, activeDsCount_cons, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, zero_add]; omega)
      hdsSz' htel' hactP hcurR
    have hslice : (sliceBuckets buckets id0 id1).map Prod.snd =
        (sliceBuckets buckets id0 idm).map Prod.snd ++
          (sliceBuckets buckets idm id1).map Prod.snd := by
      rw [sliceBuckets_append buckets (le_of_lt hL_b.1) (le_of_lt hR_b.1), List.map_append]
    simp only [twinSweep2D, hslice]
    refine ⟨?_, ?_, max_le (max_le hpkL htrans_pk) hpkR, ?_⟩
    · change ((twinSweep2D cp.origColor buckets l stL' stR' prefAcc
            (curSpace + fL.size + fR.size)).trace ++
          (twinSweep2D cp.origColor buckets r stL' stR' (prefAcc ++ l.points)
            (curSpace + fL.size + fR.size + l.points.length)).trace).map Prod.fst = _
      rw [List.map_append, hfstL, hfstR, List.map_append]
    · intro e he
      rcases List.mem_append.mp he with heL | heR
      · obtain ⟨out, hout, hcr⟩ := hcorrL e heL
        exact ⟨out, List.mem_append.mpr (Or.inl hout), hcr⟩
      · obtain ⟨out, hout, hcr⟩ := hcorrR e heR
        exact ⟨out, List.mem_append.mpr (Or.inr hout), hcr⟩
    · have hl_sz : l.size ≤ 6 * l.points.length := by
        have h1 := SweepSkel.size_eq_points_add_nodes l
        have h2 := hL_b.2.2.2.1; have h3 := hL_b.2.2.2.2; omega
      have hhL : headCatSize stL' = fL.cat.size := rfl
      have hhR : headCatSize stR' = fR.cat.size := rfl
      have hfqL : fL.cat.size = rCatL.val.size := rfl
      have hfqR : fR.cat.size = rCatR.val.size := rfl
      rw [hhL, hhR, hfqL, hfqR] at hstL hstR
      have hstri : (2 * sL - 1) + (2 * sR - 1) + 1 = 2 * (sL + sR) - 1 := by
        have := hL_b.2.1; have := hR_b.2.1; omega
      have hM_comb : (2 * sL - 1) * C1d * M_lvl + (2 * sR - 1) * C1d * M_lvl + C1d * M_lvl =
          (2 * (sL + sR) - 1) * C1d * M_lvl := by
        have h1 : (2 * sL - 1) * C1d * M_lvl + (2 * sR - 1) * C1d * M_lvl + C1d * M_lvl =
            ((2 * sL - 1) + (2 * sR - 1) + 1) * (C1d * M_lvl) := by ring
        rw [h1, hstri]; ring
      have hpref_l_le : prefAcc.length + l.size ≤ C1d * M_lvl := by
        have h1 : prefAcc.length + l.size ≤ 7 * M_lvl := by
          simp only [SweepSkel.points_router, List.length_append] at hMlvl; omega
        have h2 : 7 * M_lvl ≤ C1d * M_lvl :=
          Nat.mul_le_mul_right M_lvl (by dsimp only [C1d]; omega)
        omega
      have hpts_comb : (depth * (4 * s) + 1) * C1d * l.points.length +
            (depth * (4 * s) + 1) * C1d * r.points.length =
          (depth * (4 * s) + 1) * C1d * (l.points ++ r.points).length := by
        simp only [List.length_append]; ring
      have hq_comb : ((sliceBuckets buckets id0 idm).map Prod.snd ++
            (sliceBuckets buckets idm id1).map Prod.snd).length * Q0 =
          ((sliceBuckets buckets id0 idm).map Prod.snd).length * Q0 +
          ((sliceBuckets buckets idm id1).map Prod.snd).length * Q0 := by
        simp only [List.length_append]; ring
      have hk_comb :
          Q1 * (((sliceBuckets buckets id0 idm).map Prod.snd ++
            (sliceBuckets buckets idm id1).map Prod.snd).map
              fun e ↦ outputComplexity P e.2.contains).sum =
          Q1 * (((sliceBuckets buckets id0 idm).map Prod.snd).map
            fun e ↦ outputComplexity P e.2.contains).sum +
          Q1 * (((sliceBuckets buckets idm id1).map Prod.snd).map
            fun e ↦ outputComplexity P e.2.contains).sum := by
        simp only [List.map_append, List.sum_append]; ring
      simp only [SweepSkel.points_router, SweepSkel.nodeCount_router]
      change rCatL.steps + rCatR.steps +
        (twinSweep2D cp.origColor buckets l stL' stR' prefAcc
          (curSpace + fL.size + fR.size)).steps +
        prefAcc.length + l.size +
        (twinSweep2D cp.origColor buckets r stL' stR' (prefAcc ++ l.points)
          (curSpace + fL.size + fR.size + l.points.length)).steps + 2 ≤ _
      omega


end Papers.arxiv_2603_11898
