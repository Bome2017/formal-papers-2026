module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.LinearSuperbubbles.SungDecodeSteps
public import Papers.arxiv_2605_13074.LinearSuperbubbles.DAGProg
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Engine 2c-ii: Linear-Time Intra-SCC Sung DAG Word-RAM Program

Composes `dfsVisitProg`, `buildSungPosProg`, `emitSungRowsProg`, `emitSungExtProg`,
`buildCSRFromPairs`, `dagSuperbubblesProg`, and `decodeSungProg` into the linear-time intra-SCC
weak-superbubble program `sungProg` (`lem:linear-superbubbles`, `main.tex:704-707`), proving full
functional correctness, `ValidHistory`, `O(|C| + |E(C)|)` cost, bump allocation
`sungSpace |C| |E(C)|`, and zero-work `Basis.exact` realization.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Top-level `sungProg` -/

/-- Exact total bump-allocation footprint of `sungProg` for an SCC of size `k` and `mC` arcs. -/
@[expose] def sungSpace (k mC : ℕ) : ℕ :=
  28 * k + 6 * mC + 55

theorem sungSpace_eq (k mC : ℕ) : sungSpace k mC = 28 * k + 6 * mC + 55 := rfl

/-- Top-level intra-SCC Sung DAG Word-RAM program: computes all weak superbubbles inside SCC `C`
using witness `rLoc < k`, appending global `(C[u], C[t])` pairs to `outB` starting at `outCnt`,
and returning the updated pair count `outCnt'`. -/
def sungProg :
    (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ × ℕ) → Memory.Prog ℕ
  | (((((indOffB, indEdgeB), (extInB, extOutB)), ((compVertsB, outB), (cStart, outCnt))),
      (k, mC, rLoc))) => do
    let base ← Memory.allocDirty
      (k + k + k + k + k + k + k + k + k + k + k + k + k + k + k + k +
       mC + mC + mC + mC + mC + mC + 19)
    let visB := base
    let finB := visB + k
    let stkB := finB + k
    let posB := stkB + k + k + k
    let pairB := posB + k
    let curB := pairB + mC + mC + mC + mC + k + k + k + k + 4
    let dOffB := curB + k + 3
    let dEdgeB := dOffB + k + 4
    let tmpOutB := dEdgeB + mC + mC + k + k + 2
    fillRange ((visB, 0), k)
    let _ ← dfsVisitProg (((indOffB, indEdgeB), (visB, finB, stkB)), ((k, mC), (rLoc, 0)))
    let _ ← buildSungPosProg ((finB, posB), k)
    let (_, p1) ← emitSungRowsProg (((indOffB, indEdgeB), (posB, pairB)), (k, rLoc))
    let (_, p2) ← emitSungExtProg ((((extInB, extOutB), pairB), (k, rLoc)), p1)
    buildCSRFromPairs (((pairB, curB), (dOffB, dEdgeB)), (k + 3, p2))
    let rawCnt ← dagSuperbubblesProg ((dOffB, dEdgeB), (tmpOutB, k + 3, p2))
    let (_, outCnt') ← decodeSungProg
      ((((tmpOutB, outB), (compVertsB, cStart)), (k, rLoc)), (rawCnt, outCnt))
    pure outCnt'

private theorem visit_nil_eq_dfs_singleton {n : ℕ} (adj : Fin n → List (Fin n)) (r : Fin n) :
    (visit adj n r ⟨∅, []⟩).finished = (dfs adj n [r]).finished :=
  rfl

/-- Realization precondition for `sungProg`. -/
@[expose] def sungProgSafe (w : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ × ℕ)) (s : Memory.State) : Prop :=
  let ((((indOffB, indEdgeB), (extInB, extOutB)), ((compVertsB, outB), (cStart, outCnt))),
    (k, mC, rLoc)) := d
  ∃ (G : Graph) (C : List (Fin G.n)) (hr : rLoc < C.length),
    C.Nodup ∧ (∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v) ∧
    C.length = k ∧ (indPairs G C).length = mC ∧
    (∀ a b : Fin C.length, a ≠ b →
      IsWeakSuperbubbleSimplified (toDigraph G) C[a] C[b] →
      C[rLoc]'hr ∈ (weakSuperbubbleComponent (toDigraph G) C[a] C[b]).verts →
        (⟨rLoc, hr⟩ : Fin C.length) = a ∨ (⟨rLoc, hr⟩ : Fin C.length) = b) ∧
    indOffB + k + 1 ≤ s.frontier ∧ indEdgeB + mC ≤ s.frontier ∧
    extInB + k ≤ s.frontier ∧ extOutB + k ≤ s.frontier ∧
    compVertsB + cStart + k ≤ s.frontier ∧
    outB + 2 * (outCnt + (sungWeakSuperbubbles G C ⟨rLoc, hr⟩).length) ≤ s.frontier ∧
    (compVertsB + cStart + k ≤ outB ∨
      outB + 2 * (outCnt + (sungWeakSuperbubbles G C ⟨rLoc, hr⟩).length) ≤
        compVertsB + cStart) ∧
    Memory.WellFormed w s ∧
    Fits w (s.frontier + sungSpace k mC + 2 * k + 2 * mC + G.n + 16) ∧
    CSRAt (indGraph G C).adj indOffB indEdgeB s.mem ∧
    (∀ a : Fin C.length, s.mem (extInB + a.val) = (hasExtInB G C a).toNat) ∧
    (∀ a : Fin C.length, s.mem (extOutB + a.val) = (hasExtOutB G C a).toNat) ∧
    FinAt C (compVertsB + cStart) s.mem

/-- Phase 1 of `sungProg`: allocation, `fillRange`, `dfsVisitProg`, `buildSungPosProg`,
`emitSungRowsProg`, and `emitSungExtProg`. -/
private theorem sungProg_phase1 (G : Graph) {C : List (Fin G.n)} (hnd : C.Nodup)
    (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v) (rLoc : Fin C.length)
    {w indOffB indEdgeB extInB extOutB compVertsB : ℕ} {cStart : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hfr_io : indOffB + C.length + 1 ≤ s.frontier)
    (hfr_ie : indEdgeB + (indPairs G C).length ≤ s.frontier)
    (hfr_ei : extInB + C.length ≤ s.frontier) (hfr_eo : extOutB + C.length ≤ s.frontier)
    (hfr_cv : compVertsB + cStart + C.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + sungSpace C.length (indPairs G C).length +
      2 * C.length + 2 * (indPairs G C).length + G.n + 16))
    (hcsr : CSRAt (indGraph G C).adj indOffB indEdgeB s.mem)
    (hei : ∀ a : Fin C.length, s.mem (extInB + a.val) = (hasExtInB G C a).toNat)
    (heo : ∀ a : Fin C.length, s.mem (extOutB + a.val) = (hasExtOutB G C a).toNat)
    (hcv : FinAt C (compVertsB + cStart) s.mem) :
    let k := C.length
    let mC := (indPairs G C).length
    let base := s.frontier
    let visB := base
    let finB := visB + k
    let stkB := finB + k
    let posB := stkB + k + k + k
    let pairB := posB + k
    let allocSz := k + k + k + k + k + k + k + k + k + k + k + k + k + k + k + k +
      mC + mC + mC + mC + mC + mC + 19
    let s0 : Memory.State := { mem := s.mem, frontier := s.frontier + allocSz }
    let s1 := (Memory.spec 0).clientState s0 (fillRange ((visB, 0), k))
    let s2 := (Memory.spec 0).clientState s1
      (dfsVisitProg (((indOffB, indEdgeB), (visB, finB, stkB)), ((k, mC), (rLoc.val, 0))))
    let s3 := (Memory.spec 0).clientState s2 (buildSungPosProg ((finB, posB), k))
    let p4 := emitSungRowsProg (((indOffB, indEdgeB), (posB, pairB)), (k, rLoc.val))
    let p1 := ((Memory.spec 0).clientResult s3 p4).2
    let s4 := (Memory.spec 0).clientState s3 p4
    let p5 := emitSungExtProg ((((extInB, extOutB), pairB), (k, rLoc.val)), p1)
    let p2 := ((Memory.spec 0).clientResult s4 p5).2
    let s5 := (Memory.spec 0).clientState s4 p5
    (DFSLayout indOffB indEdgeB visB finB stkB k mC ∧ rLoc.val < k ∧ Fits w 1 ∧
      Fits w (indOffB + k + 1) ∧ Fits w (indEdgeB + mC) ∧ Fits w (stkB + 3 * k + mC + 4) ∧
      indOffB + k + 1 ≤ s1.frontier ∧ indEdgeB + mC ≤ s1.frontier ∧ stkB + 3 * k ≤ s1.frontier ∧
      ∃ (adj : Fin k → List (Fin k)) (vis : Finset (Fin k)),
        csrOffset adj k ≤ mC ∧ 0 + (k - vis.card) ≤ k ∧
        CSRAt adj indOffB indEdgeB s1.mem ∧ VisAt vis visB s1.mem) ∧
    iterationSafe buildSungPosStep buildSungPosSafe w ((finB, posB), k) k 0 s2 ∧
    iterationSafe emitSungRowStep emitSungRowSafe w
      (((indOffB, indEdgeB), (posB, pairB)), (k, rLoc.val)) k (0, 0) s3 ∧
    iterationSafe emitSungExtStep emitSungExtSafe w
      (((extInB, extOutB), pairB), (k, rLoc.val)) k (0, p1) s4 ∧
    ((Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (Memory.allocDirty allocSz)) ∧
      (Memory.spec w).ValidHistory s0
        ((Memory.spec w).clientHistory s0 (fillRange ((visB, 0), k))) ∧
      (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1
        (dfsVisitProg (((indOffB, indEdgeB), (visB, finB, stkB)), ((k, mC), (rLoc.val, 0))))) ∧
      (Memory.spec w).ValidHistory s2 ((Memory.spec w).clientHistory s2
        (buildSungPosProg ((finB, posB), k))) ∧
      (Memory.spec w).ValidHistory s3 ((Memory.spec w).clientHistory s3 p4) ∧
      (Memory.spec w).ValidHistory s4 ((Memory.spec w).clientHistory s4 p5)) ∧
    1 + k + memoryCost
        (dfsVisitProg (((indOffB, indEdgeB), (visB, finB, stkB)), ((k, mC), (rLoc.val, 0)))) s1 +
      memoryCost (buildSungPosProg ((finB, posB), k)) s2 +
      memoryCost p4 s3 + memoryCost p5 s4 ≤ 32 * k + 22 * mC + 17 ∧
    p2 = (sungPairs G C rLoc).length ∧
    Memory.WellFormed w s5 ∧
    s5.frontier = base + 16 * k + 6 * mC + 19 ∧
    PairsAt (sungPairs G C rLoc) pairB s5.mem ∧
    FinAt C (compVertsB + cStart) s5.mem ∧
    (∀ addr, addr < base → s5.mem addr = s.mem addr) := by
  dsimp only
  let k := C.length
  set mC := (indPairs G C).length
  set adjC : Fin k → List (Fin k) := (indGraph G C).adj
  have hmC_eq : csrOffset adjC k = mC := csrOffset_adjFromPairs_full (indPairs G C)
  have hind := isInducedSubgraph_indGraph G hnd
  have hpos_p := posC_props hnd hC_scc rLoc hind
  let allocSz := k + k + k + k + k + k + k + k + k + k + k + k + k + k + k + k +
    mC + mC + mC + mC + mC + mC + 19
  have halloc_eq : allocSz = 16 * k + 6 * mC + 19 := by dsimp [allocSz]; omega
  set base := s.frontier
  set visB := base
  set finB := visB + k
  set stkB := finB + k
  set posB := stkB + k + k + k
  set pairB := posB + k
  have hv0 : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (Memory.allocDirty allocSz)) :=
    validHistory_allocDirty (hfit.of_le (by dsimp [sungSpace]; omega))
  set s0 : Memory.State := { mem := s.mem, frontier := s.frontier + allocSz }
  have hs0_eq : (Memory.spec 0).clientState s (Memory.allocDirty allocSz) = s0 :=
    clientState_allocDirty 0 s _
  have hwf0 : Memory.WellFormed w s0 := hs0_eq ▸ wellFormed_clientState hwf hv0
  have hs0_fr : s0.frontier = base + 16 * k + 6 * mC + 19 := by dsimp only [s0, base]; omega
  -- Step 1: fillRange visB 0 k
  set s1 := (Memory.spec 0).clientState s0 (fillRange ((visB, 0), k))
  have hs1 := fillRange_mem (base := visB) (val := 0) (len := k) s0
  have hv1 : (Memory.spec w).ValidHistory s0
      ((Memory.spec w).clientHistory s0 (fillRange ((visB, 0), k))) :=
    validHistory_fillRange (by rw [hs0_fr]; omega) (fits_zero w)
  have hwf1 : Memory.WellFormed w s1 := wellFormed_clientState hwf0 hv1
  have hs1_fr : s1.frontier = base + 16 * k + 6 * mC + 19 := by rw [hs1.1, hs0_fr]
  have hcsr1 : CSRAt adjC indOffB indEdgeB s1.mem := csrAt_of_eqOn hcsr (le_of_eq hmC_eq)
    (fun a _ ha2 => hs1.2.2 a (Or.inl (by omega)))
    (fun a _ ha2 => hs1.2.2 a (Or.inl (by omega)))
  have hlay_dfs : DFSLayout indOffB indEdgeB visB finB stkB k mC :=
    ⟨Or.inl (by omega), Or.inl (by omega), by omega, by omega⟩
  -- Step 2: dfsVisitProg
  have h2 := dfsVisitProg_spec (adj := adjC) indOffB indEdgeB visB finB stkB hlay_dfs
    (le_of_eq hmC_eq) (hfit.of_le (by dsimp [sungSpace]; omega))
    (hfit.of_le (by dsimp [sungSpace]; omega)) (hfit.of_le (by dsimp [sungSpace]; omega))
    (hfit.of_le (by dsimp [sungSpace]; omega)) rLoc 0 ∅ (by simp)
    (by rw [hs1_fr]; omega) (by rw [hs1_fr]; omega) (by rw [hs1_fr]; omega)
    hcsr1 (visAt_iff.mpr fun v => by simpa using hs1.2.1 v.val v.isLt)
  set p2d := dfsVisitProg (((indOffB, indEdgeB), (visB, finB, stkB)), ((k, mC), (rLoc.val, 0)))
  set s2 := (Memory.spec 0).clientState s1 p2d
  have hwf2 : Memory.WellFormed w s2 := wellFormed_clientState hwf1 h2.1
  have hs2_fr : s2.frontier = base + 16 * k + 6 * mC + 19 := by
    have hfr := h2.2.2.2.1; rw [hfr, hs1_fr]
  have hfin2 : FinAt (dfs adjC k [rLoc]).finished.reverse finB s2.mem := by
    rw [← visit_nil_eq_dfs_singleton]; simpa [s2, p2d] using h2.2.2.2.2.2.2.1
  have hs2_pres : ∀ a, a < base → s2.mem a = s.mem a := fun a ha =>
    (h2.2.2.2.2.2.2.2 a (by omega)).trans (hs1.2.2 a (Or.inl ha))
  -- Step 3: buildSungPosProg
  have h3 := buildSungPos_spec hpos_p.1 hpos_p.2.1 (w := w) (finB := finB) (posB := posB)
    (by omega) (hfit.of_le (by dsimp [sungSpace]; omega)) (by rw [hs2_fr]; omega) hfin2
  set p3 := buildSungPosProg ((finB, posB), k)
  set s3 := (Memory.spec 0).clientState s2 p3
  have hwf3 : Memory.WellFormed w s3 := wellFormed_clientState hwf2 h3.2.1
  have hs3_fr : s3.frontier = base + 16 * k + 6 * mC + 19 := by
    have := h3.2.2.2.1; simp only [s3, p3, buildSungPosProg_eq_iterate]; rw [this, hs2_fr]
  have hs3_lt_base : ∀ a, a < base → s3.mem a = s.mem a := fun a ha =>
    (h3.2.2.2.2.2 a (Or.inl (by omega))).trans (hs2_pres a ha)
  have hcsr3 : CSRAt adjC indOffB indEdgeB s3.mem := csrAt_of_eqOn hcsr (le_of_eq hmC_eq)
    (fun a _ ha2 => hs3_lt_base a (by omega)) (fun a _ ha2 => hs3_lt_base a (by omega))
  -- Step 4: emitSungRowsProg
  have h4 := emitSungRows_spec G rLoc (w := w) (indOffB := indOffB) (indEdgeB := indEdgeB)
    (posB := posB) (pairB := pairB) (by omega) (by omega) (by omega)
    (hfit.of_le (by dsimp [sungSpace]; omega)) (by rw [hs3_fr]; omega) hcsr3 h3.2.2.2.2.1
  set p4 := emitSungRowsProg (((indOffB, indEdgeB), (posB, pairB)), (k, rLoc.val))
  set p1 := ((Memory.spec 0).clientResult s3 p4).2
  set s4 := (Memory.spec 0).clientState s3 p4
  have hp1_eq : p1 = (sungArcPairs G C rLoc).length := congrArg Prod.snd h4.2.2.2.1
  have hwf4 : Memory.WellFormed w s4 := wellFormed_clientState hwf3 h4.2.1
  have hs4_fr : s4.frontier = base + 16 * k + 6 * mC + 19 := by
    have := h4.2.2.2.2.1; simp only [s4, p4, emitSungRowsProg_eq_iterate]; rw [this, hs3_fr]
  have hp1_le : (sungArcPairs G C rLoc).length ≤ 2 * mC := length_sungArcPairs_le G C rLoc
  have hs4_lt_base : ∀ a, a < base → s4.mem a = s.mem a := fun a ha =>
    (h4.2.2.2.2.2.2 a (Or.inl (by omega))).trans (hs3_lt_base a ha)
  have hei4 : ∀ a : Fin k, s4.mem (extInB + a.val) = (hasExtInB G C a).toNat := fun a =>
    (hs4_lt_base _ (by have := a.isLt; omega)).trans (hei a)
  have heo4 : ∀ a : Fin k, s4.mem (extOutB + a.val) = (hasExtOutB G C a).toNat := fun a =>
    (hs4_lt_base _ (by have := a.isLt; omega)).trans (heo a)
  -- Step 5: emitSungExtProg
  have h5 := emitSungExt_spec G rLoc (w := w) (extInB := extInB) (extOutB := extOutB)
    (pairB := pairB) (p0 := (sungArcPairs G C rLoc).length) (by omega) (by omega)
    (hfit.of_le (by dsimp [sungSpace]; omega)) (by rw [hs4_fr]; omega) hei4 heo4
  set p5 := emitSungExtProg ((((extInB, extOutB), pairB), (k, rLoc.val)), p1)
  set p2 := ((Memory.spec 0).clientResult s4 p5).2
  set s5 := (Memory.spec 0).clientState s4 p5
  have hp5_rw : p5 = iterate emitSungExtStep (((extInB, extOutB), pairB), (k, rLoc.val)) k
      (0, (sungArcPairs G C rLoc).length) := by
    simp only [p5, emitSungExtProg_eq_iterate]; rw [hp1_eq]
  have hp2_len : (sungArcPairs G C rLoc).length + (sungExtPairs G C rLoc).length =
      (sungPairs G C rLoc).length := (List.length_append ..).symm
  have hp2_eq : p2 = (sungPairs G C rLoc).length := by
    dsimp only [p2]; rw [hp5_rw, h5.2.2.2.1]; exact hp2_len
  have hwf5 : Memory.WellFormed w s5 := by
    dsimp only [s5]; rw [hp5_rw]; exact wellFormed_clientState hwf4 h5.2.1
  have hs5_fr : s5.frontier = base + 16 * k + 6 * mC + 19 := by
    dsimp only [s5]; rw [hp5_rw, h5.2.2.2.2.1, hs4_fr]
  have hs5_lt_base : ∀ a, a < base → s5.mem a = s.mem a := fun a ha => by
    dsimp only [s5]; rw [hp5_rw]
    exact (h5.2.2.2.2.2.2 a (Or.inl (by omega))).trans (hs4_lt_base a ha)
  have hpairs5 : PairsAt (sungPairs G C rLoc) pairB s5.mem := by
    dsimp only [s5]; rw [hp5_rw]
    intro q hq
    have hq' : q < (sungArcPairs G C rLoc ++ sungExtPairs G C rLoc).length := hq
    have hget : (sungPairs G C rLoc)[q]'hq =
        (sungArcPairs G C rLoc ++ sungExtPairs G C rLoc)[q]'hq' := rfl
    rw [hget]; rw [List.length_append] at hq'
    by_cases hql : q < (sungArcPairs G C rLoc).length
    · rw [List.getElem_append_left hql,
        h5.2.2.2.2.2.2 _ (Or.inl (by omega)), h5.2.2.2.2.2.2 _ (Or.inl (by omega))]
      exact h4.2.2.2.2.2.1 q hql
    · rw [List.getElem_append_right (by omega)]
      have h1 := h5.2.2.2.2.2.1 (q - (sungArcPairs G C rLoc).length) (by omega)
      have ha0 : pairB + 2 * (sungArcPairs G C rLoc).length +
          (q - (sungArcPairs G C rLoc).length) + (q - (sungArcPairs G C rLoc).length) =
          pairB + q + q := by omega
      rw [ha0] at h1; exact h1
  have hcv5 : FinAt C (compVertsB + cStart) s5.mem := fun q hq =>
    (hs5_lt_base _ (by omega)).trans (hcv q hq)
  refine ⟨⟨hlay_dfs, rLoc.isLt, hfit.of_le (by dsimp [sungSpace]; omega),
      hfit.of_le (by dsimp [sungSpace]; omega), hfit.of_le (by dsimp [sungSpace]; omega),
      hfit.of_le (by dsimp [sungSpace]; omega),
      by rw [hs1_fr]; omega, by rw [hs1_fr]; omega, by rw [hs1_fr]; omega,
      adjC, ∅, le_of_eq hmC_eq, by simp, hcsr1,
      visAt_iff.mpr fun v => by simpa using hs1.2.1 v.val v.isLt⟩,
    h3.1, h4.1,
    by change iterationSafe emitSungExtStep emitSungExtSafe w _ k (0, p1) s4
       rw [hp1_eq]; exact h5.1,
    ⟨hv0, hv1, h2.1, h3.2.1, h4.2.1,
     by rw [hp5_rw]; exact h5.2.1⟩,
    ?_, hp2_eq, hwf5, hs5_fr, hpairs5, hcv5, hs5_lt_base⟩
  have mc2 : memoryCost p2d s1 ≤ 12 * k + 12 * mC + 16 := by
    have h2m : memoryCost p2d s1 ≤ 12 * (visit adjC k rLoc ⟨∅, []⟩).finished.length +
        12 * outDegreeSum adjC (visit adjC k rLoc ⟨∅, []⟩).finished + 16 := h2.2.1
    have hnd_v : (visit adjC k rLoc ⟨∅, []⟩).finished.Nodup := by
      rw [visit_nil_eq_dfs_singleton]; exact hpos_p.1
    have hlen_v : (visit adjC k rLoc ⟨∅, []⟩).finished.length = k := by
      rw [visit_nil_eq_dfs_singleton]; exact hpos_p.2.1
    have hout_v : outDegreeSum adjC (visit adjC k rLoc ⟨∅, []⟩).finished ≤ mC :=
      hmC_eq ▸ outDegreeSum_le_csrOffset adjC hnd_v
    omega
  have mc3 : memoryCost p3 s2 ≤ 2 * k := h3.2.2.1
  have mc4 : memoryCost p4 s3 ≤ 3 * k + 6 * mC := h4.2.2.1
  have mc5 : memoryCost p5 s4 ≤ 10 * k := by rw [hp5_rw]; exact h5.2.2.1
  change 1 + k + memoryCost p2d s1 + memoryCost p3 s2 + memoryCost p4 s3 + memoryCost p5 s4 ≤ _
  omega

/-- Phase 2 of `sungProg` (starting from opaque state `s5` after `emitSungExtProg`), keeping
dependent state terms shallow so elaboration completes well within default heartbeats. -/
private theorem sungProg_phase2 (G : Graph) {C : List (Fin G.n)} (hnd : C.Nodup)
    (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v) (rLoc : Fin C.length)
    {w compVertsB outB cStart outCnt base : ℕ}
    (hfr_cv : compVertsB + cStart + C.length ≤ base)
    (hfr_o : outB + 2 * (outCnt + (sungWeakSuperbubbles G C rLoc).length) ≤ base)
    (hd_cv_o : compVertsB + cStart + C.length ≤ outB ∨
      outB + 2 * (outCnt + (sungWeakSuperbubbles G C rLoc).length) ≤ compVertsB + cStart)
    (hfit : Fits w (base + sungSpace C.length (indPairs G C).length +
      2 * C.length + 2 * (indPairs G C).length + G.n + 16))
    {s5 : Memory.State} (hwf5 : Memory.WellFormed w s5)
    (hs5_fr : s5.frontier = base + 16 * C.length + 6 * (indPairs G C).length + 19)
    (hpairs5 : PairsAt (sungPairs G C rLoc)
      (base + C.length + C.length + C.length + C.length + C.length + C.length) s5.mem)
    (hcv5 : FinAt C (compVertsB + cStart) s5.mem) :
    let k := C.length
    let mC := (indPairs G C).length
    let pairB := base + k + k + k + k + k + k
    let curB := pairB + mC + mC + mC + mC + k + k + k + k + 4
    let dOffB := curB + k + 3
    let dEdgeB := dOffB + k + 4
    let tmpOutB := dEdgeB + mC + mC + k + k + 2
    let p2 := (sungPairs G C rLoc).length
    let s6 := (Memory.spec 0).clientState s5
      (buildCSRFromPairs (((pairB, curB), (dOffB, dEdgeB)), (k + 3, p2)))
    let p7 := dagSuperbubblesProg ((dOffB, dEdgeB), (tmpOutB, k + 3, p2))
    let rawCnt := (Memory.spec 0).clientResult s6 p7
    let s7 := (Memory.spec 0).clientState s6 p7
    let p2Prog : Memory.Prog ℕ := do
      buildCSRFromPairs (((pairB, curB), (dOffB, dEdgeB)), (k + 3, p2))
      let rawCnt' ← dagSuperbubblesProg ((dOffB, dEdgeB), (tmpOutB, k + 3, p2))
      let (_, outCnt') ← decodeSungProg
        ((((tmpOutB, outB), (compVertsB, cStart)), (k, rLoc.val)), (rawCnt', outCnt))
      pure outCnt'
    let t := (Memory.spec 0).clientState s5 p2Prog
    (BuildCSRLayout pairB curB dOffB dEdgeB (k + 3) p2 ∧
      Fits w (pairB + 2 * p2 + 1) ∧ Fits w (curB + (k + 3)) ∧
      Fits w (dOffB + (k + 3) + 1) ∧ Fits w (dEdgeB + p2) ∧
      ∃ edges : List (Fin (k + 3) × Fin (k + 3)),
        edges.length = p2 ∧ PairsAt edges pairB s5.mem) ∧
    (dOffB + (k + 3) + 1 ≤ s6.frontier ∧ dEdgeB + p2 ≤ s6.frontier ∧
      tmpOutB + 2 * (k + 3) ≤ s6.frontier ∧
      Fits w (s6.frontier + 12 * (k + 3) + p2 + 4) ∧
      ∃ D : Graph, D.n = k + 3 ∧ csrOffset D.adj D.n = p2 ∧
        IsDigraphAcyclic (toDigraph D) ∧ CSRAt D.adj dOffB dEdgeB s6.mem) ∧
    iterationSafe decodeSungStep decodeSungSafe w
      (((tmpOutB, outB), (compVertsB, cStart)), (k, rLoc.val)) rawCnt (0, outCnt) s7 ∧
    (Memory.spec w).ValidHistory s5 ((Memory.spec w).clientHistory s5 p2Prog) ∧
    memoryCost p2Prog s5 ≤ 128 * k + 58 * mC + 270 ∧
    (Memory.spec 0).clientResult s5 p2Prog = outCnt + (sungWeakSuperbubbles G C rLoc).length ∧
    t.frontier = base + sungSpace k mC ∧
    PairsAt (sungWeakSuperbubbles G C rLoc) (outB + 2 * outCnt) t.mem ∧
    (∀ addr, addr < base →
      (addr < outB + 2 * outCnt ∨
        outB + 2 * (outCnt + (sungWeakSuperbubbles G C rLoc).length) ≤ addr) →
      t.mem addr = s5.mem addr) := by
  dsimp only
  let k := C.length
  let mC := (indPairs G C).length
  let pairB := base + k + k + k + k + k + k
  let curB := pairB + mC + mC + mC + mC + k + k + k + k + 4
  let dOffB := curB + k + 3
  let dEdgeB := dOffB + k + 4
  let tmpOutB := dEdgeB + mC + mC + k + k + 2
  let p2 := (sungPairs G C rLoc).length
  have hp2_le : p2 ≤ 2 * mC + 2 * k + 2 := length_sungPairs_le G C rLoc
  have hind := isInducedSubgraph_indGraph G hnd
  have hD := isSungDAG_sungGraph G hnd hC_scc rLoc
  have hacyc := isDigraphAcyclic_of_isSungDAG hnd hC_scc rLoc hind hD
  -- Step 6: buildCSRFromPairs
  have hlay_csr : BuildCSRLayout pairB curB dOffB dEdgeB (k + 3) p2 :=
    ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
     Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
  have h6 := buildCSRFromPairs_spec (sungPairs G C rLoc) hlay_csr hpairs5
  have hv6 := validHistory_buildCSRFromPairs (w := w) (sungPairs G C rLoc) hwf5 hlay_csr hpairs5
    (by rw [hs5_fr]; omega) (by rw [hs5_fr]; omega) (by rw [hs5_fr]; omega) (by rw [hs5_fr]; omega)
    (hfit.of_le (by dsimp [sungSpace]; omega)) (hfit.of_le (by dsimp [sungSpace]; omega))
  have hmc6 := memoryCost_buildCSRFromPairs pairB curB dOffB dEdgeB (k + 3) p2 s5
  let p6 := buildCSRFromPairs (((pairB, curB), (dOffB, dEdgeB)), (k + 3, p2))
  let s6 := (Memory.spec 0).clientState s5 p6
  have hs6_fr : s6.frontier = base + 16 * k + 6 * mC + 19 := by
    dsimp only [s6, p6]; rw [h6.1, hs5_fr]
  have hcsr6 : CSRAt (sungGraph G C rLoc).adj dOffB dEdgeB s6.mem := h6.2.1
  -- Step 7: dagSuperbubblesProg
  have hD_n : (sungGraph G C rLoc).n = k + 3 := rfl
  have hD_m : csrOffset (sungGraph G C rLoc).adj (sungGraph G C rLoc).n = p2 :=
    csrOffset_adjFromPairs_full (sungPairs G C rLoc)
  have h7 := dagSuperbubblesProg_spec (sungGraph G C rLoc) hacyc (w := w)
    (offB := dOffB) (edgeB := dEdgeB) (outB := tmpOutB)
    (by rw [hs6_fr, hD_n]; omega) (by rw [hs6_fr, hD_m]; omega)
    (by rw [hs6_fr, hD_n]; omega)
    (hfit.of_le (by rw [hs6_fr, hD_m, hD_n]; dsimp [sungSpace]; omega)) hcsr6
  let p7 := dagSuperbubblesProg ((dOffB, dEdgeB), (tmpOutB, k + 3, p2))
  let rawCnt := (Memory.spec 0).clientResult s6 p7
  let s7 := (Memory.spec 0).clientState s6 p7
  have hp7_rw : p7 = dagSuperbubblesProg ((dOffB, dEdgeB),
      (tmpOutB, (sungGraph G C rLoc).n,
        csrOffset (sungGraph G C rLoc).adj (sungGraph G C rLoc).n)) := by
    dsimp only [p7]; rw [hD_m]; rfl
  have hraw_eq : rawCnt = (dagSuperbubbles (sungGraph G C rLoc)).length := by
    dsimp only [rawCnt]; rw [hp7_rw]; exact h7.2.2.1
  have hs7_fr : s7.frontier = base + sungSpace k mC := by
    dsimp only [s7]; rw [hp7_rw, h7.2.2.2.1, hs6_fr, hD_n]; dsimp [sungSpace]; omega
  have hs7_lt_base : ∀ a, a < base → s7.mem a = s5.mem a := fun a ha => by
    dsimp only [s7]; rw [hp7_rw]
    refine (h7.2.2.2.2.2 a (by rw [hs6_fr]; omega) (Or.inl (by omega))).trans ?_
    exact h6.2.2 a (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have hcv7 : FinAt C (compVertsB + cStart) s7.mem := fun q hq =>
    (hs7_lt_base _ (by omega)).trans (hcv5 q hq)
  set rawL : List (Fin (C.length + 3) × Fin (C.length + 3)) :=
    dagSuperbubbles (sungGraph G C rLoc)
  have hdag_len : rawL.length ≤ C.length + 3 :=
    length_dagSuperbubbles_le (sungGraph G C rLoc)
  have hfr_o' : outB + 2 * (outCnt + (List.filterMap (decodeSungPair G C rLoc) rawL).length) ≤
      base := hfr_o
  have hd_cv_o' : compVertsB + cStart + C.length ≤ outB ∨
      outB + 2 * (outCnt + (List.filterMap (decodeSungPair G C rLoc) rawL).length) ≤
        compVertsB + cStart := hd_cv_o
  -- Step 8: decodeSungProg
  have h8 := decodeSung_spec G rLoc (w := w) (tmpOutB := tmpOutB) (outB := outB)
    (compVertsB := compVertsB) (cStart := cStart) (outCnt0 := outCnt)
    rawL hdag_len (by omega) hd_cv_o'
    (hfit.of_le (by dsimp [sungSpace]; omega)) (by rw [hs7_fr]; dsimp [sungSpace]; omega)
    (by rw [hs7_fr]; dsimp [sungSpace]; omega) (by rw [hs7_fr]; dsimp [sungSpace]; omega)
    (by dsimp only [s7]; rw [hp7_rw]; exact h7.2.2.2.2.1) hcv7
  let p8 := decodeSungProg ((((tmpOutB, outB), (compVertsB, cStart)), (k, rLoc.val)),
    (rawCnt, outCnt))
  have hp8_rw : p8 = iterate decodeSungStep (((tmpOutB, outB), (compVertsB, cStart)),
      (C.length, rLoc.val)) rawL.length (0, outCnt) := by
    simp only [p8, decodeSungProg_eq_iterate]; rw [hraw_eq]; rfl
  have hv7 : (Memory.spec w).ValidHistory s6 ((Memory.spec w).clientHistory s6 p7) := by
    rw [hp7_rw]; exact h7.1
  have hv8 : (Memory.spec w).ValidHistory s7 ((Memory.spec w).clientHistory s7 p8) := by
    rw [hp8_rw]; exact h8.2.1
  refine ⟨⟨hlay_csr, hfit.of_le (by dsimp [sungSpace]; omega),
      hfit.of_le (by dsimp [sungSpace]; omega), hfit.of_le (by dsimp [sungSpace]; omega),
      hfit.of_le (by dsimp [sungSpace]; omega), ⟨sungPairs G C rLoc, rfl, hpairs5⟩⟩,
    ⟨by rw [hs6_fr]; omega, by rw [hs6_fr]; omega, by rw [hs6_fr]; omega,
      hfit.of_le (by rw [hs6_fr]; dsimp [sungSpace]; omega),
      ⟨sungGraph G C rLoc, rfl, hD_m, hacyc, hcsr6⟩⟩,
    by change iterationSafe decodeSungStep decodeSungSafe w _ rawCnt (0, outCnt) s7
       rw [hraw_eq]; exact h8.1,
    validHistory_bind_step hv6 (validHistory_bind_step hv7
      (validHistory_bind_step hv8 (validHistory_pure _ _ _))),
    ?_,
    by rw [clientResult_bind, clientResult_bind, clientResult_bind]
       change (Memory.spec 0).clientResult ((Memory.spec 0).clientState s7 p8)
         (pure ((Memory.spec 0).clientResult s7 p8).2) = _
       rw [clientResult_pure, hp8_rw, h8.2.2.2.1]; rfl,
    by rw [clientState_bind, clientState_bind, clientState_bind, clientState_pure]
       change ((Memory.spec 0).clientState s7 p8).frontier = _
       rw [hp8_rw, h8.2.2.2.2.1, hs7_fr],
    by rw [clientState_bind, clientState_bind, clientState_bind, clientState_pure]
       change PairsAt (sungWeakSuperbubbles G C rLoc) (outB + 2 * outCnt)
         ((Memory.spec 0).clientState s7 p8).mem
       rw [hp8_rw]; exact h8.2.2.2.2.2.1,
    fun addr ha1 ha2 => by
      rw [clientState_bind, clientState_bind, clientState_bind, clientState_pure]
      change ((Memory.spec 0).clientState s7 p8).mem addr = s5.mem addr
      rw [hp8_rw, h8.2.2.2.2.2.2 addr ha2, hs7_lt_base addr ha1]⟩
  rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_pure]
  change memoryCost p6 s5 + (memoryCost p7 s6 + (memoryCost p8 s7 + 0)) ≤ _
  have mc7 : memoryCost p7 s6 ≤ 59 * (k + 3) + 21 * p2 + 1 := by
    rw [hp7_rw, ← hD_m]; exact h7.2.1
  have mc8 : memoryCost p8 s7 ≤ 6 * (k + 3) := by
    rw [hp8_rw]; exact le_trans h8.2.2.1 (by omega)
  have hsum : ∀ a6 a7 a8 : ℕ,
      a6 ≤ 5 * (k + 3) + 8 * (2 * mC + 2 * k + 2) + 1 →
      a7 ≤ 59 * (k + 3) + 21 * (2 * mC + 2 * k + 2) + 1 → a8 ≤ 6 * (k + 3) →
      a6 + (a7 + (a8 + 0)) ≤ 128 * k + 58 * mC + 270 := by omega
  exact hsum _ _ _ (le_trans hmc6 (by omega)) (le_trans mc7 (by omega)) mc8

/-- Full functional, framing, `ValidHistory`, and `O(|C| + |E(C)|)` cost specification of
`sungProg`. -/
theorem sungProg_spec (G : Graph) {C : List (Fin G.n)} (hnd : C.Nodup)
    (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v) (rLoc : Fin C.length)
    (hwit : ∀ s t : Fin C.length, s ≠ t →
      IsWeakSuperbubbleSimplified (toDigraph G) C[s] C[t] →
      C[rLoc] ∈ (weakSuperbubbleComponent (toDigraph G) C[s] C[t]).verts →
        rLoc = s ∨ rLoc = t)
    {w indOffB indEdgeB extInB extOutB compVertsB outB cStart outCnt : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hfr_io : indOffB + C.length + 1 ≤ s.frontier)
    (hfr_ie : indEdgeB + (indPairs G C).length ≤ s.frontier)
    (hfr_ei : extInB + C.length ≤ s.frontier) (hfr_eo : extOutB + C.length ≤ s.frontier)
    (hfr_cv : compVertsB + cStart + C.length ≤ s.frontier)
    (hfr_o : outB + 2 * (outCnt + (sungWeakSuperbubbles G C rLoc).length) ≤ s.frontier)
    (hd_cv_o : compVertsB + cStart + C.length ≤ outB ∨
      outB + 2 * (outCnt + (sungWeakSuperbubbles G C rLoc).length) ≤ compVertsB + cStart)
    (hfit : Fits w (s.frontier + sungSpace C.length (indPairs G C).length +
      2 * C.length + 2 * (indPairs G C).length + G.n + 16))
    (hcsr : CSRAt (indGraph G C).adj indOffB indEdgeB s.mem)
    (hei : ∀ a : Fin C.length, s.mem (extInB + a.val) = (hasExtInB G C a).toNat)
    (heo : ∀ a : Fin C.length, s.mem (extOutB + a.val) = (hasExtOutB G C a).toNat)
    (hcv : FinAt C (compVertsB + cStart) s.mem) :
    let mC := (indPairs G C).length
    let prog := sungProg ((((indOffB, indEdgeB), (extInB, extOutB)),
      ((compVertsB, outB), (cStart, outCnt))), (C.length, mC, rLoc.val))
    let t := (Memory.spec 0).clientState s prog
    sungProgSafe w ((((indOffB, indEdgeB), (extInB, extOutB)),
      ((compVertsB, outB), (cStart, outCnt))), (C.length, mC, rLoc.val)) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 160 * C.length + 80 * mC + 287 ∧
    (Memory.spec 0).clientResult s prog = outCnt + (sungWeakSuperbubbles G C rLoc).length ∧
    t.frontier = s.frontier + sungSpace C.length mC ∧
    PairsAt (sungWeakSuperbubbles G C rLoc) (outB + 2 * outCnt) t.mem ∧
    (∀ addr, addr < s.frontier →
      (addr < outB + 2 * outCnt ∨
        outB + 2 * (outCnt + (sungWeakSuperbubbles G C rLoc).length) ≤ addr) →
      t.mem addr = s.mem addr) := by
  have hp1 := sungProg_phase1 G hnd hC_scc rLoc hwf hfr_io hfr_ie hfr_ei hfr_eo hfr_cv
    hfit hcsr hei heo hcv
  let k := C.length
  let mC := (indPairs G C).length
  let base := s.frontier
  let allocSz := k + k + k + k + k + k + k + k + k + k + k + k + k + k + k + k +
    mC + mC + mC + mC + mC + mC + 19
  let pairB := base + k + k + k + k + k + k
  let curB := pairB + mC + mC + mC + mC + k + k + k + k + 4
  let dOffB := curB + k + 3
  let dEdgeB := dOffB + k + 4
  let tmpOutB := dEdgeB + mC + mC + k + k + 2
  let s0 : Memory.State := { mem := s.mem, frontier := s.frontier + allocSz }
  let s1 := (Memory.spec 0).clientState s0 (fillRange ((base, 0), k))
  let s2 := (Memory.spec 0).clientState s1
    (dfsVisitProg (((indOffB, indEdgeB), (base, base + k, base + k + k)), ((k, mC), (rLoc.val, 0))))
  let s3 := (Memory.spec 0).clientState s2
    (buildSungPosProg ((base + k, base + k + k + k + k + k), k))
  let p4 := emitSungRowsProg
    (((indOffB, indEdgeB), (base + k + k + k + k + k, pairB)), (k, rLoc.val))
  let p1 := ((Memory.spec 0).clientResult s3 p4).2
  let s4 := (Memory.spec 0).clientState s3 p4
  let p5 := emitSungExtProg ((((extInB, extOutB), pairB), (k, rLoc.val)), p1)
  let p2 := ((Memory.spec 0).clientResult s4 p5).2
  let s5 := (Memory.spec 0).clientState s4 p5
  have hp2_eq : p2 = (sungPairs G C rLoc).length := hp1.2.2.2.2.2.2.1
  have hwf5 : Memory.WellFormed w s5 := hp1.2.2.2.2.2.2.2.1
  have hs5_fr : s5.frontier = base + 16 * k + 6 * mC + 19 := hp1.2.2.2.2.2.2.2.2.1
  have hpairs5 : PairsAt (sungPairs G C rLoc) pairB s5.mem := hp1.2.2.2.2.2.2.2.2.2.1
  have hcv5 : FinAt C (compVertsB + cStart) s5.mem := hp1.2.2.2.2.2.2.2.2.2.2.1
  have hs5_lt : ∀ addr, addr < base → s5.mem addr = s.mem addr := hp1.2.2.2.2.2.2.2.2.2.2.2
  have hp2 := sungProg_phase2 G hnd hC_scc rLoc hfr_cv hfr_o hd_cv_o hfit hwf5 hs5_fr hpairs5 hcv5
  set p2Prog : Memory.Prog ℕ := do
    buildCSRFromPairs (((pairB, curB), (dOffB, dEdgeB)), (k + 3, p2))
    let rawCnt' ← dagSuperbubblesProg ((dOffB, dEdgeB), (tmpOutB, k + 3, p2))
    let (_, outCnt') ← decodeSungProg
      ((((tmpOutB, outB), (compVertsB, cStart)), (k, rLoc.val)), (rawCnt', outCnt))
    pure outCnt'
  have hp2_rw : p2Prog = (do
      buildCSRFromPairs (((pairB, curB), (dOffB, dEdgeB)), (k + 3, (sungPairs G C rLoc).length))
      let rawCnt' ← dagSuperbubblesProg
        ((dOffB, dEdgeB), (tmpOutB, k + 3, (sungPairs G C rLoc).length))
      let (_, outCnt') ← decodeSungProg
        ((((tmpOutB, outB), (compVertsB, cStart)), (k, rLoc.val)), (rawCnt', outCnt))
      pure outCnt') := by dsimp only [p2Prog]; rw [hp2_eq]
  have hs0_eq : (Memory.spec 0).clientState s (Memory.allocDirty allocSz) = s0 :=
    clientState_allocDirty 0 s _
  have hsplit_res : (Memory.spec 0).clientResult s
      (sungProg ((((indOffB, indEdgeB), (extInB, extOutB)),
        ((compVertsB, outB), (cStart, outCnt))), (k, mC, rLoc.val))) =
      (Memory.spec 0).clientResult s5 p2Prog := by
    unfold sungProg
    rw [clientResult_bind, clientResult_allocDirty, hs0_eq,
      clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind]
  have hsplit_st : (Memory.spec 0).clientState s
      (sungProg ((((indOffB, indEdgeB), (extInB, extOutB)),
        ((compVertsB, outB), (cStart, outCnt))), (k, mC, rLoc.val))) =
      (Memory.spec 0).clientState s5 p2Prog := by
    unfold sungProg
    rw [clientState_bind, clientResult_allocDirty, hs0_eq,
      clientState_bind, clientState_bind, clientState_bind, clientState_bind, clientState_bind]
  refine ⟨⟨G, C, rLoc.isLt, hnd, hC_scc, rfl, rfl, hwit, hfr_io, hfr_ie, hfr_ei, hfr_eo, hfr_cv,
      hfr_o, hd_cv_o, hwf, hfit, hcsr, hei, heo, hcv⟩, ?_, ?_,
    by rw [hsplit_res, hp2_rw]; exact hp2.2.2.2.2.2.1,
    by rw [hsplit_st, hp2_rw]; exact hp2.2.2.2.2.2.2.1,
    by rw [hsplit_st, hp2_rw]; exact hp2.2.2.2.2.2.2.2.1,
    fun addr ha1 ha2 => by
      rw [hsplit_st, hp2_rw, hp2.2.2.2.2.2.2.2.2 addr ha1 ha2, hs5_lt addr ha1]⟩
  · obtain ⟨hv0, hv1, hv2, hv3, hv4, hv5⟩ := hp1.2.2.2.2.1
    unfold sungProg
    refine validHistory_bind_step hv0 ?_
    rw [clientResult_allocDirty, hs0_eq]
    refine validHistory_bind_step hv1 (validHistory_bind_step hv2 (validHistory_bind_step hv3
      (validHistory_bind_step hv4 (validHistory_bind_step hv5 ?_))))
    change (Memory.spec w).ValidHistory s5 ((Memory.spec w).clientHistory s5 p2Prog)
    rw [hp2_rw]; exact hp2.2.2.2.1
  · have hmc15 : 1 + k + memoryCost
        (dfsVisitProg (((indOffB, indEdgeB), (base, base + k, base + k + k)),
          ((k, mC), (rLoc.val, 0)))) s1 +
      memoryCost (buildSungPosProg ((base + k, base + k + k + k + k + k), k)) s2 +
      memoryCost p4 s3 + memoryCost p5 s4 ≤ 32 * k + 22 * mC + 17 := hp1.2.2.2.2.2.1
    have hmc1 := memoryCost_fillRange base 0 k s0
    have hmcp2 : memoryCost p2Prog s5 ≤ 128 * k + 58 * mC + 270 := by
      rw [hp2_rw]; exact hp2.2.2.2.2.1
    unfold sungProg
    rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, hs0_eq,
      memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind']
    change 1 + (memoryCost (fillRange ((base, 0), k)) s0 +
      (memoryCost (dfsVisitProg (((indOffB, indEdgeB), (base, base + k, base + k + k)),
          ((k, mC), (rLoc.val, 0)))) s1 +
      (memoryCost (buildSungPosProg ((base + k, base + k + k + k + k + k), k)) s2 +
      (memoryCost p4 s3 + (memoryCost p5 s4 + memoryCost p2Prog s5))))) ≤ _
    omega

/-- Exact-basis realization certificate for `sungProg` with zero absorbed local work. -/
theorem sungProg_realizes :
    Realizes .exact sungProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ)) sungProgSafe (fun _ _ => 0) := by
  unfold sungProg
  realize [fillRange_realizes, dfsVisitProg_realizes, buildSungPosProg_realizes,
    emitSungRowsProg_realizes, emitSungExtProg_realizes, buildCSRFromPairs_realizes,
    dagSuperbubblesProg_realizes, decodeSungProg_realizes]
  all_goals (
    rcases d with ⟨⟨⟨⟨indOffB, indEdgeB⟩, ⟨extInB, extOutB⟩⟩,
      ⟨⟨compVertsB, outB⟩, ⟨cStart, outCnt⟩⟩⟩, ⟨k, mC, rLoc⟩⟩
    dsimp only [sungProgSafe] at h ⊢
    obtain ⟨G, C, hr, hnd, hC_scc, rfl, rfl, hwit, hfr_io, hfr_ie, hfr_ei, hfr_eo, hfr_cv,
      hfr_o, hd_cv_o, hwf, hfit, hcsr, hei, heo, hcv⟩ := h
    have hp1 := sungProg_phase1 G hnd hC_scc ⟨rLoc, hr⟩ hwf hfr_io hfr_ie hfr_ei hfr_eo
      hfr_cv hfit hcsr hei heo hcv
    have hp2 := sungProg_phase2 G hnd hC_scc ⟨rLoc, hr⟩ hfr_cv hfr_o hd_cv_o hfit
      hp1.2.2.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2.2.2.2.1
    first
    | exact hfit.of_le (by dsimp [sungSpace]; omega)
    | exact hp1.1.1
    | exact hp1.1.2.1
    | exact hp1.1.2.2.2.2.2.2.1
    | exact hp1.1.2.2.2.2.2.2.2.1
    | exact hp1.1.2.2.2.2.2.2.2.2.1
    | exact hp1.1.2.2.2.2.2.2.2.2.2
    | exact hp1.2.1
    | exact hp1.2.2.1
    | exact hp1.2.2.2.1
    | (rw [hp1.2.2.2.2.2.2.1]; exact hp2.1.1)
    | (rw [hp1.2.2.2.2.2.2.1]; exact hp2.1.2.1)
    | (rw [hp1.2.2.2.2.2.2.1]; exact hp2.1.2.2.2.2.1)
    | (rw [hp1.2.2.2.2.2.2.1]; exact hp2.1.2.2.2.2.2)
    | (rw [hp1.2.2.2.2.2.2.1]; exact hp2.2.1.1)
    | (rw [hp1.2.2.2.2.2.2.1]; exact hp2.2.1.2.1)
    | (rw [hp1.2.2.2.2.2.2.1]; exact hp2.2.1.2.2.1)
    | (rw [hp1.2.2.2.2.2.2.1]; exact hp2.2.1.2.2.2.1)
    | (rw [hp1.2.2.2.2.2.2.1]; exact hp2.2.1.2.2.2.2)
    | (rw [hp1.2.2.2.2.2.2.1]; exact hp2.2.2.1))

end Papers.arxiv_2605_13074
