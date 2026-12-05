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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.UndirIncProg
public import Papers.arxiv_2605_13074.LinearSuperbubbles.UndirDFSProg
public import Papers.arxiv_2605_13074.LinearSuperbubbles.ThreeECCLoop
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Top-Level Linear-Time 3-Edge-Connected Components Program (`threeECCProg`)

Composes `buildUndirIncProg`, `undirDfsProg`, `emitChildPairsProg`, `emitBackPairsProg`,
`buildCSRFromPairs`, `initIdProg`, `tsinLoopProg`, and `labelThreeECCProg` into a single
`O(n + m)` Word-RAM routine `threeECCProg` that computes exact 3-edge-connected component IDs
(`ThreeEdgeConn U`) for any 2-edge-connected undirected multigraph `U : MultiGraph`.

## Main definitions

* `Papers.«arxiv-2605.13074».threeECCSpace`: total workspace allocation `21 * n + 11 * m + 4`.
* `Papers.«arxiv-2605.13074».threeECCProg`, `Papers.«arxiv-2605.13074».threeECCSafe`:
  complete `O(n + m)` 3-ECC Word-RAM program and realization precondition.

## Main results

* `Papers.«arxiv-2605.13074».threeECCProg_realizes`: exact-basis zero-work realization certificate.
* `Papers.«arxiv-2605.13074».threeECCProg_spec`: full functional correctness (`compOfB[x] =
  compOfB[y] ↔ U.ThreeEdgeConn x y`), canonical label range `[0, numComps)`, `ValidHistory`,
  `O(n + m)` `memoryCost`, and strict framing outside `compOfB[0..n-1]`.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-- Total workspace allocated by `threeECCProg`:
`3n + 4m + 1` (incidence CSR) + `7n + m` (undirected DFS) + `11n + 6m + 3` (Tsin arrays). -/
@[expose] def threeECCSpace (n m : ℕ) : ℕ := 21 * n + 11 * m + 4

theorem threeECCSpace_eq (n m : ℕ) : threeECCSpace n m = 21 * n + 11 * m + 4 := rfl

/-! ### Stage 1: incidence CSR, undirected DFS, and Tsin pair emission (`threeECCPrepProg`) -/

private def threeECCPrepProg : ℕ × (ℕ × ℕ) → Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ))
  | (pairB, (n, m)) => do
    -- Block 1: incidence CSR (`3 * n + 4 * m + 1` words)
    let base1 ← Memory.allocDirty (n + n + n + m + m + m + m + 1)
    let degB := base1
    let incOffB := degB + n
    let curB := incOffB + n + 1
    let incNbrB := curB + n
    let incEidB := incNbrB + m + m
    let _ ← buildUndirIncProg ((((pairB, degB), (curB, incOffB)), (incNbrB, incEidB)), (n, m))
    -- Block 2: undirected DFS (`7 * n + m` words)
    let dfsBase ← undirDfsProg ((incOffB, incNbrB, incEidB), (n, m))
    let tinB := dfsBase + n + n
    let toutB := tinB + n
    let parB := toutB + n
    let preB := parB + n + n
    let isTreeB := preB + n
    -- Block 3: Tsin CSRs and working arrays (`11 * n + 6 * m + 3` words)
    let base2 ← Memory.allocDirty
      (n + n + n + n + n + n + n + n + n + n + n + m + m + m + m + m + m + 3)
    let chPairB := base2
    let upPairB := chPairB + n + n
    let inPairB := upPairB + m + m
    let _ ← emitChildPairsProg ((parB, chPairB), n)
    let (_, bCnt) ← emitBackPairsProg ((((pairB, tinB), (isTreeB, upPairB)), inPairB), m)
    pure ((base1, dfsBase), (base2, bCnt))

private def threeECCPrepSafe (wBit : ℕ) (d : ℕ × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let (pairB, (n, m)) := d
  0 < n ∧ 0 < m ∧
  pairB + 2 * m ≤ s.frontier ∧
  Memory.WellFormed wBit s ∧
  Fits wBit (s.frontier + 21 * n + 13 * m + 10) ∧
  ∃ U : MultiGraph, U.n = n ∧ U.m = m ∧ U.IsTwoEdgeConnected ∧ UndirPairsAt U pairB s.mem

private theorem threeECCPrep_internal (U : MultiGraph) (hn : 0 < U.n) (hm : 0 < U.m)
    (h2 : U.IsTwoEdgeConnected) {wBit pairB : ℕ}
    {s : Memory.State} (hfr_p : pairB + 2 * U.m ≤ s.frontier)
    (hwf : Memory.WellFormed wBit s)
    (hfit : Fits wBit (s.frontier + 21 * U.n + 13 * U.m + 10))
    (hpairs : UndirPairsAt U pairB s.mem) :
    let base1 := s.frontier
    let degB := base1
    let incOffB := degB + U.n
    let curB := incOffB + U.n + 1
    let incNbrB := curB + U.n
    let incEidB := incNbrB + U.m + U.m
    let s0 : Memory.State := ⟨s.mem, base1 + (U.n + U.n + U.n + U.m + U.m + U.m + U.m + 1)⟩
    let s1 := (Memory.spec 0).clientState s0
      (buildUndirIncProg ((((pairB, degB), (curB, incOffB)), (incNbrB, incEidB)), (U.n, U.m)))
    let dfsBase := (Memory.spec 0).clientResult s1
      (undirDfsProg ((incOffB, incNbrB, incEidB), (U.n, U.m)))
    let s2 := (Memory.spec 0).clientState s1
      (undirDfsProg ((incOffB, incNbrB, incEidB), (U.n, U.m)))
    let tinB := dfsBase + U.n + U.n
    let toutB := tinB + U.n
    let parB := toutB + U.n
    let preB := parB + U.n + U.n
    let isTreeB := preB + U.n
    let base2 := s2.frontier
    let s3 : Memory.State := ⟨s2.mem, base2 +
      (U.n + U.n + U.n + U.n + U.n + U.n + U.n + U.n + U.n + U.n + U.n +
        U.m + U.m + U.m + U.m + U.m + U.m + 3)⟩
    let chPairB := base2
    let upPairB := chPairB + U.n + U.n
    let inPairB := upPairB + U.m + U.m
    let s4 := (Memory.spec 0).clientState s3 (emitChildPairsProg ((parB, chPairB), U.n))
    let prog := threeECCPrepProg (pairB, (U.n, U.m))
    let res := (Memory.spec 0).clientResult s prog
    let t := (Memory.spec 0).clientState s prog
    (s1.frontier = base1 + 3 * U.n + 4 * U.m + 1 ∧
      dfsBase = s1.frontier ∧ s2.frontier = base1 + 10 * U.n + 5 * U.m + 1) ∧
    buildUndirIncSafe wBit
      ((((pairB, degB), (curB, incOffB)), (incNbrB, incEidB)), (U.n, U.m)) s0 ∧
    undirDfsProgSafe wBit ((incOffB, incNbrB, incEidB), (U.n, U.m)) s1 ∧
    iterationSafe emitChildPairsStep emitChildPairsSafe wBit (parB, chPairB) (U.n - 1) 0 s3 ∧
    iterationSafe emitBackPairsStep emitBackPairsSafe wBit
      (((pairB, tinB), (isTreeB, upPairB)), inPairB) U.m (0, 0) s4 ∧
    (Memory.spec wBit).ValidHistory s ((Memory.spec wBit).clientHistory s prog) ∧
    memoryCost prog s ≤ 26 * U.n + 56 * U.m + 10 ∧
    res.1 = (base1, base1 + 3 * U.n + 4 * U.m + 1) ∧
    res.2.1 = base1 + 10 * U.n + 5 * U.m + 1 ∧
    t.frontier = base1 + 21 * U.n + 11 * U.m + 4 ∧
    (∃ (T : DFSTree U) (order : List (Fin U.n)),
      T.root = ⟨0, hn⟩ ∧ order.length = U.n ∧
      (∀ (i : ℕ) (hi : i < order.length), T.tin (order[i]'hi) = i) ∧
      res.2.2 = (backEdgesOf T).length ∧
      FinAt order (res.1.2 + 6 * U.n) t.mem ∧
      (∀ v : Fin U.n, t.mem (base1 + v.val) = U.cutDeg {v}) ∧
      (∀ v : Fin U.n, t.mem (res.1.2 + 2 * U.n + v.val) = T.tin v) ∧
      (∀ v : Fin U.n, t.mem (res.1.2 + 3 * U.n + v.val) = T.tout v) ∧
      PairsAt (childPairsOf T) res.2.1 t.mem ∧
      PairsAt (upBackPairsOf T) (res.2.1 + 2 * U.n) t.mem ∧
      PairsAt (inBackPairsOf T) (res.2.1 + 2 * U.n + 2 * U.m) t.mem) ∧
    (∀ a < s.frontier, t.mem a = s.mem a) := by
  classical
  let base1 := s.frontier
  let degB := base1
  let incOffB := degB + U.n
  let curB := incOffB + U.n + 1
  let incNbrB := curB + U.n
  let incEidB := incNbrB + U.m + U.m
  have hsp1 : U.n + U.n + U.n + U.m + U.m + U.m + U.m + 1 = 3 * U.n + 4 * U.m + 1 := by omega
  set s0 : Memory.State := ⟨s.mem, base1 + (U.n + U.n + U.n + U.m + U.m + U.m + U.m + 1)⟩
  have hfr0 : s0.frontier = base1 + 3 * U.n + 4 * U.m + 1 := by dsimp only [s0]; omega
  have hv0 : (Memory.spec wBit).ValidHistory s
      ((Memory.spec wBit).clientHistory s
        (Memory.allocDirty (U.n + U.n + U.n + U.m + U.m + U.m + U.m + 1))) :=
    validHistory_allocDirty (hfit.of_le (by omega))
  have hwf0 : Memory.WellFormed wBit s0 := by
    have h := wellFormed_clientState hwf hv0; rw [clientState_allocDirty] at h; exact h
  -- Step 1: buildUndirIncProg
  set p1 := buildUndirIncProg ((((pairB, degB), (curB, incOffB)), (incNbrB, incEidB)), (U.n, U.m))
  set s1 := (Memory.spec 0).clientState s0 p1
  have h1 := buildUndirIncProg_spec U (w := wBit) (pairB := pairB) (degB := degB) (curB := curB)
    (incOffB := incOffB) (incNbrB := incNbrB) (incEidB := incEidB)
    (by dsimp only [degB, base1]; omega) (by dsimp only [curB, incOffB, degB]; omega)
    (by dsimp only [incOffB, degB]; omega) (by dsimp only [incNbrB, curB, incOffB, degB]; omega)
    (by dsimp only [incEidB, incNbrB, curB, incOffB, degB]; omega) hwf0
    (by rw [hfr0]; dsimp only [incEidB, incNbrB, curB, incOffB, degB]; omega)
    (hfit.of_le (by dsimp only [incEidB, incNbrB, curB, incOffB, degB, base1]; omega)) hpairs
  have hwf1 : Memory.WellFormed wBit s1 := wellFormed_clientState hwf0 h1.2.1
  have hfr1 : s1.frontier = base1 + 3 * U.n + 4 * U.m + 1 := h1.2.2.2.1.trans hfr0
  -- Step 2: undirDfsProg
  set p2 := undirDfsProg ((incOffB, incNbrB, incEidB), (U.n, U.m))
  set dfsBase := (Memory.spec 0).clientResult s1 p2
  set s2 := (Memory.spec 0).clientState s1 p2
  have hconn : ∀ u v : Fin U.n, U.ReachWithout ∅ u v := fun u v =>
    U.reachWithout_mono (Finset.empty_subset _) (h2 ⟨0, hm⟩ u v)
  have h2_spec := undirDfsProg_spec U hn hm hconn (w := wBit)
    (incOffB := incOffB) (incNbrB := incNbrB) (incEidB := incEidB)
    (by rw [hfr1]; dsimp only [incOffB, degB]; omega)
    (by rw [hfr1]; dsimp only [incNbrB, curB, incOffB, degB]; omega)
    (by rw [hfr1]; dsimp only [incEidB, incNbrB, curB, incOffB, degB]; omega)
    (hfit.of_le (by rw [hfr1]; dsimp only [base1]; omega)) h1.2.2.2.2.1
  have hwf2 : Memory.WellFormed wBit s2 := wellFormed_clientState hwf1 h2_spec.2.1
  have hdfs_eq : dfsBase = s1.frontier := h2_spec.2.2.2.1
  have hfr2 : s2.frontier = base1 + 10 * U.n + 5 * U.m + 1 := by
    rw [h2_spec.2.2.2.2.1, hfr1]; omega
  obtain ⟨T, hroot, htin2, htout2, hpar2, _, hpre2_ex, hist2⟩ := h2_spec.2.2.2.2.2.1
  let ordF : Fin U.n → Fin U.n := fun i => Classical.choose (hpre2_ex i.val i.isLt)
  let order : List (Fin U.n) := (List.finRange U.n).map ordF
  have hord_len : order.length = U.n := by simp [order]
  have htin_ord : ∀ (t : ℕ) (ht : t < order.length), T.tin (order[t]'ht) = t := by
    intro t ht
    have ht' : t < U.n := by rw [hord_len] at ht; exact ht
    have hget : order[t]'ht = ordF ⟨t, ht'⟩ := by simp [order]
    rw [hget]; exact (Classical.choose_spec (hpre2_ex t ht')).2
  let tinB := dfsBase + U.n + U.n
  let toutB := tinB + U.n
  let parB := toutB + U.n
  let preB := parB + U.n + U.n
  let isTreeB := preB + U.n
  have hpre2 : FinAt order preB s2.mem := by
    intro i hi
    have hi' : i < U.n := by rw [hord_len] at hi; exact hi
    have hget : order[i]'hi = ordF ⟨i, hi'⟩ := by simp [order]
    have hpeq : preB + i = s1.frontier + 6 * U.n + i := by
      dsimp only [preB, parB, toutB, tinB]; rw [hdfs_eq]; omega
    rw [hget, hpeq]; exact (Classical.choose_spec (hpre2_ex i hi')).1
  -- Step 3: allocDirty Block 3
  let base2 := s2.frontier
  have hsp2 : U.n + U.n + U.n + U.n + U.n + U.n + U.n + U.n + U.n + U.n + U.n +
      U.m + U.m + U.m + U.m + U.m + U.m + 3 = 11 * U.n + 6 * U.m + 3 := by omega
  set s3 : Memory.State := ⟨s2.mem, base2 +
    (U.n + U.n + U.n + U.n + U.n + U.n + U.n + U.n + U.n + U.n + U.n +
      U.m + U.m + U.m + U.m + U.m + U.m + 3)⟩
  have hfr3 : s3.frontier = base1 + 21 * U.n + 11 * U.m + 4 := by
    dsimp only [s3, base2]; rw [hsp2, hfr2]; omega
  have hv3 : (Memory.spec wBit).ValidHistory s2
      ((Memory.spec wBit).clientHistory s2 (Memory.allocDirty
        (U.n + U.n + U.n + U.n + U.n + U.n + U.n + U.n + U.n + U.n + U.n +
          U.m + U.m + U.m + U.m + U.m + U.m + 3))) :=
    validHistory_allocDirty (hfit.of_le (by rw [hsp2, hfr2]; dsimp only [base1]; omega))
  have hwf3 : Memory.WellFormed wBit s3 := by
    have h := wellFormed_clientState hwf2 hv3; rw [clientState_allocDirty] at h; exact h
  let chPairB := base2
  let upPairB := chPairB + U.n + U.n
  let inPairB := upPairB + U.m + U.m
  have hpar3 : ∀ v : Fin U.n, s3.mem (parB + v.val) = (T.parent v).val := fun v => by
    have hpeq : parB + v.val = s1.frontier + 4 * U.n + v.val := by
      dsimp only [parB, toutB, tinB]; rw [hdfs_eq]; omega
    dsimp only [s3]; rw [hpeq]; exact hpar2 v
  have htin3 : ∀ v : Fin U.n, s3.mem (tinB + v.val) = T.tin v := fun v => by
    have hteq : tinB + v.val = s1.frontier + 2 * U.n + v.val := by
      dsimp only [tinB]; rw [hdfs_eq]; omega
    dsimp only [s3]; rw [hteq]; exact htin2 v
  have htout3 : ∀ v : Fin U.n, s3.mem (toutB + v.val) = T.tout v := fun v => by
    have hteq : toutB + v.val = s1.frontier + 3 * U.n + v.val := by
      dsimp only [toutB, tinB]; rw [hdfs_eq]; omega
    dsimp only [s3]; rw [hteq]; exact htout2 v
  have hist3 : ∀ e : Fin U.m,
      s3.mem (isTreeB + e.val) = (decide (T.IsTreeEdge e)).toNat := fun e => by
    have heeq : isTreeB + e.val = s1.frontier + 7 * U.n + e.val := by
      dsimp only [isTreeB, preB, parB, toutB, tinB]; rw [hdfs_eq]; omega
    dsimp only [s3]; rw [heeq]
    obtain ⟨hiff, hle1⟩ := hist2 e
    have hle1' : s2.mem (s1.frontier + 7 * U.n + e.val) ≤ 1 := hle1
    by_cases ht : T.IsTreeEdge e
    · rw [hiff.mpr ht, decide_eq_true ht]; rfl
    · have hne1 : s2.mem (s1.frontier + 7 * U.n + e.val) ≠ 1 := fun h => ht (hiff.mp h)
      have h0 : s2.mem (s1.frontier + 7 * U.n + e.val) = 0 := by omega
      rw [h0, decide_eq_false ht]; rfl
  have hpairs3 : UndirPairsAt U pairB s3.mem := fun e => by
    dsimp only [s3]
    rw [h2_spec.2.2.2.2.2.2 _ (by have := e.isLt; rw [hfr1]; dsimp only [base1]; omega),
      h2_spec.2.2.2.2.2.2 _ (by have := e.isLt; rw [hfr1]; dsimp only [base1]; omega),
      h1.2.2.2.2.2.2 _ (Or.inl (by have := e.isLt; dsimp only [degB, base1]; omega)),
      h1.2.2.2.2.2.2 _ (Or.inl (by have := e.isLt; dsimp only [degB, base1]; omega))]
    exact hpairs e
  have hdeg3 : ∀ v : Fin U.n, s3.mem (degB + v.val) = U.cutDeg {v} := fun v => by
    dsimp only [s3]
    rw [h2_spec.2.2.2.2.2.2 _ (by have := v.isLt; rw [hfr1]; dsimp only [degB]; omega)]
    exact h1.2.2.2.2.2.1 v
  -- Step 4: emitChildPairsProg
  set s4 := (Memory.spec 0).clientState s3 (emitChildPairsProg ((parB, chPairB), U.n))
  have h4 := emitChildPairs_spec hn T (w := wBit) (parB := parB) (chPairB := chPairB)
    (by dsimp only [parB, toutB, tinB, chPairB, base2]; rw [hdfs_eq, hfr2, hfr1]; omega)
    (hfit.of_le (by dsimp only [chPairB, base2]; rw [hfr2]; dsimp only [base1]; omega))
    (by rw [hfr3]; dsimp only [chPairB, base2]; rw [hfr2]; omega) hpar3
  have hfr4 : s4.frontier = base1 + 21 * U.n + 11 * U.m + 4 := h4.2.2.2.1.trans hfr3
  -- Step 5: emitBackPairsProg
  set pBack := emitBackPairsProg ((((pairB, tinB), (isTreeB, upPairB)), inPairB), U.m)
  set bCnt := ((Memory.spec 0).clientResult s4 pBack).2
  set s5 := (Memory.spec 0).clientState s4 pBack
  have h4_lt : ∀ a < chPairB, s4.mem a = s3.mem a := fun a ha => h4.2.2.2.2.2 a (Or.inl ha)
  have h5 := emitBackPairs_spec T (w := wBit) (pairB := pairB) (tinB := tinB)
    (isTreeB := isTreeB) (upPairB := upPairB) (inPairB := inPairB)
    (by dsimp only [upPairB, chPairB, base2]; rw [hfr2]; dsimp only [base1]; omega)
    (by dsimp only [tinB, upPairB, chPairB, base2]; rw [hdfs_eq, hfr2, hfr1]; omega)
    (by
      dsimp only [isTreeB, preB, parB, toutB, tinB, upPairB, chPairB, base2]
      rw [hdfs_eq, hfr2, hfr1]; omega)
    (by dsimp only [inPairB, upPairB]; omega)
    (hfit.of_le (by
      dsimp only [inPairB, upPairB, chPairB, base2]; rw [hfr2]; dsimp only [base1]; omega))
    (by rw [hfr4]; dsimp only [inPairB, upPairB, chPairB, base2]; rw [hfr2]; omega)
    (fun e => ⟨(h4_lt _ (by
      have := e.isLt; dsimp only [chPairB, base2]; rw [hfr2]; dsimp only [base1]; omega)).trans
      (hpairs3 e).1,
      (h4_lt _ (by
        have := e.isLt; dsimp only [chPairB, base2]; rw [hfr2]; dsimp only [base1]; omega)).trans
      (hpairs3 e).2⟩)
    (fun v => (h4_lt _ (by
      have := v.isLt; dsimp only [tinB, chPairB, base2]; rw [hdfs_eq, hfr2, hfr1]; omega)).trans
      (htin3 v))
    (fun e => (h4_lt _ (by
      have := e.isLt; dsimp only [isTreeB, preB, parB, toutB, tinB, chPairB, base2]
      rw [hdfs_eq, hfr2, hfr1]; omega)).trans (hist3 e))
  have hfr5 : s5.frontier = base1 + 21 * U.n + 11 * U.m + 4 := h5.2.2.2.2.1.trans hfr4
  have hbCnt_eq : bCnt = (backEdgesOf T).length := congrArg Prod.snd h5.2.2.2.1
  have hs5_lt_b2 : ∀ a < base2, s5.mem a = s3.mem a := fun a ha => by
    rw [h5.2.2.2.2.2.2.2 a (Or.inl (by dsimp only [upPairB, chPairB]; omega)), h4_lt a ha]
  have hres_eq : (Memory.spec 0).clientResult s (threeECCPrepProg (pairB, (U.n, U.m))) =
      ((base1, dfsBase), (base2, bCnt)) := by
    unfold threeECCPrepProg
    rw [clientResult_bind, clientResult_allocDirty, clientState_allocDirty]
    change (Memory.spec 0).clientResult s0 _ = _
    rw [clientResult_bind]; change (Memory.spec 0).clientResult s1 _ = _
    rw [clientResult_bind]; change (Memory.spec 0).clientResult s2 _ = _
    rw [clientResult_bind, clientResult_allocDirty, clientState_allocDirty]
    change (Memory.spec 0).clientResult s3 _ = _
    rw [clientResult_bind]; change (Memory.spec 0).clientResult s4 _ = _
    rw [clientResult_bind, clientResult_pure]
  have hst_eq : (Memory.spec 0).clientState s (threeECCPrepProg (pairB, (U.n, U.m))) = s5 := by
    unfold threeECCPrepProg
    rw [clientState_bind, clientResult_allocDirty, clientState_allocDirty]
    change (Memory.spec 0).clientState s0 _ = _
    rw [clientState_bind]; change (Memory.spec 0).clientState s1 _ = _
    rw [clientState_bind]; change (Memory.spec 0).clientState s2 _ = _
    rw [clientState_bind, clientResult_allocDirty, clientState_allocDirty]
    change (Memory.spec 0).clientState s3 _ = _
    rw [clientState_bind]; change (Memory.spec 0).clientState s4 _ = _
    rw [clientState_bind, clientState_pure]
  refine ⟨⟨hfr1, hdfs_eq, hfr2⟩, h1.1, h2_spec.1, h4.1, h5.1, ?_, ?_,
    by rw [hres_eq]; exact Prod.ext rfl (by rw [hdfs_eq, hfr1]),
    by rw [hres_eq]; exact hfr2,
    by rw [hst_eq]; exact hfr5, ?_, ?_⟩
  · unfold threeECCPrepProg
    refine validHistory_bind_step hv0 ?_
    rw [clientResult_allocDirty, clientState_allocDirty]
    refine validHistory_bind_step h1.2.1 (validHistory_bind_step h2_spec.2.1 ?_)
    refine validHistory_bind_step hv3 ?_
    rw [clientResult_allocDirty, clientState_allocDirty]
    exact validHistory_bind_step h4.2.1 (validHistory_bind_step h5.2.1 (validHistory_pure _ _ _))
  · unfold threeECCPrepProg
    rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, clientState_allocDirty]
    change 1 + memoryCost _ s0 ≤ _
    rw [memoryCost_bind']; change 1 + (memoryCost p1 s0 + memoryCost _ s1) ≤ _
    rw [memoryCost_bind']; change 1 + (memoryCost p1 s0 + (memoryCost p2 s1 + memoryCost _ s2)) ≤ _
    rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, clientState_allocDirty]
    change 1 + (memoryCost p1 s0 + (memoryCost p2 s1 + (1 + memoryCost _ s3))) ≤ _
    rw [memoryCost_bind', memoryCost_bind', memoryCost_pure]
    change 1 + (memoryCost p1 s0 + (memoryCost p2 s1 + (1 +
      (memoryCost (emitChildPairsProg ((parB, chPairB), U.n)) s3 +
        (memoryCost pBack s4 + 0))))) ≤ _
    have mc1 : memoryCost p1 s0 ≤ 5 * U.n + 16 * U.m + 1 := h1.2.2.1
    have mc2 : memoryCost p2 s1 ≤ 16 * U.n + 31 * U.m + 7 := h2_spec.2.2.1
    have mc4 := h4.2.2.1
    have mc5 : memoryCost pBack s4 ≤ 9 * U.m := h5.2.2.1
    omega
  · refine ⟨T, order, hroot, hord_len, htin_ord, by rw [hres_eq]; exact hbCnt_eq,
      fun i hi => by
        rw [hst_eq, hres_eq]
        have haddr : dfsBase + 6 * U.n + i = preB + i := by
          dsimp only [preB, parB, toutB, tinB]; omega
        rw [haddr, hs5_lt_b2 _ (by
          rw [hord_len] at hi; dsimp only [preB, parB, toutB, tinB, base2]
          rw [hdfs_eq, hfr2, hfr1]; omega)]
        exact hpre2 i hi,
      fun v => by
        rw [hst_eq, hs5_lt_b2 _ (by have := v.isLt; dsimp only [base2]; rw [hfr2]; omega)]
        exact hdeg3 v,
      fun v => by
        rw [hst_eq, hres_eq]
        have haddr : dfsBase + 2 * U.n + v.val = tinB + v.val := by dsimp only [tinB]; omega
        rw [haddr, hs5_lt_b2 _ (by
          have := v.isLt; dsimp only [tinB, base2]; rw [hdfs_eq, hfr2, hfr1]; omega)]
        exact htin3 v,
      fun v => by
        rw [hst_eq, hres_eq]
        have haddr : dfsBase + 3 * U.n + v.val = toutB + v.val := by dsimp only [toutB, tinB]; omega
        rw [haddr, hs5_lt_b2 _ (by
          have := v.isLt; dsimp only [toutB, tinB, base2]; rw [hdfs_eq, hfr2, hfr1]; omega)]
        exact htout3 v,
      fun q hq => by
        rw [hst_eq, hres_eq]; dsimp only
        rw [length_childPairsOf] at hq
        rw [h5.2.2.2.2.2.2.2 _ (Or.inl (by dsimp only [upPairB, chPairB]; omega)),
          h5.2.2.2.2.2.2.2 _ (Or.inl (by dsimp only [upPairB, chPairB]; omega))]
        exact h4.2.2.2.2.1 q (by rw [length_childPairsOf]; exact hq),
      fun q hq => by
        rw [hst_eq, hres_eq]; dsimp only
        have h1' : base2 + 2 * U.n + q + q = upPairB + q + q := by
          dsimp only [upPairB, chPairB]; omega
        rw [h1']; exact h5.2.2.2.2.2.1 q hq,
      fun q hq => by
        rw [hst_eq, hres_eq]; dsimp only
        have h1' : base2 + 2 * U.n + 2 * U.m + q + q = inPairB + q + q := by
          dsimp only [inPairB, upPairB, chPairB]; omega
        rw [h1']; exact h5.2.2.2.2.2.2.1 q hq⟩
  · intro a ha
    rw [hst_eq, hs5_lt_b2 a (by dsimp only [base2]; rw [hfr2]; dsimp only [base1]; omega)]
    dsimp only [s3]
    rw [h2_spec.2.2.2.2.2.2 a (by rw [hfr1]; dsimp only [base1]; omega),
      h1.2.2.2.2.2.2 a (Or.inl (by dsimp only [degB, base1]; omega))]

private theorem threeECCPrepProg_realizes :
    Realizes .exact threeECCPrepProg (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ))) threeECCPrepSafe (fun _ _ => 0) := by
  unfold threeECCPrepProg
  realize [buildUndirIncProg_realizes, undirDfsProg_realizes, emitChildPairsProg_realizes,
    emitBackPairsProg_realizes]
  all_goals (
    rcases d with ⟨pairB, ⟨n, m⟩⟩
    dsimp only [threeECCPrepSafe] at h ⊢
    obtain ⟨hn, hm, hfrp, hwf, hfit, U, rfl, rfl, h2, hpairs⟩ := h
    have hi := threeECCPrep_internal U hn hm h2 hfrp hwf hfit hpairs
    obtain ⟨hfr1, hdfs, hfr2⟩ := hi.1
    first
    | exact hn
    | ((try rw [hdfs]); (try rw [hfr2]); (try rw [hfr1]); exact hfit.of_le (by omega))
    | exact hi.2.1
    | exact hi.2.2.1
    | exact hi.2.2.2.1
    | exact hi.2.2.2.2.1)

/-! ### Stage 2: build the 3 Tsin CSRs and run Tsin + labeling (`threeECCRunProg`) -/

private def threeECCRunProg :
    (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) → Memory.Prog ℕ
  | (((base1, dfsBase), (base2, compOfB)), ((n, m), bCnt)) => do
    let degB := base1
    let tinB := dfsBase + n + n
    let toutB := tinB + n
    let preB := toutB + n + n + n
    let chPairB := base2
    let upPairB := chPairB + n + n
    let inPairB := upPairB + m + m
    let chOffB := inPairB + m + m
    let chEdgeB := chOffB + n + 1
    let upOffB := chEdgeB + n
    let upEdgeB := upOffB + n + 1
    let inOffB := upEdgeB + m
    let inEdgeB := inOffB + n + 1
    let lowptB := inEdgeB + m
    let curDegB := lowptB + n
    let dsuParB := curDegB + n
    let nextB := dsuParB + n
    let csrCntB := nextB + n
    let _ ← buildCSRFromPairs (((chPairB, csrCntB), (chOffB, chEdgeB)), (n, n - 1))
    let _ ← buildCSRFromPairs (((upPairB, csrCntB), (upOffB, upEdgeB)), (n, bCnt))
    let _ ← buildCSRFromPairs (((inPairB, csrCntB), (inOffB, inEdgeB)), (n, bCnt))
    let _ ← initIdProg (dsuParB, n)
    let _ ← tsinLoopProg
      ((((preB, degB), (tinB, toutB)), ((upOffB, upEdgeB), (chOffB, chEdgeB))),
        (((inOffB, inEdgeB), (lowptB, curDegB)), ((dsuParB, nextB), n)))
    let (_, numComps) ← labelThreeECCProg (((preB, dsuParB), compOfB), n)
    pure numComps

private def threeECCRunSafe (wBit : ℕ)
    (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) (s : Memory.State) : Prop :=
  let (((base1, dfsBase), (base2, compOfB)), ((n, m), bCnt)) := d
  0 < n ∧ 0 < m ∧
  compOfB + n ≤ base1 ∧
  dfsBase = base1 + 3 * n + 4 * m + 1 ∧
  base2 = base1 + 10 * n + 5 * m + 1 ∧
  s.frontier = base1 + 21 * n + 11 * m + 4 ∧
  Memory.WellFormed wBit s ∧
  Fits wBit (base1 + 21 * n + 13 * m + 10) ∧
  ∃ (U : MultiGraph) (hn : 0 < U.n) (T : DFSTree U) (order : List (Fin U.n)),
    U.n = n ∧ U.m = m ∧ U.IsTwoEdgeConnected ∧
    T.root = ⟨0, hn⟩ ∧ order.length = U.n ∧
    (∀ (i : ℕ) (hi : i < order.length), T.tin (order[i]'hi) = i) ∧
    bCnt = (backEdgesOf T).length ∧
    FinAt order (dfsBase + 6 * U.n) s.mem ∧
    (∀ v : Fin U.n, s.mem (base1 + v.val) = U.cutDeg {v}) ∧
    (∀ v : Fin U.n, s.mem (dfsBase + 2 * U.n + v.val) = T.tin v) ∧
    (∀ v : Fin U.n, s.mem (dfsBase + 3 * U.n + v.val) = T.tout v) ∧
    PairsAt (childPairsOf T) base2 s.mem ∧
    PairsAt (upBackPairsOf T) (base2 + 2 * U.n) s.mem ∧
    PairsAt (inBackPairsOf T) (base2 + 2 * U.n + 2 * U.m) s.mem

private abbrev teChOffB (b2 n m : ℕ) := b2 + n + n + m + m + m + m
private abbrev teUpOffB (b2 n m : ℕ) := teChOffB b2 n m + n + 1 + n
private abbrev teInOffB (b2 n m : ℕ) := teUpOffB b2 n m + n + 1 + m
private abbrev teLowptB (b2 n m : ℕ) := teInOffB b2 n m + n + 1 + m

private theorem threeECCCSRs_internal (U : MultiGraph) (hn : 0 < U.n) (hm : 0 < U.m)
    {T : DFSTree U} {wBit base1 base2 bCnt : ℕ} {s : Memory.State}
    (hb2 : base2 = base1 + 10 * U.n + 5 * U.m + 1)
    (hfr : s.frontier = base1 + 21 * U.n + 11 * U.m + 4)
    (hwf : Memory.WellFormed wBit s)
    (hfit : Fits wBit (base1 + 21 * U.n + 13 * U.m + 10))
    (hbCnt_eq : bCnt = (backEdgesOf T).length)
    (hch_pairs : PairsAt (childPairsOf T) base2 s.mem)
    (hup_pairs : PairsAt (upBackPairsOf T) (base2 + 2 * U.n) s.mem)
    (hin_pairs : PairsAt (inBackPairsOf T) (base2 + 2 * U.n + 2 * U.m) s.mem) :
    let chPairB := base2
    let upPairB := chPairB + U.n + U.n
    let inPairB := upPairB + U.m + U.m
    let chOffB := inPairB + U.m + U.m
    let chEdgeB := chOffB + U.n + 1
    let upOffB := chEdgeB + U.n
    let upEdgeB := upOffB + U.n + 1
    let inOffB := upEdgeB + U.m
    let inEdgeB := inOffB + U.n + 1
    let lowptB := inEdgeB + U.m
    let curDegB := lowptB + U.n
    let dsuParB := curDegB + U.n
    let nextB := dsuParB + U.n
    let csrCntB := nextB + U.n
    let p6 := buildCSRFromPairs (((chPairB, csrCntB), (chOffB, chEdgeB)), (U.n, U.n - 1))
    let s6 := (Memory.spec 0).clientState s p6
    let p7 := buildCSRFromPairs (((upPairB, csrCntB), (upOffB, upEdgeB)), (U.n, bCnt))
    let s7 := (Memory.spec 0).clientState s6 p7
    let p8 := buildCSRFromPairs (((inPairB, csrCntB), (inOffB, inEdgeB)), (U.n, bCnt))
    let s8 := (Memory.spec 0).clientState s7 p8
    (BuildCSRLayout chPairB csrCntB chOffB chEdgeB U.n (U.n - 1) ∧
      Fits wBit (chPairB + 2 * (U.n - 1) + 1) ∧ Fits wBit (csrCntB + U.n) ∧
      Fits wBit (chOffB + U.n + 1) ∧ Fits wBit (chEdgeB + (U.n - 1)) ∧
      ∃ edges : List (Fin U.n × Fin U.n), edges.length = U.n - 1 ∧
        PairsAt edges chPairB s.mem) ∧
    (BuildCSRLayout upPairB csrCntB upOffB upEdgeB U.n bCnt ∧
      Fits wBit (upPairB + 2 * bCnt + 1) ∧ Fits wBit (csrCntB + U.n) ∧
      Fits wBit (upOffB + U.n + 1) ∧ Fits wBit (upEdgeB + bCnt) ∧
      ∃ edges : List (Fin U.n × Fin U.n), edges.length = bCnt ∧
        PairsAt edges upPairB s6.mem) ∧
    (BuildCSRLayout inPairB csrCntB inOffB inEdgeB U.n bCnt ∧
      Fits wBit (inPairB + 2 * bCnt + 1) ∧ Fits wBit (csrCntB + U.n) ∧
      Fits wBit (inOffB + U.n + 1) ∧ Fits wBit (inEdgeB + bCnt) ∧
      ∃ edges : List (Fin U.n × Fin U.n), edges.length = bCnt ∧
        PairsAt edges inPairB s7.mem) ∧
    (Memory.spec wBit).ValidHistory s ((Memory.spec wBit).clientHistory s p6) ∧
    (Memory.spec wBit).ValidHistory s6 ((Memory.spec wBit).clientHistory s6 p7) ∧
    (Memory.spec wBit).ValidHistory s7 ((Memory.spec wBit).clientHistory s7 p8) ∧
    memoryCost p6 s + memoryCost p7 s6 + memoryCost p8 s7 ≤ 23 * U.n + 16 * U.m + 3 ∧
    s8.frontier = base1 + 21 * U.n + 11 * U.m + 4 ∧
    CSRAt (adjFromPairs U.n (childPairsOf T)) chOffB chEdgeB s8.mem ∧
    CSRAt (adjFromPairs U.n (upBackPairsOf T)) upOffB upEdgeB s8.mem ∧
    CSRAt (adjFromPairs U.n (inBackPairsOf T)) inOffB inEdgeB s8.mem ∧
    (∀ a < base2, s8.mem a = s.mem a) := by
  intro chPairB upPairB inPairB chOffB chEdgeB upOffB upEdgeB inOffB inEdgeB lowptB curDegB
    dsuParB nextB csrCntB
  have hbCnt_le : bCnt ≤ U.m := hbCnt_eq ▸ length_backEdgesOf_le T
  have hup_len : (upBackPairsOf T).length = bCnt := by simp [upBackPairsOf_length, hbCnt_eq]
  have hin_len : (inBackPairsOf T).length = bCnt := by simp [inBackPairsOf_length, hbCnt_eq]
  have hlay6 : BuildCSRLayout chPairB csrCntB chOffB chEdgeB U.n (U.n - 1) :=
    ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
     Or.inr (by omega), Or.inr (by omega), Or.inl (by omega)⟩
  set s6 := (Memory.spec 0).clientState s
    (buildCSRFromPairs (((chPairB, csrCntB), (chOffB, chEdgeB)), (U.n, U.n - 1)))
  have h6_mem := buildCSRFromPairs_spec (childPairsOf T)
    (by rw [length_childPairsOf]; exact hlay6) hch_pairs
  have h6_vh := validHistory_buildCSRFromPairs (w := wBit) (childPairsOf T) hwf
    (by rw [length_childPairsOf]; exact hlay6) hch_pairs
    (by rw [length_childPairsOf]; omega) (by omega) (by omega)
    (by rw [length_childPairsOf]; omega) (hfit.of_le (by omega))
    (hfit.of_le (by rw [length_childPairsOf]; omega))
  have h6_mc := memoryCost_buildCSRFromPairs chPairB csrCntB chOffB chEdgeB U.n (U.n - 1) s
  rw [length_childPairsOf] at h6_mem h6_vh
  have hwf6 : Memory.WellFormed wBit s6 := wellFormed_clientState hwf h6_vh
  have hfr6 : s6.frontier = base1 + 21 * U.n + 11 * U.m + 4 := h6_mem.1.trans hfr
  have h6_lt_ch : ∀ a < chOffB, s6.mem a = s.mem a := fun a ha =>
    h6_mem.2.2 a (Or.inl (by omega)) (Or.inl ha) (Or.inl (by omega))
  have hup_pairs6 : PairsAt (upBackPairsOf T) upPairB s6.mem := fun q hq => by
    have hq' : q < bCnt := by rw [← hup_len]; exact hq
    rw [h6_lt_ch _ (by omega), h6_lt_ch _ (by omega)]
    have h1' : upPairB + q + q = base2 + 2 * U.n + q + q := by omega
    rw [h1']; exact hup_pairs q hq
  have hlay7 : BuildCSRLayout upPairB csrCntB upOffB upEdgeB U.n bCnt :=
    ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
     Or.inr (by omega), Or.inr (by omega), Or.inl (by omega)⟩
  set s7 := (Memory.spec 0).clientState s6
    (buildCSRFromPairs (((upPairB, csrCntB), (upOffB, upEdgeB)), (U.n, bCnt)))
  have h7_mem := buildCSRFromPairs_spec (upBackPairsOf T) (by rw [hup_len]; exact hlay7) hup_pairs6
  have h7_vh := validHistory_buildCSRFromPairs (w := wBit) (upBackPairsOf T) hwf6
    (by rw [hup_len]; exact hlay7) hup_pairs6
    (by rw [hup_len]; omega) (by omega) (by omega)
    (by rw [hup_len]; omega) (hfit.of_le (by omega)) (hfit.of_le (by rw [hup_len]; omega))
  have h7_mc := memoryCost_buildCSRFromPairs upPairB csrCntB upOffB upEdgeB U.n bCnt s6
  rw [hup_len] at h7_mem h7_vh
  have hwf7 : Memory.WellFormed wBit s7 := wellFormed_clientState hwf6 h7_vh
  have hfr7 : s7.frontier = base1 + 21 * U.n + 11 * U.m + 4 := h7_mem.1.trans hfr6
  have h7_lt_up : ∀ a < upOffB, s7.mem a = s6.mem a := fun a ha =>
    h7_mem.2.2 a (Or.inl (by omega)) (Or.inl ha) (Or.inl (by omega))
  have hin_pairs7 : PairsAt (inBackPairsOf T) inPairB s7.mem := fun q hq => by
    have hq' : q < bCnt := by rw [← hin_len]; exact hq
    rw [h7_lt_up _ (by omega), h7_lt_up _ (by omega),
      h6_lt_ch _ (by omega), h6_lt_ch _ (by omega)]
    have h1' : inPairB + q + q = base2 + 2 * U.n + 2 * U.m + q + q := by omega
    rw [h1']; exact hin_pairs q hq
  have hlay8 : BuildCSRLayout inPairB csrCntB inOffB inEdgeB U.n bCnt :=
    ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
     Or.inr (by omega), Or.inr (by omega), Or.inl (by omega)⟩
  set s8 := (Memory.spec 0).clientState s7
    (buildCSRFromPairs (((inPairB, csrCntB), (inOffB, inEdgeB)), (U.n, bCnt)))
  have h8_mem := buildCSRFromPairs_spec (inBackPairsOf T) (by rw [hin_len]; exact hlay8) hin_pairs7
  have h8_vh := validHistory_buildCSRFromPairs (w := wBit) (inBackPairsOf T) hwf7
    (by rw [hin_len]; exact hlay8) hin_pairs7
    (by rw [hin_len]; omega) (by omega) (by omega)
    (by rw [hin_len]; omega) (hfit.of_le (by omega)) (hfit.of_le (by rw [hin_len]; omega))
  have h8_mc := memoryCost_buildCSRFromPairs inPairB csrCntB inOffB inEdgeB U.n bCnt s7
  rw [hin_len] at h8_mem h8_vh
  have hfr8 : s8.frontier = base1 + 21 * U.n + 11 * U.m + 4 := h8_mem.1.trans hfr7
  have h8_lt_in : ∀ a < inOffB, s8.mem a = s7.mem a := fun a ha =>
    h8_mem.2.2 a (Or.inl (by omega)) (Or.inl ha) (Or.inl (by omega))
  have hcsr_ch8 : CSRAt (adjFromPairs U.n (childPairsOf T)) chOffB chEdgeB s8.mem :=
    csrAt_of_eqOn h6_mem.2.1 (le_of_eq (by rw [csrOffset_adjFromPairs_full, length_childPairsOf]))
      (fun a _ ha2 => by rw [h8_lt_in a (by omega), h7_lt_up a (by omega)])
      (fun a _ ha2 => by rw [h8_lt_in a (by omega), h7_lt_up a (by omega)])
  have hcsr_up8 : CSRAt (adjFromPairs U.n (upBackPairsOf T)) upOffB upEdgeB s8.mem :=
    csrAt_of_eqOn h7_mem.2.1 (le_of_eq (csrOffset_adjFromPairs_full (upBackPairsOf T)))
      (fun a _ ha2 => h8_lt_in a (by omega))
      (fun a _ ha2 => h8_lt_in a (by omega))
  exact ⟨⟨hlay6, hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
      hfit.of_le (by omega), ⟨childPairsOf T, length_childPairsOf T, hch_pairs⟩⟩,
    ⟨hlay7, hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
      hfit.of_le (by omega), ⟨upBackPairsOf T, hup_len, hup_pairs6⟩⟩,
    ⟨hlay8, hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
      hfit.of_le (by omega), ⟨inBackPairsOf T, hin_len, hin_pairs7⟩⟩,
    h6_vh, h7_vh, h8_vh,
    (Nat.add_le_add (Nat.add_le_add h6_mc h7_mc) h8_mc).trans (by omega),
    hfr8, hcsr_ch8, hcsr_up8, h8_mem.2.1,
    fun a ha => by rw [h8_lt_in a (by omega), h7_lt_up a (by omega), h6_lt_ch a (by omega)]⟩

private structure ThreeECCSolveLayout (n m bCnt base1 dfsBase base2 compOfB : ℕ) : Prop where
  b2_le_dsu : base2 ≤ base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m + n + n
  cho_le_dsu : base2 + n + n + m + m + m + m + n + 1 ≤
    base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m + n + n
  che_le_dsu : base2 + n + n + m + m + m + m + n + 1 + n ≤
    base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m + n + n
  upo_le_dsu : base2 + n + n + m + m + m + m + n + 1 + n + n + 1 ≤
    base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m + n + n
  upe_le_dsu : base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m ≤
    base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m + n + n
  ino_le_dsu : base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 ≤
    base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m + n + n
  ine_le_dsu : base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m ≤
    base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m + n + n
  fit9 : base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m + n + n + n + 1 ≤
    base1 + 21 * n + 13 * m + 10
  fr9 : base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m + n + n + n ≤
    base1 + 21 * n + 11 * m + 4
  a10_1 : dfsBase + n + n + n + n + n + n + n ≤
    base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m
  a10_2 : base1 + n ≤ base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m
  a10_3 : dfsBase + n + n + n ≤ base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m
  a10_4 : dfsBase + n + n + n + n ≤
    base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m
  a10_5 : base2 + n + n + m + m + m + m + n + 1 + n + n + 1 ≤
    base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m
  a10_6 : base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + bCnt ≤
    base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m
  a10_7 : base2 + n + n + m + m + m + m + n + 1 ≤
    base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m
  a10_8 : base2 + n + n + m + m + m + m + n + 1 + (n - 1) ≤
    base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m
  a10_9 : base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 ≤
    base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m
  a10_10 : base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + bCnt ≤
    base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m
  a10_11 : base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m + n ≤
    base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m + n
  a10_12 : base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m + n + n ≤
    base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m + n + n
  a10_13 : base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m + n + n + n ≤
    base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m + n + n + n
  fit10 : base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m + n + n + n +
    n + 2 * m + 4 ≤ base1 + 21 * n + 13 * m + 10
  fr10 : base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m + n + n + n + n ≤
    base1 + 21 * n + 11 * m + 4
  a11_1 : dfsBase + n + n + n + n + n + n + n ≤
    base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m + n + n ∨
    base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m + n + n + n ≤
    dfsBase + n + n + n + n + n + n
  a11_2 : dfsBase + n + n + n + n + n + n + n ≤ compOfB ∨
    compOfB + n ≤ dfsBase + n + n + n + n + n + n
  a11_3 : base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m + n + n + n ≤
    compOfB ∨
    compOfB + n ≤ base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m + n + n
  fit11 : max (max (dfsBase + n + n + n + n + n + n + n)
    (base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m + n + n + n))
    (compOfB + n) + 1 ≤ base1 + 21 * n + 13 * m + 10
  fr11_p : dfsBase + n + n + n + n + n + n + n ≤ base1 + 21 * n + 11 * m + 4
  fr11_d : base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m + n + n + n ≤
    base1 + 21 * n + 11 * m + 4
  fr11_c : compOfB + n ≤ base1 + 21 * n + 11 * m + 4
  pre_eq : ∀ i, dfsBase + n + n + n + n + n + n + i = dfsBase + 6 * n + i
  tin_eq : ∀ i, dfsBase + n + n + i = dfsBase + 2 * n + i
  tout_eq : ∀ i, dfsBase + n + n + n + i = dfsBase + 3 * n + i
  pre_le_b2 : dfsBase + n + n + n + n + n + n + n ≤ base2
  deg_le_b2 : base1 + n ≤ base2
  tin_le_b2 : dfsBase + n + n + n ≤ base2
  tout_le_b2 : dfsBase + n + n + n + n ≤ base2
  b1_le_low : base1 ≤ base2 + n + n + m + m + m + m + n + 1 + n + n + 1 + m + n + 1 + m
  b1_le_b2 : base1 ≤ base2
  mc_arith : n + (20 * n + 6 * m) + 4 * n ≤ 25 * n + 6 * m

private theorem threeECCSolve_layout {n m bCnt base1 dfsBase base2 compOfB : ℕ}
    (hcomp_lt : compOfB + n ≤ base1) (hdfs : dfsBase = base1 + 3 * n + 4 * m + 1)
    (hb2 : base2 = base1 + 10 * n + 5 * m + 1) (hbCnt_le : bCnt ≤ m) :
    ThreeECCSolveLayout n m bCnt base1 dfsBase base2 compOfB :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, le_rfl, le_rfl, le_rfl, by omega, by omega,
    Or.inl (by omega), Or.inr (by omega), Or.inr (by omega),
    by omega, by omega, by omega, by omega,
    fun _ => by omega, fun _ => by omega, fun _ => by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem threeECCSolve_internal (U : MultiGraph) (hn : 0 < U.n)
    (h2 : U.IsTwoEdgeConnected) {T : DFSTree U} (hroot : T.root = ⟨0, hn⟩)
    {order : List (Fin U.n)} (hord_len : order.length = U.n)
    (htin_ord : ∀ (i : ℕ) (hi : i < order.length), T.tin (order[i]'hi) = i)
    {wBit base1 dfsBase base2 compOfB bCnt : ℕ} {s s8 : Memory.State}
    (hcomp_lt : compOfB + U.n ≤ base1)
    (hdfs : dfsBase = base1 + 3 * U.n + 4 * U.m + 1)
    (hb2 : base2 = base1 + 10 * U.n + 5 * U.m + 1)
    (hfr8 : s8.frontier = base1 + 21 * U.n + 11 * U.m + 4)
    (hfit : Fits wBit (base1 + 21 * U.n + 13 * U.m + 10))
    (hbCnt_eq : bCnt = (backEdgesOf T).length)
    (hpre : FinAt order (dfsBase + 6 * U.n) s.mem)
    (hdeg : ∀ v : Fin U.n, s.mem (base1 + v.val) = U.cutDeg {v})
    (htin : ∀ v : Fin U.n, s.mem (dfsBase + 2 * U.n + v.val) = T.tin v)
    (htout : ∀ v : Fin U.n, s.mem (dfsBase + 3 * U.n + v.val) = T.tout v)
    (hcsr_ch8 : CSRAt (adjFromPairs U.n (childPairsOf T))
      (base2 + U.n + U.n + U.m + U.m + U.m + U.m)
      (base2 + U.n + U.n + U.m + U.m + U.m + U.m + U.n + 1) s8.mem)
    (hcsr_up8 : CSRAt (adjFromPairs U.n (upBackPairsOf T))
      (base2 + U.n + U.n + U.m + U.m + U.m + U.m + U.n + 1 + U.n)
      (base2 + U.n + U.n + U.m + U.m + U.m + U.m + U.n + 1 + U.n + U.n + 1) s8.mem)
    (hcsr_in8 : CSRAt (adjFromPairs U.n (inBackPairsOf T))
      (base2 + U.n + U.n + U.m + U.m + U.m + U.m + U.n + 1 + U.n + U.n + 1 + U.m)
      (base2 + U.n + U.n + U.m + U.m + U.m + U.m + U.n + 1 + U.n + U.n + 1 + U.m + U.n + 1)
      s8.mem)
    (hs8_lt_b2 : ∀ a < base2, s8.mem a = s.mem a) :
    let degB := base1
    let tinB := dfsBase + U.n + U.n; let toutB := tinB + U.n
    let preB := toutB + U.n + U.n + U.n
    let chOffB := teChOffB base2 U.n U.m; let chEdgeB := chOffB + U.n + 1
    let upOffB := teUpOffB base2 U.n U.m; let upEdgeB := upOffB + U.n + 1
    let inOffB := teInOffB base2 U.n U.m; let inEdgeB := inOffB + U.n + 1
    let lowptB := teLowptB base2 U.n U.m; let curDegB := lowptB + U.n
    let dsuParB := curDegB + U.n; let nextB := dsuParB + U.n
    let p9 := initIdProg (dsuParB, U.n)
    let s9 := (Memory.spec 0).clientState s8 p9
    let pLoop := tsinLoopProg
      ((((preB, degB), (tinB, toutB)), ((upOffB, upEdgeB), (chOffB, chEdgeB))),
        (((inOffB, inEdgeB), (lowptB, curDegB)), ((dsuParB, nextB), U.n)))
    let s10 := (Memory.spec 0).clientState s9 pLoop
    let pLab := labelThreeECCProg (((preB, dsuParB), compOfB), U.n)
    let numC := ((Memory.spec 0).clientResult s10 pLab).2
    let t := (Memory.spec 0).clientState s10 pLab
    iterationSafe initIdStep initIdSafe wBit dsuParB U.n 0 s8 ∧
    iterationSafe tsinVertexStep tsinVertexSafe wBit
      ((((preB, degB), (tinB, toutB)), ((upOffB, upEdgeB), (chOffB, chEdgeB))),
        (((inOffB, inEdgeB), (lowptB, curDegB)), ((dsuParB, nextB), U.n))) U.n 0 s9 ∧
    iterationSafe labelThreeECCStep labelThreeECCSafe wBit
      ((preB, dsuParB), compOfB) U.n (0, 0) s10 ∧
    (Memory.spec wBit).ValidHistory s8 ((Memory.spec wBit).clientHistory s8 p9) ∧
    (Memory.spec wBit).ValidHistory s9 ((Memory.spec wBit).clientHistory s9 pLoop) ∧
    (Memory.spec wBit).ValidHistory s10 ((Memory.spec wBit).clientHistory s10 pLab) ∧
    memoryCost p9 s8 + memoryCost pLoop s9 + memoryCost pLab s10 ≤ 25 * U.n + 6 * U.m ∧
    t.frontier = s8.frontier ∧
    0 < numC ∧ numC ≤ U.n ∧
    (∀ v : Fin U.n, t.mem (compOfB + v.val) < numC) ∧
    (∀ c < numC, ∃ v : Fin U.n, t.mem (compOfB + v.val) = c) ∧
    (∀ x y : Fin U.n, t.mem (compOfB + x.val) = t.mem (compOfB + y.val) ↔ U.ThreeEdgeConn x y) ∧
    (∀ a < base1, (a < compOfB ∨ compOfB + U.n ≤ a) → t.mem a = s.mem a) := by
  intro degB tinB toutB preB chOffB chEdgeB upOffB upEdgeB inOffB inEdgeB
    lowptB curDegB dsuParB nextB
  have hbCnt_le : bCnt ≤ U.m := hbCnt_eq ▸ length_backEdgesOf_le T
  have hup_len : (upBackPairsOf T).length = bCnt := by simp [upBackPairsOf_length, hbCnt_eq]
  have hin_len : (inBackPairsOf T).length = bCnt := by simp [inBackPairsOf_length, hbCnt_eq]
  have hl := threeECCSolve_layout hcomp_lt hdfs hb2 hbCnt_le
  -- Step 9: initIdProg
  let p9 := initIdProg (dsuParB, U.n)
  let s9 := (Memory.spec 0).clientState s8 p9
  have h9 := initId_spec (n := U.n) (w := wBit) (arrB := dsuParB)
    (hfit.of_le hl.fit9) (hfr8 ▸ hl.fr9) (s := s8)
  have hfr9 : s9.frontier = base1 + 21 * U.n + 11 * U.m + 4 := h9.2.2.2.1.trans hfr8
  have h9_lt_dsu : ∀ a < dsuParB, s9.mem a = s8.mem a := fun a ha => h9.2.2.2.2.2 a (Or.inl ha)
  have hs9_lt_b2 : ∀ a < base2, s9.mem a = s.mem a := fun a ha =>
    (h9_lt_dsu a (lt_of_lt_of_le ha hl.b2_le_dsu)).trans (hs8_lt_b2 a ha)
  have hcsr_ch9 : CSRAt (adjFromPairs U.n (childPairsOf T)) chOffB chEdgeB s9.mem :=
    csrAt_of_eqOn hcsr_ch8
      (by rw [csrOffset_adjFromPairs_full, length_childPairsOf]; exact Nat.sub_le _ _)
      (fun a _ ha2 => h9_lt_dsu a (lt_of_lt_of_le (Nat.lt_succ_of_le ha2) hl.cho_le_dsu))
      (fun a _ ha2 => h9_lt_dsu a (lt_of_lt_of_le ha2 hl.che_le_dsu))
  have hcsr_up9 : CSRAt (adjFromPairs U.n (upBackPairsOf T)) upOffB upEdgeB s9.mem :=
    csrAt_of_eqOn hcsr_up8
      (by rw [csrOffset_adjFromPairs_full, hup_len]; exact hbCnt_le)
      (fun a _ ha2 => h9_lt_dsu a (lt_of_lt_of_le (Nat.lt_succ_of_le ha2) hl.upo_le_dsu))
      (fun a _ ha2 => h9_lt_dsu a (lt_of_lt_of_le ha2 hl.upe_le_dsu))
  have hcsr_in9 : CSRAt (adjFromPairs U.n (inBackPairsOf T)) inOffB inEdgeB s9.mem :=
    csrAt_of_eqOn hcsr_in8
      (by rw [csrOffset_adjFromPairs_full, hin_len]; exact hbCnt_le)
      (fun a _ ha2 => h9_lt_dsu a (lt_of_lt_of_le (Nat.lt_succ_of_le ha2) hl.ino_le_dsu))
      (fun a _ ha2 => h9_lt_dsu a (lt_of_lt_of_le ha2 hl.ine_le_dsu))
  -- Step 10: tsinLoopProg
  let pLoop := tsinLoopProg
    ((((preB, degB), (tinB, toutB)), ((upOffB, upEdgeB), (chOffB, chEdgeB))),
      (((inOffB, inEdgeB), (lowptB, curDegB)), ((dsuParB, nextB), U.n)))
  let s10 := (Memory.spec 0).clientState s9 pLoop
  have h10 := tsinLoop_spec hn h2 hroot hord_len htin_ord
    (preB := preB) (degB := degB) (tinB := tinB) (toutB := toutB)
    (upOffB := upOffB) (upEdgeB := upEdgeB) (chOffB := chOffB) (chEdgeB := chEdgeB)
    (inOffB := inOffB) (inEdgeB := inEdgeB) (lowptB := lowptB) (curDegB := curDegB)
    (dsuParB := dsuParB) (nextB := nextB)
    hl.a10_1 hl.a10_2 hl.a10_3 hl.a10_4 hl.a10_5 (by rw [hup_len]; exact hl.a10_6)
    hl.a10_7 hl.a10_8 hl.a10_9 (by rw [hin_len]; exact hl.a10_10)
    hl.a10_11 hl.a10_12 hl.a10_13 (hfit.of_le hl.fit10) (hfr9 ▸ hl.fr10)
    (fun i hi => by
      have hi' : i < U.n := hord_len ▸ hi
      rw [hs9_lt_b2 _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi' preB) hl.pre_le_b2), hl.pre_eq]
      exact hpre i hi)
    (fun v =>
      (hs9_lt_b2 _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left v.isLt degB) hl.deg_le_b2)).trans
        (hdeg v))
    (fun v => by
      rw [hs9_lt_b2 _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left v.isLt tinB) hl.tin_le_b2),
        hl.tin_eq]
      exact htin v)
    (fun v => by
      rw [hs9_lt_b2 _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left v.isLt toutB) hl.tout_le_b2),
        hl.tout_eq]
      exact htout v)
    hcsr_up9 hcsr_ch9 hcsr_in9 (fun v => h9.2.2.2.2.1 v.val v.isLt)
  have hfr10 : s10.frontier = base1 + 21 * U.n + 11 * U.m + 4 := h10.2.2.2.1.trans hfr9
  -- Step 11: labelThreeECCProg
  let L := tsinListsOfTree T hroot order hord_len htin_ord
  have h11 := labelThreeECC_spec hn T hord_len htin_ord
    (fun x => (tsinRun_dsuParent_props h2 L x).1)
    (w := wBit) (preB := preB) (dsuParB := dsuParB) (compOfB := compOfB)
    hl.a11_1 hl.a11_2 hl.a11_3 (hfit.of_le hl.fit11)
    (hfr10 ▸ hl.fr11_p) (hfr10 ▸ hl.fr11_d) (hfr10 ▸ hl.fr11_c)
    (fun i hi => by
      have hi' : i < U.n := hord_len ▸ hi
      rw [h10.2.2.2.2.2 _ (Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi' preB) hl.a10_1)),
        hs9_lt_b2 _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi' preB) hl.pre_le_b2), hl.pre_eq]
      exact hpre i hi)
    h10.2.2.2.2.1
  exact ⟨h9.1, h10.1, h11.1, h9.2.1, h10.2.1, h11.2.1,
    (Nat.add_le_add (Nat.add_le_add h9.2.2.1 h10.2.2.1) h11.2.2.1).trans hl.mc_arith,
    by rw [h11.2.2.2.1, hfr10, hfr8],
    h11.2.2.2.2.1, h11.2.2.2.2.2.1, h11.2.2.2.2.2.2.1, h11.2.2.2.2.2.2.2.1,
    fun x y => by rw [h11.2.2.2.2.2.2.2.2.1 x y]; exact tsinRoot_eq_iff_threeEdgeConn h2 L x y,
    fun a ha hnotc => by
      rw [h11.2.2.2.2.2.2.2.2.2 a hnotc,
        h10.2.2.2.2.2 a (Or.inl (lt_of_lt_of_le ha hl.b1_le_low)),
        hs9_lt_b2 a (lt_of_lt_of_le ha hl.b1_le_b2)]⟩

private theorem threeECCRun_internal (U : MultiGraph) (hn : 0 < U.n) (hm : 0 < U.m)
    (h2 : U.IsTwoEdgeConnected) {T : DFSTree U} (hroot : T.root = ⟨0, hn⟩)
    {order : List (Fin U.n)} (hord_len : order.length = U.n)
    (htin_ord : ∀ (i : ℕ) (hi : i < order.length), T.tin (order[i]'hi) = i)
    {wBit base1 dfsBase base2 compOfB bCnt : ℕ} {s : Memory.State}
    (hcomp_lt : compOfB + U.n ≤ base1)
    (hdfs : dfsBase = base1 + 3 * U.n + 4 * U.m + 1)
    (hb2 : base2 = base1 + 10 * U.n + 5 * U.m + 1)
    (hfr : s.frontier = base1 + 21 * U.n + 11 * U.m + 4)
    (hwf : Memory.WellFormed wBit s)
    (hfit : Fits wBit (base1 + 21 * U.n + 13 * U.m + 10))
    (hbCnt_eq : bCnt = (backEdgesOf T).length)
    (hpre : FinAt order (dfsBase + 6 * U.n) s.mem)
    (hdeg : ∀ v : Fin U.n, s.mem (base1 + v.val) = U.cutDeg {v})
    (htin : ∀ v : Fin U.n, s.mem (dfsBase + 2 * U.n + v.val) = T.tin v)
    (htout : ∀ v : Fin U.n, s.mem (dfsBase + 3 * U.n + v.val) = T.tout v)
    (hch_pairs : PairsAt (childPairsOf T) base2 s.mem)
    (hup_pairs : PairsAt (upBackPairsOf T) (base2 + 2 * U.n) s.mem)
    (hin_pairs : PairsAt (inBackPairsOf T) (base2 + 2 * U.n + 2 * U.m) s.mem) :
    let degB := base1
    let tinB := dfsBase + U.n + U.n
    let toutB := tinB + U.n
    let preB := toutB + U.n + U.n + U.n
    let chPairB := base2
    let upPairB := chPairB + U.n + U.n
    let inPairB := upPairB + U.m + U.m
    let chOffB := inPairB + U.m + U.m
    let chEdgeB := chOffB + U.n + 1
    let upOffB := chEdgeB + U.n
    let upEdgeB := upOffB + U.n + 1
    let inOffB := upEdgeB + U.m
    let inEdgeB := inOffB + U.n + 1
    let lowptB := inEdgeB + U.m
    let curDegB := lowptB + U.n
    let dsuParB := curDegB + U.n
    let nextB := dsuParB + U.n
    let csrCntB := nextB + U.n
    let s6 := (Memory.spec 0).clientState s
      (buildCSRFromPairs (((chPairB, csrCntB), (chOffB, chEdgeB)), (U.n, U.n - 1)))
    let s7 := (Memory.spec 0).clientState s6
      (buildCSRFromPairs (((upPairB, csrCntB), (upOffB, upEdgeB)), (U.n, bCnt)))
    let s8 := (Memory.spec 0).clientState s7
      (buildCSRFromPairs (((inPairB, csrCntB), (inOffB, inEdgeB)), (U.n, bCnt)))
    let s9 := (Memory.spec 0).clientState s8 (initIdProg (dsuParB, U.n))
    let pLoop := tsinLoopProg
      ((((preB, degB), (tinB, toutB)), ((upOffB, upEdgeB), (chOffB, chEdgeB))),
        (((inOffB, inEdgeB), (lowptB, curDegB)), ((dsuParB, nextB), U.n)))
    let s10 := (Memory.spec 0).clientState s9 pLoop
    let prog := threeECCRunProg (((base1, dfsBase), (base2, compOfB)), ((U.n, U.m), bCnt))
    let numC := (Memory.spec 0).clientResult s prog
    let t := (Memory.spec 0).clientState s prog
    (BuildCSRLayout chPairB csrCntB chOffB chEdgeB U.n (U.n - 1) ∧
      Fits wBit (chPairB + 2 * (U.n - 1) + 1) ∧ Fits wBit (csrCntB + U.n) ∧
      Fits wBit (chOffB + U.n + 1) ∧ Fits wBit (chEdgeB + (U.n - 1)) ∧
      ∃ edges : List (Fin U.n × Fin U.n), edges.length = U.n - 1 ∧
        PairsAt edges chPairB s.mem) ∧
    (BuildCSRLayout upPairB csrCntB upOffB upEdgeB U.n bCnt ∧
      Fits wBit (upPairB + 2 * bCnt + 1) ∧ Fits wBit (csrCntB + U.n) ∧
      Fits wBit (upOffB + U.n + 1) ∧ Fits wBit (upEdgeB + bCnt) ∧
      ∃ edges : List (Fin U.n × Fin U.n), edges.length = bCnt ∧
        PairsAt edges upPairB s6.mem) ∧
    (BuildCSRLayout inPairB csrCntB inOffB inEdgeB U.n bCnt ∧
      Fits wBit (inPairB + 2 * bCnt + 1) ∧ Fits wBit (csrCntB + U.n) ∧
      Fits wBit (inOffB + U.n + 1) ∧ Fits wBit (inEdgeB + bCnt) ∧
      ∃ edges : List (Fin U.n × Fin U.n), edges.length = bCnt ∧
        PairsAt edges inPairB s7.mem) ∧
    iterationSafe initIdStep initIdSafe wBit dsuParB U.n 0 s8 ∧
    iterationSafe tsinVertexStep tsinVertexSafe wBit
      ((((preB, degB), (tinB, toutB)), ((upOffB, upEdgeB), (chOffB, chEdgeB))),
        (((inOffB, inEdgeB), (lowptB, curDegB)), ((dsuParB, nextB), U.n))) U.n 0 s9 ∧
    iterationSafe labelThreeECCStep labelThreeECCSafe wBit
      ((preB, dsuParB), compOfB) U.n (0, 0) s10 ∧
    (Memory.spec wBit).ValidHistory s ((Memory.spec wBit).clientHistory s prog) ∧
    memoryCost prog s ≤ 48 * U.n + 22 * U.m + 3 ∧
    t.frontier = s.frontier ∧
    0 < numC ∧ numC ≤ U.n ∧
    (∀ v : Fin U.n, t.mem (compOfB + v.val) < numC) ∧
    (∀ c < numC, ∃ v : Fin U.n, t.mem (compOfB + v.val) = c) ∧
    (∀ x y : Fin U.n, t.mem (compOfB + x.val) = t.mem (compOfB + y.val) ↔ U.ThreeEdgeConn x y) ∧
    (∀ a < base1, (a < compOfB ∨ compOfB + U.n ≤ a) → t.mem a = s.mem a) := by
  intro degB tinB toutB preB chPairB upPairB inPairB chOffB chEdgeB upOffB upEdgeB inOffB inEdgeB
    lowptB curDegB dsuParB nextB csrCntB
  have hcsrs := threeECCCSRs_internal U hn hm hb2 hfr hwf hfit hbCnt_eq
    hch_pairs hup_pairs hin_pairs
  obtain ⟨hlay6_all, hlay7_all, hlay8_all, h6_vh, h7_vh, h8_vh, hcsrs_mc, hfr8,
    hcsr_ch8, hcsr_up8, hcsr_in8, hs8_lt_b2⟩ := hcsrs
  let p6 := buildCSRFromPairs (((chPairB, csrCntB), (chOffB, chEdgeB)), (U.n, U.n - 1))
  let s6 := (Memory.spec 0).clientState s p6
  let p7 := buildCSRFromPairs (((upPairB, csrCntB), (upOffB, upEdgeB)), (U.n, bCnt))
  let s7 := (Memory.spec 0).clientState s6 p7
  let p8 := buildCSRFromPairs (((inPairB, csrCntB), (inOffB, inEdgeB)), (U.n, bCnt))
  let s8 := (Memory.spec 0).clientState s7 p8
  have hsolve := threeECCSolve_internal U hn h2 hroot hord_len htin_ord
    hcomp_lt hdfs hb2 hfr8 hfit hbCnt_eq hpre hdeg htin htout
    hcsr_ch8 hcsr_up8 hcsr_in8 hs8_lt_b2
  obtain ⟨h9_safe, h10_safe, h11_safe, h9_vh, h10_vh, h11_vh, hsolve_mc, hfr_end,
    hnum_pos, hnum_le, hlt, hsurj, hiff, hout⟩ := hsolve
  let p9 := initIdProg (dsuParB, U.n)
  let s9 := (Memory.spec 0).clientState s8 p9
  let pLoop := tsinLoopProg
    ((((preB, degB), (tinB, toutB)), ((upOffB, upEdgeB), (chOffB, chEdgeB))),
      (((inOffB, inEdgeB), (lowptB, curDegB)), ((dsuParB, nextB), U.n)))
  let s10 := (Memory.spec 0).clientState s9 pLoop
  let pLab := labelThreeECCProg (((preB, dsuParB), compOfB), U.n)
  have hres_all : (Memory.spec 0).clientResult s
      (threeECCRunProg (((base1, dfsBase), (base2, compOfB)), ((U.n, U.m), bCnt))) =
      ((Memory.spec 0).clientResult s10 pLab).2 := by
    unfold threeECCRunProg
    rw [clientResult_bind]; change (Memory.spec 0).clientResult s6 _ = _
    rw [clientResult_bind]; change (Memory.spec 0).clientResult s7 _ = _
    rw [clientResult_bind]; change (Memory.spec 0).clientResult s8 _ = _
    rw [clientResult_bind]; change (Memory.spec 0).clientResult s9 _ = _
    rw [clientResult_bind]; change (Memory.spec 0).clientResult s10 _ = _
    rw [clientResult_bind, clientResult_pure]
  have hst_all : (Memory.spec 0).clientState s
      (threeECCRunProg (((base1, dfsBase), (base2, compOfB)), ((U.n, U.m), bCnt))) =
      (Memory.spec 0).clientState s10 pLab := by
    unfold threeECCRunProg
    rw [clientState_bind]; change (Memory.spec 0).clientState s6 _ = _
    rw [clientState_bind]; change (Memory.spec 0).clientState s7 _ = _
    rw [clientState_bind]; change (Memory.spec 0).clientState s8 _ = _
    rw [clientState_bind]; change (Memory.spec 0).clientState s9 _ = _
    rw [clientState_bind]; change (Memory.spec 0).clientState s10 _ = _
    rw [clientState_bind, clientState_pure]
  refine ⟨hlay6_all, hlay7_all, hlay8_all, h9_safe, h10_safe, h11_safe, ?_, ?_,
    by rw [hst_all, hfr_end, hfr8, hfr],
    by rw [hres_all]; exact hnum_pos,
    by rw [hres_all]; exact hnum_le,
    fun v => by rw [hst_all, hres_all]; exact hlt v,
    fun c hc => by rw [hres_all] at hc; rw [hst_all]; exact hsurj c hc,
    fun x y => by rw [hst_all]; exact hiff x y,
    fun a ha hnotc => by rw [hst_all]; exact hout a ha hnotc⟩
  · unfold threeECCRunProg
    exact validHistory_bind_step h6_vh (validHistory_bind_step h7_vh
      (validHistory_bind_step h8_vh (validHistory_bind_step h9_vh
        (validHistory_bind_step h10_vh (validHistory_bind_step h11_vh (validHistory_pure _ _ _))))))
  · unfold threeECCRunProg
    rw [memoryCost_bind']; change memoryCost p6 s + memoryCost _ s6 ≤ _
    rw [memoryCost_bind']; change memoryCost p6 s + (memoryCost p7 s6 + memoryCost _ s7) ≤ _
    rw [memoryCost_bind']
    change memoryCost p6 s + (memoryCost p7 s6 + (memoryCost p8 s7 + memoryCost _ s8)) ≤ _
    rw [memoryCost_bind']
    change memoryCost p6 s + (memoryCost p7 s6 + (memoryCost p8 s7 +
      (memoryCost p9 s8 + memoryCost _ s9))) ≤ _
    rw [memoryCost_bind']
    change memoryCost p6 s + (memoryCost p7 s6 + (memoryCost p8 s7 +
      (memoryCost p9 s8 + (memoryCost pLoop s9 + memoryCost _ s10)))) ≤ _
    rw [memoryCost_bind', memoryCost_pure]
    exact (by
      have htot := Nat.add_le_add hcsrs_mc hsolve_mc
      have hre : memoryCost p6 s + (memoryCost p7 s6 + (memoryCost p8 s7 +
          (memoryCost p9 s8 + (memoryCost pLoop s9 + (memoryCost pLab s10 + 0))))) =
          (memoryCost p6 s + memoryCost p7 s6 + memoryCost p8 s7) +
          (memoryCost p9 s8 + memoryCost pLoop s9 + memoryCost pLab s10) := by
        simp only [Nat.add_zero, Nat.add_assoc]
      rw [hre]; exact htot.trans (by omega))

private theorem threeECCRunProg_realizes :
    Realizes .exact threeECCRunProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := ℕ)) threeECCRunSafe (fun _ _ => 0) := by
  unfold threeECCRunProg
  realize [buildCSRFromPairs_realizes, initIdProg_realizes, tsinLoopProg_realizes,
    labelThreeECCProg_realizes]
  all_goals (
    rcases d with ⟨⟨⟨base1, dfsBase⟩, ⟨base2, compOfB⟩⟩, ⟨⟨n, m⟩, bCnt⟩⟩
    dsimp only [threeECCRunSafe] at h ⊢
    obtain ⟨hn, hm, hcomp, hdfs, hb2, hfr, hwf, hfit, U, hnU, T, order, rfl, rfl, h2,
      hroot, hord, htin_o, hbCnt, hpre, hdeg, htin, htout, hch, hup, hin⟩ := h
    have hi := threeECCRun_internal U hn hm h2 hroot hord htin_o hcomp hdfs hb2 hfr hwf hfit
      hbCnt hpre hdeg htin htout hch hup hin
    have hbCnt_le : bCnt ≤ U.m := hbCnt ▸ length_backEdgesOf_le T
    first
    | exact hn
    | exact hfit.of_le (by omega)
    | exact hi.1.1
    | exact hi.1.2.2.2.2.2
    | exact hi.2.1.1
    | exact hi.2.1.2.2.2.2.2
    | exact hi.2.2.1.1
    | exact hi.2.2.1.2.2.2.2.2
    | exact hi.2.2.2.1
    | exact hi.2.2.2.2.1
    | exact hi.2.2.2.2.2.1)

/-! ### Top-level `threeECCProg` -/

/-- Complete `O(n + m)` Word-RAM 3-edge-connected components algorithm on any 2-edge-connected
undirected multigraph `U` stored as `UndirPairsAt U pairB s.mem`. Writes canonical component IDs
`compOfB[v] ∈ [0, numComps)` and returns `numComps`. -/
def threeECCProg : (ℕ × ℕ) × (ℕ × ℕ) → Memory.Prog ℕ
  | ((pairB, compOfB), (n, m)) => do
    let ((base1, dfsBase), (base2, bCnt)) ← threeECCPrepProg (pairB, (n, m))
    threeECCRunProg (((base1, dfsBase), (base2, compOfB)), ((n, m), bCnt))

/-- Realization precondition for `threeECCProg`. -/
@[expose] def threeECCSafe (wBit : ℕ) (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let ((pairB, compOfB), (n, m)) := d
  0 < n ∧ 0 < m ∧
  pairB + 2 * m ≤ s.frontier ∧ compOfB + n ≤ s.frontier ∧
  Memory.WellFormed wBit s ∧
  Fits wBit (s.frontier + 21 * n + 13 * m + 10) ∧
  ∃ U : MultiGraph, U.n = n ∧ U.m = m ∧ U.IsTwoEdgeConnected ∧ UndirPairsAt U pairB s.mem

/-- Zero-work `Basis.exact` realization certificate for `threeECCProg`. -/
theorem threeECCProg_realizes :
    Realizes .exact threeECCProg (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ)) threeECCSafe (fun _ _ => 0) := by
  unfold threeECCProg
  realize [threeECCPrepProg_realizes, threeECCRunProg_realizes]
  · rcases d with ⟨⟨pairB, compOfB⟩, ⟨n, m⟩⟩
    dsimp only [threeECCSafe, threeECCPrepSafe] at h ⊢
    obtain ⟨hn, hm, hfrp, _, hwf, hfit, U, rfl, rfl, h2, hpairs⟩ := h
    exact ⟨hn, hm, hfrp, hwf, hfit, U, rfl, rfl, h2, hpairs⟩
  · rcases d with ⟨⟨pairB, compOfB⟩, ⟨n, m⟩⟩
    dsimp only [threeECCSafe, threeECCRunSafe] at h ⊢
    obtain ⟨hn, hm, hfrp, hfrc, hwf, hfit, U, rfl, rfl, h2, hpairs⟩ := h
    have hp := threeECCPrep_internal U hn hm h2 hfrp hwf hfit hpairs
    obtain ⟨T, order, hroot, hord, htin_o, hbCnt, hpre, hdeg, htin, htout, hch, hup, hin⟩ :=
      hp.2.2.2.2.2.2.2.2.2.2.1
    have hwf5 : Memory.WellFormed w
        ((Memory.spec 0).clientState s (threeECCPrepProg (pairB, (U.n, U.m)))) :=
      wellFormed_clientState hwf hp.2.2.2.2.2.1
    have hres1 := hp.2.2.2.2.2.2.2.1
    have hb1 : ((Memory.spec 0).clientResult s (threeECCPrepProg (pairB, (U.n, U.m)))).1.1 =
        s.frontier := congrArg Prod.fst hres1
    have hdfs : ((Memory.spec 0).clientResult s (threeECCPrepProg (pairB, (U.n, U.m)))).1.2 =
        s.frontier + 3 * U.n + 4 * U.m + 1 := congrArg Prod.snd hres1
    have hb2 := hp.2.2.2.2.2.2.2.2.1
    have hfr5 := hp.2.2.2.2.2.2.2.2.2.1
    refine ⟨hn, hm, by rw [hb1]; exact hfrc, by rw [hb1, hdfs], by rw [hb1, hb2],
      by rw [hb1, hfr5], hwf5, by rw [hb1]; exact hfit,
      U, hn, T, order, rfl, rfl, h2, hroot, hord, htin_o, hbCnt, hpre,
      by rw [hb1]; exact hdeg, htin, htout, hch, hup, hin⟩

/-- Full specification of `threeECCProg` on any 2-edge-connected `MultiGraph U` (`0 < U.n`,
`0 < U.m`): runs in `O(n + m)` time (`≤ 75 * n + 78 * m + 14`), allocates `21 * n + 11 * m + 4`
words, preserves `< s.frontier` outside `compOfB[0..n-1]`, and writes canonical 3-ECC labels
`compOfB[v] < numComps` satisfying `compOfB[x] = compOfB[y] ↔ U.ThreeEdgeConn x y`. -/
theorem threeECCProg_spec (U : MultiGraph) (hn : 0 < U.n) (hm : 0 < U.m)
    (h2 : U.IsTwoEdgeConnected) {wBit pairB compOfB : ℕ}
    {s : Memory.State} (hfr_p : pairB + 2 * U.m ≤ s.frontier)
    (hfr_c : compOfB + U.n ≤ s.frontier) (hwf : Memory.WellFormed wBit s)
    (hfit : Fits wBit (s.frontier + 21 * U.n + 13 * U.m + 10))
    (hpairs : UndirPairsAt U pairB s.mem) :
    let prog := threeECCProg ((pairB, compOfB), (U.n, U.m))
    let numC := (Memory.spec 0).clientResult s prog
    let t := (Memory.spec 0).clientState s prog
    threeECCSafe wBit ((pairB, compOfB), (U.n, U.m)) s ∧
    (Memory.spec wBit).ValidHistory s ((Memory.spec wBit).clientHistory s prog) ∧
    memoryCost prog s ≤ 75 * U.n + 78 * U.m + 14 ∧
    t.frontier = s.frontier + threeECCSpace U.n U.m ∧
    0 < numC ∧ numC ≤ U.n ∧
    (∀ v : Fin U.n, t.mem (compOfB + v.val) < numC) ∧
    (∀ c < numC, ∃ v : Fin U.n, t.mem (compOfB + v.val) = c) ∧
    (∀ x y : Fin U.n, t.mem (compOfB + x.val) = t.mem (compOfB + y.val) ↔ U.ThreeEdgeConn x y) ∧
    (∀ a < s.frontier, (a < compOfB ∨ compOfB + U.n ≤ a) → t.mem a = s.mem a) := by
  have hp := threeECCPrep_internal U hn hm h2 hfr_p hwf hfit hpairs
  set p1 := threeECCPrepProg (pairB, (U.n, U.m))
  set r1 := (Memory.spec 0).clientResult s p1
  set s5 := (Memory.spec 0).clientState s p1
  obtain ⟨T, order, hroot, hord, htin_o, hbCnt, hpre, hdeg, htin, htout, hch, hup, hin⟩ :=
    hp.2.2.2.2.2.2.2.2.2.2.1
  have hwf5 : Memory.WellFormed wBit s5 := wellFormed_clientState hwf hp.2.2.2.2.2.1
  have hres1 := hp.2.2.2.2.2.2.2.1
  have hb1 : r1.1.1 = s.frontier := congrArg Prod.fst hres1
  have hdfs : r1.1.2 = s.frontier + 3 * U.n + 4 * U.m + 1 := congrArg Prod.snd hres1
  have hb2 : r1.2.1 = s.frontier + 10 * U.n + 5 * U.m + 1 := hp.2.2.2.2.2.2.2.2.1
  have hfr5 : s5.frontier = s.frontier + 21 * U.n + 11 * U.m + 4 := hp.2.2.2.2.2.2.2.2.2.1
  have hr := threeECCRun_internal U hn hm h2 hroot hord htin_o
    (wBit := wBit) (base1 := r1.1.1) (dfsBase := r1.1.2) (base2 := r1.2.1)
    (compOfB := compOfB) (bCnt := r1.2.2) (s := s5)
    (by rw [hb1]; exact hfr_c) (by rw [hb1, hdfs]) (by rw [hb1, hb2])
    (by rw [hb1, hfr5]) hwf5 (by rw [hb1]; exact hfit) hbCnt hpre
    (by rw [hb1]; exact hdeg) htin htout hch hup hin
  set p2 := threeECCRunProg (((r1.1.1, r1.1.2), (r1.2.1, compOfB)), ((U.n, U.m), r1.2.2))
  have hres_all : (Memory.spec 0).clientResult s (threeECCProg ((pairB, compOfB), (U.n, U.m))) =
      (Memory.spec 0).clientResult s5 p2 := by
    unfold threeECCProg; rw [clientResult_bind]
  have hst_all : (Memory.spec 0).clientState s (threeECCProg ((pairB, compOfB), (U.n, U.m))) =
      (Memory.spec 0).clientState s5 p2 := by
    unfold threeECCProg; rw [clientState_bind]
  refine ⟨⟨hn, hm, hfr_p, hfr_c, hwf, hfit, U, rfl, rfl, h2, hpairs⟩, ?_, ?_,
    by rw [hst_all, hr.2.2.2.2.2.2.2.2.1, hfr5]; dsimp only [threeECCSpace]; omega,
    by rw [hres_all]; exact hr.2.2.2.2.2.2.2.2.2.1,
    by rw [hres_all]; exact hr.2.2.2.2.2.2.2.2.2.2.1,
    fun v => by rw [hst_all, hres_all]; exact hr.2.2.2.2.2.2.2.2.2.2.2.1 v,
    fun c hc => by
      rw [hres_all] at hc; rw [hst_all]; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.1 c hc,
    fun x y => by rw [hst_all]; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x y,
    fun a ha hnotc => by
      rw [hst_all, hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a (by rw [hb1]; exact ha) hnotc]
      exact hp.2.2.2.2.2.2.2.2.2.2.2 a ha⟩
  · unfold threeECCProg
    exact validHistory_bind_step hp.2.2.2.2.2.1 hr.2.2.2.2.2.2.1
  · unfold threeECCProg
    rw [memoryCost_bind']
    change memoryCost p1 s + memoryCost p2 s5 ≤ _
    have mc1 : memoryCost p1 s ≤ 26 * U.n + 56 * U.m + 10 := hp.2.2.2.2.2.2.1
    have mc2 : memoryCost p2 s5 ≤ 48 * U.n + 22 * U.m + 3 := hr.2.2.2.2.2.2.2.1
    omega

end Papers.arxiv_2605_13074
