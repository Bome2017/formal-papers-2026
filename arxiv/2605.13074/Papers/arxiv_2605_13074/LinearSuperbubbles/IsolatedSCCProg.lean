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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.IsolatedSCCSolvePhase
public import Papers.arxiv_2605_13074.LinearSuperbubbles.ThreeECCProg
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Engine 3: Linear-Time Isolated-SCC Non-Interior Witness Word-RAM Program

Composes `feedbackArcProg`, `findAnyOneProg`, `emitSplitBlackProg`, `emitSplitGreyProg`,
`threeECCProg`, `isolatedQuotDFSProg`, `isolatedBuildBucketsProg`, and `isolatedSolveCactusProg`
into `isolatedSCCWitnessProg`, computing a certified non-interior weak-superbubble witness
`rLoc < |C|` for any strongly connected component `C` of size `|C| ≥ 2` in `O(|C| + |E(C)|)`
Word-RAM time (`lem:linear-superbubbles`, `main.tex:704-707`).

## Main definitions

* `Papers.«arxiv-2605.13074».isolatedSCCPhase35Prog`: composed Phases 3–5 (quotient DFS, cactus
  cycle labeling + 3-ECC CSR bucketing, and local feedback / sink-cycle witness solver).
* `Papers.«arxiv-2605.13074».isolatedSCCWitnessProg`: top-level isolated-SCC witness finder.

## Main results

* `Papers.«arxiv-2605.13074».isolatedSCCWitnessProg_realizes`: zero-work `Basis.exact`
  realization certificate.
* `Papers.«arxiv-2605.13074».isolatedSCCWitnessProg_spec`: full witness soundness
  (`IsNotInteriorWitness`), `ValidHistory`, `O(|C| + |E(C)|)` cost, bump-frontier bound, and
  memory framing.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Composed Phases 3–5 (`isolatedSCCPhase35Prog`) -/

/-- Composed Phases 3–5 for nontrivial 3-ECC quotient (`numC ≥ 2`): runs `isolatedQuotDFSProg`,
`isolatedBuildBucketsProg`, and `isolatedSolveCactusProg`. -/
def isolatedSCCPhase35Prog : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) → Memory.Prog ℕ
  | ((hPairB, compOfB), ((hN, hM), numC)) => do
    let ((qPairB, edgeMapB), (dfsBase, qM)) ←
      isolatedQuotDFSProg ((hPairB, compOfB), (hM, numC))
    let base2 ← isolatedBuildBucketsProg
      (((hPairB, compOfB), (qPairB, dfsBase)), ((hN, hM), (numC, (qM, 0))))
    isolatedSolveCactusProg
      (((((hPairB, qPairB), (edgeMapB, dfsBase)), base2), ((hN, hM), (numC, qM))))

/-- Realization precondition for `isolatedSCCPhase35Prog`. -/
@[expose] def isolatedSCCPhase35Safe (w : ℕ)
    (d : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) (s : Memory.State) : Prop :=
  let ((hPairB, compOfB), ((hN, hM), numC)) := d
  ∃ (G : Graph) (C : List (Fin G.n)) (M : MultiDigraph)
    (hMn : M.n = C.length) (comp : Fin (splitDigraph M).n → Fin numC),
    C.Nodup ∧ (∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v) ∧
    (∀ a b : Fin M.n, M.EdgeAll a b ↔
      (toDigraph G).Adj (C[a.val]'(hMn ▸ a.isLt)) (C[b.val]'(hMn ▸ b.isLt))) ∧
    (splitDigraph M).IsStronglyConnected ∧
    (splitDigraph M).n = hN ∧ (splitDigraph M).m = hM ∧
    2 ≤ numC ∧ numC ≤ hN ∧ numC ≤ hM ∧
    (∀ x y, comp x = comp y ↔ (splitGraph M).ThreeEdgeConn x y) ∧
    Function.Surjective comp ∧
    hPairB + 2 * hM ≤ s.frontier ∧ compOfB + hN ≤ s.frontier ∧
    Memory.WellFormed w s ∧
    Fits w (s.frontier + 18 * hN + 42 * hM + 12 * numC + 16) ∧
    MultiPairsAt (splitDigraph M) hPairB s.mem ∧
    (∀ x : Fin (splitDigraph M).n, s.mem (compOfB + x.val) = (comp x).val)

private theorem isolatedSCCPhase35_internal {G : Graph} {C : List (Fin G.n)}
    (hC_nd : C.Nodup) (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    {M : MultiDigraph} (hMn : M.n = C.length)
    (hM_adj : ∀ a b : Fin M.n,
      M.EdgeAll a b ↔ (toDigraph G).Adj (C[a.val]'(hMn ▸ a.isLt)) (C[b.val]'(hMn ▸ b.isLt)))
    (hscH : (splitDigraph M).IsStronglyConnected)
    {numC : ℕ} (comp : Fin (splitDigraph M).n → Fin numC)
    (h2num : 2 ≤ numC) (hle_n : numC ≤ (splitDigraph M).n) (hle_m : numC ≤ (splitDigraph M).m)
    (heq : ∀ x y, comp x = comp y ↔ (splitGraph M).ThreeEdgeConn x y)
    (hsurj : Function.Surjective comp)
    {w hPairB compOfB : ℕ} {s : Memory.State}
    (hfr_p : hPairB + 2 * (splitDigraph M).m ≤ s.frontier)
    (hfr_c : compOfB + (splitDigraph M).n ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hfit : Fits w (s.frontier + 18 * (splitDigraph M).n + 42 * (splitDigraph M).m +
      12 * numC + 16))
    (hhp : MultiPairsAt (splitDigraph M) hPairB s.mem)
    (hcomp : ∀ x : Fin (splitDigraph M).n, s.mem (compOfB + x.val) = (comp x).val) :
    let hN := (splitDigraph M).n; let hM := (splitDigraph M).m
    let p1 := isolatedQuotDFSProg ((hPairB, compOfB), (hM, numC))
    let r1 := (Memory.spec 0).clientResult s p1
    let s1 := (Memory.spec 0).clientState s p1
    let p2 := isolatedBuildBucketsProg
      (((hPairB, compOfB), (r1.1.1, r1.2.1)), ((hN, hM), (numC, (r1.2.2, 0))))
    let base2 := (Memory.spec 0).clientResult s1 p2
    let s2 := (Memory.spec 0).clientState s1 p2
    let prog := isolatedSCCPhase35Prog ((hPairB, compOfB), ((hN, hM), numC))
    let res := (Memory.spec 0).clientResult s prog
    let t := (Memory.spec 0).clientState s prog
    isolatedQuotDFSSafe w ((hPairB, compOfB), (hM, numC)) s ∧
    isolatedBuildBucketsSafe w
      (((hPairB, compOfB), (r1.1.1, r1.2.1)), ((hN, hM), (numC, (r1.2.2, 0)))) s1 ∧
    isolatedSolveCactusSafe w
      (((((hPairB, r1.1.1), (r1.1.2, r1.2.1)), base2), ((hN, hM), (numC, r1.2.2)))) s2 ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 59 * hN + 200 * hM + 39 * numC + 16 ∧
    s.frontier ≤ t.frontier ∧
    t.frontier ≤ s.frontier + 18 * hN + 40 * hM + 12 * numC + 5 ∧
    (∃ hr : res < C.length, IsNotInteriorWitness G C ⟨res, hr⟩) ∧
    (∀ a < s.frontier, t.mem a = s.mem a) := by
  dsimp only
  let H_dir := splitDigraph M
  let Q_dir := quotDigraphOf H_dir comp
  let hN := H_dir.n; let hM := H_dir.m; let qM := Q_dir.m
  have hhN : H_dir.n = (splitDigraph M).n := rfl
  have hhM : H_dir.m = (splitDigraph M).m := rfl
  have hqM : Q_dir.m = (quotDigraphOf (splitDigraph M) comp).m := rfl
  have hqM_H : (quotDigraphOf H_dir comp).m = qM := rfl
  have hQn : Q_dir.n = numC := rfl
  have hqM_le : qM ≤ hM := quotEdgesOf_length_le H_dir comp
  set base := s.frontier
  -- Step 1: isolatedQuotDFSProg
  have h1 := isolatedQuotDFSProg_spec H_dir (splitDigraph_no_loop M) comp hscH h2num hle_m heq
    hsurj hfr_p hfr_c hwf (hfit.of_le (by omega)) hhp hcomp
  set p1 := isolatedQuotDFSProg ((hPairB, compOfB), (hM, numC))
  set r1 := (Memory.spec 0).clientResult s p1
  set s1 := (Memory.spec 0).clientState s p1
  have hr1_eq : r1 = ((base, base + 2 * hM), (base + 3 * numC + 7 * hM + 1, qM)) :=
    h1.2.2.2.1
  have hr1_qp : r1.1.1 = base := by rw [hr1_eq]
  have hr1_em : r1.1.2 = base + 2 * hM := by rw [hr1_eq]
  have hr1_dfs : r1.2.1 = base + 3 * numC + 7 * hM + 1 := by rw [hr1_eq]
  have hr1_qM : r1.2.2 = qM := by rw [hr1_eq]
  have hs1_fr : s1.frontier = base + 10 * numC + 7 * hM + qM + 1 := h1.2.2.2.2.1
  have hwf1 : Memory.WellFormed w s1 := wellFormed_clientState hwf h1.2.1
  have hhp1 : MultiPairsAt H_dir hPairB s1.mem := fun e => by
    rw [h1.2.2.2.2.2.2.2.2 _ (by have := e.isLt; omega),
      h1.2.2.2.2.2.2.2.2 _ (by have := e.isLt; omega)]
    exact hhp e
  have hcomp1 : ∀ x : Fin hN, s1.mem (compOfB + x.val) = (comp x).val := fun x => by
    rw [h1.2.2.2.2.2.2.2.2 _ (by have := x.isLt; omega)]; exact hcomp x
  obtain ⟨T, _, htin1, hpar1, hpe1, hit1⟩ := h1.2.2.2.2.2.2.2.1
  -- Step 2: isolatedBuildBucketsProg
  let qPairB := base; let edgeMapB := base + 2 * hM
  let dfsBase := base + 3 * numC + 7 * hM + 1
  have h2 := isolatedBuildBucketsProg_spec H_dir (splitDigraph_no_loop M) comp hscH h2num hle_n
    hle_m heq hsurj T (w := w) (hPairB := hPairB) (compOfB := compOfB) (qPairB := qPairB)
    (dfsBase := dfsBase) (by rw [hs1_fr]; omega) (by rw [hs1_fr]; omega)
    (by rw [hs1_fr]; dsimp only [qPairB]; omega)
    (by rw [hs1_fr]; dsimp only [dfsBase]; omega) hwf1
    (hfit.of_le (by rw [hs1_fr]; simp only [isolatedBucketsSpace_eq]; omega))
    hhp1 hcomp1 h1.2.2.2.2.2.1 htin1 hpar1 hpe1 hit1
  set p2 := isolatedBuildBucketsProg
    (((hPairB, compOfB), (qPairB, dfsBase)), ((hN, hM), (numC, (qM, 0))))
  set base2 := s1.frontier
  set s2 := (Memory.spec 0).clientState s1 p2
  have hbase2_fr : base2 = base + 10 * numC + 7 * hM + qM + 1 := hs1_fr
  have hres2 : (Memory.spec 0).clientResult s1 p2 = base2 := h2.2.2.2.1
  have hs2_fr : s2.frontier = base2 + isolatedBucketsSpace hN hM numC qM := h2.2.2.2.2.1
  have hwf2 : Memory.WellFormed w s2 := wellFormed_clientState hwf1 h2.2.1
  have hs2_lt : ∀ a < base2, s2.mem a = s1.mem a := h2.2.2.2.2.2.2.2.2.2.2.2
  have hhp2 : MultiPairsAt H_dir hPairB s2.mem := fun e => by
    rw [hs2_lt _ (by have := e.isLt; rw [hbase2_fr]; omega),
      hs2_lt _ (by have := e.isLt; rw [hbase2_fr]; omega)]
    exact hhp1 e
  have hqp2 : MultiPairsAt Q_dir qPairB s2.mem := fun q => by
    rw [hs2_lt _ (by have := q.isLt; rw [hbase2_fr]; dsimp only [qPairB]; omega),
      hs2_lt _ (by have := q.isLt; rw [hbase2_fr]; dsimp only [qPairB]; omega)]
    exact h1.2.2.2.2.2.1 q
  have hem2 : ∀ q : Fin qM, s2.mem (edgeMapB + q.val) = (quotEdgeMapOf H_dir comp q).val :=
    fun q => by
      rw [hs2_lt _ (by have := q.isLt; rw [hbase2_fr]; dsimp only [edgeMapB]; omega)]
      exact h1.2.2.2.2.2.2.1 q
  have htin2 : ∀ v : Fin Q_dir.n, s2.mem (dfsBase + 2 * numC + v.val) = T.tin v := fun v => by
    rw [hs2_lt _ (by have := v.isLt; rw [hbase2_fr]; dsimp only [dfsBase]; omega)]; exact htin1 v
  have hit2 : ∀ e : Fin qM, (s2.mem (dfsBase + 7 * numC + e.val) = 1 ↔ T.IsTreeEdge e) ∧
      s2.mem (dfsBase + 7 * numC + e.val) ≤ 1 := fun e => by
    rw [hs2_lt _ (by have := e.isLt; rw [hbase2_fr]; dsimp only [dfsBase]; omega)]; exact hit1 e
  -- Step 3: isolatedSolveCactusProg
  have h3 := isolatedSolveCactusProg_spec hC_nd hC_scc hMn hM_adj hscH comp heq hsurj T h2num
    hle_n hle_m (w := w) (hPairB := hPairB) (qPairB := qPairB) (edgeMapB := edgeMapB)
    (dfsBase := dfsBase) (base2 := base2) (by rw [hbase2_fr]; omega)
    (by rw [hbase2_fr]; dsimp only [qPairB]; omega)
    (by rw [hbase2_fr]; dsimp only [edgeMapB]; omega)
    (by rw [hbase2_fr]; dsimp only [dfsBase]; omega) (le_of_eq hs2_fr.symm) hwf2
    (hfit.of_le (by rw [hs2_fr, hbase2_fr]; simp only [isolatedBucketsSpace_eq]; omega))
    hhp2 hqp2 hem2 htin2 hit2 h2.2.2.2.2.2.1 h2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.1
    h2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.1
  set p3 := isolatedSolveCactusProg
    (((((hPairB, qPairB), (edgeMapB, dfsBase)), base2), ((hN, hM), (numC, qM))))
  have hres_all : (Memory.spec 0).clientResult s
      (isolatedSCCPhase35Prog ((hPairB, compOfB), ((hN, hM), numC))) =
      (Memory.spec 0).clientResult s2 p3 := by
    dsimp only [isolatedSCCPhase35Prog]
    rw [clientResult_bind]
    change (Memory.spec 0).clientResult s1
      (isolatedBuildBucketsProg
        (((hPairB, compOfB), (r1.1.1, r1.2.1)), ((hN, hM), (numC, (r1.2.2, 0)))) >>=
        fun b2 => isolatedSolveCactusProg
          (((((hPairB, r1.1.1), (r1.1.2, r1.2.1)), b2), ((hN, hM), (numC, r1.2.2))))) = _
    rw [hr1_qp, hr1_em, hr1_dfs, hr1_qM, clientResult_bind]
    change (Memory.spec 0).clientResult s2 (isolatedSolveCactusProg
      (((((hPairB, qPairB), (edgeMapB, dfsBase)), (Memory.spec 0).clientResult s1 p2),
        ((hN, hM), (numC, qM))))) = _
    rw [hres2]
  have hst_all : (Memory.spec 0).clientState s
      (isolatedSCCPhase35Prog ((hPairB, compOfB), ((hN, hM), numC))) =
      (Memory.spec 0).clientState s2 p3 := by
    dsimp only [isolatedSCCPhase35Prog]
    rw [clientState_bind]
    change (Memory.spec 0).clientState s1
      (isolatedBuildBucketsProg
        (((hPairB, compOfB), (r1.1.1, r1.2.1)), ((hN, hM), (numC, (r1.2.2, 0)))) >>=
        fun b2 => isolatedSolveCactusProg
          (((((hPairB, r1.1.1), (r1.1.2, r1.2.1)), b2), ((hN, hM), (numC, r1.2.2))))) = _
    rw [hr1_qp, hr1_em, hr1_dfs, hr1_qM, clientState_bind]
    change (Memory.spec 0).clientState s2 (isolatedSolveCactusProg
      (((((hPairB, qPairB), (edgeMapB, dfsBase)), (Memory.spec 0).clientResult s1 p2),
        ((hN, hM), (numC, qM))))) = _
    rw [hres2]
  have h3_fr1 : s2.frontier ≤ ((Memory.spec 0).clientState s2 p3).frontier := h3.2.2.2.1
  have h3_fr2 : ((Memory.spec 0).clientState s2 p3).frontier ≤
      s2.frontier + 12 * hN + 4 * hM + 4 * qM + numC := h3.2.2.2.2.1
  refine ⟨h1.1,
    by rw [hr1_qp, hr1_dfs, hr1_qM]; exact h2.1,
    by rw [hr1_qp, hr1_em, hr1_dfs, hr1_qM, hres2]; exact h3.1,
    ?_, ?_,
    by rw [hst_all]; rw [hs2_fr, hbase2_fr] at h3_fr1
       simp only [isolatedBucketsSpace_eq] at h3_fr1; omega,
    by rw [hst_all]; rw [hs2_fr, hbase2_fr] at h3_fr2
       simp only [isolatedBucketsSpace_eq] at h3_fr2; omega,
    by rw [hres_all]; exact h3.2.2.2.2.2.1,
    fun a ha => by
      rw [hst_all, h3.2.2.2.2.2.2 a (by rw [hbase2_fr]; omega), hs2_lt a (by rw [hbase2_fr]; omega)]
      exact h1.2.2.2.2.2.2.2.2 a ha⟩
  · dsimp only [isolatedSCCPhase35Prog]
    refine validHistory_bind_step h1.2.1 ?_
    change (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1
      (isolatedBuildBucketsProg
        (((hPairB, compOfB), (r1.1.1, r1.2.1)), ((hN, hM), (numC, (r1.2.2, 0)))) >>=
        fun b2 => isolatedSolveCactusProg
          (((((hPairB, r1.1.1), (r1.1.2, r1.2.1)), b2), ((hN, hM), (numC, r1.2.2))))))
    rw [hr1_qp, hr1_em, hr1_dfs, hr1_qM]
    refine validHistory_bind_step h2.2.1 ?_
    change (Memory.spec w).ValidHistory s2 ((Memory.spec w).clientHistory s2
      (isolatedSolveCactusProg
        (((((hPairB, qPairB), (edgeMapB, dfsBase)), (Memory.spec 0).clientResult s1 p2),
          ((hN, hM), (numC, qM))))))
    rw [hres2]; exact h3.2.1
  · dsimp only [isolatedSCCPhase35Prog]
    rw [memoryCost_bind']
    change memoryCost p1 s + memoryCost
      (isolatedBuildBucketsProg
        (((hPairB, compOfB), (r1.1.1, r1.2.1)), ((hN, hM), (numC, (r1.2.2, 0)))) >>=
        fun b2 => isolatedSolveCactusProg
          (((((hPairB, r1.1.1), (r1.1.2, r1.2.1)), b2), ((hN, hM), (numC, r1.2.2))))) s1 ≤ _
    rw [hr1_qp, hr1_em, hr1_dfs, hr1_qM, memoryCost_bind']
    change memoryCost p1 s + (memoryCost p2 s1 + memoryCost
      (isolatedSolveCactusProg
        (((((hPairB, qPairB), (edgeMapB, dfsBase)), (Memory.spec 0).clientResult s1 p2),
          ((hN, hM), (numC, qM))))) s2) ≤ _
    rw [hres2]
    change memoryCost p1 s + (memoryCost p2 s1 + memoryCost p3 s2) ≤ _
    have mc1 : memoryCost p1 s ≤ 21 * numC + 54 * hM + 9 := h1.2.2.1
    have mc2 : memoryCost p2 s1 ≤ 18 * hN + 29 * hM + 28 * qM + 5 * numC + 5 := h2.2.2.1
    have mc3 : memoryCost p3 s2 ≤ 41 * hN + 37 * hM + 52 * qM + 13 * numC + 2 := h3.2.2.1
    omega

/-- Exact-basis realization certificate for `isolatedSCCPhase35Prog`. -/
theorem isolatedSCCPhase35Prog_realizes :
    Realizes .exact isolatedSCCPhase35Prog
      (WordEncoding.encode (α := (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := ℕ)) isolatedSCCPhase35Safe (fun _ _ => 0) := by
  unfold isolatedSCCPhase35Prog
  realize [isolatedQuotDFSProg_realizes, isolatedBuildBucketsProg_realizes,
    isolatedSolveCactusProg_realizes]
  all_goals (
    rcases d with ⟨⟨hB, cB⟩, ⟨⟨hN, hM⟩, numC⟩⟩
    dsimp only [isolatedSCCPhase35Safe] at h ⊢
    obtain ⟨G, C, M, hMn, comp, hCnd, hCscc, hMadj, hscH, rfl, rfl, h2n, hlen, hlem,
      heq, hsurj, hfp, hfc, hwf, hfit, hhp, hcomp⟩ := h
    have hi := isolatedSCCPhase35_internal hCnd hCscc hMn hMadj hscH comp h2n hlen hlem heq hsurj
      hfp hfc hwf hfit hhp hcomp
    first | exact hi.1 | exact hi.2.1 | exact hi.2.2.1)

/-- Full specification of `isolatedSCCPhase35Prog`. -/
theorem isolatedSCCPhase35Prog_spec {G : Graph} {C : List (Fin G.n)}
    (hC_nd : C.Nodup) (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    {M : MultiDigraph} (hMn : M.n = C.length)
    (hM_adj : ∀ a b : Fin M.n,
      M.EdgeAll a b ↔ (toDigraph G).Adj (C[a.val]'(hMn ▸ a.isLt)) (C[b.val]'(hMn ▸ b.isLt)))
    (hscH : (splitDigraph M).IsStronglyConnected)
    {numC : ℕ} (comp : Fin (splitDigraph M).n → Fin numC)
    (h2num : 2 ≤ numC) (hle_n : numC ≤ (splitDigraph M).n) (hle_m : numC ≤ (splitDigraph M).m)
    (heq : ∀ x y, comp x = comp y ↔ (splitGraph M).ThreeEdgeConn x y)
    (hsurj : Function.Surjective comp)
    {w hPairB compOfB : ℕ} {s : Memory.State}
    (hfr_p : hPairB + 2 * (splitDigraph M).m ≤ s.frontier)
    (hfr_c : compOfB + (splitDigraph M).n ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hfit : Fits w (s.frontier + 18 * (splitDigraph M).n + 42 * (splitDigraph M).m +
      12 * numC + 16))
    (hhp : MultiPairsAt (splitDigraph M) hPairB s.mem)
    (hcomp : ∀ x : Fin (splitDigraph M).n, s.mem (compOfB + x.val) = (comp x).val) :
    let hN := (splitDigraph M).n; let hM := (splitDigraph M).m
    let prog := isolatedSCCPhase35Prog ((hPairB, compOfB), ((hN, hM), numC))
    let res := (Memory.spec 0).clientResult s prog
    let t := (Memory.spec 0).clientState s prog
    isolatedSCCPhase35Safe w ((hPairB, compOfB), ((hN, hM), numC)) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 59 * hN + 200 * hM + 39 * numC + 16 ∧
    s.frontier ≤ t.frontier ∧
    t.frontier ≤ s.frontier + 18 * hN + 40 * hM + 12 * numC + 5 ∧
    (∃ hr : res < C.length, IsNotInteriorWitness G C ⟨res, hr⟩) ∧
    (∀ a < s.frontier, t.mem a = s.mem a) := by
  have hi := isolatedSCCPhase35_internal hC_nd hC_scc hMn hM_adj hscH comp h2num hle_n hle_m heq
    hsurj hfr_p hfr_c hwf hfit hhp hcomp
  exact ⟨⟨G, C, M, hMn, comp, hC_nd, hC_scc, hM_adj, hscH, rfl, rfl, h2num, hle_n, hle_m,
      heq, hsurj, hfr_p, hfr_c, hwf, hfit, hhp, hcomp⟩,
    hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1,
    hi.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2⟩

/-! ### Top-level `isolatedSCCWitnessProg` -/

/-- Top-level `O(|C| + |E(C)|)` Word-RAM witness finder for any strongly connected component `C`
of size `k ≥ 2` given its induced arc list `indPairB` (`mC` arcs). Returns `rLoc < k` satisfying
`IsNotInteriorWitness G C ⟨rLoc, hr⟩`. -/
def isolatedSCCWitnessProg : ℕ × (ℕ × ℕ) → Memory.Prog ℕ
  | (indPairB, (k, mC)) => do
    let base ← Memory.allocDirty (k + k + k + k + mC + mC + mC)
    let isFbB := base
    let hPairB := isFbB + mC
    let compOfB := hPairB + k + k + mC + mC
    feedbackArcProg ((indPairB, isFbB), (k, mC))
    let (_, e0) ← findAnyOneProg (isFbB, mC)
    if e0 < mC then
      Memory.read (indPairB + e0 + e0)
    else do
      let _ ← emitSplitBlackProg (hPairB, k)
      let _ ← emitSplitGreyProg ((indPairB, hPairB + k + k), mC)
      let numC ← threeECCProg ((hPairB, compOfB), (k + k, k + mC))
      if numC = 1 then
        pure 0
      else
        isolatedSCCPhase35Prog ((hPairB, compOfB), ((k + k, k + mC), numC))

/-- Realization precondition for `isolatedSCCWitnessProg`. -/
@[expose] def isolatedSCCWitnessSafe (w : ℕ) (d : ℕ × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let (indPairB, (k, mC)) := d
  ∃ (G : Graph) (C : List (Fin G.n)) (M : MultiDigraph) (hMn : M.n = C.length),
    C.Nodup ∧ (∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v) ∧
    2 ≤ C.length ∧ M.n = k ∧ M.m = mC ∧
    M.IsStronglyConnected ∧
    (∀ a b : Fin M.n, M.EdgeAll a b ↔
      (toDigraph G).Adj (C[a.val]'(hMn ▸ a.isLt)) (C[b.val]'(hMn ▸ b.isLt))) ∧
    indPairB + 2 * mC ≤ s.frontier ∧
    Memory.WellFormed w s ∧
    Fits w (s.frontier + 175 * k + 65 * mC + 25) ∧
    MultiPairsAt M indPairB s.mem

private theorem isolatedSCCWitness_internal {G : Graph} {C : List (Fin G.n)}
    (hC_nd : C.Nodup) (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    (h2C : 2 ≤ C.length) {M : MultiDigraph} (hMn : M.n = C.length)
    (hscM : M.IsStronglyConnected)
    (hM_adj : ∀ a b : Fin M.n,
      M.EdgeAll a b ↔ (toDigraph G).Adj (C[a.val]'(hMn ▸ a.isLt)) (C[b.val]'(hMn ▸ b.isLt)))
    {w indPairB : ℕ} {s : Memory.State}
    (hfr_p : indPairB + 2 * M.m ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hfit : Fits w (s.frontier + 175 * M.n + 65 * M.m + 25))
    (hpairs : MultiPairsAt M indPairB s.mem) :
    let k := M.n; let mC := M.m
    let base := s.frontier
    let isFbB := base
    let hPairB := isFbB + mC
    let compOfB := hPairB + k + k + mC + mC
    let s0 : Memory.State := { mem := s.mem, frontier := base + (k + k + k + k + mC + mC + mC) }
    let s1 := (Memory.spec 0).clientState s0 (feedbackArcProg ((indPairB, isFbB), (k, mC)))
    let e0 := ((Memory.spec 0).clientResult s1 (findAnyOneProg (isFbB, mC))).2
    let s2 := (Memory.spec 0).clientState s1 (findAnyOneProg (isFbB, mC))
    let s3 := (Memory.spec 0).clientState s2 (emitSplitBlackProg (hPairB, k))
    let s4 := (Memory.spec 0).clientState s3 (emitSplitGreyProg ((indPairB, hPairB + k + k), mC))
    let numC := (Memory.spec 0).clientResult s4 (threeECCProg ((hPairB, compOfB), (k + k, k + mC)))
    let s5 := (Memory.spec 0).clientState s4 (threeECCProg ((hPairB, compOfB), (k + k, k + mC)))
    let prog := isolatedSCCWitnessProg (indPairB, (k, mC))
    let res := (Memory.spec 0).clientResult s prog
    let t := (Memory.spec 0).clientState s prog
    feedbackArcSafe w ((indPairB, isFbB), (k, mC)) s0 ∧
    iterationSafe findAnyOneStep findAnyOneSafe w isFbB mC (0, mC) s1 ∧
    (e0 < mC → Fits w (indPairB + e0 + e0)) ∧
    (¬e0 < mC →
      iterationSafe emitSplitBlackStep emitSplitBlackSafe w hPairB k 0 s2 ∧
      iterationSafe emitSplitGreyStep emitSplitGreySafe w (indPairB, hPairB + k + k) mC 0 s3 ∧
      threeECCSafe w ((hPairB, compOfB), (k + k, k + mC)) s4 ∧
      (numC ≠ 1 → isolatedSCCPhase35Safe w ((hPairB, compOfB), ((k + k, k + mC), numC)) s5)) ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 670 * k + 320 * mC + 40 ∧
    s.frontier ≤ t.frontier ∧
    t.frontier ≤ s.frontier + 169 * k + 58 * mC + 10 ∧
    (∃ hr : res < C.length, IsNotInteriorWitness G C ⟨res, hr⟩) ∧
    (∀ a < s.frontier, t.mem a = s.mem a) := by
  dsimp only
  let k := M.n; let mC := M.m
  have hk_eq : k = M.n := rfl
  have hm_eq : mC = M.m := rfl
  have h2k : 2 ≤ k := by omega
  have hk_le_m : k ≤ mC := n_le_m_of_stronglyConnected h2k hscM
  have hm_pos : 0 < mC := by omega
  set base := s.frontier
  set isFbB := base
  set hPairB := isFbB + mC
  set compOfB := hPairB + k + k + mC + mC
  let allocSz := k + k + k + k + mC + mC + mC
  -- Step 0: allocDirty
  have hv0 : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (Memory.allocDirty allocSz)) :=
    validHistory_allocDirty (hfit.of_le (by dsimp [allocSz]; omega))
  set s0 : Memory.State := { mem := s.mem, frontier := base + allocSz }
  have hs0_eq : (Memory.spec 0).clientState s (Memory.allocDirty allocSz) = s0 :=
    clientState_allocDirty 0 s _
  have hwf0 : Memory.WellFormed w s0 := hs0_eq ▸ wellFormed_clientState hwf hv0
  have hs0_fr : s0.frontier = base + 4 * k + 3 * mC := by dsimp only [s0, allocSz]; omega
  -- Step 1: feedbackArcProg
  have h1 := feedbackArcProg_spec M hm_pos hscM (w := w) (pairB := indPairB) (isFbB := isFbB)
    (by omega) (s := s0) hwf0 (by rw [hs0_fr]; omega) (hfit.of_le (by rw [hs0_fr]; omega)) hpairs
  set p1 := feedbackArcProg ((indPairB, isFbB), (k, mC))
  set s1 := (Memory.spec 0).clientState s0 p1
  have hs1_fr : s1.frontier = base + 16 * k + 7 * mC + 1 := by
    have := h1.2.2.2.1; rw [this, hs0_fr]; simp only [feedbackArcScratchSize_eq]; omega
  have hwf1 : Memory.WellFormed w s1 := wellFormed_clientState hwf0 h1.2.1
  have hs1_lt : ∀ a < base, s1.mem a = s.mem a := fun a ha =>
    h1.2.2.2.2.2.2 a (by rw [hs0_fr]; omega) (Or.inl ha)
  have hpairs1 : MultiPairsAt M indPairB s1.mem := fun e => by
    rw [hs1_lt _ (by have := e.isLt; omega), hs1_lt _ (by have := e.isLt; omega)]; exact hpairs e
  -- Step 2: findAnyOneProg
  have h2 := findAnyOne_spec (w := w) (arrB := isFbB) (len := mC)
    (hfit.of_le (by omega)) (by rw [hs1_fr]; omega) (s := s1)
  set p2 := findAnyOneProg (isFbB, mC)
  set e0 := ((Memory.spec 0).clientResult s1 p2).2
  set s2 := (Memory.spec 0).clientState s1 p2
  have hs2_eq : s2 = s1 := h2.2.2.2.1
  set branchProg : Memory.Prog ℕ :=
    if e0 < mC then
      Memory.read (indPairB + e0 + e0)
    else do
      let _ ← emitSplitBlackProg (hPairB, k)
      let _ ← emitSplitGreyProg ((indPairB, hPairB + k + k), mC)
      let numC ← threeECCProg ((hPairB, compOfB), (k + k, k + mC))
      if numC = 1 then pure 0
      else isolatedSCCPhase35Prog ((hPairB, compOfB), ((k + k, k + mC), numC))
  have hres_split : (Memory.spec 0).clientResult s (isolatedSCCWitnessProg (indPairB, (k, mC))) =
      (Memory.spec 0).clientResult s1 branchProg := by
    dsimp only [isolatedSCCWitnessProg]
    rw [clientResult_bind, clientResult_allocDirty, hs0_eq, clientResult_bind, clientResult_bind]
    change (Memory.spec 0).clientResult s2 branchProg = _
    rw [hs2_eq]
  have hst_split : (Memory.spec 0).clientState s (isolatedSCCWitnessProg (indPairB, (k, mC))) =
      (Memory.spec 0).clientState s1 branchProg := by
    dsimp only [isolatedSCCWitnessProg]
    rw [clientState_bind, clientResult_allocDirty, hs0_eq, clientState_bind, clientState_bind]
    change (Memory.spec 0).clientState s2 branchProg = _
    rw [hs2_eq]
  by_cases he0 : e0 < mC
  · have hbr : branchProg = Memory.read (indPairB + e0 + e0) := ite_eq_left he0
    have hfb_e0 : IsFeedbackArc M ⟨e0, he0⟩ := (h1.2.2.2.2.1 ⟨e0, he0⟩).mp (h2.2.2.2.2.2.1 he0)
    have hsrc_e0 : s1.mem (indPairB + e0 + e0) = (M.src ⟨e0, he0⟩).val := (hpairs1 ⟨e0, he0⟩).1
    have hwit := isNotInteriorWitness_of_isFeedbackArc hC_nd hC_scc hMn hM_adj hfb_e0
    refine ⟨h1.1, h2.1, fun _ => hfit.of_le (by omega), fun hne => absurd he0 hne, ?_, ?_,
      by rw [hst_split, hbr, clientState_read, hs1_fr]; omega,
      by rw [hst_split, hbr, clientState_read, hs1_fr]; omega,
      by rw [hres_split, hbr, clientResult_read, hsrc_e0]; exact ⟨_, hwit⟩,
      fun a ha => by rw [hst_split, hbr, clientState_read]; exact hs1_lt a ha⟩
    · dsimp only [isolatedSCCWitnessProg]
      refine validHistory_bind_step hv0 ?_
      rw [clientResult_allocDirty, hs0_eq]
      refine validHistory_bind_step h1.2.1 (validHistory_bind_step h2.2.1 ?_)
      change (Memory.spec w).ValidHistory s2 ((Memory.spec w).clientHistory s2 branchProg)
      rw [hs2_eq, hbr]; exact validHistory_read (by rw [hs1_fr]; omega)
    · dsimp only [isolatedSCCWitnessProg]
      rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, hs0_eq,
        memoryCost_bind', memoryCost_bind']
      change 1 + (memoryCost p1 s0 + (memoryCost p2 s1 + memoryCost branchProg s2)) ≤ _
      rw [hs2_eq, hbr, memoryCost_read]; have := h1.2.2.1; have := h2.2.2.1; omega
  · have hbr : branchProg = (do
        let _ ← emitSplitBlackProg (hPairB, k)
        let _ ← emitSplitGreyProg ((indPairB, hPairB + k + k), mC)
        let numC ← threeECCProg ((hPairB, compOfB), (k + k, k + mC))
        if numC = 1 then pure 0
        else isolatedSCCPhase35Prog ((hPairB, compOfB), ((k + k, k + mC), numC))) :=
      ite_eq_right he0
    -- Step 3: emitSplitBlackProg
    have h3 := emitSplitBlack_spec (w := w) (hPairB := hPairB) (k := k)
      (hfit.of_le (by omega)) (by rw [hs1_fr]; omega) (s := s1)
    set p3 := emitSplitBlackProg (hPairB, k)
    set s3 := (Memory.spec 0).clientState s1 p3
    have hs3_fr : s3.frontier = base + 16 * k + 7 * mC + 1 := by rw [h3.2.2.2.1, hs1_fr]
    have hwf3 : Memory.WellFormed w s3 := wellFormed_clientState hwf1 h3.2.1
    have hs3_lt : ∀ a < base, s3.mem a = s.mem a := fun a ha =>
      (h3.2.2.2.2.2 a (Or.inl (by omega))).trans (hs1_lt a ha)
    have hpairs3 : MultiPairsAt M indPairB s3.mem := fun e => by
      rw [hs3_lt _ (by have := e.isLt; omega), hs3_lt _ (by have := e.isLt; omega)]; exact hpairs e
    -- Step 4: emitSplitGreyProg
    have h4 := emitSplitGrey_spec M (w := w) (indPairB := indPairB) (greyB := hPairB + k + k)
      (by omega) (hfit.of_le (by omega)) (by rw [hs3_fr]; omega) hpairs3
    set p4 := emitSplitGreyProg ((indPairB, hPairB + k + k), mC)
    set s4 := (Memory.spec 0).clientState s3 p4
    have hs4_fr : s4.frontier = base + 16 * k + 7 * mC + 1 := by rw [h4.2.2.2.1, hs3_fr]
    have hwf4 : Memory.WellFormed w s4 := wellFormed_clientState hwf3 h4.2.1
    have hs4_lt : ∀ a < base, s4.mem a = s.mem a := fun a ha =>
      (h4.2.2.2.2.2 a (Or.inl (by omega))).trans (hs3_lt a ha)
    have hHp4 : MultiPairsAt (splitDigraph M) hPairB s4.mem := by
      intro e
      by_cases hlt : e.val < M.n
      · have hbk := h3.2.2.2.2.1 e.val hlt
        have hpres1 := h4.2.2.2.2.2 (hPairB + e.val + e.val) (Or.inl (by omega))
        have hpres2 := h4.2.2.2.2.2 (hPairB + e.val + e.val + 1) (Or.inl (by omega))
        simp only [splitDigraph_src, splitDigraph_dst, hlt, ↓reduceDIte]
        exact ⟨hpres1.trans hbk.1, hpres2.trans hbk.2⟩
      · let j : Fin mC := ⟨e.val - k, by have := e.isLt; simp only [splitDigraph_m] at this; omega⟩
        have hgr := h4.2.2.2.2.1 j
        have ha1 : hPairB + e.val + e.val = hPairB + k + k + j.val + j.val := by
          dsimp [j]; omega
        simp only [splitDigraph_src, splitDigraph_dst, hlt, ↓reduceDIte, ha1]
        exact hgr
    -- Step 5: threeECCProg
    have hscH : (splitDigraph M).IsStronglyConnected := splitDigraph_stronglyConnected h2k hscM
    have h2H : (splitGraph M).IsTwoEdgeConnected := isTwoEdgeConnected_splitGraph h2k hscM
    have hHn : (splitGraph M).n = k + k := by
      simp only [splitGraph_n]; omega
    have hHm : (splitGraph M).m = k + mC := rfl
    have h5 := threeECCProg_spec (splitGraph M) (by rw [hHn]; omega) (by rw [hHm]; omega) h2H
      (wBit := w) (pairB := hPairB) (compOfB := compOfB) (s := s4)
      (by rw [hHm, hs4_fr]; omega) (by rw [hHn, hs4_fr]; omega) hwf4
      (hfit.of_le (by rw [hHn, hHm, hs4_fr]; omega)) hHp4
    set p5 := threeECCProg ((hPairB, compOfB), (k + k, k + mC))
    have hp5_rw : p5 = threeECCProg ((hPairB, compOfB), ((splitGraph M).n, (splitGraph M).m)) := by
      dsimp only [p5]; rw [hHn, hHm]
    set numC := (Memory.spec 0).clientResult s4 p5
    set s5 := (Memory.spec 0).clientState s4 p5
    have hnum_pos : 0 < numC := by dsimp only [numC]; rw [hp5_rw]; exact h5.2.2.2.2.1
    have hnum_le : numC ≤ 2 * k := by
      have := h5.2.2.2.2.2.1; dsimp only [numC]; rw [hp5_rw]; omega
    have hs5_fr : s5.frontier = base + 69 * k + 18 * mC + 5 := by
      have := h5.2.2.2.1; dsimp only [s5]; rw [hp5_rw, this, hs4_fr, hHn, hHm]
      simp [threeECCSpace_eq]; omega
    have hwf5 : Memory.WellFormed w s5 := by
      dsimp only [s5]; rw [hp5_rw]; exact wellFormed_clientState hwf4 h5.2.1
    have hs5_lt : ∀ a < base, s5.mem a = s.mem a := fun a ha => by
      dsimp only [s5]; rw [hp5_rw]
      exact (h5.2.2.2.2.2.2.2.2.2 a (by rw [hs4_fr]; omega)
        (Or.inl (by omega))).trans (hs4_lt a ha)
    have hHp5 : MultiPairsAt (splitDigraph M) hPairB s5.mem := fun e => by
      dsimp only [s5]; rw [hp5_rw]
      rw [h5.2.2.2.2.2.2.2.2.2 _
          (by have := e.isLt; simp only [splitDigraph_m] at this; rw [hs4_fr]; omega)
          (Or.inl (by have := e.isLt; simp only [splitDigraph_m] at this; omega)),
        h5.2.2.2.2.2.2.2.2.2 _
          (by have := e.isLt; simp only [splitDigraph_m] at this; rw [hs4_fr]; omega)
          (Or.inl (by have := e.isLt; simp only [splitDigraph_m] at this; omega))]
      exact hHp4 e
    have hcomp_lt : ∀ v : Fin (splitDigraph M).n, s5.mem (compOfB + v.val) < numC := fun v => by
      dsimp only [s5, numC]; rw [hp5_rw]; exact h5.2.2.2.2.2.2.1 v
    let comp : Fin (splitDigraph M).n → Fin numC := fun v => ⟨s5.mem (compOfB + v.val), hcomp_lt v⟩
    have hcomp_eq : ∀ x y, comp x = comp y ↔ (splitGraph M).ThreeEdgeConn x y := fun x y => by
      constructor
      · intro h; exact (h5.2.2.2.2.2.2.2.2.1 x y).mp (by
          have hv := congrArg Fin.val h; dsimp only [comp, s5] at hv; rw [hp5_rw] at hv; exact hv)
      · intro h; apply Fin.ext; dsimp only [comp, s5]; rw [hp5_rw]
        exact (h5.2.2.2.2.2.2.2.2.1 x y).mpr h
    have hcomp_surj : Function.Surjective comp := fun c => by
      have hc_lt : c.val < (Memory.spec 0).clientResult s4
          (threeECCProg ((hPairB, compOfB), ((splitGraph M).n, (splitGraph M).m))) :=
        hp5_rw ▸ c.isLt
      obtain ⟨v, hv⟩ := h5.2.2.2.2.2.2.2.1 c.val hc_lt
      exact ⟨v, Fin.ext (by dsimp only [comp, s5]; rw [hp5_rw]; exact hv)⟩
    have h5_safe : threeECCSafe w ((hPairB, compOfB), (k + k, k + mC)) s4 := by
      rw [← hHn, ← hHm]; exact h5.1
    have hv5 : (Memory.spec w).ValidHistory s4 ((Memory.spec w).clientHistory s4 p5) := by
      rw [hp5_rw]; exact h5.2.1
    have hmc5 : memoryCost p5 s4 ≤ 228 * k + 78 * mC + 14 := by
      have := h5.2.2.1; rw [hp5_rw]; rw [hHn, hHm] at this; omega
    by_cases hnum1 : numC = 1
    · have hQ := isQuotientGraph_quotDigraphOf (hnl := splitDigraph_no_loop M) comp hcomp_eq
        hcomp_surj
      have hwit0 := isNotInteriorWitness_of_trivial_quotient hC_nd hMn hM_adj hscH hQ hnum1
        ⟨0, by omega⟩
      have hres_b : (Memory.spec 0).clientResult s1 branchProg = 0 := by
        rw [hbr, clientResult_bind, clientResult_bind, clientResult_bind, ite_eq_left hnum1,
          clientResult_pure]
      have hst_b : (Memory.spec 0).clientState s1 branchProg = s5 := by
        rw [hbr, clientState_bind, clientState_bind, clientState_bind, ite_eq_left hnum1,
          clientState_pure]
      refine ⟨h1.1, h2.1, fun hlt => absurd hlt he0,
        fun _ => ⟨by rw [hs2_eq]; exact h3.1, by rw [hs2_eq]; exact h4.1,
          by rw [hs2_eq]; exact h5_safe, fun hne => by rw [hs2_eq] at hne; exact absurd hnum1 hne⟩,
        ?_, ?_,
        by rw [hst_split, hst_b, hs5_fr]; omega,
        by rw [hst_split, hst_b, hs5_fr]; omega,
        by rw [hres_split, hres_b]; exact ⟨by omega, hwit0⟩,
        fun a ha => by rw [hst_split, hst_b]; exact hs5_lt a ha⟩
      · dsimp only [isolatedSCCWitnessProg]
        refine validHistory_bind_step hv0 ?_
        rw [clientResult_allocDirty, hs0_eq]
        refine validHistory_bind_step h1.2.1 (validHistory_bind_step h2.2.1 ?_)
        change (Memory.spec w).ValidHistory s2 ((Memory.spec w).clientHistory s2 branchProg)
        rw [hs2_eq, hbr]
        refine validHistory_bind_step h3.2.1 (validHistory_bind_step h4.2.1
          (validHistory_bind_step hv5 ?_))
        rw [ite_eq_left hnum1]; exact validHistory_pure _ _ _
      · dsimp only [isolatedSCCWitnessProg]
        rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, hs0_eq,
          memoryCost_bind', memoryCost_bind']
        change 1 + (memoryCost p1 s0 + (memoryCost p2 s1 + memoryCost branchProg s2)) ≤ _
        rw [hs2_eq, hbr, memoryCost_bind', memoryCost_bind', memoryCost_bind', ite_eq_left hnum1,
          memoryCost_pure]
        change 1 + (memoryCost p1 s0 + (memoryCost p2 s1 +
          (memoryCost p3 s1 + (memoryCost p4 s3 + (memoryCost p5 s4 + 0))))) ≤ _
        have := h1.2.2.1; have := h2.2.2.1; have := h3.2.2.1; have := h4.2.2.1; omega
    · have h2num : 2 ≤ numC := by omega
      have h6 := isolatedSCCPhase35Prog_spec hC_nd hC_scc hMn hM_adj hscH comp h2num
        (by simp only [splitDigraph_n]; omega) (by simp only [splitDigraph_m]; omega) hcomp_eq
          hcomp_surj
        (w := w) (hPairB := hPairB) (compOfB := compOfB) (s := s5)
        (by simp only [splitDigraph_m]; rw [hs5_fr]; omega)
        (by simp only [splitDigraph_n]; rw [hs5_fr]; omega)
        hwf5 (hfit.of_le (by simp only [splitDigraph_n, splitDigraph_m]; rw [hs5_fr]; omega)) hHp5
          (fun _ => rfl)
      set p6 := isolatedSCCPhase35Prog ((hPairB, compOfB), ((k + k, k + mC), numC))
      have h2k_eq : k + k = (splitDigraph M).n := by simp only [splitDigraph_n, k]; omega
      have hkm_eq : k + mC = (splitDigraph M).m := rfl
      have hp6_rw : p6 = isolatedSCCPhase35Prog
          ((hPairB, compOfB), (((splitDigraph M).n, (splitDigraph M).m), numC)) := by
        dsimp only [p6]; rw [h2k_eq, hkm_eq]
      have hres_b : (Memory.spec 0).clientResult s1 branchProg =
          (Memory.spec 0).clientResult s5 p6 := by
        rw [hbr, clientResult_bind, clientResult_bind, clientResult_bind, ite_eq_right hnum1]
      have hst_b : (Memory.spec 0).clientState s1 branchProg =
          (Memory.spec 0).clientState s5 p6 := by
        rw [hbr, clientState_bind, clientState_bind, clientState_bind, ite_eq_right hnum1]
      refine ⟨h1.1, h2.1, fun hlt => absurd hlt he0,
        fun _ => ⟨by rw [hs2_eq]; exact h3.1, by rw [hs2_eq]; exact h4.1,
          by rw [hs2_eq]; exact h5_safe, fun _ => by
            rw [hs2_eq]; have hs6 := h6.1; rwa [← h2k_eq, ← hkm_eq] at hs6⟩,
        ?_, ?_,
        by rw [hst_split, hst_b, hp6_rw]; have := h6.2.2.2.1; rw [hs5_fr] at this; omega,
        by rw [hst_split, hst_b, hp6_rw]; have h6_fr := h6.2.2.2.2.1
           rw [← h2k_eq, ← hkm_eq, hs5_fr] at h6_fr; omega,
        by rw [hres_split, hres_b, hp6_rw]; exact h6.2.2.2.2.2.1,
        fun a ha => by
          rw [hst_split, hst_b, hp6_rw, h6.2.2.2.2.2.2 a (by rw [hs5_fr]; omega)]
          exact hs5_lt a ha⟩
      · dsimp only [isolatedSCCWitnessProg]
        refine validHistory_bind_step hv0 ?_
        rw [clientResult_allocDirty, hs0_eq]
        refine validHistory_bind_step h1.2.1 (validHistory_bind_step h2.2.1 ?_)
        change (Memory.spec w).ValidHistory s2 ((Memory.spec w).clientHistory s2 branchProg)
        rw [hs2_eq, hbr]
        refine validHistory_bind_step h3.2.1 (validHistory_bind_step h4.2.1
          (validHistory_bind_step hv5 ?_))
        rw [ite_eq_right hnum1]
        change (Memory.spec w).ValidHistory s5 ((Memory.spec w).clientHistory s5 p6)
        rw [hp6_rw]; exact h6.2.1
      · dsimp only [isolatedSCCWitnessProg]
        rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, hs0_eq,
          memoryCost_bind', memoryCost_bind']
        change 1 + (memoryCost p1 s0 + (memoryCost p2 s1 + memoryCost branchProg s2)) ≤ _
        rw [hs2_eq, hbr, memoryCost_bind', memoryCost_bind', memoryCost_bind', ite_eq_right hnum1]
        have hmc6 : memoryCost p6 s5 ≤ 59 * (2 * k) + 200 * (k + mC) + 39 * numC + 16 := by
          rw [hp6_rw]; exact h6.2.2.1
        have := h1.2.2.1; have := h2.2.2.1; have := h3.2.2.1; have := h4.2.2.1
        have hsum : ∀ a1 a2 a3 a4 a5 a6 : ℕ,
            a1 ≤ 41 * k + 30 * mC + 3 → a2 ≤ mC → a3 ≤ 2 * k → a4 ≤ 4 * mC →
            a5 ≤ 228 * k + 78 * mC + 14 →
            a6 ≤ 59 * (2 * k) + 200 * (k + mC) + 39 * (2 * k) + 16 →
            1 + (a1 + (a2 + (a3 + (a4 + (a5 + a6))))) ≤ 670 * k + 320 * mC + 40 := by omega
        exact hsum _ _ _ _ _ _ h1.2.2.1 h2.2.2.1 h3.2.2.1 h4.2.2.1 hmc5 (le_trans hmc6 (by omega))

/-- Exact-basis realization certificate for `isolatedSCCWitnessProg` with zero absorbed work. -/
theorem isolatedSCCWitnessProg_realizes :
    Realizes .exact isolatedSCCWitnessProg
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ)) isolatedSCCWitnessSafe (fun _ _ => 0) := by
  unfold isolatedSCCWitnessProg
  realize [feedbackArcProg_realizes, findAnyOneProg_realizes, emitSplitBlackProg_realizes,
    emitSplitGreyProg_realizes, threeECCProg_realizes, isolatedSCCPhase35Prog_realizes]
  all_goals (
    rcases d with ⟨indPairB, ⟨k, mC⟩⟩
    dsimp only [isolatedSCCWitnessSafe] at h ⊢
    obtain ⟨G, C, M, hMn, hCnd, hCscc, h2C, rfl, rfl, hscM, hMadj, hfp, hwf, hfit, hpairs⟩ := h
    first
    | exact hfit.of_le (by omega)
    | (have hi := isolatedSCCWitness_internal hCnd hCscc h2C hMn hscM hMadj hfp hwf hfit hpairs
       first
       | exact hi.1
       | exact hi.2.1
       | exact (hi.2.2.1 (by assumption)).of_le (by omega)
       | exact (hi.2.2.2.1 (by assumption)).1
       | exact (hi.2.2.2.1 (by assumption)).2.1
       | exact (hi.2.2.2.1 (by assumption)).2.2.1
       | exact (hi.2.2.2.1 (by assumption)).2.2.2 (by assumption)))

/-- Full functional, framing, `ValidHistory`, and `O(|C| + |E(C)|)` cost specification of
`isolatedSCCWitnessProg`. -/
theorem isolatedSCCWitnessProg_spec {G : Graph} {C : List (Fin G.n)}
    (hC_nd : C.Nodup) (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    (h2C : 2 ≤ C.length) {M : MultiDigraph} (hMn : M.n = C.length)
    (hscM : M.IsStronglyConnected)
    (hM_adj : ∀ a b : Fin M.n,
      M.EdgeAll a b ↔ (toDigraph G).Adj (C[a.val]'(hMn ▸ a.isLt)) (C[b.val]'(hMn ▸ b.isLt)))
    {w indPairB : ℕ} {s : Memory.State}
    (hfr_p : indPairB + 2 * M.m ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hfit : Fits w (s.frontier + 175 * M.n + 65 * M.m + 25))
    (hpairs : MultiPairsAt M indPairB s.mem) :
    let prog := isolatedSCCWitnessProg (indPairB, (M.n, M.m))
    let res := (Memory.spec 0).clientResult s prog
    let t := (Memory.spec 0).clientState s prog
    isolatedSCCWitnessSafe w (indPairB, (M.n, M.m)) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 670 * M.n + 320 * M.m + 40 ∧
    s.frontier ≤ t.frontier ∧
    t.frontier ≤ s.frontier + 169 * M.n + 58 * M.m + 10 ∧
    (∃ hr : res < C.length, IsNotInteriorWitness G C ⟨res, hr⟩) ∧
    (∀ a < s.frontier, t.mem a = s.mem a) := by
  have hi := isolatedSCCWitness_internal hC_nd hC_scc h2C hMn hscM hM_adj hfr_p hwf hfit hpairs
  exact ⟨⟨G, C, M, hMn, hC_nd, hC_scc, h2C, rfl, rfl, hscM, hM_adj, hfr_p, hwf, hfit, hpairs⟩,
    hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
    hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2⟩

end Papers.arxiv_2605_13074
