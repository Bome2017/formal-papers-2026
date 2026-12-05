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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.IsolatedSCCPhases
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Engine 3c Word-RAM Phase 4b–5: Local Cactus Feedback Loop & Sink-Cycle Witness

Composes `localCactusLoopProg` and `findSinkCycProg` into `isolatedSolveCactusProg` for
`isolatedSCCWitnessProg` (`lem:linear-superbubbles`, `main.tex:704-707`), proving full functional
correctness (`IsNotInteriorWitness`), `ValidHistory`, linear `memoryCost`, frontier growth bound,
and zero-work `Basis.exact` realization.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Phase 4b–5: Local cactus feedback loop + sink-cycle witness selection -/

/-- Run `localCactusLoopProg` and, if no early witness is found, select a sink cactus cycle `b*`
via `findSinkCycProg` and return `hPairB[2 * edgeMapB[b*] + 1] / 2`. -/
def isolatedSolveCactusProg :
    (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog ℕ
  | (((((hPairB, qPairB), (edgeMapB, dfsBase)), base2), ((hN, hM), (numC, qM)))) => do
    let qTinB := dfsBase + numC + numC
    let qIsTreeB := dfsBase + numC + numC + numC + numC + numC + numC + numC
    let cycIdB := base2
    let vOffB := cycIdB + qM + hN + hN + hN
    let vElemB := vOffB + hN + 1
    let locIdB := vElemB + hN
    let intOffB := locIdB + hN + hM + hM + hM
    let intElemB := intOffB + hM + 1
    let qOutOffB := intElemB + hM + qM + qM + hM
    let qOutElemB := qOutOffB + hM + 1
    let qInOffB := qOutElemB + qM + qM + qM + hM
    let qInElemB := qInOffB + hM + 1
    let tmpInB := qInElemB + qM
    let locPairB := tmpInB + qM
    let scCycB := locPairB + hM + hM + qM + qM
    let locFbB := scCycB + qM
    let ptrB := locFbB + hM + qM
    let env : LocalCactusEnv :=
      ((((vOffB, vElemB), (intOffB, intElemB)), ((qOutOffB, qOutElemB), (qInOffB, qInElemB))),
       (((hPairB, locIdB), (cycIdB, edgeMapB)), ((locPairB, locFbB), (scCycB, (tmpInB, ptrB)))))
    let (_, (found, wit)) ← localCactusLoopProg (env, numC)
    if found = 1 then
      pure wit
    else do
      let (_, (bStar, _)) ← findSinkCycProg (((qPairB, qTinB), (qIsTreeB, ptrB)), qM)
      let eStar ← Memory.read (edgeMapB + bStar)
      let x ← Memory.read (hPairB + eStar + eStar + 1)
      pure (x / 2)

/-- Realization precondition for `isolatedSolveCactusProg`. -/
@[expose] def isolatedSolveCactusSafe (w : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) (s : Memory.State) : Prop :=
  let (((((hPairB, qPairB), (edgeMapB, dfsBase)), base2), ((hN, hM), (numC, qM)))) := d
  ∃ (G : Graph) (C : List (Fin G.n)) (M : MultiDigraph)
    (hMn : M.n = C.length) (hscH : (splitDigraph M).IsStronglyConnected)
    (comp : Fin (splitDigraph M).n → Fin numC)
    (heq : ∀ x y, comp x = comp y ↔ (splitGraph M).ThreeEdgeConn x y)
    (hsurj : Function.Surjective comp)
    (T : DFSTree ((quotDigraphOf (splitDigraph M) comp).toMultiGraph
      (isQuotientGraph_quotDigraphOf (hnl := splitDigraph_no_loop M) comp heq hsurj).no_loop))
    (hle_n : numC ≤ (splitDigraph M).n) (hle_m : numC ≤ (splitDigraph M).m),
    C.Nodup ∧ (∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v) ∧
    (∀ a b : Fin M.n, M.EdgeAll a b ↔
      (toDigraph G).Adj (C[a.val]'(hMn ▸ a.isLt)) (C[b.val]'(hMn ▸ b.isLt))) ∧
    (splitDigraph M).n = hN ∧ (splitDigraph M).m = hM ∧
    (quotDigraphOf (splitDigraph M) comp).m = qM ∧
    2 ≤ numC ∧ qM ≤ hM ∧
    hPairB + 2 * hM ≤ base2 ∧ qPairB + 2 * qM ≤ base2 ∧
    edgeMapB + qM ≤ base2 ∧ dfsBase + 7 * numC + qM ≤ base2 ∧
    base2 + isolatedBucketsSpace hN hM numC qM ≤ s.frontier ∧
    Memory.WellFormed w s ∧
    Fits w (s.frontier + 12 * hN + 5 * hM + 5 * qM + numC + 4) ∧
    MultiPairsAt (splitDigraph M) hPairB s.mem ∧
    MultiPairsAt (quotDigraphOf (splitDigraph M) comp) qPairB s.mem ∧
    (∀ q : Fin (quotDigraphOf (splitDigraph M) comp).m, s.mem (edgeMapB + q.val) =
      (quotEdgeMapOf (splitDigraph M) comp q).val) ∧
    (∀ v : Fin (quotDigraphOf (splitDigraph M) comp).n,
      s.mem (dfsBase + 2 * numC + v.val) = T.tin v) ∧
    (∀ e : Fin (quotDigraphOf (splitDigraph M) comp).m,
      (s.mem (dfsBase + 7 * numC + e.val) = 1 ↔ T.IsTreeEdge e) ∧
      s.mem (dfsBase + 7 * numC + e.val) ≤ 1) ∧
    (∀ q : Fin (quotDigraphOf (splitDigraph M) comp).m,
      let hQ := isQuotientGraph_quotDigraphOf (hnl := splitDigraph_no_loop M) comp heq hsurj
      s.mem (base2 + q.val) =
        (cactusCycId
          (isTwoEdgeConnected_toMultiGraph hQ.no_loop (hQ.stronglyConnected hscH))
          (hQ.threeEdgeConn_trivial hscH) T q).val) ∧
    CSRAt (adjFromPairs (splitDigraph M).n
      (vBuckPairs (splitDigraph M) comp hle_n))
      (base2 + qM + 3 * hN) (base2 + qM + 3 * hN + hN + 1) s.mem ∧
    (∀ x : Fin (splitDigraph M).n,
      s.mem (base2 + qM + 3 * hN + hN + 1 + hN + x.val) =
        (compVertsOf (splitDigraph M) comp (comp x)).idxOf x) ∧
    CSRAt (adjFromPairs (splitDigraph M).m
      (intBuckPairs (splitDigraph M) comp hle_m))
      (base2 + qM + 3 * hN + hN + 1 + hN + hN + 3 * hM)
      (base2 + qM + 3 * hN + hN + 1 + hN + hN + 3 * hM + hM + 1) s.mem ∧
    CSRAt (adjFromPairs (splitDigraph M).m
      (qOutBuckPairs (quotDigraphOf (splitDigraph M) comp) hle_m
        (quotEdgesOf_length_le _ _)))
      (base2 + qM + 3 * hN + hN + 1 + hN + hN + 3 * hM + hM + 1 + hM + 2 * qM + hM)
      (base2 + qM + 3 * hN + hN + 1 + hN + hN + 3 * hM + hM + 1 + hM + 2 * qM + hM + hM + 1)
      s.mem ∧
    CSRAt (adjFromPairs (splitDigraph M).m
      (qInBuckPairs (quotDigraphOf (splitDigraph M) comp) hle_m
        (quotEdgesOf_length_le _ _)))
      (base2 + qM + 3 * hN + hN + 1 + hN + hN + 3 * hM + hM + 1 + hM + 2 * qM + hM + hM + 1 +
        qM + 2 * qM + hM)
      (base2 + qM + 3 * hN + hN + 1 + hN + hN + 3 * hM + hM + 1 + hM + 2 * qM + hM + hM + 1 +
        qM + 2 * qM + hM + hM + 1) s.mem

private structure SolveCactusLayout (hPairB qPairB edgeMapB dfsBase base2 hN hM numC qM
    fr : ℕ) : Prop where
  hvOff : base2 + qM + hN + hN + hN = base2 + qM + 3 * hN
  hintOff : base2 + qM + hN + hN + hN + hN + 1 + hN + hN + hM + hM + hM =
    base2 + qM + 3 * hN + hN + 1 + hN + hN + 3 * hM
  hqoOff : base2 + qM + hN + hN + hN + hN + 1 + hN + hN + hM + hM + hM + hM + 1 + hM +
      qM + qM + hM =
    base2 + qM + 3 * hN + hN + 1 + hN + hN + 3 * hM + hM + 1 + hM + 2 * qM + hM
  hqiOff : base2 + qM + hN + hN + hN + hN + 1 + hN + hN + hM + hM + hM + hM + 1 + hM +
      qM + qM + hM + hM + 1 + qM + qM + qM + hM =
    base2 + qM + 3 * hN + hN + 1 + hN + hN + 3 * hM + hM + 1 + hM + 2 * qM + hM + hM + 1 +
      qM + 2 * qM + hM
  hd_ro_tmp :
    let vOffB := base2 + qM + hN + hN + hN
    let vElemB := vOffB + hN + 1
    let locIdB := vElemB + hN
    let intOffB := locIdB + hN + hM + hM + hM
    let intElemB := intOffB + hM + 1
    let qOutOffB := intElemB + hM + qM + qM + hM
    let qOutElemB := qOutOffB + hM + 1
    let qInOffB := qOutElemB + qM + qM + qM + hM
    let qInElemB := qInOffB + hM + 1
    let tmpInB := qInElemB + qM
    max (max (max (vOffB + hN + 1) (vElemB + hN))
        (max (intOffB + hM + 1) (intElemB + hM)))
      (max (max (qOutOffB + hM + 1) (qOutElemB + qM))
        (max (qInOffB + hM + 1) (qInElemB + qM))) ≤ tmpInB
  hd_aux_tmp :
    let vOffB := base2 + qM + hN + hN + hN
    let vElemB := vOffB + hN + 1
    let locIdB := vElemB + hN
    let intOffB := locIdB + hN + hM + hM + hM
    let intElemB := intOffB + hM + 1
    let qOutOffB := intElemB + hM + qM + qM + hM
    let qOutElemB := qOutOffB + hM + 1
    let qInOffB := qOutElemB + qM + qM + qM + hM
    let qInElemB := qInOffB + hM + 1
    let tmpInB := qInElemB + qM
    max (max (hPairB + 2 * hM) (locIdB + hN))
      (max (base2 + qM) (edgeMapB + qM)) ≤ tmpInB
  hd_tmp_lp :
    let tmpInB := base2 + qM + hN + hN + hN + hN + 1 + hN + hN + hM + hM + hM + hM + 1 + hM +
      qM + qM + hM + hM + 1 + qM + qM + qM + hM + hM + 1 + qM
    tmpInB + qM ≤ tmpInB + qM
  hd_lp_sc :
    let locPairB := base2 + qM + hN + hN + hN + hN + 1 + hN + hN + hM + hM + hM + hM + 1 + hM +
      qM + qM + hM + hM + 1 + qM + qM + qM + hM + hM + 1 + qM + qM
    locPairB + 2 * (hM + qM) ≤ locPairB + hM + hM + qM + qM
  hd_sc_lf :
    let scCycB := base2 + qM + hN + hN + hN + hN + 1 + hN + hN + hM + hM + hM + hM + 1 + hM +
      qM + qM + hM + hM + 1 + qM + qM + qM + hM + hM + 1 + qM + qM + hM + hM + qM + qM
    scCycB + qM ≤ scCycB + qM
  hd_lf_ptr :
    let locFbB := base2 + qM + hN + hN + hN + hN + 1 + hN + hN + hM + hM + hM + hM + 1 + hM +
      qM + qM + hM + hM + 1 + qM + qM + qM + hM + hM + 1 + qM + qM + hM + hM + qM + qM + qM
    locFbB + (hM + qM) ≤ locFbB + hM + qM
  hptr_fr :
    base2 + qM + hN + hN + hN + hN + 1 + hN + hN + hM + hM + hM + hM + 1 + hM +
      qM + qM + hM + hM + 1 + qM + qM + qM + hM + hM + 1 + qM + qM + hM + hM + qM + qM + qM +
      hM + qM + numC ≤ fr
  hbase_le_tmp :
    base2 ≤ base2 + qM + hN + hN + hN + hN + 1 + hN + hN + hM + hM + hM + hM + 1 + hM +
      qM + qM + hM + hM + 1 + qM + qM + qM + hM + hM + 1 + qM
  hbase_le_fr : base2 ≤ fr
  hfind_fit :
    let qTinB := dfsBase + numC + numC
    let qIsTreeB := dfsBase + numC + numC + numC + numC + numC + numC + numC
    let ptrB := base2 + qM + hN + hN + hN + hN + 1 + hN + hN + hM + hM + hM + hM + 1 + hM +
      qM + qM + hM + hM + 1 + qM + qM + qM + hM + hM + 1 + qM + qM + hM + hM + qM + qM + qM +
      hM + qM
    max (max (qPairB + 2 * qM + 1) (qTinB + numC + 1))
      (max (qIsTreeB + qM + 1) (ptrB + numC + 1)) ≤ fr + 12 * hN + 5 * hM + 5 * qM + numC + 4
  hqp_fr : qPairB + 2 * qM ≤ fr
  hqtin_fr : dfsBase + numC + numC + numC ≤ fr
  hqit_fr : dfsBase + numC + numC + numC + numC + numC + numC + numC + qM ≤ fr
  hqtin_eq : dfsBase + numC + numC = dfsBase + 2 * numC
  hqit_eq : dfsBase + numC + numC + numC + numC + numC + numC + numC = dfsBase + 7 * numC

private theorem solveCactus_layout {hPairB qPairB edgeMapB dfsBase base2 hN hM numC qM fr : ℕ}
    (h1_b : hPairB + 2 * hM ≤ base2) (h2_b : qPairB + 2 * qM ≤ base2)
    (h3_b : edgeMapB + qM ≤ base2) (h4_b : dfsBase + 7 * numC + qM ≤ base2)
    (hfr : base2 + isolatedBucketsSpace hN hM numC qM ≤ fr) :
    SolveCactusLayout hPairB qPairB edgeMapB dfsBase base2 hN hM numC qM fr := by
  simp only [isolatedBucketsSpace_eq] at hfr
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, le_rfl, by omega, le_rfl, by omega,
    by omega, by omega, by omega, ?_, by omega, by omega, by omega, by omega, by omega⟩
  · dsimp only; exact max_le (max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega)))
      (max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega)))
  · dsimp only; exact max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega))
  · dsimp only; exact max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega))

private theorem isolatedSolveCactus_internal {G : Graph} {C : List (Fin G.n)}
    (hC_nd : C.Nodup) (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    {M : MultiDigraph} (hMn : M.n = C.length)
    (hM_adj : ∀ a b : Fin M.n,
      M.EdgeAll a b ↔ (toDigraph G).Adj (C[a.val]'(hMn ▸ a.isLt)) (C[b.val]'(hMn ▸ b.isLt)))
    (hscH : (splitDigraph M).IsStronglyConnected)
    {numC : ℕ} (comp : Fin (splitDigraph M).n → Fin numC)
    (heq : ∀ x y, comp x = comp y ↔ (splitGraph M).ThreeEdgeConn x y)
    (hsurj : Function.Surjective comp)
    (T : DFSTree ((quotDigraphOf (splitDigraph M) comp).toMultiGraph
      (isQuotientGraph_quotDigraphOf (hnl := splitDigraph_no_loop M) comp heq hsurj).no_loop))
    (h2num : 2 ≤ numC) (hle_n : numC ≤ (splitDigraph M).n) (hle_m : numC ≤ (splitDigraph M).m)
    {w hPairB qPairB edgeMapB dfsBase base2 : ℕ} {s : Memory.State}
    (h1_b : hPairB + 2 * (splitDigraph M).m ≤ base2)
    (h2_b : qPairB + 2 * (quotDigraphOf (splitDigraph M) comp).m ≤ base2)
    (h3_b : edgeMapB + (quotDigraphOf (splitDigraph M) comp).m ≤ base2)
    (h4_b : dfsBase + 7 * numC + (quotDigraphOf (splitDigraph M) comp).m ≤ base2)
    (hfr : base2 + isolatedBucketsSpace (splitDigraph M).n (splitDigraph M).m numC
      (quotDigraphOf (splitDigraph M) comp).m ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hfit : Fits w (s.frontier + 12 * (splitDigraph M).n + 5 * (splitDigraph M).m +
      5 * (quotDigraphOf (splitDigraph M) comp).m + numC + 4))
    (hhp : MultiPairsAt (splitDigraph M) hPairB s.mem)
    (hqp : MultiPairsAt (quotDigraphOf (splitDigraph M) comp) qPairB s.mem)
    (hem : ∀ q : Fin (quotDigraphOf (splitDigraph M) comp).m,
      s.mem (edgeMapB + q.val) = (quotEdgeMapOf (splitDigraph M) comp q).val)
    (htin : ∀ v : Fin (quotDigraphOf (splitDigraph M) comp).n,
      s.mem (dfsBase + 2 * numC + v.val) = T.tin v)
    (hit : ∀ e : Fin (quotDigraphOf (splitDigraph M) comp).m,
      (s.mem (dfsBase + 7 * numC + e.val) = 1 ↔ T.IsTreeEdge e) ∧
      s.mem (dfsBase + 7 * numC + e.val) ≤ 1)
    (hcyc : ∀ q : Fin (quotDigraphOf (splitDigraph M) comp).m,
      let hQ := isQuotientGraph_quotDigraphOf (hnl := splitDigraph_no_loop M) comp heq hsurj
      s.mem (base2 + q.val) =
        (cactusCycId
          (isTwoEdgeConnected_toMultiGraph hQ.no_loop (hQ.stronglyConnected hscH))
          (hQ.threeEdgeConn_trivial hscH) T q).val)
    (hcsrV : CSRAt (adjFromPairs (splitDigraph M).n (vBuckPairs (splitDigraph M) comp hle_n))
      (base2 + (quotDigraphOf (splitDigraph M) comp).m + 3 * (splitDigraph M).n)
      (base2 + (quotDigraphOf (splitDigraph M) comp).m + 3 * (splitDigraph M).n +
        (splitDigraph M).n + 1) s.mem)
    (hloc : ∀ x : Fin (splitDigraph M).n,
      s.mem (base2 + (quotDigraphOf (splitDigraph M) comp).m + 3 * (splitDigraph M).n +
        (splitDigraph M).n + 1 + (splitDigraph M).n + x.val) =
        (compVertsOf (splitDigraph M) comp (comp x)).idxOf x)
    (hcsrI : CSRAt (adjFromPairs (splitDigraph M).m (intBuckPairs (splitDigraph M) comp hle_m))
      (base2 + (quotDigraphOf (splitDigraph M) comp).m + 3 * (splitDigraph M).n +
        (splitDigraph M).n + 1 + (splitDigraph M).n + (splitDigraph M).n + 3 * (splitDigraph M).m)
      (base2 + (quotDigraphOf (splitDigraph M) comp).m + 3 * (splitDigraph M).n +
        (splitDigraph M).n + 1 + (splitDigraph M).n + (splitDigraph M).n + 3 * (splitDigraph M).m +
        (splitDigraph M).m + 1) s.mem)
    (hcsrO : CSRAt (adjFromPairs (splitDigraph M).m
      (qOutBuckPairs (quotDigraphOf (splitDigraph M) comp) hle_m
        (quotEdgesOf_length_le _ _)))
      (base2 + (quotDigraphOf (splitDigraph M) comp).m + 3 * (splitDigraph M).n +
        (splitDigraph M).n + 1 + (splitDigraph M).n + (splitDigraph M).n + 3 * (splitDigraph M).m +
        (splitDigraph M).m + 1 + (splitDigraph M).m + 2 * (quotDigraphOf (splitDigraph M) comp).m +
        (splitDigraph M).m)
      (base2 + (quotDigraphOf (splitDigraph M) comp).m + 3 * (splitDigraph M).n +
        (splitDigraph M).n + 1 + (splitDigraph M).n + (splitDigraph M).n + 3 * (splitDigraph M).m +
        (splitDigraph M).m + 1 + (splitDigraph M).m + 2 * (quotDigraphOf (splitDigraph M) comp).m +
        (splitDigraph M).m + (splitDigraph M).m + 1) s.mem)
    (hcsrIn : CSRAt (adjFromPairs (splitDigraph M).m
      (qInBuckPairs (quotDigraphOf (splitDigraph M) comp) hle_m
        (quotEdgesOf_length_le _ _)))
      (base2 + (quotDigraphOf (splitDigraph M) comp).m + 3 * (splitDigraph M).n +
        (splitDigraph M).n + 1 + (splitDigraph M).n + (splitDigraph M).n + 3 * (splitDigraph M).m +
        (splitDigraph M).m + 1 + (splitDigraph M).m + 2 * (quotDigraphOf (splitDigraph M) comp).m +
        (splitDigraph M).m + (splitDigraph M).m + 1 + (quotDigraphOf (splitDigraph M) comp).m +
        2 * (quotDigraphOf (splitDigraph M) comp).m + (splitDigraph M).m)
      (base2 + (quotDigraphOf (splitDigraph M) comp).m + 3 * (splitDigraph M).n +
        (splitDigraph M).n + 1 + (splitDigraph M).n + (splitDigraph M).n + 3 * (splitDigraph M).m +
        (splitDigraph M).m + 1 + (splitDigraph M).m + 2 * (quotDigraphOf (splitDigraph M) comp).m +
        (splitDigraph M).m + (splitDigraph M).m + 1 + (quotDigraphOf (splitDigraph M) comp).m +
        2 * (quotDigraphOf (splitDigraph M) comp).m + (splitDigraph M).m + (splitDigraph M).m + 1)
      s.mem) :
    let H_dir := splitDigraph M
    let Q_dir := quotDigraphOf H_dir comp
    let hN := H_dir.n; let hM := H_dir.m; let qM := Q_dir.m
    let qTinB := dfsBase + numC + numC
    let qIsTreeB := dfsBase + numC + numC + numC + numC + numC + numC + numC
    let cycIdB := base2
    let vOffB := cycIdB + qM + hN + hN + hN
    let vElemB := vOffB + hN + 1
    let locIdB := vElemB + hN
    let intOffB := locIdB + hN + hM + hM + hM
    let intElemB := intOffB + hM + 1
    let qOutOffB := intElemB + hM + qM + qM + hM
    let qOutElemB := qOutOffB + hM + 1
    let qInOffB := qOutElemB + qM + qM + qM + hM
    let qInElemB := qInOffB + hM + 1
    let tmpInB := qInElemB + qM
    let locPairB := tmpInB + qM
    let scCycB := locPairB + hM + hM + qM + qM
    let locFbB := scCycB + qM
    let ptrB := locFbB + hM + qM
    let env : LocalCactusEnv :=
      ((((vOffB, vElemB), (intOffB, intElemB)), ((qOutOffB, qOutElemB), (qInOffB, qInElemB))),
       (((hPairB, locIdB), (cycIdB, edgeMapB)), ((locPairB, locFbB), (scCycB, (tmpInB, ptrB)))))
    let p1 := localCactusLoopProg (env, numC)
    let r1 := (Memory.spec 0).clientResult s p1
    let s1 := (Memory.spec 0).clientState s p1
    let p2 := findSinkCycProg (((qPairB, qTinB), (qIsTreeB, ptrB)), qM)
    let bStar := ((Memory.spec 0).clientResult s1 p2).2.1
    let eStar := ((Memory.spec 0).clientState s1 p2).mem (edgeMapB + bStar)
    let prog := isolatedSolveCactusProg
      (((((hPairB, qPairB), (edgeMapB, dfsBase)), base2), ((hN, hM), (numC, qM))))
    let res := (Memory.spec 0).clientResult s prog
    let t := (Memory.spec 0).clientState s prog
    iterationSafe localCactusStep localCactusSafe w env numC (0, (0, 0)) s ∧
    (r1.2.1 ≠ 1 →
      iterationSafe findSinkCycStep findSinkCycSafe w
        ((qPairB, qTinB), (qIsTreeB, ptrB)) qM (0, (0, 0)) s1 ∧
      Fits w (edgeMapB + bStar) ∧
      Fits w (hPairB + eStar + eStar + 1)) ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 41 * hN + 37 * hM + 52 * qM + 13 * numC + 2 ∧
    s.frontier ≤ t.frontier ∧
    t.frontier ≤ s.frontier + 12 * hN + 4 * hM + 4 * qM + numC ∧
    (∃ hr : res < C.length, IsNotInteriorWitness G C ⟨res, hr⟩) ∧
    (∀ a < base2, t.mem a = s.mem a) := by
  let H_dir := splitDigraph M
  let Q_dir := quotDigraphOf H_dir comp
  let hQ := isQuotientGraph_quotDigraphOf (hnl := splitDigraph_no_loop M) comp heq hsurj
  have hscQ : Q_dir.IsStronglyConnected := hQ.stronglyConnected hscH
  have h2Q : (Q_dir.toMultiGraph hQ.no_loop).IsTwoEdgeConnected :=
    isTwoEdgeConnected_toMultiGraph hQ.no_loop hscQ
  have htriv : ∀ x y, (Q_dir.toMultiGraph hQ.no_loop).ThreeEdgeConn x y → x = y :=
    hQ.threeEdgeConn_trivial hscH
  have hqM_le : Q_dir.m ≤ H_dir.m := quotEdgesOf_length_le H_dir comp
  let hN := H_dir.n; let hM := H_dir.m; let qM := Q_dir.m
  have hhN : H_dir.n = (splitDigraph M).n := rfl
  have hhM : H_dir.m = (splitDigraph M).m := rfl
  have hqM : Q_dir.m = (quotDigraphOf (splitDigraph M) comp).m := rfl
  have hQm_eq : (Q_dir.toMultiGraph hQ.no_loop).m = (quotDigraphOf (splitDigraph M) comp).m := rfl
  have hQn_eq : (Q_dir.toMultiGraph hQ.no_loop).n = numC := rfl
  set qTinB := dfsBase + numC + numC
  set qIsTreeB := dfsBase + numC + numC + numC + numC + numC + numC + numC
  let cycIdB := base2
  set vOffB := cycIdB + qM + hN + hN + hN
  set vElemB := vOffB + hN + 1
  set locIdB := vElemB + hN
  set intOffB := locIdB + hN + hM + hM + hM
  set intElemB := intOffB + hM + 1
  set qOutOffB := intElemB + hM + qM + qM + hM
  set qOutElemB := qOutOffB + hM + 1
  set qInOffB := qOutElemB + qM + qM + qM + hM
  set qInElemB := qInOffB + hM + 1
  set tmpInB := qInElemB + qM
  set locPairB := tmpInB + qM
  set scCycB := locPairB + hM + hM + qM + qM
  set locFbB := scCycB + qM
  set ptrB := locFbB + hM + qM
  set env : LocalCactusEnv :=
    ((((vOffB, vElemB), (intOffB, intElemB)), ((qOutOffB, qOutElemB), (qInOffB, qInElemB))),
     (((hPairB, locIdB), (cycIdB, edgeMapB)), ((locPairB, locFbB), (scCycB, (tmpInB, ptrB)))))
  have hlay := solveCactus_layout h1_b h2_b h3_b h4_b hfr
  have hvOff_eq : vOffB = base2 + qM + 3 * hN := hlay.hvOff
  have hintOff_eq : intOffB = base2 + qM + 3 * hN + hN + 1 + hN + hN + 3 * hM := hlay.hintOff
  have hqoOff_eq : qOutOffB = base2 + qM + 3 * hN + hN + 1 + hN + hN + 3 * hM + hM + 1 +
      hM + 2 * qM + hM := hlay.hqoOff
  have hqiOff_eq : qInOffB = base2 + qM + 3 * hN + hN + 1 + hN + hN + 3 * hM + hM + 1 +
      hM + 2 * qM + hM + hM + 1 + qM + 2 * qM + hM := hlay.hqiOff
  have h1 := localCactusLoop_spec hC_nd hMn hM_adj hscH hQ T h2num hle_n hle_m hqM_le
    (w := w) (vOffB := vOffB) (vElemB := vElemB) (intOffB := intOffB) (intElemB := intElemB)
    (qOutOffB := qOutOffB) (qOutElemB := qOutElemB) (qInOffB := qInOffB) (qInElemB := qInElemB)
    (hPairB := hPairB) (locIdB := locIdB) (cycIdB := cycIdB) (edgeMapB := edgeMapB)
    (locPairB := locPairB) (locFbB := locFbB) (scCycB := scCycB) (tmpInB := tmpInB) (ptrB := ptrB)
    hlay.hd_ro_tmp hlay.hd_aux_tmp hlay.hd_tmp_lp hlay.hd_lp_sc hlay.hd_sc_lf hlay.hd_lf_ptr
    hwf hlay.hptr_fr hfit
    (by dsimp only [vElemB]; rw [hvOff_eq]; exact hcsrV)
    (by dsimp only [intElemB]; rw [hintOff_eq]; exact hcsrI)
    (by dsimp only [qOutElemB]; rw [hqoOff_eq]; exact hcsrO)
    (by dsimp only [qInElemB]; rw [hqiOff_eq]; exact hcsrIn)
    hhp (by dsimp only [locIdB, vElemB]; rw [hvOff_eq]; exact hloc) hcyc hem
  set p1 := localCactusLoopProg (env, numC)
  set r1 := (Memory.spec 0).clientResult s p1
  set s1 := (Memory.spec 0).clientState s p1
  set p2 := findSinkCycProg (((qPairB, qTinB), (qIsTreeB, ptrB)), qM)
  set bStar := ((Memory.spec 0).clientResult s1 p2).2.1
  have hmc1 : memoryCost p1 s ≤ 41 * hN + 37 * hM + 46 * qM + 13 * numC := h1.2.2.1
  have hfr1 : s.frontier ≤ s1.frontier := h1.2.2.2.1
  have hfr1_hi : s1.frontier ≤ s.frontier + 12 * hN + 4 * hM + 4 * qM + numC := h1.2.2.2.2.1
  set tailProg : Memory.Prog ℕ :=
    if r1.2.1 = 1 then pure r1.2.2
    else do
      let (_, (bS, _)) ← p2
      let eS ← Memory.read (edgeMapB + bS)
      let x ← Memory.read (hPairB + eS + eS + 1)
      pure (x / 2)
  have hst_eq : (Memory.spec 0).clientState s
      (isolatedSolveCactusProg
        (((((hPairB, qPairB), (edgeMapB, dfsBase)), base2), ((hN, hM), (numC, qM))))) =
      (Memory.spec 0).clientState s1 tailProg := by
    dsimp only [isolatedSolveCactusProg]; rw [clientState_bind]
  have hres_eq : (Memory.spec 0).clientResult s
      (isolatedSolveCactusProg
        (((((hPairB, qPairB), (edgeMapB, dfsBase)), base2), ((hN, hM), (numC, qM))))) =
      (Memory.spec 0).clientResult s1 tailProg := by
    dsimp only [isolatedSolveCactusProg]; rw [clientResult_bind]
  have hbase_lt_tmp : base2 ≤ tmpInB := hlay.hbase_le_tmp
  have hbase_le_fr : base2 ≤ s.frontier := hlay.hbase_le_fr
  have hs1_lt : ∀ a < base2, s1.mem a = s.mem a := fun a ha =>
    h1.2.2.2.2.2.2 a (lt_of_lt_of_le ha hbase_lt_tmp)
  rcases h1.2.2.2.2.2.1 with ⟨hf1, hwit⟩ | ⟨hf0, ptr, hptr_m, hptr_fb⟩
  · have hf1' : r1.2.1 = 1 := hf1
    have htp : tailProg = pure r1.2.2 := by dsimp only [tailProg]; exact ite_eq_left hf1'
    refine ⟨h1.1, fun hne => absurd hf1' hne, ?_, ?_,
      by rw [hst_eq, htp, clientState_pure]; exact hfr1,
      by rw [hst_eq, htp, clientState_pure]; exact hfr1_hi,
      by rw [hres_eq, htp, clientResult_pure]; exact hwit,
      fun a ha => by rw [hst_eq, htp, clientState_pure]; exact hs1_lt a ha⟩
    · dsimp only [isolatedSolveCactusProg]
      exact validHistory_bind_step h1.2.1 (by
        change (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1 tailProg)
        rw [htp]; exact validHistory_pure _ _ _)
    · dsimp only [isolatedSolveCactusProg]
      rw [memoryCost_bind']
      change memoryCost p1 s + memoryCost tailProg s1 ≤ _
      rw [htp, memoryCost_pure]; omega
  · have hf0' : r1.2.1 = 0 := hf0
    have hne1 : r1.2.1 ≠ 1 := by omega
    have hptr_m' : ∀ i : Fin Q_dir.n, s1.mem (ptrB + i.val) = (ptr i).val := hptr_m
    have htp : tailProg = (do
        let (_, (bS, _)) ← p2
        let eS ← Memory.read (edgeMapB + bS)
        let x ← Memory.read (hPairB + eS + eS + 1)
        pure (x / 2)) := by dsimp only [tailProg]; exact ite_eq_right hne1
    have hptr_nt : ∀ i : Fin Q_dir.n, ¬T.IsTreeEdge (ptr i) := fun i => by
      obtain ⟨a, ha, _⟩ := hptr_fb i
      exact ((localDigraphSpec_of hQ hscH T i).shortcut_spec a (ptr i) ha).1
    have hptr_inc : ∀ i : Fin Q_dir.n, i ∈ cactusCycVerts h2Q htriv T (ptr i) := fun i => by
      obtain ⟨a, ha, _⟩ := hptr_fb i
      obtain ⟨_, qo, _, _, hco, _, hsrc, _⟩ :=
        (localDigraphSpec_of hQ hscH T i).shortcut_spec a (ptr i) ha
      have hso : Q_dir.src qo = i := by
        rw [hQ.src_eq, ← hsrc]
        exact ((localDigraphSpec_of hQ hscH T i).vMap_range _).mpr ⟨_, rfl⟩
      exact hco ▸ mem_cactusCycVerts_of_inc h2Q htriv T qo i (Or.inl hso)
    have h2 := findSinkCyc_spec h2Q htriv T ptr hptr_nt hptr_inc
      (w := w) (qPairB := qPairB) (qTinB := qTinB) (qIsTreeB := qIsTreeB) (ptrB := ptrB)
      (hfit.of_le hlay.hfind_fit) (s := s1)
      (le_trans hlay.hqp_fr hfr1) (le_trans hlay.hqtin_fr hfr1)
      (le_trans hlay.hqit_fr hfr1) (le_trans hlay.hptr_fr hfr1)
      (fun q => by rw [hs1_lt _ (by have := q.isLt; omega), hs1_lt _ (by have := q.isLt; omega)]
                   exact hqp q)
      (fun v => by
        have ha : qTinB + v.val = dfsBase + 2 * numC + v.val := by
          dsimp only [qTinB]; rw [hlay.hqtin_eq]
        rw [ha, hs1_lt _ (by have := v.isLt; omega)]; exact htin v)
      (fun e => by
        have ha : qIsTreeB + e.val = dfsBase + 7 * numC + e.val := by
          dsimp only [qIsTreeB]; rw [hlay.hqit_eq]
        rw [ha, hs1_lt _ (by have := e.isLt; omega)]; exact hit e)
      hptr_m'
    have hmc2 : memoryCost p2 s1 ≤ 6 * qM := h2.2.2.1
    have hst2 : (Memory.spec 0).clientState s1 p2 = s1 := h2.2.2.2.1
    obtain ⟨b_star, hb_eq, hb_nt, hsink⟩ := h2.2.2.2.2
    have hb_eq' : bStar = b_star.val := hb_eq
    have he_m : s1.mem (edgeMapB + bStar) = (quotEdgeMapOf H_dir comp b_star).val := by
      rw [hb_eq', hs1_lt _ (by have := b_star.isLt; omega)]; exact hem b_star
    set e_star := quotEdgeMapOf H_dir comp b_star
    have hx_m : s1.mem (hPairB + e_star.val + e_star.val + 1) = (H_dir.dst e_star).val := by
      rw [hs1_lt _ (by have := e_star.isLt; omega)]; exact (hhp e_star).2
    have hwit_sink := isNotInteriorWitness_of_sink_cycle hC_nd hC_scc hMn hM_adj hscH hQ T
      (localDigraphOf hQ hscH T) (localDigraphSpec_of hQ hscH T) ptr hptr_fb hb_nt hsink
    have hres_tail : (Memory.spec 0).clientResult s1 tailProg = (H_dir.dst e_star).val / 2 := by
      rw [htp, clientResult_bind, hst2, clientResult_bind_read, he_m,
        clientResult_bind_read, hx_m, clientResult_pure]
    have hst_tail : (Memory.spec 0).clientState s1 tailProg = s1 := by
      rw [htp, clientState_bind, hst2, clientState_bind_read, he_m,
        clientState_bind_read, hx_m, clientState_pure]
    have hvh_tail : (Memory.spec w).ValidHistory s1
        ((Memory.spec w).clientHistory s1 tailProg) := by
      rw [htp]
      refine validHistory_bind_step h2.2.1 ?_
      rw [hst2]
      refine validHistory_read_bind
        (by change edgeMapB + bStar < s1.frontier; rw [hb_eq']; have := b_star.isLt; omega) ?_
      rw [he_m]
      exact validHistory_read_bind (by have := e_star.isLt; omega) (validHistory_pure _ _ _)
    have hmc_tail : memoryCost tailProg s1 ≤ 6 * qM + 2 := by
      rw [htp, memoryCost_bind', hst2, memoryCost_bind', memoryCost_read,
        clientResult_read, clientState_read, he_m, memoryCost_bind', memoryCost_read,
        clientResult_read, clientState_read, hx_m, memoryCost_pure]
      omega
    have hfe_fit : Fits w (hPairB + ((Memory.spec 0).clientState s1 p2).mem (edgeMapB + bStar) +
        ((Memory.spec 0).clientState s1 p2).mem (edgeMapB + bStar) + 1) := by
      rw [hst2, he_m]; exact hfit.of_le (by have := e_star.isLt; omega)
    refine ⟨h1.1, fun _ => ⟨h2.1,
        hfit.of_le (by change edgeMapB + bStar ≤ _; rw [hb_eq']; have := b_star.isLt; omega),
        hfe_fit⟩,
      ?_, ?_, by rw [hst_eq, hst_tail]; exact hfr1,
      by rw [hst_eq, hst_tail]; exact hfr1_hi,
      by rw [hres_eq, hres_tail]; exact ⟨_, hwit_sink⟩,
      fun a ha => by rw [hst_eq, hst_tail]; exact hs1_lt a ha⟩
    · dsimp only [isolatedSolveCactusProg]
      exact validHistory_bind_step h1.2.1 hvh_tail
    · dsimp only [isolatedSolveCactusProg]
      rw [memoryCost_bind']
      change memoryCost p1 s + memoryCost tailProg s1 ≤ _; omega

/-- Exact-basis realization certificate for `isolatedSolveCactusProg`. -/
theorem isolatedSolveCactusProg_realizes :
    Realizes .exact isolatedSolveCactusProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ)) isolatedSolveCactusSafe (fun _ _ => 0) := by
  unfold isolatedSolveCactusProg
  realize [localCactusLoopProg_realizes, findSinkCycProg_realizes]
  all_goals (
    rcases d with ⟨⟨⟨⟨hB, qpB⟩, ⟨emB, dB⟩⟩, b2⟩, ⟨⟨hN, hM⟩, ⟨numC, qM⟩⟩⟩
    dsimp only [isolatedSolveCactusSafe] at h ⊢
    obtain ⟨G, C, M, hMn, hscH, comp, heq, hsurj, T, hlen, hlem, hCnd, hCscc, hMadj,
      rfl, rfl, rfl, h2n, _, h1b, h2b, h3b, h4b, hfr, hwf, hfit,
      hhp, hqp, hem, htin, hit, hcyc, hcsrV, hloc, hcsrI, hcsrO, hcsrIn⟩ := h
    first
    | exact (by decide : (2 : ℕ) ≠ 0)
    | exact hfit.of_le (by
        clear hCnd hCscc hMadj hscH heq hsurj T hhp hqp hem htin hit hcyc hcsrV hloc hcsrI
          hcsrO hcsrIn
        simp only [isolatedBucketsSpace_eq] at hfr; omega)
    | (have hi := isolatedSolveCactus_internal hCnd hCscc hMn hMadj hscH comp heq hsurj T
         h2n hlen hlem h1b h2b h3b h4b hfr hwf hfit hhp hqp hem htin hit hcyc
         hcsrV hloc hcsrI hcsrO hcsrIn
       first
       | exact hi.1
       | exact (hi.2.1 (by assumption)).1
       | exact (hi.2.1 (by assumption)).2.1
       | exact (hi.2.1 (by assumption)).2.2))

/-- Full specification of `isolatedSolveCactusProg`. -/
theorem isolatedSolveCactusProg_spec {G : Graph} {C : List (Fin G.n)}
    (hC_nd : C.Nodup) (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    {M : MultiDigraph} (hMn : M.n = C.length)
    (hM_adj : ∀ a b : Fin M.n,
      M.EdgeAll a b ↔ (toDigraph G).Adj (C[a.val]'(hMn ▸ a.isLt)) (C[b.val]'(hMn ▸ b.isLt)))
    (hscH : (splitDigraph M).IsStronglyConnected)
    {numC : ℕ} (comp : Fin (splitDigraph M).n → Fin numC)
    (heq : ∀ x y, comp x = comp y ↔ (splitGraph M).ThreeEdgeConn x y)
    (hsurj : Function.Surjective comp)
    (T : DFSTree ((quotDigraphOf (splitDigraph M) comp).toMultiGraph
      (isQuotientGraph_quotDigraphOf (hnl := splitDigraph_no_loop M) comp heq hsurj).no_loop))
    (h2num : 2 ≤ numC) (hle_n : numC ≤ (splitDigraph M).n) (hle_m : numC ≤ (splitDigraph M).m)
    {w hPairB qPairB edgeMapB dfsBase base2 : ℕ} {s : Memory.State}
    (h1_b : hPairB + 2 * (splitDigraph M).m ≤ base2)
    (h2_b : qPairB + 2 * (quotDigraphOf (splitDigraph M) comp).m ≤ base2)
    (h3_b : edgeMapB + (quotDigraphOf (splitDigraph M) comp).m ≤ base2)
    (h4_b : dfsBase + 7 * numC + (quotDigraphOf (splitDigraph M) comp).m ≤ base2)
    (hfr : base2 + isolatedBucketsSpace (splitDigraph M).n (splitDigraph M).m numC
      (quotDigraphOf (splitDigraph M) comp).m ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hfit : Fits w (s.frontier + 12 * (splitDigraph M).n + 5 * (splitDigraph M).m +
      5 * (quotDigraphOf (splitDigraph M) comp).m + numC + 4))
    (hhp : MultiPairsAt (splitDigraph M) hPairB s.mem)
    (hqp : MultiPairsAt (quotDigraphOf (splitDigraph M) comp) qPairB s.mem)
    (hem : ∀ q : Fin (quotDigraphOf (splitDigraph M) comp).m,
      s.mem (edgeMapB + q.val) = (quotEdgeMapOf (splitDigraph M) comp q).val)
    (htin : ∀ v : Fin (quotDigraphOf (splitDigraph M) comp).n,
      s.mem (dfsBase + 2 * numC + v.val) = T.tin v)
    (hit : ∀ e : Fin (quotDigraphOf (splitDigraph M) comp).m,
      (s.mem (dfsBase + 7 * numC + e.val) = 1 ↔ T.IsTreeEdge e) ∧
      s.mem (dfsBase + 7 * numC + e.val) ≤ 1)
    (hcyc : ∀ q : Fin (quotDigraphOf (splitDigraph M) comp).m,
      let hQ := isQuotientGraph_quotDigraphOf (hnl := splitDigraph_no_loop M) comp heq hsurj
      s.mem (base2 + q.val) =
        (cactusCycId
          (isTwoEdgeConnected_toMultiGraph hQ.no_loop (hQ.stronglyConnected hscH))
          (hQ.threeEdgeConn_trivial hscH) T q).val)
    (hcsrV : CSRAt (adjFromPairs (splitDigraph M).n (vBuckPairs (splitDigraph M) comp hle_n))
      (base2 + (quotDigraphOf (splitDigraph M) comp).m + 3 * (splitDigraph M).n)
      (base2 + (quotDigraphOf (splitDigraph M) comp).m + 3 * (splitDigraph M).n +
        (splitDigraph M).n + 1) s.mem)
    (hloc : ∀ x : Fin (splitDigraph M).n,
      s.mem (base2 + (quotDigraphOf (splitDigraph M) comp).m + 3 * (splitDigraph M).n +
        (splitDigraph M).n + 1 + (splitDigraph M).n + x.val) =
        (compVertsOf (splitDigraph M) comp (comp x)).idxOf x)
    (hcsrI : CSRAt (adjFromPairs (splitDigraph M).m (intBuckPairs (splitDigraph M) comp hle_m))
      (base2 + (quotDigraphOf (splitDigraph M) comp).m + 3 * (splitDigraph M).n +
        (splitDigraph M).n + 1 + (splitDigraph M).n + (splitDigraph M).n + 3 * (splitDigraph M).m)
      (base2 + (quotDigraphOf (splitDigraph M) comp).m + 3 * (splitDigraph M).n +
        (splitDigraph M).n + 1 + (splitDigraph M).n + (splitDigraph M).n + 3 * (splitDigraph M).m +
        (splitDigraph M).m + 1) s.mem)
    (hcsrO : CSRAt (adjFromPairs (splitDigraph M).m
      (qOutBuckPairs (quotDigraphOf (splitDigraph M) comp) hle_m
        (quotEdgesOf_length_le _ _)))
      (base2 + (quotDigraphOf (splitDigraph M) comp).m + 3 * (splitDigraph M).n +
        (splitDigraph M).n + 1 + (splitDigraph M).n + (splitDigraph M).n + 3 * (splitDigraph M).m +
        (splitDigraph M).m + 1 + (splitDigraph M).m + 2 * (quotDigraphOf (splitDigraph M) comp).m +
        (splitDigraph M).m)
      (base2 + (quotDigraphOf (splitDigraph M) comp).m + 3 * (splitDigraph M).n +
        (splitDigraph M).n + 1 + (splitDigraph M).n + (splitDigraph M).n + 3 * (splitDigraph M).m +
        (splitDigraph M).m + 1 + (splitDigraph M).m + 2 * (quotDigraphOf (splitDigraph M) comp).m +
        (splitDigraph M).m + (splitDigraph M).m + 1) s.mem)
    (hcsrIn : CSRAt (adjFromPairs (splitDigraph M).m
      (qInBuckPairs (quotDigraphOf (splitDigraph M) comp) hle_m
        (quotEdgesOf_length_le _ _)))
      (base2 + (quotDigraphOf (splitDigraph M) comp).m + 3 * (splitDigraph M).n +
        (splitDigraph M).n + 1 + (splitDigraph M).n + (splitDigraph M).n + 3 * (splitDigraph M).m +
        (splitDigraph M).m + 1 + (splitDigraph M).m + 2 * (quotDigraphOf (splitDigraph M) comp).m +
        (splitDigraph M).m + (splitDigraph M).m + 1 + (quotDigraphOf (splitDigraph M) comp).m +
        2 * (quotDigraphOf (splitDigraph M) comp).m + (splitDigraph M).m)
      (base2 + (quotDigraphOf (splitDigraph M) comp).m + 3 * (splitDigraph M).n +
        (splitDigraph M).n + 1 + (splitDigraph M).n + (splitDigraph M).n + 3 * (splitDigraph M).m +
        (splitDigraph M).m + 1 + (splitDigraph M).m + 2 * (quotDigraphOf (splitDigraph M) comp).m +
        (splitDigraph M).m + (splitDigraph M).m + 1 + (quotDigraphOf (splitDigraph M) comp).m +
        2 * (quotDigraphOf (splitDigraph M) comp).m + (splitDigraph M).m + (splitDigraph M).m + 1)
      s.mem) :
    let hN := (splitDigraph M).n; let hM := (splitDigraph M).m
    let qM := (quotDigraphOf (splitDigraph M) comp).m
    let prog := isolatedSolveCactusProg
      (((((hPairB, qPairB), (edgeMapB, dfsBase)), base2), ((hN, hM), (numC, qM))))
    let res := (Memory.spec 0).clientResult s prog
    let t := (Memory.spec 0).clientState s prog
    isolatedSolveCactusSafe w
      (((((hPairB, qPairB), (edgeMapB, dfsBase)), base2), ((hN, hM), (numC, qM)))) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 41 * hN + 37 * hM + 52 * qM + 13 * numC + 2 ∧
    s.frontier ≤ t.frontier ∧
    t.frontier ≤ s.frontier + 12 * hN + 4 * hM + 4 * qM + numC ∧
    (∃ hr : res < C.length, IsNotInteriorWitness G C ⟨res, hr⟩) ∧
    (∀ a < base2, t.mem a = s.mem a) := by
  have hi := isolatedSolveCactus_internal hC_nd hC_scc hMn hM_adj hscH comp heq hsurj T
    h2num hle_n hle_m h1_b h2_b h3_b h4_b hfr hwf hfit hhp hqp hem htin hit hcyc
    hcsrV hloc hcsrI hcsrO hcsrIn
  exact ⟨⟨G, C, M, hMn, hscH, comp, heq, hsurj, T, hle_n, hle_m, hC_nd, hC_scc, hM_adj,
      rfl, rfl, rfl, h2num, quotEdgesOf_length_le _ _, h1_b, h2_b, h3_b, h4_b,
      hfr, hwf, hfit, hhp, hqp, hem, htin, hit, hcyc, hcsrV, hloc, hcsrI, hcsrO, hcsrIn⟩,
    hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2⟩

end Papers.arxiv_2605_13074
