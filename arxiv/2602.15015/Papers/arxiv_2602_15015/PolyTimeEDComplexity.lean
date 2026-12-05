module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Arun Jambulapati,
   Thatchaphol Saranurak, "Expander Decomposition with Almost Optimal Overhead",
   arXiv:2602.15015, https://arxiv.org/abs/2602.15015. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15015.PolyTimeEDDefs
public import Papers.arxiv_2602_15015.PolyTimeEDSubComplexity
public import Papers.arxiv_2602_15015.PolyTimeMWUComplexity
import Papers.arxiv_2602_15015.PolyTimeEDScaleComplexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Computability of Expander Decomposition

This module proves unconditional `Turing.MultiTapeTM.ComputableInPolyTime` certificates for the
complete polynomial-time expander decomposition algorithms `polyTimeED` (Theorem 3.1) and
`polyTimeFlowExpanderDecomp` (Theorem 1.1)
from Nikhil Bansal, Arun Jambulapati, and Thatchaphol Saranurak, *Expander Decomposition with
Almost Optimal Overhead* (`arXiv:2602.15015`).

## Main results

- `Papers.arxiv_2602_15015.computableInPolyTime_polyTimeED`
- `Papers.arxiv_2602_15015.computableInPolyTime_polyTimeFlowExpanderDecomp`
-/

public section

namespace Papers.arxiv_2602_15015

open Turing.MultiTapeTM
open Cslib.Complexity

section EDComplexity

/-- Helper: split `W` into `[W1, W2].filter (!·.isEmpty)` induced by a subset `S` of
`0..W.length-1`. -/
private lemma computableInPolyTime_twoSplit :
    ComputableInPolyTime
      (fun p : List ℕ × List ℕ =>
        let W1 := ((List.range p.1.length).filter fun i => edListMem p.2 i).map fun i =>
          p.1.getD i 0
        let W2 := ((List.range p.1.length).filter fun i => !edListMem p.2 i).map fun i =>
          p.1.getD i 0
        [W1, W2].filter fun P => !P.isEmpty)
      (encPair encIdxList encIdxList) (encList encIdxList) := by
  let encP := encPair encIdxList encIdxList
  have hW := ComputableInPolyTime.fst encIdxList encIdxList
  have hS := ComputableInPolyTime.snd encIdxList encIdxList
  have hrng := ComputableInPolyTime.range.comp'
    ((ComputableInPolyTime.length_list encUnary).comp' hW)
  have hmem := computableInPolyTime_edListMem.comp'
    ((hS.comp' (ComputableInPolyTime.fst encP encUnary)).prod
      (ComputableInPolyTime.snd encP encUnary))
  have hf1 := ComputableInPolyTime.filterWithInput (encA := encUnary)
    (test := fun (p : List ℕ × List ℕ) (i : ℕ) => edListMem p.2 i) hrng hmem
  have hnot := ComputableInPolyTime.bool_not.comp' hmem
  have hf2 := ComputableInPolyTime.filterWithInput (encA := encUnary)
    (test := fun (p : List ℕ × List ℕ) (i : ℕ) => !edListMem p.2 i) hrng hnot
  have hWq := hW.comp' (ComputableInPolyTime.fst encP encUnary)
  have hget := ComputableInPolyTime.listGetDWithInput hWq
    (ComputableInPolyTime.snd encP encUnary) (0 : ℕ)
  have hW1 := ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encUnary)
    (f := fun (p : List ℕ × List ℕ) (i : ℕ) => p.1.getD i 0) hf1 hget
  have hW2 := ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encUnary)
    (f := fun (p : List ℕ × List ℕ) (i : ℕ) => p.1.getD i 0) hf2 hget
  have hpair := (ComputableInPolyTime.cons encIdxList).comp'
    (hW1.prod ((ComputableInPolyTime.cons encIdxList).comp'
      (hW2.prod (ComputableInPolyTime.const (encIn := encP) (encOut := encList encIdxList) []))))
  have hne := ComputableInPolyTime.bool_not.comp'
    ((ComputableInPolyTime.listIsEmpty' encUnary).comp'
      (ComputableInPolyTime.snd encP encIdxList))
  exact ComputableInPolyTime.filterWithInput (encA := encIdxList)
    (test := fun (_ : List ℕ × List ℕ) (P : List ℕ) => !P.isEmpty) hpair hne

theorem computableInPolyTime_edSplitCluster :
    ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        edSplitCluster p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair (encList encIdxEdge) (encList encNat)) (encPair encNat encNat))
        encIdxList)
      (encOption (encList encIdxList)) := by
  let encEA := encPair (encList encIdxEdge) (encList encNat)
  let encCfg := encPair encEA (encPair encNat encNat)
  let encP := encPair encCfg encIdxList
  have hcfg := ComputableInPolyTime.fst encCfg encIdxList
  have hW := ComputableInPolyTime.snd encCfg encIdxList
  have hedges_all := (ComputableInPolyTime.fst (encList encIdxEdge) (encList encNat)).comp'
    ((ComputableInPolyTime.fst encEA (encPair encNat encNat)).comp' hcfg)
  have hA_idx := (ComputableInPolyTime.snd (encList encIdxEdge) (encList encNat)).comp'
    ((ComputableInPolyTime.fst encEA (encPair encNat encNat)).comp' hcfg)
  have hp := (ComputableInPolyTime.fst encNat encNat).comp'
    ((ComputableInPolyTime.snd encEA (encPair encNat encNat)).comp' hcfg)
  have hq := (ComputableInPolyTime.snd encNat encNat).comp'
    ((ComputableInPolyTime.snd encEA (encPair encNat encNat)).comp' hcfg)
  have hedges_W := computableInPolyTime_edSubgraphEdges.comp' (hedges_all.prod hW)
  have hA_W := computableInPolyTime_edSubgraphWeights.comp' (hA_idx.prod hW)
  have hW_tot := ComputableInPolyTime.binary_sum.comp' hA_W
  have hbase_cond := ComputableInPolyTime.binary_le' hW_tot
    (ComputableInPolyTime.const (encIn := encP) (encOut := encNat) (1 : ℕ))
  -- Precompute local `(edges_W, A_W)`.
  let encLoc := encPair encP encEA
  have hloc := (ComputableInPolyTime.id' (encIn := encP)).prod (hedges_W.prod hA_W)
  have hs1 := ComputableInPolyTime.fst encP encEA
  have hs2 := ComputableInPolyTime.snd encP encEA
  have hWs := hW.comp' hs1
  have hks := (ComputableInPolyTime.length_list encUnary).comp' hWs
  have hEs := (ComputableInPolyTime.fst (encList encIdxEdge) (encList encNat)).comp' hs2
  have hAs := (ComputableInPolyTime.snd (encList encIdxEdge) (encList encNat)).comp' hs2
  have hps := hp.comp' hs1
  have hqs := hq.comp' hs1
  have hp's := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.const (encIn := encLoc) (encOut := encNat) (2 : ℕ)) hps
  have hrng := ComputableInPolyTime.range.comp' hks
  have hAs_q := hAs.comp' (ComputableInPolyTime.fst encLoc encUnary)
  have hpos_pred := ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.const (encIn := encPair encLoc encUnary) (encOut := encNat) (0 : ℕ))
    (ComputableInPolyTime.listGetDWithInput hAs_q
      (ComputableInPolyTime.snd encLoc encUnary) (0 : ℕ))
  have hpos_filt := ComputableInPolyTime.filterWithInput (encA := encUnary)
    (test := fun (s : (((List (ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × (List (ℕ × ℕ) × List ℕ))
        (u : ℕ) => decide (0 < s.2.2.getD u 0)) hrng hpos_pred
  have hu0 := (ComputableInPolyTime.headD (encA := encUnary) (encL := encIdxList) (0 : ℕ)).comp'
    hpos_filt
  have hcomp := computableInPolyTime_reachComponent.comp' ((hks.prod hEs).prod hu0)
  have hnot_mem := ComputableInPolyTime.bool_not.comp'
    (computableInPolyTime_edListMem.comp'
      ((hcomp.comp' (ComputableInPolyTime.fst encLoc encUnary)).prod
        (ComputableInPolyTime.snd encLoc encUnary)))
  have hdis_pred := ComputableInPolyTime.bool_and.comp' (hpos_pred.prod hnot_mem)
  have hdisconn := ComputableInPolyTime.anyWithInput (encA := encUnary)
    (test := fun (s : (((List (ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × (List (ℕ × ℕ) × List ℕ))
        (v : ℕ) =>
      decide (0 < s.2.2.getD v 0) &&
        !edListMem (reachComponent s.1.2.length s.2.1
          (((List.range s.1.2.length).filter fun u =>
            decide (0 < s.2.2.getD u 0)).headD 0)) v) hrng hdis_pred
  have hdis_out := (ComputableInPolyTime.optionSome (encList encIdxList)).comp'
    (computableInPolyTime_twoSplit.comp' (hWs.prod hcomp))
  -- MWU + heavy / clustering branch.
  have hmwu := computableInPolyTime_mwuConcurrentFlow.comp'
    (((hks.prod hEs).prod hAs).prod (hp's.prod hqs))
  have hmwu_some := ComputableInPolyTime.optionIsSome hmwu
  have hL := ComputableInPolyTime.optionGetDWithInput hmwu
    (ComputableInPolyTime.const (encIn := encLoc) (encOut := encList encNat) [])
  have hDmat := computableInPolyTime_allPairsDist.comp' ((hks.prod hEs).prod hL)
  -- Bundle `(s, (L, Dmat))` to keep inner terms compact.
  let encLD := encPair (encList encNat) encDmat
  let encM := encPair encLoc encLD
  have hm1 := ComputableInPolyTime.fst encLoc encLD
  have hm2 := ComputableInPolyTime.snd encLoc encLD
  have hWm := hWs.comp' hm1
  have hkm := hks.comp' hm1
  have hEm := hEs.comp' hm1
  have hAm := hAs.comp' hm1
  have hp'm := hp's.comp' hm1
  have hqm := hqs.comp' hm1
  have hLm := (ComputableInPolyTime.fst (encList encNat) encDmat).comp' hm2
  have hDm := (ComputableInPolyTime.snd (encList encNat) encDmat).comp' hm2
  have hSLm := ComputableInPolyTime.binary_sum.comp' hLm
  have hB := ((hkm.prod hDm).prod hAm).prod ((hp'm.prod hqm).prod hSLm)
  have hhv := computableInPolyTime_edHeavyVertex.comp' hB
  have hhv_some := ComputableInPolyTime.optionIsSome hhv
  have hx0 := ComputableInPolyTime.optionGetDWithInput hhv
    (ComputableInPolyTime.const (encIn := encM) (encOut := encUnary) (0 : ℕ))
  have hSbest := computableInPolyTime_edHeavySweepCut.comp'
    ((((hkm.prod hEm).prod hDm).prod hAm).prod (((hp'm.prod hqm).prod hSLm).prod hx0))
  have hheavy_out := (ComputableInPolyTime.optionSome (encList encIdxList)).comp'
    (computableInPolyTime_twoSplit.comp' (hWm.prod hSbest))
  -- Clustering branch.
  have hWtot := ComputableInPolyTime.binary_sum.comp' hAm
  have hij := computableInPolyTime_edWinningScale.comp' hB
  have hiStar := (ComputableInPolyTime.fst encUnary encUnary).comp' hij
  have hVstar := computableInPolyTime_edScaleClass.comp' (hB.prod hij)
  have h8i := ComputableInPolyTime.binary_pow'
    (ComputableInPolyTime.const (encIn := encM) (encOut := encNat) (8 : ℕ)) hiStar
  have hRden := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.const (encIn := encM) (encOut := encNat) (2 : ℕ)) hp'm) hWtot)
    h8i
  have hqSL := ComputableInPolyTime.binary_mul' hqm hSLm
  have hNnet := computableInPolyTime_edPackingNet.comp'
    ((hDm.prod (hqSL.prod hRden)).prod hVstar)
  have hcarved := computableInPolyTime_edCarveAll.comp'
    ((((hkm.prod hEm).prod hLm).prod hDm).prod ((hqm.prod hRden).prod hSLm) |>.prod hNnet)
  have hc1 := (ComputableInPolyTime.fst (encList encIdxList) encIdxList).comp' hcarved
  have hc2 := (ComputableInPolyTime.snd (encList encIdxList) encIdxList).comp' hcarved
  have hc2s := (ComputableInPolyTime.cons encIdxList).comp'
    (hc2.prod (ComputableInPolyTime.const (encIn := encM) (encOut := encList encIdxList) []))
  have hall := (ComputableInPolyTime.listAppend encIdxList).comp' (hc1.prod hc2s)
  let encMQ := encPair encM encIdxList
  have hWm_q := hWm.comp' (ComputableInPolyTime.fst encM encIdxList)
  have hWm_r := hWm_q.comp' (ComputableInPolyTime.fst encMQ encUnary)
  have hget_r := ComputableInPolyTime.listGetDWithInput hWm_r
    (ComputableInPolyTime.snd encMQ encUnary) (0 : ℕ)
  have hmapP := ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encUnary)
    (f := fun (q : (((((List (ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × (List (ℕ × ℕ) × List ℕ)) ×
        (List ℕ × List (List (Option ℕ)))) × List ℕ) (i : ℕ) => q.1.1.1.2.getD i 0)
    (ComputableInPolyTime.snd encM encIdxList) hget_r
  have hmapped := ComputableInPolyTime.mapWithInput (encA := encIdxList) (encB := encIdxList)
    (f := fun (m : ((((List (ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × (List (ℕ × ℕ) × List ℕ)) ×
        (List ℕ × List (List (Option ℕ)))) (P : List ℕ) => P.map fun i => m.1.1.2.getD i 0)
    hall hmapP
  have hne := ComputableInPolyTime.bool_not.comp'
    ((ComputableInPolyTime.listIsEmpty' encUnary).comp'
      (ComputableInPolyTime.snd encM encIdxList))
  have hclust_out := (ComputableInPolyTime.optionSome (encList encIdxList)).comp'
    (ComputableInPolyTime.filterWithInput (encA := encIdxList)
      (test := fun (_ : ((((List (ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × (List (ℕ × ℕ) × List ℕ)) ×
          (List ℕ × List (List (Option ℕ)))) (P : List ℕ) => !P.isEmpty) hmapped hne)
  have hbranch_m := hhv_some.ite hheavy_out hclust_out
  have hmwu_branch := hbranch_m.comp'
    ((ComputableInPolyTime.id' (encIn := encLoc)).prod (hL.prod hDmat))
  have hnone := ComputableInPolyTime.const (encIn := encLoc)
    (encOut := encOption (encList encIdxList)) none
  have hbody_loc := hdisconn.ite hdis_out (hmwu_some.ite hmwu_branch hnone)
  have hbody := hbody_loc.comp' hloc
  have hnone_p := ComputableInPolyTime.const (encIn := encP)
    (encOut := encOption (encList encIdxList)) none
  have hres := hbase_cond.ite hnone_p hbody
  have hfun : (fun p : ((List (ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ =>
      edSplitCluster p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) =
      fun p => if decide ((edSubgraphWeights p.1.1.2 p.2).sum ≤ 1) then none else
        let W := p.2
        let k := W.length
        let edges_W := edSubgraphEdges p.1.1.1 W
        let A_W := edSubgraphWeights p.1.1.2 W
        let u0 := ((List.range k).filter fun u => decide (0 < A_W.getD u 0)).headD 0
        let comp := reachComponent k edges_W u0
        let disconn := (List.range k).any fun v =>
          decide (0 < A_W.getD v 0) && !edListMem comp v
        if disconn then
          let W1 := ((List.range k).filter fun i => edListMem comp i).map fun i => W.getD i 0
          let W2 := ((List.range k).filter fun i => !edListMem comp i).map fun i => W.getD i 0
          some ([W1, W2].filter fun P => !P.isEmpty)
        else
          let p' := 2 * p.1.2.1
          let q := p.1.2.2
          let mwu := mwuConcurrentFlow k edges_W A_W p' q
          if mwu.isSome then
            let L := mwu.getD []
            let Dmat := allPairsDist k edges_W L
            let S_L := L.sum
            let hv := edHeavyVertex k Dmat A_W p' q S_L
            if hv.isSome then
              let x0 := hv.getD 0
              let Sbest := edHeavySweepCut k edges_W Dmat A_W p' q S_L x0
              let W1 := ((List.range k).filter fun i => edListMem Sbest i).map fun i => W.getD i 0
              let W2 := ((List.range k).filter fun i => !edListMem Sbest i).map fun i => W.getD i 0
              some ([W1, W2].filter fun P => !P.isEmpty)
            else
              let W_tot := A_W.sum
              let ij := edWinningScale k Dmat A_W p' q S_L
              let Vstar := edScaleClass k Dmat A_W p' q S_L ij.1 ij.2
              let R_den := 2 * p' * W_tot * 8 ^ ij.1
              let Nnet := edPackingNet Dmat (q * S_L) R_den Vstar
              let carved := edCarveAll k edges_W L Dmat q R_den S_L Nnet
              some (((carved.1 ++ [carved.2]).map fun P => P.map fun i => W.getD i 0).filter
                fun P => !P.isEmpty)
          else none := by
    funext p
    rw [edSplitCluster_eq_ite]
    dsimp only
    by_cases h1 : decide ((edSubgraphWeights p.1.1.2 p.2).sum ≤ 1) = true
    · simp only [h1, ↓reduceIte]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : ((List.range p.2.length).any fun v =>
          decide (0 < (edSubgraphWeights p.1.1.2 p.2).getD v 0) &&
            !edListMem (reachComponent p.2.length (edSubgraphEdges p.1.1.1 p.2)
              (((List.range p.2.length).filter fun u =>
                decide (0 < (edSubgraphWeights p.1.1.2 p.2).getD u 0)).headD 0)) v) = true
      · simp only [h2, ↓reduceIte]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        have hopt1 : ∀ o : Option (List ℕ),
            (match o with
              | none => none
              | some L =>
                let Dmat := allPairsDist p.2.length (edSubgraphEdges p.1.1.1 p.2) L
                let S_L := L.sum
                match edHeavyVertex p.2.length Dmat (edSubgraphWeights p.1.1.2 p.2)
                    (2 * p.1.2.1) p.1.2.2 S_L with
                | some x0 =>
                  let Sbest := edHeavySweepCut p.2.length (edSubgraphEdges p.1.1.1 p.2) Dmat
                    (edSubgraphWeights p.1.1.2 p.2) (2 * p.1.2.1) p.1.2.2 S_L x0
                  let W1 := ((List.range p.2.length).filter fun i => edListMem Sbest i).map fun i =>
                    p.2.getD i 0
                  let W2 := ((List.range p.2.length).filter fun i => !edListMem Sbest i).map
                    fun i => p.2.getD i 0
                  some ([W1, W2].filter fun P => !P.isEmpty)
                | none =>
                  let W_tot := (edSubgraphWeights p.1.1.2 p.2).sum
                  let ij := edWinningScale p.2.length Dmat (edSubgraphWeights p.1.1.2 p.2)
                    (2 * p.1.2.1) p.1.2.2 S_L
                  let Vstar := edScaleClass p.2.length Dmat (edSubgraphWeights p.1.1.2 p.2)
                    (2 * p.1.2.1) p.1.2.2 S_L ij.1 ij.2
                  let R_den := 2 * (2 * p.1.2.1) * W_tot * 8 ^ ij.1
                  let Nnet := edPackingNet Dmat (p.1.2.2 * S_L) R_den Vstar
                  let carved := edCarveAll p.2.length (edSubgraphEdges p.1.1.1 p.2) L Dmat p.1.2.2
                    R_den S_L Nnet
                  some (((carved.1 ++ [carved.2]).map fun P => P.map fun i => p.2.getD i 0).filter
                    fun P => !P.isEmpty)) =
            (if o.isSome = true then
              let L := o.getD []
              let Dmat := allPairsDist p.2.length (edSubgraphEdges p.1.1.1 p.2) L
              let S_L := L.sum
              let hv := edHeavyVertex p.2.length Dmat (edSubgraphWeights p.1.1.2 p.2)
                (2 * p.1.2.1) p.1.2.2 S_L
              if hv.isSome = true then
                let x0 := hv.getD 0
                let Sbest := edHeavySweepCut p.2.length (edSubgraphEdges p.1.1.1 p.2) Dmat
                  (edSubgraphWeights p.1.1.2 p.2) (2 * p.1.2.1) p.1.2.2 S_L x0
                let W1 := ((List.range p.2.length).filter fun i => edListMem Sbest i).map fun i =>
                  p.2.getD i 0
                let W2 := ((List.range p.2.length).filter fun i => !edListMem Sbest i).map fun i =>
                  p.2.getD i 0
                some ([W1, W2].filter fun P => !P.isEmpty)
              else
                let W_tot := (edSubgraphWeights p.1.1.2 p.2).sum
                let ij := edWinningScale p.2.length Dmat (edSubgraphWeights p.1.1.2 p.2)
                  (2 * p.1.2.1) p.1.2.2 S_L
                let Vstar := edScaleClass p.2.length Dmat (edSubgraphWeights p.1.1.2 p.2)
                  (2 * p.1.2.1) p.1.2.2 S_L ij.1 ij.2
                let R_den := 2 * (2 * p.1.2.1) * W_tot * 8 ^ ij.1
                let Nnet := edPackingNet Dmat (p.1.2.2 * S_L) R_den Vstar
                let carved := edCarveAll p.2.length (edSubgraphEdges p.1.1.1 p.2) L Dmat p.1.2.2
                  R_den S_L Nnet
                some (((carved.1 ++ [carved.2]).map fun P => P.map fun i => p.2.getD i 0).filter
                  fun P => !P.isEmpty)
            else none) := by
          intro o
          cases o with
          | none => rfl
          | some L =>
            dsimp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
            have hopt2 : ∀ h : Option ℕ,
                (match h with
                  | some x0 =>
                    let Dmat := allPairsDist p.2.length (edSubgraphEdges p.1.1.1 p.2) L
                    let Sbest := edHeavySweepCut p.2.length (edSubgraphEdges p.1.1.1 p.2) Dmat
                      (edSubgraphWeights p.1.1.2 p.2) (2 * p.1.2.1) p.1.2.2 L.sum x0
                    let W1 := ((List.range p.2.length).filter fun i => edListMem Sbest i).map
                      fun i => p.2.getD i 0
                    let W2 := ((List.range p.2.length).filter fun i => !edListMem Sbest i).map
                      fun i => p.2.getD i 0
                    some ([W1, W2].filter fun P => !P.isEmpty)
                  | none =>
                    let Dmat := allPairsDist p.2.length (edSubgraphEdges p.1.1.1 p.2) L
                    let W_tot := (edSubgraphWeights p.1.1.2 p.2).sum
                    let ij := edWinningScale p.2.length Dmat (edSubgraphWeights p.1.1.2 p.2)
                      (2 * p.1.2.1) p.1.2.2 L.sum
                    let Vstar := edScaleClass p.2.length Dmat (edSubgraphWeights p.1.1.2 p.2)
                      (2 * p.1.2.1) p.1.2.2 L.sum ij.1 ij.2
                    let R_den := 2 * (2 * p.1.2.1) * W_tot * 8 ^ ij.1
                    let Nnet := edPackingNet Dmat (p.1.2.2 * L.sum) R_den Vstar
                    let carved := edCarveAll p.2.length (edSubgraphEdges p.1.1.1 p.2) L Dmat
                      p.1.2.2 R_den L.sum Nnet
                    some (((carved.1 ++ [carved.2]).map fun P => P.map fun i => p.2.getD i 0).filter
                      fun P => !P.isEmpty)) =
                (if h.isSome = true then
                  let x0 := h.getD 0
                  let Dmat := allPairsDist p.2.length (edSubgraphEdges p.1.1.1 p.2) L
                  let Sbest := edHeavySweepCut p.2.length (edSubgraphEdges p.1.1.1 p.2) Dmat
                    (edSubgraphWeights p.1.1.2 p.2) (2 * p.1.2.1) p.1.2.2 L.sum x0
                  let W1 := ((List.range p.2.length).filter fun i => edListMem Sbest i).map
                    fun i => p.2.getD i 0
                  let W2 := ((List.range p.2.length).filter fun i => !edListMem Sbest i).map
                    fun i => p.2.getD i 0
                  some ([W1, W2].filter fun P => !P.isEmpty)
                else
                  let Dmat := allPairsDist p.2.length (edSubgraphEdges p.1.1.1 p.2) L
                  let W_tot := (edSubgraphWeights p.1.1.2 p.2).sum
                  let ij := edWinningScale p.2.length Dmat (edSubgraphWeights p.1.1.2 p.2)
                    (2 * p.1.2.1) p.1.2.2 L.sum
                  let Vstar := edScaleClass p.2.length Dmat (edSubgraphWeights p.1.1.2 p.2)
                    (2 * p.1.2.1) p.1.2.2 L.sum ij.1 ij.2
                  let R_den := 2 * (2 * p.1.2.1) * W_tot * 8 ^ ij.1
                  let Nnet := edPackingNet Dmat (p.1.2.2 * L.sum) R_den Vstar
                  let carved := edCarveAll p.2.length (edSubgraphEdges p.1.1.1 p.2) L Dmat p.1.2.2
                    R_den L.sum Nnet
                  some (((carved.1 ++ [carved.2]).map fun P => P.map fun i => p.2.getD i 0).filter
                    fun P => !P.isEmpty)) := by
              intro h; cases h <;> rfl
            exact hopt2 _
        exact hopt1 _
  rw [hfun]; exact hres

private lemma edStep_eq_ite (edges_all : List (ℕ × ℕ)) (A_idx : List ℕ) (p q : ℕ)
    (st : List (List ℕ) × List (List ℕ)) :
    edStep edges_all A_idx p q st =
      if st.1.isEmpty then st else
        let sp := edSplitCluster edges_all A_idx p q (st.1.headD [])
        if sp.isSome then (sp.getD [] ++ st.1.tail, st.2)
        else (st.1.tail, st.1.headD [] :: st.2) := by
  rcases st with ⟨act, done⟩
  cases act with
  | nil => rw [edStep_nil]; simp
  | cons W rest =>
    rw [edStep_cons]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
    have hopt : ∀ o : Option (List (List ℕ)),
        (match o with | none => (rest, W :: done) | some pieces => (pieces ++ rest, done)) =
          if o.isSome = true then (o.getD [] ++ rest, done) else (rest, W :: done) := by
      intro o; cases o <;> rfl
    exact hopt _

theorem computableInPolyTime_edStep :
    ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × (List (List ℕ) × List (List ℕ)) =>
        edStep p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair (encList encIdxEdge) (encList encNat)) (encPair encNat encNat))
        encEDState) encEDState := by
  let encCfg := encPair (encPair (encList encIdxEdge) (encList encNat)) (encPair encNat encNat)
  let encP := encPair encCfg encEDState
  have hcfg := ComputableInPolyTime.fst encCfg encEDState
  have hst := ComputableInPolyTime.snd encCfg encEDState
  have hact := (ComputableInPolyTime.fst (encList encIdxList) (encList encIdxList)).comp' hst
  have hdone := (ComputableInPolyTime.snd (encList encIdxList) (encList encIdxList)).comp' hst
  have hemp := (ComputableInPolyTime.listIsEmpty' encIdxList).comp' hact
  have hW := (ComputableInPolyTime.headD (encA := encIdxList) (encL := encList encIdxList)
    ([] : List ℕ)).comp' hact
  have hrest := (ComputableInPolyTime.listTail encIdxList).comp' hact
  have hsp := computableInPolyTime_edSplitCluster.comp' (hcfg.prod hW)
  have hsp_some := ComputableInPolyTime.optionIsSome hsp
  have hpieces := ComputableInPolyTime.optionGetDWithInput hsp
    (ComputableInPolyTime.const (encIn := encP) (encOut := encList encIdxList) [])
  have hsplit_st := ((ComputableInPolyTime.listAppend encIdxList).comp'
    (hpieces.prod hrest)).prod hdone
  have hdone_st := hrest.prod
    ((ComputableInPolyTime.cons encIdxList).comp' (hW.prod hdone))
  have hres := hemp.ite hst (hsp_some.ite hsplit_st hdone_st)
  have hfun : (fun p : ((List (ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × (List (List ℕ) × List (List ℕ)) =>
      edStep p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) =
      fun p => if p.2.1.isEmpty then p.2 else
        let sp := edSplitCluster p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 (p.2.1.headD [])
        if sp.isSome then (sp.getD [] ++ p.2.1.tail, p.2.2)
        else (p.2.1.tail, p.2.1.headD [] :: p.2.2) :=
    funext fun p => edStep_eq_ite p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2
  rw [hfun]; exact hres

private lemma ed_state_poly_bound {n N : ℕ} (hn : n ≤ N) :
    3 * (n * (2 * (n * (2 * n + 1)) + 1)) + 1 ≤ 30 * (N + 1) ^ 3 := by
  have h1 : 3 * (n * (2 * (n * (2 * n + 1)) + 1)) + 1 ≤
      3 * (N * (2 * (N * (2 * N + 1)) + 1)) + 1 := by gcongr
  have h2 : 3 * (N * (2 * (N * (2 * N + 1)) + 1)) + 1 ≤ 30 * (N + 1) ^ 3 := by ring_nf; omega
  exact h1.trans h2

private lemma encList_parts_le {n : ℕ} {ls : List (List ℕ)}
    (hne : ∀ P ∈ ls, P ≠ []) (hlt : ∀ P ∈ ls, ∀ v ∈ P, v < n)
    (hsum : (ls.map List.length).sum ≤ n) :
    (encList encIdxList ls).length ≤ n * (2 * (n * (2 * n + 1)) + 1) := by
  have hlen : ls.length ≤ n := by
    have haux : ∀ l : List (List ℕ), (∀ P ∈ l, P ≠ []) → l.length ≤ (l.map List.length).sum := by
      intro l; induction l with
      | nil => intro _; simp
      | cons P t ih =>
        intro h
        have hP : 1 ≤ P.length := List.length_pos_iff.mpr (h P (List.mem_cons_self ..))
        have ht := ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    exact (haux ls hne).trans hsum
  have h1 := length_encList_le encIdxList ls (b := n * (2 * n + 1)) (fun P hP => by
    have hPlen : P.length ≤ n :=
      (List.le_sum_of_mem (List.mem_map.mpr ⟨P, hP, rfl⟩)).trans hsum
    have h2 := length_encList_le encUnary P (b := n) (fun v hv => by
      simp only [encUnary_apply, List.length_replicate]; exact (hlt P hP v hv).le)
    exact h2.trans (Nat.mul_le_mul_right _ hPlen))
  exact h1.trans (Nat.mul_le_mul_right _ hlen)

theorem computableInPolyTime_edRunParts :
    ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) =>
        edRunParts x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2)
      encMWUIn (encList encIdxList) := by
  let encG := encPair encUnary (encList encIdxEdge)
  let encGA := encPair encG (encList encNat)
  let encCfg := encPair (encPair (encList encIdxEdge) (encList encNat)) (encPair encNat encNat)
  have h1 := ComputableInPolyTime.fst encGA (encPair encNat encNat)
  have h2 := ComputableInPolyTime.snd encGA (encPair encNat encNat)
  have hn := (ComputableInPolyTime.fst encUnary (encList encIdxEdge)).comp'
    ((ComputableInPolyTime.fst encG (encList encNat)).comp' h1)
  have hedges := (ComputableInPolyTime.snd encUnary (encList encIdxEdge)).comp'
    ((ComputableInPolyTime.fst encG (encList encNat)).comp' h1)
  have hA := (ComputableInPolyTime.snd encG (encList encNat)).comp' h1
  have hpar := (hedges.prod hA).prod h2
  have hcount_raw := ComputableInPolyTime.unary_add.comp' (hn.prod hn)
  have hcount : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) => 2 * x.1.1.1) encMWUIn encUnary := by
    have hfun : (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) => 2 * x.1.1.1) =
        fun x => x.1.1.1 + x.1.1.1 := funext fun x => by omega
    rw [hfun]; exact hcount_raw
  have hn0 := computableInPolyTime_unary_eq hn
    (ComputableInPolyTime.const (encIn := encMWUIn) (encOut := encUnary) (0 : ℕ))
  have hsing := (ComputableInPolyTime.cons encIdxList).comp'
    ((ComputableInPolyTime.range.comp' hn).prod
      (ComputableInPolyTime.const (encIn := encMWUIn) (encOut := encList encIdxList) []))
  have hinitAct := hn0.ite
    (ComputableInPolyTime.const (encIn := encMWUIn) (encOut := encList encIdxList) []) hsing
  have hinit := hinitAct.prod
    (ComputableInPolyTime.const (encIn := encMWUIn) (encOut := encList encIdxList) [])
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encMWUIn) (encState := encEDState) (encPar := encCfg)
    (par := fun x => ((x.1.1.2, x.1.2), x.2)) (count := fun x => 2 * x.1.1.1)
    (init := fun x => (if decide (x.1.1.1 = 0) then [] else [List.range x.1.1.1], []))
    (step := fun cfg st => edStep cfg.1.1 cfg.1.2 cfg.2.1 cfg.2.2 st)
    hpar hcount hinit computableInPolyTime_edStep
    (invariant := fun x _ st =>
      (∀ P ∈ st.1 ++ st.2, P ≠ []) ∧
      (∀ P ∈ st.1 ++ st.2, ∀ v ∈ P, v < x.1.1.1) ∧
      (st.1.map List.length).sum + (st.2.map List.length).sum = x.1.1.1)
    (hbase := fun x => by
      by_cases h0 : x.1.1.1 = 0
      · simp [h0]
      · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil,
          List.mem_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          List.length_range, add_zero]
        exact ⟨fun P hP => by subst hP; exact List.ne_nil_of_length_pos (by simp; omega),
          fun P hP v hv => by subst hP; exact List.mem_range.mp hv, trivial⟩)
    (hpreserve := fun x _ st _ hinv => by
      dsimp only
      exact edStep_conservation hinv.1 hinv.2.1 hinv.2.2)
    (size := fun x => 30 * ((encMWUIn x).length + 1) ^ 3)
    (hsize := PolyBounded.of_forall_le 30 3 fun _ => le_rfl)
    (hbound := fun x _ st _ hinv => by
      obtain ⟨hne, hlt, hsum⟩ := hinv
      have hn_le : x.1.1.1 ≤ (encMWUIn x).length := by
        have h := ((length_le_encPair_left encUnary (encList encIdxEdge) x.1.1).trans
          (length_le_encPair_left encG (encList encNat) x.1)).trans
          (length_le_encPair_left encGA (encPair encNat encNat) x)
        simpa only [encUnary_apply, List.length_replicate] using h
      have h1 := encList_parts_le (n := x.1.1.1)
        (fun P hP => hne P (List.mem_append_left _ hP))
        (fun P hP => hlt P (List.mem_append_left _ hP)) (by omega)
      have h2 := encList_parts_le (n := x.1.1.1)
        (fun P hP => hne P (List.mem_append_right _ hP))
        (fun P hP => hlt P (List.mem_append_right _ hP)) (by omega)
      have hst_len : (encEDState st).length =
          2 * (encList encIdxList st.1).length + 1 + (encList encIdxList st.2).length :=
        length_encPair st
      have hpoly := ed_state_poly_bound hn_le
      omega)).1
  have hres := (ComputableInPolyTime.snd (encList encIdxList) (encList encIdxList)).comp' hiter
  have hfun : (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) =>
      edRunParts x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2) =
      fun x => ((edStep x.1.1.2 x.1.2 x.2.1 x.2.2)^[2 * x.1.1.1]
        (if decide (x.1.1.1 = 0) then [] else [List.range x.1.1.1], [])).2 := funext fun _ => rfl
  rw [hfun]; exact hres

theorem computableInPolyTime_edCutIndices :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × List (List ℕ) => edCutIndices p.1 p.2)
      (encPair (encList encIdxEdge) (encList encIdxList)) (encList encIdxEdge) := by
  let encP := encPair (encList encIdxEdge) (encList encIdxList)
  let encQ := encPair encP encIdxEdge
  have hparts := (ComputableInPolyTime.snd (encList encIdxEdge) (encList encIdxList)).comp'
    (ComputableInPolyTime.fst encP encIdxEdge)
  have hP := ComputableInPolyTime.snd encQ encIdxList
  have he := (ComputableInPolyTime.snd encP encIdxEdge).comp'
    (ComputableInPolyTime.fst encQ encIdxList)
  have hinner := ComputableInPolyTime.bool_and.comp'
    ((computableInPolyTime_edListMem.comp'
        (hP.prod ((ComputableInPolyTime.fst encUnary encUnary).comp' he))).prod
      (computableInPolyTime_edListMem.comp'
        (hP.prod ((ComputableInPolyTime.snd encUnary encUnary).comp' he))))
  have hany := ComputableInPolyTime.anyWithInput (encA := encIdxList)
    (test := fun (q : (List (ℕ × ℕ) × List (List ℕ)) × (ℕ × ℕ)) (P : List ℕ) =>
      edListMem P q.2.1 && edListMem P q.2.2) hparts hinner
  have hpred := ComputableInPolyTime.bool_not.comp' hany
  have hres := ComputableInPolyTime.filterWithInput (encA := encIdxEdge)
    (test := fun (p : List (ℕ × ℕ) × List (List ℕ)) (e : ℕ × ℕ) =>
      !p.2.any fun P => edListMem P e.1 && edListMem P e.2)
    (ComputableInPolyTime.fst (encList encIdxEdge) (encList encIdxList)) hpred
  have hfun : (fun p : List (ℕ × ℕ) × List (List ℕ) => edCutIndices p.1 p.2) =
      fun p => p.1.filter fun e => !p.2.any fun P => edListMem P e.1 && edListMem P e.2 :=
    funext fun _ => rfl
  rw [hfun]; exact hres

/-- **Unconditional polynomial-time computability of Theorem 3.1 (`polyTimeED`)**. -/
theorem computableInPolyTime_polyTimeED :
    ComputableInPolyTime
      (fun x : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) =>
        polyTimeED x.1.1 x.1.2 x.2.1 x.2.2)
      encEDIn encEDOut := by
  have hG := (ComputableInPolyTime.fst encGraph (encList encNat)).comp'
    (ComputableInPolyTime.fst (encPair encGraph (encList encNat)) (encPair encNat encNat))
  have hA := (ComputableInPolyTime.snd encGraph (encList encNat)).comp'
    (ComputableInPolyTime.fst (encPair encGraph (encList encNat)) (encPair encNat encNat))
  have hpq := ComputableInPolyTime.snd (encPair encGraph (encList encNat)) (encPair encNat encNat)
  have hvs := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp' hG
  have hn := (ComputableInPolyTime.length_list encNat).comp' hvs
  have hedges := computableInPolyTime_edGraphEdges.comp' hG
  have hA_q := hA.comp' (ComputableInPolyTime.fst encEDIn encUnary)
  have hA_idx := ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encNat)
    (f := fun (x : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ)) (i : ℕ) => x.1.2.getD i 0)
    (ComputableInPolyTime.range.comp' hn)
    (ComputableInPolyTime.listGetDWithInput hA_q
      (ComputableInPolyTime.snd encEDIn encUnary) (0 : ℕ))
  have hparts := computableInPolyTime_edRunParts.comp' (((hn.prod hedges).prod hA_idx).prod hpq)
  have hcutIdx := computableInPolyTime_edCutIndices.comp' (hedges.prod hparts)
  have hvs_q := hvs.comp' (ComputableInPolyTime.fst encEDIn encIdxEdge)
  have he := ComputableInPolyTime.snd encEDIn encIdxEdge
  have hmap_lbl := (ComputableInPolyTime.listGetDWithInput hvs_q
      ((ComputableInPolyTime.fst encUnary encUnary).comp' he) (0 : ℕ)).prod
    (ComputableInPolyTime.listGetDWithInput hvs_q
      ((ComputableInPolyTime.snd encUnary encUnary).comp' he) (0 : ℕ))
  have hres := ComputableInPolyTime.mapWithInput (encA := encIdxEdge)
    (encB := encPair encNat encNat)
    (f := fun (x : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ)) (e : ℕ × ℕ) =>
      (x.1.1.distinctVertices.getD e.1 0, x.1.1.distinctVertices.getD e.2 0))
    hcutIdx hmap_lbl
  have hfun : (fun x : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) =>
      polyTimeED x.1.1 x.1.2 x.2.1 x.2.2) =
      fun x => (edCutIndices (edGraphEdges x.1.1)
        (edRunParts x.1.1.distinctVertices.length (edGraphEdges x.1.1)
          ((List.range x.1.1.distinctVertices.length).map fun i => x.1.2.getD i 0)
          x.2.1 x.2.2)).map fun e =>
        (x.1.1.distinctVertices.getD e.1 0, x.1.1.distinctVertices.getD e.2 0) :=
    funext fun _ => rfl
  rw [hfun]; exact hres

theorem computableInPolyTime_edDegWeights :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => edDegWeights p.1 p.2)
      (encPair encUnary (encList encIdxEdge)) (encList encNat) := by
  let encP := encPair encUnary (encList encIdxEdge)
  let encQ := encPair encP encUnary
  have hrng := ComputableInPolyTime.range.comp'
    (ComputableInPolyTime.fst encUnary (encList encIdxEdge))
  have hedges := (ComputableInPolyTime.snd encUnary (encList encIdxEdge)).comp'
    (ComputableInPolyTime.fst encP encUnary)
  have hi := (ComputableInPolyTime.snd encP encUnary).comp'
    (ComputableInPolyTime.fst encQ encIdxEdge)
  have he := ComputableInPolyTime.snd encQ encIdxEdge
  have he1 := (ComputableInPolyTime.fst encUnary encUnary).comp' he
  have he2 := (ComputableInPolyTime.snd encUnary encUnary).comp' he
  have hpred := ComputableInPolyTime.bool_or.comp'
    ((computableInPolyTime_unary_eq he1 hi).prod (computableInPolyTime_unary_eq he2 hi))
  have hfilt := ComputableInPolyTime.filterWithInput (encA := encIdxEdge)
    (test := fun (q : (ℕ × List (ℕ × ℕ)) × ℕ) (e : ℕ × ℕ) =>
      decide (e.1 = q.2) || decide (e.2 = q.2)) hedges hpred
  have hdeg := ComputableInPolyTime.unary_to_binary.comp'
    ((ComputableInPolyTime.length_list encIdxEdge).comp' hfilt)
  have hres := ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encNat)
    (f := fun (p : ℕ × List (ℕ × ℕ)) (i : ℕ) =>
      (p.2.filter fun e => decide (e.1 = i) || decide (e.2 = i)).length) hrng hdeg
  have hfun : (fun p : ℕ × List (ℕ × ℕ) => edDegWeights p.1 p.2) =
      fun p => (List.range p.1).map fun i =>
        (p.2.filter fun e => decide (e.1 = i) || decide (e.2 = i)).length := funext fun _ => rfl
  rw [hfun]; exact hres

/-- **Unconditional polynomial-time computability of Theorem 1.1 (`polyTimeFlowExpanderDecomp`)**.
-/
theorem computableInPolyTime_polyTimeFlowExpanderDecomp :
    ComputableInPolyTime
      (fun x : Cslib.Complexity.Graph × (ℕ × ℕ) =>
        polyTimeFlowExpanderDecomp x.1 x.2.1 x.2.2)
      encEDFlowIn encEDOut := by
  have hG := ComputableInPolyTime.fst encGraph (encPair encNat encNat)
  have hpq := ComputableInPolyTime.snd encGraph (encPair encNat encNat)
  have hn := (ComputableInPolyTime.length_list encNat).comp'
    (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp' hG)
  have hedges := computableInPolyTime_edGraphEdges.comp' hG
  have hAdeg := computableInPolyTime_edDegWeights.comp' (hn.prod hedges)
  have hres := computableInPolyTime_polyTimeED.comp' ((hG.prod hAdeg).prod hpq)
  have hfun : (fun x : Cslib.Complexity.Graph × (ℕ × ℕ) =>
      polyTimeFlowExpanderDecomp x.1 x.2.1 x.2.2) =
      fun x => polyTimeED x.1 (edDegWeights x.1.distinctVertices.length (edGraphEdges x.1))
        x.2.1 x.2.2 := funext fun _ => rfl
  rw [hfun]; exact hres

end EDComplexity

end Papers.arxiv_2602_15015
