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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Computability of Graph, Cut, and Heavy-Cut ED Subroutines

This module establishes `Turing.MultiTapeTM.ComputableInPolyTime` for the graph extraction,
cut/touch-weight query, metric ball, and heavy sweep-cut subroutines of `polyTimeED`.
-/

public section

namespace Papers.arxiv_2602_15015

open Turing.MultiTapeTM
open Cslib.Complexity

/-- Encoding for distance matrices `List (List (Option ℕ))`. -/
abbrev encDmat : List (List (Option ℕ)) ↪ List Bool :=
  encList (encList (encOption encNat))

/-- Encoding for unary vertex-index lists `List ℕ`. -/
abbrev encIdxList : List ℕ ↪ List Bool :=
  encList encUnary

section BasicSubroutinesPolyTime

/-- Polynomial-time equality test on unary natural numbers. -/
theorem computableInPolyTime_unary_eq {γ : Type} {encIn : γ ↪ List Bool}
    {f g : γ → ℕ} (hf : ComputableInPolyTime f encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => decide (f x = g x)) encIn encBool := by
  have h1 := ComputableInPolyTime.unary_le' hf hg
  have h2 := ComputableInPolyTime.unary_le' hg hf
  have h := ComputableInPolyTime.bool_and.comp' (h1.prod h2)
  dsimp only at h
  have hfun : (fun x => decide (f x = g x)) =
      fun x => decide (f x ≤ g x) && decide (g x ≤ f x) :=
    funext fun x => by
      by_cases heq : f x = g x
      · simp [heq]
      · simp only [heq, decide_false, Bool.false_eq, Bool.and_eq_false_iff,
          decide_eq_false_iff_not, not_le]
        omega
  rw [hfun]; exact h

private lemma computableInPolyTime_mwuPairs_aux :
    ComputableInPolyTime mwuPairs encUnary (encList encIdxEdge) := by
  have hfun : mwuPairs = fun k =>
      (List.range k).flatMap fun u =>
        ((List.range k).filter fun v => decide (u < v)).map fun v => (u, v) :=
    funext mwuPairs_eq_flatMap
  rw [hfun]; fun_prop

theorem computableInPolyTime_edGraphEdges :
    ComputableInPolyTime edGraphEdges encGraph (encList encIdxEdge) := by
  let encS := encPair encGraph (encList encNat)
  let encQ := encPair encS encIdxEdge
  have hvs := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hpairs := computableInPolyTime_mwuPairs_aux.comp'
    ((ComputableInPolyTime.length_list encNat).comp'
      (ComputableInPolyTime.snd encGraph (encList encNat)))
  have hG := (ComputableInPolyTime.fst encGraph (encList encNat)).comp'
    (ComputableInPolyTime.fst encS encIdxEdge)
  have hL := (ComputableInPolyTime.snd encGraph (encList encNat)).comp'
    (ComputableInPolyTime.fst encS encIdxEdge)
  have huv := ComputableInPolyTime.snd encS encIdxEdge
  have hu := (ComputableInPolyTime.fst encUnary encUnary).comp' huv
  have hv := (ComputableInPolyTime.snd encUnary encUnary).comp' huv
  have hpred := Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp hG
    (ComputableInPolyTime.listGetDWithInput hL hu (0 : ℕ))
    (ComputableInPolyTime.listGetDWithInput hL hv (0 : ℕ))
  have hfilt := ComputableInPolyTime.filterWithInput (encA := encIdxEdge)
    (test := fun (s : Cslib.Complexity.Graph × List ℕ) (uv : ℕ × ℕ) =>
      s.1.adjBool (s.2.getD uv.1 0) (s.2.getD uv.2 0)) hpairs hpred
  have hres := hfilt.comp' ((ComputableInPolyTime.id' (encIn := encGraph)).prod hvs)
  dsimp only at hres
  have hfun : edGraphEdges = fun G =>
      (mwuPairs G.distinctVertices.length).filter fun uv =>
        G.adjBool (G.distinctVertices.getD uv.1 0) (G.distinctVertices.getD uv.2 0) :=
    funext fun _ => rfl
  rw [hfun]; exact hres

theorem computableInPolyTime_edListMem :
    ComputableInPolyTime (fun p : List ℕ × ℕ => edListMem p.1 p.2)
      (encPair encIdxList encUnary) encBool := by
  let encP := encPair encIdxList encUnary
  have h1 := ComputableInPolyTime.snd encP encUnary
  have h2 := (ComputableInPolyTime.snd encIdxList encUnary).comp'
    (ComputableInPolyTime.fst encP encUnary)
  have hpred := computableInPolyTime_unary_eq h1 h2
  have hres := ComputableInPolyTime.anyWithInput (encA := encUnary)
    (test := fun (p : List ℕ × ℕ) (x : ℕ) => decide (x = p.2))
    (ComputableInPolyTime.fst encIdxList encUnary) hpred
  have hfun : (fun p : List ℕ × ℕ => edListMem p.1 p.2) =
      fun p => p.1.any fun x => decide (x = p.2) := funext fun _ => rfl
  rw [hfun]; exact hres

theorem computableInPolyTime_edSubgraphEdges :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × List ℕ => edSubgraphEdges p.1 p.2)
      (encPair (encList encIdxEdge) encIdxList) (encList encIdxEdge) := by
  let encP := encPair (encList encIdxEdge) encIdxList
  let encQ := encPair encP encIdxEdge
  have hpairs := computableInPolyTime_mwuPairs_aux.comp'
    ((ComputableInPolyTime.length_list encUnary).comp'
      (ComputableInPolyTime.snd (encList encIdxEdge) encIdxList))
  have hedges := (ComputableInPolyTime.fst (encList encIdxEdge) encIdxList).comp'
    (ComputableInPolyTime.fst encP encIdxEdge)
  have hr1 := ComputableInPolyTime.fst encQ encIdxEdge
  have hr2 := ComputableInPolyTime.snd encQ encIdxEdge
  have hW := (ComputableInPolyTime.snd (encList encIdxEdge) encIdxList).comp'
    ((ComputableInPolyTime.fst encP encIdxEdge).comp' hr1)
  have huv := (ComputableInPolyTime.snd encP encIdxEdge).comp' hr1
  have ha := ComputableInPolyTime.listGetDWithInput hW
    ((ComputableInPolyTime.fst encUnary encUnary).comp' huv) (0 : ℕ)
  have hb := ComputableInPolyTime.listGetDWithInput hW
    ((ComputableInPolyTime.snd encUnary encUnary).comp' huv) (0 : ℕ)
  have he1 := (ComputableInPolyTime.fst encUnary encUnary).comp' hr2
  have he2 := (ComputableInPolyTime.snd encUnary encUnary).comp' hr2
  have c1 := computableInPolyTime_unary_eq he1 ha
  have c2 := computableInPolyTime_unary_eq he2 hb
  have c3 := computableInPolyTime_unary_eq he1 hb
  have c4 := computableInPolyTime_unary_eq he2 ha
  have hinner := ComputableInPolyTime.bool_or.comp'
    ((ComputableInPolyTime.bool_and.comp' (c1.prod c2)).prod
      (ComputableInPolyTime.bool_and.comp' (c3.prod c4)))
  dsimp only at hinner
  have hpred := ComputableInPolyTime.anyWithInput (encA := encIdxEdge)
    (test := fun (q : (List (ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) (e : ℕ × ℕ) =>
      (decide (e.1 = q.1.2.getD q.2.1 0) && decide (e.2 = q.1.2.getD q.2.2 0)) ||
      (decide (e.1 = q.1.2.getD q.2.2 0) && decide (e.2 = q.1.2.getD q.2.1 0))) hedges hinner
  have hres := ComputableInPolyTime.filterWithInput (encA := encIdxEdge)
    (test := fun (p : List (ℕ × ℕ) × List ℕ) (uv : ℕ × ℕ) => p.1.any fun e =>
      (decide (e.1 = p.2.getD uv.1 0) && decide (e.2 = p.2.getD uv.2 0)) ||
      (decide (e.1 = p.2.getD uv.2 0) && decide (e.2 = p.2.getD uv.1 0))) hpairs hpred
  have hfun : (fun p : List (ℕ × ℕ) × List ℕ => edSubgraphEdges p.1 p.2) =
      fun p => (mwuPairs p.2.length).filter fun uv => p.1.any fun e =>
        (decide (e.1 = p.2.getD uv.1 0) && decide (e.2 = p.2.getD uv.2 0)) ||
        (decide (e.1 = p.2.getD uv.2 0) && decide (e.2 = p.2.getD uv.1 0)) :=
    funext fun _ => rfl
  rw [hfun]; exact hres

theorem computableInPolyTime_edSubgraphWeights :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => edSubgraphWeights p.1 p.2)
      (encPair (encList encNat) encIdxList) (encList encNat) := by
  let encP := encPair (encList encNat) encIdxList
  have hL := (ComputableInPolyTime.fst (encList encNat) encIdxList).comp'
    (ComputableInPolyTime.fst encP encUnary)
  have hget := ComputableInPolyTime.listGetDWithInput hL
    (ComputableInPolyTime.snd encP encUnary) (0 : ℕ)
  have hres := ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encNat)
    (f := fun (p : List ℕ × List ℕ) (v : ℕ) => p.1.getD v 0)
    (ComputableInPolyTime.snd (encList encNat) encIdxList) hget
  have hfun : (fun p : List ℕ × List ℕ => edSubgraphWeights p.1 p.2) =
      fun p => p.2.map fun v => p.1.getD v 0 := funext fun _ => rfl
  rw [hfun]; exact hres

theorem computableInPolyTime_edSubsetMass :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => edSubsetMass p.1 p.2)
      (encPair (encList encNat) encIdxList) encNat := by
  have h := ComputableInPolyTime.binary_sum.comp' computableInPolyTime_edSubgraphWeights
  have hfun : (fun p : List ℕ × List ℕ => edSubsetMass p.1 p.2) =
      fun p => (edSubgraphWeights p.1 p.2).sum := funext fun _ => rfl
  rw [hfun]; exact h

theorem computableInPolyTime_edCutSize :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × List ℕ => edCutSize p.1 p.2)
      (encPair (encList encIdxEdge) encIdxList) encUnary := by
  let encP := encPair (encList encIdxEdge) encIdxList
  have hS := (ComputableInPolyTime.snd (encList encIdxEdge) encIdxList).comp'
    (ComputableInPolyTime.fst encP encIdxEdge)
  have he := ComputableInPolyTime.snd encP encIdxEdge
  have hm1 := computableInPolyTime_edListMem.comp'
    (hS.prod ((ComputableInPolyTime.fst encUnary encUnary).comp' he))
  have hm2 := computableInPolyTime_edListMem.comp'
    (hS.prod ((ComputableInPolyTime.snd encUnary encUnary).comp' he))
  have hnm1 := ComputableInPolyTime.bool_not.comp' hm1
  have hnm2 := ComputableInPolyTime.bool_not.comp' hm2
  have hpred := ComputableInPolyTime.bool_or.comp'
    ((ComputableInPolyTime.bool_and.comp' (hm1.prod hnm2)).prod
      (ComputableInPolyTime.bool_and.comp' (hnm1.prod hm2)))
  dsimp only at hpred
  have hfilt := ComputableInPolyTime.filterWithInput (encA := encIdxEdge)
    (test := fun (p : List (ℕ × ℕ) × List ℕ) (e : ℕ × ℕ) =>
      (edListMem p.2 e.1 && !edListMem p.2 e.2) || (!edListMem p.2 e.1 && edListMem p.2 e.2))
    (ComputableInPolyTime.fst (encList encIdxEdge) encIdxList) hpred
  have hres := (ComputableInPolyTime.length_list encIdxEdge).comp' hfilt
  have hfun : (fun p : List (ℕ × ℕ) × List ℕ => edCutSize p.1 p.2) =
      fun p => (p.1.filter fun e => (edListMem p.2 e.1 && !edListMem p.2 e.2) ||
        (!edListMem p.2 e.1 && edListMem p.2 e.2)).length := funext fun _ => rfl
  rw [hfun]; exact hres

theorem computableInPolyTime_edRemCutSize :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × List ℕ) × List ℕ => edRemCutSize p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encIdxEdge) encIdxList) encIdxList) encUnary := by
  let encP := encPair (encPair (encList encIdxEdge) encIdxList) encIdxList
  have hedges := (ComputableInPolyTime.fst (encList encIdxEdge) encIdxList).comp'
    (ComputableInPolyTime.fst (encPair (encList encIdxEdge) encIdxList) encIdxList)
  have hq1 := ComputableInPolyTime.fst encP encIdxEdge
  have hU := (ComputableInPolyTime.snd (encList encIdxEdge) encIdxList).comp'
    ((ComputableInPolyTime.fst (encPair (encList encIdxEdge) encIdxList) encIdxList).comp' hq1)
  have hS := (ComputableInPolyTime.snd (encPair (encList encIdxEdge) encIdxList) encIdxList).comp'
    hq1
  have he := ComputableInPolyTime.snd encP encIdxEdge
  have he1 := (ComputableInPolyTime.fst encUnary encUnary).comp' he
  have he2 := (ComputableInPolyTime.snd encUnary encUnary).comp' he
  have hu1 := computableInPolyTime_edListMem.comp' (hU.prod he1)
  have hu2 := computableInPolyTime_edListMem.comp' (hU.prod he2)
  have hs1 := computableInPolyTime_edListMem.comp' (hS.prod he1)
  have hs2 := computableInPolyTime_edListMem.comp' (hS.prod he2)
  have hns1 := ComputableInPolyTime.bool_not.comp' hs1
  have hns2 := ComputableInPolyTime.bool_not.comp' hs2
  have hcross := ComputableInPolyTime.bool_or.comp'
    ((ComputableInPolyTime.bool_and.comp' (hs1.prod hns2)).prod
      (ComputableInPolyTime.bool_and.comp' (hns1.prod hs2)))
  have hpred := ComputableInPolyTime.bool_and.comp'
    ((ComputableInPolyTime.bool_and.comp' (hu1.prod hu2)).prod hcross)
  dsimp only at hpred
  have hfilt := ComputableInPolyTime.filterWithInput (encA := encIdxEdge)
    (test := fun (p : (List (ℕ × ℕ) × List ℕ) × List ℕ) (e : ℕ × ℕ) =>
      edListMem p.1.2 e.1 && edListMem p.1.2 e.2 &&
        ((edListMem p.2 e.1 && !edListMem p.2 e.2) || (!edListMem p.2 e.1 && edListMem p.2 e.2)))
    hedges hpred
  have hres := (ComputableInPolyTime.length_list encIdxEdge).comp' hfilt
  have hfun : (fun p : (List (ℕ × ℕ) × List ℕ) × List ℕ => edRemCutSize p.1.1 p.1.2 p.2) =
      fun p => (p.1.1.filter fun e => edListMem p.1.2 e.1 && edListMem p.1.2 e.2 &&
        ((edListMem p.2 e.1 && !edListMem p.2 e.2) ||
          (!edListMem p.2 e.1 && edListMem p.2 e.2))).length := funext fun _ => rfl
  rw [hfun]; exact hres

theorem computableInPolyTime_edTouchWeightInt :
    ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ) × List ℕ) × List ℕ) × List ℕ =>
        edTouchWeightInt p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encIdxEdge) (encList encNat)) encIdxList) encIdxList)
      encNat := by
  let encEL := encPair (encList encIdxEdge) (encList encNat)
  let encELU := encPair encEL encIdxList
  let encP := encPair encELU encIdxList
  have hrng := ComputableInPolyTime.range.comp'
    ((ComputableInPolyTime.length_list encIdxEdge).comp'
      ((ComputableInPolyTime.fst (encList encIdxEdge) (encList encNat)).comp'
        ((ComputableInPolyTime.fst encEL encIdxList).comp'
          (ComputableInPolyTime.fst encELU encIdxList))))
  have hq1 := ComputableInPolyTime.fst encP encUnary
  have hE := (ComputableInPolyTime.fst (encList encIdxEdge) (encList encNat)).comp'
    ((ComputableInPolyTime.fst encEL encIdxList).comp'
      ((ComputableInPolyTime.fst encELU encIdxList).comp' hq1))
  have hU := (ComputableInPolyTime.snd encEL encIdxList).comp'
    ((ComputableInPolyTime.fst encELU encIdxList).comp' hq1)
  have hS := (ComputableInPolyTime.snd encELU encIdxList).comp' hq1
  have hei := ComputableInPolyTime.snd encP encUnary
  have he := ComputableInPolyTime.listGetDWithInput hE hei ((0, 0) : ℕ × ℕ)
  have he1 := (ComputableInPolyTime.fst encUnary encUnary).comp' he
  have he2 := (ComputableInPolyTime.snd encUnary encUnary).comp' he
  have hu1 := computableInPolyTime_edListMem.comp' (hU.prod he1)
  have hu2 := computableInPolyTime_edListMem.comp' (hU.prod he2)
  have hs1 := computableInPolyTime_edListMem.comp' (hS.prod he1)
  have hs2 := computableInPolyTime_edListMem.comp' (hS.prod he2)
  have hpred := ComputableInPolyTime.bool_and.comp'
    ((ComputableInPolyTime.bool_and.comp' (hu1.prod hu2)).prod
      (ComputableInPolyTime.bool_or.comp' (hs1.prod hs2)))
  dsimp only at hpred
  have hfilt := ComputableInPolyTime.filterWithInput (encA := encUnary)
    (test := fun (p : ((List (ℕ × ℕ) × List ℕ) × List ℕ) × List ℕ) (ei : ℕ) =>
      let e := p.1.1.1.getD ei (0, 0)
      edListMem p.1.2 e.1 && edListMem p.1.2 e.2 && (edListMem p.2 e.1 || edListMem p.2 e.2))
    hrng hpred
  have hL := (ComputableInPolyTime.snd (encList encIdxEdge) (encList encNat)).comp'
    ((ComputableInPolyTime.fst encEL encIdxList).comp'
      ((ComputableInPolyTime.fst encELU encIdxList).comp' hq1))
  have hLget := ComputableInPolyTime.listGetDWithInput hL hei (0 : ℕ)
  have hmap := ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encNat)
    (f := fun (p : ((List (ℕ × ℕ) × List ℕ) × List ℕ) × List ℕ) (ei : ℕ) => p.1.1.2.getD ei 0)
    hfilt hLget
  have hres := ComputableInPolyTime.binary_sum.comp' hmap
  dsimp only at hres
  have hfun : (fun p : ((List (ℕ × ℕ) × List ℕ) × List ℕ) × List ℕ =>
      edTouchWeightInt p.1.1.1 p.1.1.2 p.1.2 p.2) =
      fun p => (((List.range p.1.1.1.length).filter fun ei =>
        let e := p.1.1.1.getD ei (0, 0)
        edListMem p.1.2 e.1 && edListMem p.1.2 e.2 &&
          (edListMem p.2 e.1 || edListMem p.2 e.2)).map fun ei => p.1.1.2.getD ei 0).sum :=
    funext fun _ => rfl
  rw [hfun]; exact hres

theorem computableInPolyTime_edInBall :
    ComputableInPolyTime
      (fun p : (List (List (Option ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        edInBall p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair encDmat (encPair encNat encNat)) encIdxEdge) encBool := by
  let encP := encPair (encPair encDmat (encPair encNat encNat)) encIdxEdge
  have h1 := ComputableInPolyTime.fst (encPair encDmat (encPair encNat encNat)) encIdxEdge
  have hDmat := (ComputableInPolyTime.fst encDmat (encPair encNat encNat)).comp' h1
  have hnd := (ComputableInPolyTime.snd encDmat (encPair encNat encNat)).comp' h1
  have hnum := (ComputableInPolyTime.fst encNat encNat).comp' hnd
  have hden := (ComputableInPolyTime.snd encNat encNat).comp' hnd
  have hxu := ComputableInPolyTime.snd (encPair encDmat (encPair encNat encNat)) encIdxEdge
  have hx := (ComputableInPolyTime.fst encUnary encUnary).comp' hxu
  have hu := (ComputableInPolyTime.snd encUnary encUnary).comp' hxu
  have hrow := ComputableInPolyTime.listGetDWithInput hDmat hx ([] : List (Option ℕ))
  have hopt := ComputableInPolyTime.listGetDWithInput hrow hu (none : Option ℕ)
  have hq1 := ComputableInPolyTime.fst encP encNat
  have hf := ComputableInPolyTime.binary_le'
    (ComputableInPolyTime.binary_mul' (hden.comp' hq1) (ComputableInPolyTime.snd encP encNat))
    (hnum.comp' hq1)
  have hmap := ComputableInPolyTime.optionMapWithInput
    (encA := encP) (encB := encNat) (encC := encBool)
    (f := fun (p : (List (List (Option ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) (d : ℕ) =>
      decide (p.1.2.2 * d ≤ p.1.2.1)) hopt hf
  have hres := ComputableInPolyTime.optionGetDWithInput hmap
    (ComputableInPolyTime.const (encIn := encP) (encOut := encBool) false)
  have hfun : (fun p : (List (List (Option ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
      edInBall p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) =
      fun p => (((p.1.1.getD p.2.1 []).getD p.2.2 none).map
        fun d => decide (p.1.2.2 * d ≤ p.1.2.1)).getD false := funext fun _ => rfl
  rw [hfun]; exact hres

theorem computableInPolyTime_edBall :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List (Option ℕ))) × (ℕ × ℕ)) × ℕ =>
        edBall p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair encUnary encDmat) (encPair encNat encNat)) encUnary)
      encIdxList := by
  let encKD := encPair encUnary encDmat
  let encKDN := encPair encKD (encPair encNat encNat)
  let encP := encPair encKDN encUnary
  have hrng := ComputableInPolyTime.range.comp'
    ((ComputableInPolyTime.fst encUnary encDmat).comp'
      ((ComputableInPolyTime.fst encKD (encPair encNat encNat)).comp'
        (ComputableInPolyTime.fst encKDN encUnary)))
  have hq1 := ComputableInPolyTime.fst encP encUnary
  have hDmat := (ComputableInPolyTime.snd encUnary encDmat).comp'
    ((ComputableInPolyTime.fst encKD (encPair encNat encNat)).comp'
      ((ComputableInPolyTime.fst encKDN encUnary).comp' hq1))
  have hnd := (ComputableInPolyTime.snd encKD (encPair encNat encNat)).comp'
    ((ComputableInPolyTime.fst encKDN encUnary).comp' hq1)
  have hx := (ComputableInPolyTime.snd encKDN encUnary).comp' hq1
  have hu := ComputableInPolyTime.snd encP encUnary
  have hpred := computableInPolyTime_edInBall.comp' ((hDmat.prod hnd).prod (hx.prod hu))
  dsimp only at hpred
  have hres := ComputableInPolyTime.filterWithInput (encA := encUnary)
    (test := fun (p : ((ℕ × List (List (Option ℕ))) × (ℕ × ℕ)) × ℕ) (u : ℕ) =>
      edInBall p.1.1.2 p.1.2.1 p.1.2.2 p.2 u) hrng hpred
  have hfun : (fun p : ((ℕ × List (List (Option ℕ))) × (ℕ × ℕ)) × ℕ =>
      edBall p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) =
      fun p => (List.range p.1.1.1).filter fun u =>
        edInBall p.1.1.2 p.1.2.1 p.1.2.2 p.2 u := funext fun _ => rfl
  rw [hfun]; exact hres

theorem computableInPolyTime_edHeavyVertex :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List (Option ℕ))) × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        edHeavyVertex p.1.1.1 p.1.1.2 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair (encPair encUnary encDmat) (encList encNat))
        (encPair (encPair encNat encNat) encNat))
      (encOption encUnary) := by
  let encKD := encPair encUnary encDmat
  let encKDA := encPair encKD (encList encNat)
  let encPQS := encPair (encPair encNat encNat) encNat
  let encP := encPair encKDA encPQS
  let encQ := encPair encP encUnary
  have hrng := ComputableInPolyTime.range.comp'
    ((ComputableInPolyTime.fst encUnary encDmat).comp'
      ((ComputableInPolyTime.fst encKD (encList encNat)).comp'
        (ComputableInPolyTime.fst encKDA encPQS)))
  have hq1 := ComputableInPolyTime.fst encP encUnary
  have hx := ComputableInPolyTime.snd encP encUnary
  have hkD := (ComputableInPolyTime.fst encKD (encList encNat)).comp'
    ((ComputableInPolyTime.fst encKDA encPQS).comp' hq1)
  have hA := (ComputableInPolyTime.snd encKD (encList encNat)).comp'
    ((ComputableInPolyTime.fst encKDA encPQS).comp' hq1)
  have hpqS := (ComputableInPolyTime.snd encKDA encPQS).comp' hq1
  have hp' := (ComputableInPolyTime.fst encNat encNat).comp'
    ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp' hpqS)
  have hq := (ComputableInPolyTime.snd encNat encNat).comp'
    ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp' hpqS)
  have hSL := (ComputableInPolyTime.snd (encPair encNat encNat) encNat).comp' hpqS
  have hW := ComputableInPolyTime.binary_sum.comp' hA
  have hAx := ComputableInPolyTime.listGetDWithInput hA hx (0 : ℕ)
  have hpos := ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.const (encIn := encQ) (encOut := encNat) (0 : ℕ)) hAx
  have hnum := ComputableInPolyTime.binary_mul' hq hSL
  have hden := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.const (encIn := encQ) (encOut := encNat) (4 : ℕ)) hp') hW
  have hball := computableInPolyTime_edBall.comp' ((hkD.prod (hnum.prod hden)).prod hx)
  have hmass := computableInPolyTime_edSubsetMass.comp' (hA.prod hball)
  have h2mass := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.const (encIn := encQ) (encOut := encNat) (2 : ℕ)) hmass
  have hheavy := ComputableInPolyTime.binary_le' hW h2mass
  have hpred := ComputableInPolyTime.bool_and.comp' (hpos.prod hheavy)
  dsimp only at hpred
  have hfilt := ComputableInPolyTime.filterWithInput (encA := encUnary)
    (test := fun (p : ((ℕ × List (List (Option ℕ))) × List ℕ) × ((ℕ × ℕ) × ℕ)) (x : ℕ) =>
      decide (0 < p.1.2.getD x 0) &&
        decide (p.1.2.sum ≤ 2 * edSubsetMass p.1.2
          (edBall p.1.1.1 p.1.1.2 (p.2.1.2 * p.2.2) (4 * p.2.1.1 * p.1.2.sum) x))) hrng hpred
  have hmap := ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encOption encUnary)
    (f := fun (_ : ((ℕ × List (List (Option ℕ))) × List ℕ) × ((ℕ × ℕ) × ℕ)) (x : ℕ) =>
      Option.some x) hfilt
    ((ComputableInPolyTime.optionSome encUnary).comp' (ComputableInPolyTime.snd encP encUnary))
  have hres := (ComputableInPolyTime.headD (encA := encOption encUnary)
    (encL := encList (encOption encUnary)) (none : Option ℕ)).comp' hmap
  have hfun : (fun p : ((ℕ × List (List (Option ℕ))) × List ℕ) × ((ℕ × ℕ) × ℕ) =>
      edHeavyVertex p.1.1.1 p.1.1.2 p.1.2 p.2.1.1 p.2.1.2 p.2.2) =
      fun p => (((List.range p.1.1.1).filter fun x => decide (0 < p.1.2.getD x 0) &&
        decide (p.1.2.sum ≤ 2 * edSubsetMass p.1.2
          (edBall p.1.1.1 p.1.1.2 (p.2.1.2 * p.2.2) (4 * p.2.1.1 * p.1.2.sum) x))).map
        Option.some).headD none := funext fun _ => rfl
  rw [hfun]; exact hres

theorem computableInPolyTime_optMinNat :
    ComputableInPolyTime (fun p : Option ℕ × Option ℕ => optMinNat p.1 p.2)
      (encPair (encOption encNat) (encOption encNat)) (encOption encNat) := by
  let encP := encPair (encOption encNat) (encOption encNat)
  have ha := ComputableInPolyTime.fst (encOption encNat) (encOption encNat)
  have hb := ComputableInPolyTime.snd (encOption encNat) (encOption encNat)
  have haS := ComputableInPolyTime.optionIsSome ha
  have hbS := ComputableInPolyTime.optionIsSome hb
  have haV := ComputableInPolyTime.optionGetDWithInput ha
    (ComputableInPolyTime.const (encIn := encP) (encOut := encNat) (0 : ℕ))
  have hbV := ComputableInPolyTime.optionGetDWithInput hb
    (ComputableInPolyTime.const (encIn := encP) (encOut := encNat) (0 : ℕ))
  have hle := ComputableInPolyTime.binary_le' haV hbV
  have hmin := (ComputableInPolyTime.optionSome encNat).comp' (hle.ite haV hbV)
  have hres := haS.ite (hbS.ite hmin ha) hb
  have hfun : (fun p : Option ℕ × Option ℕ => optMinNat p.1 p.2) =
      fun p => if p.1.isSome then
        if p.2.isSome then
          some (if decide (p.1.getD 0 ≤ p.2.getD 0) then p.1.getD 0 else p.2.getD 0)
        else p.1 else p.2 := funext fun _ => rfl
  rw [hfun]; exact hres

private lemma length_encList_elem_le {α : Type} (enc : α ↪ List Bool) {l : List α} {a : α}
    (ha : a ∈ l) : (enc a).length ≤ (encList enc l).length := by
  rw [length_encList]
  have hle := List.le_sum_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩ :
    2 * (enc a).length + 1 ∈ l.map fun x => 2 * (enc x).length + 1)
  omega

private lemma length_encNat_of_dmat_lookup {Dmat : List (List (Option ℕ))} {w v d : ℕ}
    (h : (Dmat.getD w []).getD v none = some d) :
    (encNat d).length ≤ (encDmat Dmat).length := by
  by_cases hw : w < Dmat.length
  · rw [List.getD_eq_getElem Dmat [] hw] at h
    set row := Dmat[w]
    by_cases hv : v < row.length
    · rw [List.getD_eq_getElem row none hv] at h
      have h1 : (encOption encNat (some d)).length ≤ (encList (encOption encNat) row).length := by
        rw [← h]; exact length_encList_elem_le (encOption encNat) (List.getElem_mem hv)
      have h2 : (encList (encOption encNat) row).length ≤ (encDmat Dmat).length :=
        length_encList_elem_le (encList (encOption encNat)) (List.getElem_mem hw)
      simp only [encOption_some, List.length_cons] at h1
      omega
    · rw [List.getD_eq_default row none (by omega)] at h; cases h
  · rw [List.getD_eq_default Dmat [] (by omega)] at h; simp at h

theorem computableInPolyTime_edDistToSetOpt :
    ComputableInPolyTime
      (fun p : (List (List (Option ℕ)) × List ℕ) × ℕ => edDistToSetOpt p.1.1 p.1.2 p.2)
      (encPair (encPair encDmat encIdxList) encUnary) (encOption encNat) := by
  let encP := encPair (encPair encDmat encIdxList) encUnary
  let encPar := encPair encDmat encUnary
  let encPS := encPair encPar (encOption encNat)
  have hDmat := (ComputableInPolyTime.fst encDmat encIdxList).comp'
    (ComputableInPolyTime.fst (encPair encDmat encIdxList) encUnary)
  have hK := (ComputableInPolyTime.snd encDmat encIdxList).comp'
    (ComputableInPolyTime.fst (encPair encDmat encIdxList) encUnary)
  have hv := ComputableInPolyTime.snd (encPair encDmat encIdxList) encUnary
  have hpar := (ComputableInPolyTime.fst encPar (encOption encNat)).comp'
    (ComputableInPolyTime.fst encPS encUnary)
  have hst := (ComputableInPolyTime.snd encPar (encOption encNat)).comp'
    (ComputableInPolyTime.fst encPS encUnary)
  have hw := ComputableInPolyTime.snd encPS encUnary
  have hDm := (ComputableInPolyTime.fst encDmat encUnary).comp' hpar
  have hv' := (ComputableInPolyTime.snd encDmat encUnary).comp' hpar
  have hrow := ComputableInPolyTime.listGetDWithInput hDm hw ([] : List (Option ℕ))
  have hopt := ComputableInPolyTime.listGetDWithInput hrow hv' (none : Option ℕ)
  have hstep := computableInPolyTime_optMinNat.comp' (hst.prod hopt)
  dsimp only at hstep
  have hfold := (ComputableInPolyTime.foldlWith_spec
    (encIn := encP) (encA := encUnary) (encB := encOption encNat)
    (encL := encIdxList) (encP := encPar)
    (par := fun p => (p.1.1, p.2)) (list := fun p => p.1.2)
    (init := fun _ => none)
    (step := fun par st w => optMinNat st ((par.1.getD w []).getD par.2 none))
    (hDmat.prod hv) hK
    (ComputableInPolyTime.const (encIn := encP) (encOut := encOption encNat) none) hstep
    (invariant := fun p _ st =>
      st = none ∨ ∃ d, st = some d ∧ (encNat d).length ≤ (encDmat p.1.1).length)
    (hbase := fun _ => Or.inl rfl)
    (hpreserve := fun p _ st w _ hinv => by
      dsimp only
      cases ho : (p.1.1.getD w []).getD p.2 none with
      | none =>
        rcases hinv with rfl | ⟨d, rfl, hd⟩
        · left; exact optMinNat_none_left none
        · right; exact ⟨d, optMinNat_none_right (some d), hd⟩
      | some d2 =>
        have hd2 := length_encNat_of_dmat_lookup ho
        rcases hinv with rfl | ⟨d1, rfl, hd1⟩
        · right; exact ⟨d2, optMinNat_none_left (some d2), hd2⟩
        · right
          rw [optMinNat_some_some]
          rcases le_total d1 d2 with hle | hle
          · exact ⟨d1, by rw [Nat.min_eq_left hle], hd1⟩
          · exact ⟨d2, by rw [Nat.min_eq_right hle], hd2⟩)
    (size := fun p => (encP p).length + 2)
    (hsize := PolyBounded.of_forall_le 2 1 fun _ => by ring_nf; omega)
    (hbound := fun p _ st _ hinv => by
      have hDm_le : (encDmat p.1.1).length ≤ (encP p).length :=
        (length_le_encPair_left encDmat encIdxList p.1).trans
          (length_le_encPair_left (encPair encDmat encIdxList) encUnary p)
      rcases hinv with rfl | ⟨d, rfl, hd⟩
      · simp [encOption_none]
      · simp only [encOption_some, List.length_cons]; omega)).1
  have hfun : (fun p : (List (List (Option ℕ)) × List ℕ) × ℕ => edDistToSetOpt p.1.1 p.1.2 p.2) =
      fun p => p.1.2.foldl (fun acc w => optMinNat acc ((p.1.1.getD w []).getD p.2 none)) none :=
    funext fun _ => rfl
  rw [hfun]; exact hfold

theorem computableInPolyTime_edHeavySweepCut :
    ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List (List (Option ℕ))) × List ℕ) ×
          (((ℕ × ℕ) × ℕ) × ℕ) =>
        edHeavySweepCut p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encPair (encPair (encPair (encPair encUnary (encList encIdxEdge)) encDmat) (encList encNat))
        (encPair (encPair (encPair encNat encNat) encNat) encUnary))
      encIdxList := by
  let encGE := encPair encUnary (encList encIdxEdge)
  let encGED := encPair encGE encDmat
  let encGEDA := encPair encGED (encList encNat)
  let encPQS := encPair (encPair encNat encNat) encNat
  let encPQSX := encPair encPQS encUnary
  let encP := encPair encGEDA encPQSX
  have h1 := ComputableInPolyTime.fst encGEDA encPQSX
  have h2 := ComputableInPolyTime.snd encGEDA encPQSX
  have hGE := (ComputableInPolyTime.fst encGE encDmat).comp'
    ((ComputableInPolyTime.fst encGED (encList encNat)).comp' h1)
  have hk := (ComputableInPolyTime.fst encUnary (encList encIdxEdge)).comp' hGE
  have hedges := (ComputableInPolyTime.snd encUnary (encList encIdxEdge)).comp' hGE
  have hDmat := (ComputableInPolyTime.snd encGE encDmat).comp'
    ((ComputableInPolyTime.fst encGED (encList encNat)).comp' h1)
  have hA := (ComputableInPolyTime.snd encGED (encList encNat)).comp' h1
  have hpqS := (ComputableInPolyTime.fst encPQS encUnary).comp' h2
  have hx0 := (ComputableInPolyTime.snd encPQS encUnary).comp' h2
  have hp' := (ComputableInPolyTime.fst encNat encNat).comp'
    ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp' hpqS)
  have hq := (ComputableInPolyTime.snd encNat encNat).comp'
    ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp' hpqS)
  have hSL := (ComputableInPolyTime.snd (encPair encNat encNat) encNat).comp' hpqS
  have hW := ComputableInPolyTime.binary_sum.comp' hA
  have hnum := ComputableInPolyTime.binary_mul' hq hSL
  have hden := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.const (encIn := encP) (encOut := encNat) (4 : ℕ)) hp') hW
  have hK := computableInPolyTime_edBall.comp' (((hk.prod hDmat).prod (hnum.prod hden)).prod hx0)
  have hrng := ComputableInPolyTime.range.comp' hk
  dsimp only at hW hK hrng
  have hstep_dK := computableInPolyTime_edDistToSetOpt.comp'
    (((hDmat.comp' (ComputableInPolyTime.fst encP encUnary)).prod
        (hK.comp' (ComputableInPolyTime.fst encP encUnary))).prod
      (ComputableInPolyTime.snd encP encUnary))
  dsimp only at hstep_dK
  have hdK := ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encOption encNat)
    (f := fun (p : (((ℕ × List (ℕ × ℕ)) × List (List (Option ℕ))) × List ℕ) ×
        (((ℕ × ℕ) × ℕ) × ℕ)) (v : ℕ) =>
      edDistToSetOpt p.1.1.2
        (edBall p.1.1.1.1 p.1.1.2 (p.2.1.1.2 * p.2.1.2)
          (4 * p.2.1.1.1 * p.1.2.sum) p.2.2) v) hrng hstep_dK
  -- Build candidate list from `(p, dK)`.
  let encS := encPair encP (encList (encOption encNat))
  let encSQ := encPair encS encUnary
  let encSR := encPair encSQ encUnary
  have hr_s := hrng.comp' (ComputableInPolyTime.fst encP (encList (encOption encNat)))
  have hdK_sq := (ComputableInPolyTime.snd encP (encList (encOption encNat))).comp'
    (ComputableInPolyTime.fst encS encUnary)
  have hp_U := ComputableInPolyTime.optionIsSome
    (ComputableInPolyTime.listGetDWithInput hdK_sq (ComputableInPolyTime.snd encS encUnary)
      (none : Option ℕ))
  have hU_s := ComputableInPolyTime.filterWithInput (encA := encUnary)
    (test := fun (s : ((((ℕ × List (ℕ × ℕ)) × List (List (Option ℕ))) × List ℕ) ×
        (((ℕ × ℕ) × ℕ) × ℕ)) × List (Option ℕ)) (v : ℕ) => (s.2.getD v none).isSome) hr_s hp_U
  have hr2 := hr_s.comp' (ComputableInPolyTime.fst encS encUnary)
  have hdK_r := hdK_sq.comp' (ComputableInPolyTime.fst encSQ encUnary)
  have hy_r := (ComputableInPolyTime.snd encS encUnary).comp'
    (ComputableInPolyTime.fst encSQ encUnary)
  have hv_r := ComputableInPolyTime.snd encSQ encUnary
  have hdv := ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.listGetDWithInput hdK_r hv_r (none : Option ℕ))
    (ComputableInPolyTime.const (encIn := encSR) (encOut := encNat) (0 : ℕ))
  have hdy := ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.listGetDWithInput hdK_r hy_r (none : Option ℕ))
    (ComputableInPolyTime.const (encIn := encSR) (encOut := encNat) (0 : ℕ))
  have hpred_lv := ComputableInPolyTime.binary_le' hdv hdy
  have hlevel := ComputableInPolyTime.filterWithInput (encA := encUnary)
    (test := fun (q : (((((ℕ × List (ℕ × ℕ)) × List (List (Option ℕ))) × List ℕ) ×
        (((ℕ × ℕ) × ℕ) × ℕ)) × List (Option ℕ)) × ℕ) (v : ℕ) =>
      decide ((q.1.2.getD v none).getD 0 ≤ (q.1.2.getD q.2 none).getD 0)) hr2 hpred_lv
  have hlevels_s := ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encIdxList)
    (f := fun (s : ((((ℕ × List (ℕ × ℕ)) × List (List (Option ℕ))) × List ℕ) ×
        (((ℕ × ℕ) × ℕ) × ℕ)) × List (Option ℕ)) (y : ℕ) =>
      (List.range s.1.1.1.1.1).filter fun v =>
        decide ((s.2.getD v none).getD 0 ≤ (s.2.getD y none).getD 0)) hr_s hlevel
  have hcands := ((ComputableInPolyTime.cons encIdxList).comp' (hU_s.prod hlevels_s)).comp'
    ((ComputableInPolyTime.id' (encIn := encP)).prod hdK)
  dsimp only at hcands
  let encQ := encPair encP encIdxList
  have hq1 := ComputableInPolyTime.fst encP encIdxList
  have hS := ComputableInPolyTime.snd encP encIdxList
  have hAq := hA.comp' hq1
  have hWq := hW.comp' hq1
  have hEq := hedges.comp' hq1
  have hpq := hp'.comp' hq1
  have hqq := hq.comp' hq1
  have hmS := computableInPolyTime_edSubsetMass.comp' (hAq.prod hS)
  have hmC := ComputableInPolyTime.binary_sub' hWq hmS
  have hmn := (ComputableInPolyTime.binary_le' hmS hmC).ite hmS hmC
  have hcut := ComputableInPolyTime.unary_to_binary.comp'
    (computableInPolyTime_edCutSize.comp' (hEq.prod hS))
  have hc1 := ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.const (encIn := encQ) (encOut := encNat) (0 : ℕ)) hmS
  have hc2 := ComputableInPolyTime.binary_lt' hmS hWq
  have hc3 := ComputableInPolyTime.binary_le'
    (ComputableInPolyTime.binary_mul' hqq hcut)
    (ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.const (encIn := encQ) (encOut := encNat) (12 : ℕ)) hpq) hmn)
  have hgood_pred := ComputableInPolyTime.bool_and.comp'
    ((ComputableInPolyTime.bool_and.comp' (hc1.prod hc2)).prod hc3)
  have hgood := ComputableInPolyTime.filterWithInput (encA := encIdxList)
    (test := fun (p : (((ℕ × List (ℕ × ℕ)) × List (List (Option ℕ))) × List ℕ) ×
        (((ℕ × ℕ) × ℕ) × ℕ)) (S : List ℕ) =>
      let mS := edSubsetMass p.1.2 S
      let mC := p.1.2.sum - mS
      let mn := if decide (mS ≤ mC) then mS else mC
      decide (0 < mS) && decide (mS < p.1.2.sum) &&
        decide (p.2.1.1.2 * edCutSize p.1.1.1.2 S ≤ 12 * p.2.1.1.1 * mn)) hcands hgood_pred
  have hres := (ComputableInPolyTime.headD (encA := encIdxList) (encL := encList encIdxList)
    ([] : List ℕ)).comp' hgood
  have hfun : (fun p : (((ℕ × List (ℕ × ℕ)) × List (List (Option ℕ))) × List ℕ) ×
      (((ℕ × ℕ) × ℕ) × ℕ) =>
      edHeavySweepCut p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2) =
      fun p =>
        let dK := (List.range p.1.1.1.1).map fun v =>
          edDistToSetOpt p.1.1.2
            (edBall p.1.1.1.1 p.1.1.2 (p.2.1.1.2 * p.2.1.2)
              (4 * p.2.1.1.1 * p.1.2.sum) p.2.2) v
        ((((List.range p.1.1.1.1).filter fun v => (dK.getD v none).isSome) ::
          (List.range p.1.1.1.1).map fun y =>
            (List.range p.1.1.1.1).filter fun v =>
              decide ((dK.getD v none).getD 0 ≤ (dK.getD y none).getD 0)).filter fun S =>
          let mS := edSubsetMass p.1.2 S
          let mC := p.1.2.sum - mS
          let mn := if decide (mS ≤ mC) then mS else mC
          decide (0 < mS) && decide (mS < p.1.2.sum) &&
            decide (p.2.1.1.2 * edCutSize p.1.1.1.2 S ≤ 12 * p.2.1.1.1 * mn)).headD [] :=
    funext fun _ => rfl
  rw [hfun]; exact hres

end BasicSubroutinesPolyTime

end Papers.arxiv_2602_15015
