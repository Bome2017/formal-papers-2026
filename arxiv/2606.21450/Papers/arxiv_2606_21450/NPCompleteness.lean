module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Costa Martins, Tim Willemse,
   "Minimal and Canonical Quotients for Simulation Equivalences", arXiv:2606.21450,
   https://arxiv.org/abs/2606.21450. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21450.Hardness
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Size
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# NP Membership and NP-Completeness of Simulation Minimisation

This module proves that the simulation-minimisation decision problem `MinimisationProblem x`
belongs to `NP` (`minimisation_mem_NP`) and, combining with Theorem `minhard`
(`minimisation_npHard`), is `NP`-complete (`minimisation_npComplete`) for both weak simulation
(`SimKind.weakSim`) and coupled simulation (`SimKind.coupledSim`), matching the abstract and
Section 6 conclusion of *Minimal and Canonical Quotients for Simulation Equivalences*
(`main.tex:29-31, 1162`). It also provides concrete YES/NO non-vacuity witnesses
(`nonvacuity_minimisation_yes_no`).

## Main definitions

* `Papers.arxiv_2606_21450.UState`, `Papers.arxiv_2606_21450.MinWitness`,
  `Papers.arxiv_2606_21450.encMinWitness`: disjoint-union state tags and NP certificates
  encoding a candidate smaller LTS `(n', T')`, an `x`-simulation relation `R`, and explicit
  `τ`-path certificates.
* `Papers.arxiv_2606_21450.minCheck`: polynomial-time verifier checking size bounds,
  `τ`-path certificates, simulation, and (when `x = coupledSim`) coupling.

## Main results

* `Papers.arxiv_2606_21450.minimisation_mem_NP`: `MinimisationProblem x ∈ NP`.
* `Papers.arxiv_2606_21450.minimisation_npComplete`: `MinimisationProblem x` is `NP`-complete.
* `Papers.arxiv_2606_21450.nonvacuity_minimisation_yes_no`: concrete YES and NO instances of
  `MinimisationProblem x`.
-/

namespace Papers.arxiv_2606_21450

open Cslib Cslib.LTS Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

public section

/-! ### NP witness representation, encoding, decoder, and verifier -/

/-- Tagged disjoint-union state `(side, id)`: `false` denotes a state label of the input `FinLTS`,
`true` denotes a state index `< n'` of the candidate smaller LTS. -/
abbrev UState : Type := Bool × ℕ

/-- Framed encoding of a tagged disjoint-union state. -/
abbrev encUState : UState ↪ List Bool := encPair encBool encNat

/-- Framed encoding of a transition triple `(src, act, dst)`. -/
abbrev encEdge : (ℕ × ℕ × ℕ) ↪ List Bool := encPair encNat (encPair encNat encNat)

/-- NP witness for `MinimisationProblem x`: candidate state count `n'` and transition list `T'`,
together with an `x`-simulation list `R` on the disjoint union and explicit `τ`-path certificates
`(src, dst, path)`. -/
abbrev MinWitness : Type :=
  (ℕ × List (ℕ × ℕ × ℕ)) ×
    (List (UState × UState) × List (UState × UState × List UState))

/-- Framed encoding of `MinWitness`. -/
abbrev encMinWitness : MinWitness ↪ List Bool :=
  encPair (encPair encNat (encList encEdge))
    (encPair (encList (encPair encUState encUState))
      (encList (encPair encUState (encPair encUState (encList encUState)))))

/-- Check whether `p : UState` is a valid state in `G ⊕ Fin n'`. -/
def validState (G : FinLTS) (n' : ℕ) (p : UState) : Bool :=
  if p.1 then decide (p.2 < n') else decide (p.2 ∈ G.init :: G.states)

/-- Check whether `(p, a, q)` is a valid transition in `G ⊕ (Fin n', T')`. -/
def hasEdge (G : FinLTS) (n' : ℕ) (T' : List (ℕ × ℕ × ℕ))
    (p : UState) (a : ℕ) (q : UState) : Bool :=
  validState G n' p && validState G n' q &&
    if p.1 then q.1 && decide ((p.2, a, q.2) ∈ T')
    else !q.1 && decide ((p.2, a, q.2) ∈ G.transitions)

/-- Check whether `(p, q, path)` certifies a `τ`-path from `p` to `q` in `G ⊕ (Fin n', T')`. -/
def validTauPath (G : FinLTS) (n' : ℕ) (T' : List (ℕ × ℕ × ℕ))
    (entry : UState × UState × List UState) : Bool :=
  !entry.2.2.isEmpty &&
  decide (entry.2.2.headD entry.1 = entry.1) &&
  decide (entry.2.2.reverse.headD entry.2.1 = entry.2.1) &&
  validState G n' entry.1 &&
  (entry.2.2.zip entry.2.2.tail).all fun e => hasEdge G n' T' e.1 0 e.2

/-- Check whether state `q` can match an `a`-transition to `p'` using certified `τ`-reachability
pairs `tauPairs` and simulation relation `R`. -/
def matchesWeakStep (G : FinLTS) (n' : ℕ) (T' : List (ℕ × ℕ × ℕ))
    (R : List (UState × UState)) (tauPairs : List (UState × UState))
    (q p' : UState) (a : ℕ) : Bool :=
  if decide (a = 0) then
    tauPairs.any fun e => decide (e.1 = q) && decide ((p', e.2) ∈ R)
  else
    tauPairs.any fun e1 =>
      decide (e1.1 = q) &&
      (if q.1 then T' else G.transitions).any fun tr =>
        decide (tr.1 = e1.2.2) && decide (tr.2.1 = a) &&
        validState G n' (q.1, tr.2.2) &&
        tauPairs.any fun e2 =>
          decide (e2.1 = (q.1, tr.2.2)) && decide ((p', e2.2) ∈ R)

/-- Check the weak simulation condition for every pair `(p, q) ∈ R`. -/
def checkSim (G : FinLTS) (n' : ℕ) (T' : List (ℕ × ℕ × ℕ))
    (R : List (UState × UState)) (tauPairs : List (UState × UState)) : Bool :=
  R.all fun pq =>
    (if pq.1.1 then T' else G.transitions).all fun tr =>
      if decide (tr.1 = pq.1.2) && validState G n' (pq.1.1, tr.2.2) then
        matchesWeakStep G n' T' R tauPairs pq.2 (pq.1.1, tr.2.2) tr.2.1
      else
        true

/-- Check the coupling condition when `x = SimKind.coupledSim`. -/
def checkCoupling (x : SimKind) (R : List (UState × UState))
    (tauPairs : List (UState × UState)) : Bool :=
  match x with
  | .weakSim => true
  | .coupledSim =>
    R.all fun pq =>
      tauPairs.any fun e => decide (e.1 = pq.2) && decide ((e.2, pq.1) ∈ R)

/-- Polynomial-time NP witness verifier for `MinimisationProblem x`. -/
def minCheck (x : SimKind) (q : MinimisationInstance × MinWitness) : Bool :=
  let G := q.1.1
  let s := q.1.2.1
  let t := q.1.2.2
  let n' := q.2.1.1
  let T' := q.2.1.2
  let R := q.2.2.1
  let tauPaths := q.2.2.2
  let tauPairs := tauPaths.map fun entry => (entry.1, entry.2.1)
  decide (0 < n') &&
  (decide (n' < s) || (decide (n' = s) && decide (T'.length ≤ t))) &&
  T'.all (fun e => decide (e.1 < n') && decide (e.2.2 < n')) &&
  tauPaths.all (validTauPath G n' T') &&
  R.all (fun pq => validState G n' pq.1 && validState G n' pq.2) &&
  decide (((false, G.init), (true, 0)) ∈ R) &&
  decide (((true, 0), (false, G.init)) ∈ R) &&
  checkSim G n' T' R tauPairs &&
  checkCoupling x R tauPairs

/-! ### Polynomial-time computability and total decoder -/

private def decoderUState : Decoder encUState :=
  Decoder.pair Decoder.bool Decoder.nat

private def decoderEdge : Decoder encEdge :=
  Decoder.pair Decoder.nat (Decoder.pair Decoder.nat Decoder.nat)

private def decoderMinWitness : Decoder encMinWitness :=
  Decoder.pair (Decoder.pair Decoder.nat (Decoder.list decoderEdge))
    (Decoder.pair (Decoder.list (Decoder.pair decoderUState decoderUState))
      (Decoder.list (Decoder.pair decoderUState
        (Decoder.pair decoderUState (Decoder.list decoderUState)))))

private theorem allWithInput {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {test : γ → α → Bool} {list : γ → List α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (htest : ComputableInPolyTime (fun p : γ × α => test p.1 p.2) (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).all (test x)) encIn encBool :=
  allWith htest id' hlist

private theorem toNat_hasTau : (HasTau.τ : NatAction).toNat = 0 :=
  (NatAction.toNat_eq_zero_iff HasTau.τ).mpr rfl

private theorem ofNat_zero_eq_tau : NatAction.ofNat 0 = HasTau.τ :=
  (NatAction.toNat_eq_zero_iff _).mp (NatAction.toNat_ofNat 0)

private theorem computableInPolyTime_validState :
    ComputableInPolyTime (fun p : (FinLTS × ℕ) × UState => validState p.1.1 p.1.2 p.2)
      (encPair (encPair encFinLTS encNat) encUState) encBool := by
  unfold validState
  let encIn := encPair (encPair encFinLTS encNat) encUState
  have hG : ComputableInPolyTime (fun p : (FinLTS × ℕ) × UState => p.1.1) encIn encFinLTS :=
    (fst _ _).fst'
  have hn : ComputableInPolyTime (fun p : (FinLTS × ℕ) × UState => p.1.2) encIn encNat :=
    (fst _ _).snd'
  have hu : ComputableInPolyTime (fun p : (FinLTS × ℕ) × UState => p.2) encIn encUState :=
    snd _ _
  have hS : ComputableInPolyTime (fun p : (FinLTS × ℕ) × UState => p.1.1.init :: p.1.1.states)
      encIn (encList encNat) :=
    cons' (computableInPolyTime_finLTSInit.comp hG) (computableInPolyTime_finLTSStates.comp hG)
  exact ite' hu.fst' (binary_lt' hu.snd' hn) (decide_mem hS hu.snd')

private theorem computableInPolyTime_hasEdge :
    ComputableInPolyTime
      (fun p : ((FinLTS × ℕ × List (ℕ × ℕ × ℕ)) × UState) × (ℕ × UState) =>
        hasEdge p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encFinLTS (encPair encNat (encList encEdge))) encUState)
        (encPair encNat encUState)) encBool := by
  unfold hasEdge
  let encCtx := encPair encFinLTS (encPair encNat (encList encEdge))
  let encIn := encPair (encPair encCtx encUState) (encPair encNat encUState)
  have hG : ComputableInPolyTime _ encIn encFinLTS := (fst _ _).fst'.fst'
  have hn : ComputableInPolyTime _ encIn encNat := (fst _ _).fst'.snd'.fst'
  have hT : ComputableInPolyTime _ encIn (encList encEdge) := (fst _ _).fst'.snd'.snd'
  have hp : ComputableInPolyTime _ encIn encUState := (fst _ _).snd'
  have ha : ComputableInPolyTime _ encIn encNat := (snd _ _).fst'
  have hq : ComputableInPolyTime _ encIn encUState := (snd _ _).snd'
  have hv1 := computableInPolyTime_validState.comp ((hG.prod hn).prod hp)
  have hv2 := computableInPolyTime_validState.comp ((hG.prod hn).prod hq)
  have hedge := hp.snd'.prod (ha.prod hq.snd')
  have htrue := bool_and' hq.fst' (decide_mem hT hedge)
  have hfalse := bool_and' (bool_not.comp hq.fst')
    (decide_mem (computableInPolyTime_finLTSTransitions.comp hG) hedge)
  exact bool_and' (bool_and' hv1 hv2) (ite' hp.fst' htrue hfalse)

private theorem computableInPolyTime_validTauPath :
    ComputableInPolyTime
      (fun p : (FinLTS × ℕ × List (ℕ × ℕ × ℕ)) × (UState × UState × List UState) =>
        validTauPath p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encFinLTS (encPair encNat (encList encEdge)))
        (encPair encUState (encPair encUState (encList encUState)))) encBool := by
  unfold validTauPath
  let encCtx := encPair encFinLTS (encPair encNat (encList encEdge))
  let encEnt := encPair encUState (encPair encUState (encList encUState))
  let encIn := encPair encCtx encEnt
  have hCtx : ComputableInPolyTime _ encIn encCtx := fst _ _
  have hG : ComputableInPolyTime _ encIn encFinLTS := hCtx.fst'
  have hn : ComputableInPolyTime _ encIn encNat := hCtx.snd'.fst'
  have hp : ComputableInPolyTime _ encIn encUState := (snd _ _).fst'
  have hq : ComputableInPolyTime _ encIn encUState := (snd _ _).snd'.fst'
  have hpath : ComputableInPolyTime _ encIn (encList encUState) := (snd _ _).snd'.snd'
  have hc1 := bool_not.comp ((listIsEmpty' encUState).comp hpath)
  have hc2 := decide_eq' (listHeadDWithInput hpath hp) hp
  have hc3 := decide_eq' (listHeadDWithInput ((listReverse encUState).comp hpath) hq) hq
  have hc4 := computableInPolyTime_validState.comp ((hG.prod hn).prod hp)
  have hzip : ComputableInPolyTime
      (fun p : (FinLTS × ℕ × List (ℕ × ℕ × ℕ)) × (UState × UState × List UState) =>
        p.2.2.2.zip p.2.2.2.tail) encIn (encList (encPair encUState encUState)) :=
    (zip encUState encUState).comp (hpath.prod ((listTail encUState).comp hpath))
  have hc5 : ComputableInPolyTime
      (fun p : (FinLTS × ℕ × List (ℕ × ℕ × ℕ)) × (UState × UState × List UState) =>
        (p.2.2.2.zip p.2.2.2.tail).all fun e => hasEdge p.1.1 p.1.2.1 p.1.2.2 e.1 0 e.2)
      encIn encBool := by
    refine allWithInput hzip ?_
    have hctx' := (fst encIn (encPair encUState encUState)).fst'
    have he1 := (snd encIn (encPair encUState encUState)).fst'
    have he2 := (snd encIn (encPair encUState encUState)).snd'
    exact computableInPolyTime_hasEdge.comp ((hctx'.prod he1).prod ((const 0).prod he2))
  exact bool_and' (bool_and' (bool_and' (bool_and' hc1 hc2) hc3) hc4) hc5

private abbrev SimCtx : Type :=
  (FinLTS × ℕ × List (ℕ × ℕ × ℕ)) ×
    (List (UState × UState) × List (UState × UState))

private abbrev encSimCtx : SimCtx ↪ List Bool :=
  encPair (encPair encFinLTS (encPair encNat (encList encEdge)))
    (encPair (encList (encPair encUState encUState)) (encList (encPair encUState encUState)))

private theorem computableInPolyTime_matchesWeakStep :
    ComputableInPolyTime
      (fun p : SimCtx × (UState × UState × ℕ) =>
        matchesWeakStep p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encSimCtx (encPair encUState (encPair encUState encNat))) encBool := by
  unfold matchesWeakStep
  let encArg := encPair encUState (encPair encUState encNat)
  let encIn := encPair encSimCtx encArg
  have hG : ComputableInPolyTime _ encIn encFinLTS := (fst _ _).fst'.fst'
  have hn : ComputableInPolyTime _ encIn encNat := (fst _ _).fst'.snd'.fst'
  have hT : ComputableInPolyTime _ encIn (encList encEdge) := (fst _ _).fst'.snd'.snd'
  have hR : ComputableInPolyTime _ encIn (encList (encPair encUState encUState)) :=
    (fst _ _).snd'.fst'
  have htp : ComputableInPolyTime _ encIn (encList (encPair encUState encUState)) :=
    (fst _ _).snd'.snd'
  have hq : ComputableInPolyTime _ encIn encUState := (snd _ _).fst'
  have hp' : ComputableInPolyTime _ encIn encUState := (snd _ _).snd'.fst'
  have ha : ComputableInPolyTime _ encIn encNat := (snd _ _).snd'.snd'
  have hbranch0 : ComputableInPolyTime
      (fun p : SimCtx × (UState × UState × ℕ) =>
        p.1.2.2.any fun e => decide (e.1 = p.2.1) && decide ((p.2.2.1, e.2) ∈ p.1.2.1))
      encIn encBool := by
    refine anyWithInput htp ?_
    have hf := fst encIn (encPair encUState encUState)
    have hs := snd encIn (encPair encUState encUState)
    exact bool_and' (decide_eq' hs.fst' (hq.comp hf))
      (decide_mem (hR.comp hf) ((hp'.comp hf).prod hs.snd'))
  have hbranchVis : ComputableInPolyTime
      (fun p : SimCtx × (UState × UState × ℕ) =>
        p.1.2.2.any fun e1 =>
          decide (e1.1 = p.2.1) &&
          (if p.2.1.1 then p.1.1.2.2 else p.1.1.1.transitions).any fun tr =>
            decide (tr.1 = e1.2.2) && decide (tr.2.1 = p.2.2.2) &&
            validState p.1.1.1 p.1.1.2.1 (p.2.1.1, tr.2.2) &&
            p.1.2.2.any fun e2 =>
              decide (e2.1 = (p.2.1.1, tr.2.2)) && decide ((p.2.2.1, e2.2) ∈ p.1.2.1))
      encIn encBool := by
    refine anyWithInput htp ?_
    let enc1 := encPair encIn (encPair encUState encUState)
    have hf1 : ComputableInPolyTime _ enc1 encIn := fst _ _
    have he1 : ComputableInPolyTime _ enc1 (encPair encUState encUState) := snd _ _
    have hedgList : ComputableInPolyTime _ enc1 (encList encEdge) :=
      ite' (hq.fst'.comp hf1) (hT.comp hf1)
        (computableInPolyTime_finLTSTransitions.comp (hG.comp hf1))
    refine bool_and' (decide_eq' he1.fst' (hq.comp hf1)) (anyWithInput hedgList ?_)
    let enc2 := encPair enc1 encEdge
    have hf2 : ComputableInPolyTime _ enc2 enc1 := fst _ _
    have htr : ComputableInPolyTime _ enc2 encEdge := snd _ _
    have hdst : ComputableInPolyTime _ enc2 encUState :=
      ((hq.fst'.comp hf1).comp hf2).prod htr.snd'.snd'
    have hinner : ComputableInPolyTime
        (fun w => (w.1.1.1.2.2).any fun e2 =>
          decide (e2.1 = (w.1.1.2.1.1, w.2.2.2)) && decide ((w.1.1.2.2.1, e2.2) ∈ w.1.1.1.2.1))
        enc2 encBool := by
      refine anyWithInput ((htp.comp hf1).comp hf2) ?_
      have hf3 := fst enc2 (encPair encUState encUState)
      have he2 := snd enc2 (encPair encUState encUState)
      exact bool_and' (decide_eq' he2.fst' (hdst.comp hf3))
        (decide_mem (((hR.comp hf1).comp hf2).comp hf3)
          ((((hp'.comp hf1).comp hf2).comp hf3).prod he2.snd'))
    have hval := computableInPolyTime_validState.comp
      ((((hG.comp hf1).comp hf2).prod ((hn.comp hf1).comp hf2)).prod hdst)
    exact bool_and'
      (bool_and' (bool_and' (decide_eq' htr.fst' ((he1.snd'.snd').comp hf2))
        (decide_eq' htr.snd'.fst' ((ha.comp hf1).comp hf2))) hval) hinner
  exact ite' (decide_eq' ha (const 0)) hbranch0 hbranchVis

private theorem computableInPolyTime_checkSim :
    ComputableInPolyTime
      (fun c : SimCtx => checkSim c.1.1 c.1.2.1 c.1.2.2 c.2.1 c.2.2) encSimCtx encBool := by
  unfold checkSim
  have hR : ComputableInPolyTime _ encSimCtx (encList (encPair encUState encUState)) :=
    (snd _ _).fst'
  refine allWithInput hR ?_
  let enc1 := encPair encSimCtx (encPair encUState encUState)
  have hf1 : ComputableInPolyTime _ enc1 encSimCtx := fst _ _
  have hpq : ComputableInPolyTime _ enc1 (encPair encUState encUState) := snd _ _
  have hG : ComputableInPolyTime _ enc1 encFinLTS := hf1.fst'.fst'
  have hn : ComputableInPolyTime _ enc1 encNat := hf1.fst'.snd'.fst'
  have hT : ComputableInPolyTime _ enc1 (encList encEdge) := hf1.fst'.snd'.snd'
  have hedgList : ComputableInPolyTime _ enc1 (encList encEdge) :=
    ite' hpq.fst'.fst' hT (computableInPolyTime_finLTSTransitions.comp hG)
  refine allWithInput hedgList ?_
  let enc2 := encPair enc1 encEdge
  have hf2 : ComputableInPolyTime _ enc2 enc1 := fst _ _
  have htr : ComputableInPolyTime _ enc2 encEdge := snd _ _
  have hp' : ComputableInPolyTime _ enc2 encUState :=
    (hpq.fst'.fst'.comp hf2).prod htr.snd'.snd'
  have hcond := bool_and'
    (decide_eq' htr.fst' (hpq.fst'.snd'.comp hf2))
    (computableInPolyTime_validState.comp (((hG.comp hf2).prod (hn.comp hf2)).prod hp'))
  have hmatch := computableInPolyTime_matchesWeakStep.comp
    ((hf1.comp hf2).prod ((hpq.snd'.comp hf2).prod (hp'.prod htr.snd'.fst')))
  exact ite' hcond hmatch (const true)

private theorem computableInPolyTime_checkCoupling (x : SimKind) :
    ComputableInPolyTime
      (fun p : List (UState × UState) × List (UState × UState) => checkCoupling x p.1 p.2)
      (encPair (encList (encPair encUState encUState)) (encList (encPair encUState encUState)))
      encBool := by
  cases x with
  | weakSim => exact const true
  | coupledSim =>
    unfold checkCoupling
    dsimp only
    let encP := encPair (encList (encPair encUState encUState))
      (encList (encPair encUState encUState))
    refine allWithInput (fst _ _) ?_
    let enc1 := encPair encP (encPair encUState encUState)
    have hf1 : ComputableInPolyTime _ enc1 encP := fst _ _
    have hpq : ComputableInPolyTime _ enc1 (encPair encUState encUState) := snd _ _
    refine anyWithInput hf1.snd' ?_
    have hf2 := fst enc1 (encPair encUState encUState)
    have he := snd enc1 (encPair encUState encUState)
    exact bool_and' (decide_eq' he.fst' (hpq.snd'.comp hf2))
      (decide_mem (hf1.fst'.comp hf2) (he.snd'.prod (hpq.fst'.comp hf2)))

/-- `minCheck x` is computable in polynomial time. -/
theorem computableInPolyTime_minCheck (x : SimKind) :
    ComputableInPolyTime (minCheck x) (encPair encMinimisationInstance encMinWitness) encBool := by
  let encIn := encPair encMinimisationInstance encMinWitness
  have hG : ComputableInPolyTime (fun q : MinimisationInstance × MinWitness => q.1.1)
      encIn encFinLTS := (fst _ _).fst'
  have hs : ComputableInPolyTime (fun q : MinimisationInstance × MinWitness => q.1.2.1)
      encIn encNat := (fst _ _).snd'.fst'
  have ht : ComputableInPolyTime (fun q : MinimisationInstance × MinWitness => q.1.2.2)
      encIn encNat := (fst _ _).snd'.snd'
  have hn : ComputableInPolyTime (fun q : MinimisationInstance × MinWitness => q.2.1.1)
      encIn encNat := (snd _ _).fst'.fst'
  have hT : ComputableInPolyTime (fun q : MinimisationInstance × MinWitness => q.2.1.2)
      encIn (encList encEdge) := (snd _ _).fst'.snd'
  have hR : ComputableInPolyTime (fun q : MinimisationInstance × MinWitness => q.2.2.1)
      encIn (encList (encPair encUState encUState)) := (snd _ _).snd'.fst'
  have hpaths : ComputableInPolyTime (fun q : MinimisationInstance × MinWitness => q.2.2.2)
      encIn (encList (encPair encUState (encPair encUState (encList encUState)))) :=
    (snd _ _).snd'.snd'
  have htauPairs : ComputableInPolyTime
      (fun q : MinimisationInstance × MinWitness =>
        q.2.2.2.map fun entry => (entry.1, entry.2.1))
      encIn (encList (encPair encUState encUState)) := by
    refine mapWithInput hpaths ?_
    exact (snd _ _).fst'.prod (snd _ _).snd'.fst'
  have hc0 := binary_lt' (const 0) hn
  have hc1 := bool_or' (binary_lt' hn hs)
    (bool_and' (decide_eq' hn hs) (binary_le' ((length_list_binary encEdge).comp hT) ht))
  have hc2 : ComputableInPolyTime
      (fun q : MinimisationInstance × MinWitness =>
        q.2.1.2.all fun e => decide (e.1 < q.2.1.1) && decide (e.2.2 < q.2.1.1))
      encIn encBool := by
    refine allWithInput hT ?_
    have hf := fst encIn encEdge
    have he := snd encIn encEdge
    exact bool_and' (binary_lt' he.fst' (hn.comp hf)) (binary_lt' he.snd'.snd' (hn.comp hf))
  have hctx := hG.prod (hn.prod hT)
  have hc3 : ComputableInPolyTime
      (fun q : MinimisationInstance × MinWitness =>
        q.2.2.2.all (validTauPath q.1.1 q.2.1.1 q.2.1.2))
      encIn encBool :=
    allWith computableInPolyTime_validTauPath hctx hpaths
  have hc4 : ComputableInPolyTime
      (fun q : MinimisationInstance × MinWitness =>
        q.2.2.1.all fun pq => validState q.1.1 q.2.1.1 pq.1 && validState q.1.1 q.2.1.1 pq.2)
      encIn encBool := by
    refine allWithInput hR ?_
    have hf := fst encIn (encPair encUState encUState)
    have hpq := snd encIn (encPair encUState encUState)
    have hGn := (hG.comp hf).prod (hn.comp hf)
    exact bool_and' (computableInPolyTime_validState.comp (hGn.prod hpq.fst'))
      (computableInPolyTime_validState.comp (hGn.prod hpq.snd'))
  have hu0 : ComputableInPolyTime
      (fun q : MinimisationInstance × MinWitness => (false, q.1.1.init)) encIn encUState :=
    (const false).prod (computableInPolyTime_finLTSInit.comp hG)
  have hv0 : ComputableInPolyTime
      (fun _ : MinimisationInstance × MinWitness => (true, 0)) encIn encUState :=
    (const true).prod (const 0)
  have hc5a := decide_mem hR (hu0.prod hv0)
  have hc5b := decide_mem hR (hv0.prod hu0)
  have hc6 := computableInPolyTime_checkSim.comp (hctx.prod (hR.prod htauPairs))
  have hc7 := (computableInPolyTime_checkCoupling x).comp (hR.prod htauPairs)
  have hall := bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    (bool_and' hc0 hc1) hc2) hc3) hc4) hc5a) hc5b) hc6) hc7
  exact hall.of_enc_eq fun q => by
    simp only [minCheck, Function.comp_apply]

/-! ### Soundness of `minCheck` -/

private def candLTS {n' : ℕ} (hn' : 0 < n') (T' : List (ℕ × ℕ × ℕ)) :
    PointedLTS (Fin n') NatAction where
  init := ⟨0, hn'⟩
  Tr i α j := (i.1, α.toNat, j.1) ∈ T'

private theorem candLTS_isFinite_and_size {n' : ℕ} (hn' : 0 < n')
    (T' : List (ℕ × ℕ × ℕ)) :
    (candLTS hn' T').IsFinite ∧
    (candLTS hn' T').stateCount = n' ∧
    (candLTS hn' T').trCount ≤ T'.length := by
  let f : Fin n' × NatAction × Fin n' → ℕ × ℕ × ℕ :=
    fun t => (t.1.1, t.2.1.toNat, t.2.2.1)
  have hf : Function.Injective f := by
    intro ⟨i₁, α₁, j₁⟩ ⟨i₂, α₂, j₂⟩ h
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Prod.ext (NatAction.toNat_injective h.2.1) (Fin.ext h.2.2))
  have hsub : f '' (candLTS hn' T').trSet ⊆ {e : ℕ × ℕ × ℕ | e ∈ T'} := by
    rintro _ ⟨⟨i, α, j⟩, hmem, rfl⟩
    exact (PointedLTS.mem_trSet_iff (candLTS hn' T')).mp hmem
  have hfinTr : (candLTS hn' T').trSet.Finite :=
    Set.Finite.of_finite_image (T'.finite_toSet.subset hsub) hf.injOn
  refine ⟨⟨inferInstance, hfinTr⟩, ?_, ?_⟩
  · rw [PointedLTS.stateCount_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [PointedLTS.trCount_eq_ncard, ← Set.ncard_image_of_injective _ hf]
    have hcardT : ({e : ℕ × ℕ × ℕ | e ∈ T'}).ncard ≤ T'.length := by
      have heq : ({e : ℕ × ℕ × ℕ | e ∈ T'} : Set _) = (T'.toFinset : Set _) := by
        ext e; simp
      rw [heq, Set.ncard_coe_finset]
      exact List.toFinset_card_le T'
    exact (Set.ncard_le_ncard hsub T'.finite_toSet).trans hcardT

private def toUState {G : FinLTS} {n' : ℕ} : FinLTSState G ⊕ Fin n' → UState
  | .inl s => (false, s.1)
  | .inr i => (true, i.1)

private theorem validState_toUState {G : FinLTS} {n' : ℕ} (a : FinLTSState G ⊕ Fin n') :
    validState G n' (toUState a) = true := by
  cases a with
  | inl s => simp [toUState, validState, s.2]
  | inr i => simp [toUState, validState, i.2]

private theorem exists_of_validState {G : FinLTS} {n' : ℕ} {u : UState}
    (hu : validState G n' u = true) :
    ∃ a : FinLTSState G ⊕ Fin n', toUState a = u := by
  rcases u with ⟨side, val⟩
  cases side with
  | false =>
    simp only [validState, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hu
    exact ⟨.inl ⟨val, hu⟩, rfl⟩
  | true =>
    simp only [validState, ↓reduceIte, decide_eq_true_eq] at hu
    exact ⟨.inr ⟨val, hu⟩, rfl⟩

private theorem toUState_injective {G : FinLTS} {n' : ℕ} :
    Function.Injective (@toUState G n') := by
  intro a b h
  cases a <;> cases b <;> simp only [toUState, Prod.mk.injEq] at h
  · exact congrArg Sum.inl (Subtype.ext h.2)
  · exact False.elim (Bool.false_ne_true h.1)
  · exact False.elim (Bool.false_ne_true h.1.symm)
  · exact congrArg Sum.inr (Fin.ext h.2)

private theorem headD_append_of_ne_nil {α : Type*} {l₁ l₂ : List α} {d : α}
    (h : l₁ ≠ []) :
    (l₁ ++ l₂).headD d = l₁.headD d := by
  cases l₁ with
  | nil => exact False.elim (h rfl)
  | cons _ _ => rfl

private theorem tauSTr_of_validTauPath {G : FinLTS} {n' : ℕ} (hn' : 0 < n')
    {T' : List (ℕ × ℕ × ℕ)} {entry : UState × UState × List UState}
    (hvalid : validTauPath G n' T' entry = true) :
    ∃ a b : FinLTSState G ⊕ Fin n',
      toUState a = entry.1 ∧ toUState b = entry.2.1 ∧
      (disjointUnion G.toPointedLTS.toLTS (candLTS hn' T').toLTS).τSTr a b := by
  rcases entry with ⟨p, q, path⟩
  simp only [validTauPath, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true] at hvalid
  rcases hvalid with ⟨⟨⟨⟨hne, hhead⟩, hlast⟩, hvp⟩, hsteps⟩
  have hedge : ∀ u v : UState, hasEdge G n' T' u 0 v = true →
      ∃ a b : FinLTSState G ⊕ Fin n',
        toUState a = u ∧ toUState b = v ∧
        (disjointUnion G.toPointedLTS.toLTS (candLTS hn' T').toLTS).Tr a HasTau.τ b := by
    intro u v huv
    simp only [hasEdge, Bool.and_eq_true] at huv
    rcases huv with ⟨⟨hvu, hvv⟩, htr⟩
    obtain ⟨a, ha⟩ := exists_of_validState hvu
    obtain ⟨b, hb⟩ := exists_of_validState hvv
    refine ⟨a, b, ha, hb, ?_⟩
    cases a with
    | inl sa =>
      cases b with
      | inl sb =>
        simp only [← ha, ← hb, toUState, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          Bool.true_and, decide_eq_true_eq] at htr
        exact (disjointUnion_tr_inl_inl _ _).mpr
          ((FinLTS.toPointedLTS_tr_iff G sa sb HasTau.τ).mpr (by rw [toNat_hasTau]; exact htr))
      | inr ib =>
        simp only [← ha, ← hb, toUState, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
          Bool.false_and, Bool.false_eq_true] at htr
    | inr ia =>
      cases b with
      | inl sb =>
        simp only [← ha, ← hb, toUState, ↓reduceIte, Bool.false_and,
          Bool.false_eq_true] at htr
      | inr ib =>
        simp only [← ha, ← hb, toUState, ↓reduceIte, Bool.true_and, decide_eq_true_eq] at htr
        exact (disjointUnion_tr_inr_inr _ _).mpr
          (by dsimp only [candLTS]; rw [toNat_hasTau]; exact htr)
  have haux : ∀ (l : List UState) (p₀ q₀ : UState),
      l ≠ [] → l.headD p₀ = p₀ → l.reverse.headD q₀ = q₀ →
      validState G n' p₀ = true →
      (∀ e ∈ l.zip l.tail, hasEdge G n' T' e.1 0 e.2 = true) →
      ∃ a b : FinLTSState G ⊕ Fin n',
        toUState a = p₀ ∧ toUState b = q₀ ∧
        (disjointUnion G.toPointedLTS.toLTS (candLTS hn' T').toLTS).τSTr a b := by
    intro l
    induction l with
    | nil => intro _ _ hne; exact False.elim (hne rfl)
    | cons u rest ih =>
      intro p₀ q₀ _ hhd hlst hvp₀ hst
      simp only [List.headD_cons] at hhd
      subst hhd
      cases rest with
      | nil =>
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.headD_cons] at hlst
        subst hlst
        obtain ⟨a, ha⟩ := exists_of_validState hvp₀
        exact ⟨a, a, ha, ha, τSTr.refl⟩
      | cons v tail' =>
        have hstep1 : hasEdge G n' T' u 0 v = true :=
          hst (u, v) (by simp)
        obtain ⟨a, b₁, ha, hb₁, htr1⟩ := hedge u v hstep1
        have hvv : validState G n' v = true := hb₁ ▸ validState_toUState b₁
        have hlst' : (v :: tail').reverse.headD q₀ = q₀ := by
          have hne' : (v :: tail').reverse ≠ [] := by simp
          rw [List.reverse_cons, headD_append_of_ne_nil hne'] at hlst
          exact hlst
        obtain ⟨b₂, c, hb₂, hc, hpath2⟩ := ih v q₀ (by simp) rfl hlst' hvv
          (fun e he => hst e (by
            rw [List.tail_cons, List.zip_cons_cons]
            exact List.mem_cons_of_mem _ (by simpa only [List.tail_cons] using he)))
        have hb_eq : b₁ = b₂ := toUState_injective (hb₁.trans hb₂.symm)
        subst hb_eq
        exact ⟨a, c, ha, hc, Relation.ReflTransGen.head htr1 hpath2⟩
  exact haux path p q hne hhead hlast hvp hsteps

private theorem minCheck_sound (x : SimKind) (inst : MinimisationInstance) (w : MinWitness)
    (hchk : minCheck x (inst, w) = true) : inst ∈ MinimisationProblem x := by
  rcases inst with ⟨G, s, t⟩
  rcases w with ⟨⟨n', T'⟩, ⟨R, tauPaths⟩⟩
  simp only [minCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hchk
  rcases hchk with
    ⟨⟨⟨⟨⟨⟨⟨⟨hn', hsz⟩, hT'bnd⟩, htauOk⟩, hRok⟩, hinit1⟩, hinit2⟩, hsimOk⟩, hcoupOk⟩
  let L' := candLTS hn' T'
  let U := disjointUnion G.toPointedLTS.toLTS L'.toLTS
  have ⟨hfin', hst', htr'⟩ := candLTS_isFinite_and_size hn' T'
  have htauPair_sound : ∀ e ∈ tauPaths.map (fun entry => (entry.1, entry.2.1)),
      ∀ a b : FinLTSState G ⊕ Fin n',
        toUState a = e.1 → toUState b = e.2 → U.τSTr a b := by
    intro e he a b ha hb
    rcases List.mem_map.mp he with ⟨entry, hentry, rfl⟩
    obtain ⟨a', b', ha', hb', hpath⟩ := tauSTr_of_validTauPath hn' (htauOk entry hentry)
    have h1 : a = a' := toUState_injective (ha.trans ha'.symm)
    have h2 : b = b' := toUState_injective (hb.trans hb'.symm)
    subst h1; subst h2; exact hpath
  let Rrel : (FinLTSState G ⊕ Fin n') → (FinLTSState G ⊕ Fin n') → Prop :=
    fun a b => (toUState a, toUState b) ∈ R
  have hweak : IsWeakSimulation U Rrel := by
    rw [isWeakSimulation_iff]
    intro a b hab α a' htr
    simp only [checkSim, List.all_eq_true] at hsimOk
    have hpair' := hsimOk (toUState a, toUState b) hab
    have htr_mem : (toUState a).2 = (toUState a).2 ∧
        ((toUState a).2, α.toNat, (toUState a').2) ∈
          (if (toUState a).1 then T' else G.transitions) ∧
        (toUState a').1 = (toUState a).1 := by
      cases a with
      | inl sa =>
        cases a' with
        | inr _ => exact False.elim (disjointUnion_not_tr_inl_inr _ _ _ _ _ htr)
        | inl sa' =>
          exact ⟨rfl, (FinLTS.toPointedLTS_tr_iff G sa sa' α).mp
            ((disjointUnion_tr_inl_inl _ _).mp htr), rfl⟩
      | inr ia =>
        cases a' with
        | inl _ => exact False.elim (disjointUnion_not_tr_inr_inl _ _ _ _ _ htr)
        | inr ia' => exact ⟨rfl, (disjointUnion_tr_inr_inr _ _).mp htr, rfl⟩
    have hmatch := hpair' ((toUState a).2, α.toNat, (toUState a').2) htr_mem.2.1
    dsimp only at hmatch
    have hpa' : ((toUState a).1, (toUState a').2) = toUState a' :=
      Prod.ext htr_mem.2.2.symm rfl
    simp only [hpa', validState_toUState, decide_true, Bool.and_self, ↓reduceIte] at hmatch
    simp only [matchesWeakStep] at hmatch
    by_cases hα : α = HasTau.τ
    · subst hα
      simp only [toNat_hasTau, decide_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hmatch
      rcases hmatch with ⟨e, he, he1, heR⟩
      have hv_e2 : validState G n' e.2 = true := (hRok _ heR).2
      obtain ⟨b', hb'⟩ := exists_of_validState hv_e2
      have htau : U.τSTr b b' := htauPair_sound e he b b' he1.symm hb'
      exact ⟨b', (sTr_tau_iff U).mpr htau,
        by change (toUState a', toUState b') ∈ R; rw [hb']; exact heR⟩
    · have hne0 : α.toNat ≠ 0 := fun h0 => hα ((NatAction.toNat_eq_zero_iff α).mp h0)
      simp only [hne0, decide_false, Bool.false_eq_true, ↓reduceIte, List.any_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hmatch
      rcases hmatch with ⟨e1, he1_mem, he1_src, tr, htr_in, ⟨⟨htr1, htrα⟩, htr_val⟩,
        e2, he2_mem, he2_src, he2_R⟩
      have hv_e1 : validState G n' e1.2 = true := by
        rcases List.mem_map.mp he1_mem with ⟨ent, hent, hEq⟩
        obtain ⟨_, b1, _, hb1, _⟩ := tauSTr_of_validTauPath hn' (htauOk ent hent)
        have : e1.2 = ent.2.1 := by rw [← hEq]
        rw [this, ← hb1]; exact validState_toUState b1
      obtain ⟨b1, hb1⟩ := exists_of_validState hv_e1
      have htau1 : U.τSTr b b1 := htauPair_sound e1 he1_mem b b1 he1_src.symm hb1
      obtain ⟨b2, hb2⟩ := exists_of_validState htr_val
      have hv_e2 : validState G n' e2.2 = true := (hRok _ he2_R).2
      obtain ⟨b', hb'⟩ := exists_of_validState hv_e2
      have htau2 : U.τSTr b2 b' := htauPair_sound e2 he2_mem b2 b' (hb2.trans he2_src.symm) hb'
      have hstep : U.Tr b1 α b2 := by
        cases b with
        | inl sb =>
          obtain ⟨sb1, rfl, _⟩ := disjointUnion_τSTr_inl_iff.mp htau1
          cases b2 with
          | inr _ => simp [toUState] at hb2
          | inl sb2 =>
            simp only [toUState, Prod.mk.injEq, true_and, Bool.false_eq_true,
              ↓reduceIte] at hb1 hb2 htr_in
            rw [← hb1] at htr1
            have htr' : (sb1.1, α.toNat, sb2.1) ∈ G.transitions := by
              rcases tr with ⟨u, act, v⟩
              simp only at htr1 htrα hb2
              subst htr1; subst htrα; subst hb2
              exact htr_in
            exact (disjointUnion_tr_inl_inl _ _).mpr
              ((FinLTS.toPointedLTS_tr_iff G sb1 sb2 α).mpr htr')
        | inr ib =>
          obtain ⟨ib1, rfl, _⟩ := disjointUnion_τSTr_inr_iff.mp htau1
          cases b2 with
          | inl _ => simp [toUState] at hb2
          | inr ib2 =>
            simp only [toUState, Prod.mk.injEq, true_and, ↓reduceIte] at hb1 hb2 htr_in
            rw [← hb1] at htr1
            have htr' : (ib1.1, α.toNat, ib2.1) ∈ T' := by
              rcases tr with ⟨u, act, v⟩
              simp only at htr1 htrα hb2
              subst htr1; subst htrα; subst hb2
              exact htr_in
            exact (disjointUnion_tr_inr_inr _ _).mpr htr'
      have hst : U.STr b α b' := (sTr_ne_tau_iff U hα).mpr ⟨b1, b2, htau1, hstep, htau2⟩
      exact ⟨b', hst, by change (toUState a', toUState b') ∈ R; rw [hb']; exact he2_R⟩
  have hsim : IsSim U x Rrel := by
    cases x with
    | weakSim => exact (isSim_weakSim_iff U Rrel).mpr hweak
    | coupledSim =>
      rw [isSim_coupledSim_iff, isCoupledSimulation_iff]
      refine ⟨hweak, fun a b hab => ?_⟩
      simp only [checkCoupling, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hcoupOk
      obtain ⟨e, he_mem, he1, heR⟩ := hcoupOk (toUState a, toUState b) hab
      have hv_e2 : validState G n' e.2 = true := (hRok _ heR).1
      obtain ⟨b', hb'⟩ := exists_of_validState hv_e2
      exact ⟨b', htauPair_sound e he_mem b b' he1.symm hb',
        by change (toUState b', toUState a) ∈ R; rw [hb']; exact heR⟩
  have hinitG : toUState (n' := n') (.inl G.toPointedLTS.init) = (false, G.init) := by
    rw [FinLTS.toPointedLTS_init]; rfl
  have heq : LTSEquiv G.toPointedLTS L' x := by
    rw [ltsEquiv_iff, crossSimEquiv_iff, simEquiv_iff]
    exact ⟨(simPreorder_iff U x _ _).mpr ⟨Rrel, hsim,
        by change (toUState (.inl G.toPointedLTS.init), toUState (.inr L'.init)) ∈ R
           rw [hinitG]; exact hinit1⟩,
      (simPreorder_iff U x _ _).mpr ⟨Rrel, hsim,
        by change (toUState (.inr L'.init), toUState (.inl G.toPointedLTS.init)) ∈ R
           rw [hinitG]; exact hinit2⟩⟩
  rw [mem_minimisationProblem_iff]
  refine ⟨Fin n', L', hfin', heq, ?_⟩
  rcases hsz with hlt | ⟨heq_n, hle_t⟩
  · exact Or.inl (hst'.symm ▸ hlt)
  · exact Or.inr ⟨hst'.trans heq_n, htr'.trans hle_t⟩

/-! ### Completeness and polynomial witness length bound -/

private theorem length_encList_le_mul {α : Type*} (enc : α ↪ List Bool) (l : List α) (B : ℕ)
    (hB : ∀ a ∈ l, (enc a).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := hB a List.mem_cons_self
    have hrest := ih fun b hb => hB b (List.mem_cons_of_mem _ hb)
    nlinarith

private theorem length_encNat_le_self (n : ℕ) : (encNat n).length ≤ n := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

private theorem length_encMinWitness_le (w : MinWitness) :
    (encMinWitness w).length ≤
      4 * (encNat w.1.1).length + 2 * (encList encEdge w.1.2).length +
      2 * (encList (encPair encUState encUState) w.2.1).length +
      (encList (encPair encUState (encPair encUState (encList encUState))) w.2.2).length + 7 := by
  rcases w with ⟨⟨n', T'⟩, ⟨R, tp⟩⟩
  simp only [encMinWitness]
  rw [length_encPair, length_encPair, length_encPair]
  dsimp only
  omega

private theorem allReachable_of_isMinimal {State Label : Type*} [HasTau Label]
    {L : PointedLTS State Label} (hfin : L.IsFinite) {x : SimKind} (hmin : IsMinimal L x) :
    L.AllReachable := by
  have hsub_fin : L.reachableSubLTS.IsFinite := hfin.reachableSubLTS
  have hsub_eq : LTSEquiv L L.reachableSubLTS x := ltsEquiv_symm (reachableSubLTS_ltsEquiv L x)
  have hle := ((isMinimal_iff L x).mp hmin) L.reachableSubLTS hsub_fin hsub_eq
  rw [PointedLTS.sizeLe_iff] at hle
  have hcard_le := PointedLTS.reachableSubLTS_stateCount_le hfin
  have hcard_eq : L.reachableSubLTS.stateCount = L.stateCount := by omega
  exact (PointedLTS.reachableSubLTS_stateCount_eq_iff_allReachable hfin).mp hcard_eq

private theorem exists_tr_label_of_minimal_equiv.{u, v} {State₁ State₂ : Type u}
    {Label : Type v} [HasTau Label] {L₁ : PointedLTS State₁ Label}
    {L₂ : PointedLTS State₂ Label} {x : SimKind}
    (hfin₂ : L₂.IsFinite) (hmin₂ : IsMinimal L₂ x) (heq : LTSEquiv L₁ L₂ x)
    {p q : State₂} {α : Label} (hα : α ≠ HasTau.τ) (htr : L₂.Tr p α q) :
    ∃ a b : State₁, L₁.Tr a α b := by
  have hall := allReachable_of_isMinimal hfin₂ hmin₂
  obtain ⟨μs, hmtr⟩ := (PointedLTS.allReachable_iff L₂).mp hall p
  have hinit_rl : SimPreorder (disjointUnion L₁.toLTS L₂.toLTS) x
      (.inr L₂.init) (.inl L₁.init) :=
    ((simEquiv_iff _ _ _ _).mp ((crossSimEquiv_iff _ _ _ _ _).mp ((ltsEquiv_iff _ _ _).mp heq))).2
  -- Walk along `MTr L₂.init μs p` tracking a matching state in `L₁`.
  have hwalk : ∀ {s₁ s₂ : State₂} {w : List Label}, L₂.toLTS.MTr s₁ w s₂ →
      ∀ g₁ : State₁,
        SimPreorder (disjointUnion L₁.toLTS L₂.toLTS) x (.inr s₁) (.inl g₁) →
        ∃ g₂ : State₁,
          SimPreorder (disjointUnion L₁.toLTS L₂.toLTS) x (.inr s₂) (.inl g₂) := by
    intro s₁ s₂ w hm
    induction hm with
    | refl => intro g₁ hg₁; exact ⟨g₁, hg₁⟩
    | @stepL a μ b μs' c hstep _ ih =>
      intro g₁ hg₁
      obtain ⟨y, hy, hby⟩ := (isSim_simPreorder _ x).isWeakSimulation.step hg₁
        ((disjointUnion_tr_inr_inr L₁.toLTS L₂.toLTS).mpr hstep)
      obtain ⟨g', rfl, _⟩ := disjointUnion_sTr_inl_iff.mp hy
      exact ih g' hby
  obtain ⟨g, hg⟩ := hwalk hmtr L₁.init hinit_rl
  obtain ⟨y, hy, _⟩ := (isSim_simPreorder _ x).isWeakSimulation.step hg
    ((disjointUnion_tr_inr_inr L₁.toLTS L₂.toLTS).mpr htr)
  obtain ⟨g', rfl, hst⟩ := disjointUnion_sTr_inl_iff.mp hy
  rcases (sTr_ne_tau_iff L₁.toLTS hα).mp hst with ⟨a, b, _, hab, _⟩
  exact ⟨a, b, hab⟩

private theorem mem_zip_tail_prefix {α : Type*} (l₁ l₂ : List α) (x : α) :
    ∀ e ∈ (l₁ ++ [x]).zip (l₁ ++ [x]).tail,
      e ∈ (l₁ ++ x :: l₂).zip (l₁ ++ x :: l₂).tail := by
  induction l₁ with
  | nil => simp
  | cons u us ih =>
    cases us with
    | nil => simp
    | cons v vs =>
      intro e he
      simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.mem_cons] at he ⊢
      rcases he with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr (ih e (by simpa only [List.cons_append, List.tail_cons] using hrest))

private theorem zip_tail_snoc_snoc {α : Type*} (l : List α) (mid dst : α) :
    ((l ++ [mid]) ++ [dst]).zip ((l ++ [mid]) ++ [dst]).tail =
      (l ++ [mid]).zip (l ++ [mid]).tail ++ [(mid, dst)] := by
  induction l with
  | nil => simp
  | cons u us ih =>
    cases us with
    | nil => simp
    | cons v vs =>
      simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.cons.injEq, true_and]
      exact ih

private theorem exists_nodup_tau_path {State Label : Type*} [HasTau Label]
    (lts : Cslib.LTS State Label) {a b : State} (h : lts.τSTr a b) :
    ∃ l : List State, l ≠ [] ∧ l.Nodup ∧ l.headD a = a ∧ l.reverse.headD b = b ∧
      ∀ e ∈ l.zip l.tail, lts.Tr e.1 HasTau.τ e.2 := by
  classical
  induction h with
  | refl => exact ⟨[a], by simp⟩
  | @tail mid dst _ hstep ih =>
    obtain ⟨l, hne, hnd, hhd, hlst, hsteps⟩ := ih
    by_cases hmem : dst ∈ l
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
      have hnd' : (l₁ ++ [dst]).Nodup := by
        rw [List.nodup_append] at hnd ⊢
        refine ⟨hnd.1, List.nodup_singleton dst, fun u hu v hv => ?_⟩
        rw [List.mem_singleton.mp hv]
        exact hnd.2.2 u hu dst List.mem_cons_self
      refine ⟨l₁ ++ [dst], by simp, hnd', ?_, by simp,
        fun e he => hsteps e (mem_zip_tail_prefix l₁ l₂ dst e he)⟩
      cases l₁ with
      | nil => simpa using hhd
      | cons u us => simpa using hhd
    · have hnd' : (l ++ [dst]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton dst, fun u hu v hv => ?_⟩
        rw [List.mem_singleton.mp hv]
        exact fun heq => hmem (heq ▸ hu)
      refine ⟨l ++ [dst], by simp, hnd', by rw [headD_append_of_ne_nil hne]; exact hhd,
        by simp, ?_⟩
      intro e he
      cases hrev : l.reverse with
      | nil => exact False.elim (hne (List.reverse_eq_nil_iff.mp hrev))
      | cons lastEl revInit =>
        have hl_eq : l = revInit.reverse ++ [lastEl] := by
          simpa only [List.reverse_reverse, List.reverse_cons] using congrArg List.reverse hrev
        have hlast_eq : lastEl = mid := by simpa [hrev] using hlst
        subst hlast_eq
        rw [hl_eq] at he hsteps
        rw [zip_tail_snoc_snoc, List.mem_append, List.mem_singleton] at he
        rcases he with he_old | rfl
        · exact hsteps e he_old
        · exact hstep

private theorem minCheck_complete (x : SimKind) :
    ∃ p : Polynomial ℕ, ∀ inst ∈ MinimisationProblem x,
      ∃ w : MinWitness, minCheck x (inst, w) = true ∧
        (encMinWitness w).length ≤ p.eval (encMinimisationInstance inst).length := by
  classical
  refine ⟨Polynomial.C 600 * (Polynomial.X + 1) ^ 4, fun inst hinst => ?_⟩
  rcases inst with ⟨G, s, t⟩
  rcases (mem_minimisationProblem_iff x (G, s, t)).mp hinst with
    ⟨State₀, L₀, hfin₀, heq₀, hsz₀⟩
  -- Take `L* := minQuotient G.toPointedLTS x`, minimal with `|L*| ≤ |G|` and `|L*| ≤ |L₀|`.
  have hfinG : G.toPointedLTS.IsFinite := G.toPointedLTS_isFinite
  have : Finite (FinLTSState G) := hfinG.finite_state
  let Lstar := minQuotient G.toPointedLTS x
  have hfinStar : Lstar.IsFinite := minQuotient_isFinite hfinG x
  have heqStar : LTSEquiv G.toPointedLTS Lstar x :=
    ltsEquiv_symm (minQuotient_ltsEquiv hfinG x)
  have hminStar : IsMinimal Lstar x := minQuotient_isMinimal hfinG x
  have hleG : Lstar.SizeLe G.toPointedLTS := minQuotient_sizeLe hfinG x
  have hle₀ : Lstar.SizeLe L₀ :=
    ((isMinimal_iff Lstar x).mp hminStar) L₀ hfin₀
      (ltsEquiv_trans (ltsEquiv_symm heqStar) heq₀)
  -- Reindex `Lstar` onto `Fin n'` with `Lstar.init ↦ 0`.
  have : Finite (MinQuotientState G.toPointedLTS x) := hfinStar.finite_state
  let _ : Fintype (MinQuotientState G.toPointedLTS x) := Fintype.ofFinite _
  let n' : ℕ := Lstar.stateCount
  have hn'_eq : n' = Fintype.card (MinQuotientState G.toPointedLTS x) := by
    dsimp only [n']
    rw [PointedLTS.stateCount_eq_natCard, Nat.card_eq_fintype_card]
  have hn' : 0 < n' := by
    rw [hn'_eq]; exact Fintype.card_pos_iff.mpr ⟨Lstar.init⟩
  let e₀ : MinQuotientState G.toPointedLTS x ≃ Fin n' :=
    Fintype.equivFinOfCardEq hn'_eq.symm
  let e : MinQuotientState G.toPointedLTS x ≃ Fin n' :=
    e₀.trans (Equiv.swap (e₀ Lstar.init) ⟨0, hn'⟩)
  have he_init : e Lstar.init = ⟨0, hn'⟩ := by simp [e]
  let L' : PointedLTS (Fin n') NatAction := Lstar.reindex e
  have hiso' : PointedLTS.Iso Lstar L' := Lstar.reindexIso e
  have heq_L' : LTSEquiv G.toPointedLTS L' x :=
    ltsEquiv_trans heqStar (PointedLTS.IsIso.ltsEquiv ((PointedLTS.isIso_iff _ _).mpr ⟨hiso'⟩))
  -- Build duplicate-free transition list `T'` of `L'`.
  let trFin : Finset (Fin n' × NatAction × Fin n') := (hfinStar.reindex e).finite_tr.toFinset
  let T' : List (ℕ × ℕ × ℕ) :=
    trFin.toList.map fun tr => (tr.1.1, tr.2.1.toNat, tr.2.2.1)
  have hT'_mem_iff : ∀ (i j : Fin n') (α : NatAction),
      (i.1, α.toNat, j.1) ∈ T' ↔ L'.Tr i α j := by
    intro i j α
    simp only [T', trFin, List.mem_map, Finset.mem_toList, Set.Finite.mem_toFinset,
      PointedLTS.mem_trSet_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨i', α', j'⟩, htr, hi, hα, hj⟩
      have : i' = i := Fin.ext hi
      have : α' = α := NatAction.toNat_injective hα
      have : j' = j := Fin.ext hj
      subst_vars; exact htr
    · intro htr
      exact ⟨⟨i, α, j⟩, htr, rfl, rfl, rfl⟩
  have hL'_eq_cand : L' = candLTS hn' T' := by
    ext p α q
    · exact (hT'_mem_iff p q α).symm
    · simp [L', candLTS, he_init]
  have hT'_len : T'.length = Lstar.trCount := by
    rw [hiso'.trCount_eq, PointedLTS.trCount_eq_ncard, List.length_map, Finset.length_toList,
      Set.ncard_eq_toFinset_card L'.trSet (hfinStar.reindex e).finite_tr]
  -- Every `(i, a, j) ∈ T'` has `i < n'`, `j < n'`, and `a = 0` or `a` in `G.transitions`.
  have hT'_props : ∀ tr ∈ T', tr.1 < n' ∧ tr.2.2 < n' ∧
      (tr.2.1 = 0 ∨ ∃ e₀ ∈ G.transitions, e₀.2.1 = tr.2.1) := by
    intro tr htr
    rcases List.mem_map.mp htr with ⟨⟨i, α, j⟩, hmem, rfl⟩
    refine ⟨i.2, j.2, ?_⟩
    by_cases hα : α = HasTau.τ
    · subst hα; exact Or.inl toNat_hasTau
    · right
      have htrL' : L'.Tr i α j :=
        (PointedLTS.mem_trSet_iff L').mp
          ((Set.Finite.mem_toFinset _).mp (Finset.mem_toList.mp hmem))
      have htrStar : Lstar.Tr (e.symm i) α (e.symm j) :=
        (PointedLTS.reindex_tr_iff Lstar e).mp htrL'
      obtain ⟨a, b, hab⟩ :=
        exists_tr_label_of_minimal_equiv hfinStar hminStar heqStar hα htrStar
      exact ⟨(a.1, α.toNat, b.1), (FinLTS.toPointedLTS_tr_iff G a b α).mp hab, rfl⟩
  -- Build the disjoint union `U` and its finite state list `allU`.
  let U := disjointUnion G.toPointedLTS.toLTS (candLTS hn' T').toLTS
  have : Finite (FinLTSState G ⊕ Fin n') := inferInstance
  let _ : Fintype (FinLTSState G ⊕ Fin n') := Fintype.ofFinite _
  let allSum : Finset (FinLTSState G ⊕ Fin n') := Finset.univ
  -- Build `R` as the list of all `SimPreorder U x` pairs.
  let Rfin : Finset ((FinLTSState G ⊕ Fin n') × (FinLTSState G ⊕ Fin n')) :=
    (allSum ×ˢ allSum).filter fun ab => SimPreorder U x ab.1 ab.2
  let R : List (UState × UState) := Rfin.toList.map fun ab => (toUState ab.1, toUState ab.2)
  have hR_mem_iff : ∀ a b : FinLTSState G ⊕ Fin n',
      (toUState a, toUState b) ∈ R ↔ SimPreorder U x a b := by
    intro a b
    simp only [R, Rfin, allSum, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, and_self, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a', b'⟩, hpre, ha, hb⟩
      rw [← toUState_injective ha, ← toUState_injective hb]; exact hpre
    · intro hpre; exact ⟨⟨a, b⟩, hpre, rfl, rfl⟩
  -- Build `tauPaths` with one duplicate-free shortest `τ`-path per `U.τSTr` pair.
  let tauFin : Finset ((FinLTSState G ⊕ Fin n') × (FinLTSState G ⊕ Fin n')) :=
    (allSum ×ˢ allSum).filter fun ab => U.τSTr ab.1 ab.2
  let choosePath (ab : (FinLTSState G ⊕ Fin n') × (FinLTSState G ⊕ Fin n')) :
      List (FinLTSState G ⊕ Fin n') :=
    if h : U.τSTr ab.1 ab.2 then (exists_nodup_tau_path U h).choose else [ab.1]
  let tauPaths : List (UState × UState × List UState) :=
    tauFin.toList.map fun ab => (toUState ab.1, toUState ab.2, (choosePath ab).map toUState)
  have htauPairs_iff : ∀ a b : FinLTSState G ⊕ Fin n',
      (toUState a, toUState b) ∈ tauPaths.map (fun entry => (entry.1, entry.2.1)) ↔
        U.τSTr a b := by
    intro a b
    simp only [tauPaths, tauFin, allSum, List.map_map, List.mem_map, Function.comp_apply,
      Finset.mem_toList, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self,
      true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a', b'⟩, hτ, ha, hb⟩
      rw [← toUState_injective ha, ← toUState_injective hb]; exact hτ
    · intro hτ; exact ⟨⟨a, b⟩, hτ, rfl, rfl⟩
  let w : MinWitness := ((n', T'), (R, tauPaths))
  refine ⟨w, ?_, ?_⟩
  · -- Verify `minCheck x ((G, s, t), w) = true`.
    have heq_cand : LTSEquiv G.toPointedLTS (candLTS hn' T') x := hL'_eq_cand ▸ heq_L'
    simp only [minCheck, w, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hn', ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · -- Size bound `n' < s ∨ (n' = s ∧ T'.length ≤ t)`.
      rw [PointedLTS.sizeLe_iff] at hle₀
      dsimp only at hsz₀
      rw [hT'_len]
      change n' < L₀.stateCount ∨
        n' = L₀.stateCount ∧ Lstar.trCount ≤ L₀.trCount at hle₀
      omega
    · -- `T'` endpoints `< n'`.
      intro tr htr
      have ⟨h1, h2, _⟩ := hT'_props tr htr
      exact ⟨h1, h2⟩
    · -- `tauPaths` are valid `τ`-paths.
      intro entry hentry
      rcases List.mem_map.mp hentry with ⟨⟨a, b⟩, hab, rfl⟩
      have hτ : U.τSTr a b := (Finset.mem_filter.mp (Finset.mem_toList.mp hab)).2
      have hspec := (exists_nodup_tau_path U hτ).choose_spec
      set l := (exists_nodup_tau_path U hτ).choose
      have hch : choosePath (a, b) = l := by simp only [choosePath, hτ, ↓reduceDIte]; rfl
      rw [hch]
      simp only [validTauPath, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨⟨by simp [hspec.1], ?_⟩, ?_⟩, validState_toUState a⟩, ?_⟩
      · cases hl : l with
        | nil => exact False.elim (hspec.1 hl)
        | cons x xs =>
          have hx : x = a := by simpa [hl] using hspec.2.2.1
          simp [hx]
      · rw [← List.map_reverse]
        cases hrev : l.reverse with
        | nil => exact False.elim (hspec.1 (List.reverse_eq_nil_iff.mp hrev))
        | cons x xs =>
          have hx : x = b := by simpa [hrev] using hspec.2.2.2.1
          simp [hx]
      · intro e he
        have hmap_tail : (l.map toUState).tail = l.tail.map toUState := by cases l <;> rfl
        rw [hmap_tail, List.zip_map] at he
        rcases List.mem_map.mp he with ⟨⟨u, v⟩, huv, rfl⟩
        dsimp only [Prod.map]
        have hstep : U.Tr u HasTau.τ v := hspec.2.2.2.2 (u, v) huv
        simp only [hasEdge, Bool.and_eq_true, validState_toUState, true_and]
        cases u with
        | inl su =>
          cases v with
          | inr _ => exact False.elim (disjointUnion_not_tr_inl_inr _ _ _ _ _ hstep)
          | inl sv =>
            simp only [toUState, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
            refine decide_eq_true ?_
            rw [← toNat_hasTau]
            exact (FinLTS.toPointedLTS_tr_iff G su sv HasTau.τ).mp
              ((disjointUnion_tr_inl_inl _ _).mp hstep)
        | inr iu =>
          cases v with
          | inl _ => exact False.elim (disjointUnion_not_tr_inr_inl _ _ _ _ _ hstep)
          | inr iv =>
            simp only [toUState, ↓reduceIte, Bool.true_and]
            refine decide_eq_true ?_
            rw [← toNat_hasTau]
            exact (disjointUnion_tr_inr_inr _ _).mp hstep
    · -- All pairs in `R` consist of valid states.
      intro pq hpq
      rcases List.mem_map.mp hpq with ⟨⟨a, b⟩, _, rfl⟩
      exact ⟨validState_toUState a, validState_toUState b⟩
    · -- `((false, G.init), (true, 0)) ∈ R`.
      have hinitG : toUState (n' := n') (.inl G.toPointedLTS.init) = (false, G.init) := by
        rw [FinLTS.toPointedLTS_init]; rfl
      have hlr : SimPreorder U x (.inl G.toPointedLTS.init) (.inr (candLTS hn' T').init) :=
        ((simEquiv_iff _ _ _ _).mp ((crossSimEquiv_iff _ _ _ _ _).mp
          ((ltsEquiv_iff _ _ _).mp heq_cand))).1
      rw [← hinitG]
      exact (hR_mem_iff (.inl G.toPointedLTS.init) (.inr (candLTS hn' T').init)).mpr hlr
    · -- `((true, 0), (false, G.init)) ∈ R`.
      have hinitG : toUState (n' := n') (.inl G.toPointedLTS.init) = (false, G.init) := by
        rw [FinLTS.toPointedLTS_init]; rfl
      have hrl : SimPreorder U x (.inr (candLTS hn' T').init) (.inl G.toPointedLTS.init) :=
        ((simEquiv_iff _ _ _ _).mp ((crossSimEquiv_iff _ _ _ _ _).mp
          ((ltsEquiv_iff _ _ _).mp heq_cand))).2
      rw [← hinitG]
      exact (hR_mem_iff (.inr (candLTS hn' T').init) (.inl G.toPointedLTS.init)).mpr hrl
    · -- `checkSim = true`.
      simp only [checkSim, List.all_eq_true]
      intro pq hpq tr htr
      rcases List.mem_map.mp hpq with ⟨⟨a, b⟩, hab, rfl⟩
      dsimp only at htr ⊢
      have hpre : SimPreorder U x a b := (Finset.mem_filter.mp (Finset.mem_toList.mp hab)).2
      by_cases hcond : (decide (tr.1 = (toUState a).2) &&
          validState G n' ((toUState a).1, tr.2.2)) = true
      · simp only [hcond, ↓reduceIte]
        rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨a', ha'⟩ := exists_of_validState hcond.2
        let α := NatAction.ofNat tr.2.1
        have hstep : U.Tr a α a' := by
          cases a with
          | inl sa =>
            cases a' with
            | inr _ => simp [toUState] at ha'
            | inl sa' =>
              simp only [toUState, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq,
                true_and] at htr hcond ha'
              refine (disjointUnion_tr_inl_inl _ _).mpr
                ((FinLTS.toPointedLTS_tr_iff G sa sa' α).mpr ?_)
              rcases tr with ⟨u, act, v⟩
              simp only [α, NatAction.toNat_ofNat] at hcond ha' ⊢
              rw [← hcond.1, ha']; exact htr
          | inr ia =>
            cases a' with
            | inl _ => simp [toUState] at ha'
            | inr ia' =>
              simp only [toUState, ↓reduceIte, Prod.mk.injEq, true_and] at htr hcond ha'
              refine (disjointUnion_tr_inr_inr _ _).mpr ?_
              rcases tr with ⟨u, act, v⟩
              simp only [candLTS, α, NatAction.toNat_ofNat] at hcond ha' ⊢
              rw [← hcond.1, ha']; exact htr
        obtain ⟨b', hb'_sTr, ha'b'⟩ := (isSim_simPreorder U x).isWeakSimulation.step hpre hstep
        simp only [matchesWeakStep]
        by_cases h0 : tr.2.1 = 0
        · simp only [decide_eq_true h0, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
            decide_eq_true_eq]
          have hατ : α = HasTau.τ := by simp only [α, h0, ofNat_zero_eq_tau]
          have htau : U.τSTr b b' := (sTr_tau_iff U).mp (hατ ▸ hb'_sTr)
          exact ⟨(toUState b, toUState b'), (htauPairs_iff b b').mpr htau, rfl,
            ha' ▸ (hR_mem_iff a' b').mpr ha'b'⟩
        · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte, List.any_eq_true,
            Bool.and_eq_true, decide_eq_true_eq]
          have hατ : α ≠ HasTau.τ := fun h =>
            h0 (by
              rw [← NatAction.toNat_ofNat tr.2.1]
              exact (NatAction.toNat_eq_zero_iff α).mpr h)
          rcases (sTr_ne_tau_iff U hατ).mp hb'_sTr with ⟨b1, b2, htau1, hstep_b, htau2⟩
          have hside : (toUState b).1 = (toUState b2).1 := by
            cases b with
            | inl _ =>
              obtain ⟨_, rfl, _⟩ := disjointUnion_τSTr_inl_iff.mp htau1
              cases b2 with
              | inl _ => rfl
              | inr _ => exact False.elim (disjointUnion_not_tr_inl_inr _ _ _ _ _ hstep_b)
            | inr _ =>
              obtain ⟨_, rfl, _⟩ := disjointUnion_τSTr_inr_iff.mp htau1
              cases b2 with
              | inr _ => rfl
              | inl _ => exact False.elim (disjointUnion_not_tr_inr_inl _ _ _ _ _ hstep_b)
          refine ⟨(toUState b, toUState b1), (htauPairs_iff b b1).mpr htau1, rfl, ?_⟩
          refine ⟨((toUState b1).2, tr.2.1, (toUState b2).2), ?_, ⟨⟨rfl, rfl⟩, ?_⟩,
            (toUState b2, toUState b'), (htauPairs_iff b2 b').mpr htau2,
            Prod.ext hside.symm rfl, ha' ▸ (hR_mem_iff a' b').mpr ha'b'⟩
          · cases b with
            | inl sb =>
              obtain ⟨sb1, rfl, _⟩ := disjointUnion_τSTr_inl_iff.mp htau1
              cases b2 with
              | inr _ => exact False.elim (disjointUnion_not_tr_inl_inr _ _ _ _ _ hstep_b)
              | inl sb2 =>
                have := (FinLTS.toPointedLTS_tr_iff G sb1 sb2 α).mp
                  ((disjointUnion_tr_inl_inl _ _).mp hstep_b)
                simpa [toUState, α, NatAction.toNat_ofNat] using this
            | inr ib =>
              obtain ⟨ib1, rfl, _⟩ := disjointUnion_τSTr_inr_iff.mp htau1
              cases b2 with
              | inl _ => exact False.elim (disjointUnion_not_tr_inr_inl _ _ _ _ _ hstep_b)
              | inr ib2 =>
                have := (disjointUnion_tr_inr_inr _ _).mp hstep_b
                simpa [toUState, candLTS, α, NatAction.toNat_ofNat] using this
          · have : ((toUState b).1, (toUState b2).2) = toUState b2 := Prod.ext hside rfl
            rw [this]; exact validState_toUState b2
      · have hf : (decide (tr.1 = (toUState a).2) &&
            validState G n' ((toUState a).1, tr.2.2)) = false := Bool.eq_false_iff.mpr hcond
        simp [hf]
    · -- `checkCoupling = true`.
      cases x with
      | weakSim => rfl
      | coupledSim =>
        simp only [checkCoupling, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
          decide_eq_true_eq]
        intro pq hpq
        rcases List.mem_map.mp hpq with ⟨⟨a, b⟩, hab, rfl⟩
        dsimp only
        have hpre : SimPreorder U .coupledSim a b :=
          (Finset.mem_filter.mp (Finset.mem_toList.mp hab)).2
        obtain ⟨b', htau, hb'a⟩ := (isSim_simPreorder U .coupledSim).coupling hpre
        exact ⟨(toUState b, toUState b'), (htauPairs_iff b b').mpr htau, rfl,
          (hR_mem_iff b' a).mpr hb'a⟩
  · -- Polynomial length bound: `(encMinWitness w).length ≤ 600 * (L_in + 1)^4`.
    let L_in := (encMinimisationInstance (G, s, t)).length
    let M := L_in + 1
    have hM_pos : 1 ≤ M := by omega
    have hG_len : (encFinLTS G).length ≤ L_in :=
      length_le_encPair_left encFinLTS (encPair encNat encNat) (G, s, t)
    have hG_left : (encPair (encList encNat) encNat (G.states, G.init)).length ≤ L_in := by
      have h := length_le_encPair_left (encPair (encList encNat) encNat) (encList encEdge)
        ((G.states, G.init), G.transitions)
      dsimp only at h; rw [← encFinLTS_apply G] at h; omega
    have hG_right : (encList encEdge G.transitions).length ≤ L_in := by
      have h := length_le_encPair_right (encPair (encList encNat) encNat) (encList encEdge)
        ((G.states, G.init), G.transitions)
      dsimp only at h; rw [← encFinLTS_apply G] at h; omega
    have hG_states_enc : (encList encNat G.states).length ≤ L_in := by
      have h := length_le_encPair_left (encList encNat) encNat (G.states, G.init)
      dsimp only at h; omega
    have hG_states_len : G.states.length ≤ L_in :=
      (length_le_length_encList encNat G.states).trans hG_states_enc
    have hG_tr_len : G.transitions.length ≤ L_in :=
      (length_le_length_encList encEdge G.transitions).trans hG_right
    have hG_state_enc : ∀ u ∈ G.init :: G.states, (encNat u).length ≤ L_in := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | huS
      · have h := length_le_encPair_right (encList encNat) encNat (G.states, G.init)
        dsimp only at h; omega
      · exact (length_le_encList_of_mem encNat huS).trans hG_states_enc
    have hG_act_enc : ∀ e ∈ G.transitions, (encNat e.2.1).length ≤ L_in := by
      intro e he
      have h1 : (encEdge e).length ≤ L_in :=
        (length_le_encList_of_mem encEdge he).trans hG_right
      dsimp only [encEdge] at h1
      have h3 := length_le_encPair_right encNat (encPair encNat encNat) e
      have h4 := length_le_encPair_left encNat encNat e.2
      omega
    have hcardG : G.toPointedLTS.stateCount ≤ M := by
      rw [PointedLTS.stateCount_eq_natCard, Nat.card_eq_fintype_card]
      let eqv : FinLTSState G ≃ {s : ℕ // s ∈ (G.init :: G.states).toFinset} :=
        ⟨fun x => ⟨x.1, List.mem_toFinset.mpr x.2⟩,
          fun x => ⟨x.1, List.mem_toFinset.mp x.2⟩,
          fun _ => rfl, fun _ => rfl⟩
      rw [Fintype.card_congr eqv, Fintype.card_coe]
      have := List.toFinset_card_le (G.init :: G.states)
      simp only [List.length_cons] at this; omega
    have hn'_le_M : n' ≤ M := by
      rw [PointedLTS.sizeLe_iff] at hleG
      change n' < G.toPointedLTS.stateCount ∨
        n' = G.toPointedLTS.stateCount ∧ Lstar.trCount ≤ G.toPointedLTS.trCount at hleG
      omega
    have hcardSum : Fintype.card (FinLTSState G ⊕ Fin n') ≤ 2 * M := by
      rw [← Nat.card_eq_fintype_card, Nat.card_sum, Nat.card_eq_fintype_card (α := Fin n'),
        Fintype.card_fin, ← PointedLTS.stateCount_eq_natCard G.toPointedLTS]
      omega
    have hUState_enc : ∀ a : FinLTSState G ⊕ Fin n',
        (encUState (toUState a)).length ≤ 4 * M := by
      intro a
      rw [length_encPair]
      have hb : (encBool (toUState a).1).length = 1 := by cases (toUState a).1 <;> rfl
      have hv : (encNat (toUState a).2).length ≤ M := by
        cases a with
        | inl sa => exact (hG_state_enc sa.1 sa.2).trans (by omega)
        | inr ia => exact (length_encNat_le_self ia.1).trans (by omega)
      omega
    have hT'_len_le : T'.length ≤ M ^ 3 := by
      let actFin : Finset NatAction :=
        insert HasTau.τ (G.transitions.map fun e => NatAction.ofNat e.2.1).toFinset
      have hact_card : actFin.card ≤ M := by
        have h1 := Finset.card_insert_le (s := (G.transitions.map fun e =>
          NatAction.ofNat e.2.1).toFinset) HasTau.τ
        have h2 := List.toFinset_card_le (G.transitions.map fun e => NatAction.ofNat e.2.1)
        rw [List.length_map] at h2; dsimp only [actFin]; omega
      have hsub_tr : trFin ⊆ Finset.univ ×ˢ (actFin ×ˢ Finset.univ) := by
        rintro ⟨i, α, j⟩ hmem
        simp only [Finset.mem_product, Finset.mem_univ, true_and, and_true]
        have htr_mem : (i.1, α.toNat, j.1) ∈ T' :=
          List.mem_map.mpr ⟨(i, α, j), Finset.mem_toList.mpr hmem, rfl⟩
        rcases (hT'_props _ htr_mem).2.2 with h0 | ⟨e₀, he₀, heq⟩
        · exact Finset.mem_insert.mpr (Or.inl ((NatAction.toNat_eq_zero_iff α).mp h0))
        · refine Finset.mem_insert.mpr (Or.inr (List.mem_toFinset.mpr
            (List.mem_map.mpr ⟨e₀, he₀, ?_⟩)))
          rw [heq, NatAction.ofNat_toNat]
      have hle_box : T'.length ≤ n' * (actFin.card * n') := by
        rw [List.length_map, Finset.length_toList]
        calc trFin.card ≤ (Finset.univ ×ˢ (actFin ×ˢ (Finset.univ : Finset (Fin n')))).card :=
              Finset.card_le_card hsub_tr
          _ = n' * (actFin.card * n') := by
              simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      have hpow : n' * (actFin.card * n') ≤ M * (M * M) :=
        Nat.mul_le_mul hn'_le_M (Nat.mul_le_mul hact_card hn'_le_M)
      exact hle_box.trans (hpow.trans (le_of_eq (by ring)))
    have hT'_elem : ∀ tr ∈ T', (encEdge tr).length ≤ 7 * M := by
      intro tr htr
      have ⟨h1, h2, ha⟩ := hT'_props tr htr
      have h1' : (encNat tr.1).length ≤ M := (length_encNat_le_self tr.1).trans (by omega)
      have h2' : (encNat tr.2.2).length ≤ M := (length_encNat_le_self tr.2.2).trans (by omega)
      have ha' : (encNat tr.2.1).length ≤ M := by
        rcases ha with h0 | ⟨e₀, he₀, heq⟩
        · rw [h0]; exact (length_encNat_le_self 0).trans (by omega)
        · rw [← heq]; exact (hG_act_enc e₀ he₀).trans (by omega)
      simp only [encEdge, length_encPair]; omega
    have hT'_enc : (encList encEdge T').length ≤ 15 * M ^ 4 := by
      have h1 := length_encList_le_mul encEdge T' (7 * M) hT'_elem
      have h2 := Nat.mul_le_mul hT'_len_le (show 2 * (7 * M) + 1 ≤ 15 * M by omega)
      have h3 : M ^ 3 * (15 * M) = 15 * M ^ 4 := by ring
      omega
    have hfin_sq : ∀ S : Finset ((FinLTSState G ⊕ Fin n') × (FinLTSState G ⊕ Fin n')),
        S.card ≤ 4 * M ^ 2 := by
      intro S
      have h1 : S.card ≤ Fintype.card (FinLTSState G ⊕ Fin n') *
          Fintype.card (FinLTSState G ⊕ Fin n') := by
        rw [← Fintype.card_prod]; exact Finset.card_le_univ S
      have h2 := Nat.mul_le_mul hcardSum hcardSum
      have h3 : (2 * M) * (2 * M) = 4 * M ^ 2 := by ring
      omega
    have hR_len : R.length ≤ 4 * M ^ 2 := by
      rw [List.length_map, Finset.length_toList]; exact hfin_sq Rfin
    have hR_enc : (encList (encPair encUState encUState) R).length ≤ 108 * M ^ 3 := by
      have hR_elem : ∀ pq ∈ R, (encPair encUState encUState pq).length ≤ 13 * M := by
        intro pq hpq
        rcases List.mem_map.mp hpq with ⟨⟨a, b⟩, _, rfl⟩
        rw [length_encPair]; dsimp only
        have ha := hUState_enc a; have hb := hUState_enc b; omega
      have h1 := length_encList_le_mul (encPair encUState encUState) R (13 * M) hR_elem
      have h2 := Nat.mul_le_mul hR_len (show 2 * (13 * M) + 1 ≤ 27 * M by omega)
      have h3 : (4 * M ^ 2) * (27 * M) = 108 * M ^ 3 := by ring
      omega
    have htau_len : tauPaths.length ≤ 4 * M ^ 2 := by
      rw [List.length_map, Finset.length_toList]; exact hfin_sq tauFin
    have htau_enc : (encList (encPair encUState (encPair encUState (encList encUState)))
        tauPaths).length ≤ 292 * M ^ 4 := by
      have hM_le_sq : M ≤ M ^ 2 := Nat.le_self_pow (by decide) M
      have hM2_pos : 1 ≤ M ^ 2 := one_le_pow₀ hM_pos
      have htau_elem : ∀ entry ∈ tauPaths,
          (encPair encUState (encPair encUState (encList encUState)) entry).length ≤
            36 * M ^ 2 := by
        intro entry hentry
        rcases List.mem_map.mp hentry with ⟨⟨a, b⟩, hab, rfl⟩
        dsimp only
        have hτ : U.τSTr a b := (Finset.mem_filter.mp (Finset.mem_toList.mp hab)).2
        have hspec := (exists_nodup_tau_path U hτ).choose_spec
        set l := (exists_nodup_tau_path U hτ).choose
        have hch : choosePath (a, b) = l := by simp only [choosePath, hτ, ↓reduceDIte]; rfl
        rw [hch]
        have hl_len : l.length ≤ 2 * M := by
          rw [← List.toFinset_card_of_nodup hspec.2.1]
          exact (Finset.card_le_univ l.toFinset).trans hcardSum
        have hl_enc : (encList encUState (l.map toUState)).length ≤ 18 * M ^ 2 := by
          have h1 := length_encList_le_mul encUState (l.map toUState) (4 * M) fun u hu => by
            rcases List.mem_map.mp hu with ⟨c, _, rfl⟩; exact hUState_enc c
          rw [List.length_map] at h1
          have h2 := Nat.mul_le_mul hl_len (show 2 * (4 * M) + 1 ≤ 9 * M by omega)
          have h3 : (2 * M) * (9 * M) = 18 * M ^ 2 := by ring
          omega
        have houter := length_encPair (enc₁ := encUState)
          (enc₂ := encPair encUState (encList encUState))
          (toUState a, toUState b, l.map toUState)
        have hinner := length_encPair (enc₁ := encUState) (enc₂ := encList encUState)
          (toUState b, l.map toUState)
        dsimp only at houter hinner
        have ha := hUState_enc a; have hb := hUState_enc b
        omega
      have h1 := length_encList_le_mul
        (encPair encUState (encPair encUState (encList encUState))) tauPaths (36 * M ^ 2) htau_elem
      have h2 := Nat.mul_le_mul htau_len (show 2 * (36 * M ^ 2) + 1 ≤ 73 * M ^ 2 by omega)
      have h3 : (4 * M ^ 2) * (73 * M ^ 2) = 292 * M ^ 4 := by ring
      omega
    have hn'_enc : (encNat n').length ≤ M := (length_encNat_le_self n').trans hn'_le_M
    have hM14 : M ≤ M ^ 4 := Nat.le_self_pow (by decide) M
    have hM34 : M ^ 3 ≤ M ^ 4 := Nat.pow_le_pow_right hM_pos (by decide)
    have hEval : (Polynomial.C 600 * (Polynomial.X + 1) ^ 4).eval L_in = 600 * M ^ 4 := by
      simp [M]
    rw [hEval]
    exact (length_encMinWitness_le w).trans (by dsimp only [w]; omega)

/-! ### NP membership, NP-completeness, and non-vacuity witnesses -/

/-- `MinimisationProblem x` belongs to `NP` for both weak simulation (`weakSim`) and coupled
simulation (`coupledSim`). -/
theorem minimisation_mem_NP (x : SimKind) :
    MinimisationProblem x ∈ NP encMinimisationInstance := by
  obtain ⟨p, hcomp⟩ := minCheck_complete x
  exact mem_NP_of_check (p := p) decoderMinWitness (computableInPolyTime_minCheck x)
    (minCheck_sound x) hcomp

/-- **NP-completeness of simulation minimisation** (`main.tex:29-31, 1162`):
minimisation with respect to weak simulation equivalence (`SimKind.weakSim`) and coupled simulation
equivalence (`SimKind.coupledSim`) is `NP`-complete. -/
theorem minimisation_npComplete (x : SimKind) :
    NPComplete encMinimisationInstance (MinimisationProblem x) :=
  ⟨minimisation_mem_NP x, minimisation_npHard x⟩

/-- Non-degenerate non-vacuity witness for `MinimisationProblem x`: exhibits a 2-state LTS with an
`a`-transition (`vis 0`) whose `(2, 1)`-instance is a YES-instance while its `(1, 1)`-instance is a
NO-instance (as no 1-state LTS can execute a visible action and then deadlock). -/
theorem nonvacuity_minimisation_yes_no (x : SimKind) :
    let G : FinLTS := ⟨[1], 0, [(0, 1, 1)]⟩
    (G, 2, 1) ∈ MinimisationProblem x ∧ (G, 1, 1) ∉ MinimisationProblem x := by
  let G : FinLTS := ⟨[1], 0, [(0, 1, 1)]⟩
  have hstG : G.toPointedLTS.stateCount = 2 := by
    rw [PointedLTS.stateCount_eq_natCard]
    let eqv : FinLTSState G ≃ Fin 2 :=
      { toFun := fun s => if s.1 = 0 then 0 else 1
        invFun := fun i => if i = 0 then ⟨0, by simp [G]⟩ else ⟨1, by simp [G]⟩
        left_inv := fun ⟨s, hs⟩ => by
          simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_fin]
  have htrG : G.toPointedLTS.trCount = 1 := by
    rw [PointedLTS.trCount_eq_ncard]
    have hset : G.toPointedLTS.trSet =
        {(⟨0, by simp [G]⟩, NatAction.vis 0, ⟨1, by simp [G]⟩)} := by
      ext ⟨p, α, q⟩
      simp only [PointedLTS.mem_trSet_iff, FinLTS.toPointedLTS_tr_iff, Set.mem_singleton_iff,
        Prod.mk.injEq, G, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨hp, hα, hq⟩
        exact ⟨Subtype.ext hp, NatAction.toNat_injective (by rw [NatAction.toNat_vis]; exact hα),
          Subtype.ext hq⟩
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨rfl, NatAction.toNat_vis 0, rfl⟩
    rw [hset, Set.ncard_singleton]
  constructor
  · rw [mem_minimisationProblem_iff]
    exact ⟨FinLTSState G, G.toPointedLTS, G.toPointedLTS_isFinite, ltsEquiv_refl _ x,
      Or.inr ⟨hstG, htrG.le⟩⟩
  · rw [mem_minimisationProblem_iff]
    rintro ⟨State', L', hfin', heq, hsz⟩
    have : Finite State' := hfin'.finite_state
    have : Nonempty State' := ⟨L'.init⟩
    have hpos : 0 < L'.stateCount := by
      rw [PointedLTS.stateCount_eq_natCard]; exact Nat.card_pos
    have hcard1 : Nat.card State' = 1 := by
      dsimp only at hsz
      rw [PointedLTS.stateCount_eq_natCard] at hsz hpos; omega
    have hsub : Subsingleton State' := (Nat.card_eq_one_iff_unique.mp hcard1).1
    have hGinit : G.toPointedLTS.init = ⟨0, by simp [G]⟩ := FinLTS.toPointedLTS_init G
    -- `G.init →^{vis 0} 1`, so `L'.init ⇒^{vis 0} L'.init` (since `State'` is a subsingleton).
    have htr0 : G.toPointedLTS.Tr ⟨0, by simp [G]⟩ (.vis 0) ⟨1, by simp [G]⟩ := by
      rw [FinLTS.toPointedLTS_tr_iff]; simp [G, NatAction.toNat_vis]
    have hlr : SimPreorder (disjointUnion G.toPointedLTS.toLTS L'.toLTS) x
        (.inl ⟨0, by simp [G]⟩) (.inr L'.init) := by
      rw [← hGinit]
      exact ((simEquiv_iff _ _ _ _).mp ((crossSimEquiv_iff _ _ _ _ _).mp
        ((ltsEquiv_iff _ _ _).mp heq))).1
    have hrl : SimPreorder (disjointUnion G.toPointedLTS.toLTS L'.toLTS) x
        (.inr L'.init) (.inl ⟨0, by simp [G]⟩) := by
      rw [← hGinit]
      exact ((simEquiv_iff _ _ _ _).mp ((crossSimEquiv_iff _ _ _ _ _).mp
        ((ltsEquiv_iff _ _ _).mp heq))).2
    obtain ⟨w1, hw1, _⟩ := (isSim_simPreorder _ x).isWeakSimulation.step hlr
      ((disjointUnion_tr_inl_inl _ _).mpr htr0)
    obtain ⟨q1, rfl, hst1⟩ := disjointUnion_sTr_inr_iff.mp hw1
    have hq1_eq : q1 = L'.init := Subsingleton.elim q1 L'.init
    subst hq1_eq
    -- Thus `L'.init ⇒^{vis 0} L'.init` twice, forcing `G` to perform two `vis 0` steps.
    have hstD : (disjointUnion G.toPointedLTS.toLTS L'.toLTS).STr
        (.inr L'.init) (.vis 0) (.inr L'.init) :=
      disjointUnion_sTr_inr_iff.mpr ⟨L'.init, rfl, hst1⟩
    obtain ⟨u1, hu1, hpre1⟩ := simPreorder_sTr hrl hstD
    obtain ⟨g1, rfl, hg1⟩ := disjointUnion_sTr_inl_iff.mp hu1
    obtain ⟨u2, hu2, _⟩ := simPreorder_sTr hpre1 hstD
    obtain ⟨g2, rfl, hg2⟩ := disjointUnion_sTr_inl_iff.mp hu2
    rcases (sTr_ne_tau_iff G.toPointedLTS.toLTS (NatAction.vis_ne_tau 0)).mp hg1 with
      ⟨_, r1, _, hr1_step, hr1_tau⟩
    have hr1_val : r1.1 = 1 := by
      have := (FinLTS.toPointedLTS_tr_iff G _ _ _).mp hr1_step
      simp only [G, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
      exact this.2.2
    have hno_tau : ∀ a b : FinLTSState G, G.toPointedLTS.toLTS.τSTr a b → a = b := by
      intro a b hτ
      induction hτ with
      | refl => rfl
      | @tail mid dst _ hstep _ =>
        have := (FinLTS.toPointedLTS_tr_iff G mid dst HasTau.τ).mp hstep
        rw [toNat_hasTau] at this
        simp [G] at this
    have hg1_val : g1.1 = 1 := by rw [← hno_tau r1 g1 hr1_tau]; exact hr1_val
    rcases (sTr_ne_tau_iff G.toPointedLTS.toLTS (NatAction.vis_ne_tau 0)).mp hg2 with
      ⟨r2, _, htau2, hr2_step, _⟩
    have hr2_eq : g1 = r2 := hno_tau g1 r2 htau2
    have hr2_0 : r2.1 = 0 := by
      have := (FinLTS.toPointedLTS_tr_iff G _ _ _).mp hr2_step
      simp only [G, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
      exact this.1
    rw [← hr2_eq] at hr2_0
    omega

end

end Papers.arxiv_2606_21450
