module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Grätz, "A Denotational Semantics for
   Synchronized Regular Expressions (extended version)", arXiv:2608.18007,
   https://arxiv.org/abs/2608.18007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18007.PSPACESemantics
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic

/-!
# Polynomial-Time Alternating Game Verifier for PSPACE Intersection Decidability

This module defines the deterministic polynomial-time game verifier `pspaceVerifier` implementing
the Savitch-halved alternating version of the Appendix A (`sec:lemma:inPSPACE`,
`main.tex:975-1064`) algorithm for Theorem `lemma:inPSPACE`, and proves
`computableInPolyTime_pspaceVerifier`.

## Main definitions

* `Papers.arxiv_2608_18007.extractEx`, `Papers.arxiv_2608_18007.extractAll`,
  `Papers.arxiv_2608_18007.decodeStates`: move-stream bit extraction and bounded state decoding.
* `Papers.arxiv_2608_18007.savitchStep`, `Papers.arxiv_2608_18007.levelMatchPhase`,
  `Papers.arxiv_2608_18007.levelSavitchPhase`, `Papers.arxiv_2608_18007.levelZeroPhase`,
  `Papers.arxiv_2608_18007.levelStep`, `Papers.arxiv_2608_18007.pspaceVerifier`: the
  three-phase alternating game verifier.

## Main results

* `Papers.arxiv_2608_18007.computableInPolyTime_pspaceVerifier`: `pspaceVerifier` runs in
  deterministic polynomial time under `encPair encPureRegInstance encBits`.
-/

public section

namespace Papers.arxiv_2608_18007

open Turing.MultiTapeTM
open Cslib.BitString

/-! ### Game Verifier Definitions -/

section VerifierDefs

/-- Extract `k` existential-player bits (even positions `0, 2, ..., 2*(k-1)`) from `w`. -/
@[expose] def extractEx (k : ℕ) (w : List Bool) : List Bool :=
  (List.range k).map fun i => w.getD (2 * i) false

/-- Extract `k` universal-player bits (odd positions `1, 3, ..., 2*k - 1`) from `w`. -/
@[expose] def extractAll (k : ℕ) (w : List Bool) : List Bool :=
  (List.range k).map fun i => w.getD (2 * i + 1) false

/-- Decode `count` unary states capped at `width` from `count * width` bits. -/
@[expose] def decodeStates (count width : ℕ) (bits : List Bool) : List ℕ :=
  (listRows count width bits).map (boundedBinaryValue width)

/-- Replace each task's end state (`dir = false`) or start state (`dir = true`) with `zs`. -/
@[expose] def splitTasks (tasks : List (ℕ × ℕ × ℕ)) (zs : List ℕ) (dir : Bool) :
    List (ℕ × ℕ × ℕ) :=
  (List.range tasks.length).map fun i =>
    if dir then
      ((tasks.getD i (0, (0, 0))).1, zs.getD i 0, (tasks.getD i (0, (0, 0))).2.2)
    else
      ((tasks.getD i (0, (0, 0))).1, (tasks.getD i (0, (0, 0))).2.1, zs.getD i 0)

/-- Concrete alternating-game state `(done, ok, curTasks, remMoves)`. -/
abbrev GameState := Bool × Bool × List (ℕ × ℕ × ℕ) × List Bool

/-- One Savitch halving step: read `S` existential midpoint states (each `n` bits) and `1`
universal half-selector bit, updating `curTasks` to the chosen half. -/
@[expose] def savitchStep (S n : ℕ) (st : GameState) : GameState :=
  if st.1 then st
  else if (decodeStates S n (extractEx (S * n) st.2.2.2)).all fun z => decide (z < n) then
    (false, true,
     splitTasks st.2.2.1 (decodeStates S n (extractEx (S * n) st.2.2.2))
       ((st.2.2.2.drop (2 * (S * n))).getD 1 false),
     (st.2.2.2.drop (2 * (S * n))).drop 2)
  else (true, false, [], st.2.2.2.drop (2 * (S * n)))

/-- Phase 1 of an outer level: read existential `altBits` and `guesses`, check consistency and
`matchAllTasks`, read universal `uIdx`, and select the corresponding star-label obligation batch. -/
@[expose] def levelMatchPhase (par : NFAData × PureSRegex Bool ℕ) (st : GameState) : GameState :=
  if st.1 then st
  else
    let nodes := buildRPNNodes (pureToRPN par.2)
    let S := nodes.length
    let n := par.1.1
    let altBits := extractEx S st.2.2.2
    let rem1 := st.2.2.2.drop (2 * S)
    let guesses := decodeStates S n (extractEx (S * n) rem1)
    let rem2 := rem1.drop (2 * (S * n))
    let mRes := matchAllTasks par.1 (pevalTable nodes altBits) st.2.2.1 guesses
    if altConsistent nodes altBits && (guesses.all fun q => decide (q < n)) && mRes.1 then
      let uIdx := boundedBinaryValue S (extractAll S rem2)
      let rem3 := rem2.drop (2 * S)
      if decide (uIdx < mRes.2.length) then
        let tok := (nodes.getD (mRes.2.getD uIdx (0, (0, 0))).1 (0, (0, 0))).1
        (false, true, filterStarTasks nodes mRes.2 tok, rem3)
      else (true, true, [], rem3)
    else (true, false, [], rem2)

/-- Phase 2 of an outer level: run `S * n` Savitch halving steps on the active star tasks. -/
@[expose] def levelSavitchPhase (S n : ℕ) (st : GameState) : GameState :=
  if st.1 then st else (savitchStep S n)^[S * n] st

/-- Phase 3 of an outer level: read `1` existential bit choosing `0` star iterations (checked via
`epsReach` and halting) vs `1` star iteration (continuing to the next outer `Match` level). -/
@[expose] def levelZeroPhase (A : NFAData) (st : GameState) : GameState :=
  if st.1 then st
  else if st.2.2.2.getD 0 false then
    (true, st.2.2.1.all (fun t => epsReach A.1 A.2.2.1 t.2.1 t.2.2), [], st.2.2.2.drop 2)
  else (false, true, st.2.2.1, st.2.2.2.drop 2)

/-- One complete outer level (`Match` + Savitch `MatchStar` + zero-iteration choice). -/
@[expose] def levelStep (par : NFAData × PureSRegex Bool ℕ) (st : GameState) : GameState :=
  levelZeroPhase par.1 (levelSavitchPhase (buildRPNNodes (pureToRPN par.2)).length par.1.1
    (levelMatchPhase par st))

/-- Full alternating game verifier for `pureRegInterNonempty`: constructs the Thompson ε-NFA and
executes `s.size` outer `levelStep` rounds from root task `(s.size - 1, A.start, A.accept)`. -/
@[expose] def pspaceVerifier
    (x : (PureSRegex Bool ℕ × RegularExpression Bool) × List Bool) : Bool :=
  let A := thompsonNFA (regexToRPN x.1.2)
  let S := (buildRPNNodes (pureToRPN x.1.1)).length
  let res := (levelStep (A, x.1.1))^[S] (false, true, [(S - 1, A.2.1.1, A.2.1.2)], x.2)
  res.1 && res.2.1

/-- Range-map expansion of `extractEx`. -/
theorem extractEx_eq_map (k : ℕ) (w : List Bool) :
    extractEx k w = (List.range k).map fun i => w.getD (2 * i) false := rfl

/-- Range-map expansion of `extractAll`. -/
theorem extractAll_eq_map (k : ℕ) (w : List Bool) :
    extractAll k w = (List.range k).map fun i => w.getD (2 * i + 1) false := rfl

/-- Row-map expansion of `decodeStates`. -/
theorem decodeStates_eq_map (count width : ℕ) (bits : List Bool) :
    decodeStates count width bits =
      (listRows count width bits).map (boundedBinaryValue width) := rfl

/-- Range-map expansion of `splitTasks`. -/
theorem splitTasks_eq_map (tasks : List (ℕ × ℕ × ℕ)) (zs : List ℕ) (dir : Bool) :
    splitTasks tasks zs dir =
      ((List.range tasks.length).map fun i =>
        if dir then
          ((tasks.getD i (0, (0, 0))).1, zs.getD i 0, (tasks.getD i (0, (0, 0))).2.2)
        else
          ((tasks.getD i (0, (0, 0))).1, (tasks.getD i (0, (0, 0))).2.1, zs.getD i 0)) := rfl

/-- Expansion of `savitchStep`. -/
theorem savitchStep_eq (S n : ℕ) (st : GameState) :
    savitchStep S n st =
      (if st.1 then st
       else if (decodeStates S n (extractEx (S * n) st.2.2.2)).all fun z => decide (z < n) then
         (false, true,
          splitTasks st.2.2.1 (decodeStates S n (extractEx (S * n) st.2.2.2))
            ((st.2.2.2.drop (2 * (S * n))).getD 1 false),
          (st.2.2.2.drop (2 * (S * n))).drop 2)
       else (true, false, [], st.2.2.2.drop (2 * (S * n)))) := rfl

/-- Expansion of `levelMatchPhase`. -/
theorem levelMatchPhase_eq (par : NFAData × PureSRegex Bool ℕ) (st : GameState) :
    levelMatchPhase par st =
      (if st.1 then st
       else
         let nodes := buildRPNNodes (pureToRPN par.2)
         let S := nodes.length
         let n := par.1.1
         let altBits := extractEx S st.2.2.2
         let rem1 := st.2.2.2.drop (2 * S)
         let guesses := decodeStates S n (extractEx (S * n) rem1)
         let rem2 := rem1.drop (2 * (S * n))
         let mRes := matchAllTasks par.1 (pevalTable nodes altBits) st.2.2.1 guesses
         if altConsistent nodes altBits && (guesses.all fun q => decide (q < n)) && mRes.1 then
           let uIdx := boundedBinaryValue S (extractAll S rem2)
           let rem3 := rem2.drop (2 * S)
           if decide (uIdx < mRes.2.length) then
             let tok := (nodes.getD (mRes.2.getD uIdx (0, (0, 0))).1 (0, (0, 0))).1
             (false, true, filterStarTasks nodes mRes.2 tok, rem3)
           else (true, true, [], rem3)
         else (true, false, [], rem2)) := rfl

/-- Expansion of `levelSavitchPhase`. -/
theorem levelSavitchPhase_eq (S n : ℕ) (st : GameState) :
    levelSavitchPhase S n st = if st.1 then st else (savitchStep S n)^[S * n] st := rfl

/-- Expansion of `levelZeroPhase`. -/
theorem levelZeroPhase_eq (A : NFAData) (st : GameState) :
    levelZeroPhase A st =
      (if st.1 then st
       else if st.2.2.2.getD 0 false then
         (true, st.2.2.1.all (fun t => epsReach A.1 A.2.2.1 t.2.1 t.2.2), [], st.2.2.2.drop 2)
       else (false, true, st.2.2.1, st.2.2.2.drop 2)) := rfl

/-- Expansion of `levelStep`. -/
theorem levelStep_eq (par : NFAData × PureSRegex Bool ℕ) (st : GameState) :
    levelStep par st =
      levelZeroPhase par.1 (levelSavitchPhase (buildRPNNodes (pureToRPN par.2)).length par.1.1
        (levelMatchPhase par st)) := rfl

/-- Expansion of `pspaceVerifier`. -/
theorem pspaceVerifier_eq (x : (PureSRegex Bool ℕ × RegularExpression Bool) × List Bool) :
    pspaceVerifier x =
      (let A := thompsonNFA (regexToRPN x.1.2)
       let S := (buildRPNNodes (pureToRPN x.1.1)).length
       let res := (levelStep (A, x.1.1))^[S] (false, true, [(S - 1, A.2.1.1, A.2.1.2)], x.2)
       res.1 && res.2.1) := rfl

end VerifierDefs

/-! ### Polynomial-Time Computability Proofs -/

section VerifierPolyTime

/-- Unary encoding for atoms `(tag, val)`. -/
abbrev encAtom : (ℕ × ℕ) ↪ List Bool :=
  encPair encUnary encUnary

/-- Unary encoding for simultaneous tasks `(nodeIdx, (o, f))`. -/
abbrev encTask : (ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair encUnary (encPair encUnary encUnary)

/-- Encoding for a partial-evaluation table entry `Option (List Atom)`. -/
abbrev encOptAtoms : Option (List (ℕ × ℕ)) ↪ List Bool :=
  encOption (encList encAtom)

/-- Encoding for `GameState`. -/
abbrev encGameState : GameState ↪ List Bool :=
  encPair encBool (encPair encBool (encPair (encList encTask) encBits))

/-- Encoding for outer-level parameter `(A, s)`. -/
abbrev encLevelPar : (NFAData × PureSRegex Bool ℕ) ↪ List Bool :=
  encPair encNFAData encPureSRegex

/-- `extractEx` is computable in polynomial time. -/
theorem computableInPolyTime_extractEx :
    ComputableInPolyTime (fun p : ℕ × List Bool => extractEx p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have hk := ComputableInPolyTime.fst encUnary encBits
  have hw := ComputableInPolyTime.snd encUnary encBits
  have hmap : ComputableInPolyTime
      (fun p : ℕ × List Bool => (List.range p.1).map fun i => p.2.getD (2 * i) false)
      (encPair encUnary encBits) (encList encBool) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hk) ?_
    have hp := ComputableInPolyTime.fst (encPair encUnary encBits) encUnary
    have hi := ComputableInPolyTime.snd (encPair encUnary encBits) encUnary
    exact ComputableInPolyTime.bitsGetDWithInput (hw.comp' hp)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hi) false
  exact (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp' hmap

/-- `extractAll` is computable in polynomial time. -/
theorem computableInPolyTime_extractAll :
    ComputableInPolyTime (fun p : ℕ × List Bool => extractAll p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have hk := ComputableInPolyTime.fst encUnary encBits
  have hw := ComputableInPolyTime.snd encUnary encBits
  have hmap : ComputableInPolyTime
      (fun p : ℕ × List Bool => (List.range p.1).map fun i => p.2.getD (2 * i + 1) false)
      (encPair encUnary encBits) (encList encBool) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hk) ?_
    have hp := ComputableInPolyTime.fst (encPair encUnary encBits) encUnary
    have hi := ComputableInPolyTime.snd (encPair encUnary encBits) encUnary
    exact ComputableInPolyTime.bitsGetDWithInput (hw.comp' hp)
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hi)
        (ComputableInPolyTime.const 1)) false
  exact (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp' hmap

/-- `decodeStates` is computable in polynomial time. -/
theorem computableInPolyTime_decodeStates :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => decodeStates p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) (encList encUnary) := by
  let encIn := encPair (encPair encUnary encUnary) encBits
  have hcw := ComputableInPolyTime.fst (encPair encUnary encUnary) encBits
  have hbits := ComputableInPolyTime.snd (encPair encUnary encUnary) encBits
  have hc := (ComputableInPolyTime.fst encUnary encUnary).comp' hcw
  have hw := (ComputableInPolyTime.snd encUnary encUnary).comp' hcw
  have hrows := ComputableInPolyTime.bitsRowsWithInput hc hw hbits
  refine ComputableInPolyTime.mapWithInput hrows ?_
  exact ComputableInPolyTime.bitsBoundedBinaryValueWithInput
    (hw.comp' (ComputableInPolyTime.fst encIn encBits))
    (ComputableInPolyTime.snd encIn encBits)

private theorem computableInPolyTime_ge6 :
    ComputableInPolyTime (fun t : ℕ => decide (6 ≤ t)) encNat encBool := by
  have h1 : ComputableInPolyTime
      (fun t : ℕ => !(t == 0) && !(t == 1) && !(t == 2) && !(t == 3) && !(t == 4) && !(t == 5))
      encNat encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_and'
              (ComputableInPolyTime.bool_not.comp'
                (ComputableInPolyTime.beq ComputableInPolyTime.id' (ComputableInPolyTime.const 0)))
              (ComputableInPolyTime.bool_not.comp'
                (ComputableInPolyTime.beq ComputableInPolyTime.id' (ComputableInPolyTime.const 1))))
            (ComputableInPolyTime.bool_not.comp'
              (ComputableInPolyTime.beq ComputableInPolyTime.id' (ComputableInPolyTime.const 2))))
          (ComputableInPolyTime.bool_not.comp'
            (ComputableInPolyTime.beq ComputableInPolyTime.id' (ComputableInPolyTime.const 3))))
        (ComputableInPolyTime.bool_not.comp'
          (ComputableInPolyTime.beq ComputableInPolyTime.id' (ComputableInPolyTime.const 4))))
      (ComputableInPolyTime.bool_not.comp'
        (ComputableInPolyTime.beq ComputableInPolyTime.id' (ComputableInPolyTime.const 5)))
  convert h1 using 1
  funext t
  rcases t with _ | _ | _ | _ | _ | _ | t <;> rfl

/-- `altConsistent` is computable in polynomial time. -/
theorem computableInPolyTime_altConsistent :
    ComputableInPolyTime (fun p : List RPNNode × List Bool => altConsistent p.1 p.2)
      (encPair (encList encRPNNode) encBits) encBool := by
  let encIn := encPair (encList encRPNNode) encBits
  have hnds := ComputableInPolyTime.fst (encList encRPNNode) encBits
  have hab := ComputableInPolyTime.snd (encList encRPNNode) encBits
  have hlen := (ComputableInPolyTime.length_list encRPNNode).comp' hnds
  have hrng := ComputableInPolyTime.range.comp' hlen
  refine ComputableInPolyTime.allWithInput hrng ?_
  let enc1 := encPair encIn encUnary
  have hp1 := ComputableInPolyTime.fst encIn encUnary
  have hk1 := ComputableInPolyTime.snd encIn encUnary
  refine ComputableInPolyTime.allWithInput (hrng.comp' hp1) ?_
  let enc2 := encPair enc1 encUnary
  have hq := ComputableInPolyTime.fst enc1 encUnary
  have hk2 := ComputableInPolyTime.snd enc1 encUnary
  have hnd1 := ComputableInPolyTime.listGetDWithInput (hnds.comp' (hp1.comp' hq)) (hk1.comp' hq)
    (0, (0, 0))
  have hnd2 := ComputableInPolyTime.listGetDWithInput (hnds.comp' (hp1.comp' hq)) hk2 (0, (0, 0))
  have ht1 := (ComputableInPolyTime.fst encNat (encPair encUnary encUnary)).comp' hnd1
  have ht2 := (ComputableInPolyTime.fst encNat (encPair encUnary encUnary)).comp' hnd2
  have hge6 := computableInPolyTime_ge6.comp' ht1
  have hev := ComputableInPolyTime.beq
    (ComputableInPolyTime.binary_mod' ht1 (ComputableInPolyTime.const 2))
    (ComputableInPolyTime.const 0)
  have hcond := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' hge6 hev)
    (ComputableInPolyTime.beq ht1 ht2)
  have hb1 := ComputableInPolyTime.bitsGetDWithInput (hab.comp' (hp1.comp' hq)) (hk1.comp' hq) false
  have hb2 := ComputableInPolyTime.bitsGetDWithInput (hab.comp' (hp1.comp' hq)) hk2 false
  exact ComputableInPolyTime.ite hcond (ComputableInPolyTime.beq hb1 hb2)
    (ComputableInPolyTime.const true)

private theorem computableInPolyTime_pevalNodeAux :
    ComputableInPolyTime
      (fun p : (RPNNode × Bool) × (List (Option (List (ℕ × ℕ))) × ℕ) =>
        pevalNodeAux p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encRPNNode encBool) (encPair (encList encOptAtoms) encUnary))
      encOptAtoms := by
  let encA := encPair encRPNNode encBool
  let encB := encPair (encList encOptAtoms) encUnary
  let encIn := encPair encA encB
  have h1 := ComputableInPolyTime.fst encA encB
  have h2 := ComputableInPolyTime.snd encA encB
  have hnd := (ComputableInPolyTime.fst encRPNNode encBool).comp' h1
  have hbit := (ComputableInPolyTime.snd encRPNNode encBool).comp' h1
  have hdp := (ComputableInPolyTime.fst (encList encOptAtoms) encUnary).comp' h2
  have hk := (ComputableInPolyTime.snd (encList encOptAtoms) encUnary).comp' h2
  have htok := (ComputableInPolyTime.fst encNat (encPair encUnary encUnary)).comp' hnd
  have hch := (ComputableInPolyTime.snd encNat (encPair encUnary encUnary)).comp' hnd
  have hc1 := (ComputableInPolyTime.fst encUnary encUnary).comp' hch
  have hc2 := (ComputableInPolyTime.snd encUnary encUnary).comp' hch
  have hdp1 := ComputableInPolyTime.listGetDWithInput hdp hc1 none
  have hdp2 := ComputableInPolyTime.listGetDWithInput hdp hc2 none
  have hcat : ComputableInPolyTime
      (fun p : (RPNNode × Bool) × (List (Option (List (ℕ × ℕ))) × ℕ) =>
        (p.2.1.getD p.1.1.2.1 none).elim none fun a₁ =>
          (p.2.1.getD p.1.1.2.2 none).elim none fun a₂ => some (a₁ ++ a₂))
      encIn encOptAtoms := by
    refine ComputableInPolyTime.optionElimWithInput hdp1 (ComputableInPolyTime.const none) ?_
    have hp := ComputableInPolyTime.fst encIn (encList encAtom)
    have ha1 := ComputableInPolyTime.snd encIn (encList encAtom)
    refine ComputableInPolyTime.optionElimWithInput (hdp2.comp' hp)
      (ComputableInPolyTime.const none) ?_
    have hq := ComputableInPolyTime.fst (encPair encIn (encList encAtom)) (encList encAtom)
    have ha2 := ComputableInPolyTime.snd (encPair encIn (encList encAtom)) (encList encAtom)
    exact (ComputableInPolyTime.optionSome (encList encAtom)).comp'
      (ComputableInPolyTime.listAppend' (ha1.comp' hq) ha2)
  have halt := ComputableInPolyTime.ite hbit hdp2 hdp1
  have hstar := (ComputableInPolyTime.optionSome (encList encAtom)).comp'
    (ComputableInPolyTime.cons' ((ComputableInPolyTime.const 1).prod hk)
      (ComputableInPolyTime.const []))
  have hev := ComputableInPolyTime.beq
    (ComputableInPolyTime.binary_mod' htok (ComputableInPolyTime.const 2))
    (ComputableInPolyTime.const 0)
  simp only [pevalNodeAux_eq]
  exact ComputableInPolyTime.ite (ComputableInPolyTime.beq htok (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const none) <|
    ComputableInPolyTime.ite (ComputableInPolyTime.beq htok (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const (some [])) <|
    ComputableInPolyTime.ite (ComputableInPolyTime.beq htok (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.const (some [(0, 0)])) <|
    ComputableInPolyTime.ite (ComputableInPolyTime.beq htok (ComputableInPolyTime.const 3))
      (ComputableInPolyTime.const (some [(0, 1)])) <|
    ComputableInPolyTime.ite (ComputableInPolyTime.beq htok (ComputableInPolyTime.const 4))
      hcat <|
    ComputableInPolyTime.ite (ComputableInPolyTime.beq htok (ComputableInPolyTime.const 5))
      (ComputableInPolyTime.const none) <|
    ComputableInPolyTime.ite hev halt hstar

/-- `pevalTable` on `buildRPNNodes (pureToRPN s)` is computable in polynomial time. -/
theorem computableInPolyTime_pevalTable_pure :
    ComputableInPolyTime
      (fun p : PureSRegex Bool ℕ × List Bool =>
        pevalTable (buildRPNNodes (pureToRPN p.1)) p.2)
      (encPair encPureSRegex encBits) (encList encOptAtoms) := by
  let encIn := encPair encPureSRegex encBits
  let encPar := encPair (encList encRPNNode) encBits
  have hs := ComputableInPolyTime.fst encPureSRegex encBits
  have hab := ComputableInPolyTime.snd encPureSRegex encBits
  have hnodes := computableInPolyTime_buildRPNNodes.comp' (computableInPolyTime_pureToRPN.comp' hs)
  have hpar := hnodes.prod hab
  have hlen := (ComputableInPolyTime.length_list encRPNNode).comp' hnodes
  have hrng := ComputableInPolyTime.range.comp' hlen
  have hstep : ComputableInPolyTime
      (fun q : ((List RPNNode × List Bool) × List (Option (List (ℕ × ℕ)))) × ℕ =>
        q.1.2 ++ [pevalNodeAux (q.1.1.1.getD q.2 (0, (0, 0))) (q.1.1.2.getD q.2 false) q.1.2 q.2])
      (encPair (encPair encPar (encList encOptAtoms)) encUnary) (encList encOptAtoms) := by
    have hq1 := ComputableInPolyTime.fst (encPair encPar (encList encOptAtoms)) encUnary
    have hk := ComputableInPolyTime.snd (encPair encPar (encList encOptAtoms)) encUnary
    have hpar' := (ComputableInPolyTime.fst encPar (encList encOptAtoms)).comp' hq1
    have hdp := (ComputableInPolyTime.snd encPar (encList encOptAtoms)).comp' hq1
    have hnds := (ComputableInPolyTime.fst (encList encRPNNode) encBits).comp' hpar'
    have hbits := (ComputableInPolyTime.snd (encList encRPNNode) encBits).comp' hpar'
    have hnd := ComputableInPolyTime.listGetDWithInput hnds hk (0, (0, 0))
    have hbit := ComputableInPolyTime.bitsGetDWithInput hbits hk false
    have hent := computableInPolyTime_pevalNodeAux.comp' ((hnd.prod hbit).prod (hdp.prod hk))
    exact ComputableInPolyTime.listAppend' hdp
      (ComputableInPolyTime.cons' hent (ComputableInPolyTime.const []))
  let inv : (PureSRegex Bool ℕ × List Bool) → List ℕ → List (Option (List (ℕ × ℕ))) → Prop :=
    fun p consumed dp =>
      dp.length = consumed.length ∧
      ∀ j (hj : j < consumed.length),
        dp.getD j none = (pevalTable (buildRPNNodes (pureToRPN p.1)) p.2).getD j none
  have hsz : PolyBounded (fun p : PureSRegex Bool ℕ × List Bool => (encIn p).length)
      (fun p => 50 * (encIn p).length ^ 3 + 50 * (encIn p).length ^ 2 + 50) :=
    (((PolyBounded.const 50).mul (PolyBounded.self.pow 3)).add
      ((PolyBounded.const 50).mul (PolyBounded.self.pow 2))).add (.const 50)
  have hfold := (ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encPar) (encA := encUnary) (encB := encList encOptAtoms)
    (encL := encList encUnary)
    (step := fun (par : List RPNNode × List Bool) (dp : List (Option (List (ℕ × ℕ)))) (k : ℕ) =>
      dp ++ [pevalNodeAux (par.1.getD k (0, (0, 0))) (par.2.getD k false) dp k])
    hpar hrng (ComputableInPolyTime.const []) hstep
    inv (fun _ => ⟨rfl, fun _ h => (by simp at h)⟩)
    (fun p consumed dp k hpref hinv => by
      have hlen_nd : (buildRPNNodes (pureToRPN p.1)).length = p.1.size :=
        (buildRPNNodes_pure_spec p.1).1
      have hpref_len : consumed.length + 1 ≤ (buildRPNNodes (pureToRPN p.1)).length := by
        have h1 := hpref.length_le; simp at h1; omega
      have hcons_eq : consumed ++ [k] = List.range (consumed.length + 1) := by
        rcases hpref with ⟨tail, htail⟩
        have h1 := congrArg (List.take (consumed.length + 1)) htail
        rw [List.take_left' (by simp), List.take_range, Nat.min_eq_left hpref_len] at h1
        exact h1
      have hk_eq : k = consumed.length := by
        have h1 := congrArg (fun l => l[consumed.length]?) hcons_eq
        simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
          List.getElem?_range (Nat.lt_succ_self _), Option.some.injEq] at h1
        exact h1
      have hdp_eq : dp = (List.range consumed.length).foldl
          (fun d j => d ++ [pevalNodeAux ((buildRPNNodes (pureToRPN p.1)).getD j (0, (0, 0)))
            (p.2.getD j false) d j]) [] := by
        refine List.ext_getElem ?_ fun j hj1 hj2 => ?_
        · rw [hinv.1, (pevalTable_fold_spec _ _ _).1]
        · have hjc : j < consumed.length := by rw [← hinv.1]; exact hj1
          have h1 := hinv.2 j hjc
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some] at h1
          have h2 : ((List.range consumed.length).foldl _ []).getD j none =
              (pevalTable (buildRPNNodes (pureToRPN p.1)) p.2).getD j none :=
            pevalTable_prefix_getD _ _ hjc (by omega)
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some] at h2
          exact h1.trans h2.symm
      refine ⟨by simp [hinv.1], fun j hj => ?_⟩
      simp only [List.length_append, List.length_singleton] at hj
      by_cases hlt : j < consumed.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hinv.1]; exact hlt),
          ← List.getD_eq_getElem?_getD]
        exact hinv.2 j hlt
      · have hjeq : j = consumed.length := by omega
        subst hjeq; subst hk_eq
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hinv.1]), hinv.1,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hdp_eq]
        exact ((pevalTable_fold_spec _ _ _).2 consumed.length (by omega)).symm)
    hsz fun p consumed dp hpref hinv => by
      set L := (encIn p).length
      have hlen_nd : (buildRPNNodes (pureToRPN p.1)).length = p.1.size :=
        (buildRPNNodes_pure_spec p.1).1
      have hs_le : p.1.size ≤ L := by
        have h1 : (pureToRPN p.1).length ≤ (encList encNat (pureToRPN p.1)).length :=
          SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) (pureToRPN p.1)
        have h2 := length_le_encPair_left encPureSRegex encBits p
        rw [length_pureToRPN] at h1
        change (encList encNat (pureToRPN p.1)).length ≤ L at h2
        omega
      have hc_le : consumed.length ≤ p.1.size := by
        have h1 := hpref.length_le
        simp only [List.length_range, hlen_nd] at h1; exact h1
      have hel : ∀ e ∈ dp, (encOptAtoms e).length ≤ 10 * L ^ 2 + 10 * L + 2 := by
        intro e he
        rw [List.mem_iff_getElem] at he
        rcases he with ⟨j, hj, rfl⟩
        have hjc : j < consumed.length := by rw [← hinv.1]; exact hj
        have hj_s : j < p.1.size := lt_of_lt_of_le hjc hc_le
        have hget : dp[j]'hj = (pevalTable (buildRPNNodes (pureToRPN p.1)) p.2).getD j none := by
          have := hinv.2 j hjc
          rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this
        rw [hget]
        cases hopt : (pevalTable (buildRPNNodes (pureToRPN p.1)) p.2).getD j none with
        | none =>
          simp only [encOptAtoms, encOption_none, List.length_nil]; exact Nat.zero_le _
        | some atoms =>
          have hlen_at := length_le_of_pevalTable p.1 p.2 hj_s hopt
          have hsub_le : ((pureSubexprs p.1)[j]'(by rw [length_pureSubexprs]; exact hj_s)).size ≤
              p.1.size := by
            have h1 : ∀ (r : PureSRegex Bool ℕ), ∀ e ∈ pureSubexprs r, e.size ≤ r.size := by
              intro r
              induction r with
              | empty =>
                intro e he; simp only [pureSubexprs_empty, List.mem_singleton] at he; subst he; rfl
              | epsilon =>
                intro e he
                simp only [pureSubexprs_epsilon, List.mem_singleton] at he; subst he; rfl
              | char _ =>
                intro e he; simp only [pureSubexprs_char, List.mem_singleton] at he; subst he; rfl
              | concat a b iha ihb =>
                intro e he
                simp only [pureSubexprs_concat, List.mem_append, List.mem_singleton] at he
                rcases he with (h | h) | rfl
                · exact (iha e h).trans (by simp; omega)
                · exact (ihb e h).trans (by simp; omega)
                · exact le_rfl
              | alt _ a b iha ihb =>
                intro e he
                simp only [pureSubexprs_alt, List.mem_append, List.mem_singleton] at he
                rcases he with (h | h) | rfl
                · exact (iha e h).trans (by simp; omega)
                · exact (ihb e h).trans (by simp; omega)
                · exact le_rfl
              | star _ a iha =>
                intro e he
                simp only [pureSubexprs_star, List.mem_append, List.mem_singleton] at he
                rcases he with h | rfl
                · exact (iha e h).trans (by simp)
                · exact le_rfl
            exact h1 p.1 _ (List.getElem_mem _)
          have hwf_at := ((pevalTable_spec p.1 p.2 j hj_s).1 atoms hopt).1
          have hat_enc : (encList encAtom atoms).length ≤ L * (2 * (2 * L + 4) + 1) := by
            have h1 := length_encList_le encAtom atoms (b := 2 * L + 4) fun a ha => by
              rcases hwf_at a ha with rfl | rfl | ⟨h1, h2, _⟩
              · simp only [encAtom, length_encPair, encUnary_apply, List.length_replicate]; omega
              · simp only [encAtom, length_encPair, encUnary_apply, List.length_replicate]; omega
              · simp only [encAtom, length_encPair, encUnary_apply, List.length_replicate, h1]
                omega
            exact h1.trans (Nat.mul_le_mul_right _ (by omega))
          simp only [encOptAtoms, encOption_some, List.length_cons]
          nlinarith
      have h1 := length_encList_le encOptAtoms dp (b := 10 * L ^ 2 + 10 * L + 2) hel
      have h2 := h1.trans (Nat.mul_le_mul_right _ (show dp.length ≤ L by omega))
      nlinarith).1
  exact hfold

private theorem computableInPolyTime_matchAtomStep_of
    (cr : NFAData × Bool × (ℕ × ℕ) → Bool)
    (hcr : ComputableInPolyTime cr
      (encPair encNFAData (encPair encBool (encPair encUnary encUnary))) encBool) :
    let encPar := encPair encNFAData (encPair (encList encAtom) encUnary)
    let encAcc := encPair encBool (encPair encUnary (encPair (encList encUnary) (encList encTask)))
    ComputableInPolyTime
      (fun q : ((NFAData × List (ℕ × ℕ) × ℕ) ×
          (Bool × ℕ × List ℕ × List (ℕ × ℕ × ℕ))) × ℕ =>
        if q.2 + 1 == q.1.1.2.1.length then
          if (q.1.1.2.1.getD q.2 (0, 0)).1 == 0 then
            (q.1.2.1 && cr (q.1.1.1, ((q.1.1.2.1.getD q.2 (0, 0)).2 == 1),
              (q.1.2.2.1, q.1.1.2.2)),
             q.1.1.2.2, q.1.2.2.2.1, q.1.2.2.2.2)
          else
            (q.1.2.1, q.1.1.2.2, q.1.2.2.2.1,
             q.1.2.2.2.2 ++ [((q.1.1.2.1.getD q.2 (0, 0)).2, q.1.2.2.1, q.1.1.2.2)])
        else
          if (q.1.1.2.1.getD q.2 (0, 0)).1 == 0 then
            (q.1.2.1 && cr (q.1.1.1, ((q.1.1.2.1.getD q.2 (0, 0)).2 == 1),
              (q.1.2.2.1, q.1.2.2.2.1.headD 0)),
             q.1.2.2.2.1.headD 0, q.1.2.2.2.1.tail, q.1.2.2.2.2)
          else
            (q.1.2.1, q.1.2.2.2.1.headD 0, q.1.2.2.2.1.tail,
             q.1.2.2.2.2 ++ [((q.1.1.2.1.getD q.2 (0, 0)).2, q.1.2.2.1, q.1.2.2.2.1.headD 0)]))
      (encPair (encPair encPar encAcc) encUnary) encAcc := by
  intro encPar encAcc
  have h1 := ComputableInPolyTime.fst (encPair encPar encAcc) encUnary
  have hidx := ComputableInPolyTime.snd (encPair encPar encAcc) encUnary
  have hpar := (ComputableInPolyTime.fst encPar encAcc).comp' h1
  have hacc := (ComputableInPolyTime.snd encPar encAcc).comp' h1
  have hA := (ComputableInPolyTime.fst encNFAData (encPair (encList encAtom) encUnary)).comp' hpar
  have haf := (ComputableInPolyTime.snd encNFAData (encPair (encList encAtom) encUnary)).comp' hpar
  have hats := (ComputableInPolyTime.fst (encList encAtom) encUnary).comp' haf
  have hf := (ComputableInPolyTime.snd (encList encAtom) encUnary).comp' haf
  have hok := (ComputableInPolyTime.fst encBool _).comp' hacc
  have hacc1 := (ComputableInPolyTime.snd encBool _).comp' hacc
  have hcur := (ComputableInPolyTime.fst encUnary _).comp' hacc1
  have hacc2 := (ComputableInPolyTime.snd encUnary _).comp' hacc1
  have hgs := (ComputableInPolyTime.fst (encList encUnary) (encList encTask)).comp' hacc2
  have hst := (ComputableInPolyTime.snd (encList encUnary) (encList encTask)).comp' hacc2
  have hat := ComputableInPolyTime.listGetDWithInput hats hidx (0, 0)
  have hat1 := (ComputableInPolyTime.fst encUnary encUnary).comp' hat
  have hat2 := (ComputableInPolyTime.snd encUnary encUnary).comp' hat
  have htag0 := ComputableInPolyTime.unary_beq hat1 (ComputableInPolyTime.const 0)
  have hchr := ComputableInPolyTime.unary_beq hat2 (ComputableInPolyTime.const 1)
  have hlast := ComputableInPolyTime.unary_beq
    (ComputableInPolyTime.unary_add' hidx (ComputableInPolyTime.const 1))
    ((ComputableInPolyTime.length_list encAtom).comp' hats)
  have hhd := (ComputableInPolyTime.headD (encA := encUnary) (encL := encList encUnary) 0).comp' hgs
  have htl := (ComputableInPolyTime.listTail encUnary).comp' hgs
  have hb1 :=
    (ComputableInPolyTime.bool_and' hok (hcr.comp' (hA.prod (hchr.prod (hcur.prod hf))))).prod
      (hf.prod (hgs.prod hst))
  have hb2 := hok.prod (hf.prod (hgs.prod (ComputableInPolyTime.listAppend' hst
    (ComputableInPolyTime.cons' (hat2.prod (hcur.prod hf)) (ComputableInPolyTime.const [])))))
  have hb3 :=
    (ComputableInPolyTime.bool_and' hok (hcr.comp' (hA.prod (hchr.prod (hcur.prod hhd))))).prod
      (hhd.prod (htl.prod hst))
  have hb4 := hok.prod (hhd.prod (htl.prod (ComputableInPolyTime.listAppend' hst
    (ComputableInPolyTime.cons' (hat2.prod (hcur.prod hhd)) (ComputableInPolyTime.const [])))))
  exact ComputableInPolyTime.ite hlast
    (ComputableInPolyTime.ite htag0 hb1 hb2)
    (ComputableInPolyTime.ite htag0 hb3 hb4)

private theorem computableInPolyTime_matchAtoms_of
    (er : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) → Bool)
    (her : ComputableInPolyTime er (encPair encEpsPar (encPair encUnary encUnary)) encBool)
    (cr : NFAData × Bool × (ℕ × ℕ) → Bool)
    (hcr : ComputableInPolyTime cr
      (encPair encNFAData (encPair encBool (encPair encUnary encUnary))) encBool) :
    let encIn := encPair encNFAData (encPair (encPair encUnary encUnary)
      (encPair (encList encAtom) (encList encUnary)))
    let encOut := encPair encBool (encPair (encList encUnary) (encList encTask))
    ComputableInPolyTime
      (fun p : NFAData × (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ =>
        if p.2.2.1.length == 0 then
          (er ((p.1.1, p.1.2.2.1), (p.2.1.1, p.2.1.2)), p.2.2.2, [])
        else
          let res := (List.range p.2.2.1.length).foldl
            (fun (acc : Bool × ℕ × List ℕ × List (ℕ × ℕ × ℕ)) (idx : ℕ) =>
              if idx + 1 == p.2.2.1.length then
                if (p.2.2.1.getD idx (0, 0)).1 == 0 then
                  (acc.1 && cr (p.1, ((p.2.2.1.getD idx (0, 0)).2 == 1), (acc.2.1, p.2.1.2)),
                   p.2.1.2, acc.2.2.1, acc.2.2.2)
                else
                  (acc.1, p.2.1.2, acc.2.2.1,
                   acc.2.2.2 ++ [((p.2.2.1.getD idx (0, 0)).2, acc.2.1, p.2.1.2)])
              else
                if (p.2.2.1.getD idx (0, 0)).1 == 0 then
                  (acc.1 && cr (p.1, ((p.2.2.1.getD idx (0, 0)).2 == 1),
                    (acc.2.1, acc.2.2.1.headD 0)),
                   acc.2.2.1.headD 0, acc.2.2.1.tail, acc.2.2.2)
                else
                  (acc.1, acc.2.2.1.headD 0, acc.2.2.1.tail,
                   acc.2.2.2 ++ [((p.2.2.1.getD idx (0, 0)).2, acc.2.1, acc.2.2.1.headD 0)]))
            (true, p.2.1.1, p.2.2.2, [])
          (res.1, res.2.2.1, res.2.2.2))
      encIn encOut := by
  intro encIn encOut
  let encPar := encPair encNFAData (encPair (encList encAtom) encUnary)
  let encAcc := encPair encBool (encPair encUnary (encPair (encList encUnary) (encList encTask)))
  have hA := ComputableInPolyTime.fst encNFAData
    (encPair (encPair encUnary encUnary) (encPair (encList encAtom) (encList encUnary)))
  have h1 := ComputableInPolyTime.snd encNFAData
    (encPair (encPair encUnary encUnary) (encPair (encList encAtom) (encList encUnary)))
  have hof := (ComputableInPolyTime.fst (encPair encUnary encUnary)
    (encPair (encList encAtom) (encList encUnary))).comp' h1
  have h2 := (ComputableInPolyTime.snd (encPair encUnary encUnary)
    (encPair (encList encAtom) (encList encUnary))).comp' h1
  have ho := (ComputableInPolyTime.fst encUnary encUnary).comp' hof
  have hf := (ComputableInPolyTime.snd encUnary encUnary).comp' hof
  have hats := (ComputableInPolyTime.fst (encList encAtom) (encList encUnary)).comp' h2
  have hgs := (ComputableInPolyTime.snd (encList encAtom) (encList encUnary)).comp' h2
  have hlen := (ComputableInPolyTime.length_list encAtom).comp' hats
  have hA_n := (ComputableInPolyTime.fst encUnary
    (encPair encNFAEdge (encPair (encList encNFAEdge)
      (encPair (encList encNFAEdge) (encList encNFAEdge))))).comp' hA
  have hA_1 := (ComputableInPolyTime.snd encUnary
    (encPair encNFAEdge (encPair (encList encNFAEdge)
      (encPair (encList encNFAEdge) (encList encNFAEdge))))).comp' hA
  have hA_2 := (ComputableInPolyTime.snd encNFAEdge
    (encPair (encList encNFAEdge)
      (encPair (encList encNFAEdge) (encList encNFAEdge)))).comp' hA_1
  have hA_eps := (ComputableInPolyTime.fst (encList encNFAEdge)
    (encPair (encList encNFAEdge) (encList encNFAEdge))).comp' hA_2
  have hzero : ComputableInPolyTime
      (fun p : NFAData × (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ =>
        (er ((p.1.1, p.1.2.2.1), (p.2.1.1, p.2.1.2)), p.2.2.2, ([] : List (ℕ × ℕ × ℕ))))
      encIn encOut :=
    (her.comp' ((hA_n.prod hA_eps).prod (ho.prod hf))).prod
      (hgs.prod (ComputableInPolyTime.const (encOut := encList encTask) ([] : List (ℕ × ℕ × ℕ))))
  let stepFn : (NFAData × List (ℕ × ℕ) × ℕ) →
      (Bool × ℕ × List ℕ × List (ℕ × ℕ × ℕ)) → ℕ →
      (Bool × ℕ × List ℕ × List (ℕ × ℕ × ℕ)) := fun par acc idx =>
    if idx + 1 == par.2.1.length then
      if (par.2.1.getD idx (0, 0)).1 == 0 then
        (acc.1 && cr (par.1, ((par.2.1.getD idx (0, 0)).2 == 1), (acc.2.1, par.2.2)),
         par.2.2, acc.2.2.1, acc.2.2.2)
      else
        (acc.1, par.2.2, acc.2.2.1,
         acc.2.2.2 ++ [((par.2.1.getD idx (0, 0)).2, acc.2.1, par.2.2)])
    else
      if (par.2.1.getD idx (0, 0)).1 == 0 then
        (acc.1 && cr (par.1, ((par.2.1.getD idx (0, 0)).2 == 1), (acc.2.1, acc.2.2.1.headD 0)),
         acc.2.2.1.headD 0, acc.2.2.1.tail, acc.2.2.2)
      else
        (acc.1, acc.2.2.1.headD 0, acc.2.2.1.tail,
         acc.2.2.2 ++ [((par.2.1.getD idx (0, 0)).2, acc.2.1, acc.2.2.1.headD 0)])
  let inv : (NFAData × (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ) → List ℕ →
      (Bool × ℕ × List ℕ × List (ℕ × ℕ × ℕ)) → Prop := fun p consumed acc =>
    acc.2.1 ≤ (encIn p).length ∧
    acc.2.2.1.length ≤ p.2.2.2.length ∧
    (∀ q ∈ acc.2.2.1, q ≤ (encIn p).length) ∧
    acc.2.2.2.length ≤ consumed.length ∧
    ∀ t ∈ acc.2.2.2, t.1 ≤ (encIn p).length ∧ t.2.1 ≤ (encIn p).length ∧ t.2.2 ≤ (encIn p).length
  have hsz : PolyBounded (fun p : NFAData × (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ => (encIn p).length)
      (fun p => 60 * (encIn p).length ^ 2 + 60 * (encIn p).length + 60) :=
    (((PolyBounded.const 60).mul (PolyBounded.self.pow 2)).add
      ((PolyBounded.const 60).mul PolyBounded.self)).add (.const 60)
  have hfold := (ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encPar) (encA := encUnary) (encB := encAcc)
    (encL := encList encUnary) (step := stepFn)
    (hA.prod (hats.prod hf)) (ComputableInPolyTime.range.comp' hlen)
    ((ComputableInPolyTime.const true).prod (ho.prod (hgs.prod (ComputableInPolyTime.const []))))
    (computableInPolyTime_matchAtomStep_of cr hcr)
    inv
    (fun p => by
      have ho_le : p.2.1.1 ≤ (encIn p).length := by
        have h1 := length_le_encPair_right encNFAData
          (encPair (encPair encUnary encUnary) (encPair (encList encAtom) (encList encUnary))) p
        have h2 := length_le_encPair_left (encPair encUnary encUnary)
          (encPair (encList encAtom) (encList encUnary)) p.2
        have h3 := length_le_encPair_left encUnary encUnary p.2.1
        simp only [encUnary_apply, List.length_replicate] at h3; dsimp only [encIn]; omega
      have hgs_le : ∀ q ∈ p.2.2.2, q ≤ (encIn p).length := by
        intro q hq
        have h1 := length_le_encPair_right encNFAData
          (encPair (encPair encUnary encUnary) (encPair (encList encAtom) (encList encUnary))) p
        have h2 := length_le_encPair_right (encPair encUnary encUnary)
          (encPair (encList encAtom) (encList encUnary)) p.2
        have h3 := length_le_encPair_right (encList encAtom) (encList encUnary) p.2.2
        have h4 := SizedListEncoding.length_elem_le (encA := encUnary)
          (encL := encList encUnary) p.2.2.2 q hq
        simp only [encUnary_apply, List.length_replicate] at h4; dsimp only [encIn]; omega
      exact ⟨ho_le, le_rfl, hgs_le, by simp, fun _ h => by cases h⟩)
    (fun p consumed acc idx _ hinv => by
      rcases hinv with ⟨hcur, hglen, hgbd, hstlen, hstbd⟩
      have hf_le : p.2.1.2 ≤ (encIn p).length := by
        have h1 := length_le_encPair_right encNFAData
          (encPair (encPair encUnary encUnary) (encPair (encList encAtom) (encList encUnary))) p
        have h2 := length_le_encPair_left (encPair encUnary encUnary)
          (encPair (encList encAtom) (encList encUnary)) p.2
        have h3 := length_le_encPair_right encUnary encUnary p.2.1
        simp only [encUnary_apply, List.length_replicate] at h3; dsimp only [encIn]; omega
      have hat2_le : (p.2.2.1.getD idx (0, 0)).2 ≤ (encIn p).length := by
        by_cases hlt : idx < p.2.2.1.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          have h1 := length_le_encPair_right encNFAData
            (encPair (encPair encUnary encUnary) (encPair (encList encAtom) (encList encUnary))) p
          have h2 := length_le_encPair_right (encPair encUnary encUnary)
            (encPair (encList encAtom) (encList encUnary)) p.2
          have h3 := length_le_encPair_left (encList encAtom) (encList encUnary) p.2.2
          have h4 := SizedListEncoding.length_elem_le (encA := encAtom)
            (encL := encList encAtom) p.2.2.1 _ (List.getElem_mem hlt)
          have h5 := length_le_encPair_right encUnary encUnary (p.2.2.1[idx]'hlt)
          simp only [encUnary_apply, List.length_replicate] at h5; dsimp only [encIn, encAtom] at *
          omega
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          exact Nat.zero_le _
      have hhd_le : acc.2.2.1.headD 0 ≤ (encIn p).length := by
        cases h : acc.2.2.1 with
        | nil => simp
        | cons q _ => exact hgbd q (by simp [h])
      have htl_len : acc.2.2.1.tail.length ≤ p.2.2.2.length := by
        simp only [List.length_tail]; omega
      have htl_bd : ∀ q ∈ acc.2.2.1.tail, q ≤ (encIn p).length :=
        fun q hq => hgbd q (List.mem_of_mem_tail hq)
      simp only [inv, stepFn, List.length_append, List.length_singleton]
      split_ifs <;> dsimp only
      · exact ⟨hf_le, hglen, hgbd, by omega, hstbd⟩
      · refine ⟨hf_le, hglen, hgbd, by simp; omega, fun t ht => ?_⟩
        rcases List.mem_append.mp ht with h1 | h2
        · exact hstbd t h1
        · rw [List.mem_singleton] at h2; subst h2; exact ⟨hat2_le, hcur, hf_le⟩
      · exact ⟨hhd_le, htl_len, htl_bd, by omega, hstbd⟩
      · refine ⟨hhd_le, htl_len, htl_bd, by simp; omega, fun t ht => ?_⟩
        rcases List.mem_append.mp ht with h1 | h2
        · exact hstbd t h1
        · rw [List.mem_singleton] at h2; subst h2; exact ⟨hat2_le, hcur, hhd_le⟩)
    hsz fun p consumed acc hpref hinv => by
      rcases hinv with ⟨hcur, hglen, hgbd, hstlen, hstbd⟩
      set L := (encIn p).length
      have hgs_len_le : p.2.2.2.length ≤ L := by
        have h1 := length_le_encPair_right encNFAData
          (encPair (encPair encUnary encUnary) (encPair (encList encAtom) (encList encUnary))) p
        have h2 := length_le_encPair_right (encPair encUnary encUnary)
          (encPair (encList encAtom) (encList encUnary)) p.2
        have h3 := length_le_encPair_right (encList encAtom) (encList encUnary) p.2.2
        have h4 := SizedListEncoding.length_le (encA := encUnary) (encL := encList encUnary) p.2.2.2
        change _ ≤ L at h1
        omega
      have hc_le : consumed.length ≤ L := by
        have h0 := hpref.length_le; simp at h0
        have h1 := length_le_encPair_right encNFAData
          (encPair (encPair encUnary encUnary) (encPair (encList encAtom) (encList encUnary))) p
        have h2 := length_le_encPair_right (encPair encUnary encUnary)
          (encPair (encList encAtom) (encList encUnary)) p.2
        have h3 := length_le_encPair_left (encList encAtom) (encList encUnary) p.2.2
        have h4 := SizedListEncoding.length_le (encA := encAtom) (encL := encList encAtom) p.2.2.1
        change _ ≤ L at h1
        omega
      have hb_gs : (encList encUnary acc.2.2.1).length ≤ L * (2 * L + 1) :=
        (length_encList_le encUnary acc.2.2.1 (b := L) fun q hq => by
          simp only [encUnary_apply, List.length_replicate]; exact hgbd q hq).trans
            (Nat.mul_le_mul_right _ (by omega))
      have hb_st : (encList encTask acc.2.2.2).length ≤ L * (2 * (6 * L + 4) + 1) :=
        (length_encList_le encTask acc.2.2.2 (b := 6 * L + 4) fun t ht => by
          obtain ⟨h1, h2, h3⟩ := hstbd t ht
          simp only [encTask, length_encPair, encUnary_apply, List.length_replicate]; omega).trans
            (Nat.mul_le_mul_right _ (by omega))
      simp only [encAcc, length_encPair, encBool_apply, List.length_singleton,
        encUnary_apply, List.length_replicate]
      nlinarith).1
  have hres1 := (ComputableInPolyTime.fst encBool _).comp' hfold
  have hres2 := (ComputableInPolyTime.snd encUnary _).comp'
    ((ComputableInPolyTime.snd encBool _).comp' hfold)
  exact ComputableInPolyTime.ite
    (ComputableInPolyTime.unary_beq hlen (ComputableInPolyTime.const 0))
    hzero (hres1.prod hres2)

private theorem computableInPolyTime_matchAtoms :
    ComputableInPolyTime
      (fun p : NFAData × (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ =>
        matchAtoms p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair encNFAData (encPair (encPair encUnary encUnary)
        (encPair (encList encAtom) (encList encUnary))))
      (encPair encBool (encPair (encList encUnary) (encList encTask))) := by
  convert computableInPolyTime_matchAtoms_of _ computableInPolyTime_epsReach
    _ computableInPolyTime_charReach using 1
  funext p; simp only [matchAtoms_eq]; rfl

private theorem computableInPolyTime_matchAllTasks_of
    (ma : NFAData × (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ → Bool × List ℕ × List (ℕ × ℕ × ℕ))
    (hma : ComputableInPolyTime ma
      (encPair encNFAData (encPair (encPair encUnary encUnary)
        (encPair (encList encAtom) (encList encUnary))))
      (encPair encBool (encPair (encList encUnary) (encList encTask))))
    (hma_bd : ∀ A o f atoms gs,
      (ma (A, (o, f), atoms, gs)).2.1.length ≤ gs.length ∧
      (∀ q ∈ (ma (A, (o, f), atoms, gs)).2.1, q ∈ gs) ∧
      (ma (A, (o, f), atoms, gs)).2.2.length ≤ atoms.length ∧
      ∀ st ∈ (ma (A, (o, f), atoms, gs)).2.2,
        (∃ a ∈ atoms, st.1 = a.2) ∧
        (st.2.1 = o ∨ st.2.1 = f ∨ st.2.1 = 0 ∨ st.2.1 ∈ gs) ∧
        (st.2.2 = o ∨ st.2.2 = f ∨ st.2.2 = 0 ∨ st.2.2 ∈ gs)) :
    let encIn := encPair (encPair encNFAData (encList encOptAtoms))
      (encPair (encList encTask) (encList encUnary))
    ComputableInPolyTime
      (fun p : (NFAData × List (Option (List (ℕ × ℕ)))) × List (ℕ × ℕ × ℕ) × List ℕ =>
        let res := p.2.1.foldl
          (fun (acc : Bool × List ℕ × List (ℕ × ℕ × ℕ)) (t : ℕ × ℕ × ℕ) =>
            if !acc.1 then acc
            else (p.1.2.getD t.1 none).elim (false, acc.2.1, acc.2.2) fun atoms =>
              let r := ma (p.1.1, (t.2.1, t.2.2), atoms, acc.2.1)
              (r.1, r.2.1, acc.2.2 ++ r.2.2))
          (true, p.2.2, [])
        (res.1, res.2.2))
      encIn (encPair encBool (encList encTask)) := by
  intro encIn
  let encPar := encPair encNFAData (encList encOptAtoms)
  let encAcc := encPair encBool (encPair (encList encUnary) (encList encTask))
  have hpar := ComputableInPolyTime.fst encPar (encPair (encList encTask) (encList encUnary))
  have htg := ComputableInPolyTime.snd encPar (encPair (encList encTask) (encList encUnary))
  have hts := (ComputableInPolyTime.fst (encList encTask) (encList encUnary)).comp' htg
  have hgs := (ComputableInPolyTime.snd (encList encTask) (encList encUnary)).comp' htg
  let stepFn : (NFAData × List (Option (List (ℕ × ℕ)))) →
      (Bool × List ℕ × List (ℕ × ℕ × ℕ)) → (ℕ × ℕ × ℕ) →
      (Bool × List ℕ × List (ℕ × ℕ × ℕ)) := fun par acc t =>
    if !acc.1 then acc
    else (par.2.getD t.1 none).elim (false, acc.2.1, acc.2.2) fun atoms =>
      let r := ma (par.1, (t.2.1, t.2.2), atoms, acc.2.1)
      (r.1, r.2.1, acc.2.2 ++ r.2.2)
  have hstep : ComputableInPolyTime
      (fun q : ((NFAData × List (Option (List (ℕ × ℕ)))) ×
          (Bool × List ℕ × List (ℕ × ℕ × ℕ))) × (ℕ × ℕ × ℕ) => stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encPar encAcc) encTask) encAcc := by
    let encS := encPair (encPair encPar encAcc) encTask
    have h1 := ComputableInPolyTime.fst (encPair encPar encAcc) encTask
    have ht := ComputableInPolyTime.snd (encPair encPar encAcc) encTask
    have hp := (ComputableInPolyTime.fst encPar encAcc).comp' h1
    have hacc := (ComputableInPolyTime.snd encPar encAcc).comp' h1
    have hA := (ComputableInPolyTime.fst encNFAData (encList encOptAtoms)).comp' hp
    have htbl := (ComputableInPolyTime.snd encNFAData (encList encOptAtoms)).comp' hp
    have hok := (ComputableInPolyTime.fst encBool _).comp' hacc
    have ha1 := (ComputableInPolyTime.snd encBool _).comp' hacc
    have hag := (ComputableInPolyTime.fst (encList encUnary) (encList encTask)).comp' ha1
    have hast := (ComputableInPolyTime.snd (encList encUnary) (encList encTask)).comp' ha1
    have ht1 := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp' ht
    have htof := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp' ht
    have hopt := ComputableInPolyTime.listGetDWithInput htbl ht1 none
    have helim : ComputableInPolyTime
        (fun q : ((NFAData × List (Option (List (ℕ × ℕ)))) ×
            (Bool × List ℕ × List (ℕ × ℕ × ℕ))) × (ℕ × ℕ × ℕ) =>
          (q.1.1.2.getD q.2.1 none).elim (false, q.1.2.2.1, q.1.2.2.2) fun atoms =>
            let r := ma (q.1.1.1, (q.2.2.1, q.2.2.2), atoms, q.1.2.2.1)
            (r.1, r.2.1, q.1.2.2.2 ++ r.2.2))
        encS encAcc := by
      refine ComputableInPolyTime.optionElimWithInput hopt
        ((ComputableInPolyTime.const false).prod (hag.prod hast)) ?_
      have hsq := ComputableInPolyTime.fst encS (encList encAtom)
      have hats := ComputableInPolyTime.snd encS (encList encAtom)
      have hr := hma.comp'
        ((hA.comp' hsq).prod ((htof.comp' hsq).prod (hats.prod (hag.comp' hsq))))
      have hr1 := (ComputableInPolyTime.fst encBool _).comp' hr
      have hr2 := (ComputableInPolyTime.snd encBool _).comp' hr
      have hr21 := (ComputableInPolyTime.fst (encList encUnary) (encList encTask)).comp' hr2
      have hr22 := (ComputableInPolyTime.snd (encList encUnary) (encList encTask)).comp' hr2
      exact hr1.prod (hr21.prod (ComputableInPolyTime.listAppend' (hast.comp' hsq) hr22))
    exact ComputableInPolyTime.ite (ComputableInPolyTime.bool_not.comp' hok) hacc helim
  let inv : ((NFAData × List (Option (List (ℕ × ℕ)))) × List (ℕ × ℕ × ℕ) × List ℕ) →
      List (ℕ × ℕ × ℕ) → (Bool × List ℕ × List (ℕ × ℕ × ℕ)) → Prop :=
    fun p consumed acc =>
      acc.2.1.length ≤ p.2.2.length ∧
      (∀ q ∈ acc.2.1, q ∈ p.2.2) ∧
      acc.2.2.length ≤ consumed.length * (encIn p).length ∧
      ∀ st ∈ acc.2.2,
        st.1 ≤ (encIn p).length ∧ st.2.1 ≤ (encIn p).length ∧ st.2.2 ≤ (encIn p).length
  have hsz : PolyBounded (fun p => (encIn p).length)
      (fun p => 40 * (encIn p).length ^ 3 + 40 * (encIn p).length ^ 2 + 40) :=
    (((PolyBounded.const 40).mul (PolyBounded.self.pow 3)).add
      ((PolyBounded.const 40).mul (PolyBounded.self.pow 2))).add (.const 40)
  have hfold := (ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encPar) (encA := encTask) (encB := encAcc)
    (encL := encList encTask) (step := stepFn)
    hpar hts ((ComputableInPolyTime.const true).prod (hgs.prod (ComputableInPolyTime.const [])))
    hstep inv
    (fun _ => ⟨le_rfl, fun _ h => h, by simp, fun _ h => by cases h⟩)
    (fun p consumed acc t hpref hinv => by
      rcases hinv with ⟨hglen, hgmem, hstlen, hstbd⟩
      have ht_mem : t ∈ p.2.1 := hpref.subset (by simp)
      have hto_le : t.2.1 ≤ (encIn p).length ∧ t.2.2 ≤ (encIn p).length := by
        have h1 := length_le_encPair_right encPar (encPair (encList encTask) (encList encUnary)) p
        have h2 := length_le_encPair_left (encList encTask) (encList encUnary) p.2
        have h3 := SizedListEncoding.length_elem_le (encA := encTask) (encL := encList encTask)
          p.2.1 t ht_mem
        have h4 := length_le_encPair_right encUnary (encPair encUnary encUnary) t
        have h5 := length_le_encPair_left encUnary encUnary t.2
        have h6 := length_le_encPair_right encUnary encUnary t.2
        simp only [encUnary_apply, List.length_replicate] at h5 h6
        dsimp only [encIn, encPar, encTask] at *; omega
      have hgs_le : ∀ q ∈ p.2.2, q ≤ (encIn p).length := by
        intro q hq
        have h1 := length_le_encPair_right encPar (encPair (encList encTask) (encList encUnary)) p
        have h2 := length_le_encPair_right (encList encTask) (encList encUnary) p.2
        have h3 := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
          p.2.2 q hq
        simp only [encUnary_apply, List.length_replicate] at h3
        dsimp only [encIn, encPar] at *; omega
      simp only [inv, stepFn, List.length_append, List.length_singleton]
      split_ifs
      · exact ⟨hglen, hgmem, by rw [Nat.add_mul, Nat.one_mul]; omega, hstbd⟩
      · cases hopt : p.1.2.getD t.1 none with
        | none =>
          simp only [Option.elim_none]
          exact ⟨hglen, hgmem, by rw [Nat.add_mul, Nat.one_mul]; omega, hstbd⟩
        | some atoms =>
          simp only [Option.elim_some]
          have hat_mem_tbl : some atoms ∈ p.1.2 := by
            by_cases hlt : t.1 < p.1.2.length
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
              Option.getD_some] at hopt
              rw [← hopt]; exact List.getElem_mem hlt
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
              Option.getD_none] at hopt
              cases hopt
          have hat_len : atoms.length ≤ (encIn p).length := by
            have h1 := length_le_encPair_left encPar
              (encPair (encList encTask) (encList encUnary)) p
            have h2 := length_le_encPair_right encNFAData (encList encOptAtoms) p.1
            have h3 := SizedListEncoding.length_elem_le (encA := encOptAtoms)
              (encL := encList encOptAtoms) p.1.2 (some atoms) hat_mem_tbl
            have h4 := SizedListEncoding.length_le (encA := encAtom) (encL := encList encAtom) atoms
            simp only [encOptAtoms, encOption_some, List.length_cons] at h3
            dsimp only [encIn, encPar, encOptAtoms] at *; omega
          have hat_el : ∀ a ∈ atoms, a.2 ≤ (encIn p).length := by
            intro a ha
            have h1 := length_le_encPair_left encPar
              (encPair (encList encTask) (encList encUnary)) p
            have h2 := length_le_encPair_right encNFAData (encList encOptAtoms) p.1
            have h3 := SizedListEncoding.length_elem_le (encA := encOptAtoms)
              (encL := encList encOptAtoms) p.1.2 (some atoms) hat_mem_tbl
            have h4 := SizedListEncoding.length_elem_le (encA := encAtom) (encL := encList encAtom)
              atoms a ha
            have h5 := length_le_encPair_right encUnary encUnary a
            simp only [encOptAtoms, encOption_some, List.length_cons] at h3
            simp only [encUnary_apply, List.length_replicate] at h5
            dsimp only [encIn, encPar, encOptAtoms, encAtom] at *; omega
          obtain ⟨hb1, hb2, hb3, hb4⟩ := hma_bd p.1.1 t.2.1 t.2.2 atoms acc.2.1
          refine ⟨hb1.trans hglen, fun q hq => hgmem q (hb2 q hq),
            by simp only [List.length_append]; rw [Nat.add_mul, Nat.one_mul]; omega,
            fun st hst => ?_⟩
          rcases List.mem_append.mp hst with h1 | h2
          · exact hstbd st h1
          · obtain ⟨⟨a, ha, hst1⟩, hst2, hst3⟩ := hb4 st h2
            refine ⟨hst1 ▸ hat_el a ha, ?_, ?_⟩
            · rcases hst2 with h | h | h | hq
              · rw [h]; exact hto_le.1
              · rw [h]; exact hto_le.2
              · rw [h]; exact Nat.zero_le _
              · exact hgs_le _ (hgmem _ hq)
            · rcases hst3 with h | h | h | hq
              · rw [h]; exact hto_le.1
              · rw [h]; exact hto_le.2
              · rw [h]; exact Nat.zero_le _
              · exact hgs_le _ (hgmem _ hq))
    hsz fun p consumed acc hpref hinv => by
      rcases hinv with ⟨hglen, hgmem, hstlen, hstbd⟩
      set L := (encIn p).length
      have hgs_len : p.2.2.length ≤ L := by
        have h1 := length_le_encPair_right encPar (encPair (encList encTask) (encList encUnary)) p
        have h2 := length_le_encPair_right (encList encTask) (encList encUnary) p.2
        have h3 := SizedListEncoding.length_le (encA := encUnary) (encL := encList encUnary) p.2.2
        change _ ≤ L at h1
        omega
      have hgs_el : ∀ q ∈ p.2.2, q ≤ L := by
        intro q hq
        have h1 := length_le_encPair_right encPar (encPair (encList encTask) (encList encUnary)) p
        have h2 := length_le_encPair_right (encList encTask) (encList encUnary) p.2
        have h3 := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
          p.2.2 q hq
        simp only [encUnary_apply, List.length_replicate] at h3
        change _ ≤ L at h1
        omega
      have hc_le : consumed.length ≤ L := by
        have h0 := hpref.length_le
        have h1 := length_le_encPair_right encPar (encPair (encList encTask) (encList encUnary)) p
        have h2 := length_le_encPair_left (encList encTask) (encList encUnary) p.2
        have h3 := SizedListEncoding.length_le (encA := encTask) (encL := encList encTask) p.2.1
        change _ ≤ L at h1
        omega
      have hb_gs : (encList encUnary acc.2.1).length ≤ L * (2 * L + 1) :=
        (length_encList_le encUnary acc.2.1 (b := L) fun q hq => by
          simp only [encUnary_apply, List.length_replicate]; exact hgs_el q (hgmem q hq)).trans
            (Nat.mul_le_mul_right _ (by omega))
      have hst_len2 : acc.2.2.length ≤ L ^ 2 :=
        hstlen.trans (by rw [sq]; exact Nat.mul_le_mul_right L hc_le)
      have hb_st : (encList encTask acc.2.2).length ≤ L ^ 2 * (2 * (6 * L + 4) + 1) :=
        (length_encList_le encTask acc.2.2 (b := 6 * L + 4) fun st hst => by
          obtain ⟨h1, h2, h3⟩ := hstbd st hst
          simp only [encTask, length_encPair, encUnary_apply, List.length_replicate]; omega).trans
            (Nat.mul_le_mul_right _ hst_len2)
      simp only [encAcc, length_encPair, encBool_apply, List.length_singleton]
      nlinarith).1
  have hr1 := (ComputableInPolyTime.fst encBool _).comp' hfold
  have hr2 := (ComputableInPolyTime.snd (encList encUnary) (encList encTask)).comp'
    ((ComputableInPolyTime.snd encBool _).comp' hfold)
  exact hr1.prod hr2

private theorem matchAtoms_bounds (A : NFAData) (o f : ℕ) (atoms : List (ℕ × ℕ)) (gs : List ℕ) :
    (matchAtoms A o f atoms gs).2.1.length ≤ gs.length ∧
    (∀ q ∈ (matchAtoms A o f atoms gs).2.1, q ∈ gs) ∧
    (matchAtoms A o f atoms gs).2.2.length ≤ atoms.length ∧
    ∀ st ∈ (matchAtoms A o f atoms gs).2.2,
      (∃ a ∈ atoms, st.1 = a.2) ∧
      (st.2.1 = o ∨ st.2.1 = f ∨ st.2.1 = 0 ∨ st.2.1 ∈ gs) ∧
      (st.2.2 = o ∨ st.2.2 = f ∨ st.2.2 = 0 ∨ st.2.2 ∈ gs) := by
  simp only [matchAtoms_eq]
  split_ifs with h0
  · exact ⟨le_rfl, fun _ h => h, Nat.zero_le _, fun _ h => by cases h⟩
  · suffices ∀ m ≤ atoms.length,
        let res := (List.range m).foldl (matchAtomStep A atoms f) (true, o, gs, [])
        (res.2.1 = o ∨ res.2.1 = f ∨ res.2.1 = 0 ∨ res.2.1 ∈ gs) ∧
        res.2.2.1.length ≤ gs.length ∧
        (∀ q ∈ res.2.2.1, q ∈ gs) ∧
        res.2.2.2.length ≤ m ∧
        ∀ st ∈ res.2.2.2,
          (∃ a ∈ atoms, st.1 = a.2) ∧
          (st.2.1 = o ∨ st.2.1 = f ∨ st.2.1 = 0 ∨ st.2.1 ∈ gs) ∧
          (st.2.2 = o ∨ st.2.2 = f ∨ st.2.2 = 0 ∨ st.2.2 ∈ gs) by
      obtain ⟨_, h1, h2, h3, h4⟩ := this atoms.length le_rfl
      exact ⟨h1, h2, h3, h4⟩
    intro m
    induction m with
    | zero => intro _; exact ⟨Or.inl rfl, le_rfl, fun _ h => h, le_rfl, fun _ h => by cases h⟩
    | succ m ihm =>
      intro hm
      obtain ⟨hcur, hlen, hmem, hstlen, hst⟩ := ihm (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set res := (List.range m).foldl (matchAtomStep A atoms f) (true, o, gs, [])
      have hhd : res.2.2.1.headD 0 = 0 ∨ res.2.2.1.headD 0 ∈ gs := by
        cases h : res.2.2.1 with
        | nil => exact Or.inl rfl
        | cons q _ => exact Or.inr (hmem q (by simp [h]))
      have htl_len : res.2.2.1.tail.length ≤ gs.length := by
        simp only [List.length_tail]; omega
      have htl_mem : ∀ q ∈ res.2.2.1.tail, q ∈ gs := fun q hq => hmem q (List.mem_of_mem_tail hq)
      have hat_mem : atoms.getD m (0, 0) ∈ atoms := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact List.getElem_mem (by omega)
      simp only [matchAtomStep_eq]
      split_ifs <;> dsimp only
      · exact ⟨Or.inr (Or.inl rfl), hlen, hmem, by omega, hst⟩
      · refine ⟨Or.inr (Or.inl rfl), hlen, hmem, by simp; omega, fun st h => ?_⟩
        rcases List.mem_append.mp h with h1 | h2
        · exact hst st h1
        · rw [List.mem_singleton] at h2; subst h2
          exact ⟨⟨_, hat_mem, rfl⟩, hcur, Or.inr (Or.inl rfl)⟩
      · exact ⟨by
            rcases hhd with h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h)),
          htl_len, htl_mem, by omega, hst⟩
      · refine ⟨by
            rcases hhd with h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h)),
          htl_len, htl_mem, by simp; omega, fun st h => ?_⟩
        rcases List.mem_append.mp h with h1 | h2
        · exact hst st h1
        · rw [List.mem_singleton] at h2; subst h2
          exact ⟨⟨_, hat_mem, rfl⟩, hcur, by
            rcases hhd with h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))⟩

/-- `matchAllTasks` is computable in polynomial time. -/
theorem computableInPolyTime_matchAllTasks :
    ComputableInPolyTime
      (fun p : (NFAData × List (Option (List (ℕ × ℕ)))) × List (ℕ × ℕ × ℕ) × List ℕ =>
        matchAllTasks p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encNFAData (encList encOptAtoms))
        (encPair (encList encTask) (encList encUnary)))
      (encPair encBool (encList encTask)) := by
  convert computableInPolyTime_matchAllTasks_of _ computableInPolyTime_matchAtoms
    matchAtoms_bounds using 1
  funext p; simp only [matchAllTasks_eq]

/-- `filterStarTasks` is computable in polynomial time. -/
theorem computableInPolyTime_filterStarTasks :
    ComputableInPolyTime
      (fun p : (List RPNNode × List (ℕ × ℕ × ℕ)) × ℕ => filterStarTasks p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encRPNNode) (encList encTask)) encNat) (encList encTask) := by
  let encIn := encPair (encPair (encList encRPNNode) (encList encTask)) encNat
  have h1 := ComputableInPolyTime.fst (encPair (encList encRPNNode) (encList encTask)) encNat
  have htok := ComputableInPolyTime.snd (encPair (encList encRPNNode) (encList encTask)) encNat
  have hnds := (ComputableInPolyTime.fst (encList encRPNNode) (encList encTask)).comp' h1
  have hpnd := (ComputableInPolyTime.snd (encList encRPNNode) (encList encTask)).comp' h1
  have hfilt : ComputableInPolyTime
      (fun p : (List RPNNode × List (ℕ × ℕ × ℕ)) × ℕ =>
        p.1.2.filter fun st => (p.1.1.getD st.1 (0, (0, 0))).1 == p.2)
      encIn (encList encTask) := by
    refine ComputableInPolyTime.filterWithInput hpnd ?_
    have hp := ComputableInPolyTime.fst encIn encTask
    have hst := ComputableInPolyTime.snd encIn encTask
    have hst1 := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp' hst
    have hnd := ComputableInPolyTime.listGetDWithInput (hnds.comp' hp) hst1 (0, (0, 0))
    exact ComputableInPolyTime.beq
      ((ComputableInPolyTime.fst encNat (encPair encUnary encUnary)).comp' hnd)
      (htok.comp' hp)
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  have hp := ComputableInPolyTime.fst encIn encTask
  have hst := ComputableInPolyTime.snd encIn encTask
  have hst1 := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp' hst
  have hst2 := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp' hst
  have hnd := ComputableInPolyTime.listGetDWithInput (hnds.comp' hp) hst1 (0, (0, 0))
  have hbody := (ComputableInPolyTime.fst encUnary encUnary).comp'
    ((ComputableInPolyTime.snd encNat (encPair encUnary encUnary)).comp' hnd)
  exact hbody.prod hst2


end VerifierPolyTime

end Papers.arxiv_2608_18007

end
