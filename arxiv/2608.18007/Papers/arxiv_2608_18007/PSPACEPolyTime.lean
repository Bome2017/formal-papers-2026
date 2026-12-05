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

public import Papers.arxiv_2608_18007.PSPACEPolyTimeMatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic

/-!
# Polynomial-Time Complexity of the Full PSPACE Alternating Game Verifier

This module completes the polynomial-time proof (`computableInPolyTime_pspaceVerifier`)
for the Savitch-halved alternating game verifier `pspaceVerifier` defined in
`PSPACEPolyTimeMatch.lean`.

## Main results

* `Papers.arxiv_2608_18007.computableInPolyTime_pspaceVerifier`: `pspaceVerifier` runs in
  deterministic polynomial time under `encPair encPureRegInstance encBits`.
-/

public section

namespace Papers.arxiv_2608_18007

open Turing.MultiTapeTM
open Cslib.BitString

section VerifierPolyTimeMain

private theorem computableInPolyTime_splitTasks :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ × ℕ) × List ℕ) × Bool => splitTasks p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encTask) (encList encUnary)) encBool) (encList encTask) := by
  let encIn := encPair (encPair (encList encTask) (encList encUnary)) encBool
  have h1 := ComputableInPolyTime.fst (encPair (encList encTask) (encList encUnary)) encBool
  have hdir := ComputableInPolyTime.snd (encPair (encList encTask) (encList encUnary)) encBool
  have hts := (ComputableInPolyTime.fst (encList encTask) (encList encUnary)).comp' h1
  have hzs := (ComputableInPolyTime.snd (encList encTask) (encList encUnary)).comp' h1
  have hrng := ComputableInPolyTime.range.comp'
    ((ComputableInPolyTime.length_list encTask).comp' hts)
  refine ComputableInPolyTime.mapWithInput hrng ?_
  have hp := ComputableInPolyTime.fst encIn encUnary
  have hi := ComputableInPolyTime.snd encIn encUnary
  have ht := ComputableInPolyTime.listGetDWithInput (hts.comp' hp) hi (0, (0, 0))
  have ht1 := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp' ht
  have ht2 := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp' ht
  have ht21 := (ComputableInPolyTime.fst encUnary encUnary).comp' ht2
  have ht22 := (ComputableInPolyTime.snd encUnary encUnary).comp' ht2
  have hz := ComputableInPolyTime.listGetDWithInput (hzs.comp' hp) hi 0
  exact ComputableInPolyTime.ite (hdir.comp' hp)
    (ht1.prod (hz.prod ht22))
    (ht1.prod (ht21.prod hz))

private theorem computableInPolyTime_gameState_proj {α : Type} {encIn : α ↪ List Bool}
    {f : α → GameState} (hf : ComputableInPolyTime f encIn encGameState) :
    ComputableInPolyTime (fun x => (f x).1) encIn encBool ∧
    ComputableInPolyTime (fun x => (f x).2.2.1) encIn (encList encTask) ∧
    ComputableInPolyTime (fun x => (f x).2.2.2) encIn encBits := by
  have hdone := (ComputableInPolyTime.fst encBool _).comp' hf
  have hst1 := (ComputableInPolyTime.snd encBool _).comp' hf
  have hst2 := (ComputableInPolyTime.snd encBool _).comp' hst1
  have hts := (ComputableInPolyTime.fst (encList encTask) encBits).comp' hst2
  have hrem := (ComputableInPolyTime.snd (encList encTask) encBits).comp' hst2
  exact ⟨hdone, hts, hrem⟩

private theorem computableInPolyTime_savitchStep :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × GameState => savitchStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encGameState) encGameState := by
  let encSn := encPair encUnary encUnary
  let encIn := encPair encSn encGameState
  have hsn := ComputableInPolyTime.fst encSn encGameState
  have hst := ComputableInPolyTime.snd encSn encGameState
  have hS := (ComputableInPolyTime.fst encUnary encUnary).comp' hsn
  have hn := (ComputableInPolyTime.snd encUnary encUnary).comp' hsn
  obtain ⟨hdone, hts, hrem⟩ := computableInPolyTime_gameState_proj hst
  have hSn := ComputableInPolyTime.unary_mul' hS hn
  have h2Sn := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hSn
  have hex := computableInPolyTime_extractEx.comp' (hSn.prod hrem)
  have hzs := computableInPolyTime_decodeStates.comp' (hsn.prod hex)
  have hok_z : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × GameState =>
        (decodeStates p.1.1 p.1.2 (extractEx (p.1.1 * p.1.2) p.2.2.2.2)).all
          fun z => decide (z < p.1.2))
      encIn encBool := by
    refine ComputableInPolyTime.allWithInput hzs ?_
    exact ComputableInPolyTime.unary_lt' (ComputableInPolyTime.snd encIn encUnary)
      (hn.comp' (ComputableInPolyTime.fst encIn encUnary))
  have hr1 := ComputableInPolyTime.bitsDropWithInput hrem h2Sn
  have hdir := ComputableInPolyTime.bitsGetDWithInput hr1 (ComputableInPolyTime.const 1) false
  have hr2 := ComputableInPolyTime.bitsDropWithInput hr1 (ComputableInPolyTime.const 2)
  have hnext := computableInPolyTime_splitTasks.comp' ((hts.prod hzs).prod hdir)
  simp only [savitchStep_eq]
  exact ComputableInPolyTime.ite hdone hst <|
    ComputableInPolyTime.ite hok_z
      ((ComputableInPolyTime.const false).prod
        ((ComputableInPolyTime.const true).prod (hnext.prod hr2)))
      ((ComputableInPolyTime.const true).prod
        ((ComputableInPolyTime.const false).prod ((ComputableInPolyTime.const []).prod hr1)))

private theorem computableInPolyTime_levelSavitchPhase :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × GameState => levelSavitchPhase p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encGameState) encGameState := by
  let encSn := encPair encUnary encUnary
  let encIn := encPair encSn encGameState
  have hsn := ComputableInPolyTime.fst encSn encGameState
  have hst := ComputableInPolyTime.snd encSn encGameState
  have hS := (ComputableInPolyTime.fst encUnary encUnary).comp' hsn
  have hn := (ComputableInPolyTime.snd encUnary encUnary).comp' hsn
  have hdone := (ComputableInPolyTime.fst encBool _).comp' hst
  have hD := ComputableInPolyTime.unary_mul' hS hn
  let inv : ((ℕ × ℕ) × GameState) → ℕ → GameState → Prop := fun p _ s =>
    s.2.2.1.length ≤ p.2.2.2.1.length ∧
    (∀ t ∈ s.2.2.1,
      t.1 ≤ (encIn p).length ∧ t.2.1 ≤ (encIn p).length ∧ t.2.2 ≤ (encIn p).length) ∧
    s.2.2.2.length ≤ p.2.2.2.2.length
  have hsz : PolyBounded (fun p : (ℕ × ℕ) × GameState => (encIn p).length)
      (fun p => 40 * (encIn p).length ^ 2 + 40 * (encIn p).length + 40) :=
    (((PolyBounded.const 40).mul (PolyBounded.self.pow 2)).add
      ((PolyBounded.const 40).mul PolyBounded.self)).add (.const 40)
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encIn) (encPar := encSn) (encState := encGameState)
    (step := fun sn s => savitchStep sn.1 sn.2 s)
    hsn hD hst computableInPolyTime_savitchStep
    inv
    (fun p => by
      refine ⟨le_rfl, fun t ht => ?_, le_rfl⟩
      have h1 : (encPair encBool (encPair encBool (encPair (encList encTask) encBits))
          p.2).length ≤ (encIn p).length := length_le_encPair_right encSn encGameState p
      have h2 := length_le_encPair_right encBool
        (encPair encBool (encPair (encList encTask) encBits)) p.2
      have h3 := length_le_encPair_right encBool (encPair (encList encTask) encBits) p.2.2
      have h4 := length_le_encPair_left (encList encTask) encBits p.2.2.2
      have h5 : (encPair encUnary (encPair encUnary encUnary) t).length ≤
          ((encList encTask) p.2.2.2.1).length :=
        SizedListEncoding.length_elem_le (encA := encTask) (encL := encList encTask)
          p.2.2.2.1 t ht
      have h6 := length_le_encPair_left encUnary (encPair encUnary encUnary) t
      have h7 := length_le_encPair_right encUnary (encPair encUnary encUnary) t
      have h8 := length_le_encPair_left encUnary encUnary t.2
      have h9 := length_le_encPair_right encUnary encUnary t.2
      simp only [encUnary_apply, List.length_replicate] at h6 h8 h9
      omega)
    (fun p _ s _ hinv => by
      rcases hinv with ⟨hlen, hbd, hrem⟩
      have hn_le : p.1.2 ≤ (encIn p).length := by
        have h1 := length_le_encPair_left encSn encGameState p
        have h2 := length_le_encPair_right encUnary encUnary p.1
        simp only [encUnary_apply, List.length_replicate] at h2; dsimp only [encIn, encSn] at *
        omega
      simp only [savitchStep_eq]
      split_ifs with h1 h2
      · exact ⟨hlen, hbd, hrem⟩
      · refine ⟨by simp [splitTasks_eq_map, hlen], fun t ht => ?_,
          by simp only [List.length_drop]; omega⟩
        simp only [splitTasks_eq_map, List.mem_map, List.mem_range] at ht
        rcases ht with ⟨i, hi, rfl⟩
        have hti := hbd _ (List.getElem_mem hi)
        have hget : s.2.2.1.getD i (0, (0, 0)) = s.2.2.1[i]'hi := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        have hz_le : (decodeStates p.1.1 p.1.2 (extractEx (p.1.1 * p.1.2) s.2.2.2)).getD i 0 ≤
            p.1.2 := by
          simp only [decodeStates_eq_map]
          by_cases hiz : i < (List.map (boundedBinaryValue p.1.2)
              (listRows p.1.1 p.1.2 (extractEx (p.1.1 * p.1.2) s.2.2.2))).length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiz, Option.getD_some,
              List.getElem_map]
            exact boundedBinaryValue_le p.1.2 _
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
            exact Nat.zero_le _
        rw [hget]
        split_ifs
        · exact ⟨hti.1, hz_le.trans hn_le, hti.2.2⟩
        · exact ⟨hti.1, hti.2.1, hz_le.trans hn_le⟩
      · exact ⟨by simp, (fun _ h => by cases h), by simp only [List.length_drop]; omega⟩)
    hsz fun p _ s _ hinv => by
      rcases hinv with ⟨hlen, hbd, hrem⟩
      set L := (encIn p).length
      have hts_le : p.2.2.2.1.length ≤ L := by
        have h1 : (encPair encBool (encPair encBool (encPair (encList encTask) encBits))
            p.2).length ≤ L := length_le_encPair_right encSn encGameState p
        have h2 := length_le_encPair_right encBool
          (encPair encBool (encPair (encList encTask) encBits)) p.2
        have h3 := length_le_encPair_right encBool (encPair (encList encTask) encBits) p.2.2
        have h4 := length_le_encPair_left (encList encTask) encBits p.2.2.2
        have h5 := SizedListEncoding.length_le (encA := encTask) (encL := encList encTask) p.2.2.2.1
        omega
      have hrem_le : p.2.2.2.2.length ≤ L := by
        have h1 : (encPair encBool (encPair encBool (encPair (encList encTask) encBits))
            p.2).length ≤ L := length_le_encPair_right encSn encGameState p
        have h2 := length_le_encPair_right encBool
          (encPair encBool (encPair (encList encTask) encBits)) p.2
        have h3 := length_le_encPair_right encBool (encPair (encList encTask) encBits) p.2.2
        have h4 := length_le_encPair_right (encList encTask) encBits p.2.2.2
        simp only [encBits_apply] at h4
        omega
      have hb_ts : (encList encTask s.2.2.1).length ≤ L * (2 * (6 * L + 4) + 1) :=
        (length_encList_le encTask s.2.2.1 (b := 6 * L + 4) fun t ht => by
          obtain ⟨h1, h2, h3⟩ := hbd t ht
          simp only [length_encPair, encUnary_apply, List.length_replicate]; omega).trans
            (Nat.mul_le_mul_right _ (by omega))
      simp only [length_encPair, encBool_apply, List.length_singleton, encBits_apply]
      nlinarith).1
  simp only [levelSavitchPhase_eq]
  exact ComputableInPolyTime.ite hdone hst hiter

private theorem computableInPolyTime_levelZeroPhase_of
    (er : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) → Bool)
    (her : ComputableInPolyTime er (encPair encEpsPar (encPair encUnary encUnary)) encBool) :
    ComputableInPolyTime
      (fun p : NFAData × GameState =>
        if p.2.1 then p.2
        else if p.2.2.2.2.getD 0 false then
          (true, p.2.2.2.1.all (fun t => er ((p.1.1, p.1.2.2.1), (t.2.1, t.2.2))), [],
           p.2.2.2.2.drop 2)
        else (false, true, p.2.2.2.1, p.2.2.2.2.drop 2))
      (encPair encNFAData encGameState) encGameState := by
  let encIn := encPair encNFAData encGameState
  have hA := ComputableInPolyTime.fst encNFAData encGameState
  have hst := ComputableInPolyTime.snd encNFAData encGameState
  obtain ⟨hdone, hts, hrem⟩ := computableInPolyTime_gameState_proj hst
  have hbit := ComputableInPolyTime.bitsGetDWithInput hrem (ComputableInPolyTime.const 0) false
  have hdrop := ComputableInPolyTime.bitsDropWithInput hrem (ComputableInPolyTime.const 2)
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
  have hall : ComputableInPolyTime
      (fun p : NFAData × GameState =>
        p.2.2.2.1.all fun t => er ((p.1.1, p.1.2.2.1), (t.2.1, t.2.2)))
      encIn encBool := by
    refine ComputableInPolyTime.allWithInput hts ?_
    have hp := ComputableInPolyTime.fst encIn encTask
    have ht := ComputableInPolyTime.snd encIn encTask
    have htof := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp' ht
    exact her.comp' (((hA_n.comp' hp).prod (hA_eps.comp' hp)).prod htof)
  exact ComputableInPolyTime.ite hdone hst <|
    ComputableInPolyTime.ite hbit
      ((ComputableInPolyTime.const true).prod
        (hall.prod ((ComputableInPolyTime.const []).prod hdrop)))
      ((ComputableInPolyTime.const false).prod
        ((ComputableInPolyTime.const true).prod (hts.prod hdrop)))

private theorem computableInPolyTime_levelZeroPhase :
    ComputableInPolyTime (fun p : NFAData × GameState => levelZeroPhase p.1 p.2)
      (encPair encNFAData encGameState) encGameState :=
  computableInPolyTime_levelZeroPhase_of _ computableInPolyTime_epsReach

private theorem computableInPolyTime_levelMatchPhase_of
    (bn : PureSRegex Bool ℕ → List RPNNode)
    (hbn : ComputableInPolyTime bn encPureSRegex (encList encRPNNode))
    (pt : PureSRegex Bool ℕ × List Bool → List (Option (List (ℕ × ℕ))))
    (hpt : ComputableInPolyTime pt (encPair encPureSRegex encBits) (encList encOptAtoms))
    (ac : List RPNNode × List Bool → Bool)
    (hac : ComputableInPolyTime ac (encPair (encList encRPNNode) encBits) encBool)
    (mat : (NFAData × List (Option (List (ℕ × ℕ)))) × List (ℕ × ℕ × ℕ) × List ℕ →
      Bool × List (ℕ × ℕ × ℕ))
    (hmat : ComputableInPolyTime mat
      (encPair (encPair encNFAData (encList encOptAtoms))
        (encPair (encList encTask) (encList encUnary)))
      (encPair encBool (encList encTask)))
    (fst : (List RPNNode × List (ℕ × ℕ × ℕ)) × ℕ → List (ℕ × ℕ × ℕ))
    (hfst : ComputableInPolyTime fst
      (encPair (encPair (encList encRPNNode) (encList encTask)) encNat) (encList encTask)) :
    ComputableInPolyTime
      (fun p : (NFAData × PureSRegex Bool ℕ) × GameState =>
        if p.2.1 then p.2
        else
          let nodes := bn p.1.2
          let S := nodes.length
          let n := p.1.1.1
          let altBits := extractEx S p.2.2.2.2
          let rem1 := p.2.2.2.2.drop (2 * S)
          let guesses := decodeStates S n (extractEx (S * n) rem1)
          let rem2 := rem1.drop (2 * (S * n))
          let mRes := mat ((p.1.1, pt (p.1.2, altBits)), (p.2.2.2.1, guesses))
          if ac (nodes, altBits) && (guesses.all fun q => decide (q < n)) && mRes.1 then
            let uIdx := boundedBinaryValue S (extractAll S rem2)
            let rem3 := rem2.drop (2 * S)
            if decide (uIdx < mRes.2.length) then
              let tok := (nodes.getD (mRes.2.getD uIdx (0, (0, 0))).1 (0, (0, 0))).1
              (false, true, fst ((nodes, mRes.2), tok), rem3)
            else (true, true, [], rem3)
          else (true, false, [], rem2))
      (encPair encLevelPar encGameState) encGameState := by
  let encIn := encPair encLevelPar encGameState
  have hpar := ComputableInPolyTime.fst encLevelPar encGameState
  have hst := ComputableInPolyTime.snd encLevelPar encGameState
  have hA := (ComputableInPolyTime.fst encNFAData encPureSRegex).comp' hpar
  have hs := (ComputableInPolyTime.snd encNFAData encPureSRegex).comp' hpar
  obtain ⟨hdone, hts, hrem⟩ := computableInPolyTime_gameState_proj hst
  have hnodes := hbn.comp' hs
  have hS := (ComputableInPolyTime.length_list encRPNNode).comp' hnodes
  have hn := (ComputableInPolyTime.fst encUnary
    (encPair encNFAEdge (encPair (encList encNFAEdge)
      (encPair (encList encNFAEdge) (encList encNFAEdge))))).comp' hA
  have h2S := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hS
  have hSn := ComputableInPolyTime.unary_mul' hS hn
  have h2Sn := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hSn
  have haltBits := computableInPolyTime_extractEx.comp' (hS.prod hrem)
  have hrem1 := ComputableInPolyTime.bitsDropWithInput hrem h2S
  have hguesses := computableInPolyTime_decodeStates.comp'
    ((hS.prod hn).prod (computableInPolyTime_extractEx.comp' (hSn.prod hrem1)))
  have hrem2 := ComputableInPolyTime.bitsDropWithInput hrem1 h2Sn
  have htbl := hpt.comp' (hs.prod haltBits)
  have hmRes := hmat.comp' ((hA.prod htbl).prod (hts.prod hguesses))
  have hm1 := (ComputableInPolyTime.fst encBool (encList encTask)).comp' hmRes
  have hm2 := (ComputableInPolyTime.snd encBool (encList encTask)).comp' hmRes
  have hg_ok : ComputableInPolyTime
      (fun p : (NFAData × PureSRegex Bool ℕ) × GameState =>
        (decodeStates (bn p.1.2).length p.1.1.1
          (extractEx ((bn p.1.2).length * p.1.1.1)
            (p.2.2.2.2.drop (2 * (bn p.1.2).length)))).all fun q => decide (q < p.1.1.1))
      encIn encBool := by
    refine ComputableInPolyTime.allWithInput hguesses ?_
    exact ComputableInPolyTime.unary_lt' (ComputableInPolyTime.snd encIn encUnary)
      (hn.comp' (ComputableInPolyTime.fst encIn encUnary))
  have hcond := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (hac.comp' (hnodes.prod haltBits)) hg_ok) hm1
  have huIdx := ComputableInPolyTime.bitsBoundedBinaryValueWithInput hS
    (computableInPolyTime_extractAll.comp' (hS.prod hrem2))
  have hrem3 := ComputableInPolyTime.bitsDropWithInput hrem2 h2S
  have huLt := ComputableInPolyTime.unary_lt' huIdx
    ((ComputableInPolyTime.length_list encTask).comp' hm2)
  have hsel := ComputableInPolyTime.listGetDWithInput hm2 huIdx (0, (0, 0))
  have hsel1 := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp' hsel
  have htok := (ComputableInPolyTime.fst encNat (encPair encUnary encUnary)).comp'
    (ComputableInPolyTime.listGetDWithInput hnodes hsel1 (0, (0, 0)))
  have hstarTasks := hfst.comp' ((hnodes.prod hm2).prod htok)
  exact ComputableInPolyTime.ite hdone hst <|
    ComputableInPolyTime.ite hcond
      (ComputableInPolyTime.ite huLt
        ((ComputableInPolyTime.const false).prod
          ((ComputableInPolyTime.const true).prod (hstarTasks.prod hrem3)))
        ((ComputableInPolyTime.const true).prod
          ((ComputableInPolyTime.const true).prod ((ComputableInPolyTime.const []).prod hrem3))))
      ((ComputableInPolyTime.const true).prod
        ((ComputableInPolyTime.const false).prod ((ComputableInPolyTime.const []).prod hrem2)))

private theorem computableInPolyTime_levelMatchPhase :
    ComputableInPolyTime (fun p : (NFAData × PureSRegex Bool ℕ) × GameState =>
        levelMatchPhase p.1 p.2)
      (encPair encLevelPar encGameState) encGameState :=
  computableInPolyTime_levelMatchPhase_of
    (fun s => buildRPNNodes (pureToRPN s))
    (computableInPolyTime_buildRPNNodes.comp' computableInPolyTime_pureToRPN)
    (fun p => pevalTable (buildRPNNodes (pureToRPN p.1)) p.2)
    computableInPolyTime_pevalTable_pure
    (fun p => altConsistent p.1 p.2) computableInPolyTime_altConsistent
    (fun p => matchAllTasks p.1.1 p.1.2 p.2.1 p.2.2) computableInPolyTime_matchAllTasks
    (fun p => filterStarTasks p.1.1 p.1.2 p.2) computableInPolyTime_filterStarTasks

private theorem computableInPolyTime_levelStep :
    ComputableInPolyTime (fun p : (NFAData × PureSRegex Bool ℕ) × GameState =>
        levelStep p.1 p.2)
      (encPair encLevelPar encGameState) encGameState := by
  have hpar := ComputableInPolyTime.fst encLevelPar encGameState
  have hA := (ComputableInPolyTime.fst encNFAData encPureSRegex).comp' hpar
  have hs := (ComputableInPolyTime.snd encNFAData encPureSRegex).comp' hpar
  have hS := (ComputableInPolyTime.length_list encRPNNode).comp'
    (computableInPolyTime_buildRPNNodes.comp' (computableInPolyTime_pureToRPN.comp' hs))
  have hn := (ComputableInPolyTime.fst encUnary
    (encPair encNFAEdge (encPair (encList encNFAEdge)
      (encPair (encList encNFAEdge) (encList encNFAEdge))))).comp' hA
  have h1 := computableInPolyTime_levelMatchPhase
  have h2 := computableInPolyTime_levelSavitchPhase.comp' ((hS.prod hn).prod h1)
  exact computableInPolyTime_levelZeroPhase.comp' (hA.prod h2)

/-- `pspaceVerifier` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_pspaceVerifier :
    ComputableInPolyTime pspaceVerifier (encPair encPureRegInstance encBits) encBool := by
  let encIn := encPair encPureRegInstance encBits
  have hinst := ComputableInPolyTime.fst encPureRegInstance encBits
  have hmoves := ComputableInPolyTime.snd encPureRegInstance encBits
  have hs := (ComputableInPolyTime.fst encPureSRegex encRegularExpression).comp' hinst
  have hα := (ComputableInPolyTime.snd encPureSRegex encRegularExpression).comp' hinst
  have hA := computableInPolyTime_thompsonNFA.comp' (computableInPolyTime_regexToRPN.comp' hα)
  have hnodes := computableInPolyTime_buildRPNNodes.comp' (computableInPolyTime_pureToRPN.comp' hs)
  have hS := (ComputableInPolyTime.length_list encRPNNode).comp' hnodes
  have hA1 := (ComputableInPolyTime.snd encUnary
    (encPair encNFAEdge (encPair (encList encNFAEdge)
      (encPair (encList encNFAEdge) (encList encNFAEdge))))).comp' hA
  have hof := (ComputableInPolyTime.fst encNFAEdge
    (encPair (encList encNFAEdge)
      (encPair (encList encNFAEdge) (encList encNFAEdge)))).comp' hA1
  have hinit : ComputableInPolyTime
      (fun x : (PureSRegex Bool ℕ × RegularExpression Bool) × List Bool =>
        let A := thompsonNFA (regexToRPN x.1.2)
        let S := (buildRPNNodes (pureToRPN x.1.1)).length
        (false, true, [(S - 1, A.2.1.1, A.2.1.2)], x.2))
      encIn encGameState :=
    (ComputableInPolyTime.const false).prod <|
      (ComputableInPolyTime.const true).prod <|
        (ComputableInPolyTime.cons'
          ((ComputableInPolyTime.unary_sub' hS (ComputableInPolyTime.const 1)).prod hof)
          (ComputableInPolyTime.const [])).prod hmoves
  let inv : ((PureSRegex Bool ℕ × RegularExpression Bool) × List Bool) → ℕ → GameState → Prop :=
    fun x _ st =>
      let A := thompsonNFA (regexToRPN x.1.2)
      TaskWF A x.1.1 st.2.2.1 ∧
      taskPotential x.1.1 st.2.2.1 ≤ x.1.1.size ∧
      st.2.2.2.length ≤ x.2.length
  have hsz : PolyBounded (fun x : (PureSRegex Bool ℕ × RegularExpression Bool) × List Bool =>
      (encIn x).length)
      (fun x => 80 * (encIn x).length ^ 2 + 80 * (encIn x).length + 80) :=
    (((PolyBounded.const 80).mul (PolyBounded.self.pow 2)).add
      ((PolyBounded.const 80).mul PolyBounded.self)).add (.const 80)
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encIn) (encPar := encLevelPar) (encState := encGameState)
    (step := levelStep)
    (hA.prod hs) hS hinit computableInPolyTime_levelStep
    inv
    (fun x => by
      have hA_wf := nfaWF_thompsonNFA x.1.2
      have hlen_nd := (buildRPNNodes_pure_spec x.1.1).1
      have hpos := PureSRegex.size_pos x.1.1
      refine ⟨fun t ht => ?_, ?_, le_rfl⟩
      · rw [List.mem_singleton] at ht; subst ht
        exact ⟨by omega, hA_wf.2.1, hA_wf.2.2.1⟩
      · simp only [taskPotential_eq_sum, List.map_singleton, List.sum_singleton, hlen_nd,
          List.getD_eq_getElem?_getD, pureSubexprs_last, Option.getD_some, le_rfl])
    (fun x _ st _ hinv => by
      set A := thompsonNFA (regexToRPN x.1.2)
      set s := x.1.1
      set nodes := buildRPNNodes (pureToRPN s)
      have hA_wf := nfaWF_thompsonNFA x.1.2
      have hlen_nd : nodes.length = s.size := (buildRPNNodes_pure_spec s).1
      rcases hinv with ⟨htwf, hpot, hrem⟩
      change TaskWF A s st.2.2.1 at htwf
      change taskPotential s st.2.2.1 ≤ s.size at hpot
      -- Show each of the 3 phases preserves `inv`.
      have h1 : TaskWF A s (levelMatchPhase (A, s) st).2.2.1 ∧
          taskPotential s (levelMatchPhase (A, s) st).2.2.1 ≤ s.size ∧
          (levelMatchPhase (A, s) st).2.2.2.length ≤ x.2.length := by
        simp only [levelMatchPhase_eq]
        split_ifs with hd hc hu
        · exact ⟨htwf, hpot, hrem⟩
        · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
          set guesses := decodeStates nodes.length A.1
            (extractEx (nodes.length * A.1) (st.2.2.2.drop (2 * nodes.length)))
          have hg_len : guesses.length = s.size := by
            simp only [guesses, decodeStates_eq_map, List.length_map, length_listRows, hlen_nd]
          set altBits := extractEx nodes.length st.2.2.2
          set mRes := matchAllTasks A (pevalTable nodes altBits) st.2.2.1 guesses
          have hu' : boundedBinaryValue nodes.length
              (extractAll nodes.length ((st.2.2.2.drop (2 * nodes.length)).drop
                (2 * (nodes.length * A.1)))) < mRes.2.length := of_decide_eq_true hu
          have hst_mem : mRes.2.getD (boundedBinaryValue nodes.length
              (extractAll nodes.length ((st.2.2.2.drop (2 * nodes.length)).drop
                (2 * (nodes.length * A.1))))) (0, (0, 0)) ∈ mRes.2 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu', Option.getD_some]
            exact List.getElem_mem hu'
          obtain ⟨hfwf, hfpot⟩ := filterStarTasks_wf_and_potential hA_wf s htwf
            (by omega : taskPotential s st.2.2.1 ≤ guesses.length) hc.1.2 hc.2 hst_mem
          refine ⟨hfwf, (Nat.le_of_lt hfpot).trans hpot,
            by simp only [List.length_drop]; omega⟩
        · exact ⟨(fun _ h => by cases h), by simp [taskPotential_eq_sum],
            by simp only [List.length_drop]; omega⟩
        · exact ⟨(fun _ h => by cases h), by simp [taskPotential_eq_sum],
            by simp only [List.length_drop]; omega⟩
      have h2 : ∀ k (st₀ : GameState),
          TaskWF A s st₀.2.2.1 → taskPotential s st₀.2.2.1 ≤ s.size →
          st₀.2.2.2.length ≤ x.2.length →
          TaskWF A s ((savitchStep nodes.length A.1)^[k] st₀).2.2.1 ∧
          taskPotential s ((savitchStep nodes.length A.1)^[k] st₀).2.2.1 ≤ s.size ∧
          ((savitchStep nodes.length A.1)^[k] st₀).2.2.2.length ≤ x.2.length := by
        intro k
        induction k with
        | zero => intro _ a b c; exact ⟨a, b, c⟩
        | succ k ihk =>
          intro st₀ ha hb hc
          rw [Function.iterate_succ_apply']
          obtain ⟨ha', hb', hc'⟩ := ihk st₀ ha hb hc
          set st' := (savitchStep nodes.length A.1)^[k] st₀
          simp only [savitchStep_eq]
          split_ifs with hd hz
          · exact ⟨ha', hb', hc'⟩
          · simp only [List.all_eq_true, decide_eq_true_eq] at hz
            set zs := decodeStates nodes.length A.1
              (extractEx (nodes.length * A.1) st'.2.2.2)
            have hz_lt : ∀ i, zs.getD i 0 < A.1 := by
              intro i
              by_cases hiz : i < zs.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiz, Option.getD_some]
                exact hz _ (List.getElem_mem hiz)
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
                exact lt_of_lt_of_le (by omega) hA_wf.1
            have hpot_split : taskPotential s
                (splitTasks st'.2.2.1 zs
                  ((st'.2.2.2.drop (2 * (nodes.length * A.1))).getD 1 false)) =
                taskPotential s st'.2.2.1 := by
              simp only [taskPotential_eq_sum, splitTasks_eq_map, List.map_map]
              have h1 : ((List.range st'.2.2.1.length).map fun i =>
                  ((pureSubexprs s).getD
                    (if (st'.2.2.2.drop (2 * (nodes.length * A.1))).getD 1 false = true then
                      ((st'.2.2.1.getD i (0, (0, 0))).1, zs.getD i 0,
                       (st'.2.2.1.getD i (0, (0, 0))).2.2)
                    else
                      ((st'.2.2.1.getD i (0, (0, 0))).1, (st'.2.2.1.getD i (0, (0, 0))).2.1,
                       zs.getD i 0)).1 .empty).size) =
                  st'.2.2.1.map fun t => ((pureSubexprs s).getD t.1 .empty).size := by
                refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
                simp only [List.length_map, List.length_range] at hi1
                simp only [List.getElem_map, List.getElem_range]
                have hget : st'.2.2.1.getD i (0, (0, 0)) = st'.2.2.1[i]'hi1 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some]
                rw [hget]
                split_ifs <;> rfl
              exact congrArg List.sum h1
            refine ⟨fun t ht => ?_, by rw [hpot_split]; exact hb',
              by simp only [List.length_drop]; omega⟩
            simp only [splitTasks_eq_map, List.mem_map, List.mem_range] at ht
            rcases ht with ⟨i, hi, rfl⟩
            have hget : st'.2.2.1.getD i (0, (0, 0)) = st'.2.2.1[i]'hi := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
            have hti := ha' _ (List.getElem_mem hi)
            rw [hget]
            split_ifs
            · exact ⟨hti.1, hz_lt i, hti.2.2⟩
            · exact ⟨hti.1, hti.2.1, hz_lt i⟩
          · exact ⟨(fun _ h => by cases h), by simp [taskPotential_eq_sum],
              by simp only [List.length_drop]; omega⟩
      have h2' : TaskWF A s (levelSavitchPhase nodes.length A.1 (levelMatchPhase (A, s) st)).2.2.1 ∧
          taskPotential s (levelSavitchPhase nodes.length A.1 (levelMatchPhase (A, s) st)).2.2.1 ≤
            s.size ∧
          (levelSavitchPhase nodes.length A.1 (levelMatchPhase (A, s) st)).2.2.2.length ≤
            x.2.length := by
        simp only [levelSavitchPhase_eq]
        split_ifs
        · exact h1
        · exact h2 (nodes.length * A.1) _ h1.1 h1.2.1 h1.2.2
      simp only [levelStep_eq, levelZeroPhase_eq]
      have h2_rem : (levelSavitchPhase (buildRPNNodes (pureToRPN s)).length A.1
          (levelMatchPhase (A, s) st)).2.2.2.length ≤ x.2.length := h2'.2.2
      split_ifs
      · exact h2'
      · exact ⟨(fun _ h => by cases h), by simp [taskPotential_eq_sum],
          by simp only [List.length_drop]; omega⟩
      · exact ⟨h2'.1, h2'.2.1, by simp only [List.length_drop]; omega⟩)
    hsz fun x _ st _ hinv => by
      set L := (encIn x).length
      set A := thompsonNFA (regexToRPN x.1.2)
      set s := x.1.1
      rcases hinv with ⟨htwf, hpot, hrem⟩
      change TaskWF A s st.2.2.1 at htwf
      change taskPotential s st.2.2.1 ≤ s.size at hpot
      have hs_le : s.size ≤ L := by
        have h1 := length_le_encPair_left encPureRegInstance encBits x
        have h2 := length_le_encPair_left encPureSRegex encRegularExpression x.1
        have h3 := SizedListEncoding.length_le (encA := encNat) (encL := encList encNat)
          (pureToRPN s)
        rw [length_pureToRPN] at h3
        change (encList encNat (pureToRPN s)).length ≤ _ at h2
        simp only [encPureRegInstance_eq_pair] at h1
        change _ ≤ L at h1
        omega
      have hA_le : A.1 ≤ 2 * L := by
        have h1 := length_le_encPair_left encPureRegInstance encBits x
        have h2 := length_le_encPair_right encPureSRegex encRegularExpression x.1
        have h3 := SizedListEncoding.length_le (encA := encNat) (encL := encList encNat)
          (regexToRPN x.1.2)
        have h4 : A.1 ≤ 2 * regexSize x.1.2 := (thompsonNFA_spec x.1.2).1
        rw [length_regexToRPN] at h3
        change (encList encNat (regexToRPN x.1.2)).length ≤ _ at h2
        simp only [encPureRegInstance_eq_pair] at h1
        change _ ≤ L at h1
        omega
      have hrem_le : x.2.length ≤ L := by
        have h1 := length_le_encPair_right encPureRegInstance encBits x
        simp only [encBits_apply] at h1
        change _ ≤ L at h1
        omega
      have hts_len : st.2.2.1.length ≤ s.size := by
        have h1 : st.2.2.1.length ≤ taskPotential s st.2.2.1 := by
          simp only [taskPotential_eq_sum]
          induction st.2.2.1 with
          | nil => simp
          | cons t ts ih =>
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            have hpos := PureSRegex.size_pos ((pureSubexprs s).getD t.1 .empty)
            omega
        exact h1.trans hpot
      have hb_ts : (encList encTask st.2.2.1).length ≤ L * (2 * (10 * L + 4) + 1) :=
        (length_encList_le encTask st.2.2.1 (b := 10 * L + 4) fun t ht => by
          obtain ⟨h1, h2, h3⟩ := htwf t ht
          simp only [length_encPair, encUnary_apply, List.length_replicate]; omega).trans
            (Nat.mul_le_mul_right _ (by omega))
      simp only [length_encPair, encBool_apply, List.length_singleton, encBits_apply]
      nlinarith).1
  exact ComputableInPolyTime.bool_and'
    ((ComputableInPolyTime.fst encBool _).comp' hiter)
    ((ComputableInPolyTime.fst encBool _).comp' ((ComputableInPolyTime.snd encBool _).comp' hiter))

end VerifierPolyTimeMain

end Papers.arxiv_2608_18007

end
