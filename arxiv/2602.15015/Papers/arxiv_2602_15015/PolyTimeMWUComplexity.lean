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

public import Papers.arxiv_2602_15015.PolyTimeMWUDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Computability of the Integer MWU Concurrent Flow Solver

This module establishes `Turing.MultiTapeTM.ComputableInPolyTime` for `mwuConcurrentFlow` (and its
subroutines `mwuChunks`, `mwuDualPasses`, `mwuPhase`, `mwuIterStep`) when vertex weights `A` and
rational congestion target `(p, q)` are encoded in binary (`encNat`).

## Main results

- `Papers.arxiv_2602_15015.computableInPolyTime_mwuConcurrentFlow`: unconditional polynomial-time
  computability certificate for `mwuConcurrentFlow`.
-/

public section

namespace Papers.arxiv_2602_15015

open Turing.MultiTapeTM

section MWUPolyTime

/-- Encoding of an MWU input `(((k, edges), A), (p, q))`. -/
abbrev encMWUIn : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) ↪ List Bool :=
  encPair (encPair (encPair encUnary (encList encIdxEdge)) (encList encNat))
    (encPair encNat encNat)

/-- Encoding of one demand chunk `((u, v), c)`. -/
abbrev encChunk : (ℕ × ℕ) × ℕ ↪ List Bool :=
  encPair encIdxEdge encNat

/-- Encoding of the outer MWU loop state `(found, L)`. -/
abbrev encMWUState : Option (List ℕ) × List ℕ ↪ List Bool :=
  encPair (encOption (encList encNat)) (encList encNat)

private lemma length_encNat_two_mul_add_one (w : ℕ) :
    (encNat (2 * w + 1)).length ≤ (encNat w).length + 2 := by
  rw [length_encNat_eq_size, length_encNat_eq_size]
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · rw [Nat.size_le]
    have h1 : w < 2 ^ w.size := Nat.lt_size_self w
    rw [pow_add]
    omega

private lemma length_encList_mwuRouteChunk {k : ℕ} {edges : List (ℕ × ℕ)} {den : ℕ}
    {L : List ℕ} (hL : L.length = edges.length) (ch : (ℕ × ℕ) × ℕ) :
    (encList encNat (mwuRouteChunk k edges den L ch)).length ≤
      (encList encNat L).length + 4 * edges.length := by
  rw [length_encList, length_encList]
  have hL_eq : (L.map fun a => 2 * (encNat a).length + 1).sum =
      ((List.range edges.length).map fun ei => 2 * (encNat (L.getD ei 0)).length + 1).sum := by
    congr 1
    apply List.ext_getElem (by simp [hL])
    intro i hi _
    simp only [List.length_map] at hi
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem L 0 hi]
  rw [hL_eq, mwuRouteChunk_eq_map, List.map_map]
  have hstep : ∀ l : List ℕ, ∀ f g : ℕ → ℕ,
      (∀ i ∈ l, f i ≤ g i + 4) → (l.map f).sum ≤ (l.map g).sum + 4 * l.length := by
    intro l f g hfg
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := hfg a (List.mem_cons_self ..)
      have ht := ih fun i hi => hfg i (List.mem_cons_of_mem _ hi)
      omega
  have hbound := hstep (List.range edges.length)
    (fun ei => 2 * (encNat (if ((bellmanFord k edges L ch.1.1).getD ch.1.2 none |>.map
        Prod.snd |>.getD []).any (fun j => decide (j = ei)) then
      mwuUpdateEdge den ch.2 (L.getD ei 0) else L.getD ei 0)).length + 1)
    (fun ei => 2 * (encNat (L.getD ei 0)).length + 1)
    (fun ei _ => by
      split_ifs
      · have hle := length_encNat_mono (mwuUpdateEdge_le den ch.2 (L.getD ei 0))
        have h2 := length_encNat_two_mul_add_one (L.getD ei 0)
        omega
      · omega)
  simpa only [List.length_range, Function.comp_def] using hbound

private lemma computableInPolyTime_mwuPairs :
    ComputableInPolyTime mwuPairs encUnary (encList encIdxEdge) := by
  have hfun : mwuPairs = fun k =>
      (List.range k).flatMap fun u =>
        ((List.range k).filter fun v => decide (u < v)).map fun v => (u, v) :=
    funext mwuPairs_eq_flatMap
  rw [hfun]
  fun_prop

private lemma computableInPolyTime_mwuTotalDemand :
    ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ => mwuTotalDemand x.1.1 x.1.2 x.2)
      (encPair (encPair encUnary (encList encNat)) encNat) encNat := by
  let encI := encPair (encPair encUnary (encList encNat)) encNat
  let encQ := encPair encI encIdxEdge
  have hpairs : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ => mwuPairs x.1.1)
      encI (encList encIdxEdge) :=
    computableInPolyTime_mwuPairs.comp'
      ((ComputableInPolyTime.fst encUnary (encList encNat)).comp'
        (ComputableInPolyTime.fst (encPair encUnary (encList encNat)) encNat))
  have hnum : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => mwuDemandNum q.1.1.2 q.1.2 q.2.1 q.2.2)
      encQ encNat := by
    have hq1 : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => q.1) encQ encI :=
      ComputableInPolyTime.fst _ _
    have hqA : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.2)
        encQ (encList encNat) :=
      (ComputableInPolyTime.snd encUnary (encList encNat)).comp'
        ((ComputableInPolyTime.fst _ _).comp' hq1)
    have hqp : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => q.1.2)
        encQ encNat :=
      (ComputableInPolyTime.snd _ _).comp' hq1
    have hquv : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => q.2)
        encQ encIdxEdge :=
      ComputableInPolyTime.snd _ _
    have hqu := (ComputableInPolyTime.fst encUnary encUnary).comp' hquv
    have hqv := (ComputableInPolyTime.snd encUnary encUnary).comp' hquv
    have hAu := ComputableInPolyTime.listGetDWithInput hqA hqu (0 : ℕ)
    have hAv := ComputableInPolyTime.listGetDWithInput hqA hqv (0 : ℕ)
    have hmul := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' hqp hAu) hAv
    have hfun :
        (fun q : ((ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => mwuDemandNum q.1.1.2 q.1.2 q.2.1 q.2.2) =
        fun q => q.1.2 * q.1.1.2.getD q.2.1 0 * q.1.1.2.getD q.2.2 0 :=
      funext fun _ => rfl
    rw [hfun]; exact hmul
  have hmap := ComputableInPolyTime.mapWithInput (encA := encIdxEdge) (encB := encNat)
    (f := fun x uv => mwuDemandNum x.1.2 x.2 uv.1 uv.2) hpairs hnum
  have hres := ComputableInPolyTime.binary_sum.comp' hmap
  have hfun : (fun x : (ℕ × List ℕ) × ℕ => mwuTotalDemand x.1.1 x.1.2 x.2) =
      fun x => ((mwuPairs x.1.1).map fun uv => mwuDemandNum x.1.2 x.2 uv.1 uv.2).sum :=
    funext fun _ => rfl
  rw [hfun]; exact hres

private lemma computableInPolyTime_mwuChunks :
    ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ) => mwuChunks x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2)
      (encPair (encPair (encPair encUnary encUnary) (encList encNat)) (encPair encNat encNat))
      (encList encChunk) := by
  let encC := encPair (encPair (encPair encUnary encUnary) (encList encNat))
    (encPair encNat encNat)
  have hden : ComputableInPolyTime (fun x : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ) => mwuDen x.1.2 x.2.2)
      encC encNat := by
    have hsum : ComputableInPolyTime (fun x : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ) => x.1.2.sum)
        encC encNat :=
      ComputableInPolyTime.binary_sum.comp'
        ((ComputableInPolyTime.snd (encPair encUnary encUnary) (encList encNat)).comp'
          (ComputableInPolyTime.fst _ _))
    have hq : ComputableInPolyTime (fun x : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ) => x.2.2) encC encNat :=
      (ComputableInPolyTime.snd encNat encNat).comp' (ComputableInPolyTime.snd _ _)
    have hmul := ComputableInPolyTime.binary_mul.comp' (hq.prod hsum)
    dsimp only at hmul
    have hfun : (fun x : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ) => mwuDen x.1.2 x.2.2) =
        fun x => x.2.2 * x.1.2.sum := funext fun _ => rfl
    rw [hfun]; exact hmul
  have hpairs : ComputableInPolyTime
      (fun x : (((ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ => mwuPairs x.1.1.1.1)
      (encPair encC encNat) (encList encIdxEdge) :=
    computableInPolyTime_mwuPairs.comp'
      ((ComputableInPolyTime.fst encUnary encUnary).comp'
        ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encNat)).comp'
          ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst encC encNat))))
  have hper : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) =>
        let den := q.1.2
        let num := mwuDemandNum q.1.1.1.2 q.1.1.2.1 q.2.1 q.2.2
        let full := min q.1.1.1.1.2 (num / den)
        let rem := num % den
        List.replicate full (q.2, den) ++ (if decide (0 < rem) then [(q.2, rem)] else []))
      (encPair (encPair encC encNat) encIdxEdge) (encList encChunk) := by
    let encQ := encPair (encPair encC encNat) encIdxEdge
    have hq1 : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => q.1.1) encQ encC :=
      (ComputableInPolyTime.fst encC encNat).comp' (ComputableInPolyTime.fst _ _)
    have hqden : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => q.1.2) encQ encNat :=
      (ComputableInPolyTime.snd encC encNat).comp' (ComputableInPolyTime.fst _ _)
    have hquv : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => q.2) encQ encIdxEdge :=
      ComputableInPolyTime.snd _ _
    have hqm : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => q.1.1.1.1.2) encQ encUnary :=
      (ComputableInPolyTime.snd encUnary encUnary).comp'
        ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encNat)).comp'
          ((ComputableInPolyTime.fst _ _).comp' hq1))
    have hqA : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => q.1.1.1.2)
        encQ (encList encNat) :=
      (ComputableInPolyTime.snd (encPair encUnary encUnary) (encList encNat)).comp'
        ((ComputableInPolyTime.fst _ _).comp' hq1)
    have hqp : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => q.1.1.2.1) encQ encNat :=
      (ComputableInPolyTime.fst encNat encNat).comp' ((ComputableInPolyTime.snd _ _).comp' hq1)
    have hqu : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => q.2.1) encQ encUnary :=
      (ComputableInPolyTime.fst encUnary encUnary).comp' hquv
    have hqv : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => q.2.2) encQ encUnary :=
      (ComputableInPolyTime.snd encUnary encUnary).comp' hquv
    have hqAu := ComputableInPolyTime.listGetDWithInput hqA hqu (0 : ℕ)
    have hqAv := ComputableInPolyTime.listGetDWithInput hqA hqv (0 : ℕ)
    have hqnum : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) =>
          q.1.1.2.1 * q.1.1.1.2.getD q.2.1 0 * q.1.1.1.2.getD q.2.2 0) encQ encNat :=
      ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' hqp hqAu) hqAv
    have hqdiv := ComputableInPolyTime.binary_div' hqnum hqden
    have hqrem := ComputableInPolyTime.binary_mod' hqnum hqden
    have hqfull := ComputableInPolyTime.binary_min_unary' hqm hqdiv
    have hrep := ComputableInPolyTime.replicate hqfull (hquv.prod hqden)
    have hcond : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) =>
          decide (0 < (q.1.1.2.1 * q.1.1.1.2.getD q.2.1 0 * q.1.1.1.2.getD q.2.2 0) % q.1.2))
        encQ encBool :=
      ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.const (encIn := encQ) (encOut := encNat) (0 : ℕ)) hqrem
    have hsing := (ComputableInPolyTime.cons encChunk).comp'
      ((hquv.prod hqrem).prod
        (ComputableInPolyTime.const (encIn := encQ) (encOut := encList encChunk) []))
    dsimp only at hsing
    have htail := hcond.ite hsing
      (ComputableInPolyTime.const (encIn := encQ) (encOut := encList encChunk) [])
    have happ := (ComputableInPolyTime.listAppend encChunk).comp' (hrep.prod htail)
    dsimp only at happ
    have hfun :
        (fun q : ((((ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) =>
          let den := q.1.2
          let num := mwuDemandNum q.1.1.1.2 q.1.1.2.1 q.2.1 q.2.2
          let full := min q.1.1.1.1.2 (num / den)
          let rem := num % den
          List.replicate full (q.2, den) ++ (if decide (0 < rem) then [(q.2, rem)] else [])) =
        (fun q =>
          List.replicate
            (min q.1.1.1.1.2
              (q.1.1.2.1 * q.1.1.1.2.getD q.2.1 0 * q.1.1.1.2.getD q.2.2 0 / q.1.2))
            (q.2, q.1.2) ++
          if decide
              (0 < q.1.1.2.1 * q.1.1.1.2.getD q.2.1 0 * q.1.1.1.2.getD q.2.2 0 % q.1.2) then
            [(q.2, q.1.1.2.1 * q.1.1.1.2.getD q.2.1 0 * q.1.1.1.2.getD q.2.2 0 % q.1.2)]
          else []) := funext fun _ => rfl
    rw [hfun]; exact happ
  have hflat := ComputableInPolyTime.flatMapWithInput (encA := encIdxEdge) (encB := encChunk)
    (f := fun s uv =>
      let den := s.2
      let num := mwuDemandNum s.1.1.2 s.1.2.1 uv.1 uv.2
      let full := min s.1.1.1.2 (num / den)
      let rem := num % den
      List.replicate full (uv, den) ++ (if decide (0 < rem) then [(uv, rem)] else []))
    hpairs hper
  have hres := hflat.comp' ((ComputableInPolyTime.id' (encIn := encC)).prod hden)
  dsimp only at hres
  have hfun :
      (fun x : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ) => mwuChunks x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2) =
      fun x => (mwuPairs x.1.1.1).flatMap fun uv =>
        let den := mwuDen x.1.2 x.2.2
        let num := mwuDemandNum x.1.2 x.2.1 uv.1 uv.2
        let full := min x.1.1.2 (num / den)
        let rem := num % den
        List.replicate full (uv, den) ++ (if decide (0 < rem) then [(uv, rem)] else []) :=
    funext fun _ => rfl
  rw [hfun]; exact hres

private lemma computableInPolyTime_mwuUpdateEdge :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => mwuUpdateEdge p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encNat) encNat := by
  let encU := encPair (encPair encNat encNat) encNat
  have hden : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encU encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp' (ComputableInPolyTime.fst _ _)
  have hc : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encU encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp' (ComputableInPolyTime.fst _ _)
  have hw : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encU encNat :=
    ComputableInPolyTime.snd _ _
  have htwo := ComputableInPolyTime.const (encIn := encU) (encOut := encNat) (2 : ℕ)
  have hone := ComputableInPolyTime.const (encIn := encU) (encOut := encNat) (1 : ℕ)
  have hzero := ComputableInPolyTime.const (encIn := encU) (encOut := encNat) (0 : ℕ)
  have h2d := ComputableInPolyTime.binary_mul' htwo hden
  have hnum := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' hw hc) (ComputableInPolyTime.binary_sub' h2d hone)
  have hupd := ComputableInPolyTime.binary_add' hw (ComputableInPolyTime.binary_div' hnum h2d)
  have hcond := ComputableInPolyTime.bool_and.comp'
    ((ComputableInPolyTime.binary_le' hc hden).prod (ComputableInPolyTime.binary_lt' hzero hden))
  dsimp only at hcond
  have hres := hcond.ite hupd hw
  have hfun : (fun p : (ℕ × ℕ) × ℕ => mwuUpdateEdge p.1.1 p.1.2 p.2) =
      fun p => if (decide (p.1.2 ≤ p.1.1) && decide (0 < p.1.1)) then
        p.2 + (p.2 * p.1.2 + (2 * p.1.1 - 1)) / (2 * p.1.1) else p.2 := funext fun _ => rfl
  rw [hfun]; exact hres

private lemma computableInPolyTime_mwuRouteChunk :
    ComputableInPolyTime
      (fun q : (((ℕ × List (ℕ × ℕ)) × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        mwuRouteChunk q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encUnary (encList encIdxEdge)) encNat) (encList encNat))
        encChunk)
      (encList encNat) := by
  let encG := encPair encUnary (encList encIdxEdge)
  let encP := encPair encG encNat
  let encQ := encPair (encPair encP (encList encNat)) encChunk
  have hG : ComputableInPolyTime
      (fun q : (((ℕ × List (ℕ × ℕ)) × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) => q.1.1.1) encQ encG :=
    (ComputableInPolyTime.fst encG encNat).comp'
      ((ComputableInPolyTime.fst encP (encList encNat)).comp' (ComputableInPolyTime.fst _ _))
  have hL : ComputableInPolyTime
      (fun q : (((ℕ × List (ℕ × ℕ)) × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) => q.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd encP (encList encNat)).comp' (ComputableInPolyTime.fst _ _)
  have hch : ComputableInPolyTime
      (fun q : (((ℕ × List (ℕ × ℕ)) × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) => q.2) encQ encChunk :=
    ComputableInPolyTime.snd _ _
  have hu : ComputableInPolyTime
      (fun q : (((ℕ × List (ℕ × ℕ)) × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) => q.2.1.1) encQ encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp'
      ((ComputableInPolyTime.fst encIdxEdge encNat).comp' hch)
  have hv' : ComputableInPolyTime
      (fun q : (((ℕ × List (ℕ × ℕ)) × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) => q.2.1.2) encQ encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp'
      ((ComputableInPolyTime.fst encIdxEdge encNat).comp' hch)
  have hdp := computableInPolyTime_bellmanFord.comp' ((hG.prod hL).prod hu)
  dsimp only at hdp
  have hentry := ComputableInPolyTime.listGetDWithInput hdp hv' (none : BFEntry)
  have hpath : ComputableInPolyTime
      (fun q : (((ℕ × List (ℕ × ℕ)) × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        (((bellmanFord q.1.1.1.1 q.1.1.1.2 q.1.2 q.2.1.1).getD q.2.1.2 none).map Prod.snd).getD [])
      encQ (encList encUnary) :=
    ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.optionMapWithInput hentry
        ((ComputableInPolyTime.snd encNat (encList encUnary)).comp'
          (ComputableInPolyTime.snd encQ (encPair encNat (encList encUnary)))))
      (ComputableInPolyTime.const (encIn := encQ) (encOut := encList encUnary) [])
  -- Given `(q, path)`, map over `List.range q.1.1.1.2.length`.
  let encQP := encPair encQ (encList encUnary)
  have hrange : ComputableInPolyTime
      (fun r : ((((ℕ × List (ℕ × ℕ)) × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ)) × List ℕ =>
        List.range r.1.1.1.1.2.length)
      encQP (encList encUnary) :=
    ComputableInPolyTime.range.comp'
      ((ComputableInPolyTime.length_list encIdxEdge).comp'
        ((ComputableInPolyTime.snd encUnary (encList encIdxEdge)).comp'
          (hG.comp' (ComputableInPolyTime.fst encQ (encList encUnary)))))
  have hbody : ComputableInPolyTime
      (fun s : (((((ℕ × List (ℕ × ℕ)) × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ)) × List ℕ) × ℕ =>
        let w := s.1.1.1.2.getD s.2 0
        if s.1.2.any (fun j => decide (j = s.2)) then
          mwuUpdateEdge s.1.1.1.1.2 s.1.1.2.2 w else w)
      (encPair encQP encUnary) encNat := by
    let encS := encPair encQP encUnary
    have hq_s : ComputableInPolyTime
        (fun s : (((((ℕ × List (ℕ × ℕ)) × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ)) × List ℕ) × ℕ =>
          s.1.1) encS encQ :=
      (ComputableInPolyTime.fst encQ (encList encUnary)).comp' (ComputableInPolyTime.fst _ _)
    have hp_s : ComputableInPolyTime
        (fun s : (((((ℕ × List (ℕ × ℕ)) × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ)) × List ℕ) × ℕ =>
          s.1.2) encS (encList encUnary) :=
      (ComputableInPolyTime.snd encQ (encList encUnary)).comp' (ComputableInPolyTime.fst _ _)
    have hei_s : ComputableInPolyTime
        (fun s : (((((ℕ × List (ℕ × ℕ)) × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ)) × List ℕ) × ℕ =>
          s.2) encS encUnary :=
      ComputableInPolyTime.snd _ _
    have hw_s := ComputableInPolyTime.listGetDWithInput (hL.comp' hq_s) hei_s (0 : ℕ)
    have hden_s : ComputableInPolyTime
        (fun s : (((((ℕ × List (ℕ × ℕ)) × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ)) × List ℕ) × ℕ =>
          s.1.1.1.1.2) encS encNat :=
      (ComputableInPolyTime.snd encG encNat).comp'
        ((ComputableInPolyTime.fst encP (encList encNat)).comp'
          ((ComputableInPolyTime.fst _ _).comp' hq_s))
    have hc_s : ComputableInPolyTime
        (fun s : (((((ℕ × List (ℕ × ℕ)) × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ)) × List ℕ) × ℕ =>
          s.1.1.2.2) encS encNat :=
      (ComputableInPolyTime.snd encIdxEdge encNat).comp' (hch.comp' hq_s)
    have hupd_s := computableInPolyTime_mwuUpdateEdge.comp' ((hden_s.prod hc_s).prod hw_s)
    dsimp only at hupd_s
    have hany_s : ComputableInPolyTime
        (fun s : (((((ℕ × List (ℕ × ℕ)) × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ)) × List ℕ) × ℕ =>
          s.1.2.any (fun j => decide (j = s.2))) encS encBool :=
      ComputableInPolyTime.anyWithInput hp_s
        (ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd encS encUnary)
          (hei_s.comp' (ComputableInPolyTime.fst encS encUnary)))
    exact hany_s.ite hupd_s hw_s
  have hmap := ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encNat)
    (f := fun r ei =>
      let w := r.1.1.2.getD ei 0
      if r.2.any (fun j => decide (j = ei)) then mwuUpdateEdge r.1.1.1.2 r.1.2.2 w else w)
    hrange hbody
  have hres := hmap.comp' ((ComputableInPolyTime.id' (encIn := encQ)).prod hpath)
  dsimp only at hres
  have hfun :
      (fun q : (((ℕ × List (ℕ × ℕ)) × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        mwuRouteChunk q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2) =
      fun q => (List.range q.1.1.1.2.length).map fun ei =>
        let w := q.1.2.getD ei 0
        if (((bellmanFord q.1.1.1.1 q.1.1.1.2 q.1.2 q.2.1.1).getD q.2.1.2 none).map
            Prod.snd |>.getD []).any (fun j => decide (j = ei)) then
          mwuUpdateEdge q.1.1.2 q.2.2 w else w := funext fun _ => rfl
  rw [hfun]; exact hres

private lemma computableInPolyTime_mwuDualPasses :
    ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        mwuDualPasses p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair encMWUIn (encList encNat)) encBool := by
  let encD := encPair encMWUIn (encList encNat)
  have h1 : ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ => p.1) encD encMWUIn :=
    ComputableInPolyTime.fst _ _
  have hL : ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ => p.2) encD (encList encNat) :=
    ComputableInPolyTime.snd _ _
  have hG : ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ => p.1.1.1)
      encD (encPair encUnary (encList encIdxEdge)) :=
    (ComputableInPolyTime.fst _ _).comp' ((ComputableInPolyTime.fst _ _).comp' h1)
  have hA : ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ => p.1.1.2)
      encD (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp' ((ComputableInPolyTime.fst _ _).comp' h1)
  have hp : ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ => p.1.2.1) encD encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp' ((ComputableInPolyTime.snd _ _).comp' h1)
  have hq : ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ => p.1.2.2) encD encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp' ((ComputableInPolyTime.snd _ _).comp' h1)
  have hDmat := computableInPolyTime_allPairsDist.comp' (hG.prod hL)
  dsimp only at hDmat
  -- Compute `mwuDualLHS` given `(p, Dmat)`.
  let encMat := encList (encList (encOption encNat))
  let encDM := encPair encD encMat
  have hpairs : ComputableInPolyTime
      (fun s : ((((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ) × List (List (Option ℕ)) =>
        mwuPairs s.1.1.1.1.1)
      encDM (encList encIdxEdge) :=
    computableInPolyTime_mwuPairs.comp'
      ((ComputableInPolyTime.fst encUnary (encList encIdxEdge)).comp'
        (hG.comp' (ComputableInPolyTime.fst encD encMat)))
  have hterm : ComputableInPolyTime
      (fun t : (((((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ) ×
          List (List (Option ℕ))) × (ℕ × ℕ) =>
        mwuDemandNum t.1.1.1.1.2 t.1.1.1.2.1 t.2.1 t.2.2 *
          ((t.1.2.getD t.2.1 []).getD t.2.2 none).getD 0)
      (encPair encDM encIdxEdge) encNat := by
    let encT := encPair encDM encIdxEdge
    have hp_t : ComputableInPolyTime
        (fun t : (((((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ) ×
            List (List (Option ℕ))) × (ℕ × ℕ) => t.1.1) encT encD :=
      (ComputableInPolyTime.fst encD encMat).comp' (ComputableInPolyTime.fst _ _)
    have hM_t : ComputableInPolyTime
        (fun t : (((((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ) ×
            List (List (Option ℕ))) × (ℕ × ℕ) => t.1.2) encT encMat :=
      (ComputableInPolyTime.snd encD encMat).comp' (ComputableInPolyTime.fst _ _)
    have huv_t : ComputableInPolyTime
        (fun t : (((((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ) ×
            List (List (Option ℕ))) × (ℕ × ℕ) => t.2) encT encIdxEdge :=
      ComputableInPolyTime.snd _ _
    have hu_t := (ComputableInPolyTime.fst encUnary encUnary).comp' huv_t
    have hv_t := (ComputableInPolyTime.snd encUnary encUnary).comp' huv_t
    have hA_t := hA.comp' hp_t
    have hpv_t := hp.comp' hp_t
    have hnum_t := ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_mul' hpv_t
        (ComputableInPolyTime.listGetDWithInput hA_t hu_t (0 : ℕ)))
      (ComputableInPolyTime.listGetDWithInput hA_t hv_t (0 : ℕ))
    have hrow := ComputableInPolyTime.listGetDWithInput hM_t hu_t ([] : List (Option ℕ))
    have hcell := ComputableInPolyTime.listGetDWithInput hrow hv_t (none : Option ℕ)
    have hdist := ComputableInPolyTime.optionGetDWithInput hcell
      (ComputableInPolyTime.const (encIn := encT) (encOut := encNat) (0 : ℕ))
    exact ComputableInPolyTime.binary_mul' hnum_t hdist
  have hlhs_m := ComputableInPolyTime.binary_sum.comp'
    (ComputableInPolyTime.mapWithInput (encA := encIdxEdge) (encB := encNat)
      (f := fun s uv => mwuDemandNum s.1.1.1.2 s.1.1.2.1 uv.1 uv.2 *
        ((s.2.getD uv.1 []).getD uv.2 none).getD 0) hpairs hterm)
  have hlhs := hlhs_m.comp' ((ComputableInPolyTime.id' (encIn := encD)).prod hDmat)
  dsimp only at hlhs
  have hden := ComputableInPolyTime.binary_mul' hq (ComputableInPolyTime.binary_sum.comp' hA)
  have hLsum := ComputableInPolyTime.binary_sum.comp' hL
  have htwo := ComputableInPolyTime.const (encIn := encD) (encOut := encNat) (2 : ℕ)
  have hres := ComputableInPolyTime.binary_le'
    (ComputableInPolyTime.binary_mul' hden hLsum)
    (ComputableInPolyTime.binary_mul' htwo hlhs)
  have hfun :
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        mwuDualPasses p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2) =
      fun p => decide (p.1.2.2 * p.1.1.2.sum * p.2.sum ≤
        2 * ((mwuPairs p.1.1.1.1).map fun uv =>
          mwuDemandNum p.1.1.2 p.1.2.1 uv.1 uv.2 *
            (((allPairsDist p.1.1.1.1 p.1.1.1.2 p.2).getD uv.1 []).getD uv.2 none).getD 0).sum) :=
    funext fun _ => rfl
  rw [hfun]; exact hres

private lemma phase_poly_bound {a m k N : ℕ} (ha : a ≤ N) (hm : m ≤ N) (hk : k ≤ N) :
    a + (m + k * k) * (4 * m) ≤ 10 * (N + 1) ^ 3 := by
  have h1 : a + (m + k * k) * (4 * m) ≤ N + (N + N * N) * (4 * N) := by gcongr
  have h2 : N + (N + N * N) * (4 * N) ≤ 10 * (N + 1) ^ 3 := by ring_nf; omega
  exact h1.trans h2

private lemma computableInPolyTime_mwuPhase :
    ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        mwuPhase p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair encMWUIn (encList encNat)) (encList encNat) := by
  let encD := encPair encMWUIn (encList encNat)
  let encG := encPair encUnary (encList encIdxEdge)
  let encPar := encPair encG encNat
  have h1 : ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ => p.1) encD encMWUIn :=
    ComputableInPolyTime.fst _ _
  have hL : ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ => p.2) encD (encList encNat) :=
    ComputableInPolyTime.snd _ _
  have hG : ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ => p.1.1.1) encD encG :=
    (ComputableInPolyTime.fst _ _).comp' ((ComputableInPolyTime.fst _ _).comp' h1)
  have hk : ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ => p.1.1.1.1) encD encUnary :=
    (ComputableInPolyTime.fst encUnary (encList encIdxEdge)).comp' hG
  have hm : ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ => p.1.1.1.2.length)
      encD encUnary :=
    (ComputableInPolyTime.length_list encIdxEdge).comp'
      ((ComputableInPolyTime.snd encUnary (encList encIdxEdge)).comp' hG)
  have hA : ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ => p.1.1.2)
      encD (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp' ((ComputableInPolyTime.fst _ _).comp' h1)
  have hpq : ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ => p.1.2)
      encD (encPair encNat encNat) :=
    (ComputableInPolyTime.snd _ _).comp' h1
  have hden : ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ => mwuDen p.1.1.2 p.1.2.2)
      encD encNat :=
    ComputableInPolyTime.binary_mul'
      ((ComputableInPolyTime.snd encNat encNat).comp' hpq)
      (ComputableInPolyTime.binary_sum.comp' hA)
  have hpar : ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        (p.1.1.1, mwuDen p.1.1.2 p.1.2.2)) encD encPar :=
    hG.prod hden
  have hcap : ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        p.1.1.1.2.length + p.1.1.1.1 * p.1.1.1.1) encD encUnary :=
    ComputableInPolyTime.unary_add.comp'
      (hm.prod (ComputableInPolyTime.unary_mul.comp' (hk.prod hk)))
  have hchunks_raw := computableInPolyTime_mwuChunks.comp' (((hk.prod hm).prod hA).prod hpq)
  dsimp only at hchunks_raw
  have hchunks := ComputableInPolyTime.listTakeWithInput hchunks_raw hcap
  -- Use `foldlWith_spec` with invariant tracking `L.length` and additive growth `4 * m` per chunk.
  have hfold := (ComputableInPolyTime.foldlWith_spec
    (encIn := encD) (encA := encChunk) (encB := encList encNat)
    (encL := encList encChunk) (encP := encPar)
    (par := fun p => (p.1.1.1, mwuDen p.1.1.2 p.1.2.2))
    (list := fun p =>
      (mwuChunks p.1.1.1.1 p.1.1.1.2.length p.1.1.2 p.1.2.1 p.1.2.2).take
        (p.1.1.1.2.length + p.1.1.1.1 * p.1.1.1.1))
    (init := fun p => p.2)
    (step := fun par st ch => mwuRouteChunk par.1.1 par.1.2 par.2 st ch)
    hpar hchunks hL computableInPolyTime_mwuRouteChunk
    (invariant := fun p consumed st =>
      (consumed = [] → st = p.2) ∧
      (consumed ≠ [] → st.length = p.1.1.1.2.length) ∧
      (encList encNat st).length ≤
        (encList encNat p.2).length + consumed.length * (4 * p.1.1.1.2.length) +
          (if p.2.length = p.1.1.1.2.length then 0 else p.1.1.1.2.length))
    (hbase := fun _ => ⟨fun _ => rfl, fun h => absurd rfl h, by simp⟩)
    (hpreserve := fun p consumed st ch _ hinv => by
      obtain ⟨hnil, hne, hlen_st⟩ := hinv
      have hL'_len := mwuRouteChunk_length p.1.1.1.1 p.1.1.1.2 (mwuDen p.1.1.2 p.1.2.2) st ch
      refine ⟨fun h => by simp at h, fun _ => hL'_len, ?_⟩
      simp only [List.length_append, List.length_singleton]
      by_cases hst_len : st.length = p.1.1.1.2.length
      · have hgrow := length_encList_mwuRouteChunk (k := p.1.1.1.1) (den := mwuDen p.1.1.2 p.1.2.2)
          hst_len ch
        nlinarith
      · -- Only possible when `consumed = []` and `p.2.length ≠ m`; bound `mwuRouteChunk` directly!
        have hc0 : consumed = [] := by
          by_contra hc; exact hst_len (hne hc)
        subst hc0
        have hst_eq : st = p.2 := hnil rfl
        subst hst_eq
        have hne_len : ¬(p.2.length = p.1.1.1.2.length) := hst_len
        simp only [hne_len, ↓reduceIte] at hlen_st ⊢
        -- Every entry `L.getD ei 0` has `(encNat (L.getD ei 0)).length ≤ (encNat (L[ei])).length`
        -- if `ei < L.length`, else `0` (so `2 * 0 + 1 = 1` per out-of-range entry, plus `+ 4`!).
        rw [length_encList, mwuRouteChunk_eq_map, List.map_map]
        have hsplit : ∀ n : ℕ,
            ((List.range n).map fun ei =>
              2 * (encNat (if (((bellmanFord p.1.1.1.1 p.1.1.1.2 p.2 ch.1.1).getD
                    ch.1.2 none).map Prod.snd |>.getD []).any (fun j => decide (j = ei)) then
                  mwuUpdateEdge (mwuDen p.1.1.2 p.1.2.2) ch.2 (p.2.getD ei 0)
                else p.2.getD ei 0)).length + 1).sum ≤
            ((List.range n).map fun ei =>
              2 * (encNat (p.2.getD ei 0)).length + 5).sum := by
          intro n
          apply List.sum_le_sum
          intro ei _
          split_ifs
          · have h1 := length_encNat_mono (mwuUpdateEdge_le (mwuDen p.1.1.2 p.1.2.2) ch.2
              (p.2.getD ei 0))
            have h2 := length_encNat_two_mul_add_one (p.2.getD ei 0)
            omega
          · omega
        have hbound_raw : ∀ n : ℕ,
            ((List.range n).map fun ei => 2 * (encNat (p.2.getD ei 0)).length + 5).sum ≤
            (encList encNat p.2).length + 5 * n := by
          intro n
          have hsub : ((List.range n).map fun ei => 2 * (encNat (p.2.getD ei 0)).length + 5).sum =
              ((List.range n).map fun ei => 2 * (encNat (p.2.getD ei 0)).length + 1).sum +
                4 * n := by
            clear hsplit
            induction n with
            | zero => simp
            | succ n ih =>
              rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton]
              omega
          have hle_enc :
              ((List.range n).map fun ei => 2 * (encNat (p.2.getD ei 0)).length + 1).sum ≤
              (encList encNat p.2).length + n := by
            have h1 : (List.range (min n p.2.length)).map (fun ei => p.2.getD ei 0) =
                p.2.take (min n p.2.length) := by
              apply List.ext_getElem (by simp)
              intro i hi _
              simp only [List.getElem_map, List.getElem_range, List.getElem_take]
              exact List.getD_eq_getElem p.2 0 (by simp at hi; omega)
            have htake : ((List.range (min n p.2.length)).map
                fun ei => 2 * (encNat (p.2.getD ei 0)).length + 1).sum ≤
                (encList encNat p.2).length := by
              have := length_encList_sublist encNat (List.take_sublist (min n p.2.length) p.2)
              rw [length_encList, ← h1, List.map_map] at this
              exact this
            have htail : ∀ m, min n p.2.length ≤ m → m ≤ n →
                ((List.range m).map fun ei => 2 * (encNat (p.2.getD ei 0)).length + 1).sum ≤
                ((List.range (min n p.2.length)).map
                  fun ei => 2 * (encNat (p.2.getD ei 0)).length + 1).sum +
                  (m - min n p.2.length) := by
              intro m hm hmn
              induction m with
              | zero =>
                have hm0 : min n p.2.length = 0 := by omega
                rw [hm0]; simp
              | succ m ihm =>
                by_cases hlt : min n p.2.length ≤ m
                · have hge : p.2.length ≤ m := by omega
                  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                    List.sum_singleton, List.getD_eq_default p.2 0 hge]
                  have h0len : (encNat 0).length = 0 := length_encNat_eq_size 0
                  rw [h0len]
                  have := ihm hlt (by omega)
                  omega
                · have heq : m + 1 = min n p.2.length := by omega
                  rw [heq]; omega
            have := htail n (Nat.min_le_left _ _) le_rfl
            omega
          omega
        have htot_b := (hsplit p.1.1.1.2.length).trans (hbound_raw p.1.1.1.2.length)
        simp only [Function.comp_def, List.length_nil, zero_add, one_mul]
        omega)
    (size := fun p => 11 * ((encD p).length + 1) ^ 3)
    (hsize := PolyBounded.of_forall_le 11 3 fun _ => le_rfl)
    (hbound := fun p consumed st hpref hinv => by
      have hlen_c : consumed.length ≤ p.1.1.1.2.length + p.1.1.1.1 * p.1.1.1.1 :=
        hpref.length_le.trans (List.length_take_le _ _)
      have hL_enc : (encList encNat p.2).length ≤ (encD p).length :=
        length_le_encPair_right encMWUIn (encList encNat) p
      have h1_enc : (encMWUIn p.1).length ≤ (encD p).length :=
        length_le_encPair_left encMWUIn (encList encNat) p
      have hG_enc : (encG p.1.1.1).length ≤ (encD p).length :=
        ((length_le_encPair_left encG (encList encNat) p.1.1).trans
          (length_le_encPair_left _ _ p.1)).trans h1_enc
      have hk_le : p.1.1.1.1 ≤ (encD p).length := by
        have := length_le_encPair_left encUnary (encList encIdxEdge) p.1.1.1
        simpa only [encUnary_apply, List.length_replicate] using this.trans hG_enc
      have hm_le : p.1.1.1.2.length ≤ (encD p).length :=
        ((SizedListEncoding.length_le (encA := encIdxEdge) (encL := encList encIdxEdge)
          p.1.1.1.2).trans (length_le_encPair_right encUnary (encList encIdxEdge) p.1.1.1)).trans
          hG_enc
      have hst := hinv.2.2
      have hstep1 : (encList encNat st).length ≤
          (encList encNat p.2).length +
            (p.1.1.1.2.length + p.1.1.1.1 * p.1.1.1.1) * (4 * p.1.1.1.2.length) +
            p.1.1.1.2.length := by
        have hmul := Nat.mul_le_mul_right (4 * p.1.1.1.2.length) hlen_c
        have hite : (if p.2.length = p.1.1.1.2.length then 0 else p.1.1.1.2.length) ≤
            p.1.1.1.2.length := by split_ifs <;> omega
        omega
      have hstep2 := phase_poly_bound hL_enc hm_le hk_le
      have hcube : (encD p).length ≤ ((encD p).length + 1) ^ 3 := by
        calc (encD p).length ≤ (encD p).length + 1 := Nat.le_succ _
          _ ≤ ((encD p).length + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
      omega)).1
  have hfun :
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        mwuPhase p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2) =
      fun p => ((mwuChunks p.1.1.1.1 p.1.1.1.2.length p.1.1.2 p.1.2.1 p.1.2.2).take
        (p.1.1.1.2.length + p.1.1.1.1 * p.1.1.1.1)).foldl
        (fun st ch => mwuRouteChunk p.1.1.1.1 p.1.1.1.2 (mwuDen p.1.1.2 p.1.2.2) st ch) p.2 :=
    funext fun _ => rfl
  rw [hfun]; exact hfold

private lemma length_encList_mwuPhase {k : ℕ} {edges : List (ℕ × ℕ)} {A : List ℕ} {p q : ℕ}
    {L : List ℕ} (hL : L.length = edges.length) :
    (mwuPhase k edges A p q L).length = edges.length ∧
    (encList encNat (mwuPhase k edges A p q L)).length ≤
      (encList encNat L).length + (edges.length + k * k) * (4 * edges.length) := by
  have haux : ∀ cs : List ((ℕ × ℕ) × ℕ), ∀ L0 : List ℕ, L0.length = edges.length →
      (cs.foldl (mwuRouteChunk k edges (mwuDen A q)) L0).length = edges.length ∧
      (encList encNat (cs.foldl (mwuRouteChunk k edges (mwuDen A q)) L0)).length ≤
        (encList encNat L0).length + cs.length * (4 * edges.length) := by
    intro cs
    induction cs with
    | nil => intro L0 hL0; exact ⟨hL0, by simp⟩
    | cons ch rest ih =>
      intro L0 hL0
      rw [List.foldl_cons]
      have hlen1 := mwuRouteChunk_length k edges (mwuDen A q) L0 ch
      have hgrow1 := length_encList_mwuRouteChunk (k := k) (den := mwuDen A q) hL0 ch
      obtain ⟨hlen2, hgrow2⟩ := ih _ hlen1
      refine ⟨hlen2, ?_⟩
      simp only [List.length_cons]
      nlinarith
  obtain ⟨hlen, hgrow⟩ := haux ((mwuChunks k edges.length A p q).take (edges.length + k * k)) L hL
  refine ⟨hlen, hgrow.trans ?_⟩
  have htake : ((mwuChunks k edges.length A p q).take (edges.length + k * k)).length ≤
      edges.length + k * k := List.length_take_le _ _
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ htake) _

private lemma computableInPolyTime_mwuIterStep :
    ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × (Option (List ℕ) × List ℕ) =>
        mwuIterStep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair encMWUIn encMWUState) encMWUState := by
  let encIS := encPair encMWUIn encMWUState
  have hx : ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × (Option (List ℕ) × List ℕ) => p.1)
      encIS encMWUIn := ComputableInPolyTime.fst _ _
  have hst : ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × (Option (List ℕ) × List ℕ) => p.2)
      encIS encMWUState := ComputableInPolyTime.snd _ _
  have hfound : ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × (Option (List ℕ) × List ℕ) => p.2.1)
      encIS (encOption (encList encNat)) :=
    (ComputableInPolyTime.fst (encOption (encList encNat)) (encList encNat)).comp' hst
  have hL : ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × (Option (List ℕ) × List ℕ) => p.2.2)
      encIS (encList encNat) :=
    (ComputableInPolyTime.snd (encOption (encList encNat)) (encList encNat)).comp' hst
  have hL' := computableInPolyTime_mwuPhase.comp' (hx.prod hL)
  dsimp only at hL'
  have hpass := computableInPolyTime_mwuDualPasses.comp' (hx.prod hL')
  dsimp only at hpass
  have hsomeL' : ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × (Option (List ℕ) × List ℕ) =>
        (some (mwuPhase p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2.2),
          mwuPhase p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2.2))
      encIS encMWUState :=
    ((ComputableInPolyTime.optionSome (encList encNat)).comp' hL').prod hL'
  have hnoneL' : ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × (Option (List ℕ) × List ℕ) =>
        ((none : Option (List ℕ)),
          mwuPhase p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2.2))
      encIS encMWUState :=
    (ComputableInPolyTime.const (encIn := encIS) (encOut := encOption (encList encNat)) none).prod
      hL'
  have hbranch := hpass.ite hsomeL' hnoneL'
  have hisSome := ComputableInPolyTime.optionIsSome hfound
  have hres := hisSome.ite hst hbranch
  have hfun :
      (fun p : (((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ)) × (Option (List ℕ) × List ℕ) =>
        mwuIterStep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2) =
      fun p => if p.2.1.isSome then p.2 else
        if mwuDualPasses p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2
            (mwuPhase p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2.2) then
          (some (mwuPhase p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2.2),
            mwuPhase p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2.2)
        else
          (none, mwuPhase p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2.2) :=
    funext fun _ => rfl
  rw [hfun]; exact hres

private lemma mwu_state_poly_bound {k m i N : ℕ} (hk : k ≤ N) (hm : m ≤ N)
    (hi : i ≤ 10 * (m + 2)) :
    3 * (m * (2 * (32 * (m + k * k) * k + 1) + 1) + i * ((m + k * k) * (4 * m))) + 3 ≤
      800 * (N + 1) ^ 5 := by
  have hi' : i ≤ 10 * (N + 2) := hi.trans (by omega)
  have h1 : 3 * (m * (2 * (32 * (m + k * k) * k + 1) + 1) + i * ((m + k * k) * (4 * m))) + 3 ≤
      3 * (N * (2 * (32 * (N + N * N) * N + 1) + 1) +
        (10 * (N + 2)) * ((N + N * N) * (4 * N))) + 3 := by
    gcongr
  have h2 : 3 * (N * (2 * (32 * (N + N * N) * N + 1) + 1) +
      (10 * (N + 2)) * ((N + N * N) * (4 * N))) + 3 ≤ 800 * (N + 1) ^ 5 := by
    ring_nf; omega
  exact h1.trans h2

/-- **Polynomial-time computability of the integer MWU concurrent flow solver
`mwuConcurrentFlow`**: holds unconditionally over all inputs `(((k, edges), A), (p, q))` with
binary weights `A`, `p`, `q`. -/
theorem computableInPolyTime_mwuConcurrentFlow :
    ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) =>
        mwuConcurrentFlow x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2)
      encMWUIn (encOption (encList encNat)) := by
  let encG := encPair encUnary (encList encIdxEdge)
  have hG : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) => x.1.1) encMWUIn encG :=
    (ComputableInPolyTime.fst encG (encList encNat)).comp' (ComputableInPolyTime.fst _ _)
  have hk : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) => x.1.1.1) encMWUIn encUnary :=
    (ComputableInPolyTime.fst encUnary (encList encIdxEdge)).comp' hG
  have hedges : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) => x.1.1.2)
      encMWUIn (encList encIdxEdge) :=
    (ComputableInPolyTime.snd encUnary (encList encIdxEdge)).comp' hG
  have hm : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) => x.1.1.2.length) encMWUIn encUnary :=
    (ComputableInPolyTime.length_list encIdxEdge).comp' hedges
  have hA : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) => x.1.2) encMWUIn (encList encNat) :=
    (ComputableInPolyTime.snd encG (encList encNat)).comp' (ComputableInPolyTime.fst _ _)
  have hp : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) => x.2.1) encMWUIn encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp' (ComputableInPolyTime.snd _ _)
  have hq : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) => x.2.2) encMWUIn encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp' (ComputableInPolyTime.snd _ _)
  have htot := computableInPolyTime_mwuTotalDemand.comp' ((hk.prod hA).prod hp)
  dsimp only at htot
  have hden := ComputableInPolyTime.binary_mul' hq (ComputableInPolyTime.binary_sum.comp' hA)
  have hcount : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) => mwuPhaseCount x.1.1.2.length)
      encMWUIn encUnary := by
    have h1 := ComputableInPolyTime.unary_add.comp'
      (hm.prod (ComputableInPolyTime.const (encIn := encMWUIn) (encOut := encUnary) (1 : ℕ)))
    have hclog := (ComputableInPolyTime.unary_clog_const 2).comp' h1
    have h2 := ComputableInPolyTime.unary_add.comp'
      (hclog.prod (ComputableInPolyTime.const (encIn := encMWUIn) (encOut := encUnary) (1 : ℕ)))
    have h10 := ComputableInPolyTime.unary_mul.comp'
      ((ComputableInPolyTime.const (encIn := encMWUIn) (encOut := encUnary) (10 : ℕ)).prod h2)
    dsimp only at h10
    have hfun : (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) =>
        mwuPhaseCount x.1.1.2.length) =
        fun x => 10 * (Nat.clog 2 (x.1.1.2.length + 1) + 1) := funext fun _ => rfl
    rw [hfun]; exact h10
  have hM_bin : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) => mwuInitM x.1.1.1 x.1.1.2.length)
      encMWUIn encNat := by
    have hk2 := ComputableInPolyTime.unary_mul.comp' (hk.prod hk)
    have hmk := ComputableInPolyTime.unary_add.comp' (hm.prod hk2)
    have h32 := ComputableInPolyTime.unary_mul.comp'
      ((ComputableInPolyTime.const (encIn := encMWUIn) (encOut := encUnary) (32 : ℕ)).prod hmk)
    have h32k := ComputableInPolyTime.unary_mul.comp' (h32.prod hk)
    have hM_u := ComputableInPolyTime.unary_add.comp'
      (h32k.prod (ComputableInPolyTime.const (encIn := encMWUIn) (encOut := encUnary) (1 : ℕ)))
    have hM_b := ComputableInPolyTime.unary_to_binary.comp' hM_u
    dsimp only at hM_b
    have hfun : (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) =>
        mwuInitM x.1.1.1 x.1.1.2.length) =
        fun x => 32 * (x.1.1.2.length + x.1.1.1 * x.1.1.1) * x.1.1.1 + 1 := funext fun _ => rfl
    rw [hfun]; exact hM_b
  have hL0 : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) =>
        List.replicate x.1.1.2.length (mwuInitM x.1.1.1 x.1.1.2.length))
      encMWUIn (encList encNat) :=
    ComputableInPolyTime.replicate hm hM_bin
  have hinit : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) =>
        ((none : Option (List ℕ)),
          List.replicate x.1.1.2.length (mwuInitM x.1.1.1 x.1.1.2.length)))
      encMWUIn encMWUState :=
    (ComputableInPolyTime.const (encIn := encMWUIn) (encOut := encOption (encList encNat))
      none).prod hL0
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encMWUIn) (encState := encMWUState) (encPar := encMWUIn)
    (par := id) (count := fun x => mwuPhaseCount x.1.1.2.length)
    (init := fun x => (none, List.replicate x.1.1.2.length (mwuInitM x.1.1.1 x.1.1.2.length)))
    (step := fun x st => mwuIterStep x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2 st)
    (ComputableInPolyTime.id' (encIn := encMWUIn)) hcount hinit computableInPolyTime_mwuIterStep
    (invariant := fun x i st =>
      st.2.length = x.1.1.2.length ∧
      (encList encNat st.2).length ≤
        (encList encNat (List.replicate x.1.1.2.length (mwuInitM x.1.1.1 x.1.1.2.length))).length +
          i * ((x.1.1.2.length + x.1.1.1 * x.1.1.1) * (4 * x.1.1.2.length)) ∧
      (encOption (encList encNat) st.1).length ≤ (encList encNat st.2).length + 1)
    (hbase := fun _ => ⟨List.length_replicate, by simp, by simp [encOption_none]⟩)
    (hpreserve := fun x i st _ hinv => by
      obtain ⟨hlen, hgrow, hopt⟩ := hinv
      rw [id_eq, mwuIterStep_eq_ite]
      dsimp only
      split_ifs with hs hpass
      · refine ⟨hlen, hgrow.trans ?_, hopt⟩
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ i)) _
      · obtain ⟨hlen', hgrow'⟩ := length_encList_mwuPhase (k := x.1.1.1) (A := x.1.2)
          (p := x.2.1) (q := x.2.2) hlen
        refine ⟨hlen', ?_, by simp [encOption_some]⟩
        dsimp only; rw [Nat.succ_mul]; omega
      · obtain ⟨hlen', hgrow'⟩ := length_encList_mwuPhase (k := x.1.1.1) (A := x.1.2)
          (p := x.2.1) (q := x.2.2) hlen
        refine ⟨hlen', ?_, by simp [encOption_none]⟩
        dsimp only; rw [Nat.succ_mul]; omega)
    (size := fun x => 800 * ((encMWUIn x).length + 1) ^ 5)
    (hsize := PolyBounded.of_forall_le 800 5 fun _ => le_rfl)
    (hbound := fun x i st hi hinv => by
      obtain ⟨_, hgrow, hopt⟩ := hinv
      have hG_enc : (encG x.1.1).length ≤ (encMWUIn x).length :=
        (length_le_encPair_left encG (encList encNat) x.1).trans
          (length_le_encPair_left _ _ x)
      have hk_le : x.1.1.1 ≤ (encMWUIn x).length := by
        have := length_le_encPair_left encUnary (encList encIdxEdge) x.1.1
        simpa only [encUnary_apply, List.length_replicate] using this.trans hG_enc
      have hm_le : x.1.1.2.length ≤ (encMWUIn x).length :=
        ((SizedListEncoding.length_le (encA := encIdxEdge) (encL := encList encIdxEdge)
          x.1.1.2).trans (length_le_encPair_right encUnary (encList encIdxEdge) x.1.1)).trans hG_enc
      have hi_le : i ≤ 10 * (x.1.1.2.length + 2) :=
        hi.trans (mwuPhaseCount_le_linear x.1.1.2.length)
      have hL0_enc :
          (encList encNat
            (List.replicate x.1.1.2.length (mwuInitM x.1.1.1 x.1.1.2.length))).length ≤
            x.1.1.2.length *
              (2 * (32 * (x.1.1.2.length + x.1.1.1 * x.1.1.1) * x.1.1.1 + 1) + 1) := by
        have := length_encList_le encNat
          (List.replicate x.1.1.2.length (mwuInitM x.1.1.1 x.1.1.2.length))
          (b := 32 * (x.1.1.2.length + x.1.1.1 * x.1.1.1) * x.1.1.1 + 1) (fun a ha => by
            rw [List.mem_replicate] at ha
            rw [ha.2]
            exact length_encNat_le_self _)
        simpa only [List.length_replicate] using this
      have hst_len : (encMWUState st).length ≤ 3 * (encList encNat st.2).length + 3 := by
        simp only [encMWUState, length_encPair]; omega
      have hpoly := mwu_state_poly_bound hk_le hm_le hi_le
      omega)).1
  have hloop : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) =>
        ((mwuIterStep x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2)^[mwuPhaseCount x.1.1.2.length]
          (none, List.replicate x.1.1.2.length (mwuInitM x.1.1.1 x.1.1.2.length))).1)
      encMWUIn (encOption (encList encNat)) :=
    (ComputableInPolyTime.fst (encOption (encList encNat)) (encList encNat)).comp' hiter
  have hshort_val : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) =>
        some (List.replicate x.1.1.2.length (1 : ℕ)))
      encMWUIn (encOption (encList encNat)) :=
    (ComputableInPolyTime.optionSome (encList encNat)).comp'
      (ComputableInPolyTime.replicate hm
        (ComputableInPolyTime.const (encIn := encMWUIn) (encOut := encNat) (1 : ℕ)))
  have hcond_short : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) =>
        decide (x.1.1.2.length * mwuDen x.1.2 x.2.2 ≤ 2 * mwuTotalDemand x.1.1.1 x.1.2 x.2.1))
      encMWUIn encBool := by
    have hm_bin := ComputableInPolyTime.unary_to_binary.comp' hm
    have htwo := ComputableInPolyTime.const (encIn := encMWUIn) (encOut := encNat) (2 : ℕ)
    exact ComputableInPolyTime.binary_le'
      (ComputableInPolyTime.binary_mul' hm_bin hden)
      (ComputableInPolyTime.binary_mul' htwo htot)
  have hcond_triv : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) =>
        x.1.1.2.isEmpty || decide (mwuTotalDemand x.1.1.1 x.1.2 x.2.1 = 0))
      encMWUIn encBool := by
    have hemp := (ComputableInPolyTime.listIsEmpty' encIdxEdge).comp' hedges
    have hzero := ComputableInPolyTime.const (encIn := encMWUIn) (encOut := encNat) (0 : ℕ)
    have htot0 := ComputableInPolyTime.binary_le' htot hzero
    have h := ComputableInPolyTime.bool_or.comp' (hemp.prod htot0)
    dsimp only at h
    have hfun :
        (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) =>
          x.1.1.2.isEmpty || decide (mwuTotalDemand x.1.1.1 x.1.2 x.2.1 = 0)) =
        fun x => x.1.1.2.isEmpty || decide (mwuTotalDemand x.1.1.1 x.1.2 x.2.1 ≤ 0) :=
      funext fun x => by simp
    rw [hfun]; exact h
  have hinner := hcond_short.ite hshort_val hloop
  have hres := hcond_triv.ite
    (ComputableInPolyTime.const (encIn := encMWUIn) (encOut := encOption (encList encNat)) none)
    hinner
  have hfun :
      (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) =>
        mwuConcurrentFlow x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2) =
      fun x =>
        if (x.1.1.2.isEmpty || decide (mwuTotalDemand x.1.1.1 x.1.2 x.2.1 = 0)) then none
        else if decide (x.1.1.2.length * mwuDen x.1.2 x.2.2 ≤
            2 * mwuTotalDemand x.1.1.1 x.1.2 x.2.1) then
          some (List.replicate x.1.1.2.length 1)
        else
          ((mwuIterStep x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2)^[mwuPhaseCount x.1.1.2.length]
            (none, List.replicate x.1.1.2.length (mwuInitM x.1.1.1 x.1.1.2.length))).1 :=
    funext fun _ => rfl
  rw [hfun]; exact hres

end MWUPolyTime

end Papers.arxiv_2602_15015
