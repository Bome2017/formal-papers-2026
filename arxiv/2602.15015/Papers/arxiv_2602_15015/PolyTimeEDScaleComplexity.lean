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

public import Papers.arxiv_2602_15015.PolyTimeEDSubComplexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Computability of Scale Voting, Packing Net, and GVY Ball Carving

This module establishes `Turing.MultiTapeTM.ComputableInPolyTime` for the exact integer scale
parameters (`edK1`, `edK2`, `edS`, `edGammaNat`, `edLNat`, `clampPow`), scale voting
(`edBallMassAt`, `edRadiusScale`, `edMassScale`, `edScaleClass`, `edWinningScale`), greedy packing
net (`edPackingNet`), and deterministic GVY ball carving (`edCarveOneBall`, `edCarveAll`).
-/

public section

namespace Papers.arxiv_2602_15015

open Turing.MultiTapeTM

section ScaleAndCarvePolyTime

theorem computableInPolyTime_edK1 : ComputableInPolyTime edK1 encNat encUnary := by
  have h := ComputableInPolyTime.unary_add.comp'
    (ComputableInPolyTime.binary_log_two.prod
      (ComputableInPolyTime.const (encIn := encNat) (encOut := encUnary) (2 : ℕ)))
  have hfun : edK1 = fun W => Nat.log 2 W + 2 := funext fun _ => rfl
  rw [hfun]; exact h

theorem computableInPolyTime_edK2 : ComputableInPolyTime edK2 encNat encUnary := by
  have h := ComputableInPolyTime.unary_add.comp'
    ((ComputableInPolyTime.unary_log_two.comp' computableInPolyTime_edK1).prod
      (ComputableInPolyTime.const (encIn := encNat) (encOut := encUnary) (2 : ℕ)))
  have hfun : edK2 = fun W => Nat.log 2 (edK1 W) + 2 := funext fun _ => rfl
  rw [hfun]; exact h

theorem computableInPolyTime_edS : ComputableInPolyTime edS encNat encUnary := by
  have hrng := ComputableInPolyTime.range.comp'
    (ComputableInPolyTime.unary_add.comp'
      (computableInPolyTime_edK2.prod
        (ComputableInPolyTime.const (encIn := encNat) (encOut := encUnary) (1 : ℕ))))
  have hr := ComputableInPolyTime.snd encNat encUnary
  have hsq := ComputableInPolyTime.unary_mul.comp' (hr.prod hr)
  have hk2 := computableInPolyTime_edK2.comp' (ComputableInPolyTime.fst encNat encUnary)
  have hpred := ComputableInPolyTime.unary_le' hsq hk2
  have hfilt := ComputableInPolyTime.filterWithInput (encA := encUnary)
    (test := fun (W : ℕ) (r : ℕ) => decide (r * r ≤ edK2 W)) hrng hpred
  have hres := (ComputableInPolyTime.length_list encUnary).comp' hfilt
  have hfun : edS = fun W => ((List.range (edK2 W + 1)).filter fun r =>
      decide (r * r ≤ edK2 W)).length := funext fun _ => rfl
  rw [hfun]; exact hres

theorem computableInPolyTime_edGammaNat : ComputableInPolyTime edGammaNat encNat encUnary := by
  have h4k1 := ComputableInPolyTime.unary_mul.comp'
    ((ComputableInPolyTime.const (encIn := encNat) (encOut := encUnary) (4 : ℕ)).prod
      computableInPolyTime_edK1)
  have hpow := ComputableInPolyTime.binary_two_pow.comp' computableInPolyTime_edS
  have hres := ComputableInPolyTime.binary_min_unary' h4k1 hpow
  have hfun : edGammaNat = fun W => min (4 * edK1 W) (2 ^ edS W) := funext fun _ => rfl
  rw [hfun]; exact hres

theorem computableInPolyTime_edLNat : ComputableInPolyTime edLNat encNat encUnary := by
  have h := ComputableInPolyTime.unary_add.comp'
    (computableInPolyTime_edS.prod
      (ComputableInPolyTime.const (encIn := encNat) (encOut := encUnary) (1 : ℕ)))
  have hfun : edLNat = fun W => edS W + 1 := funext fun _ => rfl
  rw [hfun]; exact h

theorem computableInPolyTime_clampPow :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => clampPow p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  let encPar := encPair encUnary encUnary
  let encP := encPair encPar encUnary
  have hcap := (ComputableInPolyTime.fst encUnary encUnary).comp'
    (ComputableInPolyTime.fst encPar encUnary)
  have hbase := (ComputableInPolyTime.snd encUnary encUnary).comp'
    (ComputableInPolyTime.fst encPar encUnary)
  have hst := ComputableInPolyTime.snd encPar encUnary
  have hprod := ComputableInPolyTime.unary_mul.comp' (hst.prod hbase)
  have hle := ComputableInPolyTime.unary_le' hcap hprod
  have hstep_raw := hle.ite hcap hprod
  have hstep : ComputableInPolyTime (fun s : (ℕ × ℕ) × ℕ => min s.1.1 (s.2 * s.1.2))
      (encPair encPar encUnary) encUnary := by
    have hfun : (fun s : (ℕ × ℕ) × ℕ => min s.1.1 (s.2 * s.1.2)) =
        fun s => if decide (s.1.1 ≤ s.2 * s.1.2) then s.1.1 else s.2 * s.1.2 :=
      funext fun s => by simp [min_def]
    rw [hfun]; exact hstep_raw
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encP) (encState := encUnary) (encPar := encPar)
    (par := fun p => p.1) (count := fun p => p.2) (init := fun _ => 1)
    (step := fun par st => min par.1 (st * par.2))
    (ComputableInPolyTime.fst encPar encUnary) (ComputableInPolyTime.snd encPar encUnary)
    (ComputableInPolyTime.const (encIn := encP) (encOut := encUnary) (1 : ℕ)) hstep
    (invariant := fun p _ st => st ≤ p.1.1 + 1)
    (hbase := fun _ => by omega)
    (hpreserve := fun _ _ _ _ _ => (Nat.min_le_left _ _).trans (by omega))
    (size := fun p => (encP p).length + 2)
    (hsize := PolyBounded.of_forall_le 2 1 fun _ => by ring_nf; omega)
    (hbound := fun p _ st _ hinv => by
      have hcap_le : p.1.1 ≤ (encP p).length := by
        have := (length_le_encPair_left encUnary encUnary p.1).trans
          (length_le_encPair_left encPar encUnary p)
        simpa only [encUnary_apply, List.length_replicate] using this
      simp only [encUnary_apply, List.length_replicate]; omega)).1
  have hfun : (fun p : (ℕ × ℕ) × ℕ => clampPow p.1.1 p.1.2 p.2) =
      fun p => (fun st => min p.1.1 (st * p.1.2))^[p.2] 1 := funext fun _ => rfl
  rw [hfun]; exact hiter

theorem computableInPolyTime_edBallMassAt :
    ComputableInPolyTime
      (fun p : (((ℕ × List (List (Option ℕ))) × List ℕ) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ) =>
        edBallMassAt p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair (encPair encUnary encDmat) (encList encNat))
        (encPair (encPair encNat encNat) encNat)) encIdxEdge) encNat := by
  let encKD := encPair encUnary encDmat
  let encKDA := encPair encKD (encList encNat)
  let encPQS := encPair (encPair encNat encNat) encNat
  let encB := encPair encKDA encPQS
  let encP := encPair encB encIdxEdge
  have h1 := ComputableInPolyTime.fst encB encIdxEdge
  have hxi := ComputableInPolyTime.snd encB encIdxEdge
  have hkD := (ComputableInPolyTime.fst encKD (encList encNat)).comp'
    ((ComputableInPolyTime.fst encKDA encPQS).comp' h1)
  have hA := (ComputableInPolyTime.snd encKD (encList encNat)).comp'
    ((ComputableInPolyTime.fst encKDA encPQS).comp' h1)
  have hpqS := (ComputableInPolyTime.snd encKDA encPQS).comp' h1
  have hp' := (ComputableInPolyTime.fst encNat encNat).comp'
    ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp' hpqS)
  have hq := (ComputableInPolyTime.snd encNat encNat).comp'
    ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp' hpqS)
  have hSL := (ComputableInPolyTime.snd (encPair encNat encNat) encNat).comp' hpqS
  have hx := (ComputableInPolyTime.fst encUnary encUnary).comp' hxi
  have hi := (ComputableInPolyTime.snd encUnary encUnary).comp' hxi
  have hW := ComputableInPolyTime.binary_sum.comp' hA
  have hnum := ComputableInPolyTime.binary_mul' hq hSL
  have h8i := ComputableInPolyTime.binary_pow'
    (ComputableInPolyTime.const (encIn := encP) (encOut := encNat) (8 : ℕ)) hi
  have hden := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.const (encIn := encP) (encOut := encNat) (4 : ℕ)) hp') hW) h8i
  have hball := computableInPolyTime_edBall.comp' ((hkD.prod (hnum.prod hden)).prod hx)
  have hres := computableInPolyTime_edSubsetMass.comp' (hA.prod hball)
  have hfun : (fun p : (((ℕ × List (List (Option ℕ))) × List ℕ) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ) =>
      edBallMassAt p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2.1 p.2.2) =
      fun p => edSubsetMass p.1.1.2 (edBall p.1.1.1.1 p.1.1.1.2 (p.1.2.1.2 * p.1.2.2)
        (4 * p.1.2.1.1 * p.1.1.2.sum * 8 ^ p.2.2) p.2.1) := funext fun _ => rfl
  rw [hfun]; exact hres

theorem computableInPolyTime_edRadiusScale :
    ComputableInPolyTime
      (fun p : (((ℕ × List (List (Option ℕ))) × List ℕ) × ((ℕ × ℕ) × ℕ)) × ℕ =>
        edRadiusScale p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2)
      (encPair (encPair (encPair (encPair encUnary encDmat) (encList encNat))
        (encPair (encPair encNat encNat) encNat)) encUnary) encUnary := by
  let encKD := encPair encUnary encDmat
  let encKDA := encPair encKD (encList encNat)
  let encPQS := encPair (encPair encNat encNat) encNat
  let encB := encPair encKDA encPQS
  let encP := encPair encB encUnary
  let encQ := encPair encP encUnary
  have hW := ComputableInPolyTime.binary_sum.comp'
    ((ComputableInPolyTime.snd encKD (encList encNat)).comp'
      ((ComputableInPolyTime.fst encKDA encPQS).comp' (ComputableInPolyTime.fst encB encUnary)))
  have hL := computableInPolyTime_edLNat.comp' hW
  have hadd1 := ComputableInPolyTime.unary_add.comp'
    ((ComputableInPolyTime.snd encP encUnary).prod
      (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) (1 : ℕ)))
  have h1L := ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encUnary)
    (f := fun (_ : (((ℕ × List (List (Option ℕ))) × List ℕ) × ((ℕ × ℕ) × ℕ)) × ℕ) (t : ℕ) =>
      t + 1) (ComputableInPolyTime.range.comp' hL) hadd1
  have hq1 := ComputableInPolyTime.fst encP encUnary
  have hi := ComputableInPolyTime.snd encP encUnary
  have hB := (ComputableInPolyTime.fst encB encUnary).comp' hq1
  have hx := (ComputableInPolyTime.snd encB encUnary).comp' hq1
  have hWq := hW.comp' hq1
  have hγ := computableInPolyTime_edGammaNat.comp' hWq
  have hiprev := ComputableInPolyTime.unary_sub.comp'
    (hi.prod (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) (1 : ℕ)))
  dsimp only at hB hx hWq hγ hiprev
  have hmp := computableInPolyTime_edBallMassAt.comp' (hB.prod (hx.prod hiprev))
  have hmc := computableInPolyTime_edBallMassAt.comp' (hB.prod (hx.prod hi))
  have hWpow := ComputableInPolyTime.binary_pow' hWq hγ
  have hmpow := ComputableInPolyTime.binary_pow' hmp hγ
  have hpred := ComputableInPolyTime.binary_le'
    (ComputableInPolyTime.binary_mul' hWq hmpow) (ComputableInPolyTime.binary_mul' hmc hWpow)
  have hfilt := ComputableInPolyTime.filterWithInput (encA := encUnary)
    (test := fun (p : (((ℕ × List (List (Option ℕ))) × List ℕ) × ((ℕ × ℕ) × ℕ)) × ℕ) (i : ℕ) =>
      let W := p.1.1.2.sum
      let γ := edGammaNat W
      decide (W * edBallMassAt p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2
          (i - 1) ^ γ ≤
        edBallMassAt p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2 i * W ^ γ))
    h1L hpred
  have hres := (ComputableInPolyTime.headD (encA := encUnary) (encL := encIdxList) (0 : ℕ)).comp'
    hfilt
  have hfun : (fun p : (((ℕ × List (List (Option ℕ))) × List ℕ) × ((ℕ × ℕ) × ℕ)) × ℕ =>
      edRadiusScale p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2) =
      fun p => (((List.range (edLNat p.1.1.2.sum)).map fun t => t + 1).filter fun i =>
        let W := p.1.1.2.sum
        let γ := edGammaNat W
        decide (W * edBallMassAt p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2
            (i - 1) ^ γ ≤
          edBallMassAt p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2 i * W ^ γ)).headD
        0 := funext fun _ => rfl
  rw [hfun]; exact hres

theorem computableInPolyTime_edMassScale :
    ComputableInPolyTime
      (fun p : (((ℕ × List (List (Option ℕ))) × List ℕ) × ((ℕ × ℕ) × ℕ)) × ℕ =>
        edMassScale p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2)
      (encPair (encPair (encPair (encPair encUnary encDmat) (encList encNat))
        (encPair (encPair encNat encNat) encNat)) encUnary) encUnary := by
  let encKD := encPair encUnary encDmat
  let encKDA := encPair encKD (encList encNat)
  let encPQS := encPair (encPair encNat encNat) encNat
  let encB := encPair encKDA encPQS
  let encP := encPair encB encUnary
  let encQ := encPair encP encUnary
  have hW := ComputableInPolyTime.binary_sum.comp'
    ((ComputableInPolyTime.snd encKD (encList encNat)).comp'
      ((ComputableInPolyTime.fst encKDA encPQS).comp' (ComputableInPolyTime.fst encB encUnary)))
  have hL := computableInPolyTime_edLNat.comp' hW
  have hadd1 := ComputableInPolyTime.unary_add.comp'
    ((ComputableInPolyTime.snd encP encUnary).prod
      (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) (1 : ℕ)))
  have h1L := ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encUnary)
    (f := fun (_ : (((ℕ × List (List (Option ℕ))) × List ℕ) × ((ℕ × ℕ) × ℕ)) × ℕ) (t : ℕ) =>
      t + 1) (ComputableInPolyTime.range.comp' hL) hadd1
  have hq1 := ComputableInPolyTime.fst encP encUnary
  have hj := ComputableInPolyTime.snd encP encUnary
  have hB := (ComputableInPolyTime.fst encB encUnary).comp' hq1
  have hx := (ComputableInPolyTime.snd encB encUnary).comp' hq1
  have hWq := hW.comp' hq1
  have hk1 := computableInPolyTime_edK1.comp' hWq
  have hγ := computableInPolyTime_edGammaNat.comp' hWq
  have hi := computableInPolyTime_edRadiusScale.comp' hq1
  have hmi := computableInPolyTime_edBallMassAt.comp' (hB.prod (hx.prod hi))
  have hcp := computableInPolyTime_clampPow.comp' ((hk1.prod hγ).prod hj)
  have hc1 := ComputableInPolyTime.unary_le' hk1 hcp
  have h2cp := ComputableInPolyTime.binary_two_pow.comp' hcp
  have hc2 := ComputableInPolyTime.binary_lt' hWq (ComputableInPolyTime.binary_mul' hmi h2cp)
  have hpred := ComputableInPolyTime.bool_or.comp' (hc1.prod hc2)
  have hfilt := ComputableInPolyTime.filterWithInput (encA := encUnary)
    (test := fun (p : (((ℕ × List (List (Option ℕ))) × List ℕ) × ((ℕ × ℕ) × ℕ)) × ℕ) (j : ℕ) =>
      let W := p.1.1.2.sum
      let k1 := edK1 W
      let γ := edGammaNat W
      let i := edRadiusScale p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2
      let m_i := edBallMassAt p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2 i
      let cp := clampPow k1 γ j
      decide (k1 ≤ cp) || decide (W < m_i * 2 ^ cp)) h1L hpred
  have hres := (ComputableInPolyTime.headD (encA := encUnary) (encL := encIdxList) (0 : ℕ)).comp'
    hfilt
  have hfun : (fun p : (((ℕ × List (List (Option ℕ))) × List ℕ) × ((ℕ × ℕ) × ℕ)) × ℕ =>
      edMassScale p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2) =
      fun p => (((List.range (edLNat p.1.1.2.sum)).map fun t => t + 1).filter fun j =>
        let W := p.1.1.2.sum
        let k1 := edK1 W
        let γ := edGammaNat W
        let i := edRadiusScale p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2
        let m_i := edBallMassAt p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2 i
        let cp := clampPow k1 γ j
        decide (k1 ≤ cp) || decide (W < m_i * 2 ^ cp)).headD 0 := funext fun _ => rfl
  rw [hfun]; exact hres

theorem computableInPolyTime_edScaleClass :
    ComputableInPolyTime
      (fun p : (((ℕ × List (List (Option ℕ))) × List ℕ) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ) =>
        edScaleClass p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair (encPair encUnary encDmat) (encList encNat))
        (encPair (encPair encNat encNat) encNat)) encIdxEdge) encIdxList := by
  let encKD := encPair encUnary encDmat
  let encKDA := encPair encKD (encList encNat)
  let encPQS := encPair (encPair encNat encNat) encNat
  let encB := encPair encKDA encPQS
  let encP := encPair encB encIdxEdge
  let encQ := encPair encP encUnary
  have hrng := ComputableInPolyTime.range.comp'
    ((ComputableInPolyTime.fst encUnary encDmat).comp'
      ((ComputableInPolyTime.fst encKD (encList encNat)).comp'
        ((ComputableInPolyTime.fst encKDA encPQS).comp'
          (ComputableInPolyTime.fst encB encIdxEdge))))
  have hq1 := ComputableInPolyTime.fst encP encUnary
  have hx := ComputableInPolyTime.snd encP encUnary
  have hB := (ComputableInPolyTime.fst encB encIdxEdge).comp' hq1
  have hij := (ComputableInPolyTime.snd encB encIdxEdge).comp' hq1
  have hA := (ComputableInPolyTime.snd encKD (encList encNat)).comp'
    ((ComputableInPolyTime.fst encKDA encPQS).comp' hB)
  have hAx := ComputableInPolyTime.listGetDWithInput hA hx (0 : ℕ)
  have hc1 := ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.const (encIn := encQ) (encOut := encNat) (0 : ℕ)) hAx
  have hrad := computableInPolyTime_edRadiusScale.comp' (hB.prod hx)
  have hmas := computableInPolyTime_edMassScale.comp' (hB.prod hx)
  have hi := (ComputableInPolyTime.fst encUnary encUnary).comp' hij
  have hj := (ComputableInPolyTime.snd encUnary encUnary).comp' hij
  have hc2 := computableInPolyTime_unary_eq hrad hi
  have hc3 := computableInPolyTime_unary_eq hmas hj
  have hpred := ComputableInPolyTime.bool_and.comp'
    ((ComputableInPolyTime.bool_and.comp' (hc1.prod hc2)).prod hc3)
  have hres := ComputableInPolyTime.filterWithInput (encA := encUnary)
    (test := fun (p : (((ℕ × List (List (Option ℕ))) × List ℕ) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ))
        (x : ℕ) =>
      decide (0 < p.1.1.2.getD x 0) &&
        decide (edRadiusScale p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 x = p.2.1) &&
        decide (edMassScale p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 x = p.2.2))
    hrng hpred
  have hfun : (fun p : (((ℕ × List (List (Option ℕ))) × List ℕ) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ) =>
      edScaleClass p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2.1 p.2.2) =
      fun p => (List.range p.1.1.1.1).filter fun x => decide (0 < p.1.1.2.getD x 0) &&
        decide (edRadiusScale p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 x = p.2.1) &&
        decide (edMassScale p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 x = p.2.2) :=
    funext fun _ => rfl
  rw [hfun]; exact hres

private lemma edLNat_sum_le_enc (A : List ℕ) : edLNat A.sum ≤ (encList encNat A).length + 6 := by
  have hsum_lt : A.sum < 2 ^ (encList encNat A).length := by
    have haux : ∀ l : List ℕ, l.sum + 1 ≤ 2 ^ (encList encNat l).length := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        rw [length_encList, List.map_cons, List.sum_cons, List.sum_cons, ← length_encList]
        have ha : a < 2 ^ (encNat a).length := by
          rw [length_encNat_eq_size]; exact Nat.lt_size_self a
        have h2a : a + 1 ≤ 2 ^ (2 * (encNat a).length) := by
          have : 2 ^ (encNat a).length ≤ 2 ^ (2 * (encNat a).length) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hpow : 2 ^ (2 * (encNat a).length + 1 + (encList encNat t).length) =
            2 * 2 ^ (2 * (encNat a).length) * 2 ^ (encList encNat t).length := by
          rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]; ring
        rw [hpow]
        have h1 : 1 ≤ 2 ^ (2 * (encNat a).length) := Nat.one_le_pow _ _ (by decide)
        have h2 : 1 ≤ 2 ^ (encList encNat t).length := Nat.one_le_pow _ _ (by decide)
        nlinarith
    have := haux A; omega
  have hlog : Nat.log 2 A.sum ≤ (encList encNat A).length := by
    by_cases h0 : A.sum = 0
    · rw [h0]; simp
    · exact (Nat.log_lt_of_lt_pow h0 hsum_lt).le
  have hk1 : edK1 A.sum ≤ (encList encNat A).length + 2 := by rw [edK1_eq_log_add_two]; omega
  have hk2 : edK2 A.sum ≤ edK1 A.sum + 2 := by
    rw [edK2_eq_log_add_two]
    have h1 : Nat.log 2 (edK1 A.sum) ≤ edK1 A.sum := Nat.log_le_self 2 _
    omega
  have hs := edS_le_edK2 A.sum
  rw [edLNat_eq_edS_add_one]; omega

theorem computableInPolyTime_edWinningScale :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List (Option ℕ))) × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        edWinningScale p.1.1.1 p.1.1.2 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair (encPair encUnary encDmat) (encList encNat))
        (encPair (encPair encNat encNat) encNat)) encIdxEdge := by
  let encKD := encPair encUnary encDmat
  let encKDA := encPair encKD (encList encNat)
  let encPQS := encPair (encPair encNat encNat) encNat
  let encB := encPair encKDA encPQS
  have hW := ComputableInPolyTime.binary_sum.comp'
    ((ComputableInPolyTime.snd encKD (encList encNat)).comp'
      (ComputableInPolyTime.fst encKDA encPQS))
  have hL := computableInPolyTime_edLNat.comp' hW
  have hadd1 := ComputableInPolyTime.unary_add.comp'
    ((ComputableInPolyTime.snd encB encUnary).prod
      (ComputableInPolyTime.const (encIn := encPair encB encUnary) (encOut := encUnary) (1 : ℕ)))
  have h1L := ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encUnary)
    (f := fun (_ : ((ℕ × List (List (Option ℕ))) × List ℕ) × ((ℕ × ℕ) × ℕ)) (t : ℕ) => t + 1)
    (ComputableInPolyTime.range.comp' hL) hadd1
  have h1L_q := h1L.comp' (ComputableInPolyTime.fst encB encUnary)
  have hpair_ij := ((ComputableInPolyTime.snd encB encUnary).comp'
    (ComputableInPolyTime.fst (encPair encB encUnary) encUnary)).prod
    (ComputableInPolyTime.snd (encPair encB encUnary) encUnary)
  have hinner := ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encIdxEdge)
    (f := fun (q : (((ℕ × List (List (Option ℕ))) × List ℕ) × ((ℕ × ℕ) × ℕ)) × ℕ) (j : ℕ) =>
      (q.2, j)) h1L_q hpair_ij
  have hpairs := ComputableInPolyTime.flatMapWithInput (encA := encUnary) (encB := encIdxEdge)
    (f := fun (p : ((ℕ × List (List (Option ℕ))) × List ℕ) × ((ℕ × ℕ) × ℕ)) (i : ℕ) =>
      ((List.range (edLNat p.1.2.sum)).map fun t => t + 1).map fun j => (i, j)) h1L hinner
  have hpar := (ComputableInPolyTime.fst encB encIdxEdge).comp'
    (ComputableInPolyTime.fst (encPair encB encIdxEdge) encIdxEdge)
  have hbest := (ComputableInPolyTime.snd encB encIdxEdge).comp'
    (ComputableInPolyTime.fst (encPair encB encIdxEdge) encIdxEdge)
  have hij := ComputableInPolyTime.snd (encPair encB encIdxEdge) encIdxEdge
  have hA := (ComputableInPolyTime.snd encKD (encList encNat)).comp'
    ((ComputableInPolyTime.fst encKDA encPQS).comp' hpar)
  have hm1 := computableInPolyTime_edSubsetMass.comp'
    (hA.prod (computableInPolyTime_edScaleClass.comp' (hpar.prod hbest)))
  have hm2 := computableInPolyTime_edSubsetMass.comp'
    (hA.prod (computableInPolyTime_edScaleClass.comp' (hpar.prod hij)))
  have hstep := (ComputableInPolyTime.binary_lt' hm1 hm2).ite hij hbest
  have hfold := (ComputableInPolyTime.foldlWith_spec
    (encIn := encB) (encA := encIdxEdge) (encB := encIdxEdge)
    (encL := encList encIdxEdge) (encP := encB)
    (par := id)
    (list := fun p => ((List.range (edLNat p.1.2.sum)).map fun t => t + 1).flatMap fun i =>
      ((List.range (edLNat p.1.2.sum)).map fun t => t + 1).map fun j => (i, j))
    (init := fun _ => (1, 1))
    (step := fun p best ij =>
      if decide (edSubsetMass p.1.2
            (edScaleClass p.1.1.1 p.1.1.2 p.1.2 p.2.1.1 p.2.1.2 p.2.2 best.1 best.2) <
          edSubsetMass p.1.2
            (edScaleClass p.1.1.1 p.1.1.2 p.1.2 p.2.1.1 p.2.1.2 p.2.2 ij.1 ij.2))
      then ij else best)
    (ComputableInPolyTime.id' (encIn := encB)) hpairs
    (ComputableInPolyTime.const (encIn := encB) (encOut := encIdxEdge) (1, 1)) hstep
    (invariant := fun p _ st => st.1 ≤ edLNat p.1.2.sum + 1 ∧ st.2 ≤ edLNat p.1.2.sum + 1)
    (hbase := fun _ => ⟨by omega, by omega⟩)
    (hpreserve := fun p consumed st ij hpref hinv => by
      dsimp only [id_eq]
      split_ifs
      · have hmem : ij ∈ ((List.range (edLNat p.1.2.sum)).map fun t => t + 1).flatMap fun i =>
            ((List.range (edLNat p.1.2.sum)).map fun t => t + 1).map fun j => (i, j) :=
          hpref.subset (by simp)
        rcases List.mem_flatMap.mp hmem with ⟨i, hi, h2⟩
        rcases List.mem_map.mp hi with ⟨ti, hti, rfl⟩
        rcases List.mem_map.mp h2 with ⟨j, hj, hEq⟩
        rcases List.mem_map.mp hj with ⟨tj, htj, rfl⟩
        rw [List.mem_range] at hti htj
        rw [← hEq]; exact ⟨by omega, by omega⟩
      · exact hinv)
    (size := fun p => 3 * ((encB p).length + 7) + 1)
    (hsize := PolyBounded.of_forall_le 25 1 fun _ => by ring_nf; omega)
    (hbound := fun p _ st _ hinv => by
      have hA_enc : (encList encNat p.1.2).length ≤ (encB p).length :=
        (length_le_encPair_right encKD (encList encNat) p.1).trans
          (length_le_encPair_left encKDA encPQS p)
      have hL_le := edLNat_sum_le_enc p.1.2
      change (encPair encUnary encUnary st).length ≤ _
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      omega)).1
  have hfun : (fun p : ((ℕ × List (List (Option ℕ))) × List ℕ) × ((ℕ × ℕ) × ℕ) =>
      edWinningScale p.1.1.1 p.1.1.2 p.1.2 p.2.1.1 p.2.1.2 p.2.2) =
      fun p => (((List.range (edLNat p.1.2.sum)).map fun t => t + 1).flatMap fun i =>
        ((List.range (edLNat p.1.2.sum)).map fun t => t + 1).map fun j => (i, j)).foldl
        (fun best ij =>
          if decide (edSubsetMass p.1.2
                (edScaleClass p.1.1.1 p.1.1.2 p.1.2 p.2.1.1 p.2.1.2 p.2.2 best.1 best.2) <
              edSubsetMass p.1.2
                (edScaleClass p.1.1.1 p.1.1.2 p.1.2 p.2.1.1 p.2.1.2 p.2.2 ij.1 ij.2))
          then ij else best) (1, 1) := funext fun _ => rfl
  rw [hfun]; exact hfold

theorem computableInPolyTime_edPackingNet :
    ComputableInPolyTime
      (fun p : (List (List (Option ℕ)) × (ℕ × ℕ)) × List ℕ =>
        edPackingNet p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encDmat (encPair encNat encNat)) encIdxList) encIdxList := by
  let encPar := encPair encDmat (encPair encNat encNat)
  let encP := encPair encPar encIdxList
  let encS := encPair (encPair encPar encIdxList) encUnary
  have hpar := (ComputableInPolyTime.fst encPar encIdxList).comp'
    (ComputableInPolyTime.fst (encPair encPar encIdxList) encUnary)
  have hacc := (ComputableInPolyTime.snd encPar encIdxList).comp'
    (ComputableInPolyTime.fst (encPair encPar encIdxList) encUnary)
  have hx := ComputableInPolyTime.snd (encPair encPar encIdxList) encUnary
  have hq1 := ComputableInPolyTime.fst encS encUnary
  have hpred := computableInPolyTime_edInBall.comp'
    ((hpar.comp' hq1).prod ((ComputableInPolyTime.snd encS encUnary).prod (hx.comp' hq1)))
  have hany := ComputableInPolyTime.anyWithInput (encA := encUnary)
    (test := fun (s : ((List (List (Option ℕ)) × (ℕ × ℕ)) × List ℕ) × ℕ) (y : ℕ) =>
      edInBall s.1.1.1 s.1.1.2.1 s.1.1.2.2 y s.2) hacc hpred
  have hsing := (ComputableInPolyTime.cons encUnary).comp'
    (hx.prod (ComputableInPolyTime.const (encIn := encS) (encOut := encIdxList) []))
  have happ := (ComputableInPolyTime.listAppend encUnary).comp' (hacc.prod hsing)
  have hstep := hany.ite hacc happ
  have hfold := (ComputableInPolyTime.foldlWith_spec
    (encIn := encP) (encA := encUnary) (encB := encIdxList)
    (encL := encIdxList) (encP := encPar)
    (par := fun p => p.1) (list := fun p => p.2) (init := fun _ => [])
    (step := fun par acc x =>
      if acc.any fun y => edInBall par.1 par.2.1 par.2.2 y x then acc else acc ++ [x])
    (ComputableInPolyTime.fst encPar encIdxList) (ComputableInPolyTime.snd encPar encIdxList)
    (ComputableInPolyTime.const (encIn := encP) (encOut := encIdxList) []) hstep
    (invariant := fun _ consumed acc => acc.Sublist consumed)
    (hbase := fun _ => List.Sublist.slnil)
    (hpreserve := fun _ consumed acc x _ hinv => by
      split_ifs
      · exact hinv.trans (List.sublist_append_left consumed [x])
      · exact hinv.append (List.Sublist.refl [x]))
    (size := fun p => (encP p).length + 1)
    (hsize := PolyBounded.of_forall_le 1 1 fun _ => by ring_nf; omega)
    (hbound := fun p consumed acc hpref hinv => by
      have hsub : acc.Sublist p.2 := hinv.trans hpref.sublist
      have h1 := length_encList_sublist encUnary hsub
      have h2 := length_le_encPair_right encPar encIdxList p
      change (encList encUnary acc).length ≤ (encPair encPar (encList encUnary) p).length + 1
      change (encList encUnary p.2).length ≤ (encPair encPar (encList encUnary) p).length at h2
      omega)).1
  have hfun : (fun p : (List (List (Option ℕ)) × (ℕ × ℕ)) × List ℕ =>
      edPackingNet p.1.1 p.1.2.1 p.1.2.2 p.2) =
      fun p => p.2.foldl (fun acc x =>
        if acc.any fun y => edInBall p.1.1 p.1.2.1 p.1.2.2 y x then acc else acc ++ [x]) [] :=
    funext fun _ => rfl
  rw [hfun]; exact hfold

theorem computableInPolyTime_edCarveOneBall :
    ComputableInPolyTime
      (fun p : (((List (ℕ × ℕ) × List ℕ) × List (List (Option ℕ))) ×
          ((ℕ × ℕ) × (ℕ × ℕ))) × (List ℕ × ℕ) =>
        edCarveOneBall p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2.1 p.1.2.2.2
          p.2.1 p.2.2)
      (encPair (encPair (encPair (encPair (encList encIdxEdge) (encList encNat)) encDmat)
        (encPair (encPair encNat encNat) (encPair encNat encUnary)))
        (encPair encIdxList encUnary))
      encIdxList := by
  let encEL := encPair (encList encIdxEdge) (encList encNat)
  let encELD := encPair encEL encDmat
  let encRSLn := encPair (encPair encNat encNat) (encPair encNat encUnary)
  let encC := encPair encELD encRSLn
  let encUv := encPair encIdxList encUnary
  let encP := encPair encC encUv
  let encQ := encPair encP encUnary
  have h1 := ComputableInPolyTime.fst encC encUv
  have h2 := ComputableInPolyTime.snd encC encUv
  have hEL := (ComputableInPolyTime.fst encEL encDmat).comp'
    ((ComputableInPolyTime.fst encELD encRSLn).comp' h1)
  have hDmat := (ComputableInPolyTime.snd encEL encDmat).comp'
    ((ComputableInPolyTime.fst encELD encRSLn).comp' h1)
  have hRSLn := (ComputableInPolyTime.snd encELD encRSLn).comp' h1
  have hRnum := (ComputableInPolyTime.fst encNat encNat).comp'
    ((ComputableInPolyTime.fst (encPair encNat encNat) (encPair encNat encUnary)).comp' hRSLn)
  have hRden := (ComputableInPolyTime.snd encNat encNat).comp'
    ((ComputableInPolyTime.fst (encPair encNat encNat) (encPair encNat encUnary)).comp' hRSLn)
  have hSL := (ComputableInPolyTime.fst encNat encUnary).comp'
    ((ComputableInPolyTime.snd (encPair encNat encNat) (encPair encNat encUnary)).comp' hRSLn)
  have hnNet := (ComputableInPolyTime.snd encNat encUnary).comp'
    ((ComputableInPolyTime.snd (encPair encNat encNat) (encPair encNat encUnary)).comp' hRSLn)
  have hU := (ComputableInPolyTime.fst encIdxList encUnary).comp' h2
  have hv := (ComputableInPolyTime.snd encIdxList encUnary).comp' h2
  have hq1 := ComputableInPolyTime.fst encP encUnary
  have hpred_S0 := computableInPolyTime_edInBall.comp'
    (((hDmat.comp' hq1).prod
        ((ComputableInPolyTime.binary_mul' (hRnum.comp' hq1) (hSL.comp' hq1)).prod
          (hRden.comp' hq1))).prod
      ((hv.comp' hq1).prod (ComputableInPolyTime.snd encP encUnary)))
  have hS0 := ComputableInPolyTime.filterWithInput (encA := encUnary)
    (test := fun (p : (((List (ℕ × ℕ) × List ℕ) × List (List (Option ℕ))) ×
        ((ℕ × ℕ) × (ℕ × ℕ))) × (List ℕ × ℕ)) (u : ℕ) =>
      edInBall p.1.1.2 (p.1.2.1.1 * p.1.2.2.1) p.1.2.1.2 p.2.2 u) hU hpred_S0
  -- Filter candidate endpoints `w ∈ U` with `R < d(v, w) < 2 R`.
  have hrow_q := ComputableInPolyTime.listGetDWithInput (hDmat.comp' hq1) (hv.comp' hq1)
    ([] : List (Option ℕ))
  have hopt_q := ComputableInPolyTime.listGetDWithInput hrow_q
    (ComputableInPolyTime.snd encP encUnary) (none : Option ℕ)
  let encRN := encPair encQ encNat
  have hr1 := (ComputableInPolyTime.fst encP encUnary).comp' (ComputableInPolyTime.fst encQ encNat)
  have hdw := ComputableInPolyTime.snd encQ encNat
  have hRN := hRnum.comp' hr1
  have hRD := hRden.comp' hr1
  have hSLr := hSL.comp' hr1
  have hRS := ComputableInPolyTime.binary_mul' hRN hSLr
  have hRDdw := ComputableInPolyTime.binary_mul' hRD hdw
  have h2RS := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.const (encIn := encRN) (encOut := encNat) (2 : ℕ)) hRN) hSLr
  have hf_w := ComputableInPolyTime.bool_and.comp'
    ((ComputableInPolyTime.binary_lt' hRS hRDdw).prod
      (ComputableInPolyTime.binary_lt' hRDdw h2RS))
  have hmap_w := ComputableInPolyTime.optionMapWithInput
    (encA := encQ) (encB := encNat) (encC := encBool)
    (f := fun (q : ((((List (ℕ × ℕ) × List ℕ) × List (List (Option ℕ))) ×
        ((ℕ × ℕ) × (ℕ × ℕ))) × (List ℕ × ℕ)) × ℕ) (dw : ℕ) =>
      decide (q.1.1.2.1.1 * q.1.1.2.2.1 < q.1.1.2.1.2 * dw) &&
        decide (q.1.1.2.1.2 * dw < 2 * q.1.1.2.1.1 * q.1.1.2.2.1)) hopt_q hf_w
  have hpred_w := ComputableInPolyTime.optionGetDWithInput hmap_w
    (ComputableInPolyTime.const (encIn := encQ) (encOut := encBool) false)
  have hfiltW := ComputableInPolyTime.filterWithInput (encA := encUnary)
    (test := fun (p : (((List (ℕ × ℕ) × List ℕ) × List (List (Option ℕ))) ×
        ((ℕ × ℕ) × (ℕ × ℕ))) × (List ℕ × ℕ)) (w : ℕ) =>
      (((p.1.1.2.getD p.2.2 []).getD w none).map fun dw =>
        decide (p.1.2.1.1 * p.1.2.2.1 < p.1.2.1.2 * dw) &&
          decide (p.1.2.1.2 * dw < 2 * p.1.2.1.1 * p.1.2.2.1)).getD false) hU hpred_w
  -- Map each `w` to `{u ∈ U | d(v, u) ≤ dw}`.
  let encRU := encPair encQ encUnary
  have hUq := hU.comp' hq1
  have hrq := ComputableInPolyTime.fst encQ encUnary
  have hP_r := hq1.comp' hrq
  have hw_r := (ComputableInPolyTime.snd encP encUnary).comp' hrq
  have hu_r := ComputableInPolyTime.snd encQ encUnary
  have hrow_r := ComputableInPolyTime.listGetDWithInput (hDmat.comp' hP_r) (hv.comp' hP_r)
    ([] : List (Option ℕ))
  have hdw_r := ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.listGetDWithInput hrow_r hw_r (none : Option ℕ))
    (ComputableInPolyTime.const (encIn := encRU) (encOut := encNat) (0 : ℕ))
  have hopt_u := ComputableInPolyTime.listGetDWithInput hrow_r hu_r (none : Option ℕ)
  have hle_du := ComputableInPolyTime.binary_le' (ComputableInPolyTime.snd encRU encNat)
    (hdw_r.comp' (ComputableInPolyTime.fst encRU encNat))
  have hmap_u := ComputableInPolyTime.optionMapWithInput
    (encA := encRU) (encB := encNat) (encC := encBool)
    (f := fun (r : (((((List (ℕ × ℕ) × List ℕ) × List (List (Option ℕ))) ×
        ((ℕ × ℕ) × (ℕ × ℕ))) × (List ℕ × ℕ)) × ℕ) × ℕ) (d : ℕ) =>
      decide (d ≤ ((r.1.1.1.1.2.getD r.1.1.2.2 []).getD r.1.2 none).getD 0)) hopt_u hle_du
  have hpred_u := ComputableInPolyTime.optionGetDWithInput hmap_u
    (ComputableInPolyTime.const (encIn := encRU) (encOut := encBool) false)
  have hballW := ComputableInPolyTime.filterWithInput (encA := encUnary)
    (test := fun (q : ((((List (ℕ × ℕ) × List ℕ) × List (List (Option ℕ))) ×
        ((ℕ × ℕ) × (ℕ × ℕ))) × (List ℕ × ℕ)) × ℕ) (u : ℕ) =>
      let dw := ((q.1.1.1.2.getD q.1.2.2 []).getD q.2 none).getD 0
      (((q.1.1.1.2.getD q.1.2.2 []).getD u none).map fun d => decide (d ≤ dw)).getD false)
    hUq hpred_u
  have hcands := ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encIdxList)
    (f := fun (p : (((List (ℕ × ℕ) × List ℕ) × List (List (Option ℕ))) ×
        ((ℕ × ℕ) × (ℕ × ℕ))) × (List ℕ × ℕ)) (w : ℕ) =>
      let dw := ((p.1.1.2.getD p.2.2 []).getD w none).getD 0
      p.2.1.filter fun u =>
        (((p.1.1.2.getD p.2.2 []).getD u none).map fun d => decide (d ≤ dw)).getD false)
    hfiltW hballW
  -- Fold over candidate balls choosing minimum ratio `cS / dS`.
  let encELU := encPair encEL encIdxList
  let encPar := encPair encELU (encPair encNat encUnary)
  have hpar := (hEL.prod hU).prod (hSL.prod hnNet)
  have hs1 := ComputableInPolyTime.fst (encPair encPar encIdxList) encIdxList
  have hS := ComputableInPolyTime.snd (encPair encPar encIdxList) encIdxList
  have hpar_s := (ComputableInPolyTime.fst encPar encIdxList).comp' hs1
  have hB := (ComputableInPolyTime.snd encPar encIdxList).comp' hs1
  have hELU := (ComputableInPolyTime.fst encELU (encPair encNat encUnary)).comp' hpar_s
  have hEL_s := (ComputableInPolyTime.fst encEL encIdxList).comp' hELU
  have hE_s := (ComputableInPolyTime.fst (encList encIdxEdge) (encList encNat)).comp' hEL_s
  have hU_s := (ComputableInPolyTime.snd encEL encIdxList).comp' hELU
  have hSL_s := (ComputableInPolyTime.fst encNat encUnary).comp'
    ((ComputableInPolyTime.snd encELU (encPair encNat encUnary)).comp' hpar_s)
  have hn_s := ComputableInPolyTime.unary_to_binary.comp'
    ((ComputableInPolyTime.snd encNat encUnary).comp'
      ((ComputableInPolyTime.snd encELU (encPair encNat encUnary)).comp' hpar_s))
  have hcS := ComputableInPolyTime.unary_to_binary.comp'
    (computableInPolyTime_edRemCutSize.comp' ((hE_s.prod hU_s).prod hS))
  have hcB := ComputableInPolyTime.unary_to_binary.comp'
    (computableInPolyTime_edRemCutSize.comp' ((hE_s.prod hU_s).prod hB))
  have htS := computableInPolyTime_edTouchWeightInt.comp' (hELU.prod hS)
  have htB := computableInPolyTime_edTouchWeightInt.comp' (hELU.prod hB)
  have hdS := ComputableInPolyTime.binary_add' hSL_s (ComputableInPolyTime.binary_mul' hn_s htS)
  have hdB := ComputableInPolyTime.binary_add' hSL_s (ComputableInPolyTime.binary_mul' hn_s htB)
  have hlt := ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.binary_mul' hcS hdB) (ComputableInPolyTime.binary_mul' hcB hdS)
  have hstep := hlt.ite hS hB
  have hfold := (ComputableInPolyTime.foldlWith_spec
    (encIn := encP) (encA := encIdxList) (encB := encIdxList)
    (encL := encList encIdxList) (encP := encPar)
    (par := fun p => ((p.1.1.1, p.2.1), (p.1.2.2.1, p.1.2.2.2)))
    (list := fun p => (p.2.1.filter fun w =>
      (((p.1.1.2.getD p.2.2 []).getD w none).map fun dw =>
        decide (p.1.2.1.1 * p.1.2.2.1 < p.1.2.1.2 * dw) &&
          decide (p.1.2.1.2 * dw < 2 * p.1.2.1.1 * p.1.2.2.1)).getD false).map fun w =>
      let dw := ((p.1.1.2.getD p.2.2 []).getD w none).getD 0
      p.2.1.filter fun u =>
        (((p.1.1.2.getD p.2.2 []).getD u none).map fun d => decide (d ≤ dw)).getD false)
    (init := fun p => p.2.1.filter fun u => edInBall p.1.1.2 (p.1.2.1.1 * p.1.2.2.1)
      p.1.2.1.2 p.2.2 u)
    (step := fun par best S =>
      let cS := edRemCutSize par.1.1.1 par.1.2 S
      let dS := par.2.1 + par.2.2 * edTouchWeightInt par.1.1.1 par.1.1.2 par.1.2 S
      let cB := edRemCutSize par.1.1.1 par.1.2 best
      let dB := par.2.1 + par.2.2 * edTouchWeightInt par.1.1.1 par.1.1.2 par.1.2 best
      if decide (cS * dB < cB * dS) then S else best)
    hpar hcands hS0 hstep
    (invariant := fun p _ best => best.Sublist p.2.1)
    (hbase := fun _ => List.filter_sublist)
    (hpreserve := fun p consumed best S hpref hinv => by
      dsimp only
      split_ifs
      · have hmem : S ∈ (p.2.1.filter fun w =>
            (((p.1.1.2.getD p.2.2 []).getD w none).map fun dw =>
              decide (p.1.2.1.1 * p.1.2.2.1 < p.1.2.1.2 * dw) &&
                decide (p.1.2.1.2 * dw < 2 * p.1.2.1.1 * p.1.2.2.1)).getD false).map fun w =>
            let dw := ((p.1.1.2.getD p.2.2 []).getD w none).getD 0
            p.2.1.filter fun u =>
              (((p.1.1.2.getD p.2.2 []).getD u none).map fun d => decide (d ≤ dw)).getD false :=
          hpref.subset (by simp)
        rcases List.mem_map.mp hmem with ⟨w, _, rfl⟩
        exact List.filter_sublist
      · exact hinv)
    (size := fun p => (encP p).length + 1)
    (hsize := PolyBounded.of_forall_le 1 1 fun _ => by ring_nf; omega)
    (hbound := fun p _ best _ hinv => by
      have h1 := length_encList_sublist encUnary hinv
      have h2 := (length_le_encPair_left encIdxList encUnary p.2).trans
        (length_le_encPair_right encC encUv p)
      change (encList encUnary best).length ≤ (encP p).length + 1
      change (encList encUnary p.2.1).length ≤ (encP p).length at h2
      omega)).1
  have hfun : (fun p : (((List (ℕ × ℕ) × List ℕ) × List (List (Option ℕ))) ×
      ((ℕ × ℕ) × (ℕ × ℕ))) × (List ℕ × ℕ) =>
      edCarveOneBall p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2.1 p.1.2.2.2
        p.2.1 p.2.2) =
      fun p => ((p.2.1.filter fun w =>
        (((p.1.1.2.getD p.2.2 []).getD w none).map fun dw =>
          decide (p.1.2.1.1 * p.1.2.2.1 < p.1.2.1.2 * dw) &&
            decide (p.1.2.1.2 * dw < 2 * p.1.2.1.1 * p.1.2.2.1)).getD false).map fun w =>
        let dw := ((p.1.1.2.getD p.2.2 []).getD w none).getD 0
        p.2.1.filter fun u =>
          (((p.1.1.2.getD p.2.2 []).getD u none).map fun d => decide (d ≤ dw)).getD false).foldl
        (fun best S =>
          let cS := edRemCutSize p.1.1.1.1 p.2.1 S
          let dS := p.1.2.2.1 + p.1.2.2.2 * edTouchWeightInt p.1.1.1.1 p.1.1.1.2 p.2.1 S
          let cB := edRemCutSize p.1.1.1.1 p.2.1 best
          let dB := p.1.2.2.1 + p.1.2.2.2 * edTouchWeightInt p.1.1.1.1 p.1.1.1.2 p.2.1 best
          if decide (cS * dB < cB * dS) then S else best)
        (p.2.1.filter fun u => edInBall p.1.1.2 (p.1.2.1.1 * p.1.2.2.1) p.1.2.1.2 p.2.2 u) :=
    funext fun _ => rfl
  rw [hfun]; exact hfold

private lemma ed_carve_poly_bound {a k N : ℕ} (ha : a ≤ N) (hk : k ≤ N) :
    2 * (a * (2 * (k * (2 * k + 1)) + 1)) + 1 + k * (2 * k + 1) ≤ 20 * (N + 1) ^ 3 := by
  have h1 : 2 * (a * (2 * (k * (2 * k + 1)) + 1)) + 1 + k * (2 * k + 1) ≤
      2 * (N * (2 * (N * (2 * N + 1)) + 1)) + 1 + N * (2 * N + 1) := by gcongr
  have h2 : 2 * (N * (2 * (N * (2 * N + 1)) + 1)) + 1 + N * (2 * N + 1) ≤
      20 * (N + 1) ^ 3 := by ring_nf; omega
  exact h1.trans h2

theorem computableInPolyTime_edCarveAll :
    ComputableInPolyTime
      (fun p : ((((ℕ × List (ℕ × ℕ)) × List ℕ) × List (List (Option ℕ))) ×
          ((ℕ × ℕ) × ℕ)) × List ℕ =>
        edCarveAll p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2)
      (encPair (encPair (encPair (encPair (encPair encUnary (encList encIdxEdge)) (encList encNat))
        encDmat) (encPair (encPair encNat encNat) encNat)) encIdxList)
      (encPair (encList encIdxList) encIdxList) := by
  let encKE := encPair encUnary (encList encIdxEdge)
  let encKEL := encPair encKE (encList encNat)
  let encKELD := encPair encKEL encDmat
  let encRSL := encPair (encPair encNat encNat) encNat
  let encA := encPair encKELD encRSL
  let encP := encPair encA encIdxList
  let encPar := encPair (encPair (encPair (encList encIdxEdge) (encList encNat)) encDmat)
    (encPair (encPair encNat encNat) (encPair encNat encUnary))
  let encSt := encPair (encList encIdxList) encIdxList
  have h1 := ComputableInPolyTime.fst encA encIdxList
  have hN := ComputableInPolyTime.snd encA encIdxList
  have hkE := (ComputableInPolyTime.fst encKE (encList encNat)).comp'
    ((ComputableInPolyTime.fst encKEL encDmat).comp'
      ((ComputableInPolyTime.fst encKELD encRSL).comp' h1))
  have hk := (ComputableInPolyTime.fst encUnary (encList encIdxEdge)).comp' hkE
  have hE := (ComputableInPolyTime.snd encUnary (encList encIdxEdge)).comp' hkE
  have hL := (ComputableInPolyTime.snd encKE (encList encNat)).comp'
    ((ComputableInPolyTime.fst encKEL encDmat).comp'
      ((ComputableInPolyTime.fst encKELD encRSL).comp' h1))
  have hDmat := (ComputableInPolyTime.snd encKEL encDmat).comp'
    ((ComputableInPolyTime.fst encKELD encRSL).comp' h1)
  have hRSL := (ComputableInPolyTime.snd encKELD encRSL).comp' h1
  have hR := (ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp' hRSL
  have hSL := (ComputableInPolyTime.snd (encPair encNat encNat) encNat).comp' hRSL
  have hnNet := (ComputableInPolyTime.length_list encUnary).comp' hN
  have hpar := ((hE.prod hL).prod hDmat).prod (hR.prod (hSL.prod hnNet))
  have hinit := (ComputableInPolyTime.const (encIn := encP) (encOut := encList encIdxList) []).prod
    (ComputableInPolyTime.range.comp' hk)
  let encS := encPair (encPair encPar encSt) encUnary
  let encT := encPair encS encIdxList
  have hs1 := ComputableInPolyTime.fst (encPair encPar encSt) encUnary
  have hv := ComputableInPolyTime.snd (encPair encPar encSt) encUnary
  have hpar_s := (ComputableInPolyTime.fst encPar encSt).comp' hs1
  have hst := (ComputableInPolyTime.snd encPar encSt).comp' hs1
  have hCs := (ComputableInPolyTime.fst (encList encIdxList) encIdxList).comp' hst
  have hU := (ComputableInPolyTime.snd (encList encIdxList) encIdxList).comp' hst
  have hC := computableInPolyTime_edCarveOneBall.comp' (hpar_s.prod (hU.prod hv))
  have hUt := hU.comp' (ComputableInPolyTime.fst encS encIdxList)
  have hpred_U := ComputableInPolyTime.bool_not.comp'
    (computableInPolyTime_edListMem.comp'
      (((ComputableInPolyTime.snd encS encIdxList).comp'
          (ComputableInPolyTime.fst encT encUnary)).prod
        (ComputableInPolyTime.snd encT encUnary)))
  have hU'_t := ComputableInPolyTime.filterWithInput (encA := encUnary)
    (test := fun (t : (((((List (ℕ × ℕ) × List ℕ) × List (List (Option ℕ))) ×
        ((ℕ × ℕ) × (ℕ × ℕ))) × (List (List ℕ) × List ℕ)) × ℕ) × List ℕ) (u : ℕ) =>
      !edListMem t.2 u) hUt hpred_U
  have hU' := hU'_t.comp' ((ComputableInPolyTime.id' (encIn := encS)).prod hC)
  dsimp only at hU'
  have hsing := (ComputableInPolyTime.cons encIdxList).comp'
    (hC.prod (ComputableInPolyTime.const (encIn := encS) (encOut := encList encIdxList) []))
  have hCs' := (ComputableInPolyTime.listAppend encIdxList).comp' (hCs.prod hsing)
  dsimp only at hCs'
  have hstep := hCs'.prod hU'
  have hfold := (ComputableInPolyTime.foldlWith_spec
    (encIn := encP) (encA := encUnary) (encB := encSt)
    (encL := encIdxList) (encP := encPar)
    (par := fun p => (((p.1.1.1.1.2, p.1.1.1.2), p.1.1.2),
      ((p.1.2.1.1, p.1.2.1.2), (p.1.2.2, p.2.length))))
    (list := fun p => p.2)
    (init := fun p => ([], List.range p.1.1.1.1.1))
    (step := fun par st v =>
      let C := edCarveOneBall par.1.1.1 par.1.1.2 par.1.2 par.2.1.1 par.2.1.2 par.2.2.1 par.2.2.2
        st.2 v
      let U' := st.2.filter fun u => !edListMem C u
      (st.1 ++ [C], U'))
    hpar hN hinit hstep
    (invariant := fun p consumed st =>
      st.1.length = consumed.length ∧
      st.2.length ≤ p.1.1.1.1.1 ∧
      (∀ u ∈ st.2, u < p.1.1.1.1.1) ∧
      (∀ C ∈ st.1, C.length ≤ p.1.1.1.1.1 ∧ ∀ u ∈ C, u < p.1.1.1.1.1))
    (hbase := fun _ => ⟨rfl, by simp, fun u hu => List.mem_range.mp hu, fun _ h => by simp at h⟩)
    (hpreserve := fun p consumed st v _ hinv => by
      obtain ⟨hlen, hUlen, hUlt, hCs⟩ := hinv
      dsimp only
      set C := edCarveOneBall p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2
        p.2.length st.2 v
      have hCsub : C.Sublist st.2 := edCarveOneBall_sublist ..
      refine ⟨by simp [hlen], (List.length_filter_le _ _).trans hUlen,
        fun u hu => hUlt u (List.mem_filter.mp hu).1, fun D hD => ?_⟩
      rcases List.mem_append.mp hD with h | h
      · exact hCs D h
      · rw [List.mem_singleton] at h; subst h
        exact ⟨hCsub.length_le.trans hUlen, fun u hu => hUlt u (hCsub.subset hu)⟩)
    (size := fun p => 20 * ((encP p).length + 1) ^ 3)
    (hsize := PolyBounded.of_forall_le 20 3 fun _ => le_rfl)
    (hbound := fun p consumed st hpref hinv => by
      obtain ⟨hlen, hUlen, hUlt, hCs⟩ := hinv
      have hk_le : p.1.1.1.1.1 ≤ (encP p).length := by
        have h := (((((length_le_encPair_left encUnary (encList encIdxEdge) p.1.1.1.1).trans
          (length_le_encPair_left encKE (encList encNat) p.1.1.1)).trans
          (length_le_encPair_left encKEL encDmat p.1.1)).trans
          (length_le_encPair_left encKELD encRSL p.1)).trans
          (length_le_encPair_left encA encIdxList p))
        simpa only [encUnary_apply, List.length_replicate] using h
      have hn_le : p.2.length ≤ (encP p).length :=
        (SizedListEncoding.length_le (encA := encUnary) (encL := encIdxList) p.2).trans
          (length_le_encPair_right encA encIdxList p)
      have ha_le : st.1.length ≤ (encP p).length := by
        have := hpref.length_le; omega
      have hU_enc : (encIdxList st.2).length ≤ p.1.1.1.1.1 * (2 * p.1.1.1.1.1 + 1) := by
        have h1 := length_encList_le encUnary st.2 (b := p.1.1.1.1.1) (fun u hu => by
          simp only [encUnary_apply, List.length_replicate]; exact (hUlt u hu).le)
        exact h1.trans (Nat.mul_le_mul_right _ hUlen)
      have hCs_enc : (encList encIdxList st.1).length ≤
          st.1.length * (2 * (p.1.1.1.1.1 * (2 * p.1.1.1.1.1 + 1)) + 1) := by
        apply length_encList_le encIdxList st.1
        intro C hC
        obtain ⟨hClen, hClt⟩ := hCs C hC
        have h1 := length_encList_le encUnary C (b := p.1.1.1.1.1) (fun u hu => by
          simp only [encUnary_apply, List.length_replicate]; exact (hClt u hu).le)
        exact h1.trans (Nat.mul_le_mul_right _ hClen)
      have hst_len : (encSt st).length = 2 * (encList encIdxList st.1).length + 1 +
          (encIdxList st.2).length := length_encPair st
      have hpoly := ed_carve_poly_bound ha_le hk_le
      omega)).1
  have hfun : (fun p : ((((ℕ × List (ℕ × ℕ)) × List ℕ) × List (List (Option ℕ))) ×
      ((ℕ × ℕ) × ℕ)) × List ℕ =>
      edCarveAll p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2) =
      fun p => p.2.foldl (fun st v =>
        let C := edCarveOneBall p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2
          p.2.length st.2 v
        let U' := st.2.filter fun u => !edListMem C u
        (st.1 ++ [C], U')) ([], List.range p.1.1.1.1.1) := funext fun _ => rfl
  rw [hfun]; exact hfold

end ScaleAndCarvePolyTime

end Papers.arxiv_2602_15015
