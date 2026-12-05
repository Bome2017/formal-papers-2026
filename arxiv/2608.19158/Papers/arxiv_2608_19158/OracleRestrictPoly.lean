module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19158.OracleRestrictCore

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# Polynomial-Time Uniformity of `restrictCircuit`

This module proves that the polylogarithmic-depth oracle-restriction compiler `restrictCircuit C π`
is polynomial-time computable in `(C, π)` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), supporting the polynomial-time algorithmic regularity lemmas
(`cor:algorithmic_regularity_lemma` and `claim:QNC-regularity`).

## Main results

* `Papers.arxiv_2608_19158.computableInPolyTime_restrictCircuit`.
-/

public section

open Cslib Cslib.Quantum Cslib.BitString Turing.MultiTapeTM

namespace Papers.arxiv_2608_19158

private def rLk (K : ℕ) : ℕ := Nat.clog 2 K
private def rPk (K : ℕ) : ℕ := cappedPow2 (2 * K + 2) (rLk K)
private def rLm (m : ℕ) : ℕ := Nat.clog 2 (m + 1)
private def rPm (m : ℕ) : ℕ := cappedPow2 (2 * (m + 1) + 2) (rLm m)
private def rLm2 (m : ℕ) : ℕ := Nat.clog 2 (m + 2)
private def rPm2 (m : ℕ) : ℕ := cappedPow2 (2 * (m + 2) + 2) (rLm2 m)
private def rOffEq (m K : ℕ) : ℕ := (m + 1) * rPk K
private def rOffAnd (m K : ℕ) : ℕ := rOffEq m K + K * rPm m
private def rAndSz (m : ℕ) : ℕ := max (rLm m) 1 * rPm m
private def rOffHitIn (m K : ℕ) : ℕ := rOffAnd m K + K * rAndSz m
private def rOffValIn (m K : ℕ) : ℕ := rOffHitIn m K + rPk K
private def rOffXorHit (m K : ℕ) : ℕ := rOffValIn m K + rPk K
private def rXorSz (K : ℕ) : ℕ := max (rLk K) 1 * rPk K
private def rOffXorVal (m K : ℕ) : ℕ := rOffXorHit m K + rXorSz K
private def rXorD (K : ℕ) : ℕ := if rLk K = 0 then 1 else 2 * rLk K
private def rNotHitW (m K base : ℕ) : ℕ := base + rOffXorVal m K + rXorSz K
private def rMaskFanBase (m K base : ℕ) : ℕ := rNotHitW m K base + 1
private def rQsMaskBase (m K base : ℕ) : ℕ := rMaskFanBase m K base + rPm2 m
private def rKickW (m K base : ℕ) : ℕ := rQsMaskBase m K base + (m + 2)

@[fun_prop]
private lemma pt_rLk : ComputableInPolyTime rLk encUnary encUnary :=
  computableInPolyTime_clog2

@[fun_prop]
private lemma pt_rPk : ComputableInPolyTime rPk encUnary encUnary := by
  unfold rPk
  exact computableInPolyTime_cappedPow2.comp
    ((by fun_prop : ComputableInPolyTime (fun K ↦ 2 * K + 2) encUnary encUnary).prod pt_rLk)

@[fun_prop]
private lemma pt_rLm : ComputableInPolyTime rLm encUnary encUnary :=
  computableInPolyTime_clog2.comp (by fun_prop)

@[fun_prop]
private lemma pt_rPm : ComputableInPolyTime rPm encUnary encUnary := by
  unfold rPm
  exact computableInPolyTime_cappedPow2.comp
    ((by fun_prop : ComputableInPolyTime (fun m ↦ 2 * (m + 1) + 2) encUnary encUnary).prod pt_rLm)

@[fun_prop]
private lemma pt_rLm2 : ComputableInPolyTime rLm2 encUnary encUnary :=
  computableInPolyTime_clog2.comp (by fun_prop)

@[fun_prop]
private lemma pt_rPm2 : ComputableInPolyTime rPm2 encUnary encUnary := by
  unfold rPm2
  exact computableInPolyTime_cappedPow2.comp
    ((by fun_prop : ComputableInPolyTime (fun m ↦ 2 * (m + 2) + 2) encUnary encUnary).prod pt_rLm2)

private lemma pt_rOffEq :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ rOffEq p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold rOffEq; fun_prop

private lemma pt_rOffAnd :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ rOffAnd p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have := pt_rOffEq
  unfold rOffAnd; fun_prop

@[fun_prop]
private lemma pt_rAndSz : ComputableInPolyTime rAndSz encUnary encUnary := by
  unfold rAndSz; fun_prop

private lemma pt_rOffHitIn :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ rOffHitIn p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have := pt_rOffAnd
  unfold rOffHitIn; fun_prop

private lemma pt_rOffValIn :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ rOffValIn p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have := pt_rOffHitIn
  unfold rOffValIn; fun_prop

private lemma pt_rOffXorHit :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ rOffXorHit p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have := pt_rOffValIn
  unfold rOffXorHit; fun_prop

@[fun_prop]
private lemma pt_rXorSz : ComputableInPolyTime rXorSz encUnary encUnary := by
  unfold rXorSz; fun_prop

private lemma pt_rOffXorVal :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ rOffXorVal p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have := pt_rOffXorHit
  unfold rOffXorVal; fun_prop

@[fun_prop]
private lemma pt_rXorD : ComputableInPolyTime rXorD encUnary encUnary := by
  have hc : ComputableInPolyTime (fun K ↦ decide (rLk K = 0)) encUnary encBool := by fun_prop
  have heq : rXorD = fun K ↦ if decide (rLk K = 0) then 1 else 2 * rLk K := by
    funext K; simp [rXorD]
  rw [heq]
  exact ComputableInPolyTime.ite' hc (ComputableInPolyTime.const 1) (by fun_prop)

private lemma pt_binTreeOutWire {α : Type} {enc : α ↪ List Bool} {ancBase stride L : α → ℕ}
    (ha : ComputableInPolyTime ancBase enc encUnary)
    (hs : ComputableInPolyTime stride enc encUnary)
    (hL : ComputableInPolyTime L enc encUnary) :
    ComputableInPolyTime (fun a ↦ binTreeOutWire (ancBase a) (stride a) (L a)) enc encUnary := by
  have hc : ComputableInPolyTime (fun a ↦ decide (L a = 0)) enc encBool := by fun_prop
  have heq : (fun a ↦ binTreeOutWire (ancBase a) (stride a) (L a)) =
      fun a ↦ if decide (L a = 0) then ancBase a else ancBase a + (L a - 1) * stride a := by
    funext a; simp [binTreeOutWire_eq]
  rw [heq]
  exact ComputableInPolyTime.ite' hc ha (by fun_prop)

private lemma pt_queryBitsOfWord :
    ComputableInPolyTime (fun p : ℕ × List Bool ↦ queryBitsOfWord p.1 p.2)
      (encPair encUnary encBits) (encList encBool) := by
  have hwL : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.2)
      (encPair encUnary encBits) (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp ComputableInPolyTime.id'.snd'
  have hrep : ComputableInPolyTime
      (fun p : ℕ × List Bool ↦ List.replicate (p.1 - p.2.length) false)
      (encPair encUnary encBits) (encList encBool) :=
    ComputableInPolyTime.replicate (by fun_prop) (ComputableInPolyTime.const false)
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' hwL (ComputableInPolyTime.const [true])) hrep

private lemma pt_restrictSlotStride :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ restrictSlotStride p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have heq : (fun p : ℕ × ℕ ↦ restrictSlotStride p.1 p.2) =
      fun p ↦ rOffXorVal p.1 p.2 + rXorSz p.2 + 1 + rPm2 p.1 + (p.1 + 2) + 1 := by
    funext ⟨m, K⟩
    simp only [restrictSlotStride_eq, rOffXorVal, rOffXorHit, rOffValIn, rOffHitIn, rOffAnd, rOffEq,
      rAndSz, rXorSz, rPk, rLk, rPm, rLm, rPm2, rLm2]
  rw [heq]
  have := pt_rOffXorVal
  fun_prop

private lemma pt_restrictOffQsMask :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ restrictOffQsMask p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have heq : (fun p : ℕ × ℕ ↦ restrictOffQsMask p.1 p.2) =
      fun p ↦ rOffXorVal p.1 p.2 + rXorSz p.2 + 1 + rPm2 p.1 := by
    funext ⟨m, K⟩
    simp only [restrictOffQsMask_eq, rOffXorVal, rOffXorHit, rOffValIn, rOffHitIn, rOffAnd, rOffEq,
      rAndSz, rXorSz, rPk, rLk, rPm, rLm, rPm2, rLm2]
  rw [heq]
  have := pt_rOffXorVal
  fun_prop

private lemma pt_restrictSlotPreDepth :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ restrictSlotPreDepth p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have heq : (fun p : ℕ × ℕ ↦ restrictSlotPreDepth p.1 p.2) =
      fun p ↦ (rLk p.2 + 1) + 2 + max (rLm p.1) 1 + 2 + rXorD p.2 + 2 + (rLm2 p.1 + 1) + 2 := by
    funext ⟨m, K⟩
    simp only [restrictSlotPreDepth_eq, rLk, rLm, rLm2, rXorD]; rfl
  rw [heq]
  fun_prop

private abbrev SlotPreIn := ℕ × List (List Bool × Bool) × OracleSlot × ℕ

private abbrev encSlotPreIn : SlotPreIn ↪ List Bool :=
  encPair encUnary (encPair (encList (encPair encBits encBool)) (encPair encOracleSlot encUnary))

private def rStageFanQs (p : SlotPreIn) : List (List GateCode) :=
  let m := p.1; let K := p.2.1.length; let s := p.2.2.1; let base := p.2.2.2
  transposeBlocks (rLk K + 1)
    ((List.range (m + 1)).map fun b ↦
      fanOutTreeLayers (2 * K + 2) (s.1.getD b 0) (base + b * rPk K) (rLk K))

private def rStageEqCopy (p : SlotPreIn) : List GateCode :=
  let m := p.1; let K := p.2.1.length; let base := p.2.2.2
  (List.range (K * (m + 1))).map fun idx ↦
    ((false, base + rOffEq m K + (idx / (m + 1)) * rPm m + (idx % (m + 1)),
      [base + (idx % (m + 1)) * rPk K + (idx / (m + 1))]) : GateCode)

private def rStageEqFlip (p : SlotPreIn) : List GateCode :=
  let m := p.1; let πm := p.2.1; let K := πm.length; let base := p.2.2.2
  let Pm := rPm m
  ((List.range (K * Pm)).filter fun idx ↦
    let k := idx / Pm
    let b := idx % Pm
    if b < m + 1 then !(queryBitsOfWord m (πm.getD k ([], false)).1).getD b false else true).map
      fun idx ↦ ((false, base + rOffEq m K + idx, []) : GateCode)

private def rStageAnd (p : SlotPreIn) : List (List GateCode) :=
  let m := p.1; let K := p.2.1.length; let base := p.2.2.2
  transposeBlocks (max (rLm m) 1)
    ((List.range K).map fun k ↦
      andTreeLayers (2 * (m + 1) + 2)
        (base + rOffEq m K + k * rPm m) (base + rOffAnd m K + k * rAndSz m) (rLm m))

private def rStageHitCopy (p : SlotPreIn) : List GateCode :=
  let m := p.1; let K := p.2.1.length; let base := p.2.2.2
  (List.range K).map fun k ↦
    ((false, base + rOffHitIn m K + k,
      [binTreeOutWire (base + rOffAnd m K + k * rAndSz m) (rPm m) (rLm m)]) : GateCode)

private def rStageValCopy (p : SlotPreIn) : List GateCode :=
  let m := p.1; let πm := p.2.1; let K := πm.length; let base := p.2.2.2
  ((List.range K).filter fun k ↦ (πm.getD k ([], false)).2).map fun k ↦
    ((false, base + rOffValIn m K + k,
      [binTreeOutWire (base + rOffAnd m K + k * rAndSz m) (rPm m) (rLm m)]) : GateCode)

private def rStageXor (p : SlotPreIn) : List (List GateCode) :=
  let m := p.1; let K := p.2.1.length; let base := p.2.2.2
  transposeBlocks (rXorD K)
    [ xorTreeLayers (2 * K + 2) (base + rOffHitIn m K) (base + rOffXorHit m K) (rLk K),
      xorTreeLayers (2 * K + 2) (base + rOffValIn m K) (base + rOffXorVal m K) (rLk K) ]

private def rStageNotHit (p : SlotPreIn) : List (List GateCode) :=
  let m := p.1; let K := p.2.1.length; let base := p.2.2.2
  let anyHitW := binTreeOutWire (base + rOffXorHit m K) (rPk K) (rLk K)
  let notHitW := rNotHitW m K base
  [[(false, notHitW, [anyHitW])], [(false, notHitW, [])]]

private def rStageMaskFan (p : SlotPreIn) : List (List GateCode) :=
  let m := p.1; let K := p.2.1.length; let base := p.2.2.2
  fanOutTreeLayers (2 * (m + 2) + 2) (rNotHitW m K base) (rMaskFanBase m K base) (rLm2 m)

private def rStageMaskSlot (p : SlotPreIn) : List GateCode :=
  let m := p.1; let K := p.2.1.length; let s := p.2.2.1; let base := p.2.2.2
  (List.range (m + 2)).map fun b ↦
    ((false, rQsMaskBase m K base + b,
      [if b < m + 1 then s.1.getD b 0 else s.2, rMaskFanBase m K base + b]) : GateCode)

private def rStageKick (p : SlotPreIn) : List GateCode :=
  let m := p.1; let K := p.2.1.length; let s := p.2.2.1; let base := p.2.2.2
  let valOutW := binTreeOutWire (base + rOffXorVal m K) (rPk K) (rLk K)
  [(false, rKickW m K base, [s.2, valOutW])]

private lemma pt_sp_m :
    ComputableInPolyTime (fun p : SlotPreIn ↦ p.1) encSlotPreIn encUnary :=
  ComputableInPolyTime.id'.fst'

private lemma pt_sp_K :
    ComputableInPolyTime (fun p : SlotPreIn ↦ p.2.1.length) encSlotPreIn encUnary :=
  (ComputableInPolyTime.length_list (encPair encBits encBool)).comp
    ComputableInPolyTime.id'.snd'.fst'

private lemma pt_sp_base :
    ComputableInPolyTime (fun p : SlotPreIn ↦ p.2.2.2) encSlotPreIn encUnary :=
  ComputableInPolyTime.id'.snd'.snd'.snd'

private abbrev encSlotPreQ : (SlotPreIn × ℕ) ↪ List Bool :=
  encPair encSlotPreIn encUnary

private lemma pt_sp_q1 :
    ComputableInPolyTime (fun q : SlotPreIn × ℕ ↦ q.1) encSlotPreQ encSlotPreIn :=
  ComputableInPolyTime.id'.fst'

private lemma pt_sp_q2 :
    ComputableInPolyTime (fun q : SlotPreIn × ℕ ↦ q.2) encSlotPreQ encUnary :=
  ComputableInPolyTime.id'.snd'

private lemma pt_rStageFanQs :
    ComputableInPolyTime rStageFanQs encSlotPreIn (encList (encList encGateCode)) := by
  unfold rStageFanQs
  have hm := pt_sp_m; have hK := pt_sp_K
  let encQ := encSlotPreQ; have hq1 := pt_sp_q1; have hq2 := pt_sp_q2
  have hK' := hK.comp hq1
  have hs1 : ComputableInPolyTime (fun q : SlotPreIn × ℕ ↦ q.1.2.2.1.1) encQ (encList encUnary) :=
    hq1.snd'.snd'.fst'.fst'
  have hbase : ComputableInPolyTime (fun q : SlotPreIn × ℕ ↦ q.1.2.2.2) encQ encUnary :=
    hq1.snd'.snd'.snd'
  have hbody : ComputableInPolyTime
      (fun q : SlotPreIn × ℕ ↦ fanOutTreeLayers (2 * q.1.2.1.length + 2) (q.1.2.2.1.1.getD q.2 0)
        (q.1.2.2.2 + q.2 * rPk q.1.2.1.length) (rLk q.1.2.1.length))
      encQ (encList (encList encGateCode)) :=
    computableInPolyTime_fanOutTreeLayers (by fun_prop)
      (ComputableInPolyTime.listGetDWithInput hs1 hq2 0) (by fun_prop) (by fun_prop)
  have hblocks := ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
    ((ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 1)).trans
      ComputableInPolyTime.range)
  exact computableInPolyTime_transposeBlocks (by fun_prop) hblocks

private lemma pt_rStageEqCopy :
    ComputableInPolyTime rStageEqCopy encSlotPreIn (encList encGateCode) := by
  unfold rStageEqCopy
  have hm := pt_sp_m; have hK := pt_sp_K
  let encQ := encSlotPreQ; have hq1 := pt_sp_q1; have hq2 := pt_sp_q2
  have hm' := hm.comp hq1; have hK' := hK.comp hq1; have hbase := pt_sp_base.comp hq1
  have hoff := pt_rOffEq.comp (hm'.prod hK')
  have hdiv : ComputableInPolyTime (fun q : SlotPreIn × ℕ ↦ q.2 / (q.1.1 + 1)) encQ encUnary :=
    ComputableInPolyTime.unary_div' hq2
      (ComputableInPolyTime.unary_add' hm' (ComputableInPolyTime.const 1))
  have hmod : ComputableInPolyTime (fun q : SlotPreIn × ℕ ↦ q.2 % (q.1.1 + 1)) encQ encUnary :=
    ComputableInPolyTime.unary_mod' hq2
      (ComputableInPolyTime.unary_add' hm' (ComputableInPolyTime.const 1))
  have hdst : ComputableInPolyTime (fun q : SlotPreIn × ℕ ↦
      q.1.2.2.2 + rOffEq q.1.1 q.1.2.1.length + (q.2 / (q.1.1 + 1)) * rPm q.1.1 +
        (q.2 % (q.1.1 + 1))) encQ encUnary := by fun_prop
  have hsrc : ComputableInPolyTime (fun q : SlotPreIn × ℕ ↦
      q.1.2.2.2 + (q.2 % (q.1.1 + 1)) * rPk q.1.2.1.length + (q.2 / (q.1.1 + 1)))
      encQ encUnary := by fun_prop
  have hbody : ComputableInPolyTime
      (fun q : SlotPreIn × ℕ ↦
        ((false, q.1.2.2.2 + rOffEq q.1.1 q.1.2.1.length + (q.2 / (q.1.1 + 1)) * rPm q.1.1 +
          (q.2 % (q.1.1 + 1)),
          [q.1.2.2.2 + (q.2 % (q.1.1 + 1)) * rPk q.1.2.1.length + (q.2 / (q.1.1 + 1))]) :
          GateCode)) encQ encGateCode :=
    (ComputableInPolyTime.const false).prod
      (hdst.prod (ComputableInPolyTime.cons' hsrc (ComputableInPolyTime.const [])))
  exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
    ((by fun_prop : ComputableInPolyTime (fun p : SlotPreIn ↦ p.2.1.length * (p.1 + 1))
      encSlotPreIn encUnary).trans ComputableInPolyTime.range)

private lemma pt_rStageEqFlip :
    ComputableInPolyTime rStageEqFlip encSlotPreIn (encList encGateCode) := by
  unfold rStageEqFlip
  have hm : ComputableInPolyTime (fun p : SlotPreIn ↦ p.1) encSlotPreIn encUnary :=
    ComputableInPolyTime.id'.fst'
  have hpi : ComputableInPolyTime (fun p : SlotPreIn ↦ p.2.1) encSlotPreIn
      (encList (encPair encBits encBool)) := ComputableInPolyTime.id'.snd'.fst'
  have hK : ComputableInPolyTime (fun p : SlotPreIn ↦ p.2.1.length) encSlotPreIn encUnary :=
    (ComputableInPolyTime.length_list (encPair encBits encBool)).comp hpi
  let encQ := encSlotPreQ; have hq1 := pt_sp_q1; have hq2 := pt_sp_q2
  have hm' := hm.comp hq1
  have hpi' := hpi.comp hq1
  have hrpm : ComputableInPolyTime (fun q : SlotPreIn × ℕ ↦ rPm q.1.1) encQ encUnary :=
    pt_rPm.comp hm'
  have hflt : ComputableInPolyTime
      (fun p : SlotPreIn ↦ (List.range (p.2.1.length * rPm p.1)).filter fun idx ↦
        let k := idx / rPm p.1
        let b := idx % rPm p.1
        if b < p.1 + 1 then !(queryBitsOfWord p.1 (p.2.1.getD k ([], false)).1).getD b false
        else true)
      encSlotPreIn (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput
      ((by fun_prop : ComputableInPolyTime (fun p : SlotPreIn ↦ p.2.1.length * rPm p.1)
        encSlotPreIn encUnary).trans ComputableInPolyTime.range) ?_
    have hk : ComputableInPolyTime (fun q : SlotPreIn × ℕ ↦ q.2 / rPm q.1.1) encQ encUnary :=
      ComputableInPolyTime.unary_div' hq2 hrpm
    have hb : ComputableInPolyTime (fun q : SlotPreIn × ℕ ↦ q.2 % rPm q.1.1) encQ encUnary :=
      ComputableInPolyTime.unary_mod' hq2 hrpm
    have hw : ComputableInPolyTime
        (fun q : SlotPreIn × ℕ ↦ (q.1.2.1.getD (q.2 / rPm q.1.1) ([], false)).1) encQ encBits :=
      (ComputableInPolyTime.listGetDWithInput hpi' hk ([], false)).fst'
    have hqb := pt_queryBitsOfWord.comp (hm'.prod hw)
    have hbit := ComputableInPolyTime.listGetDWithInput hqb hb false
    have hnot : ComputableInPolyTime
        (fun q : SlotPreIn × ℕ ↦
          !(queryBitsOfWord q.1.1 (q.1.2.1.getD (q.2 / rPm q.1.1) ([], false)).1).getD
            (q.2 % rPm q.1.1) false)
        encQ encBool := ComputableInPolyTime.bool_not.comp hbit
    have hcond : ComputableInPolyTime
        (fun q : SlotPreIn × ℕ ↦ decide (q.2 % rPm q.1.1 < q.1.1 + 1)) encQ encBool := by fun_prop
    have hite := ComputableInPolyTime.ite' hcond hnot (ComputableInPolyTime.const true)
    exact hite.of_enc_eq fun q ↦ by simp
  have hbase : ComputableInPolyTime (fun q : SlotPreIn × ℕ ↦ q.1.2.2.2) encQ encUnary :=
    hq1.snd'.snd'.snd'
  have hoff := pt_rOffEq.comp (hm'.prod (hK.comp hq1))
  have hdst : ComputableInPolyTime (fun q : SlotPreIn × ℕ ↦
      q.1.2.2.2 + rOffEq q.1.1 q.1.2.1.length + q.2) encQ encUnary := by fun_prop
  have hbody : ComputableInPolyTime
      (fun q : SlotPreIn × ℕ ↦
        ((false, q.1.2.2.2 + rOffEq q.1.1 q.1.2.1.length + q.2, []) : GateCode))
      encQ encGateCode :=
    (ComputableInPolyTime.const false).prod (hdst.prod (ComputableInPolyTime.const []))
  exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id' hflt

private lemma pt_rStageAnd :
    ComputableInPolyTime rStageAnd encSlotPreIn (encList (encList encGateCode)) := by
  unfold rStageAnd
  have hm := pt_sp_m; have hK := pt_sp_K
  let encQ := encSlotPreQ; have hq1 := pt_sp_q1; have hq2 := pt_sp_q2
  have hm' := hm.comp hq1; have hK' := hK.comp hq1; have hbase := pt_sp_base.comp hq1
  have hoffEq := pt_rOffEq.comp (hm'.prod hK')
  have hoffAnd := pt_rOffAnd.comp (hm'.prod hK')
  have hbody : ComputableInPolyTime
      (fun q : SlotPreIn × ℕ ↦ andTreeLayers (2 * (q.1.1 + 1) + 2)
        (q.1.2.2.2 + rOffEq q.1.1 q.1.2.1.length + q.2 * rPm q.1.1)
        (q.1.2.2.2 + rOffAnd q.1.1 q.1.2.1.length + q.2 * rAndSz q.1.1) (rLm q.1.1))
      encQ (encList (encList encGateCode)) :=
    computableInPolyTime_andTreeLayers (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hblocks := ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
    (hK.trans ComputableInPolyTime.range)
  exact computableInPolyTime_transposeBlocks (by fun_prop) hblocks

private lemma pt_rStageHitCopy :
    ComputableInPolyTime rStageHitCopy encSlotPreIn (encList encGateCode) := by
  unfold rStageHitCopy
  have hm := pt_sp_m; have hK := pt_sp_K
  let encQ := encSlotPreQ; have hq1 := pt_sp_q1; have hq2 := pt_sp_q2
  have hm' := hm.comp hq1; have hK' := hK.comp hq1; have hbase := pt_sp_base.comp hq1
  have hoffAnd := pt_rOffAnd.comp (hm'.prod hK')
  have hoffHit := pt_rOffHitIn.comp (hm'.prod hK')
  have hdst : ComputableInPolyTime (fun q : SlotPreIn × ℕ ↦
      q.1.2.2.2 + rOffHitIn q.1.1 q.1.2.1.length + q.2) encQ encUnary := by fun_prop
  have hsrc : ComputableInPolyTime (fun q : SlotPreIn × ℕ ↦
      binTreeOutWire (q.1.2.2.2 + rOffAnd q.1.1 q.1.2.1.length + q.2 * rAndSz q.1.1)
        (rPm q.1.1) (rLm q.1.1)) encQ encUnary :=
    pt_binTreeOutWire (by fun_prop) (by fun_prop) (by fun_prop)
  have hbody : ComputableInPolyTime
      (fun q : SlotPreIn × ℕ ↦
        ((false, q.1.2.2.2 + rOffHitIn q.1.1 q.1.2.1.length + q.2,
          [binTreeOutWire (q.1.2.2.2 + rOffAnd q.1.1 q.1.2.1.length + q.2 * rAndSz q.1.1)
            (rPm q.1.1) (rLm q.1.1)]) : GateCode)) encQ encGateCode :=
    (ComputableInPolyTime.const false).prod
      (hdst.prod (ComputableInPolyTime.cons' hsrc (ComputableInPolyTime.const [])))
  exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
    (hK.trans ComputableInPolyTime.range)

private lemma pt_rStageValCopy :
    ComputableInPolyTime rStageValCopy encSlotPreIn (encList encGateCode) := by
  unfold rStageValCopy
  have hm : ComputableInPolyTime (fun p : SlotPreIn ↦ p.1) encSlotPreIn encUnary :=
    ComputableInPolyTime.id'.fst'
  have hpi : ComputableInPolyTime (fun p : SlotPreIn ↦ p.2.1) encSlotPreIn
      (encList (encPair encBits encBool)) := ComputableInPolyTime.id'.snd'.fst'
  have hK : ComputableInPolyTime (fun p : SlotPreIn ↦ p.2.1.length) encSlotPreIn encUnary :=
    (ComputableInPolyTime.length_list (encPair encBits encBool)).comp hpi
  have hflt : ComputableInPolyTime
      (fun p : SlotPreIn ↦ (List.range p.2.1.length).filter fun k ↦ (p.2.1.getD k ([], false)).2)
      encSlotPreIn (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (hK.trans ComputableInPolyTime.range) ?_
    exact ((ComputableInPolyTime.listGetDWithInput
      (hpi.comp ComputableInPolyTime.id'.fst') ComputableInPolyTime.id'.snd'
      ([], false)).snd').of_enc_eq fun _ ↦ rfl
  let encQ := encSlotPreQ; have hq1 := pt_sp_q1; have hq2 := pt_sp_q2
  have hm' := hm.comp hq1
  have hK' := hK.comp hq1
  have hbase : ComputableInPolyTime (fun q : SlotPreIn × ℕ ↦ q.1.2.2.2) encQ encUnary :=
    hq1.snd'.snd'.snd'
  have hoffAnd := pt_rOffAnd.comp (hm'.prod hK')
  have hoffVal := pt_rOffValIn.comp (hm'.prod hK')
  have hdst : ComputableInPolyTime (fun q : SlotPreIn × ℕ ↦
      q.1.2.2.2 + rOffValIn q.1.1 q.1.2.1.length + q.2) encQ encUnary := by fun_prop
  have hsrc : ComputableInPolyTime (fun q : SlotPreIn × ℕ ↦
      binTreeOutWire (q.1.2.2.2 + rOffAnd q.1.1 q.1.2.1.length + q.2 * rAndSz q.1.1)
        (rPm q.1.1) (rLm q.1.1)) encQ encUnary :=
    pt_binTreeOutWire (by fun_prop) (by fun_prop) (by fun_prop)
  have hbody : ComputableInPolyTime
      (fun q : SlotPreIn × ℕ ↦
        ((false, q.1.2.2.2 + rOffValIn q.1.1 q.1.2.1.length + q.2,
          [binTreeOutWire (q.1.2.2.2 + rOffAnd q.1.1 q.1.2.1.length + q.2 * rAndSz q.1.1)
            (rPm q.1.1) (rLm q.1.1)]) : GateCode)) encQ encGateCode :=
    (ComputableInPolyTime.const false).prod
      (hdst.prod (ComputableInPolyTime.cons' hsrc (ComputableInPolyTime.const [])))
  exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id' hflt

private lemma pt_rStageXor :
    ComputableInPolyTime rStageXor encSlotPreIn (encList (encList encGateCode)) := by
  unfold rStageXor
  have hm := pt_sp_m; have hK := pt_sp_K; have hbase := pt_sp_base
  have hoffHit := pt_rOffHitIn.comp (hm.prod hK)
  have hoffVal := pt_rOffValIn.comp (hm.prod hK)
  have hoffXH := pt_rOffXorHit.comp (hm.prod hK)
  have hoffXV := pt_rOffXorVal.comp (hm.prod hK)
  have hx1 : ComputableInPolyTime
      (fun p : SlotPreIn ↦ xorTreeLayers (2 * p.2.1.length + 2)
        (p.2.2.2 + rOffHitIn p.1 p.2.1.length)
        (p.2.2.2 + rOffXorHit p.1 p.2.1.length) (rLk p.2.1.length))
      encSlotPreIn (encList (encList encGateCode)) :=
    computableInPolyTime_xorTreeLayers (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hx2 : ComputableInPolyTime
      (fun p : SlotPreIn ↦ xorTreeLayers (2 * p.2.1.length + 2)
        (p.2.2.2 + rOffValIn p.1 p.2.1.length)
        (p.2.2.2 + rOffXorVal p.1 p.2.1.length) (rLk p.2.1.length))
      encSlotPreIn (encList (encList encGateCode)) :=
    computableInPolyTime_xorTreeLayers (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  exact computableInPolyTime_transposeBlocks (by fun_prop)
    (ComputableInPolyTime.cons' hx1
      (ComputableInPolyTime.cons' hx2 (ComputableInPolyTime.const [])))

private lemma pt_rStageNotHit :
    ComputableInPolyTime rStageNotHit encSlotPreIn (encList (encList encGateCode)) := by
  unfold rStageNotHit
  have hm := pt_sp_m; have hK := pt_sp_K; have hbase := pt_sp_base
  have hoffXH := pt_rOffXorHit.comp (hm.prod hK)
  have hoffXV := pt_rOffXorVal.comp (hm.prod hK)
  have hany : ComputableInPolyTime
      (fun p : SlotPreIn ↦ binTreeOutWire (p.2.2.2 + rOffXorHit p.1 p.2.1.length)
        (rPk p.2.1.length) (rLk p.2.1.length)) encSlotPreIn encUnary :=
    pt_binTreeOutWire (by fun_prop) (by fun_prop) (by fun_prop)
  have hnh : ComputableInPolyTime
      (fun p : SlotPreIn ↦ rNotHitW p.1 p.2.1.length p.2.2.2) encSlotPreIn encUnary := by
    unfold rNotHitW; fun_prop
  have hg1 : ComputableInPolyTime
      (fun p : SlotPreIn ↦ ((false, rNotHitW p.1 p.2.1.length p.2.2.2,
        [binTreeOutWire (p.2.2.2 + rOffXorHit p.1 p.2.1.length)
          (rPk p.2.1.length) (rLk p.2.1.length)]) : GateCode))
      encSlotPreIn encGateCode :=
    (ComputableInPolyTime.const false).prod
      (hnh.prod (ComputableInPolyTime.cons' hany (ComputableInPolyTime.const [])))
  have hg2 : ComputableInPolyTime
      (fun p : SlotPreIn ↦ ((false, rNotHitW p.1 p.2.1.length p.2.2.2, []) : GateCode))
      encSlotPreIn encGateCode :=
    (ComputableInPolyTime.const false).prod (hnh.prod (ComputableInPolyTime.const []))
  exact ComputableInPolyTime.cons'
    (ComputableInPolyTime.cons' hg1 (ComputableInPolyTime.const []))
    (ComputableInPolyTime.cons'
      (ComputableInPolyTime.cons' hg2 (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const []))

private lemma pt_rStageMaskFan :
    ComputableInPolyTime rStageMaskFan encSlotPreIn (encList (encList encGateCode)) := by
  unfold rStageMaskFan
  have hm := pt_sp_m; have hK := pt_sp_K; have hbase := pt_sp_base
  have hoffXV := pt_rOffXorVal.comp (hm.prod hK)
  have hnh : ComputableInPolyTime
      (fun p : SlotPreIn ↦ rNotHitW p.1 p.2.1.length p.2.2.2) encSlotPreIn encUnary := by
    unfold rNotHitW; fun_prop
  have hmf : ComputableInPolyTime
      (fun p : SlotPreIn ↦ rMaskFanBase p.1 p.2.1.length p.2.2.2) encSlotPreIn encUnary := by
    unfold rMaskFanBase; fun_prop
  exact computableInPolyTime_fanOutTreeLayers (by fun_prop) hnh hmf (by fun_prop)

private lemma pt_rStageMaskSlot :
    ComputableInPolyTime rStageMaskSlot encSlotPreIn (encList encGateCode) := by
  unfold rStageMaskSlot
  have hm := pt_sp_m; have hK := pt_sp_K
  let encQ := encSlotPreQ; have hq1 := pt_sp_q1; have hq2 := pt_sp_q2
  have hm' := hm.comp hq1; have hK' := hK.comp hq1; have hbase := pt_sp_base.comp hq1
  have hs1 : ComputableInPolyTime (fun q : SlotPreIn × ℕ ↦ q.1.2.2.1.1) encQ (encList encUnary) :=
    hq1.snd'.snd'.fst'.fst'
  have hs2 : ComputableInPolyTime (fun q : SlotPreIn × ℕ ↦ q.1.2.2.1.2) encQ encUnary :=
    hq1.snd'.snd'.fst'.snd'
  have hoffXV := pt_rOffXorVal.comp (hm'.prod hK')
  have hmf : ComputableInPolyTime
      (fun q : SlotPreIn × ℕ ↦ rMaskFanBase q.1.1 q.1.2.1.length q.1.2.2.2) encQ encUnary := by
    unfold rMaskFanBase rNotHitW; fun_prop
  have hqm : ComputableInPolyTime
      (fun q : SlotPreIn × ℕ ↦ rQsMaskBase q.1.1 q.1.2.1.length q.1.2.2.2) encQ encUnary := by
    unfold rQsMaskBase; fun_prop
  have hc1 : ComputableInPolyTime
      (fun q : SlotPreIn × ℕ ↦ if q.2 < q.1.1 + 1 then q.1.2.2.1.1.getD q.2 0 else q.1.2.2.1.2)
      encQ encUnary := by
    have hcond : ComputableInPolyTime (fun q : SlotPreIn × ℕ ↦ decide (q.2 < q.1.1 + 1))
        encQ encBool := by fun_prop
    exact (ComputableInPolyTime.ite' hcond (ComputableInPolyTime.listGetDWithInput hs1 hq2 0)
      hs2).of_enc_eq fun q ↦ by simp
  have hc2 : ComputableInPolyTime
      (fun q : SlotPreIn × ℕ ↦ rMaskFanBase q.1.1 q.1.2.1.length q.1.2.2.2 + q.2)
      encQ encUnary := by fun_prop
  have hdst : ComputableInPolyTime
      (fun q : SlotPreIn × ℕ ↦ rQsMaskBase q.1.1 q.1.2.1.length q.1.2.2.2 + q.2)
      encQ encUnary := by fun_prop
  have hbody : ComputableInPolyTime
      (fun q : SlotPreIn × ℕ ↦
        ((false, rQsMaskBase q.1.1 q.1.2.1.length q.1.2.2.2 + q.2,
          [if q.2 < q.1.1 + 1 then q.1.2.2.1.1.getD q.2 0 else q.1.2.2.1.2,
           rMaskFanBase q.1.1 q.1.2.1.length q.1.2.2.2 + q.2]) : GateCode)) encQ encGateCode :=
    (ComputableInPolyTime.const false).prod
      (hdst.prod (ComputableInPolyTime.cons' hc1
        (ComputableInPolyTime.cons' hc2 (ComputableInPolyTime.const []))))
  exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
    ((by fun_prop : ComputableInPolyTime (fun p : SlotPreIn ↦ p.1 + 2) encSlotPreIn encUnary).trans
      ComputableInPolyTime.range)

private lemma pt_rStageKick :
    ComputableInPolyTime rStageKick encSlotPreIn (encList encGateCode) := by
  unfold rStageKick
  have hm := pt_sp_m; have hK := pt_sp_K; have hbase := pt_sp_base
  have hs2 : ComputableInPolyTime (fun p : SlotPreIn ↦ p.2.2.1.2) encSlotPreIn encUnary :=
    ComputableInPolyTime.id'.snd'.snd'.fst'.snd'
  have hoffXV := pt_rOffXorVal.comp (hm.prod hK)
  have hval : ComputableInPolyTime
      (fun p : SlotPreIn ↦ binTreeOutWire (p.2.2.2 + rOffXorVal p.1 p.2.1.length)
        (rPk p.2.1.length) (rLk p.2.1.length)) encSlotPreIn encUnary :=
    pt_binTreeOutWire (by fun_prop) (by fun_prop) (by fun_prop)
  have hkw : ComputableInPolyTime
      (fun p : SlotPreIn ↦ rKickW p.1 p.2.1.length p.2.2.2) encSlotPreIn encUnary := by
    unfold rKickW rQsMaskBase rMaskFanBase rNotHitW; fun_prop
  have hg : ComputableInPolyTime
      (fun p : SlotPreIn ↦ ((false, rKickW p.1 p.2.1.length p.2.2.2,
        [p.2.2.1.2, binTreeOutWire (p.2.2.2 + rOffXorVal p.1 p.2.1.length)
          (rPk p.2.1.length) (rLk p.2.1.length)]) : GateCode))
      encSlotPreIn encGateCode :=
    (ComputableInPolyTime.const false).prod
      (hkw.prod (ComputableInPolyTime.cons' hs2
        (ComputableInPolyTime.cons' hval (ComputableInPolyTime.const []))))
  exact ComputableInPolyTime.cons' hg (ComputableInPolyTime.const [])

private lemma pt_slotRestrictPreLayers :
    ComputableInPolyTime
      (fun p : SlotPreIn ↦ slotRestrictPreLayers p.1 p.2.1 p.2.2.1 p.2.2.2)
      encSlotPreIn (encList (encList encGateCode)) := by
  have hpair := fun {f g : SlotPreIn → List GateCode}
      (hf : ComputableInPolyTime f encSlotPreIn (encList encGateCode))
      (hg : ComputableInPolyTime g encSlotPreIn (encList encGateCode)) ↦
      ComputableInPolyTime.cons' hf (ComputableInPolyTime.cons' hg (ComputableInPolyTime.const []))
  have hall :=
    ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend'
            (ComputableInPolyTime.listAppend'
              (ComputableInPolyTime.listAppend'
                (ComputableInPolyTime.listAppend'
                  pt_rStageFanQs (hpair pt_rStageEqCopy pt_rStageEqFlip))
                pt_rStageAnd)
              (hpair pt_rStageHitCopy pt_rStageValCopy))
            pt_rStageXor)
          pt_rStageNotHit)
        pt_rStageMaskFan)
      (hpair pt_rStageMaskSlot pt_rStageKick)
  exact hall.of_enc_eq fun p ↦ rfl

private lemma maxParallelSlots_eq_find (C : LayeredOracleCircuit) :
    C.maxParallelSlots =
      ((List.range ((C.layers.flatMap layerSlots).length + 1)).find? fun k ↦
        C.layers.all fun L ↦ decide ((layerSlots L).length ≤ k)).getD 0 := by
  have hall_le : ∀ L ∈ C.layers, (layerSlots L).length ≤ C.maxParallelSlots := fun L hL ↦ by
    cases L with
    | gates _ => simp [layerSlots_gates]
    | query sl => exact mem_query_length_le_maxParallelSlots hL
  have hbound : ∀ (ls : List OracleLayer) (acc : ℕ),
      acc ≤ (ls.flatMap layerSlots).length →
      ls.foldl (fun a L ↦ match L with | .gates _ => a | .query sl => max a sl.length) acc ≤
        (ls.flatMap layerSlots).length := fun ls ↦ by
    induction ls with
    | nil => intro acc h; exact h
    | cons L rest ih =>
      intro acc hacc
      rw [List.foldl_cons, List.flatMap_cons, List.length_append]
      have hsub : ∀ b, b ≤ (L |> layerSlots).length + (rest.flatMap layerSlots).length →
          rest.foldl (fun a L' ↦ match L' with | .gates _ => a | .query sl => max a sl.length) b ≤
            (layerSlots L).length + (rest.flatMap layerSlots).length := by
        intro b hb
        have hstep : ∀ (rs : List OracleLayer) (x : ℕ),
            rs.foldl (fun a L' ↦ match L' with | .gates _ => a | .query sl => max a sl.length) x ≤
              max x (rs.flatMap layerSlots).length := fun rs ↦ by
          induction rs with
          | nil => intro x; exact le_max_left _ _
          | cons L' rs' ihr =>
            intro x
            rw [List.foldl_cons, List.flatMap_cons, List.length_append]
            cases L' with
            | gates _ => exact (ihr x).trans (by simp [layerSlots_gates])
            | query sl =>
              refine (ihr (max x sl.length)).trans ?_
              simp only [layerSlots_query]; omega
        exact (hstep rest b).trans (max_le hb (Nat.le_add_left _ _))
      cases L with
      | gates _ => exact hsub acc (by simpa [layerSlots_gates] using hacc)
      | query sl =>
        rw [List.flatMap_cons, List.length_append] at hacc
        refine hsub (max acc sl.length) ?_
        simp only [layerSlots_query] at hacc ⊢; omega
  have hle_tot : C.maxParallelSlots ≤ (C.layers.flatMap layerSlots).length := by
    rw [LayeredOracleCircuit.maxParallelSlots_eq]
    exact hbound C.layers 0 (Nat.zero_le _)
  have hach : ∀ (ls : List OracleLayer) (acc : ℕ),
      ls.foldl (fun a L ↦ match L with | .gates _ => a | .query sl => max a sl.length) acc = acc ∨
        ∃ L ∈ ls, (layerSlots L).length =
          ls.foldl (fun a L ↦ match L with | .gates _ => a | .query sl => max a sl.length) acc := by
    intro ls
    induction ls with
    | nil => intro acc; exact Or.inl rfl
    | cons L rest ih =>
      intro acc
      rw [List.foldl_cons]
      cases L with
      | gates _ =>
        rcases ih acc with h | ⟨L', hL', heq⟩
        · exact Or.inl h
        · exact Or.inr ⟨L', List.mem_cons_of_mem _ hL', heq⟩
      | query sl =>
        rcases ih (max acc sl.length) with h | ⟨L', hL', heq⟩
        · by_cases hle : acc ≤ sl.length
          · exact Or.inr ⟨.query sl, List.mem_cons_self .., by
              rw [h, max_eq_right hle]; rfl⟩
          · exact Or.inl (by rw [h, max_eq_left (le_of_not_ge hle)])
        · exact Or.inr ⟨L', List.mem_cons_of_mem _ hL', heq⟩
  set M := C.maxParallelSlots
  set B := (C.layers.flatMap layerSlots).length
  have hfind : ((List.range (B + 1)).find? fun k ↦
      C.layers.all fun L ↦ decide ((layerSlots L).length ≤ k)) = some M := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨?_, List.range M, (List.range (B - M)).map (· + (M + 1)), ?_, ?_⟩
    · rw [List.all_eq_true]
      intro L hL; exact decide_eq_true (hall_le L hL)
    · have hsplit : B + 1 = M + (1 + (B - M)) := by omega
      conv_lhs => rw [hsplit, List.range_add, List.range_add]
      simp [List.map_map, Function.comp_def, add_assoc, add_comm]
    · intro k hk
      have hkM : k < M := List.mem_range.mp hk
      rw [Bool.not_eq_true', List.all_eq_false]
      have hMpos : M ≠ 0 := by omega
      have hMeq : M = C.layers.foldl
          (fun a L ↦ match L with | .gates _ => a | .query sl => max a sl.length) 0 :=
        LayeredOracleCircuit.maxParallelSlots_eq C
      rcases hach C.layers 0 with h0 | ⟨L, hL, heq⟩
      · exact absurd (hMeq.trans h0) hMpos
      · refine ⟨L, hL, ?_⟩
        rw [← hMeq] at heq
        rw [heq]
        simp only [decide_eq_true_eq, not_le]
        omega
  rw [hfind]; rfl

private lemma pt_maxParallelSlots :
    ComputableInPolyTime (fun C : LayeredOracleCircuit ↦ C.maxParallelSlots)
      encLayeredOracleCircuit encUnary := by
  open scoped LayeredOracleCircuit in
  have htoSum : ComputableInPolyTime
      (fun L : OracleLayer ↦ match L with | .gates gs => Sum.inl gs | .query sl => Sum.inr sl)
      encOracleLayer (encSum (encList encGateCode) (encList encOracleSlot)) :=
    ComputableInPolyTime.id'.of_enc_eq fun L ↦ by cases L <;> rfl
  have hls : ComputableInPolyTime layerSlots encOracleLayer (encList encOracleSlot) :=
    ((ComputableInPolyTime.sumElim
      (encA := encList encGateCode) (encB := encList encOracleSlot)
      (encC := encList encOracleSlot)
      (ComputableInPolyTime.const []) ComputableInPolyTime.id').comp htoSum).of_enc_eq
      fun L ↦ by cases L <;> rfl
  have hlayers : ComputableInPolyTime (fun C : LayeredOracleCircuit ↦ C.layers)
      encLayeredOracleCircuit (encList encOracleLayer) := by fun_prop
  have hflat : ComputableInPolyTime
      (fun C : LayeredOracleCircuit ↦ C.layers.flatMap layerSlots)
      encLayeredOracleCircuit (encList encOracleSlot) :=
    ComputableInPolyTime.flatMapWithInput hlayers (hls.comp ComputableInPolyTime.id'.snd')
  have hB : ComputableInPolyTime
      (fun C : LayeredOracleCircuit ↦ (C.layers.flatMap layerSlots).length + 1)
      encLayeredOracleCircuit encUnary :=
    ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.length_list encOracleSlot).comp hflat)
      (ComputableInPolyTime.const 1)
  have hall : ComputableInPolyTime
      (fun p : LayeredOracleCircuit × ℕ ↦
        p.1.layers.all fun L ↦ decide ((layerSlots L).length ≤ p.2))
      (encPair encLayeredOracleCircuit encUnary) encBool := by
    have htest : ComputableInPolyTime
        (fun q : ℕ × OracleLayer ↦ decide ((layerSlots q.2).length ≤ q.1))
        (encPair encUnary encOracleLayer) encBool := by
      have h1 : ComputableInPolyTime (fun q : ℕ × OracleLayer ↦ q.1)
          (encPair encUnary encOracleLayer) encUnary := ComputableInPolyTime.id'.fst'
      have h2 : ComputableInPolyTime (fun q : ℕ × OracleLayer ↦ (layerSlots q.2).length)
          (encPair encUnary encOracleLayer) encUnary :=
        (ComputableInPolyTime.length_list encOracleSlot).comp
          (hls.comp ComputableInPolyTime.id'.snd')
      exact ComputableInPolyTime.unary_le.comp (h2.prod h1)
    exact ComputableInPolyTime.allWith htest ComputableInPolyTime.id'.snd'
      (hlayers.comp ComputableInPolyTime.id'.fst')
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun C k ↦ C.layers.all fun L ↦ decide ((layerSlots L).length ≤ k))
    (hB.trans ComputableInPolyTime.range) hall
  have hres := (ComputableInPolyTime.optionGetD encUnary).comp
    (hfind.prod (ComputableInPolyTime.const 0))
  exact hres.of_enc_eq fun C ↦ by
    dsimp only [Function.comp_apply]
    exact congrArg encUnary (maxParallelSlots_eq_find C)

private def restrictLayerQuery (W m : ℕ) (πm : List (List Bool × Bool))
    (slots : List OracleSlot) : List OracleLayer :=
  restrictOracleLayer W m πm (.query slots)

private abbrev RestrictLayerIn := ℕ × ℕ × List (List Bool × Bool) × List OracleSlot

private abbrev encRestrictLayerIn : RestrictLayerIn ↪ List Bool :=
  encPair encUnary (encPair encUnary
    (encPair (encList (encPair encBits encBool)) (encList encOracleSlot)))

private lemma pt_restrictLayerQuery :
    ComputableInPolyTime
      (fun z : RestrictLayerIn ↦ restrictLayerQuery z.1 z.2.1 z.2.2.1 z.2.2.2)
      encRestrictLayerIn (encList encOracleLayer) := by
  unfold restrictLayerQuery
  have hW : ComputableInPolyTime (fun z : RestrictLayerIn ↦ z.1) encRestrictLayerIn encUnary :=
    ComputableInPolyTime.id'.fst'
  have hm : ComputableInPolyTime (fun z : RestrictLayerIn ↦ z.2.1) encRestrictLayerIn encUnary :=
    ComputableInPolyTime.id'.snd'.fst'
  have hpim : ComputableInPolyTime (fun z : RestrictLayerIn ↦ z.2.2.1) encRestrictLayerIn
      (encList (encPair encBits encBool)) := ComputableInPolyTime.id'.snd'.snd'.fst'
  have hsl : ComputableInPolyTime (fun z : RestrictLayerIn ↦ z.2.2.2) encRestrictLayerIn
      (encList encOracleSlot) := ComputableInPolyTime.id'.snd'.snd'.snd'
  have hK : ComputableInPolyTime (fun z : RestrictLayerIn ↦ z.2.2.1.length)
      encRestrictLayerIn encUnary :=
    (ComputableInPolyTime.length_list (encPair encBits encBool)).comp hpim
  have hS : ComputableInPolyTime (fun z : RestrictLayerIn ↦ z.2.2.2.length)
      encRestrictLayerIn encUnary :=
    (ComputableInPolyTime.length_list encOracleSlot).comp hsl
  have hstride := pt_restrictSlotStride.comp (hm.prod hK)
  have hD := pt_restrictSlotPreDepth.comp (hm.prod hK)
  have hoffQs := pt_restrictOffQsMask.comp (hm.prod hK)
  let encQ := encPair encRestrictLayerIn encUnary
  have hq1 : ComputableInPolyTime (fun q : RestrictLayerIn × ℕ ↦ q.1) encQ encRestrictLayerIn :=
    ComputableInPolyTime.id'.fst'
  have hq2 : ComputableInPolyTime (fun q : RestrictLayerIn × ℕ ↦ q.2) encQ encUnary :=
    ComputableInPolyTime.id'.snd'
  have hslot := ComputableInPolyTime.listGetDWithInput (hsl.comp hq1) hq2 ([], 0)
  have hbase : ComputableInPolyTime
      (fun q : RestrictLayerIn × ℕ ↦
        q.1.1 + q.2 * restrictSlotStride q.1.2.1 q.1.2.2.1.length) encQ encUnary :=
    ComputableInPolyTime.unary_add' (hW.comp hq1)
      (ComputableInPolyTime.unary_mul' hq2 (hstride.comp hq1))
  have hblockBody := (pt_slotRestrictPreLayers.comp
    ((hm.comp hq1).prod ((hpim.comp hq1).prod (hslot.prod hbase)))).of_enc_eq
    (g := fun q : RestrictLayerIn × ℕ ↦
      slotRestrictPreLayers q.1.2.1 q.1.2.2.1 (q.1.2.2.2.getD q.2 ([], 0))
        (q.1.1 + q.2 * restrictSlotStride q.1.2.1 q.1.2.2.1.length))
    fun _ ↦ rfl
  have hblocks := ComputableInPolyTime.mapWith hblockBody ComputableInPolyTime.id'
    (hS.trans ComputableInPolyTime.range)
  have hpreGs := computableInPolyTime_transposeBlocks hD hblocks
  have htoG : ComputableInPolyTime (fun l : List GateCode ↦ OracleLayer.gates l)
      (encList encGateCode) encOracleLayer :=
    LayeredOracleCircuit.computableInPolyTime_oracleLayer_gates ComputableInPolyTime.id'
  have hpreL := (ComputableInPolyTime.map htoG).comp hpreGs
  have hrevInner : ComputableInPolyTime (fun l : List GateCode ↦ l.reverse)
      (encList encGateCode) (encList encGateCode) :=
    ComputableInPolyTime.listReverseWithInput ComputableInPolyTime.id'
  have hrevL := (ComputableInPolyTime.map htoG).comp
    ((ComputableInPolyTime.map hrevInner).comp
      (ComputableInPolyTime.listReverseWithInput hpreGs))
  have hm' := hm.comp hq1
  have hqb : ComputableInPolyTime
      (fun q : RestrictLayerIn × ℕ ↦
        q.1.1 + q.2 * restrictSlotStride q.1.2.1 q.1.2.2.1.length +
          restrictOffQsMask q.1.2.1 q.1.2.2.1.length) encQ encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (hW.comp hq1)
        (ComputableInPolyTime.unary_mul' hq2 (hstride.comp hq1)))
      (hoffQs.comp hq1)
  have hqs : ComputableInPolyTime
      (fun q : RestrictLayerIn × ℕ ↦ (List.range (q.1.2.1 + 1)).map
        (q.1.1 + q.2 * restrictSlotStride q.1.2.1 q.1.2.2.1.length +
          restrictOffQsMask q.1.2.1 q.1.2.2.1.length + ·))
      encQ (encList encUnary) :=
    ComputableInPolyTime.mapWith
      (ComputableInPolyTime.unary_add'
        (hqb.comp ComputableInPolyTime.id'.fst') ComputableInPolyTime.id'.snd')
      ComputableInPolyTime.id'
      ((ComputableInPolyTime.unary_add' hm' (ComputableInPolyTime.const 1)).trans
        ComputableInPolyTime.range)
  have hph : ComputableInPolyTime
      (fun q : RestrictLayerIn × ℕ ↦
        q.1.1 + q.2 * restrictSlotStride q.1.2.1 q.1.2.2.1.length +
          restrictOffQsMask q.1.2.1 q.1.2.2.1.length + (q.1.2.1 + 1)) encQ encUnary :=
    ComputableInPolyTime.unary_add' hqb
      (ComputableInPolyTime.unary_add' hm' (ComputableInPolyTime.const 1))
  have hslotBody : ComputableInPolyTime
      (fun q : RestrictLayerIn × ℕ ↦ restrictMaskedSlot q.1.1 q.1.2.1 q.1.2.2.1.length q.2)
      encQ encOracleSlot := (hqs.prod hph).of_enc_eq fun _ ↦ rfl
  have hslots' := ComputableInPolyTime.mapWith hslotBody ComputableInPolyTime.id'
    (hS.trans ComputableInPolyTime.range)
  have hkwBody : ComputableInPolyTime
      (fun q : RestrictLayerIn × ℕ ↦ restrictKickWire q.1.1 q.1.2.1 q.1.2.2.1.length q.2)
      encQ encUnary :=
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (hW.comp hq1)
        (ComputableInPolyTime.unary_mul' hq2 (hstride.comp hq1)))
      (ComputableInPolyTime.unary_add' (hoffQs.comp hq1)
        (ComputableInPolyTime.unary_add' hm' (ComputableInPolyTime.const 2)))).of_enc_eq
      fun _ ↦ rfl
  have hkicks := ComputableInPolyTime.mapWith hkwBody ComputableInPolyTime.id'
    (hS.trans ComputableInPolyTime.range)
  have hparZ : ComputableInPolyTime
      (fun ks : List ℕ ↦ (parallelZLayers ks).map OracleLayer.gates)
      (encList encUnary) (encList encOracleLayer) := by
    have hH := ComputableInPolyTime.map
      (by fun_prop : ComputableInPolyTime (fun k : ℕ ↦ ((true, k, []) : GateCode))
        encUnary encGateCode)
    have hX := ComputableInPolyTime.map
      (by fun_prop : ComputableInPolyTime (fun k : ℕ ↦ ((false, k, []) : GateCode))
        encUnary encGateCode)
    exact (ComputableInPolyTime.map htoG).comp
      (ComputableInPolyTime.cons' hH
        (ComputableInPolyTime.cons' hX
          (ComputableInPolyTime.cons' hH (ComputableInPolyTime.const []))))
  have hmid := ComputableInPolyTime.cons'
    (LayeredOracleCircuit.computableInPolyTime_oracleLayer_query hslots')
    (ComputableInPolyTime.const [])
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hpreL hmid)
      (hparZ.comp hkicks))
    hrevL

private abbrev RestrictLayerFullIn := (ℕ × ℕ × List (List Bool × Bool)) × OracleLayer

private abbrev encRestrictLayerFullIn : RestrictLayerFullIn ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary (encList (encPair encBits encBool)))) encOracleLayer

private lemma pt_restrictOracleLayer :
    ComputableInPolyTime
      (fun q : RestrictLayerFullIn ↦ restrictOracleLayer q.1.1 q.1.2.1 q.1.2.2 q.2)
      encRestrictLayerFullIn (encList encOracleLayer) := by
  have htoSum : ComputableInPolyTime
      (fun L : OracleLayer ↦ match L with | .gates gs => Sum.inl gs | .query sl => Sum.inr sl)
      encOracleLayer (encSum (encList encGateCode) (encList encOracleSlot)) :=
    ComputableInPolyTime.id'.of_enc_eq fun L ↦ by cases L <;> rfl
  have hq2 : ComputableInPolyTime (fun q : RestrictLayerFullIn ↦ q.2)
      encRestrictLayerFullIn encOracleLayer := ComputableInPolyTime.id'.snd'
  have hleft : ComputableInPolyTime
      (fun z : RestrictLayerFullIn × List GateCode ↦ [OracleLayer.gates z.2])
      (encPair encRestrictLayerFullIn (encList encGateCode)) (encList encOracleLayer) :=
    ComputableInPolyTime.cons'
      (LayeredOracleCircuit.computableInPolyTime_oracleLayer_gates ComputableInPolyTime.id'.snd')
      (ComputableInPolyTime.const [])
  have hright : ComputableInPolyTime
      (fun z : RestrictLayerFullIn × List OracleSlot ↦
        restrictLayerQuery z.1.1.1 z.1.1.2.1 z.1.1.2.2 z.2)
      (encPair encRestrictLayerFullIn (encList encOracleSlot)) (encList encOracleLayer) := by
    let encZ := encPair encRestrictLayerFullIn (encList encOracleSlot)
    have hz1 : ComputableInPolyTime (fun z : RestrictLayerFullIn × List OracleSlot ↦ z.1.1)
        encZ (encPair encUnary (encPair encUnary (encList (encPair encBits encBool)))) :=
      ComputableInPolyTime.id'.fst'.fst'
    have hz2 : ComputableInPolyTime (fun z : RestrictLayerFullIn × List OracleSlot ↦ z.2)
        encZ (encList encOracleSlot) := ComputableInPolyTime.id'.snd'
    exact (pt_restrictLayerQuery.comp
      (hz1.fst'.prod (hz1.snd'.fst'.prod (hz1.snd'.snd'.prod hz2)))).of_enc_eq fun _ ↦ rfl
  have hsum := ComputableInPolyTime.sumElimWithInput
    (left := fun (_ : RestrictLayerFullIn) gs ↦ [OracleLayer.gates gs])
    (right := fun (q : RestrictLayerFullIn) sl ↦ restrictLayerQuery q.1.1 q.1.2.1 q.1.2.2 sl)
    (htoSum.comp hq2) hleft hright
  exact hsum.of_enc_eq fun ⟨⟨W, m, πm⟩, L⟩ ↦ by
    cases L with
    | gates gs => rfl
    | query sl => exact congrArg (encList encOracleLayer) rfl

private abbrev RestrictFullIn := LayeredOracleCircuit × List (List Bool × Bool)

private abbrev encRestrictFullIn : RestrictFullIn ↪ List Bool :=
  encPair encLayeredOracleCircuit (encList (encPair encBits encBool))

private def restrictFilter (p : RestrictFullIn) : List (List Bool × Bool) :=
  p.2.filter fun e ↦ decide (e.1.length ≤ p.1.queryWidth)

private lemma pt_restrictFilter :
    ComputableInPolyTime restrictFilter encRestrictFullIn (encList (encPair encBits encBool)) := by
  open scoped LayeredOracleCircuit in
  have hC : ComputableInPolyTime (fun p : RestrictFullIn ↦ p.1) encRestrictFullIn
      encLayeredOracleCircuit := ComputableInPolyTime.id'.fst'
  have hpi : ComputableInPolyTime (fun p : RestrictFullIn ↦ p.2) encRestrictFullIn
      (encList (encPair encBits encBool)) := ComputableInPolyTime.id'.snd'
  have hm : ComputableInPolyTime (fun p : RestrictFullIn ↦ p.1.queryWidth) encRestrictFullIn
      encUnary :=
    (by fun_prop : ComputableInPolyTime LayeredOracleCircuit.queryWidth
      encLayeredOracleCircuit encUnary).comp hC
  refine ComputableInPolyTime.filterWithInput hpi ?_
  let encQ := encPair encRestrictFullIn (encPair encBits encBool)
  have hq1 : ComputableInPolyTime (fun q : RestrictFullIn × (List Bool × Bool) ↦ q.1)
      encQ encRestrictFullIn := ComputableInPolyTime.id'.fst'
  have hq2 : ComputableInPolyTime (fun q : RestrictFullIn × (List Bool × Bool) ↦ q.2)
      encQ (encPair encBits encBool) := ComputableInPolyTime.id'.snd'
  have hlen : ComputableInPolyTime (fun q : RestrictFullIn × (List Bool × Bool) ↦ q.2.1.length)
      encQ encUnary := ComputableInPolyTime.length_bits.comp hq2.fst'
  exact ComputableInPolyTime.unary_le.comp (hlen.prod (hm.comp hq1))

private def restrictLayerFn (p : RestrictFullIn) (L : OracleLayer) : List OracleLayer :=
  restrictOracleLayer p.1.width p.1.queryWidth (restrictFilter p) L

private lemma pt_restrictLayerMap :
    ComputableInPolyTime
      (fun q : RestrictFullIn × OracleLayer ↦ restrictLayerFn q.1 q.2)
      (encPair encRestrictFullIn encOracleLayer) (encList encOracleLayer) := by
  open scoped LayeredOracleCircuit in
  have hC : ComputableInPolyTime (fun p : RestrictFullIn ↦ p.1) encRestrictFullIn
      encLayeredOracleCircuit := ComputableInPolyTime.id'.fst'
  have hW : ComputableInPolyTime (fun p : RestrictFullIn ↦ p.1.width) encRestrictFullIn encUnary :=
    (by fun_prop : ComputableInPolyTime LayeredOracleCircuit.width
      encLayeredOracleCircuit encUnary).comp hC
  have hm : ComputableInPolyTime (fun p : RestrictFullIn ↦ p.1.queryWidth) encRestrictFullIn
      encUnary :=
    (by fun_prop : ComputableInPolyTime LayeredOracleCircuit.queryWidth
      encLayeredOracleCircuit encUnary).comp hC
  let encQ := encPair encRestrictFullIn encOracleLayer
  have hq1 : ComputableInPolyTime (fun q : RestrictFullIn × OracleLayer ↦ q.1)
      encQ encRestrictFullIn := ComputableInPolyTime.id'.fst'
  have hq2 : ComputableInPolyTime (fun q : RestrictFullIn × OracleLayer ↦ q.2)
      encQ encOracleLayer := ComputableInPolyTime.id'.snd'
  exact (pt_restrictOracleLayer.comp
    (((hW.comp hq1).prod ((hm.comp hq1).prod (pt_restrictFilter.comp hq1))).prod hq2)).of_enc_eq
    fun q ↦ congrArg (encList encOracleLayer) rfl

private lemma pt_restrictCircuitLayers :
    ComputableInPolyTime (fun p : RestrictFullIn ↦ p.1.layers) encRestrictFullIn
      (encList encOracleLayer) := by
  open scoped LayeredOracleCircuit in
  have hC : ComputableInPolyTime (fun p : RestrictFullIn ↦ p.1) encRestrictFullIn
      encLayeredOracleCircuit := ComputableInPolyTime.id'.fst'
  exact (by fun_prop : ComputableInPolyTime LayeredOracleCircuit.layers
    encLayeredOracleCircuit (encList encOracleLayer)).comp hC

private lemma pt_restrictNewLayers :
    ComputableInPolyTime
      (fun p : RestrictFullIn ↦ p.1.layers.flatMap (restrictLayerFn p))
      encRestrictFullIn (encList encOracleLayer) :=
  ComputableInPolyTime.flatMapWithInput pt_restrictCircuitLayers pt_restrictLayerMap

/-- Polynomial-time computability of `restrictCircuit`. -/
theorem computableInPolyTime_restrictCircuit :
    ComputableInPolyTime
      (fun p : LayeredOracleCircuit × List (List Bool × Bool) ↦ restrictCircuit p.1 p.2)
      (encPair encLayeredOracleCircuit (encList (encPair encBits encBool)))
      encLayeredOracleCircuit := by
  open scoped LayeredOracleCircuit in
  have hC : ComputableInPolyTime (fun p : RestrictFullIn ↦ p.1) encRestrictFullIn
      encLayeredOracleCircuit := ComputableInPolyTime.id'.fst'
  have hW : ComputableInPolyTime (fun p : RestrictFullIn ↦ p.1.width) encRestrictFullIn encUnary :=
    (by fun_prop : ComputableInPolyTime LayeredOracleCircuit.width
      encLayeredOracleCircuit encUnary).comp hC
  have hm : ComputableInPolyTime (fun p : RestrictFullIn ↦ p.1.queryWidth) encRestrictFullIn
      encUnary :=
    (by fun_prop : ComputableInPolyTime LayeredOracleCircuit.queryWidth
      encLayeredOracleCircuit encUnary).comp hC
  have hS := pt_maxParallelSlots.comp hC
  have hK : ComputableInPolyTime (fun p : RestrictFullIn ↦ (restrictFilter p).length)
      encRestrictFullIn encUnary :=
    (ComputableInPolyTime.length_list (encPair encBits encBool)).comp pt_restrictFilter
  have hstride := pt_restrictSlotStride.comp (hm.prod hK)
  have htotalW : ComputableInPolyTime
      (fun p : RestrictFullIn ↦
        p.1.width + p.1.maxParallelSlots *
          restrictSlotStride p.1.queryWidth (restrictFilter p).length) encRestrictFullIn encUnary :=
    ComputableInPolyTime.unary_add' hW (ComputableInPolyTime.unary_mul' hS hstride)
  have hnewC := encLayeredOracleCircuit_mk_polyTime htotalW hm pt_restrictNewLayers
  have hemp : ComputableInPolyTime (fun p : RestrictFullIn ↦ (restrictFilter p).isEmpty)
      encRestrictFullIn encBool :=
    (ComputableInPolyTime.unary_beq hK (ComputableInPolyTime.const 0)).of_enc_eq fun p ↦ by
      cases h : restrictFilter p <;> simp
  exact (ComputableInPolyTime.ite' hemp hC hnewC).of_enc_eq fun p ↦ by
    apply congrArg encLayeredOracleCircuit
    simp only [restrictCircuit_eq]
    change (if (restrictFilter p).isEmpty then p.1
      else ⟨p.1.width + p.1.maxParallelSlots *
        restrictSlotStride p.1.queryWidth (restrictFilter p).length,
        p.1.queryWidth, p.1.layers.flatMap (restrictLayerFn p)⟩) = _
    split_ifs with h
    · rfl
    · congr 1

end Papers.arxiv_2608_19158
