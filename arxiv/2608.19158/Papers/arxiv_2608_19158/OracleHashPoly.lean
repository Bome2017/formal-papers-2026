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

public import Papers.arxiv_2608_19158.OracleHashCore

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Polynomial-Time Uniformity of Estrin Trinomial-Hash Oracle Substitution

This module proves polynomial-time computability of the canonical trinomial limb selection
`trinomialLimb`, the oracle-circuit query metrics (`queryRounds`, `maxParallelSlots`,
`effectiveRounds`, `effectiveSlots`), and the full Estrin hash-substitution compiler
`substHashCircuit C r coeffs` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `Papers.arxiv_2608_19158.computableInPolyTime_trinomialLimb`
* `Papers.arxiv_2608_19158.computableInPolyTime_queryRounds`,
  `Papers.arxiv_2608_19158.computableInPolyTime_maxParallelSlots`,
  `Papers.arxiv_2608_19158.computableInPolyTime_effectiveRounds`,
  `Papers.arxiv_2608_19158.computableInPolyTime_effectiveSlots`
* `Papers.arxiv_2608_19158.computableInPolyTime_substHashCircuit`
-/

public section

open Cslib Cslib.Quantum Cslib.BitString Cslib.Probability Turing.MultiTapeTM

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Polynomial-Time Computability of `trinomialLimb` and Circuit Query Metrics -/

private lemma pt_max_unary {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x ↦ max (f x) (g x)) enc encUnary :=
  (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le.comp (hf.prod hg)) hg hf).of_enc_eq
    fun x ↦ by
      by_cases h : f x ≤ g x <;> simp [h, le_of_not_ge]

private def trinomialLimbStep (m acc : ℕ) : ℕ :=
  if m + 1 ≤ 2 * acc then acc else 3 * acc

private lemma trinomialLimbStep_iterate (m i : ℕ) :
    (trinomialLimbStep m)^[i] 1 = 3 ^ min i (trinomialStepAux (m + 1)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, trinomialLimbStep]
    set s := trinomialStepAux (m + 1)
    by_cases his : i < s
    · rw [min_eq_left his.le]
      have hspos : 0 < s := by omega
      have hm2 : 2 < m + 1 := by
        by_contra hle
        have : s = 0 := by unfold s trinomialStepAux; rw [ite_eq_left (not_lt.mp hle)]
        omega
      have hpred : 2 * 3 ^ (s - 1) < m + 1 := (two_mul_three_pow_pred_lt_of_two_lt hm2).2
      have hle_pow : 3 ^ i ≤ 3 ^ (s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [ite_eq_right (by omega : ¬(m + 1 ≤ 2 * 3 ^ i)),
        min_eq_left (by omega : i + 1 ≤ s), pow_succ, mul_comm]
    · have hsi : s ≤ i := not_lt.mp his
      rw [min_eq_right hsi, min_eq_right (by omega : s ≤ i + 1),
        ite_eq_left (le_two_mul_three_pow_trinomialStepAux (m + 1))]

private lemma trinomialStepAux_le (B : ℕ) : trinomialStepAux B ≤ B := by
  by_cases hB : B ≤ 2
  · unfold trinomialStepAux; rw [ite_eq_left hB]; omega
  · have hpred := two_mul_three_pow_pred_lt_of_two_lt (lt_of_not_ge hB)
    have hlt : ∀ t : ℕ, t < 3 ^ t := fun t ↦ by
      induction t with
      | zero => simp
      | succ k ih => rw [pow_succ]; omega
    have := hlt (trinomialStepAux B - 1)
    omega

/-- Polynomial-time computability of `trinomialLimb`. -/
theorem computableInPolyTime_trinomialLimb :
    ComputableInPolyTime trinomialLimb encUnary encUnary := by
  have hstep : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ trinomialLimbStep p.1 p.2) (encPair encUnary encUnary) encUnary := by
    let encP := encPair encUnary encUnary
    have h1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) encP encUnary :=
      ComputableInPolyTime.id'.fst'
    have h2 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) encP encUnary :=
      ComputableInPolyTime.id'.snd'
    have hcond : ComputableInPolyTime (fun p : ℕ × ℕ ↦ decide (p.1 + 1 ≤ 2 * p.2))
        encP encBool :=
      ComputableInPolyTime.unary_le.comp
        ((ComputableInPolyTime.unary_add' h1 (ComputableInPolyTime.const 1)).prod
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) h2))
    exact (ComputableInPolyTime.ite' hcond h2
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) h2)).of_enc_eq fun p ↦ by
      unfold trinomialLimbStep
      by_cases h : p.1 + 1 ≤ 2 * p.2 <;> simp [h]
  have hbound : PolyBounded (fun m ↦ (encUnary m).length) (fun m ↦ 3 * (m + 1)) :=
    (by fun_prop : ComputableInPolyTime (fun m ↦ 3 * (m + 1)) encUnary encUnary).polyBounded
  have hiter := ComputableInPolyTime.iterateWith
    (par := fun m : ℕ ↦ m) (count := fun m : ℕ ↦ m + 1) (init := fun _ : ℕ ↦ 1)
    (step := trinomialLimbStep)
    ComputableInPolyTime.id'
    (by fun_prop) (ComputableInPolyTime.const 1) hstep hbound
    (fun m i _ ↦ by
      rw [trinomialLimbStep_iterate, encUnary_apply, List.length_replicate]
      have h1 : 3 ^ min i (trinomialStepAux (m + 1)) ≤ 3 ^ trinomialStepAux (m + 1) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.min_le_right _ _)
      have h2 := two_mul_trinomialLimb_le m
      simp only [trinomialLimb_eq_aux] at h2
      omega)
  exact hiter.of_enc_eq fun m ↦ by
    apply congrArg encUnary
    rw [trinomialLimbStep_iterate, min_eq_right (trinomialStepAux_le (m + 1))]
    rfl

private def layerSlotsH : OracleLayer → List OracleSlot
  | .gates _ => []
  | .query sl => sl

/-- Polynomial-time computability of `LayeredOracleCircuit.queryRounds`. -/
theorem computableInPolyTime_queryRounds :
    ComputableInPolyTime (fun C : LayeredOracleCircuit ↦ C.queryRounds)
      encLayeredOracleCircuit encUnary := by
  open scoped LayeredOracleCircuit in
  have htoSum : ComputableInPolyTime
      (fun L : OracleLayer ↦ match L with | .gates gs => Sum.inl gs | .query sl => Sum.inr sl)
      encOracleLayer (encSum (encList encGateCode) (encList encOracleSlot)) :=
    ComputableInPolyTime.id'.of_enc_eq fun L ↦ by cases L <;> rfl
  have hisQ : ComputableInPolyTime OracleLayer.isQuery encOracleLayer encBool :=
    ((ComputableInPolyTime.sumElim
      (encA := encList encGateCode) (encB := encList encOracleSlot) (encC := encBool)
      (ComputableInPolyTime.const false) (ComputableInPolyTime.const true)).comp htoSum).of_enc_eq
      fun L ↦ by
        cases L with
        | gates gs => simp [OracleLayer.isQuery_gates]
        | query sl => simp [OracleLayer.isQuery_query]
  have hlayers : ComputableInPolyTime (fun C : LayeredOracleCircuit ↦ C.layers)
      encLayeredOracleCircuit (encList encOracleLayer) := by fun_prop
  have hflt : ComputableInPolyTime
      (fun C : LayeredOracleCircuit ↦ C.layers.filter OracleLayer.isQuery)
      encLayeredOracleCircuit (encList encOracleLayer) :=
    (ComputableInPolyTime.filter hisQ).comp hlayers
  exact ((ComputableInPolyTime.length_list encOracleLayer).comp hflt).of_enc_eq fun C ↦ by
    apply congrArg encUnary
    simp [LayeredOracleCircuit.queryRounds_eq, List.countP_eq_length_filter]

/-- Polynomial-time computability of `LayeredOracleCircuit.maxParallelSlots`. -/
theorem computableInPolyTime_maxParallelSlots :
    ComputableInPolyTime (fun C : LayeredOracleCircuit ↦ C.maxParallelSlots)
      encLayeredOracleCircuit encUnary := by
  open scoped LayeredOracleCircuit in
  have htoSum : ComputableInPolyTime
      (fun L : OracleLayer ↦ match L with | .gates gs => Sum.inl gs | .query sl => Sum.inr sl)
      encOracleLayer (encSum (encList encGateCode) (encList encOracleSlot)) :=
    ComputableInPolyTime.id'.of_enc_eq fun L ↦ by cases L <;> rfl
  have hls : ComputableInPolyTime layerSlotsH encOracleLayer (encList encOracleSlot) :=
    ((ComputableInPolyTime.sumElim
      (encA := encList encGateCode) (encB := encList encOracleSlot)
      (encC := encList encOracleSlot)
      (ComputableInPolyTime.const []) ComputableInPolyTime.id').comp htoSum).of_enc_eq
      fun L ↦ by cases L <;> rfl
  have hlayers : ComputableInPolyTime (fun C : LayeredOracleCircuit ↦ C.layers)
      encLayeredOracleCircuit (encList encOracleLayer) := by fun_prop
  have hflat : ComputableInPolyTime
      (fun C : LayeredOracleCircuit ↦ (C.layers.flatMap layerSlotsH).length)
      encLayeredOracleCircuit encUnary :=
    (ComputableInPolyTime.length_list encOracleSlot).comp
      (ComputableInPolyTime.flatMapWithInput hlayers (hls.comp ComputableInPolyTime.id'.snd'))
  have hstep : ComputableInPolyTime
      (fun p : ℕ × OracleLayer ↦ max p.1 (layerSlotsH p.2).length)
      (encPair encUnary encOracleLayer) encUnary :=
    pt_max_unary ComputableInPolyTime.id'.fst'
      ((ComputableInPolyTime.length_list encOracleSlot).comp
        (hls.comp ComputableInPolyTime.id'.snd'))
  have hfold_le : ∀ (ls : List OracleLayer) (acc : ℕ),
      ls.foldl (fun a L ↦ max a (layerSlotsH L).length) acc ≤
        acc + (ls.flatMap layerSlotsH).length := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons L rest ih =>
      intro acc
      rw [List.foldl_cons, List.flatMap_cons, List.length_append]
      have h1 := ih (max acc (layerSlotsH L).length)
      omega
  have htake_le : ∀ (ls : List OracleLayer) (i : ℕ),
      ((ls.take i).flatMap layerSlotsH).length ≤ (ls.flatMap layerSlotsH).length := fun ls i ↦ by
    conv_rhs => rw [← List.take_append_drop i ls]
    rw [List.flatMap_append, List.length_append]
    omega
  have hfold := ComputableInPolyTime.foldl'
    (list := fun C : LayeredOracleCircuit ↦ C.layers)
    (init := fun _ : LayeredOracleCircuit ↦ 0)
    (step := fun a L ↦ max a (layerSlotsH L).length)
    hlayers (ComputableInPolyTime.const 0) hstep hflat.polyBounded
    (fun C i _ ↦ by
      rw [encUnary_apply, List.length_replicate]
      exact (hfold_le (C.layers.take i) 0).trans (by simpa using htake_le C.layers i))
  exact hfold.of_enc_eq fun C ↦ by
    apply congrArg encUnary
    rw [LayeredOracleCircuit.maxParallelSlots_eq]
    congr 1; funext a L; cases L <;> simp [layerSlotsH]

/-- Polynomial-time computability of `LayeredOracleCircuit.effectiveRounds`. -/
theorem computableInPolyTime_effectiveRounds :
    ComputableInPolyTime (fun C : LayeredOracleCircuit ↦ C.effectiveRounds)
      encLayeredOracleCircuit encUnary :=
  (pt_max_unary (ComputableInPolyTime.const 1) computableInPolyTime_queryRounds).of_enc_eq
    fun C ↦ congrArg encUnary (LayeredOracleCircuit.effectiveRounds_eq C)

/-- Polynomial-time computability of `LayeredOracleCircuit.effectiveSlots`. -/
theorem computableInPolyTime_effectiveSlots :
    ComputableInPolyTime (fun C : LayeredOracleCircuit ↦ C.effectiveSlots)
      encLayeredOracleCircuit encUnary :=
  (pt_max_unary (ComputableInPolyTime.const 1) computableInPolyTime_maxParallelSlots).of_enc_eq
    fun C ↦ congrArg encUnary (LayeredOracleCircuit.effectiveSlots_eq C)

/-! ### Part 2: Polynomial-Time Computability of Estrin Offsets and Stages -/

@[fun_prop]
private lemma pt_hLk : ComputableInPolyTime hLk encUnary encUnary := by
  rw [funext hLk_eq]
  exact computableInPolyTime_clog2.comp
    (pt_max_unary ComputableInPolyTime.id' (ComputableInPolyTime.const 1))

@[fun_prop]
private lemma pt_hPk : ComputableInPolyTime hPk encUnary encUnary := by
  rw [funext hPk_eq_cappedPow2]
  have hmax := pt_max_unary ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  have hcap := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hmax)
    (ComputableInPolyTime.const 2)
  exact computableInPolyTime_cappedPow2.comp (hcap.prod pt_hLk)

@[fun_prop]
private lemma pt_hLm : ComputableInPolyTime hLm encUnary encUnary :=
  computableInPolyTime_clog2.comp (by fun_prop)

@[fun_prop]
private lemma pt_hPm : ComputableInPolyTime hPm encUnary encUnary := by
  rw [funext hPm_eq_cappedPow2]
  exact computableInPolyTime_cappedPow2.comp
    ((by fun_prop : ComputableInPolyTime (fun m ↦ 2 * (m + 1) + 2) encUnary encUnary).prod pt_hLm)

@[fun_prop]
private lemma pt_hAndSz : ComputableInPolyTime hAndSz encUnary encUnary := by
  rw [funext hAndSz_eq]
  exact ComputableInPolyTime.unary_mul'
    (pt_max_unary pt_hLm (ComputableInPolyTime.const 1)) pt_hPm

private lemma pt_hOffSqAnc :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ hOffSqAnc p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  simp only [hOffSqAnc_eq]; fun_prop

private lemma pt_hOffVal :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ hOffVal p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have h1 := pt_hOffSqAnc
  have h2 := computableInPolyTime_gfMulAncSize
  simp only [hOffVal_eq]; fun_prop

private lemma pt_hOffUFan :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ hOffUFan p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have h1 := pt_hOffVal
  simp only [hOffUFan_eq]; fun_prop

private lemma pt_hOffUCopy :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ hOffUCopy p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have h1 := pt_hOffUFan
  simp only [hOffUCopy_eq]; fun_prop

private lemma pt_hOffEstAnc :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ hOffEstAnc p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have h1 := pt_hOffUCopy
  simp only [hOffEstAnc_eq]; fun_prop

private lemma pt_hOffNzIn :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ hOffNzIn p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have h1 := pt_hOffEstAnc
  have h2 := computableInPolyTime_gfMulAncSize
  simp only [hOffNzIn_eq]; fun_prop

private lemma pt_hOffNzAnd :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ hOffNzAnd p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  have h1 := pt_hOffNzIn
  simp only [hOffNzAnd_eq]; fun_prop

/-- Polynomial-time computability of `hashSlotStride`. -/
theorem computableInPolyTime_hashSlotStride :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ hashSlotStride p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  have h1 := pt_hOffNzAnd
  simp only [hashSlotStride_eq]; fun_prop

/-- Polynomial-time computability of `slotHashPreDepth`. -/
theorem computableInPolyTime_slotHashPreDepth :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ slotHashPreDepth p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  have hmulD := computableInPolyTime_gfMulDepth
  have hmax : ComputableInPolyTime (fun m ↦ max (hLm m) 1) encUnary encUnary :=
    pt_max_unary pt_hLm (ComputableInPolyTime.const 1)
  simp only [slotHashPreDepth_eq, hEstrinLevelDepth_eq]
  fun_prop

private abbrev HashSlotIn := ℕ × ℕ × List (List Bool) × OracleSlot × ℕ

private abbrev encHashSlotIn : HashSlotIn ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encList encBits) (encPair encOracleSlot encUnary)))

private lemma pt_binTreeOutWire :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ binTreeOutWire p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  let encP := encPair encUnary (encPair encUnary encUnary)
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ p.1) encP encUnary :=
    ComputableInPolyTime.id'.fst'
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ p.2.1) encP encUnary :=
    ComputableInPolyTime.id'.snd'.fst'
  have h3 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ p.2.2) encP encUnary :=
    ComputableInPolyTime.id'.snd'.snd'
  have h0 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ p.2.2 == 0) encP encBool :=
    ComputableInPolyTime.unary_beq h3 (ComputableInPolyTime.const 0)
  have hpos := ComputableInPolyTime.unary_add' h1
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_sub' h3 (ComputableInPolyTime.const 1)) h2)
  exact (ComputableInPolyTime.ite' h0 h1 hpos).of_enc_eq fun p ↦ by
    simp only [binTreeOutWire_eq]; by_cases h : p.2.2 = 0 <;> simp [h]

private lemma pt_hStageCopyU :
    ComputableInPolyTime (fun p : HashSlotIn ↦ hStageCopyU p.1 p.2.2.2.1 p.2.2.2.2)
      encHashSlotIn (encList encGateCode) := by
  simp only [hStageCopyU_eq]
  let encQ := encPair encHashSlotIn encUnary
  have hq1 : ComputableInPolyTime (fun q : HashSlotIn × ℕ ↦ q.1) encQ encHashSlotIn :=
    ComputableInPolyTime.id'.fst'
  have hq2 : ComputableInPolyTime (fun q : HashSlotIn × ℕ ↦ q.2) encQ encUnary :=
    ComputableInPolyTime.id'.snd'
  have hs1 : ComputableInPolyTime (fun q : HashSlotIn × ℕ ↦ q.1.2.2.2.1.1)
      encQ (encList encUnary) := hq1.snd'.snd'.snd'.fst'.fst'
  have hdst : ComputableInPolyTime (fun q : HashSlotIn × ℕ ↦ q.1.2.2.2.2 + q.2) encQ encUnary :=
    ComputableInPolyTime.unary_add' hq1.snd'.snd'.snd'.snd' hq2
  have hsrc := ComputableInPolyTime.listGetDWithInput hs1 hq2 0
  have hbody : ComputableInPolyTime
      (fun q : HashSlotIn × ℕ ↦ ((false, q.1.2.2.2.2 + q.2, [q.1.2.2.2.1.1.getD q.2 0]) :
        GateCode)) encQ encGateCode :=
    (ComputableInPolyTime.const false).prod
      (hdst.prod (ComputableInPolyTime.cons' hsrc (ComputableInPolyTime.const [])))
  exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
    ((ComputableInPolyTime.unary_add' ComputableInPolyTime.id'.fst'
      (ComputableInPolyTime.const 1)).trans ComputableInPolyTime.range)

private lemma pt_hStageSq :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ hStageSq p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encUnary)) (encList (encList encGateCode)) := by
  simp only [hStageSq_eq]
  let encP := encPair encUnary (encPair encUnary encUnary)
  let encQ := encPair encP encUnary
  have hq1 : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ q.1) encQ encP :=
    ComputableInPolyTime.id'.fst'
  have hq2 : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ q.2) encQ encUnary :=
    ComputableInPolyTime.id'.snd'
  have hr : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ q.1.1) encQ encUnary := hq1.fst'
  have hk : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ q.1.2.1) encQ encUnary := hq1.snd'.fst'
  have hbase : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ q.1.2.2) encQ encUnary :=
    hq1.snd'.snd'
  have h1 := pt_hOffSqAnc
  have h2 := computableInPolyTime_gfMulAncSize
  have ha : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ q.1.2.2 + q.2 * (2 * q.1.1))
      encQ encUnary := by fun_prop
  have hout : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ q.1.2.2 + (q.2 + 1) * (2 * q.1.1))
      encQ encUnary := by fun_prop
  have hanc : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ q.1.2.2 + hOffSqAnc q.1.1 q.1.2.1 + q.2 * gfMulAncSize q.1.1)
      encQ encUnary := by fun_prop
  have hbody := computableInPolyTime_gfMulLayers.comp
    (hr.prod (ha.prod (ha.prod (hout.prod hanc))))
  have hcnt : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ List.range (hLk p.2.1))
      encP (encList encUnary) :=
    (pt_hLk.comp ComputableInPolyTime.id'.snd'.fst').trans ComputableInPolyTime.range
  exact ComputableInPolyTime.flatMapWithInput hcnt hbody

private lemma pt_hStageInitVal :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) × ℕ ↦ hStageInitVal p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encBits) encUnary)) (encList encGateCode) := by
  simp only [hStageInitVal_eq]
  let encP := encPair encUnary (encPair (encList encBits) encUnary)
  let encQ := encPair encP encUnary
  have hr : ComputableInPolyTime (fun p : ℕ × List (List Bool) × ℕ ↦ p.1) encP encUnary :=
    ComputableInPolyTime.id'.fst'
  have hcs : ComputableInPolyTime (fun p : ℕ × List (List Bool) × ℕ ↦ p.2.1)
      encP (encList encBits) := ComputableInPolyTime.id'.snd'.fst'
  have hk : ComputableInPolyTime (fun p : ℕ × List (List Bool) × ℕ ↦ p.2.1.length)
      encP encUnary := (ComputableInPolyTime.length_list encBits).comp hcs
  have hq1 : ComputableInPolyTime (fun q : (ℕ × List (List Bool) × ℕ) × ℕ ↦ q.1) encQ encP :=
    ComputableInPolyTime.id'.fst'
  have hq2 : ComputableInPolyTime (fun q : (ℕ × List (List Bool) × ℕ) × ℕ ↦ q.2) encQ encUnary :=
    ComputableInPolyTime.id'.snd'
  have hD : ComputableInPolyTime (fun q : (ℕ × List (List Bool) × ℕ) × ℕ ↦ 2 * q.1.1)
      encQ encUnary := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) (hr.comp hq1)
  have hdiv := ComputableInPolyTime.unary_div' hq2 hD
  have hmod := ComputableInPolyTime.unary_mod' hq2 hD
  have hword : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool) × ℕ) × ℕ ↦ q.1.2.1.getD (q.2 / (2 * q.1.1)) [])
      encQ encBits :=
    ComputableInPolyTime.listGetDWithInput (hcs.comp hq1) hdiv []
  have hwordL : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool) × ℕ) × ℕ ↦ q.1.2.1.getD (q.2 / (2 * q.1.1)) [])
      encQ (encList encBool) := (bits_encList_polyTime encBool).1.comp hword
  have hpred : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool) × ℕ) × ℕ ↦
        (q.1.2.1.getD (q.2 / (2 * q.1.1)) []).getD (q.2 % (2 * q.1.1)) false)
      encQ encBool :=
    ComputableInPolyTime.listGetDWithInput hwordL hmod false
  have hrange : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) × ℕ ↦ List.range (p.2.1.length * (2 * p.1)))
      encP (encList encUnary) :=
    (ComputableInPolyTime.unary_mul' hk
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hr)).trans
      ComputableInPolyTime.range
  have hflt := ComputableInPolyTime.filterWithInput
    (test := fun p idx ↦ (p.2.1.getD (idx / (2 * p.1)) []).getD (idx % (2 * p.1)) false)
    hrange hpred
  have hbase : ComputableInPolyTime (fun q : (ℕ × List (List Bool) × ℕ) × ℕ ↦ q.1.2.2)
      encQ encUnary := hq1.snd'.snd'
  have hoff := pt_hOffVal.comp ((hr.comp hq1).prod (hk.comp hq1))
  have hdst := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hbase hoff) hq2
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool) × ℕ) × ℕ ↦
        ((false, q.1.2.2 + hOffVal q.1.1 q.1.2.1.length + q.2, []) : GateCode))
      encQ encGateCode :=
    (ComputableInPolyTime.const false).prod (hdst.prod (ComputableInPolyTime.const []))
  exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id' hflt

private abbrev EstrinLvlIn := ℕ × ℕ × ℕ × ℕ

private abbrev encEstrinLvlIn : EstrinLvlIn ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary encUnary))

private lemma pt_hHalf :
    ComputableInPolyTime
      (fun p : EstrinLvlIn ↦ cappedPow2 (2 * max p.2.1 1 + 2) (hLk p.2.1 - 1 - p.2.2.2))
      encEstrinLvlIn encUnary := by
  have hk : ComputableInPolyTime (fun p : EstrinLvlIn ↦ p.2.1) encEstrinLvlIn encUnary :=
    ComputableInPolyTime.id'.snd'.fst'
  have he : ComputableInPolyTime (fun p : EstrinLvlIn ↦ p.2.2.2) encEstrinLvlIn encUnary :=
    ComputableInPolyTime.id'.snd'.snd'.snd'
  have hcap : ComputableInPolyTime (fun p : EstrinLvlIn ↦ 2 * max p.2.1 1 + 2)
      encEstrinLvlIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (pt_max_unary hk (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.const 2)
  have hexp : ComputableInPolyTime (fun p : EstrinLvlIn ↦ hLk p.2.1 - 1 - p.2.2.2)
      encEstrinLvlIn encUnary :=
    ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_sub' (pt_hLk.comp hk) (ComputableInPolyTime.const 1)) he
  exact computableInPolyTime_cappedPow2.comp (hcap.prod hexp)

private lemma pt_hStageEstrinLevel :
    ComputableInPolyTime (fun p : EstrinLvlIn ↦ hStageEstrinLevel p.1 p.2.1 p.2.2.1 p.2.2.2)
      encEstrinLvlIn (encList (encList encGateCode)) := by
  let encQ := encPair encEstrinLvlIn encUnary
  have hr : ComputableInPolyTime (fun p : EstrinLvlIn ↦ p.1) encEstrinLvlIn encUnary :=
    ComputableInPolyTime.id'.fst'
  have hk : ComputableInPolyTime (fun p : EstrinLvlIn ↦ p.2.1) encEstrinLvlIn encUnary :=
    ComputableInPolyTime.id'.snd'.fst'
  have hq1 : ComputableInPolyTime (fun q : EstrinLvlIn × ℕ ↦ q.1) encQ encEstrinLvlIn :=
    ComputableInPolyTime.id'.fst'
  have hq2 : ComputableInPolyTime (fun q : EstrinLvlIn × ℕ ↦ q.2) encQ encUnary :=
    ComputableInPolyTime.id'.snd'
  have hr' := hr.comp hq1
  have hk' := hk.comp hq1
  have hbase' : ComputableInPolyTime (fun q : EstrinLvlIn × ℕ ↦ q.1.2.2.1) encQ encUnary :=
    hq1.snd'.snd'.fst'
  have he' : ComputableInPolyTime (fun q : EstrinLvlIn × ℕ ↦ q.1.2.2.2) encQ encUnary :=
    hq1.snd'.snd'.snd'
  have hcapK' : ComputableInPolyTime (fun q : EstrinLvlIn × ℕ ↦ 2 * max q.1.2.1 1 + 2)
      encQ encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (pt_max_unary hk' (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.const 2)
  have h1 := pt_hOffVal; have h2 := pt_hOffUFan; have h3 := pt_hOffUCopy
  have h4 := pt_hOffEstAnc; have h5 := computableInPolyTime_gfMulAncSize
  -- 4a: `hStageEstrinFanU`
  have hfan : ComputableInPolyTime
      (fun p : EstrinLvlIn ↦ hStageEstrinFanU p.1 p.2.1 p.2.2.1 p.2.2.2)
      encEstrinLvlIn (encList (encList encGateCode)) := by
    simp only [hStageEstrinFanU_eq]
    have hbody := computableInPolyTime_fanOutTreeLayers hcapK'
      (by fun_prop : ComputableInPolyTime
        (fun q : EstrinLvlIn × ℕ ↦ q.1.2.2.1 + q.1.2.2.2 * (2 * q.1.1) + q.2) encQ encUnary)
      (by fun_prop : ComputableInPolyTime
        (fun q : EstrinLvlIn × ℕ ↦
          q.1.2.2.1 + hOffUFan q.1.1 q.1.2.1 + (q.1.2.2.2 * (2 * q.1.1) + q.2) * hPk q.1.2.1)
        encQ encUnary)
      (pt_hLk.comp hk')
    have hbls := ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
      ((ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hr).trans
        ComputableInPolyTime.range)
    exact computableInPolyTime_transposeBlocks
      (ComputableInPolyTime.unary_add' (pt_hLk.comp hk) (ComputableInPolyTime.const 1)) hbls
  -- 4b: `hStageEstrinCopyU`
  have hcopy : ComputableInPolyTime
      (fun p : EstrinLvlIn ↦ hStageEstrinCopyU p.1 p.2.1 p.2.2.1 p.2.2.2)
      encEstrinLvlIn (encList encGateCode) := by
    simp only [hStageEstrinCopyU_eq]
    have hD' := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hr'
    have hj := ComputableInPolyTime.unary_div' hq2 hD'
    have hb := ComputableInPolyTime.unary_mod' hq2 hD'
    have hdst : ComputableInPolyTime
        (fun q : EstrinLvlIn × ℕ ↦
          q.1.2.2.1 + hOffUCopy q.1.1 q.1.2.1 +
            (q.1.2.2.2 * hPk q.1.2.1 + q.2 / (2 * q.1.1)) * (2 * q.1.1) + q.2 % (2 * q.1.1))
        encQ encUnary := by fun_prop
    have hsrc : ComputableInPolyTime
        (fun q : EstrinLvlIn × ℕ ↦
          q.1.2.2.1 + hOffUFan q.1.1 q.1.2.1 +
            (q.1.2.2.2 * (2 * q.1.1) + q.2 % (2 * q.1.1)) * hPk q.1.2.1 + q.2 / (2 * q.1.1))
        encQ encUnary := by fun_prop
    have hbody : ComputableInPolyTime
        (fun q : EstrinLvlIn × ℕ ↦
          ((false, q.1.2.2.1 + hOffUCopy q.1.1 q.1.2.1 +
              (q.1.2.2.2 * hPk q.1.2.1 + q.2 / (2 * q.1.1)) * (2 * q.1.1) + q.2 % (2 * q.1.1),
            [q.1.2.2.1 + hOffUFan q.1.1 q.1.2.1 +
              (q.1.2.2.2 * (2 * q.1.1) + q.2 % (2 * q.1.1)) * hPk q.1.2.1 + q.2 / (2 * q.1.1)]) :
            GateCode)) encQ encGateCode :=
      (ComputableInPolyTime.const false).prod
        (hdst.prod (ComputableInPolyTime.cons' hsrc (ComputableInPolyTime.const [])))
    exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
      ((ComputableInPolyTime.unary_mul' pt_hHalf
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hr)).trans
        ComputableInPolyTime.range)
  -- 4c: `hStageEstrinMul`
  have hmul : ComputableInPolyTime
      (fun p : EstrinLvlIn ↦ hStageEstrinMul p.1 p.2.1 p.2.2.1 p.2.2.2)
      encEstrinLvlIn (encList (encList encGateCode)) := by
    simp only [hStageEstrinMul_eq]
    have ha : ComputableInPolyTime
        (fun q : EstrinLvlIn × ℕ ↦
          q.1.2.2.1 + hOffVal q.1.1 q.1.2.1 +
            (q.1.2.2.2 * hPk q.1.2.1 + (2 * q.2 + 1)) * (2 * q.1.1)) encQ encUnary := by fun_prop
    have hb : ComputableInPolyTime
        (fun q : EstrinLvlIn × ℕ ↦
          q.1.2.2.1 + hOffUCopy q.1.1 q.1.2.1 +
            (q.1.2.2.2 * hPk q.1.2.1 + q.2) * (2 * q.1.1)) encQ encUnary := by fun_prop
    have hout : ComputableInPolyTime
        (fun q : EstrinLvlIn × ℕ ↦
          q.1.2.2.1 + hOffVal q.1.1 q.1.2.1 +
            ((q.1.2.2.2 + 1) * hPk q.1.2.1 + q.2) * (2 * q.1.1)) encQ encUnary := by fun_prop
    have hanc : ComputableInPolyTime
        (fun q : EstrinLvlIn × ℕ ↦
          q.1.2.2.1 + hOffEstAnc q.1.1 q.1.2.1 +
            (q.1.2.2.2 * hPk q.1.2.1 + q.2) * gfMulAncSize q.1.1) encQ encUnary := by fun_prop
    have hbody := computableInPolyTime_gfMulLayers.comp
      (hr'.prod (ha.prod (hb.prod (hout.prod hanc))))
    have hbls := ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
      (pt_hHalf.trans ComputableInPolyTime.range)
    exact computableInPolyTime_transposeBlocks (computableInPolyTime_gfMulDepth.comp hr) hbls
  -- 4d: `hStageEstrinAdd`
  have hadd : ComputableInPolyTime
      (fun p : EstrinLvlIn ↦ hStageEstrinAdd p.1 p.2.1 p.2.2.1 p.2.2.2)
      encEstrinLvlIn (encList encGateCode) := by
    simp only [hStageEstrinAdd_eq]
    have hD' := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hr'
    have hj := ComputableInPolyTime.unary_div' hq2 hD'
    have hb := ComputableInPolyTime.unary_mod' hq2 hD'
    have hdst : ComputableInPolyTime
        (fun q : EstrinLvlIn × ℕ ↦
          q.1.2.2.1 + hOffVal q.1.1 q.1.2.1 +
            ((q.1.2.2.2 + 1) * hPk q.1.2.1 + q.2 / (2 * q.1.1)) * (2 * q.1.1) +
            q.2 % (2 * q.1.1)) encQ encUnary := by fun_prop
    have hsrc : ComputableInPolyTime
        (fun q : EstrinLvlIn × ℕ ↦
          q.1.2.2.1 + hOffVal q.1.1 q.1.2.1 +
            (q.1.2.2.2 * hPk q.1.2.1 + 2 * (q.2 / (2 * q.1.1))) * (2 * q.1.1) +
            q.2 % (2 * q.1.1)) encQ encUnary := by fun_prop
    have hbody : ComputableInPolyTime
        (fun q : EstrinLvlIn × ℕ ↦
          ((false, q.1.2.2.1 + hOffVal q.1.1 q.1.2.1 +
              ((q.1.2.2.2 + 1) * hPk q.1.2.1 + q.2 / (2 * q.1.1)) * (2 * q.1.1) +
              q.2 % (2 * q.1.1),
            [q.1.2.2.1 + hOffVal q.1.1 q.1.2.1 +
              (q.1.2.2.2 * hPk q.1.2.1 + 2 * (q.2 / (2 * q.1.1))) * (2 * q.1.1) +
              q.2 % (2 * q.1.1)]) : GateCode)) encQ encGateCode :=
      (ComputableInPolyTime.const false).prod
        (hdst.prod (ComputableInPolyTime.cons' hsrc (ComputableInPolyTime.const [])))
    exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
      ((ComputableInPolyTime.unary_mul' pt_hHalf
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hr)).trans
        ComputableInPolyTime.range)
  simp only [hStageEstrinLevel_eq]
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hfan
        (ComputableInPolyTime.cons' hcopy (ComputableInPolyTime.const [])))
      hmul)
    (ComputableInPolyTime.cons' hadd (ComputableInPolyTime.const []))

private lemma pt_hStageEstrin :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ hStageEstrin p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encUnary)) (encList (encList encGateCode)) := by
  simp only [hStageEstrin_eq]
  let encP := encPair encUnary (encPair encUnary encUnary)
  let encQ := encPair encP encUnary
  have hq1 : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ q.1) encQ encP :=
    ComputableInPolyTime.id'.fst'
  have hq2 : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ q.2) encQ encUnary :=
    ComputableInPolyTime.id'.snd'
  have hbody := pt_hStageEstrinLevel.comp
    (hq1.fst'.prod (hq1.snd'.fst'.prod (hq1.snd'.snd'.prod hq2)))
  have hcnt : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ List.range (hLk p.2.1))
      encP (encList encUnary) :=
    (pt_hLk.comp ComputableInPolyTime.id'.snd'.fst').trans ComputableInPolyTime.range
  exact ComputableInPolyTime.flatMapWithInput hcnt hbody

private lemma pt_hslot_m :
    ComputableInPolyTime (fun p : HashSlotIn ↦ p.1) encHashSlotIn encUnary :=
  ComputableInPolyTime.id'.fst'

private lemma pt_hslot_r :
    ComputableInPolyTime (fun p : HashSlotIn ↦ p.2.1) encHashSlotIn encUnary :=
  ComputableInPolyTime.id'.snd'.fst'

private lemma pt_hslot_k :
    ComputableInPolyTime (fun p : HashSlotIn ↦ p.2.2.1.length) encHashSlotIn encUnary :=
  (ComputableInPolyTime.length_list encBits).comp ComputableInPolyTime.id'.snd'.snd'.fst'

private lemma pt_hslot_base :
    ComputableInPolyTime (fun p : HashSlotIn ↦ p.2.2.2.2) encHashSlotIn encUnary :=
  ComputableInPolyTime.id'.snd'.snd'.snd'.snd'

private lemma pt_hStageNzKick_pre :
    ComputableInPolyTime (fun p : HashSlotIn ↦
        [ (List.range (p.1 + 1)).map fun b ↦
            ((false, p.2.2.2.2 + hOffNzIn p.2.1 p.2.2.1.length + b,
              [p.2.2.2.1.1.getD b 0]) : GateCode),
          (List.range (hPm p.1)).map fun b ↦
            ((false, p.2.2.2.2 + hOffNzIn p.2.1 p.2.2.1.length + b, []) : GateCode) ])
      encHashSlotIn (encList (encList encGateCode)) := by
  let encQ := encPair encHashSlotIn encUnary
  have hm := pt_hslot_m; have hr := pt_hslot_r; have hk := pt_hslot_k; have hbase := pt_hslot_base
  have hq1 : ComputableInPolyTime (fun q : HashSlotIn × ℕ ↦ q.1) encQ encHashSlotIn :=
    ComputableInPolyTime.id'.fst'
  have hq2 : ComputableInPolyTime (fun q : HashSlotIn × ℕ ↦ q.2) encQ encUnary :=
    ComputableInPolyTime.id'.snd'
  have hoffNzIn := pt_hOffNzIn.comp (hr.prod hk)
  dsimp only [Function.comp_def] at hoffNzIn
  have hnzIn : ComputableInPolyTime
      (fun p : HashSlotIn ↦ p.2.2.2.2 + hOffNzIn p.2.1 p.2.2.1.length) encHashSlotIn encUnary :=
    ComputableInPolyTime.unary_add' hbase hoffNzIn
  have hnzInQ := hnzIn.comp hq1
  dsimp only [Function.comp_def] at hnzInQ
  have hnzCopy : ComputableInPolyTime
      (fun p : HashSlotIn ↦ (List.range (p.1 + 1)).map fun b ↦
        ((false, p.2.2.2.2 + hOffNzIn p.2.1 p.2.2.1.length + b, [p.2.2.2.1.1.getD b 0]) :
          GateCode)) encHashSlotIn (encList encGateCode) := by
    have hs1 : ComputableInPolyTime (fun q : HashSlotIn × ℕ ↦ q.1.2.2.2.1.1)
        encQ (encList encUnary) := hq1.snd'.snd'.snd'.fst'.fst'
    have hdst := ComputableInPolyTime.unary_add' hnzInQ hq2
    have hsrc := ComputableInPolyTime.listGetDWithInput hs1 hq2 0
    have hbody : ComputableInPolyTime
        (fun q : HashSlotIn × ℕ ↦
          ((false, q.1.2.2.2.2 + hOffNzIn q.1.2.1 q.1.2.2.1.length + q.2,
            [q.1.2.2.2.1.1.getD q.2 0]) : GateCode)) encQ encGateCode :=
      (ComputableInPolyTime.const false).prod
        (hdst.prod (ComputableInPolyTime.cons' hsrc (ComputableInPolyTime.const [])))
    exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
      ((ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 1)).trans
        ComputableInPolyTime.range)
  have hnzFlip : ComputableInPolyTime
      (fun p : HashSlotIn ↦ (List.range (hPm p.1)).map fun b ↦
        ((false, p.2.2.2.2 + hOffNzIn p.2.1 p.2.2.1.length + b, []) : GateCode))
      encHashSlotIn (encList encGateCode) := by
    have hdst := ComputableInPolyTime.unary_add' hnzInQ hq2
    have hbody : ComputableInPolyTime
        (fun q : HashSlotIn × ℕ ↦
          ((false, q.1.2.2.2.2 + hOffNzIn q.1.2.1 q.1.2.2.1.length + q.2, []) : GateCode))
        encQ encGateCode :=
      (ComputableInPolyTime.const false).prod (hdst.prod (ComputableInPolyTime.const []))
    have hPm' := pt_hPm.comp hm
    dsimp only [Function.comp_def] at hPm'
    exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
      (hPm'.trans ComputableInPolyTime.range)
  exact ComputableInPolyTime.cons' hnzCopy
    (ComputableInPolyTime.cons' hnzFlip (ComputableInPolyTime.const []))

private lemma pt_hStageNzKick_and :
    ComputableInPolyTime
      (fun p : HashSlotIn ↦ andTreeLayers (2 * (p.1 + 1) + 2)
        (p.2.2.2.2 + hOffNzIn p.2.1 p.2.2.1.length)
        (p.2.2.2.2 + hOffNzAnd p.1 p.2.1 p.2.2.1.length) (hLm p.1))
      encHashSlotIn (encList (encList encGateCode)) := by
  have hm := pt_hslot_m; have hr := pt_hslot_r; have hk := pt_hslot_k; have hbase := pt_hslot_base
  have hoffNzIn := pt_hOffNzIn.comp (hr.prod hk)
  have hoffNzAnd := pt_hOffNzAnd.comp (hm.prod (hr.prod hk))
  have hLm' := pt_hLm.comp hm
  dsimp only [Function.comp_def] at hoffNzIn hoffNzAnd hLm'
  have hnzIn := ComputableInPolyTime.unary_add' hbase hoffNzIn
  have hnzAndBase := ComputableInPolyTime.unary_add' hbase hoffNzAnd
  have hcap : ComputableInPolyTime (fun p : HashSlotIn ↦ 2 * (p.1 + 1) + 2)
      encHashSlotIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.const 2)
  exact computableInPolyTime_andTreeLayers hcap hnzIn hnzAndBase hLm'

private lemma pt_hStageNzKick_tail :
    ComputableInPolyTime (fun p : HashSlotIn ↦
        let isZeroW := binTreeOutWire
          (p.2.2.2.2 + hOffNzAnd p.1 p.2.1 p.2.2.1.length) (hPm p.1) (hLm p.1)
        let k := p.2.2.1.length
        [ [((false, hNotZeroW p.1 p.2.1 k p.2.2.2.2, [isZeroW]) : GateCode)],
          [((false, hNotZeroW p.1 p.2.1 k p.2.2.2.2, []) : GateCode)],
          [((false, hTmpKickW p.1 p.2.1 k p.2.2.2.2,
              [p.2.2.2.1.2, hNotZeroW p.1 p.2.1 k p.2.2.2.2]) : GateCode)],
          [((false, hKickW p.1 p.2.1 k p.2.2.2.2,
              [hTmpKickW p.1 p.2.1 k p.2.2.2.2,
               p.2.2.2.2 + hOffVal p.2.1 k + hLk k * hPk k * (2 * p.2.1)]) : GateCode)] ])
      encHashSlotIn (encList (encList encGateCode)) := by
  have hm := pt_hslot_m; have hr := pt_hslot_r; have hk := pt_hslot_k
  have hs2 : ComputableInPolyTime (fun p : HashSlotIn ↦ p.2.2.2.1.2) encHashSlotIn encUnary :=
    ComputableInPolyTime.id'.snd'.snd'.snd'.fst'.snd'
  have hbase := pt_hslot_base
  have hoffNzAnd := pt_hOffNzAnd.comp (hm.prod (hr.prod hk))
  have hPm' := pt_hPm.comp hm
  have hLm' := pt_hLm.comp hm
  have hAndSz' := pt_hAndSz.comp hm
  have hoffVal := pt_hOffVal.comp (hr.prod hk)
  have hLk' := pt_hLk.comp hk
  have hPk' := pt_hPk.comp hk
  dsimp only [Function.comp_def] at hoffNzAnd hPm' hLm' hAndSz' hoffVal hLk' hPk'
  have hnzAndBase := ComputableInPolyTime.unary_add' hbase hoffNzAnd
  have hisZero := pt_binTreeOutWire.comp (hnzAndBase.prod (hPm'.prod hLm'))
  dsimp only [Function.comp_def] at hisZero
  have hnotZ : ComputableInPolyTime (fun p : HashSlotIn ↦
      hNotZeroW p.1 p.2.1 p.2.2.1.length p.2.2.2.2) encHashSlotIn encUnary :=
    (ComputableInPolyTime.unary_add' hnzAndBase hAndSz').of_enc_eq fun p ↦ by
      apply congrArg encUnary; simp only [hNotZeroW_eq]
  have htmpK : ComputableInPolyTime (fun p : HashSlotIn ↦
      hTmpKickW p.1 p.2.1 p.2.2.1.length p.2.2.2.2) encHashSlotIn encUnary :=
    (ComputableInPolyTime.unary_add' hnotZ (ComputableInPolyTime.const 1)).of_enc_eq fun p ↦ by
      apply congrArg encUnary; simp only [hTmpKickW_eq]
  have hkick : ComputableInPolyTime (fun p : HashSlotIn ↦
      hKickW p.1 p.2.1 p.2.2.1.length p.2.2.2.2) encHashSlotIn encUnary :=
    (ComputableInPolyTime.unary_add' hnotZ (ComputableInPolyTime.const 2)).of_enc_eq fun p ↦ by
      apply congrArg encUnary; simp only [hKickW_eq]
  have hval0 := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' hbase hoffVal)
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' hLk' hPk')
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hr))
  have hfalse : ComputableInPolyTime (fun _ : HashSlotIn ↦ false) encHashSlotIn encBool :=
    ComputableInPolyTime.const false
  have hnilN : ComputableInPolyTime (fun _ : HashSlotIn ↦ ([] : List ℕ))
      encHashSlotIn (encList encUnary) := ComputableInPolyTime.const []
  have hnilG : ComputableInPolyTime (fun _ : HashSlotIn ↦ ([] : List GateCode))
      encHashSlotIn (encList encGateCode) := ComputableInPolyTime.const []
  have hg1 := ComputableInPolyTime.cons'
    (hfalse.prod (hnotZ.prod (ComputableInPolyTime.cons' hisZero hnilN))) hnilG
  have hg2 := ComputableInPolyTime.cons' (hfalse.prod (hnotZ.prod hnilN)) hnilG
  have hg3 := ComputableInPolyTime.cons'
    (hfalse.prod (htmpK.prod (ComputableInPolyTime.cons' hs2
      (ComputableInPolyTime.cons' hnotZ hnilN)))) hnilG
  have hg4 := ComputableInPolyTime.cons'
    (hfalse.prod (hkick.prod (ComputableInPolyTime.cons' htmpK
      (ComputableInPolyTime.cons' hval0 hnilN)))) hnilG
  exact ComputableInPolyTime.cons' hg1
    (ComputableInPolyTime.cons' hg2
      (ComputableInPolyTime.cons' hg3
        (ComputableInPolyTime.cons' hg4 (ComputableInPolyTime.const []))))

private lemma pt_hStageNzKick :
    ComputableInPolyTime (fun p : HashSlotIn ↦ hStageNzKick p.1 p.2.1 p.2.2.1.length
        p.2.2.2.1 p.2.2.2.2)
      encHashSlotIn (encList (encList encGateCode)) :=
  (ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' pt_hStageNzKick_pre pt_hStageNzKick_and)
    pt_hStageNzKick_tail).of_enc_eq fun _ ↦ congrArg (encList (encList encGateCode)) rfl

private lemma pt_slotHashPreLayers :
    ComputableInPolyTime
      (fun p : HashSlotIn ↦ slotHashPreLayers p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      encHashSlotIn (encList (encList encGateCode)) := by
  simp only [slotHashPreLayers_eq]
  have hr : ComputableInPolyTime (fun p : HashSlotIn ↦ p.2.1) encHashSlotIn encUnary :=
    ComputableInPolyTime.id'.snd'.fst'
  have hcs : ComputableInPolyTime (fun p : HashSlotIn ↦ p.2.2.1)
      encHashSlotIn (encList encBits) := ComputableInPolyTime.id'.snd'.snd'.fst'
  have hk : ComputableInPolyTime (fun p : HashSlotIn ↦ p.2.2.1.length) encHashSlotIn encUnary :=
    (ComputableInPolyTime.length_list encBits).comp hcs
  have hbase : ComputableInPolyTime (fun p : HashSlotIn ↦ p.2.2.2.2) encHashSlotIn encUnary :=
    ComputableInPolyTime.id'.snd'.snd'.snd'.snd'
  have hs1 := ComputableInPolyTime.cons' pt_hStageCopyU (ComputableInPolyTime.const [])
  have hs2 := pt_hStageSq.comp (hr.prod (hk.prod hbase))
  have hs3 := ComputableInPolyTime.cons' (pt_hStageInitVal.comp (hr.prod (hcs.prod hbase)))
    (ComputableInPolyTime.const [])
  have hs4 := pt_hStageEstrin.comp (hr.prod (hk.prod hbase))
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' hs1 hs2) hs3)
      hs4)
    pt_hStageNzKick

/-! ### Part 3: Polynomial-Time Computability of `substHashCircuit` -/

private abbrev HashLayerQueryIn := ℕ × ℕ × ℕ × List (List Bool) × List OracleSlot

private abbrev encHashLayerQueryIn : HashLayerQueryIn ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary
    (encPair (encList encBits) (encList encOracleSlot))))

private def substHashLayerQuery (W m r : ℕ) (coeffs : List (List Bool))
    (slots : List OracleSlot) : List (List GateCode) :=
  let stride := hashSlotStride m r coeffs.length
  let preD := slotHashPreDepth m r coeffs.length
  let preGs := transposeBlocks preD
    ((List.range slots.length).map fun j ↦
      slotHashPreLayers m r coeffs (slots.getD j ([], 0)) (W + j * stride))
  let kicks := (List.range slots.length).map fun j ↦
    hKickW m r coeffs.length (W + j * stride)
  preGs ++ parallelZLayers kicks ++ preGs.reverse.map List.reverse

private lemma pt_substHashLayerQuery :
    ComputableInPolyTime
      (fun p : HashLayerQueryIn ↦ substHashLayerQuery p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      encHashLayerQueryIn (encList (encList encGateCode)) := by
  unfold substHashLayerQuery
  let encQ := encPair encHashLayerQueryIn encUnary
  have hW : ComputableInPolyTime (fun p : HashLayerQueryIn ↦ p.1) encHashLayerQueryIn encUnary :=
    ComputableInPolyTime.id'.fst'
  have hm : ComputableInPolyTime (fun p : HashLayerQueryIn ↦ p.2.1) encHashLayerQueryIn encUnary :=
    ComputableInPolyTime.id'.snd'.fst'
  have hr : ComputableInPolyTime (fun p : HashLayerQueryIn ↦ p.2.2.1)
      encHashLayerQueryIn encUnary := ComputableInPolyTime.id'.snd'.snd'.fst'
  have hcs : ComputableInPolyTime (fun p : HashLayerQueryIn ↦ p.2.2.2.1)
      encHashLayerQueryIn (encList encBits) := ComputableInPolyTime.id'.snd'.snd'.snd'.fst'
  have hsl : ComputableInPolyTime (fun p : HashLayerQueryIn ↦ p.2.2.2.2)
      encHashLayerQueryIn (encList encOracleSlot) := ComputableInPolyTime.id'.snd'.snd'.snd'.snd'
  have hk : ComputableInPolyTime (fun p : HashLayerQueryIn ↦ p.2.2.2.1.length)
      encHashLayerQueryIn encUnary := (ComputableInPolyTime.length_list encBits).comp hcs
  have hS : ComputableInPolyTime (fun p : HashLayerQueryIn ↦ p.2.2.2.2.length)
      encHashLayerQueryIn encUnary := (ComputableInPolyTime.length_list encOracleSlot).comp hsl
  have hstride := computableInPolyTime_hashSlotStride.comp (hm.prod (hr.prod hk))
  have hpreD := computableInPolyTime_slotHashPreDepth.comp (hm.prod (hr.prod hk))
  have hq1 : ComputableInPolyTime (fun q : HashLayerQueryIn × ℕ ↦ q.1) encQ encHashLayerQueryIn :=
    ComputableInPolyTime.id'.fst'
  have hq2 : ComputableInPolyTime (fun q : HashLayerQueryIn × ℕ ↦ q.2) encQ encUnary :=
    ComputableInPolyTime.id'.snd'
  have hslotJ := ComputableInPolyTime.listGetDWithInput (hsl.comp hq1) hq2 ([], 0)
  have hbaseJ := ComputableInPolyTime.unary_add' (hW.comp hq1)
    (ComputableInPolyTime.unary_mul' hq2 (hstride.comp hq1))
  have hblockBody := pt_slotHashPreLayers.comp
    ((hm.comp hq1).prod ((hr.comp hq1).prod ((hcs.comp hq1).prod (hslotJ.prod hbaseJ))))
  have hblocks := ComputableInPolyTime.mapWith hblockBody ComputableInPolyTime.id'
    (hS.trans ComputableInPolyTime.range)
  have hpreGs := computableInPolyTime_transposeBlocks hpreD hblocks
  have hrevInner : ComputableInPolyTime (fun l : List GateCode ↦ l.reverse)
      (encList encGateCode) (encList encGateCode) :=
    ComputableInPolyTime.listReverseWithInput ComputableInPolyTime.id'
  have hrev := (ComputableInPolyTime.map hrevInner).comp
    (ComputableInPolyTime.listReverseWithInput hpreGs)
  have hkickBody : ComputableInPolyTime
      (fun q : HashLayerQueryIn × ℕ ↦
        hKickW q.1.2.1 q.1.2.2.1 q.1.2.2.2.1.length
          (q.1.1 + q.2 * hashSlotStride q.1.2.1 q.1.2.2.1 q.1.2.2.2.1.length))
      encQ encUnary := by
    simp only [hKickW_eq, hNotZeroW_eq]
    have hoff := pt_hOffNzAnd.comp ((hm.comp hq1).prod ((hr.comp hq1).prod (hk.comp hq1)))
    have hasz := pt_hAndSz.comp (hm.comp hq1)
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hbaseJ hoff) hasz)
      (ComputableInPolyTime.const 2)
  have hkicks := ComputableInPolyTime.mapWith hkickBody ComputableInPolyTime.id'
    (hS.trans ComputableInPolyTime.range)
  have hparZ : ComputableInPolyTime parallelZLayers (encList encUnary)
      (encList (encList encGateCode)) := by
    have hH := ComputableInPolyTime.map
      (by fun_prop : ComputableInPolyTime (fun k : ℕ ↦ ((true, k, []) : GateCode))
        encUnary encGateCode)
    have hX := ComputableInPolyTime.map
      (by fun_prop : ComputableInPolyTime (fun k : ℕ ↦ ((false, k, []) : GateCode))
        encUnary encGateCode)
    exact ComputableInPolyTime.cons' hH
      (ComputableInPolyTime.cons' hX
        (ComputableInPolyTime.cons' hH (ComputableInPolyTime.const [])))
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' hpreGs (hparZ.comp hkicks)) hrev

private abbrev HashFullIn := LayeredOracleCircuit × ℕ × List (List Bool)

private abbrev encHashFullIn : HashFullIn ↪ List Bool :=
  encPair encLayeredOracleCircuit (encPair encUnary (encList encBits))

private def substHashLayerFn (p : HashFullIn) (L : OracleLayer) : List (List GateCode) :=
  substHashLayer p.1.width p.1.queryWidth p.2.1 p.2.2 L

private lemma pt_locWidth :
    ComputableInPolyTime LayeredOracleCircuit.width encLayeredOracleCircuit encUnary := by
  open scoped LayeredOracleCircuit in fun_prop

private lemma pt_locQueryWidth :
    ComputableInPolyTime LayeredOracleCircuit.queryWidth encLayeredOracleCircuit encUnary := by
  open scoped LayeredOracleCircuit in fun_prop

private lemma pt_substHashLayerMap :
    ComputableInPolyTime (fun q : HashFullIn × OracleLayer ↦ substHashLayerFn q.1 q.2)
      (encPair encHashFullIn encOracleLayer) (encList (encList encGateCode)) := by
  let encQ := encPair encHashFullIn encOracleLayer
  have hq1 : ComputableInPolyTime (fun q : HashFullIn × OracleLayer ↦ q.1) encQ encHashFullIn :=
    ComputableInPolyTime.id'.fst'
  have hq2 : ComputableInPolyTime (fun q : HashFullIn × OracleLayer ↦ q.2) encQ encOracleLayer :=
    ComputableInPolyTime.id'.snd'
  have htoSum : ComputableInPolyTime
      (fun L : OracleLayer ↦ match L with | .gates gs => Sum.inl gs | .query sl => Sum.inr sl)
      encOracleLayer (encSum (encList encGateCode) (encList encOracleSlot)) := by
    open scoped LayeredOracleCircuit in
    exact ComputableInPolyTime.id'.of_enc_eq fun L ↦ by cases L <;> rfl
  have hleft : ComputableInPolyTime
      (fun z : (HashFullIn × OracleLayer) × List GateCode ↦ [z.2])
      (encPair encQ (encList encGateCode)) (encList (encList encGateCode)) :=
    ComputableInPolyTime.cons' ComputableInPolyTime.id'.snd' (ComputableInPolyTime.const [])
  have hright : ComputableInPolyTime
      (fun z : (HashFullIn × OracleLayer) × List OracleSlot ↦
        substHashLayerQuery z.1.1.1.width z.1.1.1.queryWidth z.1.1.2.1 z.1.1.2.2 z.2)
      (encPair encQ (encList encOracleSlot)) (encList (encList encGateCode)) := by
    let encZ := encPair encQ (encList encOracleSlot)
    have hp : ComputableInPolyTime (fun z : (HashFullIn × OracleLayer) × List OracleSlot ↦ z.1.1)
        encZ encHashFullIn := ComputableInPolyTime.id'.fst'.fst'
    have hC := hp.fst'
    have hW : ComputableInPolyTime
        (fun z : (HashFullIn × OracleLayer) × List OracleSlot ↦ z.1.1.1.width) encZ encUnary :=
      pt_locWidth.comp hC
    have hm : ComputableInPolyTime
        (fun z : (HashFullIn × OracleLayer) × List OracleSlot ↦ z.1.1.1.queryWidth)
        encZ encUnary := pt_locQueryWidth.comp hC
    have hr := hp.snd'.fst'
    have hcs := hp.snd'.snd'
    have hsl : ComputableInPolyTime
        (fun z : (HashFullIn × OracleLayer) × List OracleSlot ↦ z.2)
        encZ (encList encOracleSlot) := ComputableInPolyTime.id'.snd'
    have harg : ComputableInPolyTime
        (fun z : (HashFullIn × OracleLayer) × List OracleSlot ↦
          (z.1.1.1.width, z.1.1.1.queryWidth, z.1.1.2.1, z.1.1.2.2, z.2))
        encZ encHashLayerQueryIn := hW.prod (hm.prod (hr.prod (hcs.prod hsl)))
    exact (pt_substHashLayerQuery.comp harg).of_enc_eq fun _ ↦ rfl
  have hsum := ComputableInPolyTime.sumElimWithInput
    (left := fun (_ : HashFullIn × OracleLayer) gs ↦ [gs])
    (right := fun (q : HashFullIn × OracleLayer) sl ↦
      substHashLayerQuery q.1.1.width q.1.1.queryWidth q.1.2.1 q.1.2.2 sl)
    (htoSum.comp hq2) hleft hright
  exact hsum.of_enc_eq fun ⟨p, L⟩ ↦ by
    apply congrArg (encList (encList encGateCode))
    cases L with
    | gates gs => rfl
    | query sl => rfl

private lemma pt_substHashCircuitLayers :
    ComputableInPolyTime (fun p : HashFullIn ↦ p.1.layers) encHashFullIn
      (encList encOracleLayer) := by
  open scoped LayeredOracleCircuit in
  exact (by fun_prop : ComputableInPolyTime LayeredOracleCircuit.layers
    encLayeredOracleCircuit (encList encOracleLayer)).comp ComputableInPolyTime.id'.fst'

/-- Polynomial-time computability of `substHashCircuit`. -/
theorem computableInPolyTime_substHashCircuit :
    ComputableInPolyTime
      (fun p : LayeredOracleCircuit × ℕ × List (List Bool) ↦ substHashCircuit p.1 p.2.1 p.2.2)
      (encPair encLayeredOracleCircuit (encPair encUnary (encList encBits)))
      encLayeredCircuit := by
  open scoped LayeredCircuit LayeredOracleCircuit in
  have hC : ComputableInPolyTime (fun p : HashFullIn ↦ p.1) encHashFullIn
      encLayeredOracleCircuit := ComputableInPolyTime.id'.fst'
  have hW : ComputableInPolyTime (fun p : HashFullIn ↦ p.1.width) encHashFullIn encUnary :=
    (by fun_prop : ComputableInPolyTime LayeredOracleCircuit.width
      encLayeredOracleCircuit encUnary).comp hC
  have hm : ComputableInPolyTime (fun p : HashFullIn ↦ p.1.queryWidth) encHashFullIn encUnary :=
    (by fun_prop : ComputableInPolyTime LayeredOracleCircuit.queryWidth
      encLayeredOracleCircuit encUnary).comp hC
  have hr : ComputableInPolyTime (fun p : HashFullIn ↦ p.2.1) encHashFullIn encUnary :=
    ComputableInPolyTime.id'.snd'.fst'
  have hk : ComputableInPolyTime (fun p : HashFullIn ↦ p.2.2.length) encHashFullIn encUnary :=
    (ComputableInPolyTime.length_list encBits).comp ComputableInPolyTime.id'.snd'.snd'
  have hS := computableInPolyTime_maxParallelSlots.comp hC
  have hstride := computableInPolyTime_hashSlotStride.comp (hm.prod (hr.prod hk))
  have htotalW := ComputableInPolyTime.unary_add' hW (ComputableInPolyTime.unary_mul' hS hstride)
  have hlayers := ComputableInPolyTime.flatMapWithInput pt_substHashCircuitLayers
    pt_substHashLayerMap
  exact (encLayeredCircuit_mk_polyTime htotalW hlayers).of_enc_eq fun p ↦ by
    apply congrArg encLayeredCircuit
    simp only [substHashCircuit_eq]
    rfl

end Papers.arxiv_2608_19158
