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

public import Papers.arxiv_2608_19158.OracleCircuitPrims

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Polylogarithmic-Depth Reversible Prefix-Combine Comparator Tree

This module provides `ltTreeLayers`, a polynomial-time uniform, `(4 + 3 * L)`-layer reversible
associative prefix-combine binary comparator tree computing `(u == K, u < K)` on a bit register
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2608_19158.ltEqWire`, `ltLtWire`, `ltTreeLayers`.

## Main results

* `Papers.arxiv_2608_19158.length_ltTreeLayers`, `isClassical_ltTreeLayers`,
  `readBit_classicalRun_ltTreeLayers`, `computableInPolyTime_ltTreeLayers`.
-/

public section

open Cslib Cslib.Quantum Cslib.BitString Turing.MultiTapeTM

namespace Papers.arxiv_2608_19158

/-! ### Part 3: Polylog-Depth Prefix-Combine Comparator Tree (`ltTreeLayers`) -/

/-- Equality-flag wire for block `j` at level `r` of `ltTreeLayers`. -/
@[expose] def ltEqWire (ancBase stride r j : ℕ) : ℕ := ancBase + (2 * r) * stride + j

lemma ltEqWire_eq (ancBase stride r j : ℕ) :
    ltEqWire ancBase stride r j = ancBase + (2 * r) * stride + j := rfl

/-- Strict-less-than wire for block `j` at level `r` of `ltTreeLayers`. -/
@[expose] def ltLtWire (ancBase stride r j : ℕ) : ℕ := ancBase + (2 * r + 1) * stride + j

lemma ltLtWire_eq (ancBase stride r j : ℕ) :
    ltLtWire ancBase stride r j = ancBase + (2 * r + 1) * stride + j := rfl

/-- Computes `ltEqWire ancBase (2^L) L 0 = decide (u = K)` and
`ltLtWire ancBase (2^L) L 0 = decide (u < K)` for `u = lsbValue (qs.map (readBit x))` and
`K = lsbValue ((List.range qs.length).map fun j ↦ kBits.getD j false)` in `4 + 3 * L` layers. -/
@[expose] def ltTreeLayers (cap : ℕ) (qs : List ℕ) (kBits : List Bool) (ancBase L : ℕ) :
    List (List GateCode) :=
  let stride := cappedPow2 cap L
  let l0 : List GateCode :=
    (List.range qs.length).map fun j ↦ (false, ltEqWire ancBase stride 0 j, [qs.getD j 0])
  let l1 : List GateCode :=
    ((List.range stride).filter fun j ↦
      if j < qs.length then !(kBits.getD j false) else true).map fun j ↦
        (false, ltEqWire ancBase stride 0 j, [])
  let l2 : List GateCode :=
    ((List.range qs.length).filter fun j ↦ kBits.getD j false).map fun j ↦
      (false, ltLtWire ancBase stride 0 j, [qs.getD j 0])
  let l3 : List GateCode :=
    ((List.range qs.length).filter fun j ↦ kBits.getD j false).map fun j ↦
      (false, ltLtWire ancBase stride 0 j, [])
  let combine : List (List GateCode) :=
    (List.range L).flatMap fun r ↦
      let pairs := cappedPow2 cap (L - 1 - r)
      [ (List.range pairs).map fun j ↦
          (false, ltEqWire ancBase stride (r + 1) j,
            [ltEqWire ancBase stride r (2 * j + 1), ltEqWire ancBase stride r (2 * j)]),
        (List.range pairs).map fun j ↦
          (false, ltLtWire ancBase stride (r + 1) j, [ltLtWire ancBase stride r (2 * j + 1)]),
        (List.range pairs).map fun j ↦
          (false, ltLtWire ancBase stride (r + 1) j,
            [ltEqWire ancBase stride r (2 * j + 1), ltLtWire ancBase stride r (2 * j)]) ]
  [l0, l1, l2, l3] ++ combine

lemma ltTreeLayers_eq (cap : ℕ) (qs : List ℕ) (kBits : List Bool) (ancBase L : ℕ) :
    ltTreeLayers cap qs kBits ancBase L =
      let stride := cappedPow2 cap L
      let l0 : List GateCode :=
        (List.range qs.length).map fun j ↦ (false, ltEqWire ancBase stride 0 j, [qs.getD j 0])
      let l1 : List GateCode :=
        ((List.range stride).filter fun j ↦
          if j < qs.length then !(kBits.getD j false) else true).map fun j ↦
            (false, ltEqWire ancBase stride 0 j, [])
      let l2 : List GateCode :=
        ((List.range qs.length).filter fun j ↦ kBits.getD j false).map fun j ↦
          (false, ltLtWire ancBase stride 0 j, [qs.getD j 0])
      let l3 : List GateCode :=
        ((List.range qs.length).filter fun j ↦ kBits.getD j false).map fun j ↦
          (false, ltLtWire ancBase stride 0 j, [])
      let combine : List (List GateCode) :=
        (List.range L).flatMap fun r ↦
          let pairs := cappedPow2 cap (L - 1 - r)
          [ (List.range pairs).map fun j ↦
              (false, ltEqWire ancBase stride (r + 1) j,
                [ltEqWire ancBase stride r (2 * j + 1), ltEqWire ancBase stride r (2 * j)]),
            (List.range pairs).map fun j ↦
              (false, ltLtWire ancBase stride (r + 1) j, [ltLtWire ancBase stride r (2 * j + 1)]),
            (List.range pairs).map fun j ↦
              (false, ltLtWire ancBase stride (r + 1) j,
                [ltEqWire ancBase stride r (2 * j + 1), ltLtWire ancBase stride r (2 * j)]) ]
      [l0, l1, l2, l3] ++ combine := rfl

lemma length_ltTreeLayers (cap : ℕ) (qs : List ℕ) (kBits : List Bool) (ancBase L : ℕ) :
    (ltTreeLayers cap qs kBits ancBase L).length = 4 + 3 * L := by
  simp [ltTreeLayers, List.length_flatMap, List.map_const', List.sum_replicate, mul_comm]; omega

lemma isClassical_ltTreeLayers {m cap : ℕ} {qs : List ℕ} (kBits : List Bool) {ancBase L : ℕ}
    (hcap : 2 ^ L ≤ cap) (hlen : qs.length ≤ 2 ^ L)
    (hqs_nd : qs.Nodup) (hqs_lt : ∀ w ∈ qs, w < m)
    (hanc_lt : ancBase + 2 * (L + 1) * 2 ^ L ≤ m)
    (hdisj : ∀ w ∈ qs, w < ancBase ∨ ancBase + 2 * (L + 1) * 2 ^ L ≤ w) :
    (∀ layer ∈ ltTreeLayers cap qs kBits ancBase L, WellFormedGateLayer m layer) ∧
    (∀ layer ∈ ltTreeLayers cap qs kBits ancBase L, ∀ g ∈ layer, g.1 = false) := by
  have hstr : cappedPow2 cap L = 2 ^ L := by rw [cappedPow2_eq, min_eq_right hcap]
  have h1L : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
  have h2L : 2 * 2 ^ L ≤ 2 * (L + 1) * 2 ^ L := Nat.mul_le_mul_right _ (by omega)
  have hqget_mem : ∀ j < qs.length, qs.getD j 0 ∈ qs := fun j hj ↦ by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  have hqget_inj : ∀ i < qs.length, ∀ j < qs.length, qs.getD i 0 = qs.getD j 0 → i = j := by
    intro i hi j hj heq
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at heq
    exact (List.Nodup.getElem_inj_iff hqs_nd).mp heq
  constructor
  · intro layer hl
    simp only [ltTreeLayers, hstr, List.cons_append, List.nil_append, List.mem_cons,
      List.mem_flatMap, List.mem_range] at hl
    rcases hl with rfl | rfl | rfl | rfl | ⟨r, hr, hl'⟩
    · refine wellFormedGateLayer_cnot_range
        (fun j hj ↦ by simp only [ltEqWire]; nlinarith)
        (fun j hj ↦ hqs_lt _ (hqget_mem j hj))
        (fun i _ j _ h ↦ by simp only [ltEqWire] at h; omega)
        hqget_inj
        (fun i hi j hj ↦ by
          simp only [ltEqWire]
          rcases hdisj _ (hqget_mem j hj) with hd | hd <;> nlinarith)
    · refine wellFormedGateLayer_not_list (List.nodup_range.filter _)
        (fun j hj ↦ by
          have := List.mem_range.mp (List.mem_filter.mp hj).1
          simp only [ltEqWire]; nlinarith)
        (fun i _ j _ h ↦ by simp only [ltEqWire] at h; omega)
    · rw [wellFormedGateLayer_iff]
      refine ⟨?_, ?_⟩
      · intro g hg
        rcases List.mem_map.mp hg with ⟨j, hj, rfl⟩
        have hjn := List.mem_range.mp (List.mem_filter.mp hj).1
        have hdj := hdisj _ (hqget_mem j hjn)
        refine ⟨by simp, ?_, ?_⟩
        · simp only [ltLtWire, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
            not_false_eq_true, List.nodup_nil, and_true]
          intro h
          rcases hdj with hd | hd <;> nlinarith
        · intro w hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · simp only [ltLtWire]; nlinarith
          · exact hqs_lt _ (hqget_mem j hjn)
      · rw [List.flatMap_map, List.nodup_flatMap]
        refine ⟨fun j hj ↦ ?_, ?_⟩
        · have hjn := List.mem_range.mp (List.mem_filter.mp hj).1
          have hdj := hdisj _ (hqget_mem j hjn)
          simp only [gateCodeWires_eq, ltLtWire, List.nodup_cons, List.mem_singleton,
            List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
          intro h
          rcases hdj with hd | hd <;> nlinarith
        · refine List.Pairwise.imp_of_mem (fun {i j} hi hj hij ↦ ?_) (List.nodup_range.filter _)
          have hin := List.mem_range.mp (List.mem_filter.mp hi).1
          have hjn := List.mem_range.mp (List.mem_filter.mp hj).1
          intro w hw1 hw2
          simp only [gateCodeWires_eq, ltLtWire, List.mem_cons, List.not_mem_nil,
            or_false] at hw1 hw2
          rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
          · exact hij (by omega)
          · rcases hdisj _ (hqget_mem j hjn) with hd | hd <;> nlinarith
          · rcases hdisj _ (hqget_mem i hin) with hd | hd <;> nlinarith
          · exact hij (hqget_inj i hin j hjn h)
    · refine wellFormedGateLayer_not_list (List.nodup_range.filter _)
        (fun j hj ↦ by
          have := List.mem_range.mp (List.mem_filter.mp hj).1
          simp only [ltLtWire]; nlinarith)
        (fun i _ j _ h ↦ by simp only [ltLtWire] at h; omega)
    · have hp_le : 2 ^ (L - 1 - r) ≤ cap :=
        le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hcap
      have hp : cappedPow2 cap (L - 1 - r) = 2 ^ (L - 1 - r) := by
        rw [cappedPow2_eq, min_eq_right hp_le]
      have h2p : 2 * 2 ^ (L - 1 - r) ≤ 2 ^ L := by
        calc 2 * 2 ^ (L - 1 - r) = 2 ^ (L - 1 - r + 1) := by rw [pow_succ, mul_comm]
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [List.not_mem_nil, or_false] at hl'
      rcases hl' with rfl | rfl | rfl
      · simp only [hp]
        exact wellFormedGateLayer_toffoli_range
          (fun j hj ↦ by simp only [ltEqWire]; nlinarith)
          (fun j hj ↦ by simp only [ltEqWire]; nlinarith)
          (fun j hj ↦ by simp only [ltEqWire]; nlinarith)
          (fun i _ j _ h ↦ by simp only [ltEqWire] at h; omega)
          (fun i _ j _ h ↦ by simp only [ltEqWire] at h; omega)
          (fun i _ j _ h ↦ by simp only [ltEqWire] at h; omega)
          (fun i hi j hj ↦ by simp only [ltEqWire]; nlinarith)
          (fun i hi j hj ↦ by simp only [ltEqWire]; nlinarith)
          (fun i _ j _ ↦ by simp only [ltEqWire]; omega)
      · simp only [hp]
        exact wellFormedGateLayer_cnot_range
          (fun j hj ↦ by simp only [ltLtWire]; nlinarith)
          (fun j hj ↦ by simp only [ltLtWire]; nlinarith)
          (fun i _ j _ h ↦ by simp only [ltLtWire] at h; omega)
          (fun i _ j _ h ↦ by simp only [ltLtWire] at h; omega)
          (fun i hi j hj ↦ by simp only [ltLtWire]; nlinarith)
      · simp only [hp]
        exact wellFormedGateLayer_toffoli_range
          (fun j hj ↦ by simp only [ltLtWire]; nlinarith)
          (fun j hj ↦ by simp only [ltEqWire]; nlinarith)
          (fun j hj ↦ by simp only [ltLtWire]; nlinarith)
          (fun i _ j _ h ↦ by simp only [ltLtWire] at h; omega)
          (fun i _ j _ h ↦ by simp only [ltEqWire] at h; omega)
          (fun i _ j _ h ↦ by simp only [ltLtWire] at h; omega)
          (fun i hi j hj ↦ by simp only [ltLtWire, ltEqWire]; nlinarith)
          (fun i hi j hj ↦ by simp only [ltLtWire]; nlinarith)
          (fun i hi j hj ↦ by simp only [ltEqWire, ltLtWire]; nlinarith)
  · intro layer hl g hg
    simp only [ltTreeLayers, List.cons_append, List.nil_append, List.mem_cons,
      List.mem_flatMap, List.mem_range] at hl
    rcases hl with rfl | rfl | rfl | rfl | ⟨r, _, hl'⟩
    · rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; rfl
    · rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; rfl
    · rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; rfl
    · rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; rfl
    · simp only [List.not_mem_nil, or_false] at hl'
      rcases hl' with rfl | rfl | rfl <;> (rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; rfl)

private lemma lsbValue_append_bits (a b : List Bool) :
    lsbValue (a ++ b) = lsbValue a + 2 ^ a.length * lsbValue b := by
  induction a with
  | nil => simp [lsbValue]
  | cons x xs ih =>
    simp only [List.cons_append, lsbValue, List.length_cons, ih, pow_succ]
    cases x <;> simp [Bool.toNat] <;> ring

private lemma lsbValue_append_false (a : List Bool) (k : ℕ) :
    lsbValue (a ++ List.replicate k false) = lsbValue a := by
  rw [lsbValue_append_bits]
  have h0 : lsbValue (List.replicate k false) = 0 := by
    induction k with
    | zero => simp [lsbValue]
    | succ k ih => simp [List.replicate_succ, lsbValue, ih]
  rw [h0, mul_zero, add_zero]

private lemma readBit_classicalRun_cnot_filter {m : ℕ} {js : List ℕ} {dst src : ℕ → ℕ}
    (hnd : js.Nodup) (hdst_lt : ∀ j ∈ js, dst j < m)
    (hdst_inj : ∀ i ∈ js, ∀ j ∈ js, dst i = dst j → i = j)
    (hdisj : ∀ i ∈ js, ∀ j ∈ js, dst i ≠ src j)
    (x : Fin m → Bool) (q : ℕ) :
    readBit (GateCode.classicalRun (js.map fun j ↦ ((false, dst j, [src j]) : GateCode)) x) q =
      match js.find? fun j ↦ dst j == q with
      | some j => readBit x q ^^ readBit x (src j)
      | none => readBit x q := by
  induction js generalizing x with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, GateCode.classicalRun_cons, ih hnd.2
      (fun j hj ↦ hdst_lt j (List.mem_cons_of_mem a hj))
      (fun i hi j hj ↦ hdst_inj i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj))
      (fun i hi j hj ↦ hdisj i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj))]
    have hstep_q : ∀ u,
        readBit (GateCode.classicalStep (false, dst a, [src a]) x) u =
          if u = dst a ∧ dst a < m then readBit x u ^^ readBit x (src a) else readBit x u := by
      intro u
      rw [GateCode.readBit_classicalStep]
      by_cases h : u = dst a ∧ dst a < m <;> simp [h]
    simp only [List.find?_cons]
    by_cases hqa : dst a = q
    · subst hqa
      have hnone : (rest.find? fun j ↦ dst j == dst a) = none := by
        rw [List.find?_eq_none]
        intro j hj
        simp only [beq_iff_eq]
        intro heq
        exact hnd.1 (hdst_inj j (List.mem_cons_of_mem a hj) a (List.mem_cons_self ..) heq ▸ hj)
      rw [hnone]
      simp [hstep_q, hdst_lt a (List.mem_cons_self ..)]
    · rw [show (dst a == q) = false from beq_eq_false_iff_ne.mpr hqa]
      cases hf : rest.find? fun j ↦ dst j == q with
      | none =>
        dsimp only
        rw [hstep_q, ite_eq_right (by intro h; exact hqa h.1.symm)]
      | some j =>
        have hj := List.mem_of_find?_eq_some hf
        have hne_s : src j ≠ dst a := Ne.symm (hdisj a (List.mem_cons_self ..) j
          (List.mem_cons_of_mem a hj))
        dsimp only
        rw [hstep_q q, hstep_q (src j), ite_eq_right (by intro h; exact hqa h.1.symm),
          ite_eq_right (by intro h; exact hne_s h.1)]

private lemma readBit_classicalRun_ltTreeLayers_init {m : ℕ} {qs : List ℕ} (kBits : List Bool)
    {ancBase L : ℕ} (hlen : qs.length ≤ 2 ^ L)
    (hanc_lt : ancBase + 2 * (L + 1) * 2 ^ L ≤ m)
    (hdisj : ∀ w ∈ qs, w < ancBase ∨ ancBase + 2 * (L + 1) * 2 ^ L ≤ w)
    {x : Fin m → Bool}
    (hclean : ∀ q, ancBase ≤ q → q < ancBase + 2 * (L + 1) * 2 ^ L → readBit x q = false) :
    let uBit (j : ℕ) : Bool := if j < qs.length then readBit x (qs.getD j 0) else false
    let kBit (j : ℕ) : Bool := if j < qs.length then kBits.getD j false else false
    let uBlk (r j : ℕ) : ℕ :=
      lsbValue ((List.range (2 ^ r)).map fun d ↦ uBit (j * 2 ^ r + d))
    let kBlk (r j : ℕ) : ℕ :=
      lsbValue ((List.range (2 ^ r)).map fun d ↦ kBit (j * 2 ^ r + d))
    let l0 : List GateCode :=
      (List.range qs.length).map fun j ↦ (false, ltEqWire ancBase (2 ^ L) 0 j, [qs.getD j 0])
    let l1 : List GateCode :=
      ((List.range (2 ^ L)).filter fun j ↦
        if j < qs.length then !(kBits.getD j false) else true).map fun j ↦
          (false, ltEqWire ancBase (2 ^ L) 0 j, [])
    let l2 : List GateCode :=
      ((List.range qs.length).filter fun j ↦ kBits.getD j false).map fun j ↦
        (false, ltLtWire ancBase (2 ^ L) 0 j, [qs.getD j 0])
    let l3 : List GateCode :=
      ((List.range qs.length).filter fun j ↦ kBits.getD j false).map fun j ↦
        (false, ltLtWire ancBase (2 ^ L) 0 j, [])
    let yInit := GateCode.classicalRun (l0 ++ l1 ++ l2 ++ l3) x
    (∀ j < 2 ^ L, readBit yInit (ltEqWire ancBase (2 ^ L) 0 j) = decide (uBlk 0 j = kBlk 0 j)) ∧
    (∀ j < 2 ^ L, readBit yInit (ltLtWire ancBase (2 ^ L) 0 j) = decide (uBlk 0 j < kBlk 0 j)) ∧
    (∀ q, (q < ancBase ∨ ancBase + 2 * 2 ^ L ≤ q) → readBit yInit q = readBit x q) := by
  have h1L : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
  have h2L : 2 * 2 ^ L ≤ 2 * (L + 1) * 2 ^ L := Nat.mul_le_mul_right _ (by omega)
  have hqget_mem : ∀ j < qs.length, qs.getD j 0 ∈ qs := fun j hj ↦ by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  dsimp only
  let uBit (j : ℕ) : Bool := if j < qs.length then readBit x (qs.getD j 0) else false
  let kBit (j : ℕ) : Bool := if j < qs.length then kBits.getD j false else false
  let uBlk (r j : ℕ) : ℕ :=
    lsbValue ((List.range (2 ^ r)).map fun d ↦ uBit (j * 2 ^ r + d))
  let kBlk (r j : ℕ) : ℕ :=
    lsbValue ((List.range (2 ^ r)).map fun d ↦ kBit (j * 2 ^ r + d))
  let l0 : List GateCode :=
    (List.range qs.length).map fun j ↦ (false, ltEqWire ancBase (2 ^ L) 0 j, [qs.getD j 0])
  let l1 : List GateCode :=
    ((List.range (2 ^ L)).filter fun j ↦
      if j < qs.length then !(kBits.getD j false) else true).map fun j ↦
        (false, ltEqWire ancBase (2 ^ L) 0 j, [])
  let l2 : List GateCode :=
    ((List.range qs.length).filter fun j ↦ kBits.getD j false).map fun j ↦
      (false, ltLtWire ancBase (2 ^ L) 0 j, [qs.getD j 0])
  let l3 : List GateCode :=
    ((List.range qs.length).filter fun j ↦ kBits.getD j false).map fun j ↦
      (false, ltLtWire ancBase (2 ^ L) 0 j, [])
  set yInit := GateCode.classicalRun (l0 ++ l1 ++ l2 ++ l3) x
  set z0 := GateCode.classicalRun l0 x
  set z1 := GateCode.classicalRun l1 z0
  set z2 := GateCode.classicalRun l2 z1
  have hz0 : ∀ q, readBit z0 q =
      if ancBase ≤ q ∧ q < ancBase + qs.length then
        readBit x (qs.getD (q - ancBase) 0)
      else readBit x q := fun q ↦ by
    rw [readBit_classicalRun_cnot_range (fun j hj ↦ by simp [ltEqWire]; nlinarith)
      (fun i _ j _ h ↦ by simp [ltEqWire] at h; omega)
      (fun i hi j hj ↦ by
        simp only [ltEqWire]
        rcases hdisj _ (hqget_mem j hj) with hd | hd <;> nlinarith)]
    by_cases hq : ancBase ≤ q ∧ q < ancBase + qs.length
    · have hfind : ((List.range qs.length).find? fun j ↦
          ltEqWire ancBase (2 ^ L) 0 j == q) = some (q - ancBase) := by
        rw [List.find?_eq_some_iff_append]
        refine ⟨by simp [ltEqWire]; omega, List.range (q - ancBase),
          (List.range (qs.length - 1 - (q - ancBase))).map ((q - ancBase + 1) + ·), ?_, ?_⟩
        · have hsp : qs.length = (q - ancBase) + (1 + (qs.length - 1 - (q - ancBase))) := by
            omega
          conv_lhs => rw [hsp, List.range_add, List.range_add]
          simp [List.map_map, Function.comp_def, add_assoc]
        · intro j hj; have := List.mem_range.mp hj; simp [ltEqWire]; omega
      rw [hfind, ite_eq_left hq]
      dsimp only
      rw [hclean q hq.1 (by nlinarith), Bool.false_xor]
    · have hnone : ((List.range qs.length).find? fun j ↦
          ltEqWire ancBase (2 ^ L) 0 j == q) = none := by
        rw [List.find?_eq_none]
        intro j hj; have := List.mem_range.mp hj; simp [ltEqWire]; omega
      rw [hnone, ite_eq_right hq]
  have hz1 : ∀ q, readBit z1 q =
      if ancBase ≤ q ∧ q < ancBase + 2 ^ L then
        decide (uBit (q - ancBase) = kBit (q - ancBase))
      else readBit x q := fun q ↦ by
    rw [readBit_classicalRun_not_list (List.nodup_range.filter _)
      (fun j hj ↦ by
        have := List.mem_range.mp (List.mem_filter.mp hj).1; simp [ltEqWire]; nlinarith)
      (fun i _ j _ h ↦ by simp [ltEqWire] at h; omega)]
    by_cases hq : ancBase ≤ q ∧ q < ancBase + 2 ^ L
    · rw [ite_eq_left hq, hz0 q]
      have hex : (∃ j ∈ (List.range (2 ^ L)).filter (fun j ↦
            if j < qs.length then !(kBits.getD j false) else true),
          ltEqWire ancBase (2 ^ L) 0 j = q) ↔
          (if q - ancBase < qs.length then !(kBits.getD (q - ancBase) false) else true) = true := by
        constructor
        · rintro ⟨j, hj, heq⟩
          simp only [ltEqWire, mul_zero, zero_mul, add_zero] at heq
          have hjeq : j = q - ancBase := by omega
          subst hjeq; exact (List.mem_filter.mp hj).2
        · intro h
          exact ⟨q - ancBase, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), h⟩,
            by simp [ltEqWire]; omega⟩
      rw [if_congr hex rfl rfl]
      by_cases hql : q - ancBase < qs.length
      · simp only [hql, ↓reduceIte, show ancBase ≤ q ∧ q < ancBase + qs.length by omega,
          and_self, uBit, kBit]
        cases readBit x (qs.getD (q - ancBase) 0) <;> cases kBits.getD (q - ancBase) false <;>
          decide
      · simp only [hql, ↓reduceIte, show ¬(ancBase ≤ q ∧ q < ancBase + qs.length) by omega,
          hclean q hq.1 (by nlinarith), uBit, kBit]
        decide
    · have hnot : ¬∃ j ∈ (List.range (2 ^ L)).filter (fun j ↦
          if j < qs.length then !(kBits.getD j false) else true),
          ltEqWire ancBase (2 ^ L) 0 j = q := by
        rintro ⟨j, hj, heq⟩
        have := List.mem_range.mp (List.mem_filter.mp hj).1
        simp only [ltEqWire, mul_zero, zero_mul, add_zero] at heq; omega
      rw [ite_eq_right hnot, ite_eq_right hq, hz0 q, ite_eq_right (by omega)]
  have hz2 : ∀ q, readBit z2 q =
      if ancBase + 2 ^ L ≤ q ∧ q < ancBase + 2 ^ L + qs.length then
        if kBits.getD (q - (ancBase + 2 ^ L)) false then
          readBit x (qs.getD (q - (ancBase + 2 ^ L)) 0)
        else false
      else readBit z1 q := fun q ↦ by
    rw [readBit_classicalRun_cnot_filter (List.nodup_range.filter _)
      (fun j hj ↦ by
        have := List.mem_range.mp (List.mem_filter.mp hj).1; simp [ltLtWire]; nlinarith)
      (fun i _ j _ h ↦ by simp [ltLtWire] at h; omega)
      (fun i hi j hj ↦ by
        have hin := List.mem_range.mp (List.mem_filter.mp hi).1
        have hjn := List.mem_range.mp (List.mem_filter.mp hj).1
        simp only [ltLtWire]
        rcases hdisj _ (hqget_mem j hjn) with hd | hd <;> nlinarith)]
    by_cases hq : ancBase + 2 ^ L ≤ q ∧ q < ancBase + 2 ^ L + qs.length
    · rw [ite_eq_left hq]
      set j := q - (ancBase + 2 ^ L)
      have hqclean : readBit z1 q = false := by
        rw [hz1 q, ite_eq_right (by omega)]; exact hclean q (by omega) (by nlinarith)
      have hqsrc : readBit z1 (qs.getD j 0) = readBit x (qs.getD j 0) := by
        rw [hz1, ite_eq_right]
        rintro ⟨h1, h2⟩
        rcases hdisj _ (hqget_mem j (by omega)) with hd | hd <;> nlinarith
      by_cases hk : kBits.getD j false = true
      · have hfind : (((List.range qs.length).filter fun k ↦ kBits.getD k false).find?
            fun k ↦ ltLtWire ancBase (2 ^ L) 0 k == q) = some j := by
          rw [List.find?_eq_some_iff_append]
          have hmem : j ∈ (List.range qs.length).filter fun k ↦ kBits.getD k false :=
            List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hk⟩
          obtain ⟨as, bs, hab⟩ := List.append_of_mem hmem
          refine ⟨by simp [ltLtWire, j]; omega, as, bs, hab, fun k hka ↦ ?_⟩
          have hnd : ((List.range qs.length).filter fun k ↦ kBits.getD k false).Nodup :=
            List.nodup_range.filter _
          rw [hab, List.nodup_append] at hnd
          have hne : k ≠ j := fun heq ↦ by
            subst heq; exact hnd.2.2 j hka j (List.mem_cons_self ..) rfl
          simp [ltLtWire]; omega
        rw [hfind, ite_eq_left hk]
        dsimp only
        rw [hqclean, hqsrc, Bool.false_xor]
      · have hnone : (((List.range qs.length).filter fun k ↦ kBits.getD k false).find?
            fun k ↦ ltLtWire ancBase (2 ^ L) 0 k == q) = none := by
          rw [List.find?_eq_none]
          intro k hk'
          have hkm := List.mem_filter.mp hk'
          simp only [ltLtWire, beq_iff_eq]
          intro heq
          have : k = j := by omega
          subst this; exact hk hkm.2
        rw [hnone, ite_eq_right hk]
        exact hqclean
    · have hnone : (((List.range qs.length).filter fun k ↦ kBits.getD k false).find?
          fun k ↦ ltLtWire ancBase (2 ^ L) 0 k == q) = none := by
        rw [List.find?_eq_none]
        intro k hk'
        have := List.mem_range.mp (List.mem_filter.mp hk').1
        simp [ltLtWire]; omega
      rw [hnone, ite_eq_right hq]
  have hz3 : ∀ q, readBit yInit q =
      if ancBase + 2 ^ L ≤ q ∧ q < ancBase + 2 * 2 ^ L then
        !uBit (q - (ancBase + 2 ^ L)) && kBit (q - (ancBase + 2 ^ L))
      else readBit z1 q := fun q ↦ by
    have hy3 : yInit = GateCode.classicalRun l3 z2 := by
      simp [yInit, z2, z1, z0, GateCode.classicalRun_append]
    rw [hy3, readBit_classicalRun_not_list (List.nodup_range.filter _)
      (fun j hj ↦ by
        have := List.mem_range.mp (List.mem_filter.mp hj).1; simp [ltLtWire]; nlinarith)
      (fun i _ j _ h ↦ by simp [ltLtWire] at h; omega)]
    by_cases hq : ancBase + 2 ^ L ≤ q ∧ q < ancBase + 2 * 2 ^ L
    · rw [ite_eq_left hq]
      set j := q - (ancBase + 2 ^ L)
      have hex : (∃ k ∈ (List.range qs.length).filter (fun k ↦ kBits.getD k false),
          ltLtWire ancBase (2 ^ L) 0 k = q) ↔ j < qs.length ∧ kBits.getD j false = true := by
        constructor
        · rintro ⟨k, hk, heq⟩
          have hkm := List.mem_filter.mp hk
          simp only [ltLtWire, mul_zero, zero_add, one_mul] at heq
          have : k = j := by omega
          subst this; exact ⟨List.mem_range.mp hkm.1, hkm.2⟩
        · rintro ⟨hjl, hk⟩
          exact ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjl, hk⟩, by simp [ltLtWire, j]; omega⟩
      rw [if_congr hex rfl rfl, hz2 q]
      by_cases hjl : j < qs.length
      · simp only [hjl, true_and, show ancBase + 2 ^ L ≤ q ∧ q < ancBase + 2 ^ L + qs.length by
            omega, ↓reduceIte, uBit, kBit, j]
        cases kBits.getD (q - (ancBase + 2 ^ L)) false <;>
          cases readBit x (qs.getD (q - (ancBase + 2 ^ L)) 0) <;> decide
      · simp only [hjl, false_and, ↓reduceIte,
          show ¬(ancBase + 2 ^ L ≤ q ∧ q < ancBase + 2 ^ L + qs.length) by omega,
          hz1 q, show ¬(ancBase ≤ q ∧ q < ancBase + 2 ^ L) by omega,
          hclean q (by omega) (by nlinarith), uBit, kBit]
        decide
    · have hnot : ¬∃ k ∈ (List.range qs.length).filter (fun k ↦ kBits.getD k false),
          ltLtWire ancBase (2 ^ L) 0 k = q := by
        rintro ⟨k, hk, heq⟩
        have := List.mem_range.mp (List.mem_filter.mp hk).1
        simp only [ltLtWire, mul_zero, zero_add, one_mul] at heq; omega
      rw [ite_eq_right hnot, ite_eq_right hq, hz2 q, ite_eq_right (by omega)]
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hz3, ite_eq_right (by simp [ltEqWire]; omega), hz1, ite_eq_left (by simp [ltEqWire]; omega)]
    have hsub : ltEqWire ancBase (2 ^ L) 0 j - ancBase = j := by simp [ltEqWire]
    rw [hsub]
    simp only [pow_zero, List.range_one, List.map_singleton, mul_one, add_zero, lsbValue,
      uBit, kBit]
    by_cases hjl : j < qs.length
    · simp only [hjl, ↓reduceIte]
      cases readBit x (qs.getD j 0) <;> cases kBits.getD j false <;> decide
    · simp only [hjl, ↓reduceIte]
  · rw [hz3, ite_eq_left (by simp [ltLtWire]; omega)]
    have hsub : ltLtWire ancBase (2 ^ L) 0 j - (ancBase + 2 ^ L) = j := by simp [ltLtWire]
    rw [hsub]
    simp only [pow_zero, List.range_one, List.map_singleton, mul_one, add_zero, lsbValue,
      uBit, kBit]
    by_cases hjl : j < qs.length
    · simp only [hjl, ↓reduceIte]
      cases readBit x (qs.getD j 0) <;> cases kBits.getD j false <;> decide
    · simp only [hjl, ↓reduceIte]; decide
  · rw [hz3, ite_eq_right (by omega), hz1, ite_eq_right (by omega)]

lemma readBit_classicalRun_ltTreeLayers {m cap : ℕ} {qs : List ℕ} (kBits : List Bool)
    {ancBase L : ℕ} (hcap : 2 ^ L ≤ cap) (hlen : qs.length ≤ 2 ^ L)
    (hanc_lt : ancBase + 2 * (L + 1) * 2 ^ L ≤ m)
    (hdisj : ∀ w ∈ qs, w < ancBase ∨ ancBase + 2 * (L + 1) * 2 ^ L ≤ w)
    {x : Fin m → Bool}
    (hclean : ∀ q, ancBase ≤ q → q < ancBase + 2 * (L + 1) * 2 ^ L → readBit x q = false) :
    let y := GateCode.classicalRun (ltTreeLayers cap qs kBits ancBase L).flatten x
    let u := lsbValue (qs.map (readBit x))
    let K := lsbValue ((List.range qs.length).map fun j ↦ kBits.getD j false)
    readBit y (ltEqWire ancBase (cappedPow2 cap L) L 0) = decide (u = K) ∧
    readBit y (ltLtWire ancBase (cappedPow2 cap L) L 0) = decide (u < K) ∧
    ∀ q, (q < ancBase ∨ ancBase + 2 * (L + 1) * 2 ^ L ≤ q) → readBit y q = readBit x q := by
  have hstr : cappedPow2 cap L = 2 ^ L := by rw [cappedPow2_eq, min_eq_right hcap]
  have h1L : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
  let uBit (j : ℕ) : Bool := if j < qs.length then readBit x (qs.getD j 0) else false
  let kBit (j : ℕ) : Bool := if j < qs.length then kBits.getD j false else false
  let uBlk (r j : ℕ) : ℕ :=
    lsbValue ((List.range (2 ^ r)).map fun d ↦ uBit (j * 2 ^ r + d))
  let kBlk (r j : ℕ) : ℕ :=
    lsbValue ((List.range (2 ^ r)).map fun d ↦ kBit (j * 2 ^ r + d))
  let l0 : List GateCode :=
    (List.range qs.length).map fun j ↦ (false, ltEqWire ancBase (2 ^ L) 0 j, [qs.getD j 0])
  let l1 : List GateCode :=
    ((List.range (2 ^ L)).filter fun j ↦
      if j < qs.length then !(kBits.getD j false) else true).map fun j ↦
        (false, ltEqWire ancBase (2 ^ L) 0 j, [])
  let l2 : List GateCode :=
    ((List.range qs.length).filter fun j ↦ kBits.getD j false).map fun j ↦
      (false, ltLtWire ancBase (2 ^ L) 0 j, [qs.getD j 0])
  let l3 : List GateCode :=
    ((List.range qs.length).filter fun j ↦ kBits.getD j false).map fun j ↦
      (false, ltLtWire ancBase (2 ^ L) 0 j, [])
  set yInit := GateCode.classicalRun (l0 ++ l1 ++ l2 ++ l3) x
  have hyInit := readBit_classicalRun_ltTreeLayers_init kBits hlen hanc_lt hdisj hclean
  -- Inductive step across the `L` combine levels.
  let combBlock (r : ℕ) : List (List GateCode) :=
    let pairs := cappedPow2 cap (L - 1 - r)
    [ (List.range pairs).map fun j ↦
        (false, ltEqWire ancBase (2 ^ L) (r + 1) j,
          [ltEqWire ancBase (2 ^ L) r (2 * j + 1), ltEqWire ancBase (2 ^ L) r (2 * j)]),
      (List.range pairs).map fun j ↦
        (false, ltLtWire ancBase (2 ^ L) (r + 1) j,
          [ltLtWire ancBase (2 ^ L) r (2 * j + 1)]),
      (List.range pairs).map fun j ↦
        (false, ltLtWire ancBase (2 ^ L) (r + 1) j,
          [ltEqWire ancBase (2 ^ L) r (2 * j + 1), ltLtWire ancBase (2 ^ L) r (2 * j)]) ]
  have hind : ∀ t ≤ L,
      let y := GateCode.classicalRun (((List.range t).flatMap combBlock).flatten) yInit
      (∀ r ≤ t, ∀ j < 2 ^ (L - r),
        readBit y (ltEqWire ancBase (2 ^ L) r j) = decide (uBlk r j = kBlk r j) ∧
        readBit y (ltLtWire ancBase (2 ^ L) r j) = decide (uBlk r j < kBlk r j)) ∧
      (∀ q, (q < ancBase ∨ ancBase + 2 * (t + 1) * 2 ^ L ≤ q) → readBit y q = readBit x q) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun r hr j hj ↦ ?_, fun q hq ↦ hyInit.2.2 q (by simpa using hq)⟩
      have hr0 : r = 0 := by omega
      subst hr0
      simp only [Nat.sub_zero] at hj
      exact ⟨hyInit.1 j hj, hyInit.2.1 j hj⟩
    | succ t ih =>
      intro ht
      have ⟨ih_val, ih_out⟩ := ih (by omega)
      set y₀ := GateCode.classicalRun (((List.range t).flatMap combBlock).flatten) yInit
      have hp_le : 2 ^ (L - 1 - t) ≤ cap :=
        le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hcap
      have hp : cappedPow2 cap (L - 1 - t) = 2 ^ (L - 1 - t) := by
        rw [cappedPow2_eq, min_eq_right hp_le]
      have h2p : 2 * 2 ^ (L - 1 - t) ≤ 2 ^ L := by
        calc 2 * 2 ^ (L - 1 - t) = 2 ^ (L - 1 - t + 1) := by rw [pow_succ, mul_comm]
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow_step : 2 ^ (L - 1 - t) = 2 ^ (L - (t + 1)) := by congr 1; omega
      have htl : 2 * (t + 2) * 2 ^ L ≤ 2 * (L + 1) * 2 ^ L := Nat.mul_le_mul_right _ (by omega)
      have hstepL : (2 * (t + 1) + 1) * 2 ^ L + 2 ^ L = 2 * (t + 2) * 2 ^ L := by ring
      have hstepL0 : 2 * (t + 1) * 2 ^ L + 2 * 2 ^ L = 2 * (t + 2) * 2 ^ L := by ring
      have hflat : (((List.range (t + 1)).flatMap combBlock).flatten) =
          (((List.range t).flatMap combBlock).flatten) ++
            ((List.range (2 ^ (L - 1 - t))).map fun j ↦
              ((false, ltEqWire ancBase (2 ^ L) (t + 1) j,
                [ltEqWire ancBase (2 ^ L) t (2 * j + 1),
                 ltEqWire ancBase (2 ^ L) t (2 * j)]) : GateCode)) ++
            ((List.range (2 ^ (L - 1 - t))).map fun j ↦
              ((false, ltLtWire ancBase (2 ^ L) (t + 1) j,
                [ltLtWire ancBase (2 ^ L) t (2 * j + 1)]) : GateCode)) ++
            ((List.range (2 ^ (L - 1 - t))).map fun j ↦
              ((false, ltLtWire ancBase (2 ^ L) (t + 1) j,
                [ltEqWire ancBase (2 ^ L) t (2 * j + 1),
                 ltLtWire ancBase (2 ^ L) t (2 * j)]) : GateCode)) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatten_append]
        simp [combBlock, hp, List.append_assoc]
      set gEq := (List.range (2 ^ (L - 1 - t))).map fun j ↦
        ((false, ltEqWire ancBase (2 ^ L) (t + 1) j,
          [ltEqWire ancBase (2 ^ L) t (2 * j + 1),
           ltEqWire ancBase (2 ^ L) t (2 * j)]) : GateCode)
      set gLt1 := (List.range (2 ^ (L - 1 - t))).map fun j ↦
        ((false, ltLtWire ancBase (2 ^ L) (t + 1) j,
          [ltLtWire ancBase (2 ^ L) t (2 * j + 1)]) : GateCode)
      set gLt2 := (List.range (2 ^ (L - 1 - t))).map fun j ↦
        ((false, ltLtWire ancBase (2 ^ L) (t + 1) j,
          [ltEqWire ancBase (2 ^ L) t (2 * j + 1),
           ltLtWire ancBase (2 ^ L) t (2 * j)]) : GateCode)
      set y₁ := GateCode.classicalRun gEq y₀
      set y₂ := GateCode.classicalRun gLt1 y₁
      set y₃ := GateCode.classicalRun gLt2 y₂
      have hy_eq : GateCode.classicalRun (((List.range (t + 1)).flatMap combBlock).flatten) yInit =
          y₃ := by simp [y₃, y₂, y₁, y₀, hflat, GateCode.classicalRun_append]
      have hy₁ : ∀ q, readBit y₁ q =
          if ancBase + (2 * (t + 1)) * 2 ^ L ≤ q ∧
              q < ancBase + (2 * (t + 1)) * 2 ^ L + 2 ^ (L - 1 - t) then
            let j := q - (ancBase + (2 * (t + 1)) * 2 ^ L)
            readBit y₀ (ltEqWire ancBase (2 ^ L) t (2 * j + 1)) &&
              readBit y₀ (ltEqWire ancBase (2 ^ L) t (2 * j))
          else readBit y₀ q := fun q ↦ by
        rw [readBit_classicalRun_toffoli_range (fun j hj ↦ by simp [ltEqWire]; nlinarith)
          (fun i _ j _ h ↦ by simp [ltEqWire] at h; omega)
          (fun i hi j hj ↦ by simp [ltEqWire]; nlinarith)
          (fun i hi j hj ↦ by simp [ltEqWire]; nlinarith)]
        by_cases hq : ancBase + (2 * (t + 1)) * 2 ^ L ≤ q ∧
            q < ancBase + (2 * (t + 1)) * 2 ^ L + 2 ^ (L - 1 - t)
        · set j := q - (ancBase + (2 * (t + 1)) * 2 ^ L)
          have hfind : ((List.range (2 ^ (L - 1 - t))).find? fun k ↦
              ltEqWire ancBase (2 ^ L) (t + 1) k == q) = some j := by
            rw [List.find?_eq_some_iff_append]
            refine ⟨by simp [ltEqWire, j]; omega, List.range j,
              (List.range (2 ^ (L - 1 - t) - 1 - j)).map ((j + 1) + ·), ?_, ?_⟩
            · have hsp : 2 ^ (L - 1 - t) = j + (1 + (2 ^ (L - 1 - t) - 1 - j)) := by omega
              conv_lhs => rw [hsp, List.range_add, List.range_add]
              simp [List.map_map, Function.comp_def, add_assoc]
            · intro k hk; have := List.mem_range.mp hk; simp [ltEqWire]; omega
          rw [hfind, ite_eq_left hq]
          dsimp only
          have hcleanq : readBit y₀ q = false := by
            rw [ih_out q (Or.inr (by nlinarith only [hq, h2p]))]
            exact hclean q (by omega) (by omega)
          rw [hcleanq, Bool.false_xor]
        · have hnone : ((List.range (2 ^ (L - 1 - t))).find? fun k ↦
              ltEqWire ancBase (2 ^ L) (t + 1) k == q) = none := by
            rw [List.find?_eq_none]
            intro k hk; have := List.mem_range.mp hk; simp [ltEqWire]; omega
          rw [hnone, ite_eq_right hq]
      have hy₂ : ∀ q, readBit y₂ q =
          if ancBase + (2 * (t + 1) + 1) * 2 ^ L ≤ q ∧
              q < ancBase + (2 * (t + 1) + 1) * 2 ^ L + 2 ^ (L - 1 - t) then
            let j := q - (ancBase + (2 * (t + 1) + 1) * 2 ^ L)
            readBit y₀ (ltLtWire ancBase (2 ^ L) t (2 * j + 1))
          else readBit y₁ q := fun q ↦ by
        rw [readBit_classicalRun_cnot_range (fun j hj ↦ by simp [ltLtWire]; nlinarith)
          (fun i _ j _ h ↦ by simp [ltLtWire] at h; omega)
          (fun i hi j hj ↦ by simp [ltLtWire]; nlinarith)]
        by_cases hq : ancBase + (2 * (t + 1) + 1) * 2 ^ L ≤ q ∧
            q < ancBase + (2 * (t + 1) + 1) * 2 ^ L + 2 ^ (L - 1 - t)
        · set j := q - (ancBase + (2 * (t + 1) + 1) * 2 ^ L)
          have hjlt : j < 2 ^ (L - 1 - t) := by omega
          have hfind : ((List.range (2 ^ (L - 1 - t))).find? fun k ↦
              ltLtWire ancBase (2 ^ L) (t + 1) k == q) = some j := by
            rw [List.find?_eq_some_iff_append]
            refine ⟨by simp [ltLtWire, j]; omega, List.range j,
              (List.range (2 ^ (L - 1 - t) - 1 - j)).map ((j + 1) + ·), ?_, ?_⟩
            · have hsp : 2 ^ (L - 1 - t) = j + (1 + (2 ^ (L - 1 - t) - 1 - j)) := by omega
              conv_lhs => rw [hsp, List.range_add, List.range_add]
              simp [List.map_map, Function.comp_def, add_assoc]
            · intro k hk; have := List.mem_range.mp hk; simp [ltLtWire]; omega
          rw [hfind, ite_eq_left hq]
          dsimp only
          have hcleanq : readBit y₁ q = false := by
            rw [hy₁ q,
              ite_eq_right (by rintro ⟨h1, h2⟩; nlinarith only [hq, h1, h2, h2p]),
              ih_out q (Or.inr (by nlinarith only [hq, h1L]))]
            exact hclean q (by omega) (by omega)
          have hsrc : readBit y₁ (ltLtWire ancBase (2 ^ L) t (2 * j + 1)) =
              readBit y₀ (ltLtWire ancBase (2 ^ L) t (2 * j + 1)) := by
            rw [hy₁, ite_eq_right (by
              simp only [ltLtWire]; rintro ⟨h1, h2⟩; nlinarith only [h1, h2, h2p, hjlt])]
          rw [hcleanq, hsrc, Bool.false_xor]
        · have hnone : ((List.range (2 ^ (L - 1 - t))).find? fun k ↦
              ltLtWire ancBase (2 ^ L) (t + 1) k == q) = none := by
            rw [List.find?_eq_none]
            intro k hk; have := List.mem_range.mp hk; simp [ltLtWire]; omega
          rw [hnone, ite_eq_right hq]
      have hy₃ : ∀ q, readBit y₃ q =
          if ancBase + (2 * (t + 1) + 1) * 2 ^ L ≤ q ∧
              q < ancBase + (2 * (t + 1) + 1) * 2 ^ L + 2 ^ (L - 1 - t) then
            let j := q - (ancBase + (2 * (t + 1) + 1) * 2 ^ L)
            readBit y₀ (ltLtWire ancBase (2 ^ L) t (2 * j + 1)) ^^
              (readBit y₀ (ltEqWire ancBase (2 ^ L) t (2 * j + 1)) &&
               readBit y₀ (ltLtWire ancBase (2 ^ L) t (2 * j)))
          else readBit y₁ q := fun q ↦ by
        rw [readBit_classicalRun_toffoli_range (fun j hj ↦ by simp [ltLtWire]; nlinarith)
          (fun i _ j _ h ↦ by simp [ltLtWire] at h; omega)
          (fun i hi j hj ↦ by simp [ltLtWire, ltEqWire]; nlinarith)
          (fun i hi j hj ↦ by simp [ltLtWire]; nlinarith)]
        by_cases hq : ancBase + (2 * (t + 1) + 1) * 2 ^ L ≤ q ∧
            q < ancBase + (2 * (t + 1) + 1) * 2 ^ L + 2 ^ (L - 1 - t)
        · set j := q - (ancBase + (2 * (t + 1) + 1) * 2 ^ L)
          have hjlt : j < 2 ^ (L - 1 - t) := by omega
          have hfind : ((List.range (2 ^ (L - 1 - t))).find? fun k ↦
              ltLtWire ancBase (2 ^ L) (t + 1) k == q) = some j := by
            rw [List.find?_eq_some_iff_append]
            refine ⟨by simp [ltLtWire, j]; omega, List.range j,
              (List.range (2 ^ (L - 1 - t) - 1 - j)).map ((j + 1) + ·), ?_, ?_⟩
            · have hsp : 2 ^ (L - 1 - t) = j + (1 + (2 ^ (L - 1 - t) - 1 - j)) := by omega
              conv_lhs => rw [hsp, List.range_add, List.range_add]
              simp [List.map_map, Function.comp_def, add_assoc]
            · intro k hk; have := List.mem_range.mp hk; simp [ltLtWire]; omega
          rw [hfind, ite_eq_left hq]
          dsimp only
          rw [hy₂ q, ite_eq_left hq]
          have hs1 : readBit y₂ (ltEqWire ancBase (2 ^ L) t (2 * j + 1)) =
              readBit y₀ (ltEqWire ancBase (2 ^ L) t (2 * j + 1)) := by
            rw [hy₂,
              ite_eq_right (by
                simp only [ltEqWire]; rintro ⟨h1, h2⟩; nlinarith only [h1, h2, h2p, hjlt]),
              hy₁,
              ite_eq_right (by
                simp only [ltEqWire]; rintro ⟨h1, h2⟩; nlinarith only [h1, h2, h2p, hjlt])]
          have hs2 : readBit y₂ (ltLtWire ancBase (2 ^ L) t (2 * j)) =
              readBit y₀ (ltLtWire ancBase (2 ^ L) t (2 * j)) := by
            rw [hy₂,
              ite_eq_right (by
                simp only [ltLtWire]; rintro ⟨h1, h2⟩; nlinarith only [h1, h2, h2p, hjlt]),
              hy₁,
              ite_eq_right (by
                simp only [ltLtWire]; rintro ⟨h1, h2⟩; nlinarith only [h1, h2, h2p, hjlt])]
          rw [hs1, hs2]
        · have hnone : ((List.range (2 ^ (L - 1 - t))).find? fun k ↦
              ltLtWire ancBase (2 ^ L) (t + 1) k == q) = none := by
            rw [List.find?_eq_none]
            intro k hk; have := List.mem_range.mp hk; simp [ltLtWire]; omega
          rw [hnone, ite_eq_right hq, hy₂ q, ite_eq_right hq]
      rw [hy_eq]
      refine ⟨fun r hr j hj ↦ ?_, fun q hq ↦ ?_⟩
      · by_cases hrt : r = t + 1
        · subst hrt
          have hj' : j < 2 ^ (L - 1 - t) := by rwa [hpow_step]
          have h2j0 : 2 * j < 2 ^ (L - t) := by
            have : 2 * 2 ^ (L - 1 - t) = 2 ^ (L - t) := by
              rw [show L - t = (L - 1 - t) + 1 by omega, pow_succ, mul_comm]
            omega
          have h2j1 : 2 * j + 1 < 2 ^ (L - t) := by
            have : 2 * 2 ^ (L - 1 - t) = 2 ^ (L - t) := by
              rw [show L - t = (L - 1 - t) + 1 by omega, pow_succ, mul_comm]
            omega
          have hL0 := ih_val t le_rfl (2 * j) h2j0
          have hH0 := ih_val t le_rfl (2 * j + 1) h2j1
          have hU_split : uBlk (t + 1) j = uBlk t (2 * j) + 2 ^ (2 ^ t) * uBlk t (2 * j + 1) := by
            unfold uBlk
            have hsp : List.range (2 ^ (t + 1)) =
                List.range (2 ^ t) ++ (List.range (2 ^ t)).map (2 ^ t + ·) := by
              rw [pow_succ, mul_two, List.range_add]
            rw [hsp, List.map_append, lsbValue_append_bits, List.length_map, List.length_range,
              List.map_map]
            congr 1
            · congr 1; refine List.map_congr_left fun d _ ↦ ?_; congr 1; ring_nf
            · congr 2; refine List.map_congr_left fun d _ ↦ ?_
              simp only [Function.comp_def]; congr 1; ring_nf
          have hK_split : kBlk (t + 1) j = kBlk t (2 * j) + 2 ^ (2 ^ t) * kBlk t (2 * j + 1) := by
            unfold kBlk
            have hsp : List.range (2 ^ (t + 1)) =
                List.range (2 ^ t) ++ (List.range (2 ^ t)).map (2 ^ t + ·) := by
              rw [pow_succ, mul_two, List.range_add]
            rw [hsp, List.map_append, lsbValue_append_bits, List.length_map, List.length_range,
              List.map_map]
            congr 1
            · congr 1; refine List.map_congr_left fun d _ ↦ ?_; congr 1; ring_nf
            · congr 2; refine List.map_congr_left fun d _ ↦ ?_
              simp only [Function.comp_def]; congr 1; ring_nf
          have hU_lt : uBlk t (2 * j) < 2 ^ (2 ^ t) := by
            simpa using lsbValue_lt_two_pow
              ((List.range (2 ^ t)).map fun d ↦ uBit (2 * j * 2 ^ t + d))
          have hK_lt : kBlk t (2 * j) < 2 ^ (2 ^ t) := by
            simpa using lsbValue_lt_two_pow
              ((List.range (2 ^ t)).map fun d ↦ kBit (2 * j * 2 ^ t + d))
          constructor
          · rw [hy₃,
              ite_eq_right (by
                simp only [ltEqWire]; rintro ⟨h1, h2⟩; nlinarith only [h1, h2, h2p, hj']),
              hy₁, ite_eq_left (by simp [ltEqWire]; omega)]
            have hsub :
                ltEqWire ancBase (2 ^ L) (t + 1) j - (ancBase + 2 * (t + 1) * 2 ^ L) = j := by
              simp [ltEqWire]
            simp only [hsub, hH0.1, hL0.1]
            rw [hU_split, hK_split]
            by_cases h1 : uBlk t (2 * j + 1) = kBlk t (2 * j + 1) <;>
              by_cases h2 : uBlk t (2 * j) = kBlk t (2 * j)
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2]
            · have : uBlk t (2 * j) + 2 ^ 2 ^ t * uBlk t (2 * j + 1) ≠
                  kBlk t (2 * j) + 2 ^ 2 ^ t * kBlk t (2 * j + 1) := by
                intro heq
                rcases lt_or_gt_of_ne h1 with hlt | hgt
                · have hle : 2 ^ 2 ^ t * (uBlk t (2 * j + 1) + 1) ≤
                      2 ^ 2 ^ t * kBlk t (2 * j + 1) := Nat.mul_le_mul_left _ hlt
                  nlinarith only [heq, hU_lt, hK_lt, hle]
                · have hle : 2 ^ 2 ^ t * (kBlk t (2 * j + 1) + 1) ≤
                      2 ^ 2 ^ t * uBlk t (2 * j + 1) := Nat.mul_le_mul_left _ hgt
                  nlinarith only [heq, hU_lt, hK_lt, hle]
              simp [h1, h2, this]
          · rw [hy₃, ite_eq_left (by simp [ltLtWire]; omega)]
            have hsub : ltLtWire ancBase (2 ^ L) (t + 1) j -
                (ancBase + (2 * (t + 1) + 1) * 2 ^ L) = j := by simp [ltLtWire]
            simp only [hsub, hH0.1, hH0.2, hL0.2]
            rw [hU_split, hK_split]
            rcases lt_trichotomy (uBlk t (2 * j + 1)) (kBlk t (2 * j + 1)) with hlt | heq | hgt
            · have hlt' : uBlk t (2 * j) + 2 ^ 2 ^ t * uBlk t (2 * j + 1) <
                  kBlk t (2 * j) + 2 ^ 2 ^ t * kBlk t (2 * j + 1) := by
                have hle : 2 ^ 2 ^ t * (uBlk t (2 * j + 1) + 1) ≤ 2 ^ 2 ^ t * kBlk t (2 * j + 1) :=
                  Nat.mul_le_mul_left _ hlt
                nlinarith only [hU_lt, hK_lt, hle]
              simp [hlt, hlt', ne_of_lt hlt]
            · rw [heq]
              by_cases h2 : uBlk t (2 * j) < kBlk t (2 * j) <;> simp [h2]
            · have hgt' : ¬(uBlk t (2 * j) + 2 ^ 2 ^ t * uBlk t (2 * j + 1) <
                  kBlk t (2 * j) + 2 ^ 2 ^ t * kBlk t (2 * j + 1)) := by
                have hle : 2 ^ 2 ^ t * (kBlk t (2 * j + 1) + 1) ≤ 2 ^ 2 ^ t * uBlk t (2 * j + 1) :=
                  Nat.mul_le_mul_left _ hgt
                nlinarith only [hU_lt, hK_lt, hle]
              simp [not_lt.mpr hgt.le, ne_of_gt hgt, hgt']
        · have hr' : r ≤ t := by omega
          have hjL : j < 2 ^ L := lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) (by omega))
          have hrt_mul : (2 * r + 2) * 2 ^ L ≤ 2 * (t + 1) * 2 ^ L :=
            Nat.mul_le_mul_right _ (by omega)
          constructor
          · rw [hy₃,
              ite_eq_right (by
                simp only [ltEqWire]; rintro ⟨h1, h2⟩; nlinarith only [h1, h2, hjL, hrt_mul, h1L]),
              hy₁,
              ite_eq_right (by
                simp only [ltEqWire]; rintro ⟨h1, h2⟩; nlinarith only [h1, h2, hjL, hrt_mul, h1L])]
            exact (ih_val r hr' j hj).1
          · rw [hy₃,
              ite_eq_right (by
                simp only [ltLtWire]; rintro ⟨h1, h2⟩; nlinarith only [h1, h2, hjL, hrt_mul, h1L]),
              hy₁,
              ite_eq_right (by
                simp only [ltLtWire]; rintro ⟨h1, h2⟩; nlinarith only [h1, h2, hjL, hrt_mul, h1L])]
            exact (ih_val r hr' j hj).2
      · rw [hy₃,
          ite_eq_right (by
            rintro ⟨h1, h2⟩; rcases hq with hq | hq <;> nlinarith only [hq, h1, h2, h2p]),
          hy₁,
          ite_eq_right (by
            rintro ⟨h1, h2⟩; rcases hq with hq | hq <;> nlinarith only [hq, h1, h2, h2p])]
        exact ih_out q (by
          rcases hq with hq | hq
          · exact Or.inl hq
          · exact Or.inr (by nlinarith only [hq, h1L]))
  have hflat_all : (ltTreeLayers cap qs kBits ancBase L).flatten =
      (l0 ++ l1 ++ l2 ++ l3) ++ ((List.range L).flatMap combBlock).flatten := by
    simp [ltTreeLayers, hstr, l0, l1, l2, l3, combBlock, List.append_assoc]
  have ⟨hres, hout⟩ := hind L le_rfl
  have h0 := hres L le_rfl 0 (by simp)
  have hu_eq : uBlk L 0 = lsbValue (qs.map (readBit x)) := by
    unfold uBlk
    have hsp : List.range (2 ^ L) =
        List.range qs.length ++ (List.range (2 ^ L - qs.length)).map (qs.length + ·) := by
      conv_lhs => rw [show 2 ^ L = qs.length + (2 ^ L - qs.length) by omega, List.range_add]
    rw [hsp, List.map_append]
    have hrep : ((List.range (2 ^ L - qs.length)).map (qs.length + ·)).map
        (fun d ↦ uBit (0 * 2 ^ L + d)) = List.replicate (2 ^ L - qs.length) false := by
      rw [List.map_map]
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp [uBit]
    rw [hrep, lsbValue_append_false]
    congr 1
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.length_map, List.length_range] at hi
    simp [uBit, hi]
  have hk_eq : kBlk L 0 = lsbValue ((List.range qs.length).map fun j ↦ kBits.getD j false) := by
    unfold kBlk
    have hsp : List.range (2 ^ L) =
        List.range qs.length ++ (List.range (2 ^ L - qs.length)).map (qs.length + ·) := by
      conv_lhs => rw [show 2 ^ L = qs.length + (2 ^ L - qs.length) by omega, List.range_add]
    rw [hsp, List.map_append]
    have hrep : ((List.range (2 ^ L - qs.length)).map (qs.length + ·)).map
        (fun d ↦ kBit (0 * 2 ^ L + d)) = List.replicate (2 ^ L - qs.length) false := by
      rw [List.map_map]
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp [kBit]
    rw [hrep, lsbValue_append_false]
    congr 1
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.length_map, List.length_range] at hi
    simp [kBit, hi]
  dsimp only
  rw [hflat_all, GateCode.classicalRun_append, hstr]
  rw [hu_eq, hk_eq] at h0
  exact ⟨h0.1, h0.2, hout⟩

/-- Polynomial-time computability of `ltTreeLayers`. -/
lemma computableInPolyTime_ltTreeLayers {α : Type} {enc : α ↪ List Bool}
    {cap ancBase L : α → ℕ} {qs : α → List ℕ} {kBits : α → List Bool}
    (hcap : ComputableInPolyTime cap enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encUnary))
    (hk : ComputableInPolyTime kBits enc encBits)
    (hanc : ComputableInPolyTime ancBase enc encUnary)
    (hL : ComputableInPolyTime L enc encUnary) :
    ComputableInPolyTime (fun a ↦ ltTreeLayers (cap a) (qs a) (kBits a) (ancBase a) (L a))
      enc (encList (encList encGateCode)) := by
  have hkList : ComputableInPolyTime kBits enc (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp hk
  have hstr : ComputableInPolyTime (fun a ↦ cappedPow2 (cap a) (L a)) enc encUnary :=
    computableInPolyTime_cappedPow2.comp (hcap.prod hL)
  have hlen : ComputableInPolyTime (fun a ↦ (qs a).length) enc encUnary := by fun_prop
  have hl0 : ComputableInPolyTime (fun a ↦
      (List.range (qs a).length).map fun j ↦
        ((false, ltEqWire (ancBase a) (cappedPow2 (cap a) (L a)) 0 j,
          [(qs a).getD j 0]) : GateCode))
      enc (encList encGateCode) := by
    have hgate : ComputableInPolyTime (fun p : α × ℕ ↦
        ((false, ltEqWire (ancBase p.1) (cappedPow2 (cap p.1) (L p.1)) 0 p.2,
          [(qs p.1).getD p.2 0]) : GateCode))
        (encPair enc encUnary) encGateCode := by
      have hp1 : ComputableInPolyTime (fun p : α × ℕ ↦ p.1) (encPair enc encUnary) enc :=
        ComputableInPolyTime.id'.fst'
      have hj : ComputableInPolyTime (fun p : α × ℕ ↦ p.2) (encPair enc encUnary) encUnary :=
        ComputableInPolyTime.id'.snd'
      have hqget : ComputableInPolyTime (fun p : α × ℕ ↦ (qs p.1).getD p.2 0)
          (encPair enc encUnary) encUnary :=
        ComputableInPolyTime.listGetDWithInput (hqs.comp hp1) hj 0
      have hanc1 := hanc.comp hp1
      have hstr1 := hstr.comp hp1
      unfold ltEqWire
      fun_prop
    exact ComputableInPolyTime.mapWith hgate ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hlen)
  have hl1 : ComputableInPolyTime (fun a ↦
      ((List.range (cappedPow2 (cap a) (L a))).filter fun j ↦
        if j < (qs a).length then !((kBits a).getD j false) else true).map fun j ↦
          ((false, ltEqWire (ancBase a) (cappedPow2 (cap a) (L a)) 0 j, []) : GateCode))
      enc (encList encGateCode) := by
    have hflt : ComputableInPolyTime (fun a ↦
        (List.range (cappedPow2 (cap a) (L a))).filter fun j ↦
          if j < (qs a).length then !((kBits a).getD j false) else true)
        enc (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hstr) ?_
      have hp1 : ComputableInPolyTime (fun p : α × ℕ ↦ p.1) (encPair enc encUnary) enc :=
        ComputableInPolyTime.id'.fst'
      have hj : ComputableInPolyTime (fun p : α × ℕ ↦ p.2) (encPair enc encUnary) encUnary :=
        ComputableInPolyTime.id'.snd'
      have hcond : ComputableInPolyTime (fun p : α × ℕ ↦ decide (p.2 < (qs p.1).length))
          (encPair enc encUnary) encBool := by have := hlen.comp hp1; fun_prop
      have hkget : ComputableInPolyTime (fun p : α × ℕ ↦ !((kBits p.1).getD p.2 false))
          (encPair enc encUnary) encBool := by
        have hg := ComputableInPolyTime.listGetDWithInput (hkList.comp hp1) hj false
        fun_prop
      have hite := ComputableInPolyTime.ite' hcond hkget (ComputableInPolyTime.const true)
      simpa only [decide_eq_true_eq] using hite
    have hgate : ComputableInPolyTime (fun p : α × ℕ ↦
        ((false, ltEqWire (ancBase p.1) (cappedPow2 (cap p.1) (L p.1)) 0 p.2, []) : GateCode))
        (encPair enc encUnary) encGateCode := by
      have hp1 : ComputableInPolyTime (fun p : α × ℕ ↦ p.1) (encPair enc encUnary) enc :=
        ComputableInPolyTime.id'.fst'
      have hj : ComputableInPolyTime (fun p : α × ℕ ↦ p.2) (encPair enc encUnary) encUnary :=
        ComputableInPolyTime.id'.snd'
      have hanc1 := hanc.comp hp1
      have hstr1 := hstr.comp hp1
      unfold ltEqWire; fun_prop
    exact ComputableInPolyTime.mapWith hgate ComputableInPolyTime.id' hflt
  have hfltK : ComputableInPolyTime (fun a ↦
      (List.range (qs a).length).filter fun j ↦ (kBits a).getD j false) enc (encList encUnary) :=
    ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hlen)
      (ComputableInPolyTime.listGetDWithInput (hkList.comp ComputableInPolyTime.id'.fst')
        ComputableInPolyTime.id'.snd' false)
  have hl2 : ComputableInPolyTime (fun a ↦
      ((List.range (qs a).length).filter fun j ↦ (kBits a).getD j false).map fun j ↦
        ((false, ltLtWire (ancBase a) (cappedPow2 (cap a) (L a)) 0 j,
          [(qs a).getD j 0]) : GateCode))
      enc (encList encGateCode) := by
    have hgate : ComputableInPolyTime (fun p : α × ℕ ↦
        ((false, ltLtWire (ancBase p.1) (cappedPow2 (cap p.1) (L p.1)) 0 p.2,
          [(qs p.1).getD p.2 0]) : GateCode))
        (encPair enc encUnary) encGateCode := by
      have hp1 : ComputableInPolyTime (fun p : α × ℕ ↦ p.1) (encPair enc encUnary) enc :=
        ComputableInPolyTime.id'.fst'
      have hj : ComputableInPolyTime (fun p : α × ℕ ↦ p.2) (encPair enc encUnary) encUnary :=
        ComputableInPolyTime.id'.snd'
      have hqget := ComputableInPolyTime.listGetDWithInput (hqs.comp hp1) hj 0
      have hanc1 := hanc.comp hp1
      have hstr1 := hstr.comp hp1
      unfold ltLtWire; fun_prop
    exact ComputableInPolyTime.mapWith hgate ComputableInPolyTime.id' hfltK
  have hl3 : ComputableInPolyTime (fun a ↦
      ((List.range (qs a).length).filter fun j ↦ (kBits a).getD j false).map fun j ↦
        ((false, ltLtWire (ancBase a) (cappedPow2 (cap a) (L a)) 0 j, []) : GateCode))
      enc (encList encGateCode) := by
    have hgate : ComputableInPolyTime (fun p : α × ℕ ↦
        ((false, ltLtWire (ancBase p.1) (cappedPow2 (cap p.1) (L p.1)) 0 p.2, []) : GateCode))
        (encPair enc encUnary) encGateCode := by
      have hp1 : ComputableInPolyTime (fun p : α × ℕ ↦ p.1) (encPair enc encUnary) enc :=
        ComputableInPolyTime.id'.fst'
      have hj : ComputableInPolyTime (fun p : α × ℕ ↦ p.2) (encPair enc encUnary) encUnary :=
        ComputableInPolyTime.id'.snd'
      have hanc1 := hanc.comp hp1
      have hstr1 := hstr.comp hp1
      unfold ltLtWire; fun_prop
    exact ComputableInPolyTime.mapWith hgate ComputableInPolyTime.id' hfltK
  have hcomb : ComputableInPolyTime (fun a ↦
      (List.range (L a)).flatMap fun r ↦
        let stride := cappedPow2 (cap a) (L a)
        let pairs := cappedPow2 (cap a) (L a - 1 - r)
        [ (List.range pairs).map fun j ↦
            ((false, ltEqWire (ancBase a) stride (r + 1) j,
              [ltEqWire (ancBase a) stride r (2 * j + 1),
               ltEqWire (ancBase a) stride r (2 * j)]) : GateCode),
          (List.range pairs).map fun j ↦
            ((false, ltLtWire (ancBase a) stride (r + 1) j,
              [ltLtWire (ancBase a) stride r (2 * j + 1)]) : GateCode),
          (List.range pairs).map fun j ↦
            ((false, ltLtWire (ancBase a) stride (r + 1) j,
              [ltEqWire (ancBase a) stride r (2 * j + 1),
               ltLtWire (ancBase a) stride r (2 * j)]) : GateCode) ])
      enc (encList (encList encGateCode)) := by
    let encP := encPair enc encUnary
    have hp1 : ComputableInPolyTime (fun p : α × ℕ ↦ p.1) encP enc := ComputableInPolyTime.id'.fst'
    have hr : ComputableInPolyTime (fun p : α × ℕ ↦ p.2) encP encUnary :=
      ComputableInPolyTime.id'.snd'
    have hL1 := hL.comp hp1
    have hstr1 := hstr.comp hp1
    have hpairs : ComputableInPolyTime
        (fun p : α × ℕ ↦ cappedPow2 (cap p.1) (L p.1 - 1 - p.2)) encP encUnary :=
      computableInPolyTime_cappedPow2.comp ((hcap.comp hp1).prod (by fun_prop))
    have hq1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ q.1) (encPair encP encUnary) encP :=
      ComputableInPolyTime.id'.fst'
    have hj : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ q.2) (encPair encP encUnary) encUnary :=
      ComputableInPolyTime.id'.snd'
    have hanc' := hanc.comp (hp1.comp hq1)
    have hstr' := hstr1.comp hq1
    have hr' := hr.comp hq1
    have hg1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦
        ((false, ltEqWire (ancBase q.1.1) (cappedPow2 (cap q.1.1) (L q.1.1)) (q.1.2 + 1) q.2,
          [ltEqWire (ancBase q.1.1) (cappedPow2 (cap q.1.1) (L q.1.1)) q.1.2 (2 * q.2 + 1),
           ltEqWire (ancBase q.1.1) (cappedPow2 (cap q.1.1) (L q.1.1)) q.1.2
             (2 * q.2)]) : GateCode))
        (encPair encP encUnary) encGateCode := by
      unfold ltEqWire; fun_prop
    have hg2 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦
        ((false, ltLtWire (ancBase q.1.1) (cappedPow2 (cap q.1.1) (L q.1.1)) (q.1.2 + 1) q.2,
          [ltLtWire (ancBase q.1.1) (cappedPow2 (cap q.1.1) (L q.1.1)) q.1.2
            (2 * q.2 + 1)]) : GateCode))
        (encPair encP encUnary) encGateCode := by
      unfold ltLtWire; fun_prop
    have hg3 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦
        ((false, ltLtWire (ancBase q.1.1) (cappedPow2 (cap q.1.1) (L q.1.1)) (q.1.2 + 1) q.2,
          [ltEqWire (ancBase q.1.1) (cappedPow2 (cap q.1.1) (L q.1.1)) q.1.2 (2 * q.2 + 1),
           ltLtWire (ancBase q.1.1) (cappedPow2 (cap q.1.1) (L q.1.1)) q.1.2
             (2 * q.2)]) : GateCode))
        (encPair encP encUnary) encGateCode := by
      unfold ltEqWire ltLtWire; fun_prop
    have hstep : ComputableInPolyTime
        (fun p : α × ℕ ↦
          let stride := cappedPow2 (cap p.1) (L p.1)
          let pairs := cappedPow2 (cap p.1) (L p.1 - 1 - p.2)
          [ (List.range pairs).map fun j ↦
              ((false, ltEqWire (ancBase p.1) stride (p.2 + 1) j,
                [ltEqWire (ancBase p.1) stride p.2 (2 * j + 1),
                 ltEqWire (ancBase p.1) stride p.2 (2 * j)]) : GateCode),
            (List.range pairs).map fun j ↦
              ((false, ltLtWire (ancBase p.1) stride (p.2 + 1) j,
                [ltLtWire (ancBase p.1) stride p.2 (2 * j + 1)]) : GateCode),
            (List.range pairs).map fun j ↦
              ((false, ltLtWire (ancBase p.1) stride (p.2 + 1) j,
                [ltEqWire (ancBase p.1) stride p.2 (2 * j + 1),
                 ltLtWire (ancBase p.1) stride p.2 (2 * j)]) : GateCode) ])
        encP (encList (encList encGateCode)) :=
      ComputableInPolyTime.cons'
        (ComputableInPolyTime.mapWith hg1 ComputableInPolyTime.id'
          (ComputableInPolyTime.range.comp hpairs))
        (ComputableInPolyTime.cons'
          (ComputableInPolyTime.mapWith hg2 ComputableInPolyTime.id'
            (ComputableInPolyTime.range.comp hpairs))
          (ComputableInPolyTime.cons'
            (ComputableInPolyTime.mapWith hg3 ComputableInPolyTime.id'
              (ComputableInPolyTime.range.comp hpairs))
            (ComputableInPolyTime.const [])))
    exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hL) hstep
  unfold ltTreeLayers
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.cons' hl0
      (ComputableInPolyTime.cons' hl1
        (ComputableInPolyTime.cons' hl2
          (ComputableInPolyTime.cons' hl3 (ComputableInPolyTime.const [])))))
    hcomb


end Papers.arxiv_2608_19158
