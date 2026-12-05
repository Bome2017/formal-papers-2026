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

public import Papers.arxiv_2608_19158.OracleHashEstrin
public import Papers.arxiv_2608_19158.OracleHashPoly

import Cslib.Probability.PMF
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD

/-!
# Soundness of Estrin Trinomial-Hash Oracle Substitution

This module proves exact quantum soundness and exact expectation preservation for the
polylogarithmic-depth Estrin hash-substitution compiler `substHashCircuit C (3 ^ s) coeffs` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `classicalRun_slotHashPreLayers`: exact classical evaluation of all 5 stages of the per-slot
   Estrin gadget, recovering `trinomialHornerEval s (coeffs.map lsbValue) u` in `val[Lk, 0]` and
   the phase-kickback bit `s.2 && (u ≠ 0) && (hash(u) % 2 = 1)` in `hKickW`.
2. `acceptProb_substHashCircuit`:
   `(substHashCircuit C (3 ^ s) coeffs).acceptProb x =`
   `C.acceptProb (trinomialHashOracle s coeffs) x`.
3. `expect_acceptProb_substHashCircuit_eq`: sampling `k = 2 * C.effectiveRounds * C.effectiveSlots`
   uniform `(2 * trinomialLimb C.queryWidth)`-bit coefficient lists reproduces the exact uniform
   random-oracle expectation `𝔼 y, (C.toParallelQuantumAlg x).acceptProb y`.

## Main results

* `Papers.arxiv_2608_19158.classicalRun_slotHashPreLayers`
* `Papers.arxiv_2608_19158.acceptProb_substHashCircuit`
* `Papers.arxiv_2608_19158.expect_acceptProb_substHashCircuit_eq`
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Probability

namespace Papers.arxiv_2608_19158

/-- **Exact classical evaluation soundness of `slotHashPreLayers`**: on a clean ancilla block
`[base, base + hashSlotStride m (3 ^ s) coeffs.length)`, running `slotHashPreLayers` computes
the kickback bit `s.2 && (u ≠ 0) && (trinomialHornerEval s (coeffs.map lsbValue) u % 2 = 1)`
into `hKickW m (3 ^ s) coeffs.length base` and leaves all wires outside the ancilla block
unchanged. -/
theorem classicalRun_slotHashPreLayers {W m s : ℕ} {coeffs : List (List Bool)} {slot : OracleSlot}
    {base : ℕ} (hm : m + 1 ≤ 2 * 3 ^ s)
    (hcoeffs_len : ∀ c ∈ coeffs, c.length = 2 * 3 ^ s)
    (hslot_len : slot.1.length = m + 1)
    (hslot_lt : ∀ q ∈ slot.2 :: slot.1, q < base)
    (hbase_lt : base + hashSlotStride m (3 ^ s) coeffs.length ≤ W)
    {x : Fin W → Bool}
    (hclean : ∀ q, base ≤ q → q < base + hashSlotStride m (3 ^ s) coeffs.length →
      readBit x q = false) :
    let xF := GateCode.classicalRun (slotHashPreLayers m (3 ^ s) coeffs slot base).flatten x
    let u := lsbValue (slot.1.map (readBit x))
    readBit xF (hKickW m (3 ^ s) coeffs.length base) =
      (readBit x slot.2 && decide (u ≠ 0) &&
        decide (trinomialHornerEval s (coeffs.map lsbValue) u % 2 = 1)) ∧
    ∀ q, (q < base ∨ base + hashSlotStride m (3 ^ s) coeffs.length ≤ q) →
      readBit xF q = readBit x q := by
  intro xF u
  have hr : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by norm_num)
  have hDpos : 0 < 2 * 3 ^ s := by omega
  obtain ⟨h_sq, h_val, h_fan, h_cp, h_est, h_nzi, h_nza, h_asz, h_str⟩ :=
    hOff_chain' m (3 ^ s) coeffs.length
  have hPk_eq' : hPk coeffs.length = 2 ^ hLk coeffs.length := hPk_eq coeffs.length
  have hk_le_Pk : coeffs.length ≤ hPk coeffs.length := le_hPk coeffs.length
  have hPk1 : 1 ≤ hPk coeffs.length := one_le_hPk coeffs.length
  have hPm_eq' : hPm m = 2 ^ hLm m := hPm_eq m
  have hm_le_Pm : m + 1 ≤ hPm m := succ_le_hPm m
  have hPm1 : 1 ≤ hPm m := one_le_hPm m
  have hcapM : 2 ^ hLm m ≤ 2 * (m + 1) + 2 := two_pow_clog_le_two_mul_add_two (m + 1)
  have houtside : ∀ q, (q < base ∨ base + hashSlotStride m (3 ^ s) coeffs.length ≤ q) →
      readBit xF q = readBit x q := fun q hq ↦
    readBit_classicalRun_eq_of_target_ne' (fun g hg ↦ by
      obtain ⟨l, hl, hgl⟩ := List.mem_flatten.mp hg
      have ht := target_mem_slotHashPreLayers hr hm hl hgl
      omega) x
  refine ⟨?_, houtside⟩
  have hu_lt_m : u < 2 ^ (m + 1) := by
    have := lsbValue_lt_two_pow (slot.1.map (readBit x))
    rwa [List.length_map, hslot_len] at this
  have hu_lt_D : u < 2 ^ (2 * 3 ^ s) :=
    lt_of_lt_of_le hu_lt_m (Nat.pow_le_pow_right two_pos hm)
  let uF : TrinomialField s := AdjoinRoot.mk (trinomial s) (polyOfCode u)
  have huF : (TrinomialField.equivFin s uF).val = u :=
    TrinomialField.val_equivFin_mk_polyOfCode s hu_lt_D
  let cVec : Fin coeffs.length → Fin (2 ^ (2 * 3 ^ s)) := fun j ↦
    ⟨lsbValue coeffs[j.val], by
      rw [← hcoeffs_len coeffs[j.val] (List.getElem_mem j.isLt)]
      exact lsbValue_lt_two_pow _⟩
  let cF : ℕ → TrinomialField s := fun j ↦
    if hj : j < coeffs.length then (TrinomialField.equivFin s).symm (cVec ⟨j, hj⟩) else 0
  have hcF_val : ∀ j < coeffs.length,
      (TrinomialField.equivFin s (cF j)).val = lsbValue (coeffs.getD j []) := fun j hj ↦ by
    simp only [cF, dite_eq_left hj, Equiv.apply_symm_apply, cVec, List.getD_eq_getElem _ _ hj]
  have hcF_zero : ∀ j, coeffs.length ≤ j → (TrinomialField.equivFin s (cF j)).val = 0 :=
    fun j hj ↦ by
      simp only [cF, dite_eq_right (not_lt.mpr hj)]
      have h0 : (0 : TrinomialField s) = AdjoinRoot.mk (trinomial s) (polyOfCode 0) := by simp
      rw [h0, TrinomialField.val_equivFin_mk_polyOfCode s (by positivity)]
  -- Name the 5 stage states
  set x1 := GateCode.classicalRun (hStageCopyU m slot base) x
  set x2 := GateCode.classicalRun (hStageSq (3 ^ s) coeffs.length base).flatten x1
  set x3 := GateCode.classicalRun (hStageInitVal (3 ^ s) coeffs base) x2
  set x4 := GateCode.classicalRun (hStageEstrin (3 ^ s) coeffs.length base).flatten x3
  have hxF_eq : xF = GateCode.classicalRun (hStageNzKick m (3 ^ s) coeffs.length slot base).flatten
      x4 := by
    simp only [xF, x4, x3, x2, x1, slotHashPreLayers_eq]
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      GateCode.classicalRun_append]
  have hs1_lt : ∀ b < m + 1, slot.1.getD b 0 < base := fun b hb ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hslot_lt _ (List.mem_cons_of_mem _ (List.getElem_mem _))
  -- Stage 1: `x1`
  have hx1_eq : ∀ q, readBit x1 q =
      if base ≤ q ∧ q < base + (m + 1) then readBit x (slot.1.getD (q - base) 0)
      else readBit x q := by
    intro q
    simp only [x1, hStageCopyU_eq]
    have h2r_le : 2 * 3 ^ s ≤ (hLk coeffs.length + 1) * (2 * 3 ^ s) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    rw [readBit_classicalRun_cnot_range (m := W) (n := m + 1)
      (fun b hb ↦ by omega) (fun _ _ _ _ h ↦ by omega)
      (fun _ _ b hb ↦ by have := hs1_lt b hb; omega)]
    by_cases hin : base ≤ q ∧ q < base + (m + 1)
    · rw [ite_eq_left hin]
      set b := q - base
      have hfind : ((List.range (m + 1)).find? fun j ↦ base + j == q) = some b := by
        cases hf : (List.range (m + 1)).find? fun j ↦ base + j == q with
        | none =>
          exfalso; have := List.find?_eq_none.mp hf b (List.mem_range.mpr (by omega))
          simp [b] at this; omega
        | some j =>
          have hsat := List.find?_some hf; simp only [beq_iff_eq] at hsat; congr 1; omega
      rw [hfind]; dsimp only
      rw [hclean q hin.1 (by omega), Bool.false_xor]
    · rw [ite_eq_right hin]
      have hnone : ((List.range (m + 1)).find? fun j ↦ base + j == q) = none := by
        rw [List.find?_eq_none]; intro j hj; have := List.mem_range.mp hj
        simp only [beq_iff_eq]; omega
      rw [hnone]
  have hx1_uPow0 : readNat x1 base (2 * 3 ^ s) = (TrinomialField.equivFin s (uF ^ 2 ^ 0)).val := by
    rw [pow_zero, pow_one, huF]
    refine readNat_eq_of_testBit hu_lt_D fun b hb ↦ ?_
    rw [hx1_eq, testBit_lsbValue]
    by_cases hbm : b < m + 1
    · rw [ite_eq_left (by omega), show base + b - base = b by omega,
        List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp [hslot_len, hbm]),
        List.getElem_map]
    · rw [ite_eq_right (by omega), hclean (base + b) (by omega)
        (by have : 2 * 3 ^ s ≤ (hLk coeffs.length + 1) * (2 * 3 ^ s) :=
              Nat.le_mul_of_pos_left _ (Nat.succ_pos _); omega),
        List.getD_eq_default _ _ (by simp [hslot_len]; omega)]
  -- Stage 2: `x2` (`hStageSq`)
  have hx2_spec :
      (∀ e ≤ hLk coeffs.length,
        readNat x2 (base + e * (2 * 3 ^ s)) (2 * 3 ^ s) =
          (TrinomialField.equivFin s (uF ^ 2 ^ e)).val) ∧
      (∀ q, q < base → readBit x2 q = readBit x q) ∧
      (∀ q, base + hOffVal (3 ^ s) coeffs.length ≤ q → readBit x2 q = readBit x q) := by
    have hind : ∀ t ≤ hLk coeffs.length,
        let z := GateCode.classicalRun
          (((List.range t).flatMap fun e ↦
            gfMulLayers (3 ^ s) (base + e * (2 * 3 ^ s)) (base + e * (2 * 3 ^ s))
              (base + (e + 1) * (2 * 3 ^ s))
              (base + hOffSqAnc (3 ^ s) coeffs.length + e * gfMulAncSize (3 ^ s))).flatten) x1
        (∀ e ≤ t, readNat z (base + e * (2 * 3 ^ s)) (2 * 3 ^ s) =
          (TrinomialField.equivFin s (uF ^ 2 ^ e)).val) ∧
        (∀ q, (q < base + 2 * 3 ^ s ∨ base + (t + 1) * (2 * 3 ^ s) ≤ q) →
          (q < base + hOffSqAnc (3 ^ s) coeffs.length ∨
           base + hOffSqAnc (3 ^ s) coeffs.length + t * gfMulAncSize (3 ^ s) ≤ q) →
          readBit z q = readBit x1 q) := by
      intro t
      induction t with
      | zero =>
        intro _; refine ⟨fun e he ↦ ?_, fun _ _ _ ↦ rfl⟩
        have he0 : e = 0 := by omega
        subst he0; simpa using hx1_uPow0
      | succ t ih =>
        intro ht
        obtain ⟨ih_pow, ih_fix⟩ := ih (by omega)
        set zPrev := GateCode.classicalRun
          (((List.range t).flatMap fun e ↦
            gfMulLayers (3 ^ s) (base + e * (2 * 3 ^ s)) (base + e * (2 * 3 ^ s))
              (base + (e + 1) * (2 * 3 ^ s))
              (base + hOffSqAnc (3 ^ s) coeffs.length + e * gfMulAncSize (3 ^ s))).flatten) x1
        have hm1 : (t + 1) * (2 * 3 ^ s) ≤ (hLk coeffs.length + 1) * (2 * 3 ^ s) :=
          Nat.mul_le_mul_right _ (by omega)
        have hm2 : (t + 2) * (2 * 3 ^ s) ≤ (hLk coeffs.length + 1) * (2 * 3 ^ s) :=
          Nat.mul_le_mul_right _ (by omega)
        have hm2' : (t + 1) * (2 * 3 ^ s) + 2 * 3 ^ s = (t + 2) * (2 * 3 ^ s) := by ring
        have hm3 : (t + 1) * gfMulAncSize (3 ^ s) ≤ hLk coeffs.length * gfMulAncSize (3 ^ s) :=
          Nat.mul_le_mul_right _ ht
        have hle_t : 2 * 3 ^ s ≤ (t + 1) * (2 * 3 ^ s) := Nat.le_mul_of_pos_left _ (Nat.succ_pos t)
        rw [Nat.add_mul, one_mul] at hm1 hm3
        have hstep := classicalRun_gfMulLayers (m := W) (s := s)
          (aBase := base + t * (2 * 3 ^ s)) (bBase := base + t * (2 * 3 ^ s))
          (outBase := base + (t + 1) * (2 * 3 ^ s))
          (ancBase := base + hOffSqAnc (3 ^ s) coeffs.length + t * gfMulAncSize (3 ^ s))
          (by omega) (by omega) (by omega) (by omega)
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (x := zPrev)
          (fun q hq1 hq2 ↦ by
            rw [ih_fix q (Or.inr hq1) (Or.inl (by omega)), hx1_eq, ite_eq_right (by omega)]
            exact hclean q (by omega) (by omega))
          (fun q hq1 hq2 ↦ by
            rw [ih_fix q (Or.inr (by omega)) (Or.inr hq1), hx1_eq, ite_eq_right (by omega)]
            exact hclean q (by omega) (by omega))
        dsimp only at hstep ⊢
        constructor
        · intro e he
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatten_append,
            GateCode.classicalRun_append]
          by_cases het : e = t + 1
          · subst het
            rw [hstep.1, ih_pow t le_rfl, ← TrinomialField.val_equivFin_mul, ← pow_add,
              show 2 ^ t + 2 ^ t = 2 ^ (t + 1) by rw [pow_succ]; omega]
          · rw [← ih_pow e (by omega)]
            refine readNat_eq_of_testBit (readNat_lt _ _ _) fun b hb ↦ ?_
            rw [testBit_readNat, ite_eq_left hb]
            have hme : (e + 1) * (2 * 3 ^ s) ≤ (t + 1) * (2 * 3 ^ s) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at hme
            exact hstep.2 _ (Or.inl (by omega)) (Or.inl (by omega))
        · intro q hq1 hq2
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatten_append,
            GateCode.classicalRun_append]
          have h1d : (t + 1 + 1) * (2 * 3 ^ s) = (t + 1) * (2 * 3 ^ s) + 2 * 3 ^ s := by ring
          have h2d : (t + 1) * gfMulAncSize (3 ^ s) =
              t * gfMulAncSize (3 ^ s) + gfMulAncSize (3 ^ s) := by ring
          rw [hstep.2 q (by omega) (by omega), ih_fix q (by omega) (by omega)]
    obtain ⟨h1, h2⟩ := hind (hLk coeffs.length) le_rfl
    have h2r_le : 2 * 3 ^ s ≤ (hLk coeffs.length + 1) * (2 * 3 ^ s) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    refine ⟨h1, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · simp only [x2, hStageSq_eq]
      rw [h2 q (Or.inl (by omega)) (Or.inl (by omega)), hx1_eq, ite_eq_right (by omega)]
    · simp only [x2, hStageSq_eq]
      rw [h2 q (Or.inr (by omega)) (Or.inr (by omega)), hx1_eq, ite_eq_right (by omega)]
  -- Stage 3: `x3` (`hStageInitVal`)
  have hx3_eq : ∀ q, readBit x3 q =
      if base + hOffVal (3 ^ s) coeffs.length ≤ q ∧
         q < base + hOffVal (3 ^ s) coeffs.length + coeffs.length * (2 * 3 ^ s) ∧
         (coeffs.getD ((q - (base + hOffVal (3 ^ s) coeffs.length)) / (2 * 3 ^ s)) []).getD
           ((q - (base + hOffVal (3 ^ s) coeffs.length)) % (2 * 3 ^ s)) false = true
      then !readBit x2 q else readBit x2 q := by
    intro q
    simp only [x3, hStageInitVal_eq]
    have h1 : coeffs.length * (2 * 3 ^ s) ≤ hPk coeffs.length * (2 * 3 ^ s) :=
      Nat.mul_le_mul_right _ hk_le_Pk
    have h2 : hPk coeffs.length * (2 * 3 ^ s) ≤
        (hLk coeffs.length + 1) * hPk coeffs.length * (2 * 3 ^ s) := by
      have : 1 * (hPk coeffs.length * (2 * 3 ^ s)) ≤
          (hLk coeffs.length + 1) * (hPk coeffs.length * (2 * 3 ^ s)) :=
        Nat.mul_le_mul_right _ (Nat.succ_pos _)
      simpa [mul_assoc] using this
    exact readBit_classicalRun_not_filter_range (m := W) (n := coeffs.length * (2 * 3 ^ s))
      (base := base + hOffVal (3 ^ s) coeffs.length)
      (fun idx ↦ (coeffs.getD (idx / (2 * 3 ^ s)) []).getD (idx % (2 * 3 ^ s)) false)
      (by omega) x2 q
  have hx3_val0 : ∀ j < 2 ^ hLk coeffs.length,
      readNat x3 (base + hOffVal (3 ^ s) coeffs.length + (0 * hPk coeffs.length + j) * (2 * 3 ^ s))
        (2 * 3 ^ s) =
        (TrinomialField.equivFin s
          (∑ i ∈ Finset.range (2 ^ 0), cF (j * 2 ^ 0 + i) * uF ^ i)).val := by
    intro j hj
    simp only [zero_mul, zero_add, pow_zero, Finset.range_one, Finset.sum_singleton, mul_one,
      add_zero]
    refine readNat_eq_of_testBit (TrinomialField.equivFin s (cF j)).isLt fun b hb ↦ ?_
    rw [hx3_eq]
    have hj_Pk : (j + 1) * (2 * 3 ^ s) ≤ hPk coeffs.length * (2 * 3 ^ s) :=
      Nat.mul_le_mul_right _ (by rw [hPk_eq']; exact hj)
    have hPk_le : hPk coeffs.length * (2 * 3 ^ s) ≤
        (hLk coeffs.length + 1) * hPk coeffs.length * (2 * 3 ^ s) := by
      have : 1 * (hPk coeffs.length * (2 * 3 ^ s)) ≤
          (hLk coeffs.length + 1) * (hPk coeffs.length * (2 * 3 ^ s)) :=
        Nat.mul_le_mul_right _ (Nat.succ_pos _)
      simpa [mul_assoc] using this
    rw [Nat.add_mul, one_mul] at hj_Pk
    have hcl2 :
        readBit x2 (base + hOffVal (3 ^ s) coeffs.length + j * (2 * 3 ^ s) + b) = false := by
      rw [hx2_spec.2.2 _ (by omega)]
      exact hclean _ (by omega) (by omega)
    by_cases hjk : j < coeffs.length
    · rw [hcF_val j hjk, testBit_lsbValue]
      have hj_k : (j + 1) * (2 * 3 ^ s) ≤ coeffs.length * (2 * 3 ^ s) :=
        Nat.mul_le_mul_right _ hjk
      rw [Nat.add_mul, one_mul] at hj_k
      have hsub : base + hOffVal (3 ^ s) coeffs.length + j * (2 * 3 ^ s) + b -
          (base + hOffVal (3 ^ s) coeffs.length) = b + j * (2 * 3 ^ s) := by omega
      have hdiv : (b + j * (2 * 3 ^ s)) / (2 * 3 ^ s) = j := by
        rw [Nat.add_mul_div_right _ _ hDpos, Nat.div_eq_of_lt hb, zero_add]
      have hmod : (b + j * (2 * 3 ^ s)) % (2 * 3 ^ s) = b := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
      rw [hsub, hdiv, hmod, hcl2]
      have hlo : base + hOffVal (3 ^ s) coeffs.length ≤
          base + hOffVal (3 ^ s) coeffs.length + j * (2 * 3 ^ s) + b := by omega
      have hhi : base + hOffVal (3 ^ s) coeffs.length + j * (2 * 3 ^ s) + b <
          base + hOffVal (3 ^ s) coeffs.length + coeffs.length * (2 * 3 ^ s) := by omega
      cases hbit : (coeffs.getD j []).getD b false <;> simp [hlo, hhi]
    · have hj_ge : coeffs.length * (2 * 3 ^ s) ≤ j * (2 * 3 ^ s) :=
        Nat.mul_le_mul_right _ (not_lt.mp hjk)
      rw [hcF_zero j (not_lt.mp hjk), ite_eq_right (by omega), hcl2]
      simp
  -- Stage 4: `x4` (`hStageEstrin`)
  have hx4_spec :
      readNat x4
        (base + hOffVal (3 ^ s) coeffs.length +
          hLk coeffs.length * hPk coeffs.length * (2 * 3 ^ s)) (2 * 3 ^ s) =
        trinomialHornerEval s (coeffs.map lsbValue) u ∧
      (∀ q, q < base → readBit x4 q = readBit x q) ∧
      (∀ q, base + hOffNzIn (3 ^ s) coeffs.length ≤ q → readBit x4 q = readBit x q) := by
    have hind : ∀ t ≤ hLk coeffs.length,
        let z := GateCode.classicalRun
          (((List.range t).flatMap fun e ↦
            hStageEstrinLevel (3 ^ s) coeffs.length base e).flatten) x3
        (∀ j < 2 ^ (hLk coeffs.length - t),
          readNat z
            (base + hOffVal (3 ^ s) coeffs.length + (t * hPk coeffs.length + j) * (2 * 3 ^ s))
            (2 * 3 ^ s) =
          (TrinomialField.equivFin s
            (∑ i ∈ Finset.range (2 ^ t), cF (j * 2 ^ t + i) * uF ^ i)).val) ∧
        (∀ q, q < base + hOffVal (3 ^ s) coeffs.length → readBit z q = readBit x3 q) ∧
        (∀ q, base + hOffVal (3 ^ s) coeffs.length + (t + 1) * hPk coeffs.length * (2 * 3 ^ s) ≤ q →
          q < base + hOffUFan (3 ^ s) coeffs.length → readBit z q = false) ∧
        (∀ q, base + hOffUFan (3 ^ s) coeffs.length + t * (2 * 3 ^ s) * hPk coeffs.length ≤ q →
          q < base + hOffUCopy (3 ^ s) coeffs.length → readBit z q = false) ∧
        (∀ q, base + hOffUCopy (3 ^ s) coeffs.length + t * hPk coeffs.length * (2 * 3 ^ s) ≤ q →
          q < base + hOffEstAnc (3 ^ s) coeffs.length → readBit z q = false) ∧
        (∀ q, base + hOffEstAnc (3 ^ s) coeffs.length +
            t * hPk coeffs.length * gfMulAncSize (3 ^ s) ≤ q →
          q < base + hOffNzIn (3 ^ s) coeffs.length → readBit z q = false) ∧
        (∀ q, base + hOffNzIn (3 ^ s) coeffs.length ≤ q → readBit z q = readBit x3 q) := by
      intro t
      induction t with
      | zero =>
        intro _
        have hk_le_val : coeffs.length * (2 * 3 ^ s) ≤ 1 * hPk coeffs.length * (2 * 3 ^ s) := by
          rw [one_mul]; exact Nat.mul_le_mul_right _ hk_le_Pk
        have h1_le_val : 1 * hPk coeffs.length * (2 * 3 ^ s) ≤
            (hLk coeffs.length + 1) * hPk coeffs.length * (2 * 3 ^ s) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.succ_pos _))
        refine ⟨by simpa using hx3_val0, fun _ _ ↦ rfl, fun q hq1 hq2 ↦ ?_,
          fun q hq1 hq2 ↦ ?_, fun q hq1 hq2 ↦ ?_, fun q hq1 hq2 ↦ ?_, fun _ _ ↦ rfl⟩
        · simp only [zero_add, List.range_zero, List.flatMap_nil, List.flatten_nil,
            GateCode.classicalRun_nil] at hq1 ⊢
          rw [hx3_eq, ite_eq_right (by omega), hx2_spec.2.2 q (by omega)]
          exact hclean q (by omega) (by omega)
        · simp only [List.range_zero, List.flatMap_nil, List.flatten_nil,
            GateCode.classicalRun_nil] at hq1 ⊢
          rw [hx3_eq, ite_eq_right (by omega), hx2_spec.2.2 q (by omega)]
          exact hclean q (by omega) (by omega)
        · simp only [List.range_zero, List.flatMap_nil, List.flatten_nil,
            GateCode.classicalRun_nil] at hq1 ⊢
          rw [hx3_eq, ite_eq_right (by omega), hx2_spec.2.2 q (by omega)]
          exact hclean q (by omega) (by omega)
        · simp only [List.range_zero, List.flatMap_nil, List.flatten_nil,
            GateCode.classicalRun_nil] at hq1 ⊢
          rw [hx3_eq, ite_eq_right (by omega), hx2_spec.2.2 q (by omega)]
          exact hclean q (by omega) (by omega)
      | succ t ih =>
        intro ht
        obtain ⟨ih_v, ih_lt, ih_cv, ih_cf, ih_cc, ih_ca, ih_ge⟩ := ih (by omega)
        set zPrev := GateCode.classicalRun
          (((List.range t).flatMap fun e ↦
            hStageEstrinLevel (3 ^ s) coeffs.length base e).flatten) x3
        have huPow_t : readNat zPrev (base + t * (2 * 3 ^ s)) (2 * 3 ^ s) =
            (TrinomialField.equivFin s (uF ^ 2 ^ t)).val := by
          rw [← hx2_spec.1 t (by omega)]
          refine readNat_eq_of_testBit (readNat_lt _ _ _) fun b hb ↦ ?_
          rw [testBit_readNat, ite_eq_left hb]
          have hmt : (t + 1) * (2 * 3 ^ s) ≤ (hLk coeffs.length + 1) * (2 * 3 ^ s) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at hmt
          rw [ih_lt _ (by omega), hx3_eq, ite_eq_right (by omega)]
        have hstep := estrin_level_eval (m := m) (s := s) (k := coeffs.length) (base := base)
          (e := t) ht hbase_lt uF cF zPrev huPow_t ih_v ih_cv ih_cf ih_cc ih_ca
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatten_append,
          GateCode.classicalRun_append]
        exact ⟨hstep.1, fun q hq ↦ (hstep.2.1 q hq).trans (ih_lt q hq),
          hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1, hstep.2.2.2.2.2.1,
          fun q hq ↦ (hstep.2.2.2.2.2.2 q hq).trans (ih_ge q hq)⟩
    obtain ⟨h_fin, h_lt, _, _, _, _, h_ge⟩ := hind (hLk coeffs.length) le_rfl
    have hval_Lk := h_fin 0 (by simp)
    simp only [add_zero, zero_add, zero_mul] at hval_Lk
    have hsum_k : ∑ i ∈ Finset.range (2 ^ hLk coeffs.length), cF i * uF ^ i =
        polynomialHash (fun j : Fin coeffs.length ↦ (TrinomialField.equivFin s).symm (cVec j))
          uF := by
      have hk_le : coeffs.length ≤ 2 ^ hLk coeffs.length := by rw [← hPk_eq']; exact hk_le_Pk
      have hsplit : ∑ i ∈ Finset.range (2 ^ hLk coeffs.length), cF i * uF ^ i =
          ∑ i ∈ Finset.range coeffs.length, cF i * uF ^ i := by
        rw [← Finset.sum_subset (Finset.range_mono hk_le)]
        intro i hi hnot
        have hge : coeffs.length ≤ i := not_lt.mp (by simpa [Finset.mem_range] using hnot)
        simp [cF, dite_eq_right (not_lt.mpr hge)]
      rw [hsplit, polynomialHash, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [cF, dite_eq_left j.isLt]
    have hlist_eq : coeffs.map lsbValue = List.ofFn fun j : Fin coeffs.length ↦ (cVec j).val := by
      refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
      simp [cVec]
    have hhorner := trinomialHornerEval_eq s coeffs.length (2 ^ (m + 1))
      (Nat.pow_le_pow_right two_pos hm) cVec ⟨u, hu_lt_m⟩
    rw [← hlist_eq] at hhorner
    have hpoly_eq : (trinomialPolyEval s coeffs.length (2 ^ (m + 1)) cVec ⟨u, hu_lt_m⟩).val =
        (TrinomialField.equivFin s
          (polynomialHash (fun j : Fin coeffs.length ↦ (TrinomialField.equivFin s).symm (cVec j))
            uF)).val := rfl
    have hk_le_val : coeffs.length * (2 * 3 ^ s) ≤
        (hLk coeffs.length + 1) * hPk coeffs.length * (2 * 3 ^ s) := by
      have h1 : coeffs.length * (2 * 3 ^ s) ≤ hPk coeffs.length * (2 * 3 ^ s) :=
        Nat.mul_le_mul_right _ hk_le_Pk
      have h2 : 1 * (hPk coeffs.length * (2 * 3 ^ s)) ≤
          (hLk coeffs.length + 1) * (hPk coeffs.length * (2 * 3 ^ s)) :=
        Nat.mul_le_mul_right _ (Nat.succ_pos _)
      have h3 : (hLk coeffs.length + 1) * (hPk coeffs.length * (2 * 3 ^ s)) =
          (hLk coeffs.length + 1) * hPk coeffs.length * (2 * 3 ^ s) := by ring
      omega
    refine ⟨by simp only [x4, hStageEstrin_eq]; rw [hval_Lk, hsum_k, ← hpoly_eq, ← hhorner],
      fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · simp only [x4, hStageEstrin_eq]
      rw [h_lt q (by omega), hx3_eq, ite_eq_right (by omega), hx2_spec.2.1 q hq]
    · simp only [x4, hStageEstrin_eq]
      rw [h_ge q hq, hx3_eq, ite_eq_right (by omega), hx2_spec.2.2 q (by omega)]
  -- Stage 5: `xF` (`hStageNzKick`)
  let nzCopy : List GateCode :=
    (List.range (m + 1)).map fun b ↦
      (false, base + hOffNzIn (3 ^ s) coeffs.length + b, [slot.1.getD b 0])
  let nzFlip : List GateCode :=
    (List.range (hPm m)).map fun b ↦ (false, base + hOffNzIn (3 ^ s) coeffs.length + b, [])
  let nzAnd := andTreeLayers (2 * (m + 1) + 2) (base + hOffNzIn (3 ^ s) coeffs.length)
    (base + hOffNzAnd m (3 ^ s) coeffs.length) (hLm m)
  let isZeroW := binTreeOutWire (base + hOffNzAnd m (3 ^ s) coeffs.length) (hPm m) (hLm m)
  let notZeroW := hNotZeroW m (3 ^ s) coeffs.length base
  let tmpKickW := hTmpKickW m (3 ^ s) coeffs.length base
  let kickW := hKickW m (3 ^ s) coeffs.length base
  let hashBitW := base + hOffVal (3 ^ s) coeffs.length +
    hLk coeffs.length * hPk coeffs.length * (2 * 3 ^ s)
  set z1 := GateCode.classicalRun nzCopy x4
  set z2 := GateCode.classicalRun nzFlip z1
  set z3 := GateCode.classicalRun nzAnd.flatten z2
  set z4 := GateCode.classicalRun [(false, notZeroW, [isZeroW])] z3
  set z5 := GateCode.classicalRun [(false, notZeroW, [])] z4
  set z6 := GateCode.classicalRun [(false, tmpKickW, [slot.2, notZeroW])] z5
  have hzF : xF = GateCode.classicalRun [(false, kickW, [tmpKickW, hashBitW])] z6 := by
    rw [hxF_eq]
    simp only [hStageNzKick_eq, z6, z5, z4, z3, z2, z1, nzCopy, nzFlip, nzAnd, isZeroW, notZeroW,
      tmpKickW, kickW, hashBitW]
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      GateCode.classicalRun_append]
  have hval0_lt : hashBitW < base + hOffNzIn (3 ^ s) coeffs.length := by
    have h1 : hLk coeffs.length * hPk coeffs.length * (2 * 3 ^ s) <
        (hLk coeffs.length + 1) * hPk coeffs.length * (2 * 3 ^ s) := by
      have hpos : 0 < hPk coeffs.length * (2 * 3 ^ s) := Nat.mul_pos hPk1 hDpos
      calc hLk coeffs.length * hPk coeffs.length * (2 * 3 ^ s)
          = hLk coeffs.length * (hPk coeffs.length * (2 * 3 ^ s)) := by ring
        _ < (hLk coeffs.length + 1) * (hPk coeffs.length * (2 * 3 ^ s)) := by
            rw [Nat.add_mul, one_mul]; omega
        _ = (hLk coeffs.length + 1) * hPk coeffs.length * (2 * 3 ^ s) := by ring
    dsimp only [hashBitW]; omega
  have hz1_eq : ∀ q, readBit z1 q =
      if base + hOffNzIn (3 ^ s) coeffs.length ≤ q ∧
         q < base + hOffNzIn (3 ^ s) coeffs.length + (m + 1) then
        readBit x (slot.1.getD (q - (base + hOffNzIn (3 ^ s) coeffs.length)) 0)
      else readBit x4 q := by
    intro q
    dsimp only [z1, nzCopy]
    rw [readBit_classicalRun_cnot_range (m := W) (n := m + 1)
      (fun b hb ↦ by omega) (fun _ _ _ _ h ↦ by omega)
      (fun _ _ b hb ↦ by have := hs1_lt b hb; omega)]
    by_cases hin : base + hOffNzIn (3 ^ s) coeffs.length ≤ q ∧
        q < base + hOffNzIn (3 ^ s) coeffs.length + (m + 1)
    · rw [ite_eq_left hin]
      set b := q - (base + hOffNzIn (3 ^ s) coeffs.length)
      have hfind : ((List.range (m + 1)).find?
          fun j ↦ base + hOffNzIn (3 ^ s) coeffs.length + j == q) = some b := by
        cases hf : (List.range (m + 1)).find?
            fun j ↦ base + hOffNzIn (3 ^ s) coeffs.length + j == q with
        | none =>
          exfalso; have := List.find?_eq_none.mp hf b (List.mem_range.mpr (by omega))
          simp [b] at this; omega
        | some j =>
          have hsat := List.find?_some hf; simp only [beq_iff_eq] at hsat; congr 1; omega
      rw [hfind]; dsimp only
      rw [hx4_spec.2.2 q hin.1, hclean q (by omega) (by omega), Bool.false_xor,
        hx4_spec.2.1 _ (hs1_lt b (by omega))]
    · rw [ite_eq_right hin]
      have hnone : ((List.range (m + 1)).find?
          fun j ↦ base + hOffNzIn (3 ^ s) coeffs.length + j == q) = none := by
        rw [List.find?_eq_none]; intro j hj; have := List.mem_range.mp hj
        simp only [beq_iff_eq]; omega
      rw [hnone]
  have hz2_eq : ∀ q, readBit z2 q =
      if base + hOffNzIn (3 ^ s) coeffs.length ≤ q ∧
         q < base + hOffNzIn (3 ^ s) coeffs.length + hPm m then
        let b := q - (base + hOffNzIn (3 ^ s) coeffs.length)
        if b < m + 1 then !readBit x (slot.1.getD b 0) else true
      else readBit x4 q := by
    intro q
    have hnot : readBit z2 q =
        if base + hOffNzIn (3 ^ s) coeffs.length ≤ q ∧
           q < base + hOffNzIn (3 ^ s) coeffs.length + hPm m ∧ true = true then
          !readBit z1 q else readBit z1 q := by
      have hfilt : (List.range (hPm m)).filter (fun _ ↦ true) = List.range (hPm m) := by
        simp
      have h := readBit_classicalRun_not_filter_range (m := W) (n := hPm m)
        (base := base + hOffNzIn (3 ^ s) coeffs.length) (fun _ ↦ true) (by omega) z1 q
      rwa [hfilt] at h
    rw [hnot]
    by_cases hin : base + hOffNzIn (3 ^ s) coeffs.length ≤ q ∧
        q < base + hOffNzIn (3 ^ s) coeffs.length + hPm m
    · rw [ite_eq_left ⟨hin.1, hin.2, rfl⟩, ite_eq_left hin, hz1_eq]
      dsimp only
      by_cases hbm : q - (base + hOffNzIn (3 ^ s) coeffs.length) < m + 1
      · rw [ite_eq_left (by omega), ite_eq_left hbm]
      · rw [ite_eq_right (by omega), ite_eq_right hbm, hx4_spec.2.2 q hin.1,
          hclean q (by omega) (by omega), Bool.not_false]
    · rw [ite_eq_right (by tauto), ite_eq_right hin, hz1_eq, ite_eq_right (by omega)]
  have hz3_spec := readBit_classicalRun_andTreeLayers (m := W) hcapM
    (inBase := base + hOffNzIn (3 ^ s) coeffs.length)
    (ancBase := base + hOffNzAnd m (3 ^ s) coeffs.length)
    (by rw [← hPm_eq']; omega) (Or.inl (by rw [← hPm_eq']; omega))
    (x := z2)
    (fun q hq1 hq2 ↦ by
      rw [hz2_eq, ite_eq_right (by omega), hx4_spec.2.2 q (by omega)]
      exact hclean q (by omega) (by rw [← hPm_eq'] at hq2; omega))
  have hz3_isZero : readBit z3 isZeroW = decide (u = 0) := by
    change readBit (GateCode.classicalRun nzAnd.flatten z2)
      (binTreeOutWire (base + hOffNzAnd m (3 ^ s) coeffs.length) (hPm m) (hLm m)) = _
    simp only [nzAnd, hPm_eq_cappedPow2]
    rw [hz3_spec.1, ← hPm_eq']
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
    rw [lsbValue_eq_zero_iff]
    constructor
    · intro hall b hb
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
      have hi' : i < m + 1 := by omega
      have h := hall i (List.mem_range.mpr (by omega))
      rw [hz2_eq, ite_eq_left (by omega)] at h
      dsimp only at h
      rw [Nat.add_sub_cancel_left, ite_eq_left hi', List.getD_eq_getElem _ _ hi] at h
      simpa using h
    · intro hall i hi
      have hi' := List.mem_range.mp hi
      rw [hz2_eq, ite_eq_left (by omega)]
      dsimp only
      rw [Nat.add_sub_cancel_left]
      by_cases him : i < m + 1
      · rw [ite_eq_left him, List.getD_eq_getElem _ _ (by omega)]
        have := hall (readBit x slot.1[i]) (List.mem_map.mpr ⟨slot.1[i], List.getElem_mem _, rfl⟩)
        simp [this]
      · rw [ite_eq_right him]
  have hbw_lt : isZeroW < notZeroW := by
    have := binTreeOutWire_bounds (base + hOffNzAnd m (3 ^ s) coeffs.length) (hPm m) (hLm m) hPm1
    simp only [isZeroW, notZeroW, hNotZeroW_eq]; omega
  have hnotZ_lt : notZeroW < W := by simp only [notZeroW, hNotZeroW_eq]; omega
  have htmpK_lt : tmpKickW < W := by simp only [tmpKickW, hTmpKickW_eq, hNotZeroW_eq]; omega
  have hkick_lt : kickW < W := by simp only [kickW, hKickW_eq, hNotZeroW_eq]; omega
  have hnotZ_ne_tmp : notZeroW ≠ tmpKickW := by simp only [tmpKickW, hTmpKickW_eq]; omega
  have hnotZ_ne_kick : notZeroW ≠ kickW := by simp only [kickW, hKickW_eq]; omega
  have htmp_ne_kick : tmpKickW ≠ kickW := by
    simp only [tmpKickW, kickW, hTmpKickW_eq, hKickW_eq]; omega
  have hs2_lt : slot.2 < base := hslot_lt slot.2 (List.mem_cons_self ..)
  have hz3_out : ∀ q, (q < base + hOffNzAnd m (3 ^ s) coeffs.length ∨ notZeroW ≤ q) →
      readBit z3 q = readBit z2 q := fun q hq ↦
    hz3_spec.2 q (by rw [← hPm_eq']; simp only [notZeroW, hNotZeroW_eq] at hq; omega)
  have hclean_nz : readBit z3 notZeroW = false := by
    rw [hz3_out _ (Or.inr le_rfl), hz2_eq,
      ite_eq_right (by simp only [notZeroW, hNotZeroW_eq]; omega),
      hx4_spec.2.2 _ (by simp only [notZeroW, hNotZeroW_eq]; omega)]
    exact hclean _ (by simp only [notZeroW, hNotZeroW_eq]; omega)
      (by simp only [notZeroW, hNotZeroW_eq]; omega)
  have hz5_notZ : readBit z5 notZeroW = decide (u ≠ 0) := by
    dsimp only [z5, z4]
    rw [GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep,
      GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
    change (((readBit z3 notZeroW ^^ (decide (notZeroW = notZeroW ∧ notZeroW < W) &&
      (readBit z3 isZeroW && true))) ^^
      (decide (notZeroW = notZeroW ∧ notZeroW < W) && true)) = _)
    rw [hclean_nz, decide_eq_true ⟨rfl, hnotZ_lt⟩, hz3_isZero]
    by_cases hu0 : u = 0 <;> simp [hu0]
  have hz5_s2 : readBit z5 slot.2 = readBit x slot.2 := by
    have h1 : readBit z5 slot.2 = readBit z3 slot.2 := by
      dsimp only [z5, z4]
      rw [GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep,
        GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
      change (((readBit z3 slot.2 ^^ (decide (slot.2 = notZeroW ∧ notZeroW < W) && _)) ^^
        (decide (slot.2 = notZeroW ∧ notZeroW < W) && _)) = _)
      rw [decide_eq_false (by simp only [notZeroW, hNotZeroW_eq]; omega)]
      simp
    rw [h1, hz3_out _ (Or.inl (by omega)), hz2_eq, ite_eq_right (by omega), hx4_spec.2.1 _ hs2_lt]
  have hz5_tmp : readBit z5 tmpKickW = false := by
    have h1 : readBit z5 tmpKickW = readBit z3 tmpKickW := by
      dsimp only [z5, z4]
      rw [GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep,
        GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
      change (((readBit z3 tmpKickW ^^ (decide (tmpKickW = notZeroW ∧ notZeroW < W) && _)) ^^
        (decide (tmpKickW = notZeroW ∧ notZeroW < W) && _)) = _)
      rw [decide_eq_false (fun h ↦ hnotZ_ne_tmp h.1.symm)]
      simp
    rw [h1, hz3_out _ (Or.inr (by simp only [tmpKickW, hTmpKickW_eq]; omega)), hz2_eq,
      ite_eq_right (by simp only [tmpKickW, hTmpKickW_eq, hNotZeroW_eq]; omega),
      hx4_spec.2.2 _ (by simp only [tmpKickW, hTmpKickW_eq, hNotZeroW_eq]; omega)]
    exact hclean _ (by simp only [tmpKickW, hTmpKickW_eq, hNotZeroW_eq]; omega)
      (by simp only [tmpKickW, hTmpKickW_eq, hNotZeroW_eq]; omega)
  have hz6_tmp : readBit z6 tmpKickW = (readBit x slot.2 && decide (u ≠ 0)) := by
    dsimp only [z6]
    rw [GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
    change ((readBit z5 tmpKickW ^^ (decide (tmpKickW = tmpKickW ∧ tmpKickW < W) &&
      (readBit z5 slot.2 && (readBit z5 notZeroW && true)))) = _)
    rw [hz5_tmp, Bool.false_xor, decide_eq_true ⟨rfl, htmpK_lt⟩, Bool.true_and,
      Bool.and_true, hz5_s2, hz5_notZ]
  have hz6_kick : readBit z6 kickW = false := by
    have h1 : readBit z6 kickW = readBit z3 kickW := by
      dsimp only [z6, z5, z4]
      simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil,
        GateCode.readBit_classicalStep]
      change ((((readBit z3 kickW ^^ (decide (kickW = notZeroW ∧ notZeroW < W) && _)) ^^
        (decide (kickW = notZeroW ∧ notZeroW < W) && _)) ^^
        (decide (kickW = tmpKickW ∧ tmpKickW < W) && _)) = _)
      rw [decide_eq_false (fun h ↦ hnotZ_ne_kick h.1.symm),
        decide_eq_false (fun h ↦ htmp_ne_kick h.1.symm)]
      simp
    rw [h1, hz3_out _ (Or.inr (by simp only [kickW, hKickW_eq]; omega)), hz2_eq,
      ite_eq_right (by simp only [kickW, hKickW_eq, hNotZeroW_eq]; omega),
      hx4_spec.2.2 _ (by simp only [kickW, hKickW_eq, hNotZeroW_eq]; omega)]
    exact hclean _ (by simp only [kickW, hKickW_eq, hNotZeroW_eq]; omega)
      (by simp only [kickW, hKickW_eq, hNotZeroW_eq]; omega)
  have hz6_hash : readBit z6 hashBitW =
      decide (trinomialHornerEval s (coeffs.map lsbValue) u % 2 = 1) := by
    have h1 : readBit z6 hashBitW = readBit x4 hashBitW := by
      have hne : ∀ q', (q' = notZeroW ∨ q' = tmpKickW) → hashBitW ≠ q' := by
        intro q' hq'
        have hlk_le : hLk coeffs.length * hPk coeffs.length * (2 * 3 ^ s) ≤
            (hLk coeffs.length + 1) * hPk coeffs.length * (2 * 3 ^ s) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
        simp only [hashBitW, tmpKickW, notZeroW, hTmpKickW_eq, hNotZeroW_eq] at hq' ⊢; omega
      have hstep6 : readBit z6 hashBitW = readBit z3 hashBitW := by
        dsimp only [z6, z5, z4]
        simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil,
          GateCode.readBit_classicalStep]
        change ((((readBit z3 hashBitW ^^ (decide (hashBitW = notZeroW ∧ notZeroW < W) && _)) ^^
          (decide (hashBitW = notZeroW ∧ notZeroW < W) && _)) ^^
          (decide (hashBitW = tmpKickW ∧ tmpKickW < W) && _)) = _)
        rw [decide_eq_false (fun h ↦ hne _ (Or.inl rfl) h.1),
          decide_eq_false (fun h ↦ hne _ (Or.inr rfl) h.1)]
        simp
      have hlk_le : hLk coeffs.length * hPk coeffs.length * (2 * 3 ^ s) ≤
          (hLk coeffs.length + 1) * hPk coeffs.length * (2 * 3 ^ s) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
      rw [hstep6, hz3_out _ (Or.inl (by dsimp only [hashBitW]; omega)), hz2_eq,
        ite_eq_right (by dsimp only [hashBitW]; omega)]
    rw [h1]
    have htb := testBit_readNat x4 hashBitW (2 * 3 ^ s) 0
    rw [ite_eq_left hDpos, add_zero, hx4_spec.1, Nat.testBit_zero] at htb
    simpa [Nat.mod_two_bne_zero] using htb.symm
  rw [hzF, GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
  change ((readBit z6 kickW ^^ (decide (kickW = kickW ∧ kickW < W) &&
    (readBit z6 tmpKickW && (readBit z6 hashBitW && true)))) = _)
  rw [hz6_kick, Bool.false_xor, decide_eq_true ⟨rfl, hkick_lt⟩, Bool.true_and, Bool.and_true,
    hz6_tmp, hz6_hash]

/-! ### Part 3: Exact Quantum Soundness `acceptProb_substHashCircuit` -/

private lemma eval_classicalKickSandwich {totalW : ℕ}
    {preGs : List (List GateCode)} (hcl : GateCode.IsClassical totalW preGs.flatten)
    {kicks : List ℕ} (hnd : kicks.Nodup) (hlt : ∀ k ∈ kicks, k < totalW)
    (ψ : Qubits totalW) (z : Fin totalW → Bool) :
    (Circuit.eval (Circuit.ofCodes totalW
      (preGs ++ parallelZLayers kicks ++ preGs.reverse.map List.reverse).flatten) ψ).ofLp z =
      (kicks.map fun k ↦
        if readBit (GateCode.classicalRun preGs.flatten z) k then (-1 : ℂ) else 1).prod *
        ψ.ofLp z := by
  have hev := eval_classicalQuerySandwich (fun _ ↦ false) hcl [] hnd hlt ψ z
  simp only [OracleLayer.slotsPhase_eq, List.map_nil, List.prod_nil, one_mul] at hev
  rw [← hev]
  refine congrArg (fun v : Qubits totalW ↦ v.ofLp z) ?_
  simp only [LayeredOracleCircuit.runLayers_append, LayeredOracleCircuit.runLayers_cons,
    LayeredOracleCircuit.runLayers_nil, OracleLayer.eval_query, runLayers_gates_map,
    List.flatten_append, Circuit.ofCodes_append, Circuit.eval_append]
  have hnil : OracleLayer.slotsPhaseIsometry totalW (fun _ ↦ false) [] =
      LinearIsometry.id := by
    ext φ y; simp [OracleLayer.slotsPhaseIsometry_apply, OracleLayer.slotsPhase_eq]
  rw [hnil]; rfl

private lemma classicalRun_preGs_hash {W m s totalW : ℕ} {coeffs : List (List Bool)}
    {slots : List OracleSlot} (hm : m + 1 ≤ 2 * 3 ^ s)
    (hL : (OracleLayer.query slots).WellFormed W m)
    (htot : W + slots.length * hashSlotStride m (3 ^ s) coeffs.length ≤ totalW) :
    let stride := hashSlotStride m (3 ^ s) coeffs.length
    let preGs := transposeBlocks (slotHashPreDepth m (3 ^ s) coeffs.length)
      ((List.range slots.length).map fun j ↦
        slotHashPreLayers m (3 ^ s) coeffs (slots.getD j ([], 0)) (W + j * stride))
    GateCode.IsClassical totalW preGs.flatten ∧
    ∀ (x : Fin totalW → Bool) (j : ℕ), j < slots.length →
      readBit (GateCode.classicalRun preGs.flatten x)
          (hKickW m (3 ^ s) coeffs.length (W + j * stride)) =
        readBit (GateCode.classicalRun
          (slotHashPreLayers m (3 ^ s) coeffs (slots.getD j ([], 0)) (W + j * stride)).flatten x)
          (hKickW m (3 ^ s) coeffs.length (W + j * stride)) := by
  intro stride preGs
  have hr : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by norm_num)
  rw [OracleLayer.wellFormed_query_iff] at hL
  rcases hL with ⟨hlen, hnd, hlt⟩
  have hslot_wf : ∀ j < slots.length,
      (slots.getD j ([], 0)).1.length = m + 1 ∧
      ((slots.getD j ([], 0)).2 :: (slots.getD j ([], 0)).1).Nodup ∧
      ∀ q ∈ (slots.getD j ([], 0)).2 :: (slots.getD j ([], 0)).1, q < W := fun j hj ↦ by
    have hmem : slots.getD j ([], 0) ∈ slots := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    exact ⟨hlen _ hmem, (List.nodup_flatMap.mp hnd).1 _ hmem, hlt _ hmem⟩
  have hblock_cl : ∀ j < slots.length,
      (∀ l ∈ slotHashPreLayers m (3 ^ s) coeffs (slots.getD j ([], 0)) (W + j * stride),
        WellFormedGateLayer totalW l) ∧
      (∀ l ∈ slotHashPreLayers m (3 ^ s) coeffs (slots.getD j ([], 0)) (W + j * stride),
        ∀ g ∈ l, g.1 = false) := fun j hj ↦ by
    have hsw := hslot_wf j hj
    have hmul : (j + 1) * stride ≤ slots.length * stride := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, one_mul] at hmul
    exact isClassical_slotHashPreLayers hr hm hsw.1 hsw.2.1
      (fun q hq ↦ lt_of_lt_of_le (hsw.2.2 q hq) (Nat.le_add_right _ _))
      (by dsimp only [stride] at hmul ⊢; omega)
  have hpw_disj : ((List.range slots.length).map fun j ↦
      slotHashPreLayers m (3 ^ s) coeffs (slots.getD j ([], 0)) (W + j * stride)).Pairwise
      fun B₁ B₂ ↦ ∀ l₁ ∈ B₁, ∀ g₁ ∈ l₁, ∀ l₂ ∈ B₂, ∀ g₂ ∈ l₂,
        ∀ w ∈ gateCodeWires g₁, w ∉ gateCodeWires g₂ := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {j₁ j₂} hj₁ hj₂ hne ↦ ?_) List.nodup_range
    have hj₁' := List.mem_range.mp hj₁; have hj₂' := List.mem_range.mp hj₂
    have hsw₁ := hslot_wf j₁ hj₁'; have hsw₂ := hslot_wf j₂ hj₂'
    have hdisj_s : ∀ w ∈ (slots.getD j₁ ([], 0)).2 :: (slots.getD j₁ ([], 0)).1,
        w ∉ (slots.getD j₂ ([], 0)).2 :: (slots.getD j₂ ([], 0)).1 := by
      have hpw := (List.nodup_flatMap.mp hnd).2
      rw [List.pairwise_iff_getElem] at hpw
      rw [List.getD_eq_getElem _ _ hj₁', List.getD_eq_getElem _ _ hj₂']
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · exact fun w hw₁ hw₂ ↦ hpw j₁ j₂ hj₁' hj₂' hlt' hw₁ hw₂
      · exact fun w hw₁ hw₂ ↦ hpw j₂ j₁ hj₂' hj₁' hgt' hw₂ hw₁
    intro l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂
    have h1 := mem_gateCodeWires_slotHashPreLayers hr hm hsw₁.1 hl₁ hg₁ hw₁
    have h2 := mem_gateCodeWires_slotHashPreLayers hr hm hsw₂.1 hl₂ hg₂ hw₂
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hdisj_s w h1 h2
    · have := hsw₁.2.2 w h1; omega
    · have := hsw₂.2.2 w h2; omega
    · rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · have : (j₁ + 1) * stride ≤ j₂ * stride := Nat.mul_le_mul_right _ hlt'
        rw [Nat.add_mul, one_mul] at this; omega
      · have : (j₂ + 1) * stride ≤ j₁ * stride := Nat.mul_le_mul_right _ hgt'
        rw [Nat.add_mul, one_mul] at this; omega
  have hpre_wf : ∀ l ∈ preGs, WellFormedGateLayer totalW l :=
    wellFormed_transposeBlocks (fun B hB l hl ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB; exact (hblock_cl j (List.mem_range.mp hj)).1 l hl)
      hpw_disj
  have hpre_cl : ∀ l ∈ preGs, ∀ g ∈ l, g.1 = false := fun l hl g hg ↦
    classical_transposeBlocks (fun B hB l' hl' g' hg' ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
      exact (hblock_cl j (List.mem_range.mp hj)).2 l' hl' g' hg') l hl g hg
  refine ⟨isClassical_flatten_of_layers hpre_wf hpre_cl, fun x j hj ↦ ?_⟩
  have htr := classicalRun_transposeBlocks
    (D := slotHashPreDepth m (3 ^ s) coeffs.length)
    (fun B hB ↦ by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hB; exact length_slotHashPreLayers ..)
    (fun B hB l hl ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hB; exact (hblock_cl i (List.mem_range.mp hi)).1 l hl)
    (fun B hB l hl g hg ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hB
      exact (hblock_cl i (List.mem_range.mp hi)).2 l hl g hg)
    hpw_disj x
  rw [htr]
  have hsplit : List.range slots.length =
      List.range j ++ [j] ++ (List.range (slots.length - (j + 1))).map (· + (j + 1)) := by
    have h1 : slots.length = j + (1 + (slots.length - (j + 1))) := by omega
    conv_lhs => rw [h1, List.range_add, List.range_add]
    simp only [List.range_one, List.singleton_append, List.map_cons, add_zero, List.map_map,
      Function.comp_def, List.append_assoc]
    congr 1; congr 1
    refine List.map_congr_left fun a _ ↦ by omega
  rw [hsplit, List.map_append, List.map_append, List.map_singleton, List.flatMap_append,
    List.flatMap_append, List.flatMap_singleton, GateCode.classicalRun_append,
    GateCode.classicalRun_append]
  have hkw_in : W + j * stride ≤ hKickW m (3 ^ s) coeffs.length (W + j * stride) ∧
      hKickW m (3 ^ s) coeffs.length (W + j * stride) < W + j * stride + stride := by
    simp only [hKickW_eq, hNotZeroW_eq, stride, hashSlotStride_eq]; omega
  rw [readBit_classicalRun_eq_of_target_ne' (fun g hg ↦ by
    obtain ⟨B, hB, hgB⟩ := List.mem_flatMap.mp hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hB
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨l, hl, hgl⟩ := List.mem_flatten.mp hgB
    have ht := target_mem_slotHashPreLayers hr hm hl hgl
    have hmul : (j + 1) * stride ≤ (t + (j + 1)) * stride := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hmul; omega)]
  set xPre := GateCode.classicalRun
    (((List.range j).map fun i ↦
      slotHashPreLayers m (3 ^ s) coeffs (slots.getD i ([], 0)) (W + i * stride)).flatMap
      List.flatten) x
  have hpre_agree : ∀ w,
      (w < W ∨ (W + j * stride ≤ w ∧ w < W + j * stride + stride)) →
      readBit xPre w = readBit x w := fun w hw ↦
    readBit_classicalRun_eq_of_target_ne' (fun g hg ↦ by
      obtain ⟨B, hB, hgB⟩ := List.mem_flatMap.mp hg
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hB
      have hij : i < j := List.mem_range.mp hi
      obtain ⟨l, hl, hgl⟩ := List.mem_flatten.mp hgB
      have ht := target_mem_slotHashPreLayers hr hm hl hgl
      have hmul : (i + 1) * stride ≤ j * stride := Nat.mul_le_mul_right _ hij
      rw [Nat.add_mul, one_mul] at hmul; omega) x
  have hlocal : ∀ (gs : List GateCode),
      (∀ g ∈ gs, ∀ w ∈ gateCodeWires g,
        w < W ∨ (W + j * stride ≤ w ∧ w < W + j * stride + stride)) →
      ∀ (y₁ y₂ : Fin totalW → Bool),
        (∀ w, (w < W ∨ (W + j * stride ≤ w ∧ w < W + j * stride + stride)) →
          readBit y₁ w = readBit y₂ w) →
        ∀ w, (w < W ∨ (W + j * stride ≤ w ∧ w < W + j * stride + stride)) →
          readBit (GateCode.classicalRun gs y₁) w = readBit (GateCode.classicalRun gs y₂) w := by
    intro gs
    induction gs with
    | nil => intro _ _ _ h w hw; exact h w hw
    | cons g rest ih =>
      intro hgs y₁ y₂ hagree w hw
      rw [GateCode.classicalRun_cons, GateCode.classicalRun_cons]
      refine ih (fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')) _ _ (fun u hu ↦ ?_) w hw
      rw [GateCode.readBit_classicalStep, GateCode.readBit_classicalStep, hagree u hu]
      congr 2
      have hall : ∀ (l : List ℕ) (f₁ f₂ : ℕ → Bool), (∀ c ∈ l, f₁ c = f₂ c) →
          l.all f₁ = l.all f₂ := fun l f₁ f₂ hf ↦ by
        induction l with
        | nil => rfl
        | cons a t ih =>
          simp [hf a (List.mem_cons_self ..), ih fun c hc ↦ hf c (List.mem_cons_of_mem _ hc)]
      exact hall _ _ _ fun c hc ↦
        hagree c (hgs g (List.mem_cons_self ..) c (by simp [gateCodeWires_eq, hc]))
  refine hlocal _ (fun g hg w hw ↦ ?_) xPre x hpre_agree _ (Or.inr hkw_in)
  obtain ⟨l, hl, hgl⟩ := List.mem_flatten.mp hg
  have hsw := hslot_wf j hj
  rcases mem_gateCodeWires_slotHashPreLayers hr hm hsw.1 hl hgl hw with h1 | h2
  · exact Or.inl (hsw.2.2 w h1)
  · exact Or.inr h2

/-- Layer-by-layer preservation of `padBlock (blockEmb 0 hle)` under `substHashLayer`. -/
lemma eval_substHashLayer_padBlock {W m s totalW : ℕ} (hle : 0 + W ≤ totalW)
    (hm : m + 1 ≤ 2 * 3 ^ s) {coeffs : List (List Bool)}
    (hcoeffs_len : ∀ c ∈ coeffs, c.length = 2 * 3 ^ s)
    {L : OracleLayer} (hL : L.WellFormed W m)
    (hslot_cap : ∀ slots, L = .query slots →
      W + slots.length * hashSlotStride m (3 ^ s) coeffs.length ≤ totalW)
    (ψ : Qubits W) :
    Circuit.eval (Circuit.ofCodes totalW (substHashLayer W m (3 ^ s) coeffs L).flatten)
      (padBlock (blockEmb 0 hle) ψ) =
      padBlock (blockEmb 0 hle) (L.eval W (trinomialHashOracle s coeffs) ψ) := by
  cases L with
  | gates gs =>
    simp only [substHashLayer_gates, List.flatten_cons, List.flatten_nil, List.append_nil]
    have hsh : shiftOracleLayer 0 (.gates gs) = .gates gs := by
      simp only [shiftOracleLayer_gates, OracleLayer.gates.injEq]
      exact List.map_id'' (fun g ↦ by rcases g with ⟨b, t, cs⟩; simp [GateCode.shift]) gs
    have hev := eval_shiftOracleLayer_padBlock hle (trinomialHashOracle s coeffs) hL ψ
    rw [hsh] at hev
    simpa [OracleLayer.eval_gates] using hev
  | query slots =>
    have htot := hslot_cap slots rfl
    set stride := hashSlotStride m (3 ^ s) coeffs.length
    set preGs := transposeBlocks (slotHashPreDepth m (3 ^ s) coeffs.length)
      ((List.range slots.length).map fun j ↦
        slotHashPreLayers m (3 ^ s) coeffs (slots.getD j ([], 0)) (W + j * stride))
    set kicks := (List.range slots.length).map fun j ↦
      hKickW m (3 ^ s) coeffs.length (W + j * stride)
    have hcl_pre := classicalRun_preGs_hash hm hL htot
    have hstr_pos : 0 < stride := by simp only [stride, hashSlotStride_eq]; omega
    have hkick_nd : kicks.Nodup := by
      refine List.nodup_range.map fun j₁ j₂ heq ↦ ?_
      simp only [hKickW_eq, hNotZeroW_eq] at heq
      exact Nat.eq_of_mul_eq_mul_right hstr_pos (by omega : j₁ * stride = j₂ * stride)
    have hkick_lt : ∀ k ∈ kicks, k < totalW := fun k hk ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
      have hj' := List.mem_range.mp hj
      have hmul : (j + 1) * stride ≤ slots.length * stride := Nat.mul_le_mul_right _ hj'
      rw [Nat.add_mul, one_mul] at hmul
      simp only [hKickW_eq, hNotZeroW_eq]
      have hstr : stride = hOffNzAnd m (3 ^ s) coeffs.length + hAndSz m + 3 := rfl
      omega
    ext z
    change (Circuit.eval (Circuit.ofCodes totalW
      (preGs ++ parallelZLayers kicks ++ preGs.reverse.map List.reverse).flatten)
      (padBlock (blockEmb 0 hle) ψ)).ofLp z = _
    rw [eval_classicalKickSandwich hcl_pre.1 hkick_nd hkick_lt, OracleLayer.eval_query,
      padBlock_apply, padBlock_apply, OracleLayer.slotsPhaseIsometry_apply]
    by_cases hzero : AgreeOff (blockEmb 0 hle) z (fun _ ↦ false)
    · rw [ite_eq_left hzero, ite_eq_left hzero]
      have hclean : ∀ q, W ≤ q → q < totalW → readBit z q = false := fun q hq1 hq2 ↦ by
        rw [readBit_of_lt z hq2]
        exact hzero ⟨q, hq2⟩ fun i hi ↦ by
          have := congrArg Fin.val hi; simp [blockEmb] at this; omega
      have hprod :
          (kicks.map fun k ↦
            if readBit (GateCode.classicalRun preGs.flatten z) k then (-1 : ℂ) else 1).prod =
          OracleLayer.slotsPhase (trinomialHashOracle s coeffs) (z ∘ blockEmb 0 hle) slots := by
        rw [OracleLayer.slotsPhase_eq]
        have hslots_range : slots = (List.range slots.length).map fun j ↦ slots.getD j ([], 0) := by
          refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
          simp only [List.getElem_map, List.getElem_range]
          rw [List.getD_eq_getElem _ _ hj]
        conv_rhs => rw [hslots_range, List.map_map, Function.comp_def]
        simp only [kicks, List.map_map, Function.comp_def]
        congr 1
        refine List.map_congr_left fun j hj ↦ ?_
        have hj' := List.mem_range.mp hj
        rw [hcl_pre.2 z j hj']
        rw [OracleLayer.wellFormed_query_iff] at hL
        have hmem_s : slots.getD j ([], 0) ∈ slots := by
          rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
        have hslen := hL.1 _ hmem_s
        have hslt := hL.2.2 _ hmem_s
        have hmul : (j + 1) * stride ≤ slots.length * stride := Nat.mul_le_mul_right _ hj'
        rw [Nat.add_mul, one_mul] at hmul
        have hcl_j := classicalRun_slotHashPreLayers (W := totalW) (m := m) (s := s)
          (base := W + j * stride) hm hcoeffs_len hslen
          (fun q hq ↦ lt_of_lt_of_le (hslt q hq) (Nat.le_add_right _ _))
          (by dsimp only [stride] at hmul htot ⊢; omega)
          (fun q hq1 hq2 ↦ hclean q (by omega) (by omega))
        dsimp only at hcl_j
        rw [hcl_j.1, OracleLayer.slotPhase_eq]
        have hrb_eq : ∀ q < W, readBit z q = readBit (z ∘ blockEmb 0 hle) q := fun q hq ↦ by
          rw [readBit_of_lt z (by omega), readBit_of_lt (z ∘ blockEmb 0 hle) hq]
          simp [blockEmb]
        have hmap_eq : (slots.getD j ([], 0)).1.map (readBit z) =
            (slots.getD j ([], 0)).1.map (readBit (z ∘ blockEmb 0 hle)) :=
          List.map_congr_left fun q hq ↦ hrb_eq q (hslt q (List.mem_cons_of_mem _ hq))
        have hs2_eq : readBit z (slots.getD j ([], 0)).2 =
            readBit (z ∘ blockEmb 0 hle) (slots.getD j ([], 0)).2 :=
          hrb_eq _ (hslt _ (List.mem_cons_self ..))
        rw [hmap_eq, hs2_eq]
        set u := lsbValue ((slots.getD j ([], 0)).1.map (readBit (z ∘ blockEmb 0 hle)))
        change _ = match decodeQueryNat u with
          | none => (1 : ℂ)
          | some w =>
            if (readBit (z ∘ blockEmb 0 hle) (slots.getD j ([], 0)).2 &&
                trinomialHashOracle s coeffs w) = true then -1 else 1
        cases hdec : decodeQueryNat u with
        | none =>
          have hu0 : u = 0 := by
            by_contra hne
            have hsome := decodeQueryNat_isSome_of_pos (Nat.pos_of_ne_zero hne)
            rw [hdec] at hsome; simp at hsome
          simp [hu0]
        | some w =>
          have henc : encodeQueryNat w = u := encodeQueryNat_decodeQueryNat hdec
          have hu_ne : u ≠ 0 := by have := encodeQueryNat_pos w; omega
          simp [hu_ne, trinomialHashOracle_eq, henc]
      rw [hprod]
    · rw [ite_eq_right hzero, ite_eq_right hzero, mul_zero]

private lemma ket_inputState_padBlock' {W totalW : ℕ} (hle : 0 + W ≤ totalW)
    {x : List Bool} (hx : x.length ≤ W) :
    ket (inputState totalW x) = padBlock (blockEmb 0 hle) (ket (inputState W x)) := by
  ext z
  rw [ket_apply, padBlock_apply]
  by_cases hzero : AgreeOff (blockEmb 0 hle) z (fun _ ↦ false)
  · rw [ite_eq_left hzero, ket_apply]
    have hiff : z = inputState totalW x ↔ z ∘ blockEmb 0 hle = inputState W x := by
      constructor
      · intro hz; ext i; rw [hz]; simp [inputState, blockEmb]
      · intro hz; ext j
        by_cases hj : j.val < W
        · have := congrFun hz ⟨j.val, hj⟩
          simpa [inputState, blockEmb] using this
        · rw [hzero j fun i hi ↦ by
            have := congrArg Fin.val hi; simp [blockEmb] at this; omega]
          simp [inputState, List.getElem?_eq_none (by omega : x.length ≤ j.val)]
    simp [hiff]
  · rw [ite_eq_right hzero]
    have hne : z ≠ inputState totalW x := by
      intro hz; apply hzero
      intro j hj
      have hjW : W ≤ j.val := by
        by_contra hlt; push Not at hlt
        exact hj ⟨j.val, hlt⟩ (Fin.ext (by simp [blockEmb]))
      rw [hz]; simp [inputState, List.getElem?_eq_none (by omega : x.length ≤ j.val)]
    simp [hne]

private lemma measureProb_padBlock_accepting' {W totalW : ℕ} (hle : 0 + W ≤ totalW)
    (hW : 0 < W) (φ : Qubits W) :
    measureProb (padBlock (blockEmb 0 hle) φ) (accepting totalW) =
      measureProb φ (accepting W) := by
  unfold measureProb
  let lift : (Fin W → Bool) → (Fin totalW → Bool) := fun y j ↦
    if hj : j.val < W then y ⟨j.val, hj⟩ else false
  have hsupp : ∀ z : Fin totalW → Bool,
      AgreeOff (blockEmb 0 hle) z (fun _ ↦ false) ↔
      ∃ y : Fin W → Bool, lift y = z := fun z ↦ by
    constructor
    · intro hzero
      refine ⟨z ∘ blockEmb 0 hle, funext fun j ↦ ?_⟩
      dsimp only [lift]
      split_ifs with hj
      · simp [blockEmb]
      · exact (hzero j fun i hi ↦ by
          have := congrArg Fin.val hi; simp [blockEmb] at this; omega).symm
    · rintro ⟨y, rfl⟩ j hj
      dsimp only [lift]
      rw [dite_eq_right]
      intro hlt; exact hj ⟨j.val, hlt⟩ (Fin.ext (by simp [blockEmb]))
  have hcomp : ∀ y : Fin W → Bool, lift y ∘ blockEmb 0 hle = y := fun y ↦ by
    ext i; simp [lift, blockEmb]
  have hacc : ∀ y : Fin W → Bool, lift y ∈ accepting totalW ↔ y ∈ accepting W := fun y ↦ by
    rw [mem_accepting (by omega : 0 < totalW), mem_accepting hW]
    simp [lift, hW]
  have hzero_outside : ∀ z ∈ accepting totalW,
      z ∉ (accepting W).image lift → ‖(padBlock (blockEmb 0 hle) φ).ofLp z‖ ^ 2 = 0 := by
    intro z hzacc hznot
    rw [padBlock_apply, ite_eq_right]
    · simp
    · intro hz
      obtain ⟨y, rfl⟩ := (hsupp z).mp hz
      exact hznot (Finset.mem_image.mpr ⟨y, (hacc y).mp hzacc, rfl⟩)
  rw [← Finset.sum_subset (Finset.image_subset_iff.mpr fun y hy ↦ (hacc y).mpr hy) hzero_outside]
  rw [Finset.sum_image (fun y₁ _ y₂ _ heq ↦ by rw [← hcomp y₁, ← hcomp y₂, heq])]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [padBlock_apply, ite_eq_left ((hsupp (lift y)).mpr ⟨y, rfl⟩), hcomp]

/-- **Exact acceptance-probability soundness of `substHashCircuit`**: substituting the degree-`< k`
trinomial hash polynomial with `r = 3 ^ s` into a well-formed `LayeredOracleCircuit` `C` produces
a pure `LayeredCircuit` whose acceptance probability on `x` equals
`C.acceptProb (trinomialHashOracle s coeffs) x`. -/
theorem acceptProb_substHashCircuit {s : ℕ} {C : LayeredOracleCircuit} {x : List Bool}
    (hC : C.WellFormed x.length) (hm : C.queryWidth + 1 ≤ 2 * 3 ^ s)
    {coeffs : List (List Bool)} (hcoeffs_len : ∀ c ∈ coeffs, c.length = 2 * 3 ^ s) :
    (substHashCircuit C (3 ^ s) coeffs).acceptProb x =
      C.acceptProb (trinomialHashOracle s coeffs) x := by
  have hC' := (LayeredOracleCircuit.wellFormed_iff x.length C).mp hC
  have hle : 0 + C.width ≤ (substHashCircuit C (3 ^ s) coeffs).width := by
    rw [width_substHashCircuit]; omega
  have hrun : ∀ (ls : List OracleLayer) (ψ : Qubits C.width),
      (∀ L ∈ ls, L.WellFormed C.width C.queryWidth) →
      (∀ L ∈ ls, ∀ slots, L = .query slots →
        C.width + slots.length * hashSlotStride C.queryWidth (3 ^ s) coeffs.length ≤
          (substHashCircuit C (3 ^ s) coeffs).width) →
      Circuit.eval (Circuit.ofCodes (substHashCircuit C (3 ^ s) coeffs).width
        (ls.flatMap (substHashLayer C.width C.queryWidth (3 ^ s) coeffs)).flatten)
        (padBlock (blockEmb 0 hle) ψ) =
      padBlock (blockEmb 0 hle)
        (LayeredOracleCircuit.runLayers C.width (trinomialHashOracle s coeffs) ls ψ) := by
    intro ls
    induction ls with
    | nil => intro ψ _ _; simp [LayeredOracleCircuit.runLayers_nil, Circuit.eval_nil]
    | cons L rest ih =>
      intro ψ hwf hcap
      rw [List.flatMap_cons, List.flatten_append, Circuit.ofCodes_append, Circuit.eval_append,
        eval_substHashLayer_padBlock hle hm hcoeffs_len (hwf L (List.mem_cons_self ..))
          (hcap L (List.mem_cons_self ..)) ψ,
        LayeredOracleCircuit.runLayers_cons]
      exact ih _ (fun L' hL' ↦ hwf L' (List.mem_cons_of_mem _ hL'))
        (fun L' hL' ↦ hcap L' (List.mem_cons_of_mem _ hL'))
  rw [LayeredCircuit.acceptProb_eq, layers_substHashCircuit,
    Cslib.Quantum.acceptProb, Circuit.run, LayeredOracleCircuit.acceptProb_eq,
    ket_inputState_padBlock' hle hC'.1]
  rw [hrun C.layers (ket (inputState C.width x)) hC'.2.2 (fun L hL slots hEq ↦ by
    subst hEq
    have hsl := mem_query_length_le_maxParallelSlots hL
    rw [width_substHashCircuit]
    have := Nat.mul_le_mul_right (hashSlotStride C.queryWidth (3 ^ s) coeffs.length) hsl
    omega)]
  exact measureProb_padBlock_accepting' hle hC'.2.1 _

/-! ### Part 4: Exact Uniform-Oracle Expectation Preservation -/

private noncomputable def bitStringEquivFinLSB (D : ℕ) : BitString D ≃ Fin (2 ^ D) :=
  Equiv.ofBijective
    (fun w ↦ ⟨lsbValue (List.ofFn w), by
      have h := lsbValue_lt_two_pow (List.ofFn w)
      simpa using h⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun w₁ w₂ heq ↦ by
        ext i
        have hval : lsbValue (List.ofFn w₁) = lsbValue (List.ofFn w₂) := congrArg Fin.val heq
        have htb := congrArg (fun n : ℕ ↦ n.testBit i.val) hval
        rw [testBit_lsbValue, testBit_lsbValue,
          List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp),
          List.getElem_ofFn, List.getElem_ofFn] at htb
        exact htb,
       by simp⟩)

private def finTwoEquivBool' : Fin (2 ^ 1) ≃ Bool where
  toFun b := decide (b.val = 1)
  invFun b := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  left_inv b := by fin_cases b <;> decide
  right_inv b := by cases b <;> decide

/-- **Exact expectation preservation of Estrin hash substitution**: sampling
`k = 2 * (C.effectiveRounds * C.effectiveSlots)` uniform `(2 * trinomialLimb C.queryWidth)`-bit
coefficient lists `words` and running the pure `LayeredCircuit`
`substHashCircuit C (trinomialLimb C.queryWidth) ((List.ofFn words).map List.ofFn)` has the EXACT
same expected acceptance probability as `C` queried against a uniformly random oracle. -/
theorem expect_acceptProb_substHashCircuit_eq {C : LayeredOracleCircuit} {x : List Bool}
    (hC : C.WellFormed x.length) :
    let k := 2 * (C.effectiveRounds * C.effectiveSlots)
    𝔼 words : Fin k → BitString (2 * trinomialLimb C.queryWidth),
      (substHashCircuit C (trinomialLimb C.queryWidth)
        ((List.ofFn words).map List.ofFn)).acceptProb x =
    𝔼 y : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool,
      (C.toParallelQuantumAlg x).acceptProb y := by
  intro k
  set m := C.queryWidth
  set s := trinomialStep (2 ^ (m + 1)) 1
  have hr_eq : trinomialLimb m = 3 ^ s := trinomialLimb_eq m
  have hm_le : m + 1 ≤ 2 * 3 ^ s := by rw [← hr_eq]; exact le_two_mul_trinomialLimb m
  have h2m_pos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 two_pos
  let emb : Fin (2 ^ (m + 1) - 1) → Fin (2 ^ (m + 1)) := fun i ↦ ⟨i.val + 1, by omega⟩
  have hemb_inj : Function.Injective emb := fun i j h ↦ Fin.ext (by
    have := congrArg Fin.val h; dsimp only [emb] at this; omega)
  let hHash : (Fin k → Fin (2 ^ (2 * 3 ^ s))) → Fin (2 ^ (m + 1) - 1) → Bool :=
    fun c i ↦ finTwoEquivBool' (trinomialPolyHash s k (2 ^ (m + 1)) 1 c (emb i))
  have hkwise : IsKWiseIndependentHash k hHash := by
    have hU : 2 ^ (m + 1) ≤ 2 ^ (2 * 3 ^ s) := Nat.pow_le_pow_right two_pos hm_le
    have hM : 1 ≤ 2 * 3 ^ s := by omega
    exact ((isKWiseIndependentHash_trinomialPolyHash (t := s) (k := k) hU hM).map_equiv
      finTwoEquivBool').comp hemb_inj
  have hlow := C.acceptProb_mem_lowDegree hC x
  have hEq := hkwise.isKWiseIndependent_map.sum_mul_eq_expect_of_mem_lowDegree hlow
  -- Rewrite the LHS sum over `PMF.map` as `𝔼 c, f (hHash c)`
  let f : (Fin (2 ^ (m + 1) - 1) → Bool) → ℝ := (C.toParallelQuantumAlg x).acceptProb
  have hexp_c : 𝔼 c : Fin k → Fin (2 ^ (2 * 3 ^ s)), f (hHash c) =
      𝔼 y : Fin (2 ^ (m + 1) - 1) → Bool, f y := by
    rw [← hEq]
    have hmap : ∀ y : Fin (2 ^ (m + 1) - 1) → Bool,
        (((PMF.uniformOfFintype (Fin k → Fin (2 ^ (2 * 3 ^ s)))).map hHash) y).toReal =
          ((Finset.univ.filter fun c ↦ hHash c = y).card : ℝ) /
            (Fintype.card (Fin k → Fin (2 ^ (2 * 3 ^ s))) : ℝ) := fun y ↦ by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
      · have h1 : (∑ a : Fin k → Fin (2 ^ (2 * 3 ^ s)),
              (@ite ENNReal (y = hHash a) (Classical.propDecidable _)
                (PMF.uniformOfFintype (Fin k → Fin (2 ^ (2 * 3 ^ s))) a) 0).toReal) =
            ∑ c : Fin k → Fin (2 ^ (2 * 3 ^ s)),
              if hHash c = y then ((Fintype.card (Fin k → Fin (2 ^ (2 * 3 ^ s))) : ℝ))⁻¹
              else 0 := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases hc : hHash c = y
          · rw [ite_eq_left hc.symm, ite_eq_left hc, PMF.uniformOfFintype_apply,
              ENNReal.toReal_inv, ENNReal.toReal_natCast]
          · rw [ite_eq_right (Ne.symm hc), ite_eq_right hc, ENNReal.toReal_zero]
        rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      · intro c _
        split_ifs
        · rw [PMF.uniformOfFintype_apply]
          exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
        · exact ENNReal.zero_ne_top
    simp_rw [hmap, div_mul_eq_mul_div, ← Finset.sum_div, Finset.expect_eq_sum_div_card,
      Finset.card_univ]
    congr 1
    have hgrp : ∀ y : Fin (2 ^ (m + 1) - 1) → Bool,
        ((Finset.univ.filter fun c ↦ hHash c = y).card : ℝ) * f y =
          ∑ c ∈ Finset.univ.filter (fun c ↦ hHash c = y), f (hHash c) := fun y ↦ by
      calc ((Finset.univ.filter fun c ↦ hHash c = y).card : ℝ) * f y
          = ∑ _c ∈ Finset.univ.filter (fun c ↦ hHash c = y), f y := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ c ∈ Finset.univ.filter (fun c ↦ hHash c = y), f (hHash c) :=
              Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]
    change _ = ∑ y, ((Finset.univ.filter fun c ↦ hHash c = y).card : ℝ) * f y
    simp_rw [hgrp]
    exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
  -- Reindex along the bijection `words ≃ c`
  let eqv : (Fin k → BitString (2 * trinomialLimb m)) ≃ (Fin k → Fin (2 ^ (2 * 3 ^ s))) :=
    Equiv.piCongrRight fun _ ↦
      (Equiv.cast (by rw [hr_eq])).trans (bitStringEquivFinLSB (2 * 3 ^ s))
  rw [← hexp_c]
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ]
  have hcard : Fintype.card (Fin k → BitString (2 * trinomialLimb m)) =
      Fintype.card (Fin k → Fin (2 ^ (2 * 3 ^ s))) := Fintype.card_congr eqv
  rw [hcard]
  congr 1
  refine Fintype.sum_equiv eqv _ _ fun words ↦ ?_
  have hlen_w : ∀ c ∈ (List.ofFn words).map List.ofFn, c.length = 2 * 3 ^ s := by
    intro c hc
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hc
    simp [hr_eq]
  have hsubst :
      (substHashCircuit C (trinomialLimb m) ((List.ofFn words).map List.ofFn)).acceptProb x =
      C.acceptProb (trinomialHashOracle s ((List.ofFn words).map List.ofFn)) x := by
    have hcirc : substHashCircuit C (trinomialLimb m) ((List.ofFn words).map List.ofFn) =
        substHashCircuit C (3 ^ s) ((List.ofFn words).map List.ofFn) :=
      congrArg (fun r ↦ substHashCircuit C r ((List.ofFn words).map List.ofFn)) hr_eq
    rw [hcirc]
    exact acceptProb_substHashCircuit hC hm_le hlen_w
  rw [hsubst, ← C.toParallelQuantumAlg_acceptProb hC]
  dsimp only [f]
  congr 1
  ext i
  rw [oracleFinVec_apply, trinomialHashOracle_eq, encodeQueryNat_queryWordOfFin]
  dsimp only [hHash, finTwoEquivBool', Equiv.coe_fn_mk, trinomialPolyHash]
  simp only [pow_one]
  have hhorner := trinomialHornerEval_eq s k (2 ^ (m + 1)) (Nat.pow_le_pow_right two_pos hm_le)
    (eqv words) (emb i)
  have hmap_eq : ((List.ofFn words).map List.ofFn).map lsbValue =
      List.ofFn fun j : Fin k ↦ (eqv words j).val := by
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    simp only [List.getElem_map, List.getElem_ofFn, eqv, Equiv.piCongrRight_apply,
      bitStringEquivFinLSB]
    congr 1
    have hcast : ∀ {a b : ℕ} (hab : a = b) (w : BitString a),
        List.ofFn (Equiv.cast (congrArg BitString hab) w) = List.ofFn w := by
      intro a b hab w; subst hab; rfl
    exact (hcast (congrArg (2 * ·) hr_eq) (words ⟨j, by simpa using hj⟩)).symm
  rw [hmap_eq, hhorner]

end Papers.arxiv_2608_19158
