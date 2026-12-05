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

public import Papers.arxiv_2608_19158.OracleRestrictEval
public import Papers.arxiv_2608_19158.OracleRestrictPoly
public import Papers.arxiv_2608_19158.SlotRegularity

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD

/-!
# Soundness of `restrictCircuit`: Acceptance Probabilities and Slot Query Weights

This module proves the exact quantum soundness of the polylogarithmic-depth oracle-restriction
compiler `restrictCircuit C π` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
1. `eval_restrictOracleLayer_padBlock`: layer-by-layer preservation of padded states.
2. `acceptProb_restrictCircuit`:
   `(restrictCircuit C π).acceptProb O x = C.acceptProb (restrictOracleList π O) x`.
3. `slotTotalIndexWeight_restrictCircuit` and `expect_slotTotalIndexWeight_restrictCircuit`: the
   slot-summed query weight of `restrictCircuit C π` vanishes on restricted coordinates and equals
   that of `C|_π` on unrestricted coordinates, so its expected weight under a uniform oracle equals
   `C.restrictSlotWeight (restrictionOfList C.queryWidth π) i`.

## Main results

* `Papers.arxiv_2608_19158.eval_restrictOracleLayer_padBlock`.
* `Papers.arxiv_2608_19158.acceptProb_restrictCircuit`.
* `Papers.arxiv_2608_19158.slotTotalIndexWeight_restrictCircuit`,
  `Papers.arxiv_2608_19158.expect_slotTotalIndexWeight_restrictCircuit`.
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.Quantum Cslib.BitString

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Single-Slot Phase Identity and Layer-by-Layer Preservation -/

private lemma slotPhase_restrict_eq {totalW m : ℕ} {πm : List (List Bool × Bool)}
    {s : OracleSlot} {base : ℕ}
    (hK : 1 ≤ πm.length)
    (hπm_len : ∀ p ∈ πm, p.1.length ≤ m)
    (hπm_nd : (πm.map Prod.fst).Nodup)
    (hslen : s.1.length = m + 1) (hsnd : (s.2 :: s.1).Nodup)
    (hslt : ∀ q ∈ s.2 :: s.1, q < base)
    (hbase : base + restrictSlotStride m πm.length ≤ totalW)
    (O : Oracle) {x : Fin totalW → Bool}
    (hclean : ∀ q, base ≤ q → q < base + restrictSlotStride m πm.length → readBit x q = false) :
    let xF := GateCode.classicalRun (slotRestrictPreLayers m πm s base).flatten x
    let qsBase := base + restrictOffQsMask m πm.length
    let s' : OracleSlot := ((List.range (m + 1)).map (qsBase + ·), qsBase + (m + 1))
    let kick := base + restrictOffKick m πm.length
    OracleLayer.slotPhase O xF s' * (if readBit xF kick then (-1 : ℂ) else 1) =
      OracleLayer.slotPhase (restrictOracleList πm O) x s := by
  intro xF qsBase s' kick
  have hcl := classicalRun_slotRestrictPreLayers hK hπm_len hπm_nd hslen hsnd hslt hbase hclean
  dsimp only at hcl
  obtain ⟨hqs', hph', hkick⟩ := hcl
  set u := lsbValue (s.1.map (readBit x))
  set hitOpt := πm.find? fun p ↦ decide (encodeQueryNat p.1 = u)
  cases hhit : πm.find? fun p ↦ decide (encodeQueryNat p.1 = u) with
  | some p =>
    have hhit' : hitOpt = some p := hhit
    have hpmem : p ∈ πm := List.mem_of_find?_eq_some hhit
    have hpsat := List.find?_some hhit
    simp only [decide_eq_true_eq] at hpsat
    have hph'_false : readBit xF (qsBase + (m + 1)) = false := by
      dsimp only [xF, qsBase]; rw [hph', hhit']; simp
    have hslot'_one : OracleLayer.slotPhase O xF s' = 1 := by
      rw [OracleLayer.slotPhase_eq]; simp only [s', hph'_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]; cases decodeQueryNat _ <;> rfl
    have hkick_eq : readBit xF kick = (readBit x s.2 && p.2) := by
      dsimp only [xF, kick]; rw [hkick, hhit']; simp
    have hfind_p : πm.find? (fun q ↦ q.1 == p.1) = some p := by
      cases hf : πm.find? fun q ↦ q.1 == p.1 with
      | none =>
        exfalso; have := List.find?_eq_none.mp hf p hpmem; simp at this
      | some q =>
        have hqmem := List.mem_of_find?_eq_some hf
        have hqeq := List.find?_some hf; simp only [beq_iff_eq] at hqeq
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hqmem
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpmem
        have hmeq : (πm.map Prod.fst)[i]'(by simp only [List.length_map]; exact hi) =
            (πm.map Prod.fst)[j]'(by simp only [List.length_map]; exact hj) := by simp [hqeq]
        have hij : i = j := (List.Nodup.getElem_inj_iff hπm_nd).mp hmeq
        subst hij; rfl
    have hdec : decodeQueryNat u = some p.1 := by rw [← hpsat, decodeQueryNat_encodeQueryNat]
    rw [hslot'_one, one_mul, hkick_eq, OracleLayer.slotPhase_eq, hdec]
    dsimp only; simp only [restrictOracleList_apply, hfind_p]
  | none =>
    have hhit' : hitOpt = none := hhit
    have hkick_false : readBit xF kick = false := by dsimp only [xF, kick]; rw [hkick, hhit']; simp
    have hph'_eq : readBit xF (qsBase + (m + 1)) = readBit x s.2 := by
      dsimp only [xF, qsBase]; rw [hph', hhit']; simp
    have hbits_eq : s'.1.map (readBit xF) = s.1.map (readBit x) := by
      refine List.ext_getElem (by simp [s', hslen]) fun b hb₁ hb₂ ↦ ?_
      have hb : b < m + 1 := by simpa [s'] using hb₁
      simp only [s', List.getElem_map, List.getElem_range]
      rw [hqs' b hb, hhit', Option.isSome_none, Bool.not_false, Bool.and_true,
        List.getD_eq_getElem _ _ (by omega)]
    rw [hkick_false, ite_eq_right Bool.false_ne_true, mul_one, OracleLayer.slotPhase_eq,
      OracleLayer.slotPhase_eq, hbits_eq]
    dsimp only [s']
    rw [hph'_eq]
    cases hdec : decodeQueryNat (lsbValue (s.1.map (readBit x))) with
    | none => rfl
    | some w =>
      have hfind_none : πm.find? (fun p ↦ p.1 == w) = none := by
        rw [List.find?_eq_none]
        intro p hp
        simp only [beq_iff_eq]
        intro hpw
        subst hpw
        have h1 : encodeQueryNat p.1 = u := encodeQueryNat_decodeQueryNat hdec
        have h2 := List.find?_eq_none.mp hhit p hp
        exact h2 (decide_eq_true h1)
      simp [restrictOracleList_apply, hfind_none]

private def preGsOf (W m : ℕ) (πm : List (List Bool × Bool)) (slots : List OracleSlot) :
    List (List GateCode) :=
  transposeBlocks (restrictSlotPreDepth m πm.length)
    ((List.range slots.length).map fun j ↦
      slotRestrictPreLayers m πm (slots.getD j ([], 0)) (W + j * restrictSlotStride m πm.length))

private lemma classicalRun_preGs_restrict {totalW W m : ℕ} {πm : List (List Bool × Bool)}
    {slots : List OracleSlot}
    (hK : 1 ≤ πm.length)
    (hslots_wf : OracleLayer.WellFormed W m (.query slots))
    (htot : W + slots.length * restrictSlotStride m πm.length ≤ totalW) :
    let stride := restrictSlotStride m πm.length
    let preGs := preGsOf W m πm slots
    GateCode.IsClassical totalW preGs.flatten ∧
    (∀ (x : Fin totalW → Bool),
      ∀ j < slots.length,
        let xF := GateCode.classicalRun preGs.flatten x
        let xj := GateCode.classicalRun
          (slotRestrictPreLayers m πm (slots.getD j ([], 0)) (W + j * stride)).flatten x
        ∀ q, W + j * stride ≤ q → q < W + j * stride + stride →
          readBit xF q = readBit xj q) := by
  intro stride preGs
  rw [OracleLayer.wellFormed_query_iff] at hslots_wf
  have hslot_wf : ∀ j < slots.length,
      (slots.getD j ([], 0)).1.length = m + 1 ∧
      ((slots.getD j ([], 0)).2 :: (slots.getD j ([], 0)).1).Nodup ∧
      ∀ q ∈ (slots.getD j ([], 0)).2 :: (slots.getD j ([], 0)).1, q < W := by
    intro j hj
    rw [List.getD_eq_getElem _ _ hj]
    have hmem := List.getElem_mem hj
    exact ⟨hslots_wf.1 _ hmem, (List.nodup_flatMap.mp hslots_wf.2.1).1 _ hmem, hslots_wf.2.2 _ hmem⟩
  let blocks := (List.range slots.length).map fun j ↦
    slotRestrictPreLayers m πm (slots.getD j ([], 0)) (W + j * stride)
  have hblocks_len : ∀ B ∈ blocks, B.length = restrictSlotPreDepth m πm.length := fun B hB ↦ by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hB; exact length_slotRestrictPreLayers ..
  have hblocks_wf : ∀ B ∈ blocks, ∀ l ∈ B, WellFormedGateLayer totalW l := fun B hB l hl ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
    have hj' := List.mem_range.mp hj
    have hsw := hslot_wf j hj'
    have hmul : (j + 1) * stride ≤ slots.length * stride := Nat.mul_le_mul_right _ hj'
    rw [Nat.add_mul, one_mul] at hmul
    exact (isClassical_slotRestrictPreLayers hK hsw.1 hsw.2.1
      (fun q hq ↦ lt_of_lt_of_le (hsw.2.2 q hq) (by omega))
      (show W + j * stride + restrictSlotStride m πm.length ≤ totalW by
        change W + j * stride + stride ≤ totalW
        change W + slots.length * stride ≤ totalW at htot; omega)).1 l hl
  have hblocks_cl : ∀ B ∈ blocks, ∀ l ∈ B, ∀ g ∈ l, g.1 = false := fun B hB l hl g hg ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
    have hj' := List.mem_range.mp hj
    have hsw := hslot_wf j hj'
    have hmul : (j + 1) * stride ≤ slots.length * stride := Nat.mul_le_mul_right _ hj'
    rw [Nat.add_mul, one_mul] at hmul
    exact (isClassical_slotRestrictPreLayers hK hsw.1 hsw.2.1
      (fun q hq ↦ lt_of_lt_of_le (hsw.2.2 q hq) (by omega))
      (show W + j * stride + restrictSlotStride m πm.length ≤ totalW by
        change W + j * stride + stride ≤ totalW
        change W + slots.length * stride ≤ totalW at htot; omega)).2 l hl g hg
  have hblocks_disj : blocks.Pairwise fun B₁ B₂ ↦
      ∀ l₁ ∈ B₁, ∀ g₁ ∈ l₁, ∀ l₂ ∈ B₂, ∀ g₂ ∈ l₂,
        ∀ w ∈ gateCodeWires g₁, w ∉ gateCodeWires g₂ := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {j₁ j₂} hj₁ hj₂ hne ↦ ?_) List.nodup_range
    have hj₁' := List.mem_range.mp hj₁; have hj₂' := List.mem_range.mp hj₂
    have hsw₁ := hslot_wf j₁ hj₁'; have hsw₂ := hslot_wf j₂ hj₂'
    intro l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂
    have h1 := mem_gateCodeWires_slotRestrictPreLayers hK hsw₁.1 hl₁ hg₁ hw₁
    have h2 := mem_gateCodeWires_slotRestrictPreLayers hK hsw₂.1 hl₂ hg₂ hw₂
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have hpw := (List.nodup_flatMap.mp hslots_wf.2.1).2
      rw [List.getD_eq_getElem _ _ hj₁'] at h1
      rw [List.getD_eq_getElem _ _ hj₂'] at h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hpw j₁ j₂ hj₁' hj₂' hlt h1 h2
      · exact List.pairwise_iff_getElem.mp hpw j₂ j₁ hj₂' hj₁' hgt h2 h1
    · have := hsw₁.2.2 w h1; omega
    · have := hsw₂.2.2 w h2; omega
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (j₁ + 1) * stride ≤ j₂ * stride := Nat.mul_le_mul_right _ hlt
        rw [Nat.add_mul, one_mul] at this; omega
      · have : (j₂ + 1) * stride ≤ j₁ * stride := Nat.mul_le_mul_right _ hgt
        rw [Nat.add_mul, one_mul] at this; omega
  refine ⟨isClassical_flatten_of_layers (wellFormed_transposeBlocks hblocks_wf hblocks_disj)
    (classical_transposeBlocks hblocks_cl), fun x j hj q hq1 hq2 ↦ ?_⟩
  change readBit (GateCode.classicalRun (transposeBlocks _ blocks).flatten x) q = _
  rw [classicalRun_transposeBlocks hblocks_len hblocks_wf hblocks_cl hblocks_disj]
  have hsplit : List.range slots.length =
      List.range j ++ [j] ++ (List.range (slots.length - (j + 1))).map (· + (j + 1)) := by
    have hlen : slots.length = j + (1 + (slots.length - (j + 1))) := by omega
    conv_lhs => rw [hlen, List.range_add, List.range_add]
    simp only [List.range_one, List.map_append, List.map_singleton, List.map_map, Function.comp_def,
      add_zero, List.append_assoc]
    congr 2
    refine List.map_congr_left fun k _ ↦ by omega
  have hrun_split : blocks.flatMap List.flatten =
      (((List.range j).map fun i ↦
          slotRestrictPreLayers m πm (slots.getD i ([], 0)) (W + i * stride)).flatMap List.flatten)
        ++ (slotRestrictPreLayers m πm (slots.getD j ([], 0)) (W + j * stride)).flatten
        ++ ((((List.range (slots.length - (j + 1))).map (· + (j + 1))).map fun i ↦
          slotRestrictPreLayers m πm (slots.getD i ([], 0)) (W + i * stride)).flatMap
            List.flatten) := by
    dsimp only [blocks]
    rw [hsplit, List.map_append, List.map_append, List.map_singleton, List.flatMap_append,
      List.flatMap_append, List.flatMap_singleton]
  rw [hrun_split, GateCode.classicalRun_append, GateCode.classicalRun_append]
  have hne_target : ∀ (gs : List GateCode) (q' : ℕ),
      (∀ g ∈ gs, g.2.1 ≠ q') → ∀ (y : Fin totalW → Bool),
      readBit (GateCode.classicalRun gs y) q' = readBit y q' := by
    intro gs q' hne y
    induction gs generalizing y with
    | nil => rfl
    | cons g rest ih =>
      rw [GateCode.classicalRun_cons, ih fun g' hg' ↦ hne g' (List.mem_cons_of_mem _ hg')]
      rw [GateCode.readBit_classicalStep]
      have hg : g.2.1 ≠ q' := hne g (List.mem_cons_self ..)
      have hq' : ¬(q' = g.target ∧ g.target < totalW) := fun h ↦ hg h.1.symm
      rw [decide_eq_false hq', Bool.false_and, Bool.xor_false]
  rw [hne_target _ q fun g hg ↦ by
    obtain ⟨B, hB, hgB⟩ := List.mem_flatMap.mp hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hB
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨l, hl, hgl⟩ := List.mem_flatten.mp hgB
    have ht := target_mem_slotRestrictPreLayers hK hl hgl
    have hmul : (j + 1) * stride ≤ (t + (j + 1)) * stride := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hmul; omega]
  set xPre := GateCode.classicalRun
    (((List.range j).map fun i ↦
      slotRestrictPreLayers m πm (slots.getD i ([], 0)) (W + i * stride)).flatMap List.flatten) x
  have hpre_agree : ∀ w,
      (w < W ∨ (W + j * stride ≤ w ∧ w < W + j * stride + stride)) →
      readBit xPre w = readBit x w := fun w hw ↦
    hne_target _ w (fun g hg ↦ by
      obtain ⟨B, hB, hgB⟩ := List.mem_flatMap.mp hg
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hB
      have hij : i < j := List.mem_range.mp hi
      obtain ⟨l, hl, hgl⟩ := List.mem_flatten.mp hgB
      have ht := target_mem_slotRestrictPreLayers hK hl hgl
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
  refine hlocal _ (fun g hg w hw ↦ ?_) xPre x hpre_agree q (Or.inr ⟨hq1, hq2⟩)
  obtain ⟨l, hl, hgl⟩ := List.mem_flatten.mp hg
  have hsw := hslot_wf j hj
  rcases mem_gateCodeWires_slotRestrictPreLayers hK hsw.1 hl hgl hw with h1 | h2
  · exact Or.inl (hsw.2.2 w h1)
  · exact Or.inr h2

/-- Layer-by-layer preservation of `padBlock (blockEmb 0 hle)` under `restrictOracleLayer`. -/
lemma eval_restrictOracleLayer_padBlock {W m totalW : ℕ} (hle : 0 + W ≤ totalW)
    {πm : List (List Bool × Bool)} (hK : 1 ≤ πm.length)
    (hπm_len : ∀ p ∈ πm, p.1.length ≤ m) (hπm_nd : (πm.map Prod.fst).Nodup)
    {L : OracleLayer} (hL : L.WellFormed W m)
    (hslot_cap : ∀ slots, L = .query slots →
      W + slots.length * restrictSlotStride m πm.length ≤ totalW)
    (O : Oracle) (ψ : Qubits W) :
    LayeredOracleCircuit.runLayers totalW O (restrictOracleLayer W m πm L)
      (padBlock (blockEmb 0 hle) ψ) =
      padBlock (blockEmb 0 hle) (L.eval W (restrictOracleList πm O) ψ) := by
  cases L with
  | gates gs =>
    simp only [restrictOracleLayer_gates, LayeredOracleCircuit.runLayers_cons,
      LayeredOracleCircuit.runLayers_nil]
    have hsh : shiftOracleLayer 0 (.gates gs) = .gates gs := by
      simp only [shiftOracleLayer_gates, OracleLayer.gates.injEq]
      exact List.map_id'' (fun g ↦ by rcases g with ⟨b, t, cs⟩; simp [GateCode.shift]) gs
    have hev := eval_shiftOracleLayer_padBlock hle (restrictOracleList πm O) hL ψ
    rw [hsh] at hev
    simpa [OracleLayer.eval_gates] using hev
  | query slots =>
    have htot := hslot_cap slots rfl
    set stride := restrictSlotStride m πm.length
    set preGs := preGsOf W m πm slots
    set slots' := (List.range slots.length).map (restrictMaskedSlot W m πm.length)
    set kicks := (List.range slots.length).map (restrictKickWire W m πm.length)
    have hcl_pre := classicalRun_preGs_restrict hK hL htot
    have hoff_le : restrictOffQsMask m πm.length + (m + 2) < stride := by
      simp only [stride, restrictSlotStride_eq, restrictOffQsMask_eq]; omega
    have hkick_nd : kicks.Nodup := by
      refine List.nodup_range.map fun j₁ j₂ heq ↦ ?_
      change W + j₁ * stride + restrictOffKick m πm.length =
        W + j₂ * stride + restrictOffKick m πm.length at heq
      have hstr_pos : 0 < stride := by simp only [stride, restrictSlotStride_eq]; omega
      exact Nat.eq_of_mul_eq_mul_right hstr_pos (by omega : j₁ * stride = j₂ * stride)
    have hkick_lt : ∀ k ∈ kicks, k < totalW := fun k hk ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
      have hj' := List.mem_range.mp hj
      have hmul : (j + 1) * stride ≤ slots.length * stride := Nat.mul_le_mul_right _ hj'
      rw [Nat.add_mul, one_mul] at hmul
      change W + j * stride + (restrictOffQsMask m πm.length + (m + 2)) < totalW; omega
    ext z
    change (LayeredOracleCircuit.runLayers totalW O
      (preGs.map OracleLayer.gates ++ [.query slots'] ++
        (parallelZLayers kicks).map OracleLayer.gates ++
        (preGs.reverse.map List.reverse).map OracleLayer.gates)
      (padBlock (blockEmb 0 hle) ψ)).ofLp z = _
    rw [eval_classicalQuerySandwich O hcl_pre.1 slots' hkick_nd hkick_lt,
      OracleLayer.eval_query, padBlock_apply, padBlock_apply, OracleLayer.slotsPhaseIsometry_apply]
    by_cases hzero : AgreeOff (blockEmb 0 hle) z (fun _ ↦ false)
    · rw [ite_eq_left hzero, ite_eq_left hzero]
      have hclean : ∀ q, W ≤ q → q < totalW → readBit z q = false := fun q hq1 hq2 ↦ by
        rw [readBit_of_lt z hq2]
        exact hzero ⟨q, hq2⟩ fun i hi ↦ by
          have := congrArg Fin.val hi; simp [blockEmb] at this; omega
      have hprod :
          OracleLayer.slotsPhase O (GateCode.classicalRun preGs.flatten z) slots' *
            (kicks.map fun k ↦
              if readBit (GateCode.classicalRun preGs.flatten z) k then (-1 : ℂ) else 1).prod =
            OracleLayer.slotsPhase (restrictOracleList πm O) (z ∘ blockEmb 0 hle) slots := by
        rw [OracleLayer.slotsPhase_eq, OracleLayer.slotsPhase_eq]
        have hzip : ∀ (n : ℕ) (f g : ℕ → ℂ),
            ((List.range n).map f).prod * ((List.range n).map g).prod =
              ((List.range n).map fun j ↦ f j * g j).prod := fun n f g ↦ by
          induction n with
          | zero => simp
          | succ n ih =>
            simp only [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
              List.prod_singleton]
            rw [← ih]; ring
        simp only [slots', kicks, List.map_map, Function.comp_def]
        rw [hzip]
        have hslots_range : slots = (List.range slots.length).map fun j ↦ slots.getD j ([], 0) := by
          refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
          simp only [List.getElem_map, List.getElem_range]
          rw [List.getD_eq_getElem _ _ hj]
        conv_rhs => rw [hslots_range, List.map_map, Function.comp_def]
        congr 1
        refine List.map_congr_left fun j hj ↦ ?_
        have hj' := List.mem_range.mp hj
        have hwf' := (OracleLayer.wellFormed_query_iff W m slots).mp hL
        have hmem_j : slots.getD j ([], 0) ∈ slots := by
          rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
        have hslen_j := hwf'.1 _ hmem_j
        have hsnd_j := (List.nodup_flatMap.mp hwf'.2.1).1 _ hmem_j
        have hslt_j : ∀ q ∈ (slots.getD j ([], 0)).2 :: (slots.getD j ([], 0)).1,
            q < W + j * stride := fun q hq ↦ lt_of_lt_of_le (hwf'.2.2 _ hmem_j q hq) (by omega)
        have hmul : (j + 1) * stride ≤ slots.length * stride := Nat.mul_le_mul_right _ hj'
        rw [Nat.add_mul, one_mul] at hmul
        set xj := GateCode.classicalRun
          (slotRestrictPreLayers m πm (slots.getD j ([], 0)) (W + j * stride)).flatten z
        have hagree_j := hcl_pre.2 z j hj'
        have hslot_eq :
            OracleLayer.slotPhase O (GateCode.classicalRun preGs.flatten z)
              (restrictMaskedSlot W m πm.length j) =
            OracleLayer.slotPhase O xj (restrictMaskedSlot W m πm.length j) := by
          rw [OracleLayer.slotPhase_eq, OracleLayer.slotPhase_eq]
          have hbits : (restrictMaskedSlot W m πm.length j).1.map
              (readBit (GateCode.classicalRun preGs.flatten z)) =
              (restrictMaskedSlot W m πm.length j).1.map (readBit xj) := by
            refine List.map_congr_left fun q hq ↦ ?_
            simp only [restrictMaskedSlot_eq, List.mem_map, List.mem_range] at hq
            obtain ⟨b, hb, rfl⟩ := hq
            exact hagree_j _ (by omega) (by omega)
          have hph : readBit (GateCode.classicalRun preGs.flatten z)
              (restrictMaskedSlot W m πm.length j).2 =
              readBit xj (restrictMaskedSlot W m πm.length j).2 :=
            hagree_j _ (by simp [restrictMaskedSlot_eq]; omega)
              (by simp [restrictMaskedSlot_eq]; omega)
          rw [hbits, hph]
        have hkick_eq :
            readBit (GateCode.classicalRun preGs.flatten z) (restrictKickWire W m πm.length j) =
              readBit xj (restrictKickWire W m πm.length j) :=
          hagree_j _ (by simp only [restrictKickWire_eq, restrictOffKick_eq]; omega)
            (by simp only [restrictKickWire_eq, restrictOffKick_eq]; omega)
        rw [hslot_eq, hkick_eq]
        have hsp := slotPhase_restrict_eq hK hπm_len hπm_nd hslen_j hsnd_j hslt_j (by omega) O
          (fun q h1 h2 ↦ hclean q (by omega) (by omega))
        refine hsp.trans ?_
        rw [OracleLayer.slotPhase_eq, OracleLayer.slotPhase_eq]
        have hrb : ∀ q < W, readBit z q = readBit (z ∘ blockEmb 0 hle) q := fun q hq ↦ by
          rw [readBit_of_lt z (by omega), readBit_of_lt _ hq]; simp [blockEmb]
        have hbits_z : (slots.getD j ([], 0)).1.map (readBit z) =
            (slots.getD j ([], 0)).1.map (readBit (z ∘ blockEmb 0 hle)) :=
          List.map_congr_left fun q hq ↦ hrb q (hwf'.2.2 _ hmem_j q (List.mem_cons_of_mem _ hq))
        have hph_z : readBit z (slots.getD j ([], 0)).2 =
            readBit (z ∘ blockEmb 0 hle) (slots.getD j ([], 0)).2 :=
          hrb _ (hwf'.2.2 _ hmem_j _ (List.mem_cons_self ..))
        rw [hbits_z, hph_z]
        rfl
      rw [hprod]
    · rw [ite_eq_right hzero, ite_eq_right hzero, mul_zero]

/-! ### Part 2: Exact Acceptance Probability of `restrictCircuit` -/

private lemma ket_inputState_padBlock {W totalW : ℕ} (hle : 0 + W ≤ totalW)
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

private lemma measureProb_padBlock_accepting {W totalW : ℕ} (hle : 0 + W ≤ totalW)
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

private lemma runLayers_restrictOracleList_filter_eq {W m : ℕ} (π : List (List Bool × Bool))
    (O : Oracle) (ls : List OracleLayer) (ψ : Qubits W)
    (hls : ∀ L ∈ ls, L.WellFormed W m) :
    LayeredOracleCircuit.runLayers W
        (restrictOracleList (π.filter fun p ↦ decide (p.1.length ≤ m)) O) ls ψ =
      LayeredOracleCircuit.runLayers W (restrictOracleList π O) ls ψ := by
  induction ls generalizing ψ with
  | nil => simp [LayeredOracleCircuit.runLayers_nil]
  | cons L rest ih =>
    rw [LayeredOracleCircuit.runLayers_cons, LayeredOracleCircuit.runLayers_cons]
    have hstep : L.eval W (restrictOracleList (π.filter fun p ↦ decide (p.1.length ≤ m)) O) ψ =
        L.eval W (restrictOracleList π O) ψ := by
      cases L with
      | gates gs => simp [OracleLayer.eval_gates]
      | query slots =>
        rw [OracleLayer.eval_query, OracleLayer.eval_query]
        have hwf := (OracleLayer.wellFormed_query_iff _ _ _).mp (hls _ (List.mem_cons_self ..))
        ext z
        rw [OracleLayer.slotsPhaseIsometry_apply, OracleLayer.slotsPhaseIsometry_apply]
        congr 1
        rw [OracleLayer.slotsPhase_eq, OracleLayer.slotsPhase_eq]
        congr 1
        refine List.map_congr_left fun s hs ↦ ?_
        rw [OracleLayer.slotPhase_eq, OracleLayer.slotPhase_eq]
        have hlt_u : lsbValue (s.1.map (readBit z)) < 2 ^ (m + 1) := by
          have := lsbValue_lt_two_pow (s.1.map (readBit z))
          rwa [List.length_map, hwf.1 s hs] at this
        cases hdec : decodeQueryNat (lsbValue (s.1.map (readBit z))) with
        | none => rfl
        | some w =>
          have hw : w.length ≤ m := length_of_decodeQueryNat hdec hlt_u
          dsimp only
          rw [restrictOracleList_filter_eq π O hw]
    rw [hstep]
    exact ih _ fun L' hL' ↦ hls L' (List.mem_cons_of_mem _ hL')

/-- **Exact acceptance-probability soundness of `restrictCircuit`**: on any well-formed layered
oracle circuit `C` (`C.WellFormed x.length`) and duplicate-free restriction list `π`,
`(restrictCircuit C π).acceptProb O x = C.acceptProb (restrictOracleList π O) x`. -/
theorem acceptProb_restrictCircuit {C : LayeredOracleCircuit} {x : List Bool}
    (hC : C.WellFormed x.length) {π : List (List Bool × Bool)} (hnd : (π.map Prod.fst).Nodup)
    (O : Oracle) :
    (restrictCircuit C π).acceptProb O x = C.acceptProb (restrictOracleList π O) x := by
  have hC' := (LayeredOracleCircuit.wellFormed_iff x.length C).mp hC
  set πm := π.filter fun p ↦ decide (p.1.length ≤ C.queryWidth)
  have hπm_len : ∀ p ∈ πm, p.1.length ≤ C.queryWidth := fun p hp ↦
    of_decide_eq_true (List.mem_filter.mp hp).2
  have hπm_nd : (πm.map Prod.fst).Nodup := hnd.sublist (List.filter_sublist.map Prod.fst)
  by_cases hemp : πm.isEmpty = true
  · have hnil : πm = [] := List.isEmpty_iff.mp hemp
    have hCeq : restrictCircuit C π = C := by
      simp only [restrictCircuit_eq]; exact ite_eq_left hemp
    rw [hCeq, LayeredOracleCircuit.acceptProb_eq, LayeredOracleCircuit.acceptProb_eq,
      ← runLayers_restrictOracleList_filter_eq π O C.layers _ hC'.2.2]
    change measureProb (LayeredOracleCircuit.runLayers C.width O C.layers _) _ =
      measureProb (LayeredOracleCircuit.runLayers C.width (restrictOracleList πm O) C.layers _) _
    rw [hnil]; rfl
  · have hK : 1 ≤ πm.length := by
      cases h : πm with
      | nil => simp [h] at hemp
      | cons _ _ => simp
    set totalW := C.width + C.maxParallelSlots * restrictSlotStride C.queryWidth πm.length
    have hCeq : restrictCircuit C π =
        { width := totalW
          queryWidth := C.queryWidth
          layers := C.layers.flatMap (restrictOracleLayer C.width C.queryWidth πm) } := by
      simp only [restrictCircuit_eq]; exact ite_eq_right hemp
    have hle : 0 + C.width ≤ totalW := by omega
    have hrun : ∀ (ls : List OracleLayer) (ψ : Qubits C.width),
        (∀ L ∈ ls, L.WellFormed C.width C.queryWidth) →
        (∀ slots, .query slots ∈ ls →
          C.width + slots.length * restrictSlotStride C.queryWidth πm.length ≤ totalW) →
        LayeredOracleCircuit.runLayers totalW O
            (ls.flatMap (restrictOracleLayer C.width C.queryWidth πm))
            (padBlock (blockEmb 0 hle) ψ) =
          padBlock (blockEmb 0 hle)
            (LayeredOracleCircuit.runLayers C.width (restrictOracleList πm O) ls ψ) := by
      intro ls
      induction ls with
      | nil => intro _ _ _; simp [LayeredOracleCircuit.runLayers_nil]
      | cons L rest ih =>
        intro ψ hls hcap
        rw [List.flatMap_cons, LayeredOracleCircuit.runLayers_append,
          LayeredOracleCircuit.runLayers_cons,
          eval_restrictOracleLayer_padBlock hle hK hπm_len hπm_nd
            (hls L (List.mem_cons_self ..))
            (fun slots heq ↦ hcap slots (heq ▸ List.mem_cons_self ..))]
        exact ih _ (fun L' hL' ↦ hls L' (List.mem_cons_of_mem _ hL'))
          (fun slots hs ↦ hcap slots (List.mem_cons_of_mem _ hs))
    rw [hCeq, LayeredOracleCircuit.acceptProb_eq, LayeredOracleCircuit.acceptProb_eq]
    dsimp only
    rw [ket_inputState_padBlock hle hC'.1,
      hrun C.layers _ hC'.2.2 (fun slots hs ↦ by
        have hS := mem_query_length_le_maxParallelSlots hs
        have hmul := Nat.mul_le_mul_right (restrictSlotStride C.queryWidth πm.length) hS
        omega),
      measureProb_padBlock_accepting hle hC'.2.1,
      runLayers_restrictOracleList_filter_eq π O C.layers _ hC'.2.2]

/-! ### Part 3: Slot-Summed Query Weights of `restrictCircuit` -/

private lemma splitRounds_append_gates (gs : List (List GateCode)) (rest : List OracleLayer) :
    let r := LayeredOracleCircuit.splitRounds rest
    LayeredOracleCircuit.splitRounds (gs.map OracleLayer.gates ++ rest) =
      match r.1 with
      | [] => ([], gs ++ r.2)
      | (g0, sl0) :: segs => ((gs ++ g0, sl0) :: segs, r.2) := by
  induction gs with
  | nil =>
    simp only [List.map_nil, List.nil_append]
    cases h : (LayeredOracleCircuit.splitRounds rest).1 with
    | nil => simp [Prod.ext_iff, h]
    | cons p segs => rcases p with ⟨g0, sl0⟩; simp [Prod.ext_iff, h]
  | cons g tail ih =>
    rw [List.map_cons, List.cons_append, LayeredOracleCircuit.splitRounds_cons_gates]
    dsimp only at ih ⊢
    rw [ih]
    cases h : (LayeredOracleCircuit.splitRounds rest).1 with
    | nil => simp
    | cons p segs => rcases p with ⟨g0, sl0⟩; simp

private lemma runGateLists_append_eq {W : ℕ} (g₁ g₂ : List (List GateCode)) (ψ : Qubits W) :
    LayeredOracleCircuit.runGateLists W (g₁ ++ g₂) ψ =
      LayeredOracleCircuit.runGateLists W g₂ (LayeredOracleCircuit.runGateLists W g₁ ψ) := by
  rw [LayeredOracleCircuit.runGateLists_eq, LayeredOracleCircuit.runGateLists_eq,
    LayeredOracleCircuit.runGateLists_eq, List.flatten_append, Circuit.ofCodes_append,
    Circuit.eval_append]

private lemma length_splitRounds_flatMap_restrictOracleLayer (W m : ℕ)
    (πm : List (List Bool × Bool)) (ls : List OracleLayer) :
    (LayeredOracleCircuit.splitRounds (ls.flatMap (restrictOracleLayer W m πm))).1.length =
      (LayeredOracleCircuit.splitRounds ls).1.length := by
  induction ls with
  | nil => simp [LayeredOracleCircuit.splitRounds_nil]
  | cons L rest ih =>
    cases L with
    | gates gs =>
      rw [List.flatMap_cons, restrictOracleLayer_gates, List.singleton_append,
        LayeredOracleCircuit.splitRounds_cons_gates, LayeredOracleCircuit.splitRounds_cons_gates]
      cases h1 : (LayeredOracleCircuit.splitRounds rest).1 with
      | nil =>
        have h1' : (LayeredOracleCircuit.splitRounds
            (rest.flatMap (restrictOracleLayer W m πm))).1 = [] :=
          List.eq_nil_of_length_eq_zero (by rw [ih, h1]; rfl)
        simp [h1']
      | cons seg0 segs =>
        cases h1' : (LayeredOracleCircuit.splitRounds
            (rest.flatMap (restrictOracleLayer W m πm))).1 with
        | nil => exfalso; rw [h1, h1'] at ih; simp at ih
        | cons seg0' segs' => rw [h1, h1'] at ih; simpa using ih
    | query slots =>
      set preGs := preGsOf W m πm slots
      set slots' := (List.range slots.length).map (restrictMaskedSlot W m πm.length)
      set kicks := (List.range slots.length).map (restrictKickWire W m πm.length)
      set postGs := parallelZLayers kicks ++ preGs.reverse.map List.reverse
      have hflat : (.query slots :: rest).flatMap (restrictOracleLayer W m πm) =
          preGs.map OracleLayer.gates ++
            (.query slots' :: (postGs.map OracleLayer.gates ++
              rest.flatMap (restrictOracleLayer W m πm))) := by
        rw [List.flatMap_cons]
        change (preGs.map OracleLayer.gates ++ [.query slots'] ++
            (parallelZLayers kicks).map OracleLayer.gates ++
            (preGs.reverse.map List.reverse).map OracleLayer.gates) ++ _ = _
        simp [postGs, List.map_append, List.append_assoc]
      have hpost_sr := splitRounds_append_gates postGs (rest.flatMap (restrictOracleLayer W m πm))
      rw [hflat, splitRounds_append_gates, LayeredOracleCircuit.splitRounds_cons_query,
        LayeredOracleCircuit.splitRounds_cons_query]
      dsimp only at hpost_sr ⊢
      rw [hpost_sr]
      cases h1' : (LayeredOracleCircuit.splitRounds
          (rest.flatMap (restrictOracleLayer W m πm))).1 with
      | nil => rw [h1'] at ih; simp at ih; simp [← ih]
      | cons seg0' segs' => rw [h1'] at ih; simpa using ih

private lemma splitRounds_flatMap_restrictOracleLayer (W m : ℕ) (πm : List (List Bool × Bool))
    (ls : List OracleLayer) :
    let s := LayeredOracleCircuit.splitRounds ls
    let s' := LayeredOracleCircuit.splitRounds (ls.flatMap (restrictOracleLayer W m πm))
    (∀ r (hr : r < s.1.length) (hr' : r < s'.1.length),
      s'.1[r].2 = (List.range s.1[r].2.length).map (restrictMaskedSlot W m πm.length)) ∧
    (∀ (O : Oracle) (totalW : ℕ) (hle : 0 + W ≤ totalW) (ψ : Qubits W),
      1 ≤ πm.length →
      (∀ p ∈ πm, p.1.length ≤ m) →
      (πm.map Prod.fst).Nodup →
      (∀ L ∈ ls, L.WellFormed W m) →
      (∀ slots, .query slots ∈ ls →
        W + slots.length * restrictSlotStride m πm.length ≤ totalW) →
      ∀ r (hr : r < s.1.length) (hr' : r < s'.1.length),
        let φ_r :=
          LayeredOracleCircuit.runGateLists totalW s'.1[r].1
            ((s'.1.take r).foldl
              (fun φ seg ↦ OracleLayer.slotsPhaseIsometry totalW O seg.2
                (LayeredOracleCircuit.runGateLists totalW seg.1 φ))
              (padBlock (blockEmb 0 hle) ψ))
        let ψ_r :=
          LayeredOracleCircuit.runGateLists W s.1[r].1
            ((s.1.take r).foldl
              (fun φ seg ↦ OracleLayer.slotsPhaseIsometry W (restrictOracleList πm O) seg.2
                (LayeredOracleCircuit.runGateLists W seg.1 φ))
              ψ)
        φ_r = Circuit.eval (Circuit.ofCodes totalW (preGsOf W m πm s.1[r].2).flatten)
          (padBlock (blockEmb 0 hle) ψ_r)) := by
  induction ls with
  | nil =>
    simp [LayeredOracleCircuit.splitRounds_nil]
  | cons L rest ih =>
    obtain ⟨ih_slots, ih_state⟩ := ih
    have ih_len := length_splitRounds_flatMap_restrictOracleLayer W m πm rest
    cases L with
    | gates gs =>
      have hsr : LayeredOracleCircuit.splitRounds (.gates gs :: rest) =
          match (LayeredOracleCircuit.splitRounds rest).1 with
          | [] => ([], gs :: (LayeredOracleCircuit.splitRounds rest).2)
          | (g0, sl0) :: segs =>
            ((gs :: g0, sl0) :: segs, (LayeredOracleCircuit.splitRounds rest).2) := by
        rw [LayeredOracleCircuit.splitRounds_cons_gates]; rfl
      have hsr' : LayeredOracleCircuit.splitRounds
            ((.gates gs :: rest).flatMap (restrictOracleLayer W m πm)) =
          match (LayeredOracleCircuit.splitRounds
              (rest.flatMap (restrictOracleLayer W m πm))).1 with
          | [] => ([], gs :: (LayeredOracleCircuit.splitRounds
              (rest.flatMap (restrictOracleLayer W m πm))).2)
          | (g0, sl0) :: segs =>
            ((gs :: g0, sl0) :: segs,
              (LayeredOracleCircuit.splitRounds
                (rest.flatMap (restrictOracleLayer W m πm))).2) := by
        rw [List.flatMap_cons, restrictOracleLayer_gates, List.singleton_append,
          LayeredOracleCircuit.splitRounds_cons_gates]; rfl
      dsimp only
      rw [hsr, hsr']
      cases h1 : (LayeredOracleCircuit.splitRounds rest).1 with
      | nil =>
        have h1' : (LayeredOracleCircuit.splitRounds
            (rest.flatMap (restrictOracleLayer W m πm))).1 = [] :=
          List.eq_nil_of_length_eq_zero (by rw [ih_len, h1]; rfl)
        rw [h1']; simp
      | cons seg0 segs =>
        rcases seg0 with ⟨g0, sl0⟩
        cases h1' : (LayeredOracleCircuit.splitRounds
            (rest.flatMap (restrictOracleLayer W m πm))).1 with
        | nil => exfalso; rw [h1, h1'] at ih_len; simp at ih_len
        | cons seg0' segs' =>
          rcases seg0' with ⟨g0', sl0'⟩
          refine ⟨fun r hr hr' ↦ ?_,
            fun O totalW hle ψ hK hπlen hπnd hwf hcap r hr hr' ↦ ?_⟩
          · have hih := ih_slots r (by rw [h1]; exact hr) (by rw [h1']; exact hr')
            cases r with
            | zero => simpa [h1, h1'] using hih
            | succ k => simpa [h1, h1'] using hih
          · have hgs_step :
                LayeredOracleCircuit.runGateLists totalW [gs] (padBlock (blockEmb 0 hle) ψ) =
                padBlock (blockEmb 0 hle) (LayeredOracleCircuit.runGateLists W [gs] ψ) := by
              have hev := eval_restrictOracleLayer_padBlock hle hK hπlen hπnd
                (hwf _ (List.mem_cons_self ..)) (fun _ h ↦ by simp at h) O ψ
              simpa [restrictOracleLayer_gates, LayeredOracleCircuit.runLayers_cons,
                LayeredOracleCircuit.runLayers_nil, OracleLayer.eval_gates,
                LayeredOracleCircuit.runGateLists_eq] using hev
            have hih := ih_state O totalW hle (LayeredOracleCircuit.runGateLists W [gs] ψ)
              hK hπlen hπnd (fun L' hL' ↦ hwf L' (List.mem_cons_of_mem _ hL'))
              (fun sl hsl ↦ hcap sl (List.mem_cons_of_mem _ hsl)) r
              (by rw [h1]; exact hr) (by rw [h1']; exact hr')
            cases r with
            | zero =>
              simp only [List.take_zero, List.foldl_nil, List.getElem_cons_zero] at hih ⊢
              rw [show gs :: g0' = [gs] ++ g0' from rfl, show gs :: g0 = [gs] ++ g0 from rfl,
                runGateLists_append_eq, runGateLists_append_eq, hgs_step]
              simpa [h1, h1'] using hih
            | succ k =>
              simp only [List.take_succ_cons, List.foldl_cons, List.getElem_cons_succ] at hih ⊢
              rw [show gs :: g0' = [gs] ++ g0' from rfl, show gs :: g0 = [gs] ++ g0 from rfl,
                runGateLists_append_eq, runGateLists_append_eq, hgs_step]
              simpa [h1, h1', List.take_succ_cons, List.foldl_cons] using hih
    | query slots =>
      set preGs := preGsOf W m πm slots
      set slots' := (List.range slots.length).map (restrictMaskedSlot W m πm.length)
      set kicks := (List.range slots.length).map (restrictKickWire W m πm.length)
      set postGs := parallelZLayers kicks ++ preGs.reverse.map List.reverse
      have hsr : LayeredOracleCircuit.splitRounds (.query slots :: rest) =
          (([], slots) :: (LayeredOracleCircuit.splitRounds rest).1,
            (LayeredOracleCircuit.splitRounds rest).2) := by
        rw [LayeredOracleCircuit.splitRounds_cons_query]
      have hflat : (.query slots :: rest).flatMap (restrictOracleLayer W m πm) =
          preGs.map OracleLayer.gates ++
            (.query slots' :: (postGs.map OracleLayer.gates ++
              rest.flatMap (restrictOracleLayer W m πm))) := by
        rw [List.flatMap_cons]
        change (preGs.map OracleLayer.gates ++ [.query slots'] ++
            (parallelZLayers kicks).map OracleLayer.gates ++
            (preGs.reverse.map List.reverse).map OracleLayer.gates) ++ _ = _
        simp [postGs, List.map_append, List.append_assoc]
      have hpost_sr := splitRounds_append_gates postGs (rest.flatMap (restrictOracleLayer W m πm))
      have hsr' : LayeredOracleCircuit.splitRounds
            ((.query slots :: rest).flatMap (restrictOracleLayer W m πm)) =
          ((preGs, slots') ::
            (match (LayeredOracleCircuit.splitRounds
                (rest.flatMap (restrictOracleLayer W m πm))).1 with
              | [] => []
              | (g0, sl0) :: segs => (postGs ++ g0, sl0) :: segs),
            (match (LayeredOracleCircuit.splitRounds
                (rest.flatMap (restrictOracleLayer W m πm))).1 with
              | [] => postGs ++ (LayeredOracleCircuit.splitRounds
                  (rest.flatMap (restrictOracleLayer W m πm))).2
              | _ :: _ => (LayeredOracleCircuit.splitRounds
                  (rest.flatMap (restrictOracleLayer W m πm))).2)) := by
        rw [hflat, splitRounds_append_gates, LayeredOracleCircuit.splitRounds_cons_query]
        dsimp only at hpost_sr ⊢
        rw [hpost_sr]
        cases (LayeredOracleCircuit.splitRounds
            (rest.flatMap (restrictOracleLayer W m πm))).1 with
        | nil => simp
        | cons p segs => rcases p with ⟨g0, sl0⟩; simp
      dsimp only
      rw [hsr, hsr']
      cases h1 : (LayeredOracleCircuit.splitRounds rest).1 with
      | nil =>
        have h1' : (LayeredOracleCircuit.splitRounds
            (rest.flatMap (restrictOracleLayer W m πm))).1 = [] :=
          List.eq_nil_of_length_eq_zero (by rw [ih_len, h1]; rfl)
        rw [h1']
        refine ⟨fun r hr hr' ↦ ?_, fun O totalW hle ψ hK hπlen hπnd hwf hcap r hr hr' ↦ ?_⟩
        · have hr0 : r = 0 := by simp at hr; omega
          subst hr0; rfl
        · have hr0 : r = 0 := by simp at hr; omega
          subst hr0
          simp only [List.take_zero, List.foldl_nil, List.getElem_cons_zero,
            LayeredOracleCircuit.runGateLists_eq, List.flatten_nil, Circuit.ofCodes_nil,
            Circuit.eval_nil]
          rfl
      | cons seg0 segs =>
        rcases seg0 with ⟨g0, sl0⟩
        cases h1' : (LayeredOracleCircuit.splitRounds
            (rest.flatMap (restrictOracleLayer W m πm))).1 with
        | nil => exfalso; rw [h1, h1'] at ih_len; simp at ih_len
        | cons seg0' segs' =>
          rcases seg0' with ⟨g0', sl0'⟩
          refine ⟨fun r hr hr' ↦ ?_,
            fun O totalW hle ψ hK hπlen hπnd hwf hcap r hr hr' ↦ ?_⟩
          · cases r with
            | zero => rfl
            | succ k =>
              have hih := ih_slots k (by rw [h1]; simpa using hr) (by rw [h1']; simpa using hr')
              cases k with
              | zero => simpa [h1, h1'] using hih
              | succ k' => simpa [h1, h1'] using hih
          · cases r with
            | zero =>
              simp only [List.take_zero, List.foldl_nil, List.getElem_cons_zero,
                LayeredOracleCircuit.runGateLists_eq, List.flatten_nil, Circuit.ofCodes_nil,
                Circuit.eval_nil]
              rfl
            | succ k =>
              have hsand : LayeredOracleCircuit.runGateLists totalW postGs
                  (OracleLayer.slotsPhaseIsometry totalW O slots'
                    (LayeredOracleCircuit.runGateLists totalW preGs
                      (padBlock (blockEmb 0 hle) ψ))) =
                  padBlock (blockEmb 0 hle)
                    (OracleLayer.slotsPhaseIsometry W (restrictOracleList πm O) slots ψ) := by
                have hev := eval_restrictOracleLayer_padBlock hle hK hπlen hπnd
                  (hwf _ (List.mem_cons_self ..))
                  (fun sl hsl ↦ by cases hsl; exact hcap slots (List.mem_cons_self ..)) O ψ
                rw [OracleLayer.eval_query] at hev
                rw [← hev]
                simp only [restrictOracleLayer_query, postGs]
                rw [LayeredOracleCircuit.runLayers_append, LayeredOracleCircuit.runLayers_append,
                  LayeredOracleCircuit.runLayers_append, runLayers_gates_map, runLayers_gates_map,
                  runLayers_gates_map, LayeredOracleCircuit.runLayers_cons,
                  LayeredOracleCircuit.runLayers_nil, OracleLayer.eval_query,
                  runGateLists_append_eq, LayeredOracleCircuit.runGateLists_eq,
                  LayeredOracleCircuit.runGateLists_eq, LayeredOracleCircuit.runGateLists_eq]
                rfl
              have hih := ih_state O totalW hle
                (OracleLayer.slotsPhaseIsometry W (restrictOracleList πm O) slots ψ)
                hK hπlen hπnd (fun L' hL' ↦ hwf L' (List.mem_cons_of_mem _ hL'))
                (fun sl hsl ↦ hcap sl (List.mem_cons_of_mem _ hsl)) k
                (by rw [h1]; simpa using hr) (by rw [h1']; simpa using hr')
              cases k with
              | zero =>
                simp only [List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
                  List.getElem_cons_succ, List.getElem_cons_zero] at hih ⊢
                rw [runGateLists_append_eq, hsand]
                have hnil : LayeredOracleCircuit.runGateLists W [] ψ = ψ := by
                  rw [LayeredOracleCircuit.runGateLists_eq]; simp [Circuit.eval_nil]
                rw [hnil]
                simpa [h1, h1'] using hih
              | succ k' =>
                simp only [List.take_succ_cons, List.foldl_cons, List.getElem_cons_succ] at hih ⊢
                rw [runGateLists_append_eq, hsand]
                have hnil : LayeredOracleCircuit.runGateLists W [] ψ = ψ := by
                  rw [LayeredOracleCircuit.runGateLists_eq]; simp [Circuit.eval_nil]
                rw [hnil]
                simpa [h1, h1', List.take_succ_cons, List.foldl_cons] using hih

/-- **Pointwise slot-summed query weight identity for `restrictCircuit`**: for every well-formed
circuit `C`, duplicate-free restriction `π`, oracle `O`, and coordinate `i`, the slot-summed
query weight of `restrictCircuit C π` on `O` is `0` if `i` is fixed by `π` and equals the
slot-summed query weight of `C` on
`restrictInput (restrictionOfList C.queryWidth π) (oracleFinVec C.queryWidth O)` otherwise. -/
theorem slotTotalIndexWeight_restrictCircuit {C : LayeredOracleCircuit} {x : List Bool}
    (hC : C.WellFormed x.length) {π : List (List Bool × Bool)} (hnd : (π.map Prod.fst).Nodup)
    (O : Oracle) (i : Fin (2 ^ (C.queryWidth + 1) - 1)) :
    ((restrictCircuit C π).toParallelQuantumAlg x).slotTotalIndexWeight
        (oracleFinVec (restrictCircuit C π).queryWidth O)
        (Fin.cast (by rw [queryWidth_restrictCircuit]) i) =
      if (restrictionOfList C.queryWidth π i).isSome then 0
      else (C.toParallelQuantumAlg x).slotTotalIndexWeight
        (restrictInput (restrictionOfList C.queryWidth π) (oracleFinVec C.queryWidth O)) i := by
  have hC' := (LayeredOracleCircuit.wellFormed_iff x.length C).mp hC
  have hCπ_wf : (restrictCircuit C π).WellFormed x.length := wellFormed_restrictCircuit hC π
  let m := C.queryWidth
  set πm := π.filter fun p ↦ decide (p.1.length ≤ m)
  have hπm_len : ∀ p ∈ πm, p.1.length ≤ m := fun p hp ↦ of_decide_eq_true (List.mem_filter.mp hp).2
  have hπm_nd : (πm.map Prod.fst).Nodup := hnd.sublist (List.filter_sublist.map Prod.fst)
  have hrest_eq : restrictionOfList m π = restrictionOfList m πm :=
    (restrictionOfList_filter_eq m π).symm
  by_cases hemp : πm.isEmpty = true
  · have hnil : πm = [] := List.isEmpty_iff.mp hemp
    have hcirc : restrictCircuit C π = C := by
      simp only [restrictCircuit_eq]; exact ite_eq_left hemp
    have hnone : ∀ j, restrictionOfList m π j = none := fun j ↦ by
      rw [hrest_eq, hnil]; rfl
    have hrin : restrictInput (restrictionOfList m π) (oracleFinVec m O) = oracleFinVec m O := by
      funext j; exact restrictInput_eq_of_none (hnone j)
    change ((restrictCircuit C π).toParallelQuantumAlg x).slotTotalIndexWeight
        (oracleFinVec (restrictCircuit C π).queryWidth O)
        (Fin.cast (by rw [queryWidth_restrictCircuit]) i) =
      if (restrictionOfList m π i).isSome then 0
      else (C.toParallelQuantumAlg x).slotTotalIndexWeight
        (restrictInput (restrictionOfList m π) (oracleFinVec m O)) i
    rw [hnone i, Option.isSome_none, ite_eq_right Bool.false_ne_true, hrin]
    have hcast : ∀ (A : LayeredOracleCircuit) (hA : A = C),
        (A.toParallelQuantumAlg x).slotTotalIndexWeight (oracleFinVec A.queryWidth O)
          (Fin.cast (by rw [hA]) i) =
        (C.toParallelQuantumAlg x).slotTotalIndexWeight (oracleFinVec C.queryWidth O) i := by
      intro A hA; subst hA; rfl
    exact hcast (restrictCircuit C π) hcirc
  · have hK : 1 ≤ πm.length := by
      cases h : πm with
      | nil => simp [h] at hemp
      | cons _ _ => simp
    have hcirc : restrictCircuit C π =
        { width := C.width + C.maxParallelSlots * restrictSlotStride m πm.length
          queryWidth := m
          layers := C.layers.flatMap (restrictOracleLayer C.width m πm) } := by
      simp only [restrictCircuit_eq]; exact ite_eq_right hemp
    let C' := restrictCircuit C π
    set totalW := C.width + C.maxParallelSlots * restrictSlotStride m πm.length
    have hW' : C'.width = totalW := by dsimp only [C']; rw [hcirc]
    have hm' : C'.queryWidth = m := queryWidth_restrictCircuit C π
    have hR' : C'.effectiveRounds = C.effectiveRounds := by
      rw [LayeredOracleCircuit.effectiveRounds_eq, LayeredOracleCircuit.effectiveRounds_eq,
        queryRounds_restrictCircuit]
    have hS' : C'.effectiveSlots = C.effectiveSlots := by
      rw [LayeredOracleCircuit.effectiveSlots_eq, LayeredOracleCircuit.effectiveSlots_eq,
        maxParallelSlots_restrictCircuit]
    have hle : 0 + C.width ≤ totalW := by omega
    have hsr_len := length_splitRounds_flatMap_restrictOracleLayer C.width m πm C.layers
    have hsr := splitRounds_flatMap_restrictOracleLayer C.width m πm C.layers
    rw [← oracleFinVec_restrictOracleList m π O]
    rw [ParallelQuantumAlg.slotTotalIndexWeight_eq, ParallelQuantumAlg.slotTotalIndexWeight_eq]
    rw [← Equiv.sum_comp (finCongr hR'.symm)]
    have hsum_rounds :
        (∑ r : Fin C.effectiveRounds, ∑ j : Fin C'.effectiveSlots,
            (C'.toParallelQuantumAlg x).slotRoundIndexWeight (finCongr hR'.symm r) j
              (oracleFinVec C'.queryWidth O) (Fin.cast (by rw [queryWidth_restrictCircuit]) i)) =
          if (restrictionOfList m π i).isSome then 0
          else ∑ r : Fin C.effectiveRounds, ∑ j : Fin C.effectiveSlots,
            (C.toParallelQuantumAlg x).slotRoundIndexWeight r j
              (oracleFinVec m (restrictOracleList π O)) i := by
      have hround_eq : ∀ (r : Fin C.effectiveRounds) (j : Fin C.effectiveSlots),
          (C'.toParallelQuantumAlg x).slotRoundIndexWeight
              (finCongr hR'.symm r) (finCongr hS'.symm j)
              (oracleFinVec C'.queryWidth O) (Fin.cast (by rw [queryWidth_restrictCircuit]) i) =
            if (restrictionOfList m π i).isSome then 0
            else (C.toParallelQuantumAlg x).slotRoundIndexWeight r j
              (oracleFinVec m (restrictOracleList π O)) i := by
        intro r j
        rw [C'.slotRoundIndexWeight_eq_preQueryState hCπ_wf O x,
          C.slotRoundIndexWeight_eq_preQueryState hC (restrictOracleList π O) x]
        by_cases hzero_r : (LayeredOracleCircuit.splitRounds C.layers).1.isEmpty = true
        · have hnil : (LayeredOracleCircuit.splitRounds C.layers).1 = [] :=
            List.isEmpty_iff.mp hzero_r
          have hnil' : (LayeredOracleCircuit.splitRounds C'.layers).1 = [] := by
            dsimp only [C']; rw [hcirc]
            exact List.eq_nil_of_length_eq_zero (by rw [hsr_len, hnil]; rfl)
          have hpad : C.paddedSegments = [([], [])] := by
            rw [LayeredOracleCircuit.paddedSegments_eq, ite_eq_left hzero_r]
          have hpad' : C'.paddedSegments = [([], [])] := by
            rw [LayeredOracleCircuit.paddedSegments_eq, ite_eq_left (List.isEmpty_iff.mpr hnil')]
          have hr0 : r.val = 0 := by
            have := C.length_paddedSegments; rw [hpad] at this; simp at this
            have := r.isLt; omega
          have hslots_nil :
              (C.paddedSegments[r.val]'(C.length_paddedSegments.symm ▸ r.isLt)).2 = [] := by
            simp [hpad, hr0]
          have hslots'_nil :
              (C'.paddedSegments[(finCongr hR'.symm r).val]'(C'.length_paddedSegments.symm ▸
                (finCongr hR'.symm r).isLt)).2 = [] := by
            simp [hpad', hr0]
          have h0 : ∀ (A : LayeredOracleCircuit) (slots : List OracleSlot) (z : Fin A.width → Bool)
              (jj : Fin A.effectiveSlots) (ii : Fin (2 ^ (A.queryWidth + 1) - 1)),
              slots = [] →
              (LayeredOracleCircuit.slotQueryTuple A.queryWidth A.effectiveSlots slots z jj).1 ≠
                some ii := fun A slots z jj ii hsl ↦ by
            subst hsl; rw [LayeredOracleCircuit.slotQueryTuple_apply]; simp
          simp only [h0 C' _ _ _ _ hslots'_nil, h0 C _ _ _ _ hslots_nil, ↓reduceIte,
            Finset.sum_const_zero, ite_self]
        · have hne' : (LayeredOracleCircuit.splitRounds C'.layers).1.isEmpty = false := by
            cases h : (LayeredOracleCircuit.splitRounds C'.layers).1 with
            | nil =>
              exfalso
              have h0 : (LayeredOracleCircuit.splitRounds C.layers).1.length = 0 := by
                dsimp only [C'] at h; rw [hcirc] at h; rw [h] at hsr_len; simp at hsr_len
                exact hsr_len.symm
              have hnil := List.eq_nil_of_length_eq_zero h0
              simp [hnil] at hzero_r
            | cons _ _ => rfl
          have hpad : C.paddedSegments = (LayeredOracleCircuit.splitRounds C.layers).1 := by
            rw [LayeredOracleCircuit.paddedSegments_eq, ite_eq_right hzero_r]
          have hpad' : C'.paddedSegments = (LayeredOracleCircuit.splitRounds C'.layers).1 := by
            rw [LayeredOracleCircuit.paddedSegments_eq, ite_eq_right (by simp [hne'])]
          have hpad'_eq : C'.paddedSegments =
              (LayeredOracleCircuit.splitRounds
                (C.layers.flatMap (restrictOracleLayer C.width m πm))).1 := by
            rw [hpad']; dsimp only [C']; rw [hcirc]
          have hr_lt : r.val < (LayeredOracleCircuit.splitRounds C.layers).1.length := by
            rw [← hpad, C.length_paddedSegments]; exact r.isLt
          have hr_lt' : r.val < (LayeredOracleCircuit.splitRounds
              (C.layers.flatMap (restrictOracleLayer C.width m πm))).1.length := by
            rw [hsr_len]; exact hr_lt
          set slots_r := (LayeredOracleCircuit.splitRounds C.layers).1[r.val].2
          have hslots_r_eq : (C.paddedSegments[r.val]'(C.length_paddedSegments.symm ▸ r.isLt)).2 =
              slots_r := by simp [hpad, slots_r]
          have hslots'_r_eq :
              (C'.paddedSegments[(finCongr hR'.symm r).val]'(C'.length_paddedSegments.symm ▸
                (finCongr hR'.symm r).isLt)).2 =
              (List.range slots_r.length).map (restrictMaskedSlot C.width m πm.length) := by
            have := hsr.1 r.val hr_lt hr_lt'
            simpa [hpad'_eq, slots_r] using this
          have hslots_r_wf : OracleLayer.WellFormed C.width m (.query slots_r) := by
            have hmem : (LayeredOracleCircuit.splitRounds C.layers).1[r.val] ∈
                (LayeredOracleCircuit.splitRounds C.layers).1 := List.getElem_mem hr_lt
            exact LayeredOracleCircuit.mem_splitRounds_slots_wellFormed hC'.2.2 hmem
          have hslots_r_cap :
              C.width + slots_r.length * restrictSlotStride m πm.length ≤ totalW := by
            have hmem : (LayeredOracleCircuit.splitRounds C.layers).1[r.val] ∈
                (LayeredOracleCircuit.splitRounds C.layers).1 := List.getElem_mem hr_lt
            have hleS : slots_r.length ≤ C.maxParallelSlots := by
              rw [LayeredOracleCircuit.maxParallelSlots_eq]
              exact LayeredOracleCircuit.mem_splitRounds_slots_length_le C.layers hmem
            have := Nat.mul_le_mul_right (restrictSlotStride m πm.length) hleS
            omega
          have hcl_pre := classicalRun_preGs_restrict hK hslots_r_wf hslots_r_cap
          -- Relate `C'.preQueryState` to `preGsOf slots_r` applied to padded `C.preQueryState`
          have hpre_eq : ∀ z' : Fin C'.width → Bool,
              ‖(C'.preQueryState O x (finCongr hR'.symm r).val).ofLp z'‖ ^ 2 =
                ‖(Circuit.eval (Circuit.ofCodes totalW (preGsOf C.width m πm slots_r).flatten)
                  (padBlock (blockEmb 0 hle)
                    (C.preQueryState (restrictOracleList πm O) x r.val))).ofLp
                      (z' ∘ finCongr hW'.symm)‖ ^ 2 := by
            intro z'
            have hst := hsr.2 O totalW hle (ket (inputState C.width x))
              hK hπm_len hπm_nd hC'.2.2
              (fun sl hsl ↦ by
                have := Nat.mul_le_mul_right (restrictSlotStride m πm.length)
                  (mem_query_length_le_maxParallelSlots hsl)
                omega) r.val hr_lt hr_lt'
            have hφ_eq : ∀ (A : LayeredOracleCircuit) (hA : A =
                LayeredOracleCircuit.mk totalW m
                  (C.layers.flatMap (restrictOracleLayer C.width m πm))),
                (A.preQueryState O x r.val).ofLp (z' ∘ finCongr (by rw [hA, hW'])) =
                  (LayeredOracleCircuit.runGateLists totalW
                    ((LayeredOracleCircuit.splitRounds
                      (C.layers.flatMap (restrictOracleLayer C.width m πm))).1[r.val]'hr_lt').1
                    (((LayeredOracleCircuit.splitRounds
                      (C.layers.flatMap (restrictOracleLayer C.width m πm))).1.take r.val).foldl
                      (fun φ seg ↦ OracleLayer.slotsPhaseIsometry totalW O seg.2
                        (LayeredOracleCircuit.runGateLists totalW seg.1 φ))
                      (padBlock (blockEmb 0 hle) (ket (inputState C.width x))))).ofLp
                    (z' ∘ finCongr hW'.symm) := by
              intro A hA; subst hA
              rw [LayeredOracleCircuit.preQueryState_eq]
              dsimp only
              have hpadA : (LayeredOracleCircuit.mk totalW m
                  (C.layers.flatMap (restrictOracleLayer C.width m πm))).paddedSegments =
                (LayeredOracleCircuit.splitRounds
                  (C.layers.flatMap (restrictOracleLayer C.width m πm))).1 := by
                have : LayeredOracleCircuit.mk totalW m
                    (C.layers.flatMap (restrictOracleLayer C.width m πm)) = C' := hcirc.symm
                rw [this]; exact hpad'_eq
              rw [hpadA, List.getElem?_eq_getElem hr_lt', ket_inputState_padBlock hle hC'.1]
            have hψ_eq : C.preQueryState (restrictOracleList πm O) x r.val =
                LayeredOracleCircuit.runGateLists C.width
                  ((LayeredOracleCircuit.splitRounds C.layers).1[r.val]).1
                  (((LayeredOracleCircuit.splitRounds C.layers).1.take r.val).foldl
                    (fun φ seg ↦
                      OracleLayer.slotsPhaseIsometry C.width (restrictOracleList πm O) seg.2
                        (LayeredOracleCircuit.runGateLists C.width seg.1 φ))
                    (ket (inputState C.width x))) := by
              rw [LayeredOracleCircuit.preQueryState_eq]; dsimp only
              rw [hpad, List.getElem?_eq_getElem hr_lt]
            have h1 := hφ_eq C' hcirc
            have hcomp_id : z' ∘ finCongr (rfl : C'.width = C'.width) = z' := by ext k; rfl
            rw [hcomp_id] at h1
            simp only [finCongr_apply, Fin.val_cast]
            rw [h1, hst, ← hψ_eq]
          -- Also `C.preQueryState (restrictOracleList πm O)` equals `... π O`
          have hpre_O : C.preQueryState (restrictOracleList πm O) x r.val =
              C.preQueryState (restrictOracleList π O) x r.val := by
            rw [LayeredOracleCircuit.preQueryState_eq, LayeredOracleCircuit.preQueryState_eq]
            dsimp only
            rw [hpad, List.getElem?_eq_getElem hr_lt]
            dsimp only
            congr 1
            have hfold_O : ∀ (segs : List (List (List GateCode) × List OracleSlot))
                (ψ : Qubits C.width),
                (∀ seg ∈ segs, ∀ s ∈ seg.2, s.1.length = m + 1) →
                segs.foldl (fun φ seg ↦ OracleLayer.slotsPhaseIsometry C.width
                    (restrictOracleList πm O) seg.2
                    (LayeredOracleCircuit.runGateLists C.width seg.1 φ)) ψ =
                segs.foldl (fun φ seg ↦ OracleLayer.slotsPhaseIsometry C.width
                    (restrictOracleList π O) seg.2
                    (LayeredOracleCircuit.runGateLists C.width seg.1 φ)) ψ := by
              intro segs
              induction segs with
              | nil => intro _ _; rfl
              | cons seg rest ih =>
                intro ψ hsegs
                simp only [List.foldl_cons]
                have hph : OracleLayer.slotsPhaseIsometry C.width (restrictOracleList πm O) seg.2
                    (LayeredOracleCircuit.runGateLists C.width seg.1 ψ) =
                  OracleLayer.slotsPhaseIsometry C.width (restrictOracleList π O) seg.2
                    (LayeredOracleCircuit.runGateLists C.width seg.1 ψ) := by
                  ext z
                  rw [OracleLayer.slotsPhaseIsometry_apply, OracleLayer.slotsPhaseIsometry_apply]
                  congr 1
                  rw [OracleLayer.slotsPhase_eq, OracleLayer.slotsPhase_eq]
                  congr 1
                  refine List.map_congr_left fun s hs ↦ ?_
                  rw [OracleLayer.slotPhase_eq, OracleLayer.slotPhase_eq]
                  have hlt_u : lsbValue (s.1.map (readBit z)) < 2 ^ (m + 1) := by
                    have := lsbValue_lt_two_pow (s.1.map (readBit z))
                    rwa [List.length_map, hsegs seg (List.mem_cons_self ..) s hs] at this
                  cases hdec : decodeQueryNat (lsbValue (s.1.map (readBit z))) with
                  | none => rfl
                  | some w =>
                    dsimp only
                    rw [restrictOracleList_filter_eq π O (length_of_decodeQueryNat hdec hlt_u)]
                rw [hph]
                exact ih _ fun seg' hseg' ↦ hsegs seg' (List.mem_cons_of_mem _ hseg')
            refine hfold_O _ _ fun seg hseg s hs ↦ ?_
            have hmem : seg ∈ (LayeredOracleCircuit.splitRounds C.layers).1 :=
              List.mem_of_mem_take hseg
            exact ((OracleLayer.wellFormed_query_iff _ _ _).mp
              (LayeredOracleCircuit.mem_splitRounds_slots_wellFormed hC'.2.2 hmem)).1 s hs
          -- Reindex `z' : Fin C'.width → Bool` via `z ↦ classicalRun preGs (z ∘ ...)`
          let preCodes := (preGsOf C.width m πm slots_r).flatten
          let perm : (Fin totalW → Bool) ≃ (Fin C'.width → Bool) :=
            { toFun := fun z ↦ GateCode.classicalRun preCodes z ∘ finCongr hW'
              invFun := fun z' ↦ GateCode.classicalUnrun preCodes (z' ∘ finCongr hW'.symm)
              left_inv := fun z ↦ by
                dsimp only
                have h1 : (GateCode.classicalRun preCodes z ∘ finCongr hW') ∘ finCongr hW'.symm =
                    GateCode.classicalRun preCodes z := by ext k; simp
                rw [h1, GateCode.classicalUnrun_classicalRun hcl_pre.1]
              right_inv := fun z' ↦ by
                dsimp only
                rw [GateCode.classicalRun_classicalUnrun hcl_pre.1]; ext k; simp }
          rw [← Equiv.sum_comp perm]
          -- Collapse the sum over `z : Fin totalW → Bool` to clean-ancilla strings `lift z₀`
          let lift : (Fin C.width → Bool) → (Fin totalW → Bool) := fun y k ↦
            if hk : k.val < C.width then y ⟨k.val, hk⟩ else false
          have hlift_inj : Function.Injective lift := fun y₁ y₂ heq ↦ by
            ext k; have := congrFun heq ⟨k.val, by omega⟩; simpa [lift, k.isLt] using this
          have hlift_comp : ∀ y : Fin C.width → Bool, lift y ∘ blockEmb 0 hle = y := fun y ↦ by
            ext k; simp [lift, blockEmb]
          have hlift_zero : ∀ y : Fin C.width → Bool,
              AgreeOff (blockEmb 0 hle) (lift y) (fun _ ↦ false) :=
            fun y k hk ↦ by
              dsimp only [lift]; rw [dite_eq_right]
              intro hlt; exact hk ⟨k.val, hlt⟩ (Fin.ext (by simp [blockEmb]))
          have hterm_zero : ∀ z : Fin totalW → Bool, z ∉ Finset.univ.image lift →
              (if (LayeredOracleCircuit.slotQueryTuple C'.queryWidth C'.effectiveSlots
                    (C'.paddedSegments[(finCongr hR'.symm r).val]'(C'.length_paddedSegments.symm ▸
                      (finCongr hR'.symm r).isLt)).2 (perm z) (finCongr hS'.symm j)).1 =
                  some (Fin.cast (by rw [queryWidth_restrictCircuit]) i)
                then ‖(C'.preQueryState O x (finCongr hR'.symm r).val).ofLp (perm z)‖ ^ 2
                else 0) = 0 := by
            intro z hznot
            split_ifs
            · rw [hpre_eq (perm z)]
              have hcomp' : perm z ∘ finCongr hW'.symm = GateCode.classicalRun preCodes z := by
                ext k; simp [perm]
              rw [hcomp', Circuit.eval_ofCodes_apply hcl_pre.1,
                GateCode.classicalUnrun_classicalRun hcl_pre.1, padBlock_apply, ite_eq_right]
              · simp
              · intro hz
                apply hznot
                refine Finset.mem_image.mpr
                  ⟨z ∘ blockEmb 0 hle, Finset.mem_univ _, funext fun k ↦ ?_⟩
                dsimp only [lift]
                split_ifs with hk
                · simp [blockEmb]
                · exact (hz k fun a ha ↦ by
                    have := congrArg Fin.val ha; simp [blockEmb] at this; omega).symm
            · rfl
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image lift))
            (fun z _ hz ↦ hterm_zero z hz)]
          rw [Finset.sum_image (fun y₁ _ y₂ _ h ↦ hlift_inj h)]
          -- Now compare term-by-term for each `y : Fin C.width → Bool`!
          have hterm_eq : ∀ y : Fin C.width → Bool,
              (if (LayeredOracleCircuit.slotQueryTuple C'.queryWidth C'.effectiveSlots
                    (C'.paddedSegments[(finCongr hR'.symm r).val]'(C'.length_paddedSegments.symm ▸
                      (finCongr hR'.symm r).isLt)).2 (perm (lift y)) (finCongr hS'.symm j)).1 =
                  some (Fin.cast (by rw [queryWidth_restrictCircuit]) i)
                then ‖(C'.preQueryState O x (finCongr hR'.symm r).val).ofLp (perm (lift y))‖ ^ 2
                else 0) =
              if (restrictionOfList m π i).isSome then 0
              else if (LayeredOracleCircuit.slotQueryTuple C.queryWidth C.effectiveSlots
                    (C.paddedSegments[r.val]'(C.length_paddedSegments.symm ▸ r.isLt)).2 y j).1 =
                  some i
                then ‖(C.preQueryState (restrictOracleList π O) x r.val).ofLp y‖ ^ 2 else 0 := by
            intro y
            have hnorm_eq :
                ‖(C'.preQueryState O x (finCongr hR'.symm r).val).ofLp (perm (lift y))‖ ^ 2 =
                  ‖(C.preQueryState (restrictOracleList π O) x r.val).ofLp y‖ ^ 2 := by
              rw [hpre_eq (perm (lift y))]
              have hcomp' : perm (lift y) ∘ finCongr hW'.symm =
                  GateCode.classicalRun preCodes (lift y) := by ext k; simp [perm]
              rw [hcomp', Circuit.eval_ofCodes_apply hcl_pre.1,
                GateCode.classicalUnrun_classicalRun hcl_pre.1, padBlock_apply,
                ite_eq_left (hlift_zero y), hlift_comp y, hpre_O]
            rw [hnorm_eq, hslots_r_eq, hslots'_r_eq]
            by_cases hj_lt : j.val < slots_r.length
            · have hwf' := (OracleLayer.wellFormed_query_iff C.width m slots_r).mp hslots_r_wf
              have hmem_j : slots_r.getD j.val ([], 0) ∈ slots_r := by
                rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
              have hslen_j := hwf'.1 _ hmem_j
              have hslen_j' : (slots_r[j.val]'hj_lt).1.length = m + 1 := by
                rwa [List.getD_eq_getElem _ _ hj_lt] at hslen_j
              have hsnd_j := (List.nodup_flatMap.mp hwf'.2.1).1 _ hmem_j
              have hslt_j : ∀ q ∈ (slots_r.getD j.val ([], 0)).2 :: (slots_r.getD j.val ([], 0)).1,
                  q < C.width + j.val * restrictSlotStride m πm.length := fun q hq ↦
                lt_of_lt_of_le (hwf'.2.2 _ hmem_j q hq) (by omega)
              have hmul : (j.val + 1) * restrictSlotStride m πm.length ≤
                  slots_r.length * restrictSlotStride m πm.length :=
                Nat.mul_le_mul_right _ hj_lt
              rw [Nat.add_mul, one_mul] at hmul
              have hclean_y : ∀ q, C.width ≤ q → q < totalW → readBit (lift y) q = false :=
                fun q h1 h2 ↦ by rw [readBit_of_lt _ h2]; simp [lift, show ¬q < C.width by omega]
              have hcl_j := classicalRun_slotRestrictPreLayers hK hπm_len hπm_nd hslen_j hsnd_j
                hslt_j (by omega) (x := lift y) (fun q h1 h2 ↦ hclean_y q (by omega) (by omega))
              dsimp only at hcl_j
              have hagree_j := hcl_pre.2 (lift y) j.val hj_lt
              set u := lsbValue ((slots_r.getD j.val ([], 0)).1.map (readBit (lift y)))
              set hitOpt := πm.find? fun p ↦ decide (encodeQueryNat p.1 = u)
              have hoff_le : restrictOffQsMask m πm.length + (m + 2) <
                  restrictSlotStride m πm.length := by
                simp only [restrictSlotStride_eq, restrictOffQsMask_eq]; omega
              -- Bits of `slots_r[j]` on `lift y` equal bits on `y`
              have hbits_y : (slots_r[j.val]'hj_lt).1.map (readBit y) =
                  (slots_r.getD j.val ([], 0)).1.map (readBit (lift y)) := by
                rw [List.getD_eq_getElem _ _ hj_lt]
                refine List.map_congr_left fun q hq ↦ ?_
                have hqW : q < C.width := hwf'.2.2 _ (List.getElem_mem hj_lt) q
                  (List.mem_cons_of_mem _ hq)
                rw [readBit_of_lt y hqW, readBit_of_lt (lift y) (by omega)]; simp [lift, hqW]
              -- Bits of `slots'_r[j]` on `perm (lift y)`
              set s'_j := restrictMaskedSlot C.width m πm.length j.val
              have hbits'_perm : s'_j.1.map (readBit (perm (lift y))) =
                  if hitOpt.isSome then List.replicate (m + 1) false
                  else (slots_r[j.val]'hj_lt).1.map (readBit y) := by
                have hrb_perm : ∀ q < totalW,
                    readBit (perm (lift y)) q =
                      readBit (GateCode.classicalRun preCodes (lift y)) q :=
                  fun q hq ↦ by
                    rw [readBit_of_lt _ (by rw [hW']; exact hq), readBit_of_lt _ hq]; rfl
                refine List.ext_getElem (by
                  by_cases hh : hitOpt.isSome = true
                  · simp [hh, s'_j, restrictMaskedSlot_eq]
                  · simp [hh, s'_j, restrictMaskedSlot_eq, hslen_j']) fun b hb₁ hb₂ ↦ ?_
                have hb : b < m + 1 := by simpa [s'_j, restrictMaskedSlot_eq] using hb₁
                simp only [s'_j, restrictMaskedSlot_eq, List.getElem_map, List.getElem_range]
                rw [hrb_perm _ (by omega), hagree_j _ (by omega) (by omega), hcl_j.1 b hb]
                by_cases hh : hitOpt.isSome = true
                · simp [hh]
                · have hhf : hitOpt.isSome = false := Bool.eq_false_iff.mpr hh
                  simp only [hhf, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
                    List.getElem_map]
                  rw [List.getD_eq_getElem _ _ hj_lt, List.getD_eq_getElem _ _ (by omega)]
                  have hqW : (slots_r[j.val]'hj_lt).1[b]'(by omega) < C.width :=
                    hwf'.2.2 _ (List.getElem_mem hj_lt) _
                      (List.mem_cons_of_mem _ (List.getElem_mem _))
                  rw [readBit_of_lt (lift y) (by omega), readBit_of_lt y hqW]
                  simp [lift, hqW]
              -- Evaluate both `slotQueryTuple` calls!
              have hsq_C : (LayeredOracleCircuit.slotQueryTuple C.queryWidth C.effectiveSlots
                    slots_r y j).1 = some i ↔ u = i.val + 1 := by
                rw [LayeredOracleCircuit.slotQueryTuple_apply, List.getElem?_eq_getElem hj_lt]
                dsimp only
                have hu_eq : lsbValue ((slots_r[j.val]'hj_lt).1.map (readBit y)) = u := by
                  rw [hbits_y]
                split_ifs with hu
                · simp only [Option.some.injEq, Fin.ext_iff, hu_eq]; omega
                · constructor
                  · intro h; simp at h
                  · intro heq; exfalso; apply hu; rw [hu_eq, heq]
                    have := i.isLt
                    have h2 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 two_pos; omega
              have hsq_C' : (LayeredOracleCircuit.slotQueryTuple C'.queryWidth C'.effectiveSlots
                    ((List.range slots_r.length).map (restrictMaskedSlot C.width m πm.length))
                    (perm (lift y)) (finCongr hS'.symm j)).1 =
                  some (Fin.cast (by rw [queryWidth_restrictCircuit]) i) ↔
                  (hitOpt.isSome = false ∧ u = i.val + 1) := by
                rw [LayeredOracleCircuit.slotQueryTuple_apply]
                have hj_lt' : (finCongr hS'.symm j).val <
                    ((List.range slots_r.length).map
                      (restrictMaskedSlot C.width m πm.length)).length := by
                  simpa using hj_lt
                rw [List.getElem?_eq_getElem hj_lt']
                dsimp only
                simp only [List.getElem_map, List.getElem_range]
                have hsj_eq :
                    restrictMaskedSlot C.width m πm.length (finCongr hS'.symm j).val = s'_j := rfl
                have hval_eq :
                    lsbValue ((restrictMaskedSlot C.width m πm.length
                      (finCongr hS'.symm j).val).1.map (readBit (perm (lift y)))) =
                      if hitOpt.isSome then 0 else u := by
                  rw [hsj_eq, hbits'_perm]
                  by_cases hh : hitOpt.isSome = true
                  · rw [ite_eq_left hh, ite_eq_left hh]
                    clear * -
                    induction (m + 1) with
                    | zero => rfl
                    | succ k ih => simp [List.replicate_succ, lsbValue, ih]
                  · rw [ite_eq_right hh, ite_eq_right hh, hbits_y]
                cases hh : hitOpt.isSome with
                | true =>
                  rw [ite_eq_left hh] at hval_eq
                  split_ifs with hu
                  · omega
                  · simp
                | false =>
                  rw [ite_eq_right (by simp [hh])] at hval_eq
                  simp only [true_and]
                  split_ifs with hu
                  · simp only [Option.some.injEq, Fin.ext_iff, Fin.val_cast, hval_eq]; omega
                  · constructor
                    · intro h; simp at h
                    · intro heq; exfalso; apply hu; rw [hval_eq, heq, hm']
                      have := i.isLt
                      have h2 : 1 ≤ 2 ^ (C.queryWidth + 1) :=
                        Nat.one_le_pow (C.queryWidth + 1) 2 two_pos
                      dsimp only [m]; omega
              -- Relate `hitOpt.isSome` when `u = i.val + 1` to `(restrictionOfList m π i).isSome`
              have hhit_iff : u = i.val + 1 →
                  (hitOpt.isSome = (restrictionOfList m π i).isSome) := by
                intro hui
                rw [hrest_eq]
                simp only [restrictionOfList_apply]
                simp only [Option.isSome_map]
                have hpred : (fun p : List Bool × Bool ↦ decide (encodeQueryNat p.1 = u)) =
                    (fun p : List Bool × Bool ↦ p.1 == queryWordOfFin m i) := by
                  funext p
                  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
                  constructor
                  · intro he
                    have h1 := congrArg decodeQueryNat (he.trans hui)
                    rw [decodeQueryNat_encodeQueryNat, decodeQueryNat_succ_eq_some] at h1
                    exact Option.some.inj h1
                  · intro hp; rw [hp, encodeQueryNat_queryWordOfFin, hui]
                dsimp only [hitOpt]; rw [hpred]
              by_cases hri : (restrictionOfList m π i).isSome = true
              · rw [ite_eq_left hri, ite_eq_right]
                intro h
                obtain ⟨hfalse, hui⟩ := hsq_C'.mp h
                have := hhit_iff hui; rw [hfalse, hri] at this; simp at this
              · rw [ite_eq_right hri]
                have hiff : (LayeredOracleCircuit.slotQueryTuple C'.queryWidth C'.effectiveSlots
                    ((List.range slots_r.length).map (restrictMaskedSlot C.width m πm.length))
                    (perm (lift y)) (finCongr hS'.symm j)).1 =
                  some (Fin.cast (by rw [queryWidth_restrictCircuit]) i) ↔
                  (LayeredOracleCircuit.slotQueryTuple C.queryWidth C.effectiveSlots
                    slots_r y j).1 = some i := by
                  rw [hsq_C', hsq_C]
                  exact ⟨fun h ↦ h.2, fun hui ↦ ⟨by
                    have := hhit_iff hui
                    cases hr' : (restrictionOfList m π i).isSome with
                    | true => exact absurd hr' hri
                    | false => rwa [hr'] at this, hui⟩⟩
                simp only [hiff]
            · have hnone1 : (LayeredOracleCircuit.slotQueryTuple C.queryWidth C.effectiveSlots
                  slots_r y j).1 = none := by
                rw [LayeredOracleCircuit.slotQueryTuple_apply,
                  List.getElem?_eq_none (not_lt.mp hj_lt)]
              have hnone2 : (LayeredOracleCircuit.slotQueryTuple C'.queryWidth C'.effectiveSlots
                  ((List.range slots_r.length).map (restrictMaskedSlot C.width m πm.length))
                  (perm (lift y)) (finCongr hS'.symm j)).1 = none := by
                rw [LayeredOracleCircuit.slotQueryTuple_apply,
                  List.getElem?_eq_none (by simpa using not_lt.mp hj_lt)]
              rw [hnone1, hnone2]; simp
          simp_rw [hterm_eq]
          by_cases hri : (restrictionOfList m π i).isSome = true <;> simp [hri]
      have hre : ∀ r : Fin C.effectiveRounds,
          (∑ j : Fin C'.effectiveSlots,
            (C'.toParallelQuantumAlg x).slotRoundIndexWeight (finCongr hR'.symm r) j
              (oracleFinVec C'.queryWidth O) (Fin.cast (by rw [queryWidth_restrictCircuit]) i)) =
          if (restrictionOfList m π i).isSome then 0
          else ∑ j : Fin C.effectiveSlots,
            (C.toParallelQuantumAlg x).slotRoundIndexWeight r j
              (oracleFinVec m (restrictOracleList π O)) i := fun r ↦ by
        rw [← Equiv.sum_comp (finCongr hS'.symm)]; simp_rw [hround_eq r]
        by_cases hri : (restrictionOfList m π i).isSome = true <;> simp [hri]
      simp_rw [hre]
      by_cases hri : (restrictionOfList m π i).isSome = true <;> simp [hri]
    exact hsum_rounds

/-- Construct a concrete `Oracle : List Bool → Bool` matching any finite truth table
`y : Fin (2 ^ (m + 1) - 1) → Bool` on all words of length `≤ m`. -/
def oracleOfFinVec (m : ℕ) (y : Fin (2 ^ (m + 1) - 1) → Bool) : Oracle := fun w ↦
  if hw : w.length ≤ m then
    y ⟨encodeQueryNat w - 1, by
      have := encodeQueryNat_pos w; have := encodeQueryNat_lt_of_length_le hw; omega⟩
  else false

lemma oracleFinVec_oracleOfFinVec (m : ℕ) (y : Fin (2 ^ (m + 1) - 1) → Bool) :
    oracleFinVec m (oracleOfFinVec m y) = y := by
  funext i; rw [oracleFinVec_apply]; unfold oracleOfFinVec
  rw [dite_eq_left (length_queryWordOfFin_le m i)]
  congr 1; ext; simp [encodeQueryNat_queryWordOfFin]

/-- **Expected slot-summed query weight of `restrictCircuit`**: the expected slot-summed query
weight of `restrictCircuit C π` under a uniform random oracle equals
`(C.toParallelQuantumAlg x).restrictSlotWeight (restrictionOfList C.queryWidth π) i`. -/
theorem expect_slotTotalIndexWeight_restrictCircuit {C : LayeredOracleCircuit} {x : List Bool}
    (hC : C.WellFormed x.length) {π : List (List Bool × Bool)} (hnd : (π.map Prod.fst).Nodup)
    (i : Fin (2 ^ (C.queryWidth + 1) - 1)) :
    (𝔼 y : Fin (2 ^ ((restrictCircuit C π).queryWidth + 1) - 1) → Bool,
      ((restrictCircuit C π).toParallelQuantumAlg x).slotTotalIndexWeight y
        (Fin.cast (by rw [queryWidth_restrictCircuit]) i)) =
      (C.toParallelQuantumAlg x).restrictSlotWeight (restrictionOfList C.queryWidth π) i := by
  let m := C.queryWidth
  have hm' : (restrictCircuit C π).queryWidth = m := queryWidth_restrictCircuit C π
  let e : (Fin (2 ^ (m + 1) - 1) → Bool) ≃
      (Fin (2 ^ ((restrictCircuit C π).queryWidth + 1) - 1) → Bool) :=
    Equiv.arrowCongr (finCongr (by rw [hm'])) (Equiv.refl Bool)
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, ← Equiv.sum_comp e]
  have hcard : Fintype.card (Fin (2 ^ ((restrictCircuit C π).queryWidth + 1) - 1) → Bool) =
      Fintype.card (Fin (2 ^ (m + 1) - 1) → Bool) :=
    (Fintype.card_congr e).symm
  rw [hcard, ← Finset.card_univ, ← Finset.expect_eq_sum_div_card]
  have hpt : ∀ y : Fin (2 ^ (m + 1) - 1) → Bool,
      ((restrictCircuit C π).toParallelQuantumAlg x).slotTotalIndexWeight (e y)
        (Fin.cast (by rw [queryWidth_restrictCircuit]) i) =
      if (restrictionOfList m π i).isSome then 0
      else (C.toParallelQuantumAlg x).slotTotalIndexWeight
        (restrictInput (restrictionOfList m π) y) i := fun y ↦ by
    have heq_O : e y = oracleFinVec (restrictCircuit C π).queryWidth (oracleOfFinVec m y) := by
      funext j
      rw [oracleFinVec_apply]
      dsimp only [e, Equiv.arrowCongr_apply, Equiv.refl_apply, finCongr_symm, finCongr_apply]
      have hcast_eq : queryWordOfFin (restrictCircuit C π).queryWidth j =
          queryWordOfFin m (Fin.cast (by rw [hm']) j) := by
        have h : ∀ m' (hm'' : m' = m) (jj : Fin (2 ^ (m' + 1) - 1)),
            queryWordOfFin m' jj = queryWordOfFin m (Fin.cast (by rw [hm'']) jj) := by
          intro m' hm'' jj; subst hm''; rfl
        exact h _ hm' j
      rw [hcast_eq]
      have := congrFun (oracleFinVec_oracleOfFinVec m y) (Fin.cast (by rw [hm']) j)
      rw [oracleFinVec_apply] at this
      exact this.symm
    rw [heq_O, slotTotalIndexWeight_restrictCircuit hC hnd (oracleOfFinVec m y) i,
      oracleFinVec_oracleOfFinVec]
  simp_rw [hpt]
  rw [ParallelQuantumAlg.restrictSlotWeight_eq]
  by_cases hri : (restrictionOfList m π i).isSome = true
  · dsimp only [m] at hri ⊢
    simp [hri]
  · dsimp only [m] at hri ⊢
    simp [hri]

end Papers.arxiv_2608_19158
