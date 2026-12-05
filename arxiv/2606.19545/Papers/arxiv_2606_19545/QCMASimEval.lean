/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Cifuentes, "Complexity of
   detecting large coefficients in the Pauli basis", arXiv:2606.19545,
   https://arxiv.org/abs/2606.19545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19545.QCMASimSlots
import CslibFrontier.Computability.Circuit.Quantum.Classical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Quantum-State Evolution of the `QCMA` Simulator (`Prop 4.1`)

Proves the exact product-state amplitude formula `eval_qcmaQuantumPhaseCodes_valid` after running
the circuit simulation, Pauli basis rotation, uniform coin Hadamards, and 50/50 mixer Hadamard.
-/

public section

namespace Papers.arxiv_2606_19545

open Cslib.Quantum Finset

/-! ### Shared helpers for the 3-stage quantum-state evolution -/

private abbrev simGoodCore (L : SimLayout) (X₀ y : Fin L.width → Bool) : Prop :=
  (∀ q : Fin L.width, q.val < L.workBase → y q = X₀ q) ∧
  y ⟨L.ctl1Wire, L.ctl1Wire_lt_width⟩ = false ∧
  y ⟨L.ctl2Wire, L.ctl2Wire_lt_width⟩ = false ∧
  y ⟨L.tgtActWire, L.tgtActWire_lt_width⟩ = false ∧
  (∀ q : Fin L.width, L.parWire ≤ q.val → y q = false)

private abbrev simProjOf (L : SimLayout) (y : Fin L.width → Bool) : Fin L.n → Bool :=
  fun i => y ⟨L.simWire i.val, L.simWire_lt_width i.isLt⟩

private abbrev simUhPlusOf (L : SimLayout) (C : StatePrepCircuit) (s : Fin L.n) : Bool :=
  match C.gates[s.val]? with | some (true, _, []) => false | _ => true

private abbrev simUpPlusOf (L : SimLayout) (C : StatePrepCircuit) (P : PauliString C.outQubits)
    (i : Fin L.n) : Bool :=
  let P_ext : PauliString L.n := fun j => if h : j.val < C.outQubits then P ⟨j.val, h⟩ else .I
  !decide (P_ext i = .X ∨ P_ext i = .Y)

private theorem readBit_fin_eval {W : ℕ} (u : Fin W → Bool) (q : Fin W) :
    readBit u q.val = u q := by
  simp [readBit, q.isLt]

private theorem readBit_nat_eval {W : ℕ} (u : Fin W → Bool) (w : ℕ) (hw : w < W) :
    readBit u w = u ⟨w, hw⟩ := by
  simp [readBit, hw]

private theorem simGoodCore_update {L : SimLayout} {X₀ : Fin L.width → Bool}
    (w : Fin L.width) (hw1 : L.workBase ≤ w.val)
    (hw2 : w.val ≠ L.ctl1Wire) (hw3 : w.val ≠ L.ctl2Wire)
    (hw4 : w.val ≠ L.tgtActWire) (hw5 : w.val < L.parWire)
    (z : Fin L.width → Bool) (c : Bool) :
    simGoodCore L X₀ (Function.update z w c) ↔ simGoodCore L X₀ z := by
  have hne (q : Fin L.width) (hq : q.val ≠ w.val) : q ≠ w := fun h => hq (congrArg Fin.val h)
  dsimp only [simGoodCore]
  refine and_congr (forall₂_congr fun q hq => ?_)
    (and_congr ?_ (and_congr ?_ (and_congr ?_ (forall₂_congr fun q hq => ?_))))
  · rw [Function.update_of_ne (hne q (by omega))]
  · rw [Function.update_of_ne (hne _ hw2.symm)]
  · rw [Function.update_of_ne (hne _ hw3.symm)]
  · rw [Function.update_of_ne (hne _ hw4.symm)]
  · rw [Function.update_of_ne (hne q (by omega))]

private theorem eval_hadamard_bitAmp {W : ℕ} {w : Fin W} {G : (Fin W → Bool) → ℂ} {ψ : Qubits W}
    (hG : ∀ y c, G (Function.update y w c) = G y)
    (hψ : ∀ y, ψ.ofLp y = G y * bitAmp false (y w)) (y : Fin W → Bool) :
    (Circuit.eval (Circuit.ofCodes W [(true, w.val, [])]) ψ).ofLp y =
      G y * bitAmp true (y w) := by
  rw [eval_hadamard_apply w.isLt]
  simp_rw [hψ, hG, Function.update_self]
  rw [Fintype.sum_bool]
  simp [bitAmp_false, mul_comm]

/-! ### Stage 1: circuit simulation `simCircuitCodes L` -/

private theorem eval_simCircuitCodes_valid {L : SimLayout} (hL : L.Valid)
    (X₀ : Fin L.width → Bool)
    (hwork : ∀ q : Fin L.width, L.workBase ≤ q.val → X₀ q = false)
    {C : StatePrepCircuit} {P : PauliString C.outQubits} {signBit : Bool} {M : ℕ}
    (hC : C.WellFormed) (hCn : C.totalQubits ≤ L.n) (hCg : C.gates.length ≤ L.n)
    (hMatch : SimFlagsMatch L X₀ C P signBit M)
    (z : Fin L.width → Bool) :
    (Circuit.eval (Circuit.ofCodes L.width (simCircuitCodes L)) (ket X₀)).ofLp z =
      if simGoodCore L X₀ z ∧
         (∀ i : Fin L.n, z ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩ = false) ∧
         (∀ b : Fin L.kPrec, z ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ = false) ∧
         z ⟨L.cMixWire, L.cMixWire_lt_width⟩ =
           false then
        (Circuit.run (Circuit.ofCodes L.n C.gates) (fun _ => false)).ofLp (simProjOf L z) *
          ∏ s : Fin L.n, bitAmp (simUhPlusOf L C s)
            (z ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩)
      else 0 := by
  have hL' : L.flagBase + (2 + 3 * L.n + L.kPrec + L.n * (4 * L.n + 2)) ≤ L.workBase := hL
  let goodCore := simGoodCore L X₀
  let simProj (y : Fin L.width → Bool) : Fin L.n → Bool :=
    fun i => y ⟨L.simWire i.val, L.simWire_lt_width i.isLt⟩
  let uhPlus (s : Fin L.n) : Bool :=
    match C.gates[s.val]? with | some (true, _, []) => false | _ => true
  have hread_fin := readBit_fin_eval (W := L.width)
  have hread_nat := readBit_nat_eval (W := L.width)
  have hgoodCore_upd := simGoodCore_update (L := L) (X₀ := X₀)
  have hH_bitAmp := @eval_hadamard_bitAmp L.width
  -- Stage 1: Induction over `k ≤ L.n` slots of `simCircuitCodes L`.
  have hstage1 : ∀ k ≤ L.n, ∀ y : Fin L.width → Bool,
      (Circuit.eval (Circuit.ofCodes L.width
        ((List.range k).flatMap fun s => simClassicalSlotCodes L s ++ simHadamardSlotCodes L s))
        (ket X₀)).ofLp y =
      if goodCore y ∧
         (∀ i : Fin L.n,
           y ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩ =
             false) ∧
         (∀ b : Fin L.kPrec,
           y ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ = false) ∧
         y ⟨L.cMixWire, L.cMixWire_lt_width⟩ = false then
        (Circuit.run (Circuit.ofCodes L.n (C.gates.take k)) (fun _ => false)).ofLp (simProj y) *
          ∏ s : Fin L.n, bitAmp (if s.val < k then uhPlus s else false)
            (y ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩)
      else 0 := by
    intro k hk
    induction k with
    | zero =>
      intro y
      simp only [List.range_zero, List.flatMap_nil, Circuit.ofCodes, List.filterMap_nil,
        Circuit.eval_nil, List.take_zero, Circuit.run, Nat.not_lt_zero, ↓reduceIte, ket_apply]
      by_cases hyx : y = X₀
      · subst y
        have hgc : goodCore X₀ :=
          ⟨fun _ _ => rfl, hwork _ (by dsimp only; simp only [SimLayout.ctl1Wire_eq]; omega),
            hwork _ (by dsimp only; simp only [SimLayout.ctl2Wire_eq]; omega),
            hwork _ (by dsimp only; simp only [SimLayout.tgtActWire_eq]; omega),
            fun q hq => hwork q (by simp only [SimLayout.parWire_eq] at hq; omega)⟩
        have hcond : goodCore X₀ ∧
            (∀ i : Fin L.n,
              X₀ ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩ =
                false) ∧
            (∀ b : Fin L.kPrec,
              X₀ ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ =
                false) ∧
            X₀ ⟨L.cMixWire, L.cMixWire_lt_width⟩ =
              false :=
          ⟨hgc, fun i => hwork _ (by dsimp only; simp only [SimLayout.upWire_eq]; omega),
            fun b => hwork _ (by dsimp only; simp only [SimLayout.rWire_eq]; omega),
            hwork _ (by dsimp only; simp only [SimLayout.cMixWire_eq]; omega)⟩
        rw [ite_eq_left hcond]
        have hsim0 : simProj X₀ = fun _ => false := funext fun i =>
          hwork _ (by dsimp only; simp only [SimLayout.simWire_eq]; omega)
        rw [hsim0]
        simp only [↓reduceIte, one_mul]
        symm
        refine Finset.prod_eq_one fun s _ => ?_
        rw [hwork _ (by dsimp only; simp only [SimLayout.uhWire_eq]; omega)]; rfl
      · rw [ite_eq_right hyx]
        symm
        split_ifs with hcond hsim
        · rw [one_mul]
          -- Must differ on some `uhWire s`, where `bitAmp false true = 0`.
          have hex : ∃ s : Fin L.n,
              y ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩ =
                true := by
            by_contra hall
            push Not at hall
            apply hyx; funext q
            by_cases h1 : q.val < L.workBase
            · exact hcond.1.1 q h1
            · rw [hwork q (by omega)]
              by_cases h2 : q.val < L.workBase + L.n
              · exact congrFun hsim ⟨q.val - L.workBase, by omega⟩ |> fun h => by
                  simpa [simProj, SimLayout.simWire_eq, show L.workBase + (q.val - L.workBase) =
                    q.val by omega] using h
              · by_cases h3 : q.val = L.ctl1Wire
                · have : q = ⟨L.ctl1Wire, L.ctl1Wire_lt_width⟩ := Fin.ext h3
                  rw [this]; exact hcond.1.2.1
                · by_cases h4 : q.val = L.ctl2Wire
                  · have : q = ⟨L.ctl2Wire, L.ctl2Wire_lt_width⟩ := Fin.ext h4
                    rw [this]; exact hcond.1.2.2.1
                  · by_cases h5 : q.val = L.tgtActWire
                    · have : q = ⟨L.tgtActWire, L.tgtActWire_lt_width⟩ :=
                          Fin.ext h5
                      rw [this]; exact hcond.1.2.2.2.1
                    · by_cases h6 : q.val < L.workBase + 2 * L.n + 3
                      · have hs : q.val - (L.workBase + L.n + 3) < L.n := by
                          simp only [SimLayout.ctl1Wire_eq, SimLayout.ctl2Wire_eq,
                            SimLayout.tgtActWire_eq] at h3 h4 h5
                          omega
                        have hne := hall ⟨q.val - (L.workBase + L.n + 3), hs⟩
                        have hqeq : q = ⟨L.uhWire (q.val - (L.workBase + L.n + 3)),
                            by simp only [SimLayout.uhWire_eq, SimLayout.width_eq]; omega⟩ := by
                          apply Fin.ext
                          simp only [SimLayout.uhWire_eq, SimLayout.ctl1Wire_eq,
                            SimLayout.ctl2Wire_eq, SimLayout.tgtActWire_eq] at h3 h4 h5 ⊢
                          omega
                        rw [hqeq]; exact Bool.eq_false_iff.mpr hne
                      · by_cases h7 : q.val < L.workBase + 3 * L.n + 3
                        · have hi : q.val - (L.workBase + 2 * L.n + 3) < L.n := by omega
                          have hqeq : q = ⟨L.upWire (q.val - (L.workBase + 2 * L.n + 3)),
                              by simp only [SimLayout.upWire_eq, SimLayout.width_eq]; omega⟩ := by
                            apply Fin.ext; dsimp only; simp only [SimLayout.upWire_eq]; omega
                          rw [hqeq]; exact hcond.2.1 ⟨q.val - (L.workBase + 2 * L.n + 3), hi⟩
                        · by_cases h8 : q.val < L.workBase + 3 * L.n + 3 + L.kPrec
                          · have hb : q.val - (L.workBase + 3 * L.n + 3) < L.kPrec := by omega
                            have hqeq : q = ⟨L.rWire (q.val - (L.workBase + 3 * L.n + 3)),
                                by simp only [SimLayout.rWire_eq, SimLayout.width_eq]; omega⟩ := by
                              apply Fin.ext; dsimp only; simp only [SimLayout.rWire_eq]; omega
                            rw [hqeq]; exact hcond.2.2.1 ⟨q.val - (L.workBase + 3 * L.n + 3), hb⟩
                          · by_cases h9 : q.val = L.cMixWire
                            · have : q = ⟨L.cMixWire, L.cMixWire_lt_width⟩ :=
                                  Fin.ext h9
                              rw [this]; exact hcond.2.2.2
                            · exact hcond.1.2.2.2.2 q
                                (by simp only [SimLayout.parWire_eq, SimLayout.cMixWire_eq] at h9 ⊢
                                    omega)
          obtain ⟨s₀, hs₀⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [bitAmp_false, hs₀])
        · exact zero_mul _
        · rfl
    | succ k ih =>
      intro y
      have hk_lt : k < L.n := by omega
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Circuit.ofCodes_append,
        Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_append]
      set ψk := Circuit.eval (Circuit.ofCodes L.width
        ((List.range k).flatMap fun s => simClassicalSlotCodes L s ++ simHadamardSlotCodes L s))
        (ket X₀)
      set ψk1 := Circuit.eval (Circuit.ofCodes L.width (simClassicalSlotCodes L k)) ψk
      have hcl_k := isClassical_simClassicalSlotCodes hL hk_lt
      have hψk_eq := ih (by omega)
      -- Step 1a: classical slot `k`.
      have htake : C.gates.take (k + 1) =
          C.gates.take k ++ match C.gates[k]? with | some g => [g] | none => [] := by
        cases hgk : C.gates[k]? with
        | none =>
          have hge : C.gates.length ≤ k := List.getElem?_eq_none_iff.mp hgk
          rw [List.take_of_length_le (by omega), List.take_of_length_le hge, List.append_nil]
        | some g =>
          rw [List.take_add_one, hgk, Option.toList_some]
      let φk : Qubits L.n := Circuit.run (Circuit.ofCodes L.n (C.gates.take k)) (fun _ => false)
      let φk_cl : Qubits L.n :=
        match C.gates[k]? with
        | some (false, t, cs) => Circuit.eval (Circuit.ofCodes L.n [(false, t, cs)]) φk
        | _ => φk
      have hψk1 (z : Fin L.width → Bool) :
          ψk1.ofLp z =
            if goodCore z ∧
               (∀ i : Fin L.n,
                 z ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩ =
                   false) ∧
               (∀ b : Fin L.kPrec,
                 z ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ =
                   false) ∧
               z ⟨L.cMixWire, L.cMixWire_lt_width⟩ =
                 false then
              φk_cl.ofLp (simProj z) *
                ∏ s : Fin L.n, bitAmp (if s.val < k then uhPlus s else false)
                  (z ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩)
            else 0 := by
        rw [show ψk1 =
          Circuit.eval (Circuit.ofCodes L.width (simClassicalSlotCodes L k)) ψk from rfl,
          Circuit.eval_ofCodes_apply hcl_k]
        -- Note `simClassicalSlotCodes L k` is self-inverse on any state agreeing on flags with
        -- `ctl=0`.
        have hpres_other (w : Fin L.width)
            (hw : w.val < L.workBase ∨ L.workBase + L.n + 3 ≤ w.val) (u : Fin L.width → Bool) :
            (GateCode.classicalRun (simClassicalSlotCodes L k) u) w = u w := by
          have hbit : readBit (GateCode.classicalRun (simClassicalSlotCodes L k) u) w.val =
              readBit u w.val := by
            refine GateCode.readBit_classicalRun_of_forall_ne (fun g hg => ?_) u
            simp only [simClassicalSlotCodes_eq, computeCtlCodes_eq, List.mem_append, List.mem_cons,
              List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hg
            rcases hg with ((((((((rfl | rfl) | ⟨i, hi, rfl⟩) |
              ((rfl | rfl) | ⟨i, hi, rfl⟩)) | rfl) | ⟨i, hi, rfl⟩) | rfl) |
              ((rfl | rfl) | ⟨i, hi, rfl⟩)) | ((rfl | rfl) | ⟨i, hi, rfl⟩)) <;>
              (simp only [GateCode.target_mk, SimLayout.ctl1Wire_eq, SimLayout.ctl2Wire_eq,
                SimLayout.tgtActWire_eq, SimLayout.simWire_eq]; omega)
          simpa [readBit, w.isLt] using hbit
        have hunrun_pres (w : Fin L.width)
            (hw : w.val < L.workBase ∨ L.workBase + L.n + 3 ≤ w.val) :
            (GateCode.classicalUnrun (simClassicalSlotCodes L k) z) w = z w := by
          have htmp := hpres_other w hw (GateCode.classicalUnrun (simClassicalSlotCodes L k) z)
          rw [GateCode.classicalRun_classicalUnrun hcl_k] at htmp
          exact htmp.symm
        by_cases hz : goodCore z ∧
            (∀ i : Fin L.n,
              z ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩ =
                false) ∧
            (∀ b : Fin L.kPrec,
              z ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ =
                false) ∧
            z ⟨L.cMixWire, L.cMixWire_lt_width⟩ = false
        · rw [ite_eq_left hz]
          have hself : GateCode.classicalRun (simClassicalSlotCodes L k)
              (GateCode.classicalRun (simClassicalSlotCodes L k) z) = z := by
            have hrun1 := classicalRun_simClassicalSlotCodes hL hC hCn hMatch hk_lt z hz.1.1
              (by rw [hread_nat _ _ (by
                    simp only [SimLayout.ctl1Wire_eq, SimLayout.width_eq]; omega)]
                  exact hz.1.2.1)
              (by rw [hread_nat _ _ (by
                    simp only [SimLayout.ctl2Wire_eq, SimLayout.width_eq]; omega)]
                  exact hz.1.2.2.1)
              (by rw [hread_nat _ _ (by
                    simp only [SimLayout.tgtActWire_eq, SimLayout.width_eq]; omega)]
                  exact hz.1.2.2.2.1)
            rw [hrun1]
            cases hgk : C.gates[k]? with
            | none => exact hrun1.trans (by simp [hgk])
            | some g =>
              rcases g with ⟨isH, t, cs⟩
              cases isH
              · have hgw : GateCode.WellFormed C.totalQubits (false, t, cs) :=
                  (StatePrepCircuit.wellFormed_iff C).mp hC _ (List.mem_of_getElem? hgk)
                have hwf_sh : GateCode.WellFormed L.width (false, L.simWire t,
                  cs.map L.simWire) := by
                  rcases hgw with ⟨hlen, hnd, hlt⟩
                  refine ⟨by simpa using hlen, ?_, ?_⟩
                  · have hnd' := hnd.map (f :=
                    L.simWire) (fun a b h => by simp only [SimLayout.simWire_eq] at h; omega)
                    simpa using hnd'
                  · intro q hq
                    simp only [List.mem_cons, List.mem_map] at hq
                    rcases hq with rfl | ⟨c, hc, rfl⟩
                    · have := hlt t List.mem_cons_self
                      simp only [SimLayout.simWire_eq, SimLayout.width_eq]; omega
                    · have := hlt c (List.mem_cons_of_mem _ hc)
                      simp only [SimLayout.simWire_eq, SimLayout.width_eq]; omega
                have hcl1 : GateCode.IsClassical L.width [(false, L.simWire t, cs.map L.simWire)] :=
                  fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact ⟨rfl, hwf_sh⟩
                have hst_flags : ∀ q : Fin L.width, q.val < L.workBase →
                    GateCode.classicalStep (false, L.simWire t, cs.map L.simWire) z q = X₀ q :=
                      fun q hq => by
                  have hbit := GateCode.readBit_classicalStep (false, L.simWire t,
                    cs.map L.simWire) z q.val
                  rw [hread_fin, hread_fin, GateCode.target_mk] at hbit
                  rw [hbit, decide_eq_false (by simp only [SimLayout.simWire_eq]; omega),
                    Bool.false_and, Bool.xor_false]
                  exact hz.1.1 q hq
                have hst_c (w : ℕ) (hw1 : L.workBase + L.n ≤ w) (_hw2 : w < L.width)
                    (hzw : readBit z w = false) :
                    readBit (GateCode.classicalStep (false, L.simWire t, cs.map L.simWire) z) w =
                      false := by
                  rw [GateCode.readBit_classicalStep, GateCode.target_mk]
                  have ht_lt : t < L.n := by have := hgw.2.2 t List.mem_cons_self; omega
                  rw [decide_eq_false (by simp only [SimLayout.simWire_eq]; omega),
                    Bool.false_and, Bool.xor_false]
                  exact hzw
                rw [classicalRun_simClassicalSlotCodes hL hC hCn hMatch hk_lt _ hst_flags
                  (hst_c L.ctl1Wire (by simp only [SimLayout.ctl1Wire_eq]; omega)
                    (by simp only [SimLayout.ctl1Wire_eq, SimLayout.width_eq]; omega)
                    (by rw [hread_nat _ _ (by
                          simp only [SimLayout.ctl1Wire_eq, SimLayout.width_eq]; omega)]
                        exact hz.1.2.1))
                  (hst_c L.ctl2Wire (by simp only [SimLayout.ctl2Wire_eq]; omega)
                    (by simp only [SimLayout.ctl2Wire_eq, SimLayout.width_eq]; omega)
                    (by rw [hread_nat _ _ (by
                          simp only [SimLayout.ctl2Wire_eq, SimLayout.width_eq]; omega)]
                        exact hz.1.2.2.1))
                  (hst_c L.tgtActWire (by simp only [SimLayout.tgtActWire_eq]; omega)
                    (by simp only [SimLayout.tgtActWire_eq, SimLayout.width_eq]; omega)
                    (by rw [hread_nat _ _ (by
                          simp only [SimLayout.tgtActWire_eq, SimLayout.width_eq]; omega)]
                        exact hz.1.2.2.2.1)),
                  hgk]
                have hstep_inv := GateCode.classicalUnrun_classicalRun hcl1 z
                simpa [GateCode.classicalUnrun, GateCode.classicalRun] using hstep_inv
              · exact hrun1.trans (by simp [hgk])
          have hunrun_eq : GateCode.classicalUnrun (simClassicalSlotCodes L k) z =
              GateCode.classicalRun (simClassicalSlotCodes L k) z := by
            simpa [hself] using
              GateCode.classicalUnrun_classicalRun hcl_k
                (GateCode.classicalRun (simClassicalSlotCodes L k) z)
          rw [hunrun_eq,
            classicalRun_simClassicalSlotCodes hL hC hCn hMatch hk_lt z hz.1.1
              (by rw [hread_nat _ _ (by
                    simp only [SimLayout.ctl1Wire_eq, SimLayout.width_eq]; omega)]
                  exact hz.1.2.1)
              (by rw [hread_nat _ _ (by
                    simp only [SimLayout.ctl2Wire_eq, SimLayout.width_eq]; omega)]
                  exact hz.1.2.2.1)
              (by rw [hread_nat _ _ (by
                    simp only [SimLayout.tgtActWire_eq, SimLayout.width_eq]; omega)]
                  exact hz.1.2.2.2.1)]
          cases hgk : C.gates[k]? with
          | none =>
            rw [hψk_eq z, ite_eq_left hz]; simp [φk_cl, hgk, φk]
          | some g =>
            rcases g with ⟨isH, t, cs⟩
            cases isH
            · have hgw : GateCode.WellFormed C.totalQubits (false, t, cs) :=
                (StatePrepCircuit.wellFormed_iff C).mp hC _ (List.mem_of_getElem? hgk)
              have ht_lt : t < L.n := by have := hgw.2.2 t List.mem_cons_self; omega
              have hgw_n : GateCode.WellFormed L.n (false, t, cs) := by
                rcases hgw with ⟨hlen, hnd, hlt⟩
                exact ⟨hlen, hnd, fun c hc => Nat.lt_of_lt_of_le (hlt c hc) hCn⟩
              have hcl_n : GateCode.IsClassical L.n [(false, t, cs)] :=
                fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact ⟨rfl, hgw_n⟩
              have hstep_other (q : Fin L.width) (hq : q.val < L.workBase ∨
                L.workBase + L.n ≤ q.val) :
                  GateCode.classicalStep (false, L.simWire t, cs.map L.simWire) z q = z q := by
                have hbit := GateCode.readBit_classicalStep (false, L.simWire t,
                  cs.map L.simWire) z q.val
                rw [hread_fin, hread_fin, GateCode.target_mk] at hbit
                rw [hbit, decide_eq_false (by simp only [SimLayout.simWire_eq]; omega),
                  Bool.false_and, Bool.xor_false]
              have hz' : goodCore (GateCode.classicalStep (false, L.simWire t,
                cs.map L.simWire) z) ∧
                  (∀ i : Fin L.n, (GateCode.classicalStep (false, L.simWire t, cs.map L.simWire) z)
                    ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩ =
                      false) ∧
                  (∀ b : Fin L.kPrec, (GateCode.classicalStep (false, L.simWire t,
                    cs.map L.simWire) z)
                    ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ =
                      false) ∧
                  (GateCode.classicalStep (false, L.simWire t, cs.map L.simWire) z)
                    ⟨L.cMixWire, L.cMixWire_lt_width⟩ =
                      false := by
                refine ⟨⟨fun q hq => by rw [hstep_other q (Or.inl hq)]; exact hz.1.1 q hq,
                  by rw [hstep_other _ (Or.inr (by dsimp only; rw [SimLayout.ctl1Wire_eq]))]
                     exact hz.1.2.1,
                  by rw [hstep_other _ (Or.inr (by dsimp only; rw [SimLayout.ctl2Wire_eq]; omega))]
                     exact hz.1.2.2.1,
                  by rw [hstep_other _ (Or.inr
                    (by dsimp only; rw [SimLayout.tgtActWire_eq]; omega))]
                     exact hz.1.2.2.2.1,
                  fun q hq => by
                    rw [hstep_other q (Or.inr (by simp only [SimLayout.parWire_eq] at hq; omega))]
                    exact hz.1.2.2.2.2 q hq⟩,
                  fun i => by
                    rw [hstep_other _ (Or.inr (by dsimp only; rw [SimLayout.upWire_eq]; omega))]
                    exact hz.2.1 i,
                  fun b => by
                    rw [hstep_other _ (Or.inr (by dsimp only; rw [SimLayout.rWire_eq]; omega))]
                    exact hz.2.2.1 b,
                  by rw [hstep_other _ (Or.inr (by dsimp only; rw [SimLayout.cMixWire_eq]; omega))]
                     exact hz.2.2.2⟩
              rw [hψk_eq, ite_eq_left hz']
              have hsim_eq : simProj (GateCode.classicalStep (false, L.simWire t,
                cs.map L.simWire) z) =
                  GateCode.classicalUnrun [(false, t, cs)] (simProj z) := by
                funext i
                change (GateCode.classicalStep (false, L.simWire t, cs.map L.simWire) z)
                    ⟨L.simWire i.val, L.simWire_lt_width i.isLt⟩ =
                  GateCode.classicalStep (false, t, cs) (simProj z) i
                have h1' := GateCode.readBit_classicalStep (false, L.simWire t,
                  cs.map L.simWire) z (L.simWire i.val)
                have h2' := GateCode.readBit_classicalStep (false, t, cs) (simProj z) i.val
                have hrf_n (u : Fin L.n → Bool) (j : Fin L.n) : readBit u j.val = u j := by
                  simp [readBit, j.isLt]
                rw [hread_fin _ ⟨L.simWire i.val, L.simWire_lt_width i.isLt⟩,
                  hread_fin _ ⟨L.simWire i.val, L.simWire_lt_width i.isLt⟩,
                  GateCode.target_mk, GateCode.controls_mk] at h1'
                rw [hrf_n, hrf_n, GateCode.target_mk, GateCode.controls_mk] at h2'
                rw [h1', h2']
                have hiff : (L.simWire i.val = L.simWire t ∧ L.simWire t < L.width) ↔
                  (i.val = t ∧ t < L.n) := by
                  have hsmt : L.simWire t < L.width := by
                    simp only [SimLayout.simWire_eq, SimLayout.width_eq]; omega
                  simp only [SimLayout.simWire_eq] at *; omega
                have hall : (cs.map L.simWire).all (readBit z) =
                    cs.all (readBit (simProj z)) := by
                  rw [List.all_map, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
                  refine forall_congr' fun c => imp_congr_right fun hc => ?_
                  have hcn : c < L.n := hgw_n.2.2 c (List.mem_cons_of_mem _ hc)
                  have hcw : L.simWire c < L.width := by
                    simp only [SimLayout.simWire_eq, SimLayout.width_eq]; omega
                  simp [readBit, hcn, hcw, simProj]
                simp only [simProj, hiff, hall]
              have hprod_eq :
                  (∏ s : Fin L.n, bitAmp (if s.val < k then uhPlus s else false)
                    ((GateCode.classicalStep (false, L.simWire t, cs.map L.simWire) z)
                      ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩)) =
                  ∏ s : Fin L.n, bitAmp (if s.val < k then uhPlus s else false)
                    (z ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩) :=
                Finset.prod_congr rfl fun s _ => by
                  rw [hstep_other _ (Or.inr (by dsimp only; rw [SimLayout.uhWire_eq]; omega))]
              dsimp only [φk_cl]
              rw [hgk, Circuit.eval_ofCodes_apply hcl_n, hsim_eq, hprod_eq]
            · rw [hψk_eq z, ite_eq_left hz]; simp [φk_cl, hgk, φk]
        · rw [ite_eq_right hz]
          -- If `goodCore` or `up`/`r`/`cMix` fails for `z`, then it also fails for `classicalUnrun
          -- z`.
          rw [hψk_eq]
          rw [ite_eq_right]
          intro hu
          apply hz
          have hback : GateCode.classicalRun (simClassicalSlotCodes L k)
              (GateCode.classicalUnrun (simClassicalSlotCodes L k) z) = z :=
            GateCode.classicalRun_classicalUnrun hcl_k z
          have hrun_u := classicalRun_simClassicalSlotCodes hL hC hCn hMatch hk_lt
            (GateCode.classicalUnrun (simClassicalSlotCodes L k) z) hu.1.1
            (by rw [hread_nat _ _ (by simp only [SimLayout.ctl1Wire_eq, SimLayout.width_eq]; omega)]
                exact hu.1.2.1)
            (by rw [hread_nat _ _ (by simp only [SimLayout.ctl2Wire_eq, SimLayout.width_eq]; omega)]
                exact hu.1.2.2.1)
            (by rw [hread_nat _ _ (by
                  simp only [SimLayout.tgtActWire_eq, SimLayout.width_eq]; omega)]
                exact hu.1.2.2.2.1)
          rw [hback] at hrun_u
          have hctl_eq (w : Fin L.width) (hw : L.workBase + L.n ≤ w.val) :
              z w = (GateCode.classicalUnrun (simClassicalSlotCodes L k) z) w := by
            conv_lhs => rw [hrun_u]
            cases hgk : C.gates[k]? with
            | none => rfl
            | some g =>
              rcases g with ⟨isH, t, cs⟩
              cases isH
              · have ht_lt : t < L.n := by
                  have := ((StatePrepCircuit.wellFormed_iff C).mp hC _
                    (List.mem_of_getElem? hgk)).2.2 t List.mem_cons_self
                  omega
                have hbit := GateCode.readBit_classicalStep (false, L.simWire t, cs.map L.simWire)
                  (GateCode.classicalUnrun (simClassicalSlotCodes L k) z) w.val
                rw [hread_fin, hread_fin, GateCode.target_mk] at hbit
                dsimp only
                rw [hbit, decide_eq_false (by simp only [SimLayout.simWire_eq]; omega),
                  Bool.false_and, Bool.xor_false]
              · rfl
          exact ⟨⟨fun q hq => by rw [← hunrun_pres q (Or.inl hq)]; exact hu.1.1 q hq,
            by rw [hctl_eq _ (by dsimp only; rw [SimLayout.ctl1Wire_eq])]; exact hu.1.2.1,
            by rw [hctl_eq _ (by dsimp only; rw [SimLayout.ctl2Wire_eq]; omega)]; exact hu.1.2.2.1,
            by rw [hctl_eq _ (by dsimp only; simp only [SimLayout.tgtActWire_eq]; omega)]
               exact hu.1.2.2.2.1,
            fun q hq => by
              rw [hctl_eq q (by simp only [SimLayout.parWire_eq] at hq; omega)]
              exact hu.1.2.2.2.2 q hq⟩,
            fun i => by rw [hctl_eq _ (by dsimp only; simp only [SimLayout.upWire_eq]; omega)]
                        exact hu.2.1 i,
            fun b => by rw [hctl_eq _ (by dsimp only; simp only [SimLayout.rWire_eq]; omega)]
                        exact hu.2.2.1 b,
            by rw [hctl_eq _ (by dsimp only; rw [SimLayout.cMixWire_eq]; omega)]; exact hu.2.2.2⟩
      -- Step 1b: Hadamard slot `k`.
      have hfh (i : ℕ) (hi : i < L.n) : L.hFlagWire k i < L.width := by
        have := L.slot_flag_lt_workBase hL hk_lt hi
        simp only [SimLayout.hFlagWire_eq, SimLayout.tFlagWire_eq, SimLayout.width_eq] at *; omega
      have hsh (i : ℕ) (hi : i < L.n) : L.simWire i < L.width := by
        simp only [SimLayout.simWire_eq, SimLayout.width_eq]; omega
      have hah : L.uhWire k < L.width := by
        simp only [SimLayout.uhWire_eq, SimLayout.width_eq]; omega
      have hψk1_fl : ∀ z, (∃ i, ∃ hi : i < L.n, z ⟨L.hFlagWire k i, hfh i hi⟩ ≠
          X₀ ⟨L.hFlagWire k i, hfh i hi⟩) → ψk1.ofLp z = 0 := by
        intro z ⟨i, hi, hne⟩
        rw [hψk1 z, ite_eq_right]
        intro h
        have hlt : L.hFlagWire k i < L.workBase := by
          have := L.slot_flag_lt_workBase hL hk_lt hi
          simp only [SimLayout.hFlagWire_eq, SimLayout.tFlagWire_eq] at *; omega
        exact hne (h.1.1 _ hlt)
      have hslot_m := hMatch.2.2.2.2 k hk_lt
      let target? : Option (Fin L.n) :=
        match hgk : C.gates[k]? with
        | some (true, t, []) =>
          some ⟨t, by
            have := ((StatePrepCircuit.wellFormed_iff C).mp hC _ (List.mem_of_getElem? hgk)).1
            omega⟩
        | _ => none
      have htm : ∀ i (hi : i < L.n), X₀ ⟨L.hFlagWire k i, hfh i hi⟩ =
          decide (target?.map Fin.val = some i) := by
        intro i hi
        have hbit : X₀ ⟨L.hFlagWire k i, hfh i hi⟩ = readBit X₀ (L.hFlagWire k i) := by
          simp [readBit, hfh i hi]
        rw [hbit]
        cases hgk : C.gates[k]? with
        | none =>
          rw [hgk] at hslot_m
          simp [target?, hgk, hslot_m.2.2.1 i hi]
        | some g =>
          have hgw := (StatePrepCircuit.wellFormed_iff C).mp hC g (List.mem_of_getElem? hgk)
          rcases g with ⟨isH, t, cs⟩
          cases isH
          · rw [hgk] at hslot_m
            simp [target?, hgk, hslot_m.2.2.1 i hi]
          · cases cs with
            | nil =>
              rw [hgk] at hslot_m
              rw [hslot_m.2.2.1 i hi]
              have ht_eq : target?.map Fin.val = some t := by
                dsimp only [target?]
                split
                · rename_i t' hgk'; rw [hgk] at hgk'; cases hgk'; rfl
                · rename_i hne; exact absurd hgk (hne t)
              rw [ht_eq]
              simp [eq_comm]
            | cons _ _ => exact absurd hgw.2 (List.cons_ne_nil _ _)
      -- Finish both cases (`target? = some t₀` vs `none`).
      have hdisj_fs : ∀ i < L.n, ∀ j < L.n, L.hFlagWire k i ≠ L.simWire j := fun i hi j hj => by
        have := L.slot_flag_lt_workBase hL hk_lt hi
        simp only [SimLayout.hFlagWire_eq, SimLayout.tFlagWire_eq, SimLayout.simWire_eq] at *; omega
      have hdisj_fa : ∀ i < L.n, L.hFlagWire k i ≠ L.uhWire k := fun i hi => by
        have := L.slot_flag_lt_workBase hL hk_lt hi
        simp only [SimLayout.hFlagWire_eq, SimLayout.tFlagWire_eq, SimLayout.uhWire_eq] at *; omega
      have hdisj_sa : ∀ i < L.n, L.simWire i ≠ L.uhWire k := fun i hi => by
        simp only [SimLayout.simWire_eq, SimLayout.uhWire_eq]; omega
      cases htgt_eq : target? with
      | some t₀ =>
        have htm' : ∀ i (hi : i < L.n), X₀ ⟨L.hFlagWire k i, hfh i hi⟩ =
            decide ((some t₀ : Option (Fin L.n)).map Fin.val = some i) := fun i hi => by
          rw [htm i hi, htgt_eq]
        rw [show simHadamardSlotCodes L k =
              condHadamardLoopCodes (L.hFlagWire k) L.simWire L.n (L.uhWire k) from rfl,
          eval_condHadamardLoop_apply hfh hsh hah hdisj_fs hdisj_fa hdisj_sa
            hψk1_fl (some t₀) htm']
        dsimp only
        have hgk_h : C.gates[k]? = some (true, t₀.val, []) := by
          dsimp only [target?] at htgt_eq
          split at htgt_eq
          · rename_i t hgk; simp only [Option.some.injEq] at htgt_eq
            subst htgt_eq; exact hgk
          · simp at htgt_eq
        have huh_false : uhPlus ⟨k, hk_lt⟩ = false := by simp [uhPlus, hgk_h]
        have hφ_next : Circuit.run (Circuit.ofCodes L.n (C.gates.take (k + 1))) (fun _ => false) =
            Circuit.eval (Circuit.ofCodes L.n [(true, t₀.val, [])]) φk_cl := by
          dsimp only [φk_cl, φk, Circuit.run]
          rw [htake, hgk_h, Circuit.ofCodes_append, Circuit.eval_append]
        rw [hφ_next, eval_hadamard_apply (hsh t₀.val t₀.isLt)]
        simp_rw [hψk1]
        have hcond_upd (c : Bool) :
            (goodCore (Function.update y ⟨L.simWire t₀.val, hsh t₀.val t₀.isLt⟩ c) ∧
              (∀ i : Fin L.n, Function.update y ⟨L.simWire t₀.val, hsh t₀.val t₀.isLt⟩ c
                ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩ =
                  false) ∧
              (∀ b : Fin L.kPrec, Function.update y ⟨L.simWire t₀.val, hsh t₀.val t₀.isLt⟩ c
                ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ =
                  false) ∧
              Function.update y ⟨L.simWire t₀.val, hsh t₀.val t₀.isLt⟩ c
                ⟨L.cMixWire, L.cMixWire_lt_width⟩ =
                  false) ↔
            (goodCore y ∧
              (∀ i : Fin L.n, y ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩ = false) ∧
              (∀ b : Fin L.kPrec, y ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ = false) ∧
              y ⟨L.cMixWire, L.cMixWire_lt_width⟩ =
                false) := by
          have hne (w : Fin L.width) (hw : w.val < L.workBase ∨ L.workBase + L.n ≤ w.val) :
              w ≠ ⟨L.simWire t₀.val, hsh t₀.val t₀.isLt⟩ := fun h => by
            have hv : w.val = L.simWire t₀.val := congrArg Fin.val h
            have ht₀ := t₀.isLt
            simp only [SimLayout.simWire_eq] at hv; omega
          refine and_congr
            (hgoodCore_upd ⟨L.simWire t₀.val, hsh t₀.val t₀.isLt⟩
              (by dsimp only; simp only [SimLayout.simWire_eq]; omega)
              (by dsimp only; simp only [SimLayout.simWire_eq, SimLayout.ctl1Wire_eq]; omega)
              (by dsimp only; simp only [SimLayout.simWire_eq, SimLayout.ctl2Wire_eq]; omega)
              (by dsimp only; simp only [SimLayout.simWire_eq, SimLayout.tgtActWire_eq]; omega)
              (by dsimp only; simp only [SimLayout.simWire_eq, SimLayout.parWire_eq]; omega) y c)
            (and_congr (forall_congr' fun i => by
                rw [Function.update_of_ne
                  (hne _ (Or.inr (by dsimp only; simp only [SimLayout.upWire_eq]; omega)))])
              (and_congr (forall_congr' fun b => by
                  rw [Function.update_of_ne
                    (hne _ (Or.inr (by dsimp only; simp only [SimLayout.rWire_eq]; omega)))])
                (by rw [Function.update_of_ne
                  (hne _ (Or.inr (by dsimp only; simp only [SimLayout.cMixWire_eq]; omega)))])))
        by_cases hy : goodCore y ∧
            (∀ i : Fin L.n, y ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩ = false) ∧
            (∀ b : Fin L.kPrec, y ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ = false) ∧
            y ⟨L.cMixWire, L.cMixWire_lt_width⟩ = false
        · rw [ite_eq_left hy, eval_hadamard_apply t₀.isLt, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [ite_eq_left ((hcond_upd c).mpr hy), ← mul_assoc]
          have hsp : simProj (Function.update y ⟨L.simWire t₀.val, hsh t₀.val t₀.isLt⟩ c) =
              Function.update (simProj y) t₀ c := by
            funext i; by_cases hi : i = t₀
            · subst hi; simp [simProj]
            · have hne : (⟨L.simWire i.val, hsh i.val i.isLt⟩ : Fin L.width) ≠
                  ⟨L.simWire t₀.val, hsh t₀.val t₀.isLt⟩ := fun h =>
                hi (Fin.ext (by simpa [SimLayout.simWire_eq] using congrArg Fin.val h))
              simp [simProj, Function.update_of_ne hne, Function.update_of_ne hi]
          have hprod :
              (∏ s : Fin L.n, bitAmp (if s.val < k then uhPlus s else false)
                (Function.update y ⟨L.simWire t₀.val, hsh t₀.val t₀.isLt⟩ c
                  ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩)) =
              ∏ s : Fin L.n, bitAmp (if s.val < k + 1 then uhPlus s else false)
                (y ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩) := by
            refine Finset.prod_congr rfl fun s _ => ?_
            have hne : (⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩ :
                Fin L.width) ≠ ⟨L.simWire t₀.val, hsh t₀.val t₀.isLt⟩ := fun h => by
              have hv : L.uhWire s.val = L.simWire t₀.val := congrArg Fin.val h
              have ht₀ := t₀.isLt
              simp only [SimLayout.uhWire_eq, SimLayout.simWire_eq] at hv; omega
            rw [Function.update_of_ne hne]
            by_cases hsk : s.val = k
            · have hseq : s = ⟨k, hk_lt⟩ := Fin.ext hsk
              subst hseq; simp [huh_false]
            · have hiff : s.val < k ↔ s.val < k + 1 := by omega
              simp [hiff]
          rw [hsp, hprod]
        · rw [ite_eq_right hy]
          refine Finset.sum_eq_zero fun c _ => ?_
          rw [ite_eq_right (mt (hcond_upd c).mp hy), mul_zero]
      | none =>
        have htm' : ∀ i (hi : i < L.n), X₀ ⟨L.hFlagWire k i, hfh i hi⟩ =
            decide ((none : Option (Fin L.n)).map Fin.val = some i) := fun i hi => by
          rw [htm i hi, htgt_eq]
        rw [show simHadamardSlotCodes L k =
              condHadamardLoopCodes (L.hFlagWire k) L.simWire L.n (L.uhWire k) from rfl,
          eval_condHadamardLoop_apply hfh hsh hah hdisj_fs hdisj_fa hdisj_sa
            hψk1_fl none htm']
        dsimp only
        have hnotH : ∀ t, C.gates[k]? ≠ some (true, t, []) := by
          intro t hgk
          dsimp only [target?] at htgt_eq
          split at htgt_eq
          · simp at htgt_eq
          · rename_i hne; exact hne t hgk
        have huh_true : uhPlus ⟨k, hk_lt⟩ = true := by
          dsimp only [uhPlus]
          cases hgk : C.gates[k]? with
          | none => rfl
          | some g =>
            rcases g with ⟨isH, t, cs⟩
            cases isH
            · rfl
            · cases cs with
              | nil => exact absurd hgk (hnotH t)
              | cons _ _ => rfl
        have hφ_next : Circuit.run (Circuit.ofCodes L.n (C.gates.take (k + 1))) (fun _ => false) =
            φk_cl := by
          dsimp only [φk_cl, φk, Circuit.run]
          rw [htake]
          cases hgk : C.gates[k]? with
          | none => simp
          | some g =>
            rcases g with ⟨isH, t, cs⟩
            cases isH
            · rw [Circuit.ofCodes_append, Circuit.eval_append]
            · cases cs with
              | nil => exact absurd hgk (hnotH t)
              | cons _ _ =>
                exact absurd ((StatePrepCircuit.wellFormed_iff C).mp hC _
                  (List.mem_of_getElem? hgk)).2 (List.cons_ne_nil _ _)
        rw [hφ_next]
        -- Apply `hH_bitAmp` on `uhWire k`.
        let wk : Fin L.width := ⟨L.uhWire k, hah⟩
        let G (z : Fin L.width → Bool) : ℂ :=
          if goodCore z ∧
             (∀ i : Fin L.n, z ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩ = false) ∧
             (∀ b : Fin L.kPrec, z ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ = false) ∧
             z ⟨L.cMixWire, L.cMixWire_lt_width⟩ =
               false then
            φk_cl.ofLp (simProj z) *
              ∏ s ∈ Finset.univ.erase ⟨k, hk_lt⟩, bitAmp (if s.val < k then uhPlus s else false)
                (z ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩)
          else 0
        have hG_upd (z : Fin L.width → Bool) (c : Bool) : G (Function.update z wk c) = G z := by
          have hne (w : Fin L.width) (hw : w.val ≠ L.uhWire k) : w ≠ wk :=
            fun h => hw (congrArg Fin.val h)
          dsimp only [G]
          refine if_congr (and_congr
            (hgoodCore_upd wk
              (by dsimp only [wk]; simp only [SimLayout.uhWire_eq]; omega)
              (by dsimp only [wk]; simp only [SimLayout.uhWire_eq, SimLayout.ctl1Wire_eq]; omega)
              (by dsimp only [wk]; simp only [SimLayout.uhWire_eq, SimLayout.ctl2Wire_eq]; omega)
              (by dsimp only [wk]; simp only [SimLayout.uhWire_eq, SimLayout.tgtActWire_eq]; omega)
              (by dsimp only [wk]; rw [SimLayout.uhWire_eq, SimLayout.parWire_eq]; omega) z c)
            (and_congr (forall_congr' fun i => by
                rw [Function.update_of_ne
                  (hne _ (by dsimp only; rw [SimLayout.upWire_eq, SimLayout.uhWire_eq]; omega))])
              (and_congr (forall_congr' fun b => by
                  rw [Function.update_of_ne
                    (hne _ (by dsimp only; rw [SimLayout.rWire_eq, SimLayout.uhWire_eq]; omega))])
                (by rw [Function.update_of_ne
                  (hne _ (by
                    dsimp only; rw [SimLayout.cMixWire_eq, SimLayout.uhWire_eq]; omega))]))))
            ?_ rfl
          congr 1
          · exact congrArg φk_cl.ofLp (funext fun i => by
              dsimp only [simProj]
              rw [Function.update_of_ne
                (hne _ (by dsimp only; rw [SimLayout.simWire_eq, SimLayout.uhWire_eq]; omega))])
          · refine Finset.prod_congr rfl fun s hs => ?_
            have hsk : s.val ≠ k := fun h => (Finset.mem_erase.mp hs).1 (Fin.ext h)
            rw [Function.update_of_ne (hne _ (by dsimp only; simp_rw [SimLayout.uhWire_eq]; omega))]
        have hψk1_fac (z : Fin L.width → Bool) : ψk1.ofLp z = G z * bitAmp false (z wk) := by
          rw [hψk1 z]; dsimp only [G]
          split_ifs
          · rw [← Finset.mul_prod_erase Finset.univ
              (fun s : Fin L.n => bitAmp (if s.val < k then uhPlus s else false)
                (z ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩))
              (Finset.mem_univ ⟨k, hk_lt⟩)]
            simp only [lt_self_iff_false, ↓reduceIte, wk]; ring
          · rw [zero_mul]
        rw [hH_bitAmp hG_upd hψk1_fac y]
        dsimp only [G]
        split_ifs
        · rw [← Finset.mul_prod_erase Finset.univ
            (fun s : Fin L.n => bitAmp (if s.val < k + 1 then uhPlus s else false)
              (y ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩))
            (Finset.mem_univ ⟨k, hk_lt⟩)]
          simp only [Nat.lt_succ_self, ↓reduceIte, huh_true, wk]
          have hpr :
              (∏ s ∈ Finset.univ.erase ⟨k, hk_lt⟩, bitAmp (if s.val < k then uhPlus s else false)
                (y ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩)) =
              ∏ s ∈ Finset.univ.erase ⟨k, hk_lt⟩, bitAmp (if s.val < k + 1 then uhPlus s else false)
                (y ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩) := by
            refine Finset.prod_congr rfl fun s hs => ?_
            have hsk : s.val ≠ k := fun h => (Finset.mem_erase.mp hs).1 (Fin.ext h)
            have hiff : s.val < k ↔ s.val < k + 1 := by omega
            simp [hiff]
          rw [hpr]; ring
        · rw [zero_mul]
  simpa only [simCircuitCodes_eq, List.take_of_length_le hCg, Fin.is_lt, ↓reduceIte] using
    hstage1 L.n le_rfl z

/-! ### Stage 2: Pauli basis rotation `pauliRotPhaseCodes L` -/

private theorem eval_pauliRotPhaseCodes_valid {L : SimLayout} (hL : L.Valid)
    (X₀ : Fin L.width → Bool)
    (hwork : ∀ q : Fin L.width, L.workBase ≤ q.val → X₀ q = false)
    {C : StatePrepCircuit} {P : PauliString C.outQubits} {signBit : Bool} {M : ℕ}
    (hC : C.WellFormed) (hCn : C.totalQubits ≤ L.n) (hCg : C.gates.length ≤ L.n)
    (hMatch : SimFlagsMatch L X₀ C P signBit M)
    (z : Fin L.width → Bool) :
    let P_ext : PauliString L.n := fun i => if h : i.val < C.outQubits then P ⟨i.val, h⟩ else .I
    let Φ : Qubits L.n :=
      Circuit.eval (Circuit.ofPhaseCodes L.n (pauliRotLocalCodes P_ext))
        (Circuit.run (Circuit.ofCodes L.n C.gates) (fun _ => false))
    (Circuit.eval (Circuit.ofPhaseCodes L.width (pauliRotPhaseCodes L))
      (Circuit.eval (Circuit.ofCodes L.width (simCircuitCodes L)) (ket X₀))).ofLp z =
      if simGoodCore L X₀ z ∧
         (∀ b : Fin L.kPrec, z ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ = false) ∧
         z ⟨L.cMixWire, L.cMixWire_lt_width⟩ =
           false then
        Φ.ofLp (simProjOf L z) *
          (∏ s : Fin L.n, bitAmp (simUhPlusOf L C s)
            (z ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩)) *
          (∏ i : Fin L.n, bitAmp (simUpPlusOf L C P i)
            (z ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩))
      else 0 := by
  intro P_ext Φ
  have hL' : L.flagBase + (2 + 3 * L.n + L.kPrec + L.n * (4 * L.n + 2)) ≤ L.workBase := hL
  let goodCore := simGoodCore L X₀
  let simProj (y : Fin L.width → Bool) : Fin L.n → Bool :=
    fun i => y ⟨L.simWire i.val, L.simWire_lt_width i.isLt⟩
  let uhPlus (s : Fin L.n) : Bool :=
    match C.gates[s.val]? with | some (true, _, []) => false | _ => true
  let upPlus (i : Fin L.n) : Bool := !decide (P_ext i = .X ∨ P_ext i = .Y)
  have hread_fin := readBit_fin_eval (W := L.width)
  have hgoodCore_upd := simGoodCore_update (L := L) (X₀ := X₀)
  have hH_bitAmp := @eval_hadamard_bitAmp L.width
  set ψSim := Circuit.eval (Circuit.ofCodes L.width (simCircuitCodes L)) (ket X₀)
  have hψSim : ∀ u : Fin L.width → Bool,
      ψSim.ofLp u =
        if goodCore u ∧
           (∀ i : Fin L.n, u ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩ = false) ∧
           (∀ b : Fin L.kPrec, u ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ = false) ∧
           u ⟨L.cMixWire, L.cMixWire_lt_width⟩ =
             false then
          (Circuit.run (Circuit.ofCodes L.n C.gates) (fun _ => false)).ofLp (simProj u) *
            ∏ s : Fin L.n, bitAmp (uhPlus s)
              (u ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩)
        else 0 :=
    eval_simCircuitCodes_valid hL X₀ hwork hC hCn hCg hMatch
  have hstage2 : ∀ k ≤ L.n, ∀ y : Fin L.width → Bool,
      (Circuit.eval (Circuit.ofPhaseCodes L.width
        ((List.range k).flatMap fun i =>
          [(true, (true, L.simWire i, [L.pSdagWire i]))] ++
            (condHadamardOneCodes (L.pHWire i) (L.simWire i) (L.upWire i)).map fun g => (false, g)))
        ψSim).ofLp y =
      if goodCore y ∧
         (∀ b : Fin L.kPrec, y ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ = false) ∧
         y ⟨L.cMixWire, L.cMixWire_lt_width⟩ = false then
        (Circuit.eval (Circuit.ofPhaseCodes L.n
          ((List.range k).flatMap fun i =>
            if h : i < L.n then
              (if P_ext ⟨i, h⟩ = .Y then [(true, (true, i, []))] else []) ++
              (if P_ext ⟨i, h⟩ = .X ∨ P_ext ⟨i, h⟩ = .Y then [(false, (true, i, []))] else [])
            else [])) (Circuit.run (Circuit.ofCodes L.n C.gates)
              (fun _ => false))).ofLp (simProj y) *
          (∏ s : Fin L.n, bitAmp (uhPlus s)
            (y ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩)) *
          (∏ i : Fin L.n, bitAmp (if i.val < k then upPlus i else false)
            (y ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩))
      else 0 := by
    intro k hk
    induction k with
    | zero =>
      intro y
      simp only [List.range_zero, List.flatMap_nil, Circuit.ofPhaseCodes, List.filterMap_nil,
        Circuit.eval_nil, Nat.not_lt_zero, ↓reduceIte, hψSim y]
      by_cases hy : goodCore y ∧
          (∀ b : Fin L.kPrec, y ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ = false) ∧
          y ⟨L.cMixWire, L.cMixWire_lt_width⟩ = false
      · by_cases hup : ∀ i : Fin L.n,
            y ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩ = false
        · have hall : goodCore y ∧ (∀ i : Fin L.n,
              y ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩ =
                false) ∧
              (∀ b : Fin L.kPrec, y ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ = false) ∧
              y ⟨L.cMixWire, L.cMixWire_lt_width⟩ =
                false :=
            ⟨hy.1, hup, hy.2.1, hy.2.2⟩
          rw [ite_eq_left hall, ite_eq_left hy]
          have hpr1 : (∏ i : Fin L.n, bitAmp false
              (y ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩)) =
                1 :=
            Finset.prod_eq_one fun i _ => by rw [hup i]; rfl
          rw [hpr1, mul_one]
        · push Not at hup
          obtain ⟨i₀, hi₀⟩ := hup
          have hnot : ¬(goodCore y ∧ (∀ i : Fin L.n,
              y ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩ =
                false) ∧
              (∀ b : Fin L.kPrec, y ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ = false) ∧
              y ⟨L.cMixWire, L.cMixWire_lt_width⟩ =
                false) :=
            fun h => hi₀ (h.2.1 i₀)
          rw [ite_eq_right hnot, ite_eq_left hy]
          have hpr0 : (∏ i : Fin L.n, bitAmp false
              (y ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩)) =
                0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [bitAmp_false,
              Bool.eq_true_of_not_eq_false hi₀])
          rw [hpr0, mul_zero]
      · have hnot : ¬(goodCore y ∧ (∀ i : Fin L.n,
            y ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩ =
              false) ∧
            (∀ b : Fin L.kPrec, y ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ = false) ∧
            y ⟨L.cMixWire, L.cMixWire_lt_width⟩ =
              false) :=
          fun h => hy ⟨h.1, h.2.2.1, h.2.2.2⟩
        rw [ite_eq_right hnot, ite_eq_right hy]
    | succ k ih =>
      intro y
      have hk_lt : k < L.n := by omega
      have hof_app (a b : List PhaseGateCode) :
          Circuit.ofPhaseCodes L.width (a ++ b) =
            Circuit.ofPhaseCodes L.width a ++ Circuit.ofPhaseCodes L.width b := by
        simp [Circuit.ofPhaseCodes, List.filterMap_append]
      conv_lhs => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        hof_app, hof_app, Circuit.eval_append, Circuit.eval_append, Circuit.ofPhaseCodes_map]
      have hloc_split :
          Circuit.ofPhaseCodes L.n
            ((List.range (k + 1)).flatMap fun i =>
              if h : i < L.n then
                (if P_ext ⟨i, h⟩ = .Y then [(true, (true, i, []))] else []) ++
                (if P_ext ⟨i, h⟩ = .X ∨ P_ext ⟨i, h⟩ = .Y then [(false, (true, i, []))] else [])
              else []) =
          (Circuit.ofPhaseCodes L.n
            ((List.range k).flatMap fun i =>
              if h : i < L.n then
                (if P_ext ⟨i, h⟩ = .Y then [(true, (true, i, []))] else []) ++
                (if P_ext ⟨i, h⟩ = .X ∨ P_ext ⟨i, h⟩ = .Y then [(false, (true, i, []))] else [])
              else []) ++
            Circuit.ofPhaseCodes L.n (if P_ext ⟨k, hk_lt⟩ =
              .Y then [(true, (true, k, []))] else [])) ++
          Circuit.ofPhaseCodes L.n (if P_ext ⟨k, hk_lt⟩ = .X ∨
            P_ext ⟨k, hk_lt⟩ = .Y then [(false, (true, k, []))] else []) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, dite_eq_left hk_lt]
        simp only [Circuit.ofPhaseCodes, List.filterMap_append, List.append_assoc]
      rw [hloc_split, Circuit.eval_append, Circuit.eval_append]
      set φk := Circuit.eval (Circuit.ofPhaseCodes L.n
        ((List.range k).flatMap fun i =>
          if h : i < L.n then
            (if P_ext ⟨i, h⟩ = .Y then [(true, (true, i, []))] else []) ++
            (if P_ext ⟨i, h⟩ = .X ∨ P_ext ⟨i, h⟩ = .Y then [(false, (true, i, []))] else [])
          else [])) (Circuit.run (Circuit.ofCodes L.n C.gates) (fun _ => false))
      set φk1 := Circuit.eval (Circuit.ofPhaseCodes L.n
        (if P_ext ⟨k, hk_lt⟩ = .Y then [(true, (true, k, []))] else [])) φk
      set ψk := Circuit.eval (Circuit.ofPhaseCodes L.width
        ((List.range k).flatMap fun i =>
          [(true, (true, L.simWire i, [L.pSdagWire i]))] ++
            (condHadamardOneCodes (L.pHWire i) (L.simWire i) (L.upWire i)).map fun g => (false, g)))
        ψSim
      set ψk1 := Circuit.eval (Circuit.ofPhaseCodes L.width [(true, (true, L.simWire k,
        [L.pSdagWire k]))]) ψk
      have hPM := hMatch.2.2.1 k hk_lt
      have hsd_eq : X₀ ⟨L.pSdagWire k,
        by simp only [SimLayout.pSdagWire_eq, SimLayout.width_eq]; omega⟩ =
          decide (P_ext ⟨k, hk_lt⟩ = .Y) := by
        have h1 : X₀ ⟨L.pSdagWire k,
          by simp only [SimLayout.pSdagWire_eq, SimLayout.width_eq]; omega⟩ =
            readBit X₀ (L.pSdagWire k) := (hread_fin X₀ _).symm
        rw [h1, hPM.1]; dsimp only [P_ext]; split_ifs <;> simp
      have hph_eq : X₀ ⟨L.pHWire k, by simp only [SimLayout.pHWire_eq, SimLayout.width_eq]; omega⟩ =
          decide (P_ext ⟨k, hk_lt⟩ = .X ∨ P_ext ⟨k, hk_lt⟩ = .Y) := by
        have h1 : X₀ ⟨L.pHWire k, by simp only [SimLayout.pHWire_eq, SimLayout.width_eq]; omega⟩ =
            readBit X₀ (L.pHWire k) := (hread_fin X₀ _).symm
        rw [h1, hPM.2.1]; dsimp only [P_ext]; split_ifs <;> simp
      -- Step 2a: controlled `S†` on `simWire k`.
      have hψk1 (z : Fin L.width → Bool) :
          ψk1.ofLp z =
            if goodCore z ∧
               (∀ b : Fin L.kPrec, z ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ = false) ∧
               z ⟨L.cMixWire, L.cMixWire_lt_width⟩ =
                 false then
              φk1.ofLp (simProj z) *
                (∏ s : Fin L.n, bitAmp (uhPlus s)
                  (z ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩)) *
                (∏ i : Fin L.n, bitAmp (if i.val < k then upPlus i else false)
                  (z ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩))
            else 0 := by
        rw [show ψk1 =
          Circuit.eval (Circuit.ofPhaseCodes L.width [(true, (true, L.simWire k,
            [L.pSdagWire k]))]) ψk from rfl,
          eval_ctrlPhaseInv_apply
            (by simp only [SimLayout.simWire_eq, SimLayout.width_eq]; omega)
            (by simp only [SimLayout.pSdagWire_eq, SimLayout.width_eq]; omega)
            (by simp only [SimLayout.pSdagWire_eq, SimLayout.simWire_eq]; omega),
          ih (by omega) z]
        by_cases hz : goodCore z ∧
            (∀ b : Fin L.kPrec, z ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ = false) ∧
            z ⟨L.cMixWire, L.cMixWire_lt_width⟩ = false
        · rw [ite_eq_left hz, ite_eq_left hz]
          have hzs : z ⟨L.pSdagWire k,
            by simp only [SimLayout.pSdagWire_eq, SimLayout.width_eq]; omega⟩ =
              decide (P_ext ⟨k, hk_lt⟩ = .Y) := by
            rw [hz.1.1 _ (by dsimp only; simp only [SimLayout.pSdagWire_eq]; omega), hsd_eq]
          rw [hzs]
          by_cases hY : P_ext ⟨k, hk_lt⟩ = .Y
          · simp only [hY, decide_true, true_and]
            have hSdag_loc : φk1.ofLp (simProj z) =
                (if simProj z ⟨k, hk_lt⟩ = true then -Complex.I else 1) * φk.ofLp (simProj z) := by
              dsimp only [φk1]
              rw [ite_eq_left hY]
              let e1 : Fin 1 ↪ Fin L.n := ⟨![⟨k, hk_lt⟩], fun a b _ => Subsingleton.elim a b⟩
              have hto : PhaseGateCode.toPlacedGate? L.n (true, (true, k, [])) =
                  some (PlacedGate.ctrlPhase true e1) := by
                simp [PhaseGateCode.toPlacedGate?, hk_lt, e1]
              conv_lhs => rw [← sum_smul_ket φk, map_sum]
              simp only [Circuit.ofPhaseCodes, List.filterMap_cons, hto, List.filterMap_nil,
                Circuit.eval_cons, Circuit.eval_nil, map_smul, PlacedGate.eval_ctrlPhase_ket,
                WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
                ket_apply]
              rw [Finset.sum_eq_single (simProj z)]
              · have he0 : e1 0 = ⟨k, hk_lt⟩ := rfl
                simp only [ite_true, mul_one, Fin.forall_fin_one, he0, Bool.cond_true]
                ring
              · intro x _ hx; simp [Ne.symm hx]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hSdag_loc]; dsimp only [simProj]; ring
          · simp only [hY, decide_false, Bool.false_eq_true, false_and, ↓reduceIte, one_mul]
            dsimp only [φk1]; rw [ite_eq_right hY]; simp [Circuit.ofPhaseCodes]
        · rw [ite_eq_right hz, ite_eq_right hz, mul_zero]
      -- Step 2b: conditional Hadamard on `(pHWire k, simWire k, upWire k)`.
      have hψk1_ph : ∀ z, z ⟨L.pHWire k,
        by simp only [SimLayout.pHWire_eq, SimLayout.width_eq]; omega⟩ ≠
          decide (P_ext ⟨k, hk_lt⟩ = .X ∨ P_ext ⟨k, hk_lt⟩ = .Y) → ψk1.ofLp z = 0 := by
        intro z hne
        rw [hψk1 z, ite_eq_right]
        intro hz
        exact hne (by rw [hz.1.1 _ (by dsimp only; simp only [SimLayout.pHWire_eq]; omega), hph_eq])
      rw [eval_condHadamardOne_apply
        (by simp only [SimLayout.pHWire_eq, SimLayout.width_eq]; omega)
        (by simp only [SimLayout.simWire_eq, SimLayout.width_eq]; omega)
        (by simp only [SimLayout.upWire_eq, SimLayout.width_eq]; omega)
        (by simp only [SimLayout.pHWire_eq, SimLayout.simWire_eq]; omega)
        (by simp only [SimLayout.pHWire_eq, SimLayout.upWire_eq]; omega)
        (by simp only [SimLayout.simWire_eq, SimLayout.upWire_eq]; omega)
        hψk1_ph y]
      by_cases hXY : P_ext ⟨k, hk_lt⟩ = .X ∨ P_ext ⟨k, hk_lt⟩ = .Y
      · simp only [hXY, decide_true, ↓reduceIte]
        have hup_false : upPlus ⟨k, hk_lt⟩ = false := by
          dsimp only [upPlus]; rw [decide_eq_true hXY]; rfl
        rw [show [(false, (true, k, []))] = [(true, k, [])].map (fun g => (false, g)) from rfl,
          Circuit.ofPhaseCodes_map, eval_hadamard_apply
            (by simp only [SimLayout.simWire_eq, SimLayout.width_eq]; omega)]
        simp_rw [hψk1]
        have hne_s (w : Fin L.width) (hw : w.val ≠ L.simWire k) :
            w ≠ ⟨L.simWire k, by simp only [SimLayout.simWire_eq, SimLayout.width_eq]; omega⟩ :=
          fun h => hw (congrArg Fin.val h)
        have hcond_upd (c : Bool) :
            (goodCore (Function.update y ⟨L.simWire k,
              by simp only [SimLayout.simWire_eq, SimLayout.width_eq]; omega⟩ c) ∧
              (∀ b : Fin L.kPrec, Function.update y ⟨L.simWire k,
                by simp only [SimLayout.simWire_eq, SimLayout.width_eq]; omega⟩ c
                ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ =
                  false) ∧
              Function.update y ⟨L.simWire k,
                by simp only [SimLayout.simWire_eq, SimLayout.width_eq]; omega⟩ c
                ⟨L.cMixWire, L.cMixWire_lt_width⟩ =
                  false) ↔
            (goodCore y ∧
              (∀ b : Fin L.kPrec, y ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ = false) ∧
              y ⟨L.cMixWire, L.cMixWire_lt_width⟩ =
                false) := by
          refine and_congr
            (hgoodCore_upd ⟨L.simWire k,
              by simp only [SimLayout.simWire_eq, SimLayout.width_eq]; omega⟩
              (by dsimp only; simp only [SimLayout.simWire_eq]; omega)
              (by dsimp only; simp only [SimLayout.simWire_eq, SimLayout.ctl1Wire_eq]; omega)
              (by dsimp only; simp only [SimLayout.simWire_eq, SimLayout.ctl2Wire_eq]; omega)
              (by dsimp only; simp only [SimLayout.simWire_eq, SimLayout.tgtActWire_eq]; omega)
              (by dsimp only; simp only [SimLayout.simWire_eq, SimLayout.parWire_eq]; omega) y c)
            (and_congr (forall_congr' fun b => by
                rw [Function.update_of_ne
                  (hne_s _ (by dsimp only; rw [SimLayout.rWire_eq, SimLayout.simWire_eq]; omega))])
              (by rw [Function.update_of_ne
                (hne_s _ (by
                  dsimp only; rw [SimLayout.cMixWire_eq, SimLayout.simWire_eq]; omega))]))
        by_cases hy : goodCore y ∧
            (∀ b : Fin L.kPrec, y ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ = false) ∧
            y ⟨L.cMixWire, L.cMixWire_lt_width⟩ = false
        · rw [ite_eq_left hy, eval_hadamard_apply hk_lt, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [ite_eq_left ((hcond_upd c).mpr hy)]
          have hsp : simProj (Function.update y ⟨L.simWire k,
            by simp only [SimLayout.simWire_eq, SimLayout.width_eq]; omega⟩ c) =
              Function.update (simProj y) ⟨k, hk_lt⟩ c := by
            funext i; by_cases hi : i = ⟨k, hk_lt⟩
            · subst hi; simp [simProj]
            · rw [Function.update_of_ne hi]
              dsimp only [simProj]
              rw [Function.update_of_ne (hne_s _ (by
                dsimp only
                have : i.val ≠ k := fun h => hi (Fin.ext h)
                simp only [SimLayout.simWire_eq]; omega))]
          have hp1 : (∏ s : Fin L.n, bitAmp (uhPlus s)
              (Function.update y ⟨L.simWire k,
                by simp only [SimLayout.simWire_eq, SimLayout.width_eq]; omega⟩ c
                ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩)) =
              ∏ s : Fin L.n, bitAmp (uhPlus s)
                (y ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩) :=
            Finset.prod_congr rfl fun s _ => by
              rw [Function.update_of_ne
                (hne_s _ (by dsimp only; rw [SimLayout.uhWire_eq, SimLayout.simWire_eq]; omega))]
          have hp2 : (∏ i : Fin L.n, bitAmp (if i.val < k then upPlus i else false)
              (Function.update y ⟨L.simWire k,
                by simp only [SimLayout.simWire_eq, SimLayout.width_eq]; omega⟩ c
                ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩)) =
              ∏ i : Fin L.n, bitAmp (if i.val < k + 1 then upPlus i else false)
                (y ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩) :=
            Finset.prod_congr rfl fun i _ => by
              rw [Function.update_of_ne
                (hne_s _ (by dsimp only; rw [SimLayout.upWire_eq, SimLayout.simWire_eq]; omega))]
              by_cases hik : i.val = k
              · have hieq : i = ⟨k, hk_lt⟩ := Fin.ext hik; subst hieq; simp [hup_false]
              · have hiff : i.val < k ↔ i.val < k + 1 := by omega
                simp [hiff]
          rw [hsp, hp1, hp2]; dsimp only [simProj]; ring
        · rw [ite_eq_right hy]
          refine Finset.sum_eq_zero fun c _ => ?_
          rw [ite_eq_right (mt (hcond_upd c).mp hy), mul_zero]
      · simp only [hXY, decide_false, Bool.false_eq_true, ↓reduceIte, Circuit.ofPhaseCodes,
          List.filterMap_nil, Circuit.eval_nil]
        have hup_true : upPlus ⟨k, hk_lt⟩ = true := by
          dsimp only [upPlus]; rw [decide_eq_false hXY]; rfl
        let wk : Fin L.width :=
          ⟨L.upWire k, by simp only [SimLayout.upWire_eq, SimLayout.width_eq]; omega⟩
        let G (z : Fin L.width → Bool) : ℂ :=
          if goodCore z ∧
             (∀ b : Fin L.kPrec, z ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ = false) ∧
             z ⟨L.cMixWire, L.cMixWire_lt_width⟩ =
               false then
            φk1.ofLp (simProj z) *
              (∏ s : Fin L.n, bitAmp (uhPlus s)
                (z ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩)) *
              (∏ i ∈ Finset.univ.erase ⟨k, hk_lt⟩, bitAmp (if i.val < k then upPlus i else false)
                (z ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩))
          else 0
        have hG_upd (z : Fin L.width → Bool) (c : Bool) : G (Function.update z wk c) = G z := by
          have hne (w : Fin L.width) (hw : w.val ≠ L.upWire k) : w ≠ wk :=
            fun h => hw (congrArg Fin.val h)
          dsimp only [G]
          refine if_congr (and_congr
            (hgoodCore_upd wk
              (by dsimp only [wk]; simp only [SimLayout.upWire_eq]; omega)
              (by dsimp only [wk]; simp only [SimLayout.upWire_eq, SimLayout.ctl1Wire_eq]; omega)
              (by dsimp only [wk]; simp only [SimLayout.upWire_eq, SimLayout.ctl2Wire_eq]; omega)
              (by dsimp only [wk]; simp only [SimLayout.upWire_eq, SimLayout.tgtActWire_eq]; omega)
              (by dsimp only [wk]; rw [SimLayout.upWire_eq, SimLayout.parWire_eq]; omega) z c)
            (and_congr (forall_congr' fun b => by
                rw [Function.update_of_ne
                  (hne _ (by dsimp only; rw [SimLayout.rWire_eq, SimLayout.upWire_eq]; omega))])
              (by rw [Function.update_of_ne
                (hne _ (by dsimp only; rw [SimLayout.cMixWire_eq, SimLayout.upWire_eq]; omega))])))
            ?_ rfl
          congr 1
          · congr 1
            · exact congrArg φk1.ofLp (funext fun i => by
                dsimp only [simProj]
                rw [Function.update_of_ne
                  (hne _ (by dsimp only; rw [SimLayout.simWire_eq, SimLayout.upWire_eq]; omega))])
            · refine Finset.prod_congr rfl fun s _ => ?_
              rw [Function.update_of_ne
                (hne _ (by dsimp only; rw [SimLayout.uhWire_eq, SimLayout.upWire_eq]; omega))]
          · refine Finset.prod_congr rfl fun i hi => ?_
            have hik : i.val ≠ k := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            rw [Function.update_of_ne (hne _ (by dsimp only; simp_rw [SimLayout.upWire_eq]; omega))]
        have hψk1_fac (z : Fin L.width → Bool) : ψk1.ofLp z = G z * bitAmp false (z wk) := by
          rw [hψk1 z]; dsimp only [G]
          split_ifs
          · rw [← Finset.mul_prod_erase Finset.univ
              (fun i : Fin L.n => bitAmp (if i.val < k then upPlus i else false)
                (z ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩))
              (Finset.mem_univ ⟨k, hk_lt⟩)]
            simp only [lt_self_iff_false, ↓reduceIte, wk]; ring
          · rw [zero_mul]
        rw [hH_bitAmp hG_upd hψk1_fac y]
        dsimp only [G]
        split_ifs
        · rw [← Finset.mul_prod_erase Finset.univ
            (fun i : Fin L.n => bitAmp (if i.val < k + 1 then upPlus i else false)
              (y ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩))
            (Finset.mem_univ ⟨k, hk_lt⟩)]
          simp only [Nat.lt_succ_self, ↓reduceIte, hup_true, wk]
          have hpr :
              (∏ i ∈ Finset.univ.erase ⟨k, hk_lt⟩, bitAmp (if i.val < k then upPlus i else false)
                (y ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩)) =
              ∏ i ∈ Finset.univ.erase ⟨k, hk_lt⟩, bitAmp (if i.val < k + 1 then upPlus i else false)
                (y ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩) := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hik : i.val ≠ k := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            have hiff : i.val < k ↔ i.val < k + 1 := by omega
            simp [hiff]
          rw [hpr]; ring
        · rw [zero_mul]
  simpa only [pauliRotPhaseCodes_eq, Φ, pauliRotLocalCodes_eq, Fin.is_lt, ↓reduceIte] using
    hstage2 L.n le_rfl z

/-! ### Stage 3: uniform coin Hadamards and 50/50 mixer (`qcmaQuantumPhaseCodes`) -/

/-- Exact product-state formula after `qcmaQuantumPhaseCodes L` under valid flags. -/
theorem eval_qcmaQuantumPhaseCodes_valid {L : SimLayout} (hL : L.Valid)
    (X₀ : Fin L.width → Bool)
    (hwork : ∀ q : Fin L.width, L.workBase ≤ q.val → X₀ q = false)
    {C : StatePrepCircuit} {P : PauliString C.outQubits} {signBit : Bool} {M : ℕ}
    (hC : C.WellFormed) (hCn : C.totalQubits ≤ L.n) (hCg : C.gates.length ≤ L.n)
    (hMatch : SimFlagsMatch L X₀ C P signBit M) :
    let P_ext : PauliString L.n := fun i => if h : i.val < C.outQubits then P ⟨i.val, h⟩ else .I
    let Φ : Qubits L.n :=
      Circuit.eval (Circuit.ofPhaseCodes L.n (pauliRotLocalCodes P_ext))
        (Circuit.run (Circuit.ofCodes L.n C.gates) (fun _ => false))
    let uhPlus (s : Fin L.n) : Bool :=
      match C.gates[s.val]? with | some (true, _, []) => false | _ => true
    let upPlus (i : Fin L.n) : Bool := !decide (P_ext i = .X ∨ P_ext i = .Y)
    ∀ y : Fin L.width → Bool,
      (Circuit.eval (Circuit.ofPhaseCodes L.width (qcmaQuantumPhaseCodes L)) (ket X₀)).ofLp y =
        if (∀ q : Fin L.width, q.val < L.workBase → y q = X₀ q) ∧
           y ⟨L.ctl1Wire, L.ctl1Wire_lt_width⟩ = false ∧
           y ⟨L.ctl2Wire, L.ctl2Wire_lt_width⟩ = false ∧
           y ⟨L.tgtActWire, L.tgtActWire_lt_width⟩ =
             false ∧
           (∀ q : Fin L.width, L.parWire ≤ q.val → y q = false) then
          Φ.ofLp (fun i : Fin L.n =>
            y ⟨L.simWire i.val, L.simWire_lt_width i.isLt⟩) *
            (∏ s : Fin L.n, bitAmp (uhPlus s)
              (y ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩)) *
            (∏ i : Fin L.n, bitAmp (upPlus i)
              (y ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩)) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ L.kPrec) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        else 0 := by
  intro P_ext Φ uhPlus upPlus
  let goodCore := simGoodCore L X₀
  let simProj (y : Fin L.width → Bool) : Fin L.n → Bool :=
    fun i => y ⟨L.simWire i.val, L.simWire_lt_width i.isLt⟩
  have hgoodCore_upd := simGoodCore_update (L := L) (X₀ := X₀)
  have hH_bitAmp := @eval_hadamard_bitAmp L.width
  set ψSim := Circuit.eval (Circuit.ofCodes L.width (simCircuitCodes L)) (ket X₀)
  set ψRot := Circuit.eval (Circuit.ofPhaseCodes L.width (pauliRotPhaseCodes L)) ψSim
  have hψRot : ∀ z : Fin L.width → Bool,
      ψRot.ofLp z =
        if goodCore z ∧
           (∀ b : Fin L.kPrec, z ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ = false) ∧
           z ⟨L.cMixWire, L.cMixWire_lt_width⟩ =
             false then
          Φ.ofLp (simProj z) *
            (∏ s : Fin L.n, bitAmp (uhPlus s)
              (z ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩)) *
            (∏ i : Fin L.n, bitAmp (upPlus i)
              (z ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩))
        else 0 :=
    eval_pauliRotPhaseCodes_valid hL X₀ hwork hC hCn hCg hMatch
  have hstage3 : ∀ k ≤ L.kPrec, ∀ y : Fin L.width → Bool,
      (Circuit.eval (Circuit.ofCodes L.width
        ((List.range k).map fun b => (true, L.rWire b, []))) ψRot).ofLp y =
      if goodCore y ∧
         (∀ b : Fin L.kPrec, k ≤ b.val →
           y ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ = false) ∧
         y ⟨L.cMixWire, L.cMixWire_lt_width⟩ = false then
        Φ.ofLp (simProj y) *
          (∏ s : Fin L.n, bitAmp (uhPlus s)
            (y ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩)) *
          (∏ i : Fin L.n, bitAmp (upPlus i)
            (y ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩)) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k)
      else 0 := by
    intro k hk
    induction k with
    | zero =>
      intro y
      simp only [List.range_zero, List.map_nil, Circuit.ofCodes, List.filterMap_nil,
        Circuit.eval_nil, pow_zero, mul_one, Nat.zero_le, forall_const, hψRot y]
    | succ k ih =>
      intro y
      have hk_lt : k < L.kPrec := by omega
      rw [List.range_succ, List.map_append, List.map_singleton, Circuit.ofCodes_append,
        Circuit.eval_append]
      let wk : Fin L.width :=
        ⟨L.rWire k, by simp only [SimLayout.rWire_eq, SimLayout.width_eq]; omega⟩
      let G (z : Fin L.width → Bool) : ℂ :=
        if goodCore z ∧
           (∀ b : Fin L.kPrec, k + 1 ≤ b.val →
             z ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ =
               false) ∧
           z ⟨L.cMixWire, L.cMixWire_lt_width⟩ =
             false then
          Φ.ofLp (simProj z) *
            (∏ s : Fin L.n, bitAmp (uhPlus s)
              (z ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩)) *
            (∏ i : Fin L.n, bitAmp (upPlus i)
              (z ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩)) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k)
        else 0
      have hG_upd (z : Fin L.width → Bool) (c : Bool) : G (Function.update z wk c) = G z := by
        have hne (w : Fin L.width) (hw : w.val ≠ L.rWire k) : w ≠ wk :=
          fun h => hw (congrArg Fin.val h)
        dsimp only [G]
        refine if_congr (and_congr
          (hgoodCore_upd wk
            (by dsimp only [wk]; simp only [SimLayout.rWire_eq]; omega)
            (by dsimp only [wk]; simp only [SimLayout.rWire_eq, SimLayout.ctl1Wire_eq]; omega)
            (by dsimp only [wk]; simp only [SimLayout.rWire_eq, SimLayout.ctl2Wire_eq]; omega)
            (by dsimp only [wk]; simp only [SimLayout.rWire_eq, SimLayout.tgtActWire_eq]; omega)
            (by dsimp only [wk]; simp only [SimLayout.rWire_eq, SimLayout.parWire_eq]; omega) z c)
          (and_congr (forall₂_congr fun b hb => by
              rw [Function.update_of_ne
                (hne _ (by dsimp only; simp only [SimLayout.rWire_eq]; omega))])
            (by rw [Function.update_of_ne
              (hne _ (by dsimp only; rw [SimLayout.cMixWire_eq, SimLayout.rWire_eq]; omega))])))
          ?_ rfl
        congr 1; congr 1
        · congr 1
          · exact congrArg Φ.ofLp (funext fun i => by
              dsimp only [simProj]
              rw [Function.update_of_ne
                (hne _ (by dsimp only; rw [SimLayout.simWire_eq, SimLayout.rWire_eq]; omega))])
          · refine Finset.prod_congr rfl fun s _ => ?_
            rw [Function.update_of_ne
              (hne _ (by dsimp only; simp only [SimLayout.uhWire_eq, SimLayout.rWire_eq]; omega))]
        · refine Finset.prod_congr rfl fun i _ => ?_
          rw [Function.update_of_ne
            (hne _ (by dsimp only; simp only [SimLayout.upWire_eq, SimLayout.rWire_eq]; omega))]
      have hfac (z : Fin L.width → Bool) :
          (Circuit.eval (Circuit.ofCodes L.width ((List.range k).map fun b => (true, L.rWire b,
            []))) ψRot).ofLp z =
            G z * bitAmp false (z wk) := by
        rw [ih (by omega) z]; dsimp only [G]
        by_cases hzk : z wk = false
        · have hiff : (∀ b : Fin L.kPrec, k ≤ b.val →
              z ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ =
                false) ↔
            (∀ b : Fin L.kPrec, k + 1 ≤ b.val →
              z ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ =
                false) := by
            constructor
            · intro h b hb; exact h b (by omega)
            · intro h b hb
              by_cases hbk : b.val = k
              · have : b = ⟨k, hk_lt⟩ := Fin.ext hbk; subst this; exact hzk
              · exact h b (by omega)
          simp [hiff, hzk, bitAmp_false]
        · have hnot : ¬(goodCore z ∧ (∀ b : Fin L.kPrec, k ≤ b.val →
              z ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ =
                false) ∧
              z ⟨L.cMixWire, L.cMixWire_lt_width⟩ =
                false) :=
            fun h => hzk (h.2.1 ⟨k, hk_lt⟩ le_rfl)
          rw [ite_eq_right hnot, show bitAmp false (z wk) =
            0 by simp [bitAmp_false, Bool.eq_true_of_not_eq_false hzk], mul_zero]
      rw [hH_bitAmp hG_upd hfac y]
      dsimp only [G]
      split_ifs
      · simp only [bitAmp_true, pow_succ]; ring
      · rw [zero_mul]
  -- Final Hadamard on `cMixWire`.
  intro y
  have hof_app (a b : List PhaseGateCode) :
      Circuit.ofPhaseCodes L.width (a ++ b) =
        Circuit.ofPhaseCodes L.width a ++ Circuit.ofPhaseCodes L.width b := by
    simp [Circuit.ofPhaseCodes, List.filterMap_append]
  have hq_split : Circuit.ofPhaseCodes L.width (qcmaQuantumPhaseCodes L) =
      ((Circuit.ofCodes L.width (simCircuitCodes L) ++
        Circuit.ofPhaseCodes L.width (pauliRotPhaseCodes L)) ++
        Circuit.ofCodes L.width ((List.range L.kPrec).map fun b => (true, L.rWire b, []))) ++
        Circuit.ofCodes L.width [(true, L.cMixWire, [])] := by
    simp only [qcmaQuantumPhaseCodes_eq, coinHadamardCodes_eq, List.map_append, hof_app,
      Circuit.ofPhaseCodes_map, List.append_assoc]
  rw [hq_split, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append]
  let wcm : Fin L.width :=
    ⟨L.cMixWire, L.cMixWire_lt_width⟩
  let Gf (z : Fin L.width → Bool) : ℂ :=
    if goodCore z then
      Φ.ofLp (simProj z) *
        (∏ s : Fin L.n, bitAmp (uhPlus s)
          (z ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩)) *
        (∏ i : Fin L.n, bitAmp (upPlus i)
          (z ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩)) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ L.kPrec)
    else 0
  have hGf_upd (z : Fin L.width → Bool) (c : Bool) : Gf (Function.update z wcm c) = Gf z := by
    have hne (w : Fin L.width) (hw : w.val ≠ L.cMixWire) : w ≠ wcm :=
      fun h => hw (congrArg Fin.val h)
    dsimp only [Gf]
    have hcond := hgoodCore_upd wcm
      (by dsimp only [wcm]; simp only [SimLayout.cMixWire_eq]; omega)
      (by dsimp only [wcm]; simp only [SimLayout.cMixWire_eq, SimLayout.ctl1Wire_eq]; omega)
      (by dsimp only [wcm]; simp only [SimLayout.cMixWire_eq, SimLayout.ctl2Wire_eq]; omega)
      (by dsimp only [wcm]; simp only [SimLayout.cMixWire_eq, SimLayout.tgtActWire_eq]; omega)
      (by dsimp only [wcm]; simp only [SimLayout.cMixWire_eq, SimLayout.parWire_eq]; omega) z c
    refine if_congr hcond ?_ rfl
    congr 1; congr 1
    · congr 1
      · exact congrArg Φ.ofLp (funext fun i => by
          dsimp only [simProj]
          rw [Function.update_of_ne
            (hne _ (by dsimp only; rw [SimLayout.simWire_eq, SimLayout.cMixWire_eq]; omega))])
      · refine Finset.prod_congr rfl fun s _ => ?_
        rw [Function.update_of_ne
          (hne _ (by dsimp only; simp only [SimLayout.uhWire_eq, SimLayout.cMixWire_eq]; omega))]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [Function.update_of_ne
        (hne _ (by dsimp only; simp only [SimLayout.upWire_eq, SimLayout.cMixWire_eq]; omega))]
  have hfacf (z : Fin L.width → Bool) :
      (Circuit.eval (Circuit.ofCodes L.width ((List.range L.kPrec).map fun b => (true, L.rWire b,
        []))) ψRot).ofLp z =
        Gf z * bitAmp false (z wcm) := by
    rw [hstage3 L.kPrec le_rfl z]; dsimp only [Gf]
    have hvac : ∀ b : Fin L.kPrec, L.kPrec ≤ b.val →
        z ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩ = false :=
      fun b hb => absurd hb (not_le_of_gt b.isLt)
    by_cases hcm : z wcm = false
    · simp [hcm, wcm, bitAmp_false]
    · simp [hcm, wcm, bitAmp_false]
  rw [hH_bitAmp hGf_upd hfacf y]
  dsimp only [Gf, goodCore, simGoodCore, simProj]
  split_ifs
  · simp only [bitAmp_true]
  · rw [zero_mul]

end Papers.arxiv_2606_19545
