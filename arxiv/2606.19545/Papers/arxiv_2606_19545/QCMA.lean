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

public import Papers.arxiv_2606_19545.QCMAPreproc
import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
import CslibFrontier.Computability.Circuit.Quantum.Reversible
import CslibFrontier.Computability.Circuit.Quantum.Verifier
import CslibFrontier.Computability.Complexity.Classes.BQP.Amplification
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 4.1: `LPC` with Inverse-Polynomial Threshold Lies in `PromiseQCMA`

This module completes the proof of Proposition 4.1 (`prop:qcma`, `main.tex:371-399`): for every
polynomial `q : Polynomial ℕ`, the promise problem `LPCBounded q` lies in
`PromiseQCMA (fun _ => 2 / 3) (fun _ => 1 / 3) encLPCInstance`.

1. Compiles the classical polynomial-time preprocessor `qcmaFlagBits` (`QCMAPreproc`) into uniform
   De Morgan circuits via `CircuitValue.exists_uniformCircuits` and `Reversible.codes`.
2. Copies the computed flags into `L.flagBase` and appends the universal single-copy phase-circuit
   simulator `qcmaSimPhaseCodes L` (`QCMASim`/`QCMASimProb`), giving a single-copy uniform family
   with inverse-polynomial completeness/soundness gap `1 / (20 (q(n) + 1))`.
3. Translates phase gates to real gates (`UniformPhaseCircuitFamily.realify`), amplifies via
   `UniformCircuitFamily.amplify` with `2 r(m)` independent parallel copies
   (`r(m) = 200 (q(m/3) + 1)^2`), and packages the result as a `UniformVerifierFamily` achieving
   completeness `2/3` and soundness `1/3`.

## Main results

* `Papers.arxiv_2606_19545.lpcBounded_mem_PromiseQCMA`: Proposition 4.1 (`main.tex:375-397`).
-/

public section

namespace Papers.arxiv_2606_19545

open Cslib Cslib.Quantum Cslib.Quantum.GateCode Cslib.Complexity Cslib.Circuits
open Cslib.Circuits.Boolean Turing.MultiTapeTM Finset

/-! ### Uniform Boolean circuit compilation of the classical preprocessor -/

private def qcmaNumFlags (q : Polynomial ℕ) (m : ℕ) : ℕ :=
  numSimFlags (m / 3) (qcmaKPrec q (m / 3))

private theorem computableInPolyTime_qcmaNumFlags (q : Polynomial ℕ) :
    ComputableInPolyTime (qcmaNumFlags q) encUnary encUnary := by
  have heq : qcmaNumFlags q = fun m =>
      2 + 3 * (m / 3) + qcmaKPrec q (m / 3) + (m / 3) * (4 * (m / 3) + 2) := by
    funext m; simp only [qcmaNumFlags, numSimFlags_eq, slotFlagStride_eq]
  rw [heq]
  have hd : ComputableInPolyTime (fun m : ℕ => m / 3) encUnary encUnary :=
    ComputableInPolyTime.unary_div_const 3
  have hk : ComputableInPolyTime (fun m : ℕ => qcmaKPrec q (m / 3)) encUnary encUnary :=
    (computableInPolyTime_qcmaKPrec q).comp hd
  have h3d : ComputableInPolyTime (fun m : ℕ => 3 * (m / 3)) encUnary encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hd)
  have h4d : ComputableInPolyTime (fun m : ℕ => 4 * (m / 3)) encUnary encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 4).prod hd)
  have h4d2 : ComputableInPolyTime (fun m : ℕ => 4 * (m / 3) + 2) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp (h4d.prod (ComputableInPolyTime.const 2))
  have hmul : ComputableInPolyTime (fun m : ℕ => (m / 3) * (4 * (m / 3) + 2)) encUnary encUnary :=
    ComputableInPolyTime.unary_mul.comp (hd.prod h4d2)
  have h23 : ComputableInPolyTime (fun m : ℕ => 2 + 3 * (m / 3)) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.const 2).prod h3d)
  have h23k : ComputableInPolyTime (fun m : ℕ => 2 + 3 * (m / 3) + qcmaKPrec q (m / 3))
      encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp (h23.prod hk)
  exact ComputableInPolyTime.unary_add.comp (h23k.prod hmul)

private def qcmaSelBits (width index : ℕ) : List Bool :=
  List.replicate index true ++ List.replicate (width - index) false

private theorem length_qcmaSelBits {width index : ℕ} (h : index ≤ width) :
    (qcmaSelBits width index).length = width := by
  simp only [qcmaSelBits, List.length_append, List.length_replicate]; omega

private theorem count_qcmaSelBits (width index : ℕ) :
    (qcmaSelBits width index).count true = index := by
  have hz : (List.replicate (width - index) false).count true = 0 := by grind
  simp [qcmaSelBits, hz]

private def qcmaSelPrefix (q : Polynomial ℕ) (m j : ℕ) : List Bool :=
  Turing.MultiTapeTM.frame (qcmaSelBits (qcmaNumFlags q m) j)

private theorem length_qcmaSelPrefix (q : Polynomial ℕ) (m : ℕ) {j : ℕ}
    (hj : j ≤ qcmaNumFlags q m) :
    (qcmaSelPrefix q m j).length = 2 * qcmaNumFlags q m + 1 := by
  simp only [qcmaSelPrefix, length_frame, length_qcmaSelBits hj]

private theorem exists_qcmaPreproc_outputBits (q : Polynomial ℕ) :
    ∃ cs : (m : ℕ) → ℕ → Circuit signature m 1,
      ComputableInPolyTime (fun p : ℕ × ℕ => (cs p.1 p.2).code)
        (encPair encUnary encUnary) encCode ∧
      (∀ m j, j ≤ qcmaNumFlags q m → (cs m j).size = (cs m 0).size) ∧
      ∀ x : LPCWithWitness, ∀ j, j ≤ qcmaNumFlags q (encLPCWithWitness x).length →
        (cs (encLPCWithWitness x).length j).eval interpretation
            (BitString.ofList (encLPCWithWitness x).length (encLPCWithWitness x)) 0 =
          (qcmaFlagBits q x.1 (List.ofFn x.2)).getD j false := by
  have hbit : ComputableInPolyTime
      (fun p : List Bool × LPCWithWitness =>
        (qcmaFlagBits q p.2.1 (List.ofFn p.2.2)).getD (p.1.count true) false)
      (encPair encBits encLPCWithWitness) encBool := by
    have hf := (computableInPolyTime_qcmaFlagBits q).comp
      (ComputableInPolyTime.snd encBits encLPCWithWitness)
    have hk : ComputableInPolyTime (fun p : List Bool × LPCWithWitness => p.1.count true)
        (encPair encBits encLPCWithWitness) encUnary :=
      ComputableInPolyTime.bitsCountWithInput
        (ComputableInPolyTime.fst encBits encLPCWithWitness) (ComputableInPolyTime.const true)
    exact ComputableInPolyTime.bitsGetDWithInput hf hk false
  obtain ⟨circuits, hcode, hcorrect⟩ := CircuitValue.exists_uniformCircuits hbit
  let cs (m j : ℕ) : Circuit signature m 1 :=
    prefixCircuit (qcmaSelPrefix q m j) (circuits ((qcmaSelPrefix q m j).length + m))
  have hpref : ComputableInPolyTime (fun p : ℕ × ℕ => qcmaSelPrefix q p.1 p.2)
      (encPair encUnary encUnary) encBits := by
    unfold qcmaSelPrefix qcmaSelBits
    have hm := ComputableInPolyTime.fst encUnary encUnary
    have hj := ComputableInPolyTime.snd encUnary encUnary
    have hw := (computableInPolyTime_qcmaNumFlags q).comp hm
    have hrest := ComputableInPolyTime.unary_sub' hw hj
    exact ComputableInPolyTime.frame.comp
      (((ComputableInPolyTime.bitsReplicate true).comp hj).bitsAppend
        ((ComputableInPolyTime.bitsReplicate false).comp hrest))
  have hcs_code : ComputableInPolyTime (fun p : ℕ × ℕ => (cs p.1 p.2).code)
      (encPair encUnary encUnary) encCode := by
    have hlen : ComputableInPolyTime (fun p : ℕ × ℕ => (qcmaSelPrefix q p.1 p.2).length + p.1)
        (encPair encUnary encUnary) encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.length_bits.comp hpref).prod
          (ComputableInPolyTime.fst encUnary encUnary))
    have h := computableInPolyTime_prefixCode hpref
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst encUnary encUnary))
      (hcode.comp hlen)
    exact h.of_enc_eq fun p => congrArg encCode (code_prefixCircuit _ _)
  refine ⟨cs, hcs_code, fun m j hj => ?_, fun x j _ => ?_⟩
  · simp only [cs, size_prefixCircuit]
    rw [length_qcmaSelPrefix q m hj, length_qcmaSelPrefix q m (Nat.zero_le _)]
  · set m := (encLPCWithWitness x).length
    set r := qcmaSelPrefix q m j
    set bx : Fin m → Bool := BitString.ofList m (encLPCWithWitness x)
    have hbx_ofFn : List.ofFn bx = encLPCWithWitness x := by
      refine List.ext_getElem (by simp [m]) fun i hi hi' => ?_
      simp [bx, BitString.ofList, List.getElem?_eq_getElem hi']
    have hin : encPair encBits encLPCWithWitness (qcmaSelBits (qcmaNumFlags q m) j, x) =
        r ++ encLPCWithWitness x := by
      simp [encPair_apply, encBits_apply, r, qcmaSelPrefix]
    have hw : List.ofFn (Fin.append (fun i : Fin r.length => r[i.val]) bx) =
        r ++ encLPCWithWitness x := by
      rw [List.ofFn_fin_append, List.ofFn_getElem, hbx_ofFn]
    have hcorrectOfFn (p : List Bool × LPCWithWitness) (N : ℕ) (y : Fin N → Bool)
        (hy : encPair encBits encLPCWithWitness p = List.ofFn y) :
        (circuits N).eval interpretation y 0 =
          (qcmaFlagBits q p.2.1 (List.ofFn p.2.2)).getD (p.1.count true) false := by
      obtain rfl : N = (encPair encBits encLPCWithWitness p).length := by
        simpa using (congrArg List.length hy).symm
      have hy' : (fun i : Fin (encPair encBits encLPCWithWitness p).length =>
          (encPair encBits encLPCWithWitness p)[i]) = y :=
        List.ofFn_injective (List.ofFn_getElem.trans hy)
      exact hy' ▸ hcorrect p
    change (prefixCircuit r (circuits (r.length + m))).eval interpretation bx 0 = _
    rw [eval_prefixCircuit]
    simpa only [count_qcmaSelBits] using
      hcorrectOfFn (qcmaSelBits (qcmaNumFlags q m) j, x) _ _ (hin.trans hw.symm)

private theorem exists_qcmaPreproc_circuits (q : Polynomial ℕ) :
    ∃ preC : (m : ℕ) → Circuit signature m (qcmaNumFlags q m),
      ComputableInPolyTime (fun m => (preC m).code) encUnary encCode ∧
      ∀ x : LPCWithWitness, ∀ j : Fin (qcmaNumFlags q (encLPCWithWitness x).length),
        (preC (encLPCWithWitness x).length).eval interpretation
            (BitString.ofList (encLPCWithWitness x).length (encLPCWithWitness x)) j =
          (qcmaFlagBits q x.1 (List.ofFn x.2)).getD j.val false := by
  obtain ⟨cs, hcs_code, hcs_size, hcs_eval⟩ := exists_qcmaPreproc_outputBits q
  let preC (m : ℕ) : Circuit signature m (qcmaNumFlags q m) :=
    Circuit.pi fun j : Fin (qcmaNumFlags q m) => cs m j.val
  have hzero : ComputableInPolyTime (fun m => (cs m 0).code) encUnary encCode :=
    hcs_code.comp ((ComputableInPolyTime.id' (encIn := encUnary)).prod
      (ComputableInPolyTime.const 0))
  have hblock : ComputableInPolyTime (fun m => (cs m 0).size) encUnary encNat :=
    ((ComputableInPolyTime.length_list_binary encGate).comp hzero.fst').of_enc_eq fun m =>
      congrArg encNat (Circuit.length_code_fst (cs m 0)).symm
  have hlist : ComputableInPolyTime
      (fun m => (List.range (qcmaNumFlags q m)).map fun j => (cs m j).code)
      encUnary (encList encCode) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (computableInPolyTime_qcmaNumFlags q)) hcs_code
  have hlistEq (m : ℕ) :
      (List.range (qcmaNumFlags q m)).map (fun j => (cs m j).code) =
        List.ofFn (fun j : Fin (qcmaNumFlags q m) => (cs m j.val).code) := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have hcompiled := computableInPolyTime_bundleCode
    ComputableInPolyTime.unary_to_binary hblock hlist
  refine ⟨preC, hcompiled.of_enc_eq fun m => congrArg encCode ?_, fun x j => ?_⟩
  · rw [hlistEq, bundleCode_code _ _ fun j => hcs_size m j.val j.isLt.le]
  · rw [congrFun (Circuit.eval_pi _ _) j]
    exact hcs_eval x j.val j.isLt.le

/-! ### Single-copy uniform phase-circuit family -/

/-- Copy `numFlags` Boolean-circuit output wires into contiguous flag wires starting at `flagBase`.
-/
private def copyFlagCodes (flagBase numFlags : ℕ) (outs : List ℕ) : List GateCode :=
  (List.range numFlags).map fun j => (false, flagBase + j, [outs.getD j 0])

private theorem isClassical_copyFlagCodes {flagBase numFlags W : ℕ} {outs : List ℕ}
    (houts : ∀ j < numFlags, outs.getD j 0 < flagBase)
    (hW : flagBase + numFlags ≤ W) :
    IsClassical W (copyFlagCodes flagBase numFlags outs) := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  have hj' : j < numFlags := List.mem_range.mp hj
  have hctl : outs.getD j 0 < flagBase := houts j hj'
  refine ⟨rfl, by simp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega

private theorem readBit_classicalRun_copyFlagCodes {flagBase numFlags W : ℕ} {outs : List ℕ}
    (houts : ∀ j < numFlags, outs.getD j 0 < flagBase)
    (hW : flagBase + numFlags ≤ W)
    (X : Fin W → Bool) (hX : ∀ p, flagBase ≤ p → readBit X p = false) (p : ℕ) :
    readBit (classicalRun (copyFlagCodes flagBase numFlags outs) X) p =
      if flagBase ≤ p ∧ p < flagBase + numFlags then
        readBit X (outs.getD (p - flagBase) 0)
      else readBit X p := by
  have hlt : ∀ g ∈ copyFlagCodes flagBase numFlags outs, target g < W := fun g hg => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hj
    simp only [target_mk]; omega
  have hnd : ((copyFlagCodes flagBase numFlags outs).map target).Nodup := by
    rw [copyFlagCodes, List.map_map]
    refine (List.nodup_range (n := numFlags)).map fun i j h => ?_
    simp only [Function.comp_apply, target_mk] at h
    omega
  have hread : ∀ g ∈ copyFlagCodes flagBase numFlags outs,
      ∀ g' ∈ copyFlagCodes flagBase numFlags outs, target g ∉ controls g' := by
    intro g hg g' hg' hmem
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
    obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hg'
    simp only [target_mk, controls_mk, List.mem_singleton] at hmem
    have := houts j' (List.mem_range.mp hj')
    omega
  by_cases hp : flagBase ≤ p ∧ p < flagBase + numFlags
  · rw [ite_eq_left hp]
    set j := p - flagBase
    have hj : j < numFlags := by omega
    have hg : (false, flagBase + j, [outs.getD j 0]) ∈ copyFlagCodes flagBase numFlags outs :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    have hmem := readBit_classicalRun_of_mem hlt hnd hread X hg
    simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true] at hmem
    rw [show flagBase + j = p by omega] at hmem
    rw [hmem, hX p hp.1, Bool.false_xor]
  · rw [ite_eq_right hp]
    refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) X
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hj' := List.mem_range.mp hj
    simp only [target_mk]
    omega

/-- Existence of a single-copy uniform circuit family `F` (realified from the phase-gate
simulator) whose acceptance probability on `encLPCWithWitness ⟨I, w⟩` matches
`acceptProb_qcmaSimPhaseCodes_{valid,invalid}`. -/
private theorem exists_qcmaSingleFamily (q : Polynomial ℕ) :
    ∃ F : UniformCircuitFamily,
      ∀ (I : LPCInstance) (w : Fin (2 * (encLPCInstance I).length + 1) → Bool),
        let n := (encLPCInstance I).length
        let k := qcmaKPrec q n
        let M := qcmaThresholdM q n I.eps
        let P := decodePauli I.circuit.outQubits (List.ofFn w)
        ((qcmaFlagBits q I (List.ofFn w)).getD 0 false = false →
          F.acceptProb (encLPCWithWitness ⟨I, w⟩) = 0) ∧
        ((qcmaFlagBits q I (List.ofFn w)).getD 0 false = true →
          I.circuit.WellFormed →
          (pauliExpect P I.circuit.preparedState).im = 0 ∧
          F.acceptProb (encLPCWithWitness ⟨I, w⟩) =
            (1 / 2 : ℝ) * ((1 + (if (List.ofFn w).getD 0 false then (-1 : ℝ) else 1) *
                (pauliExpect P I.circuit.preparedState).re) / 2) +
              (1 / 2 : ℝ) * ((M : ℝ) / ((2 ^ k : ℕ) : ℝ))) := by
  obtain ⟨preC, hpreCode, hpreEval⟩ := exists_qcmaPreproc_circuits q
  let z (m : ℕ) : ℕ := m + (preC m).code.1.length
  let L (m : ℕ) : SimLayout :=
    { flagBase := z m + 1
      workBase := z m + 1 + qcmaNumFlags q m
      n := m / 3
      kPrec := qcmaKPrec q (m / 3) }
  have hL_valid (m : ℕ) : (L m).Valid := le_rfl
  have hpre_outs (m : ℕ) :
      (preC m).code.2.length = qcmaNumFlags q m ∧ ∀ i ∈ (preC m).code.2, i < z m := by
    have hsome : (Circuit.ofCode m (qcmaNumFlags q m) (preC m).code).isSome := by
      rw [Circuit.ofCode_code]; rfl
    have hiff := (Circuit.isSome_ofCode_iff (n := m) (m := qcmaNumFlags q m)
      (code := (preC m).code)).mp hsome
    exact ⟨hiff.2.1, hiff.2.2⟩
  have hpre_out_lt (m j : ℕ) (hj : j < qcmaNumFlags q m) : (preC m).code.2.getD j 0 < z m := by
    have hlen := (hpre_outs m).1
    have hj' : j < (preC m).code.2.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
    exact (hpre_outs m).2 _ (List.getElem_mem hj')
  let preGates (m : ℕ) : List GateCode :=
    Reversible.codes m (z m) (preC m).code.1 ++
      copyFlagCodes (L m).flagBase (qcmaNumFlags q m) (preC m).code.2
  let gates (m : ℕ) : List PhaseGateCode :=
    (preGates m).map (fun g => (false, g)) ++ qcmaSimPhaseCodes (L m)
  have hz_poly : ComputableInPolyTime z encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.id' (encIn := encUnary)).prod
        ((ComputableInPolyTime.length_list encGate).comp hpreCode.fst'))
  have hnumF := computableInPolyTime_qcmaNumFlags q
  have hn_poly : ComputableInPolyTime (fun m => (L m).n) encUnary encUnary :=
    ComputableInPolyTime.unary_div_const 3
  have hk_poly : ComputableInPolyTime (fun m => (L m).kPrec) encUnary encUnary :=
    (computableInPolyTime_qcmaKPrec q).comp hn_poly
  have hfb_poly : ComputableInPolyTime (fun m => (L m).flagBase) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp (hz_poly.prod (ComputableInPolyTime.const 1))
  have hwb_poly : ComputableInPolyTime (fun m => (L m).workBase) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp (hfb_poly.prod hnumF)
  have hw_poly : ComputableInPolyTime (fun m => (L m).width) encUnary encUnary := by
    have heq : (fun m => (L m).width) =
        fun m => (L m).workBase + (3 * (L m).n + 8 + 3 * (L m).kPrec) :=
      funext fun m => (L m).width_eq
    rw [heq]
    have h3n := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hn_poly)
    have h3k := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hk_poly)
    have h3n8 := ComputableInPolyTime.unary_add.comp (h3n.prod (ComputableInPolyTime.const 8))
    have hwork := ComputableInPolyTime.unary_add.comp (h3n8.prod h3k)
    exact ComputableInPolyTime.unary_add.comp (hwb_poly.prod hwork)
  have hgates_poly : ComputableInPolyTime gates encUnary (encList encPhaseGateCode) := by
    have hrev : ComputableInPolyTime (fun m => Reversible.codes m (z m) (preC m).code.1)
        encUnary (encList encGateCode) :=
      Reversible.computableInPolyTime_codes (ComputableInPolyTime.id' (encIn := encUnary))
        hz_poly hpreCode.fst'
    have houts_poly : ComputableInPolyTime (fun m => (preC m).code.2) encUnary (encList encNat) :=
      hpreCode.snd'
    have houts_unary : ComputableInPolyTime (fun p : ℕ × ℕ => (preC p.1).code.2.getD p.2 0)
        (encPair encUnary encUnary) encUnary := by
      have hbin : ComputableInPolyTime (fun p : ℕ × ℕ => (preC p.1).code.2.getD p.2 0)
          (encPair encUnary encUnary) encNat :=
        ComputableInPolyTime.listGetDWithInput
          (houts_poly.comp (ComputableInPolyTime.fst encUnary encUnary))
          (ComputableInPolyTime.snd encUnary encUnary) 0
      refine ComputableInPolyTime.binary_to_unary_bounded hbin
        (hz_poly.comp (ComputableInPolyTime.fst encUnary encUnary)) fun ⟨m, j⟩ => ?_
      by_cases hj : j < qcmaNumFlags q m
      · exact (hpre_out_lt m j hj).le
      · have hlen := (hpre_outs m).1
        dsimp only
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        exact Nat.zero_le _
    have hcopy : ComputableInPolyTime
        (fun m => copyFlagCodes (L m).flagBase (qcmaNumFlags q m) (preC m).code.2)
        encUnary (encList encGateCode) := by
      unfold copyFlagCodes
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hnumF) ?_
      have htgt := ComputableInPolyTime.unary_add.comp
        ((hfb_poly.comp (ComputableInPolyTime.fst encUnary encUnary)).prod
          (ComputableInPolyTime.snd encUnary encUnary))
      have hlist1 := ComputableInPolyTime.cons' houts_unary (ComputableInPolyTime.const [])
      exact (ComputableInPolyTime.const false).prod (htgt.prod hlist1)
    have hpre_cl : ComputableInPolyTime preGates encUnary (encList encGateCode) :=
      hrev.listAppend' hcopy
    have hwrap : ComputableInPolyTime (fun gs : List GateCode => gs.map fun g => (false, g))
        (encList encGateCode) (encList encPhaseGateCode) :=
      ComputableInPolyTime.map
        ((ComputableInPolyTime.const false).prod (ComputableInPolyTime.id' (encIn := encGateCode)))
    have hsim := computableInPolyTime_qcmaSimPhaseCodes hfb_poly hwb_poly hn_poly hk_poly
    unfold gates
    exact (hwrap.comp hpre_cl).listAppend' hsim
  have hpre_isCl (m : ℕ) : IsClassical (L m).width (preGates m) := by
    rw [IsClassical.append]
    refine ⟨Reversible.isClassical_codes le_rfl ?_, isClassical_copyFlagCodes (fun j hj => ?_) ?_⟩
    · rw [SimLayout.width_eq]; dsimp only [L]; omega
    · have := hpre_out_lt m j hj
      dsimp only [L]; omega
    · rw [SimLayout.width_eq]; dsimp only [L]; omega
  let F_phase : UniformPhaseCircuitFamily :=
    { width := fun m => (L m).width
      gates := gates
      computableInPolyTime_width := hw_poly
      computableInPolyTime_gates := hgates_poly
      le_width := fun m => by rw [SimLayout.width_eq]; dsimp only [L, z]; omega
      width_pos := fun m => (L m).width_pos
      wellFormed := fun m g hg => by
        rcases List.mem_append.mp hg with hg | hg
        · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
          exact (hpre_isCl m g₀ hg₀).2
        · exact wellFormed_qcmaSimPhaseCodes (hL_valid m) g hg }
  refine ⟨F_phase.realify, fun I w => ?_⟩
  set x : LPCWithWitness := ⟨I, w⟩
  set m := (encLPCWithWitness x).length
  have hm_div : m / 3 = (encLPCInstance I).length := by
    have := length_encLPCWithWitness x
    dsimp only [m, x] at this ⊢
    omega
  set X₁ := classicalRun (Reversible.codes m (z m) (preC m).code.1)
    (inputState (L m).width (encLPCWithWitness x))
  set X₀ := classicalRun (copyFlagCodes (L m).flagBase (qcmaNumFlags q m) (preC m).code.2) X₁
  have hX₁_read (p : ℕ) :
      readBit X₁ p =
        (evalCode interpretation false (encLPCWithWitness x) (preC m).code.1).getD p false :=
    Reversible.readBit_classicalRun_codes le_rfl
      (by rw [SimLayout.width_eq]; dsimp only [L, z]; omega) rfl
      (fun q' =>
        readBit_inputState (by rw [SimLayout.width_eq]; dsimp only [L, z, m]; omega) q')
      p
  have hX₁_high (p : ℕ) (hp : (L m).flagBase ≤ p) : readBit X₁ p = false := by
    rw [hX₁_read, List.getD_eq_getElem?_getD, List.getElem?_eq_none, Option.getD_none]
    have hlen : (evalCode interpretation false (encLPCWithWitness x) (preC m).code.1).length =
        z m := by simp [z, m]
    dsimp only [L] at hp
    omega
  have hX₁_out (j : Fin (qcmaNumFlags q m)) :
      readBit X₁ ((preC m).code.2.getD j.val 0) =
        (qcmaFlagBits q I (List.ofFn w)).getD j.val false := by
    rw [hX₁_read]
    have hev := (preC m).eval_ofList_eq_evalOutput (encLPCWithWitness x) j
    have htake : (encLPCWithWitness x ++ List.replicate m false).take m = encLPCWithWitness x := by
      rw [List.take_left' (by simp [m])]
    rw [htake] at hev
    change evalOutput (encLPCWithWitness x) (preC m).code.1 ((preC m).code.2.getD j.val 0) = _
    rw [← hev]
    exact hpreEval x j
  have hX₀_read (p : ℕ) :
      readBit X₀ p =
        if (L m).flagBase ≤ p ∧ p < (L m).flagBase + qcmaNumFlags q m then
          readBit X₁ ((preC m).code.2.getD (p - (L m).flagBase) 0)
        else readBit X₁ p :=
    readBit_classicalRun_copyFlagCodes
      (fun j hj => by have := hpre_out_lt m j hj; dsimp only [L]; omega)
      (by rw [SimLayout.width_eq]; dsimp only [L]; omega) X₁ hX₁_high p
  have hX₀_work : ∀ q' : Fin (L m).width, (L m).workBase ≤ q'.val → X₀ q' = false := by
    intro q' hq'
    rw [← readBit_fin X₀ q', hX₀_read, ite_eq_right, hX₁_high]
    · dsimp only [L] at hq' ⊢; omega
    · intro h; dsimp only [L] at h hq'; omega
  have hX₀_flags : ∀ j < numSimFlags (L m).n (L m).kPrec,
      readBit X₀ ((L m).flagBase + j) = (qcmaFlagBits q I (List.ofFn w)).getD j false := by
    intro j hj
    have hj' : j < qcmaNumFlags q m := hj
    rw [hX₀_read, ite_eq_left ⟨by omega, by omega⟩, show (L m).flagBase + j - (L m).flagBase = j by
      omega]
    exact hX₁_out ⟨j, hj'⟩
  have hprob_eq :
      F_phase.realify.acceptProb (encLPCWithWitness x) =
        measureProb
          (Circuit.eval (Circuit.ofPhaseCodes (L m).width (qcmaSimPhaseCodes (L m))) (ket X₀))
          (accepting (L m).width) := by
    have hwf : ∀ c ∈ gates m, c.WellFormed (L m).width := F_phase.wellFormed m
    have hle : (encLPCWithWitness x).length ≤ (L m).width := F_phase.le_width m
    have h0lt : ∀ j ∈ ([0] : List ℕ), j < (L m).width := by simpa using (L m).width_pos
    change Quantum.acceptProb ((L m).width + 1)
      (PhaseGateCode.toRealCodes (L m).width (gates m)) (encLPCWithWitness x) = _
    rw [Quantum.acceptProb_eq_onesProb, Quantum.onesProb, inputState_succ hle,
      (PhaseGateCode.realSimulates_toRealCodes hwf).run_snoc_false, onesAt_succ h0lt,
      measureProb_realEncode]
    change measureProb
      (Circuit.eval (Circuit.ofPhaseCodes (L m).width (gates m))
        (ket (inputState (L m).width (encLPCWithWitness x))))
      (accepting (L m).width) = _
    dsimp only [gates]
    rw [Circuit.ofPhaseCodes, List.filterMap_append]
    change measureProb
      (Circuit.eval
        (Circuit.ofPhaseCodes (L m).width ((preGates m).map fun g => (false, g)) ++
          Circuit.ofPhaseCodes (L m).width (qcmaSimPhaseCodes (L m)))
        (ket (inputState (L m).width (encLPCWithWitness x))))
      (accepting (L m).width) = _
    rw [Quantum.Circuit.eval_append, Circuit.ofPhaseCodes_map,
      Circuit.eval_ofCodes_ket (hpre_isCl m)]
    dsimp only [preGates]
    rw [GateCode.classicalRun_append]
  rw [hprob_eq]
  refine ⟨fun hinv => ?_, fun hval hCwf => ?_⟩
  · refine acceptProb_qcmaSimPhaseCodes_invalid (hL_valid m) X₀ hX₀_work ?_
    have h0 := hX₀_flags 0 (numSimFlags_pos _ _)
    rw [SimLayout.validWire_eq, show (L m).flagBase = (L m).flagBase + 0 by omega, h0, hinv]
  · have hMatch := simFlagsMatch_of_qcmaFlagBits q I (List.ofFn w) hm_div
      (by dsimp only [L]; rw [hm_div]) X₀ hX₀_flags hval
    have hve := hval
    rw [qcmaFlagBits_getD_valid, Bool.and_eq_true, Bool.and_eq_true, checkEpsValid_eq_true_iff]
      at hve
    have hMlt : qcmaThresholdM q (encLPCInstance I).length I.eps < 2 ^ (L m).kPrec := by
      have h := (qcmaThresholdM_bounds q (encLPCInstance I).length hve.1.2.1 hve.1.2.2.1).1
      dsimp only [L]; rwa [hm_div]
    have hres := acceptProb_qcmaSimPhaseCodes_valid (hL_valid m) X₀ hX₀_work hCwf
      (by dsimp only [L]; rw [hm_div]; exact totalQubits_le_instance I)
      (by dsimp only [L]; rw [hm_div]; exact gates_length_le_instance I)
      hMlt hMatch
    simpa only [L, hm_div] using hres

/-! ### Elementary weighted-majority amplification -/

/-- Elementary exponential-moment amplification bound: if `0 < δ < 1/2` and `1/2 + δ ≤ p ≤ 1`,
then among `2 r` independent `Bernoulli(p)` trials, the probability of at most `r` successes is at
most `(1 + 4 r δ^2)⁻¹`. -/
private theorem weighted_majority_err_le {p δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hp1 : 1 / 2 + δ ≤ p) (hp2 : p ≤ 1) (r : ℕ) :
    ∑ b : Fin (2 * r) → Bool with (univ.filter fun j => b j = true).card ≤ r,
      (∏ j, if b j then p else 1 - p) ≤
      (1 + 4 * (r : ℝ) * δ ^ 2)⁻¹ := by
  let q : Bool → ℝ := fun c => if c then p else 1 - p
  let w : Bool → ℝ := fun c => if c then 1 - 2 * δ else 1 + 2 * δ
  have hq_nn (c : Bool) : 0 ≤ q c := by cases c <;> simp [q] <;> linarith
  have hw_pos (c : Bool) : 0 < w c := by cases c <;> simp [w] <;> linarith
  have h1m_pos : 0 < 1 - 4 * δ ^ 2 := by nlinarith
  have hprod_ge (b : Fin (2 * r) → Bool)
      (hb : (univ.filter fun j => b j = true).card ≤ r) :
      (1 - 4 * δ ^ 2) ^ r ≤ ∏ j, w (b j) := by
    set k := (univ.filter fun j => b j = true).card
    have hcompl : (univ.filter fun j => ¬b j = true).card = 2 * r - k := by
      have hcard := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * r))))
        (fun j => b j = true)
      rw [card_univ, Fintype.card_fin] at hcard
      omega
    have hprod : (∏ j : Fin (2 * r), w (b j)) = (1 - 2 * δ) ^ k * (1 + 2 * δ) ^ (2 * r - k) := by
      simp only [w, prod_ite, prod_const]
      rw [hcompl]
    rw [hprod]
    have hpow_split : (1 + 2 * δ) ^ (2 * r - k) = (1 + 2 * δ) ^ (r - k) * (1 + 2 * δ) ^ r := by
      rw [← pow_add, show (r - k) + r = 2 * r - k by omega]
    have hpow_r : (1 - 2 * δ) ^ r = (1 - 2 * δ) ^ k * (1 - 2 * δ) ^ (r - k) := by
      rw [← pow_add, show k + (r - k) = r by omega]
    have hstep : (1 - 2 * δ) ^ (r - k) ≤ (1 + 2 * δ) ^ (r - k) :=
      pow_le_pow_left₀ (by linarith) (by linarith) (r - k)
    have h1m_pow : 0 ≤ (1 - 2 * δ) ^ k := pow_nonneg (by linarith) k
    have h1p_pow : 0 ≤ (1 + 2 * δ) ^ r := pow_nonneg (by linarith) r
    calc (1 - 4 * δ ^ 2) ^ r
        = ((1 - 2 * δ) * (1 + 2 * δ)) ^ r := by ring
      _ = (1 - 2 * δ) ^ r * (1 + 2 * δ) ^ r := mul_pow _ _ _
      _ = (1 - 2 * δ) ^ k * (1 - 2 * δ) ^ (r - k) * (1 + 2 * δ) ^ r := by rw [hpow_r]
      _ ≤ (1 - 2 * δ) ^ k * (1 + 2 * δ) ^ (r - k) * (1 + 2 * δ) ^ r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep h1m_pow) h1p_pow
      _ = (1 - 2 * δ) ^ k * (1 + 2 * δ) ^ (2 * r - k) := by rw [hpow_split]; ring
  have hmean : ∑ c : Bool, q c * w c ≤ 1 - 4 * δ ^ 2 := by
    rw [Fintype.sum_bool]
    simp only [q, w, ↓reduceIte, Bool.false_eq_true]
    nlinarith
  have hmean_nn : 0 ≤ ∑ c : Bool, q c * w c :=
    sum_nonneg fun c _ => mul_nonneg (hq_nn c) (hw_pos c).le
  have hpow_bound :
      ∑ b : Fin (2 * r) → Bool with (univ.filter fun j => b j = true).card ≤ r,
        (∏ j, q (b j)) ≤ (1 - 4 * δ ^ 2) ^ r := by
    have hpos : (0 : ℝ) < (1 - 4 * δ ^ 2) ^ r := pow_pos h1m_pos r
    rw [← mul_le_mul_iff_of_pos_left hpos]
    calc (1 - 4 * δ ^ 2) ^ r *
          ∑ b : Fin (2 * r) → Bool with (univ.filter fun j => b j = true).card ≤ r,
            (∏ j, q (b j))
        ≤ ∑ b : Fin (2 * r) → Bool with (univ.filter fun j => b j = true).card ≤ r,
            (∏ j, (q (b j) * w (b j))) := by
          rw [mul_sum]
          refine sum_le_sum fun b hb => ?_
          rw [prod_mul_distrib, mul_comm]
          exact mul_le_mul_of_nonneg_left (hprod_ge b (mem_filter.mp hb).2)
            (prod_nonneg fun j _ => hq_nn _)
      _ ≤ ∑ b : Fin (2 * r) → Bool, ∏ j, (q (b j) * w (b j)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun b _ _ =>
            prod_nonneg fun j _ => mul_nonneg (hq_nn _) (hw_pos _).le
      _ = (∑ c : Bool, q c * w c) ^ (2 * r) :=
          (Fintype.sum_pow (fun c => q c * w c) (2 * r)).symm
      _ ≤ (1 - 4 * δ ^ 2) ^ (2 * r) := pow_le_pow_left₀ hmean_nn hmean _
      _ = (1 - 4 * δ ^ 2) ^ r * (1 - 4 * δ ^ 2) ^ r := by rw [two_mul, pow_add]
  have hbern : 1 + 4 * (r : ℝ) * δ ^ 2 ≤ (1 + 4 * δ ^ 2) ^ r := by
    have h := one_add_mul_le_pow (by nlinarith : (-2 : ℝ) ≤ 4 * δ ^ 2) r
    linarith
  have hden_pos : 0 < 1 + 4 * (r : ℝ) * δ ^ 2 := by positivity
  have hmul_le_one : (1 - 4 * δ ^ 2) ^ r * (1 + 4 * (r : ℝ) * δ ^ 2) ≤ 1 := by
    have hbase_nn : 0 ≤ 1 - 16 * δ ^ 4 := by
      have hsq : 4 * δ ^ 2 < 1 := by nlinarith
      nlinarith [sq_nonneg δ]
    have hbase_le : 1 - 16 * δ ^ 4 ≤ 1 := by nlinarith [sq_nonneg (δ ^ 2)]
    calc (1 - 4 * δ ^ 2) ^ r * (1 + 4 * (r : ℝ) * δ ^ 2)
        ≤ (1 - 4 * δ ^ 2) ^ r * (1 + 4 * δ ^ 2) ^ r :=
          mul_le_mul_of_nonneg_left hbern (pow_nonneg h1m_pos.le r)
      _ = ((1 - 4 * δ ^ 2) * (1 + 4 * δ ^ 2)) ^ r := (mul_pow _ _ _).symm
      _ = (1 - 16 * δ ^ 4) ^ r := by ring
      _ ≤ 1 ^ r := pow_le_pow_left₀ hbase_nn hbase_le r
      _ = 1 := one_pow r
  exact hpow_bound.trans (by
    rw [← one_div, le_div_iff₀ hden_pos]
    exact hmul_le_one)

/-! ### Proposition 4.1 (`prop:qcma`, `main.tex:375-397`) -/

/-- **Proposition 4.1 (`main.tex:375-397`)**: For every polynomial `q : Polynomial ℕ`, the Large
Pauli Coefficient problem restricted to instances with inverse-polynomial threshold `1 ≤ q(|C|) · ε`
lies in `PromiseQCMA(2/3, 1/3)`. -/
theorem lpcBounded_mem_PromiseQCMA (q : Polynomial ℕ) :
    LPCBounded q ∈ PromiseQCMA (fun _ => 2 / 3) (fun _ => 1 / 3) encLPCInstance := by
  rw [mem_PromiseQCMA]
  obtain ⟨F_real, hF_real⟩ := exists_qcmaSingleFamily q
  let rFun (m : ℕ) : ℕ := 200 * (q.eval (m / 3) + 1) ^ 2
  have hr : ComputableInPolyTime rFun encUnary encUnary := by
    unfold rFun
    have hd := ComputableInPolyTime.unary_div_const 3
    have hq := ComputableInPolyTime.unary_add.comp
      (((computableInPolyTime_poly_eval q).comp hd).prod (ComputableInPolyTime.const 1))
    have hsq := (ComputableInPolyTime.unary_pow 2).comp hq
    exact ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 200).prod hsq)
  let F_amp : UniformCircuitFamily := F_real.amplify rFun hr
  have h3n1 : ComputableInPolyTime (fun n : ℕ => 3 * n + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const 3).prod (ComputableInPolyTime.id' (encIn := encUnary)))).prod
        (ComputableInPolyTime.const 1))
  have h2n1 : ComputableInPolyTime (fun n : ℕ => 2 * n + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const 2).prod (ComputableInPolyTime.id' (encIn := encUnary)))).prod
        (ComputableInPolyTime.const 1))
  let V : UniformVerifierFamily :=
    { width := fun n => F_amp.width (3 * n + 1)
      gates := fun n => F_amp.gates (3 * n + 1)
      computableInPolyTime_width := F_amp.computableInPolyTime_width.comp h3n1
      computableInPolyTime_gates := F_amp.computableInPolyTime_gates.comp h3n1
      le_width := fun n => le_trans (by omega : n ≤ 3 * n + 1) (F_amp.le_width (3 * n + 1))
      width_pos := fun n => F_amp.width_pos (3 * n + 1)
      wellFormed := fun n => F_amp.wellFormed (3 * n + 1)
      witnessLength := fun n => 2 * n + 1
      computableInPolyTime_witnessLength := h2n1
      add_witnessLength_le := fun n => by
        simpa only [show n + (2 * n + 1) = 3 * n + 1 by omega] using F_amp.le_width (3 * n + 1) }
  refine ⟨V, ?_⟩
  rw [isQCMAVerifier_iff]
  intro I
  set n := (encLPCInstance I).length
  set δ : ℝ := (20 * ((q.eval n + 1 : ℕ) : ℝ))⁻¹
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 / 2 := by
    dsimp only [δ]
    have hden : (2 : ℝ) < 20 * ((q.eval n + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((q.eval n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (q.eval n)
      linarith
    exact (inv_lt_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
  have h4rδ : 4 * (rFun (3 * n + 1) : ℝ) * δ ^ 2 = 2 := by
    have hdiv : (3 * n + 1) / 3 = n := by omega
    have hqn : ((q.eval n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [rFun, δ]
    rw [hdiv]
    push_cast
    field_simp
    ring
  have hV_amp (w : Fin (V.witnessLength n) → Bool) :
      V.acceptProb (encLPCInstance I) (ket w) =
        F_amp.acceptProb (encLPCWithWitness ⟨I, w⟩) := by
    rw [UniformVerifierFamily.acceptProb_ket]
    have hcat : encLPCInstance I ++ List.ofFn w = encLPCWithWitness ⟨I, w⟩ :=
      (encLPCWithWitness_apply ⟨I, w⟩).symm
    have hlen : (encLPCWithWitness ⟨I, w⟩).length = 3 * n + 1 := length_encLPCWithWitness ⟨I, w⟩
    dsimp only [UniformCircuitFamily.acceptProb, V]
    rw [hcat, hlen]
  have hinv_le
      (hbd : (1 : ℝ) ≤ ((q.eval (encStatePrepCircuit I.circuit).length : ℕ) : ℝ) * (I.eps : ℝ))
      (hpos : (0 : ℚ) < I.eps) :
      20 * δ ≤ (I.eps : ℝ) := by
    have hmono : q.eval (encStatePrepCircuit I.circuit).length ≤ q.eval n :=
      poly_eval_mono q (length_circuit_le_instance I)
    have hq_le : ((q.eval (encStatePrepCircuit I.circuit).length : ℕ) : ℝ) ≤
        ((q.eval n + 1 : ℕ) : ℝ) := by exact_mod_cast (show _ ≤ q.eval n + 1 by omega)
    have heps_pos : (0 : ℝ) < (I.eps : ℝ) := by exact_mod_cast hpos
    have h1 : (1 : ℝ) ≤ ((q.eval n + 1 : ℕ) : ℝ) * (I.eps : ℝ) :=
      hbd.trans (mul_le_mul_of_nonneg_right hq_le heps_pos.le)
    have h20 : 20 * δ = (((q.eval n + 1 : ℕ) : ℝ))⁻¹ := by
      dsimp only [δ]; field_simp
    rw [h20, inv_le_iff_one_le_mul₀' (by positivity : (0 : ℝ) < ((q.eval n + 1 : ℕ) : ℝ))]
    exact h1
  have hpow_eps
      (hbd : (1 : ℝ) ≤ ((q.eval (encStatePrepCircuit I.circuit).length : ℕ) : ℝ) * (I.eps : ℝ))
      (hpos : (0 : ℚ) < I.eps) :
      (((2 ^ qcmaKPrec q n : ℕ) : ℝ)⁻¹) < (I.eps : ℝ) / 64 := by
    have h64 : (64 : ℝ) * ((q.eval n + 1 : ℕ) : ℝ) < ((2 ^ qcmaKPrec q n : ℕ) : ℝ) := by
      exact_mod_cast sixtyfour_mul_lt_two_pow_qcmaKPrec q n
    have hmono : q.eval (encStatePrepCircuit I.circuit).length ≤ q.eval n :=
      poly_eval_mono q (length_circuit_le_instance I)
    have hq_le : ((q.eval (encStatePrepCircuit I.circuit).length : ℕ) : ℝ) ≤
        ((q.eval n + 1 : ℕ) : ℝ) := by exact_mod_cast (show _ ≤ q.eval n + 1 by omega)
    have heps_pos : (0 : ℝ) < (I.eps : ℝ) := by exact_mod_cast hpos
    have h1 : (1 : ℝ) ≤ ((q.eval n + 1 : ℕ) : ℝ) * (I.eps : ℝ) :=
      hbd.trans (mul_le_mul_of_nonneg_right hq_le heps_pos.le)
    have hinv_pos : (0 : ℝ) < ((2 ^ qcmaKPrec q n : ℕ) : ℝ) := by positivity
    rw [inv_lt_comm₀ hinv_pos (by positivity), inv_div, div_lt_iff₀ heps_pos]
    have h64_1 : (64 : ℝ) ≤ 64 * (((q.eval n + 1 : ℕ) : ℝ) * (I.eps : ℝ)) := by nlinarith
    have h64_2 : 64 * ((q.eval n + 1 : ℕ) : ℝ) * (I.eps : ℝ) <
        ((2 ^ qcmaKPrec q n : ℕ) : ℝ) * (I.eps : ℝ) :=
      mul_lt_mul_of_pos_right h64 heps_pos
    linarith
  constructor
  · -- Completeness (`I ∈ (LPCBounded q).yes`): exhibit witness `(signBit, P)`
    intro hmem
    rw [mem_yes_LPCBounded, mem_yes_LPC] at hmem
    obtain ⟨⟨hIwf, P, hPne, hge⟩, hbd⟩ := hmem
    rw [LPCInstance.wellFormed_iff] at hIwf
    set t : ℝ := (pauliExpect P I.circuit.preparedState).re
    set sgn : Bool := decide (t < 0)
    let w : Fin (2 * n + 1) → Bool := encodeWitness (n := n) sgn P
    refine ⟨w, ?_⟩
    have hdec := decodePauli_encodeWitness (outQubits_le_instance I) sgn P
    have hvalid : (qcmaFlagBits q I (List.ofFn w)).getD 0 false = true := by
      rw [qcmaFlagBits_getD_valid, Bool.and_eq_true, Bool.and_eq_true, checkCircuitWF_eq_true_iff,
        checkEpsValid_eq_true_iff, checkPauliNonTriv_eq_true_iff, hdec.2]
      exact ⟨⟨hIwf.1, hIwf.2.1, hIwf.2.2, hbd⟩, hPne⟩
    obtain ⟨him, hprob⟩ := (hF_real I w).2 hvalid hIwf.1
    rw [hdec.2] at him
    rw [hdec.1, hdec.2] at hprob
    have hnorm_eq : ‖pauliExpect P I.circuit.preparedState‖ = |t| := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, him, sq (0 : ℝ), mul_zero, add_zero, Real.sqrt_sq_eq_abs]
    have hsgn_mul : (if sgn then (-1 : ℝ) else 1) * t = |t| := by
      dsimp only [sgn]
      by_cases ht : t < 0
      · simp [ht, abs_of_neg ht]
      · simp [ht, abs_of_nonneg (not_lt.mp ht)]
    have hM_lo := (qcmaThresholdM_bounds q n hIwf.2.1 hIwf.2.2).2.2
    have hpow := hpow_eps hbd hIwf.2.1
    have hδ_le := hinv_le hbd hIwf.2.1
    have hp_ge : 1 / 2 + δ ≤ F_real.acceptProb (encLPCWithWitness ⟨I, w⟩) := by
      rw [hprob, hsgn_mul]
      linarith [hnorm_eq ▸ hge]
    have hp_le1 : F_real.acceptProb (encLPCWithWitness ⟨I, w⟩) ≤ 1 := F_real.acceptProb_le_one _
    rw [hV_amp, UniformCircuitFamily.acceptProb_amplify]
    set p := F_real.acceptProb (encLPCWithWitness ⟨I, w⟩)
    set R := rFun (encLPCWithWitness ⟨I, w⟩).length
    have hR_eq : R = rFun (3 * n + 1) := by
      dsimp only [R]; rw [length_encLPCWithWitness]
    have hbad := weighted_majority_err_le hδ0 hδ1 hp_ge hp_le1 R
    have htotal := (Fintype.sum_pow (fun c : Bool => if c then p else 1 - p) (2 * R)).symm
    have hbern1 : ∑ c : Bool, (if c then p else 1 - p) = 1 := by simp
    rw [hbern1, one_pow, ← sum_filter_add_sum_filter_not univ
      (fun b : Fin (2 * R) → Bool => R < (univ.filter fun j => b j = true).card)] at htotal
    simp only [not_lt] at htotal
    have herr : (1 + 4 * (R : ℝ) * δ ^ 2)⁻¹ = 1 / 3 := by
      rw [hR_eq, h4rδ]; norm_num
    linarith
  · -- Soundness (`I ∈ (LPCBounded q).no`): every witness `w` has acceptance probability `≤ 1 / 3`
    intro hmem w
    rw [mem_no_LPCBounded, mem_no_LPC] at hmem
    obtain ⟨⟨hIwf, hle⟩, hbd⟩ := hmem
    rw [LPCInstance.wellFormed_iff] at hIwf
    set p := F_real.acceptProb (encLPCWithWitness ⟨I, w⟩)
    have hp_nn : 0 ≤ p := F_real.acceptProb_nonneg _
    have hp_le : p ≤ 1 / 2 - δ := by
      dsimp only [p]
      cases hval : (qcmaFlagBits q I (List.ofFn w)).getD 0 false
      · rw [(hF_real I w).1 hval]; linarith
      · obtain ⟨him, hprob⟩ := (hF_real I w).2 hval hIwf.1
        set P := decodePauli I.circuit.outQubits (List.ofFn w)
        have hPne : P ≠ pauliIdentity I.circuit.outQubits := by
          rw [qcmaFlagBits_getD_valid, Bool.and_eq_true, Bool.and_eq_true,
            checkPauliNonTriv_eq_true_iff] at hval
          exact hval.2
        have hPbound := hle P hPne
        have hre_le : |(pauliExpect P I.circuit.preparedState).re| ≤ (I.eps : ℝ) / 2 := by
          have hnorm_eq : ‖pauliExpect P I.circuit.preparedState‖ =
              |(pauliExpect P I.circuit.preparedState).re| := by
            rw [Complex.norm_eq_sqrt_sq_add_sq, him, sq (0 : ℝ), mul_zero, add_zero,
              Real.sqrt_sq_eq_abs]
          linarith
        have hsgn_le :
            (if (List.ofFn w).getD 0 false then (-1 : ℝ) else 1) *
              (pauliExpect P I.circuit.preparedState).re ≤ (I.eps : ℝ) / 2 := by
          have habs := abs_le.mp hre_le
          split_ifs <;> linarith
        have hM_hi := (qcmaThresholdM_bounds q n hIwf.2.1 hIwf.2.2).2.1
        have hδ_le := hinv_le hbd hIwf.2.1
        rw [hprob]
        linarith
    rw [hV_amp, UniformCircuitFamily.acceptProb_amplify]
    set R := rFun (encLPCWithWitness ⟨I, w⟩).length
    have hR_eq : R = rFun (3 * n + 1) := by
      dsimp only [R]; rw [length_encLPCWithWitness]
    have hflip :
        (∑ b : Fin (2 * R) → Bool with R < (univ.filter fun j => b j = true).card,
          ∏ j, if b j then p else 1 - p) ≤
        ∑ b : Fin (2 * R) → Bool with (univ.filter fun j => b j = true).card ≤ R,
          ∏ j, if b j then 1 - p else p := by
      have heq :
          (∑ b : Fin (2 * R) → Bool with R < (univ.filter fun j => b j = true).card,
            ∏ j, if b j then p else 1 - p) =
          ∑ b : Fin (2 * R) → Bool with (univ.filter fun j => b j = true).card < R,
            ∏ j, if b j then 1 - p else p := by
        refine Finset.sum_nbij (fun b => fun j => !b j) (fun b hb => ?_) (fun b₁ _ b₂ _ h => ?_)
          (fun b hb => ?_) (fun b _ => ?_)
        · rw [mem_filter] at hb ⊢
          refine ⟨mem_univ _, ?_⟩
          have hcard := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * R))))
            (fun j => b j = true)
          have hfilt : (univ.filter fun j => (!b j) = true) =
              univ.filter fun j => ¬b j = true := by ext j; simp
          rw [hfilt]
          rw [card_univ, Fintype.card_fin] at hcard
          omega
        · funext j
          have := congrFun h j
          simpa using congrArg not this
        · refine ⟨fun j => !b j, ?_, by funext j; simp⟩
          simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hb ⊢
          have hcard := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * R))))
            (fun j => b j = true)
          have hfilt : (univ.filter fun j => (!b j) = true) =
              univ.filter fun j => ¬b j = true := by ext j; simp
          rw [hfilt]
          rw [card_univ, Fintype.card_fin] at hcard
          omega
        · refine Finset.prod_congr rfl fun j _ => ?_
          dsimp only
          by_cases hbj : b j = true <;> simp [hbj]
      rw [heq]
      refine sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) fun b _ _ =>
        prod_nonneg fun j _ => by cases b j <;> simp <;> linarith
      rw [mem_filter] at hb ⊢
      exact ⟨mem_univ _, hb.2.le⟩
    have hbad := weighted_majority_err_le hδ0 hδ1 (p := 1 - p) (by linarith) (by linarith) R
    have hbad' :
        ∑ b : Fin (2 * R) → Bool with (univ.filter fun j => b j = true).card ≤ R,
          (∏ j, if b j then 1 - p else p) ≤ (1 + 4 * (R : ℝ) * δ ^ 2)⁻¹ := by
      simpa only [sub_sub_cancel] using hbad
    have herr : (1 + 4 * (R : ℝ) * δ ^ 2)⁻¹ = 1 / 3 := by
      rw [hR_eq, h4rδ]; norm_num
    linarith

end Papers.arxiv_2606_19545
