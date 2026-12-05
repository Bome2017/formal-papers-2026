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

public import Papers.arxiv_2606_19545.Defs
import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat

/-!
# `BQP`-hardness of `LPC` (Proposition 4.6)

This module formalizes **Proposition 4.6 (`prop:bqp-hard`, `main.tex:665-699`)**: `LPC` is
`BQP`-hard under deterministic polynomial-time many-one reductions.

Given any uniform quantum circuit family `F` deciding a language `A ∈ BQP` and an input bitstring
`x` of length `n` on `m = F.width n ≥ max 1 n` qubits, we construct a `1`-output, `(m + 1)`-ancilla
state preparation circuit that prepares `|x 0^{m-n}⟩ |+⟩ |0⟩`, runs `F.gates n` on the first `m`
qubits, applies `U = |0⟩⟨0| ⊗ CNOT_{q1, q2} + |1⟩⟨1| ⊗ I^2` to `(q_0, q_1, q_2) = (0, m, m + 1)`,
and swaps `q_2` into qubit `0`. Tracing out all remaining qubits yields the `1`-qubit mixed state
`ρ_x = p_x |0⟩⟨0| + (1 - p_x) I / 2`, which has `Tr(X ρ_x) = Tr(Y ρ_x) = 0` and `Tr(Z ρ_x) = p_x`.
-/

public section

namespace Papers.arxiv_2606_19545

open Cslib Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM Finset Matrix
open scoped BigOperators

/-! ### Construction of the 1-qubit reduction circuit -/

/-- Classical `NOT` gates preparing the input bitstring `x` from `|0^n⟩`. -/
def inputInitCodes (x : List Bool) : List GateCode :=
  (List.range x.length).flatMap fun i => if x.getD i false then [(false, i, [])] else []

/-- The classical post-processing suffix implementing
`U = |0⟩⟨0| ⊗ CNOT_{m, m+1} + |1⟩⟨1| ⊗ I^2` followed by swapping qubit `m + 1` into qubit `0`. -/
def bqpPostCodes (m : ℕ) : List GateCode :=
  [(false, 0, []), (false, m + 1, [0, m]), (false, 0, [])] ++ GateCode.swapCodes (m + 1)

/-- Gate list of the `BQP`-to-`LPC` state preparation circuit on `m + 2` qubits for family `F` and
input word `x`. -/
def bqpToLPCGates (F : UniformCircuitFamily) (x : List Bool) : List GateCode :=
  let m := F.width x.length
  inputInitCodes x ++ [(true, m, [])] ++ F.gates x.length ++ bqpPostCodes m

/-- State preparation circuit preparing `ρ_x = p_x |0⟩⟨0| + (1 - p_x) I / 2` on 1 output qubit
with `F.width x.length + 1` auxiliary qubits (`main.tex:672-699`). -/
abbrev bqpToLPCCircuit (F : UniformCircuitFamily) (x : List Bool) : StatePrepCircuit where
  outQubits := 1
  auxQubits := F.width x.length + 1
  gates := bqpToLPCGates F x

/-- The deterministic reduction from a `BQP` circuit family `F` to `LPC` with threshold `2 / 3`. -/
abbrev bqpToLPC (F : UniformCircuitFamily) (x : List Bool) : LPCInstance where
  circuit := bqpToLPCCircuit F x
  eps := 2 / 3

/-! ### Well-formedness and polynomial-time computability -/

private theorem isClassical_inputInitCodes {W : ℕ} {x : List Bool} (hx : x.length ≤ W) :
    GateCode.IsClassical W (inputInitCodes x) := by
  refine GateCode.IsClassical.flatMap fun i hi => ?_
  have hi' : i < x.length := List.mem_range.mp hi
  split_ifs
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  · intro g hg; simp at hg

private theorem readBit_classicalRun_inputInitCodes {W : ℕ} {x : List Bool} (hx : x.length ≤ W)
    (p : ℕ) :
    readBit (GateCode.classicalRun (inputInitCodes x) (fun _ : Fin W => false)) p =
      x.getD p false := by
  have hcl := isClassical_inputInitCodes hx
  have hread : ∀ g ∈ inputInitCodes x, ∀ g' ∈ inputInitCodes x, g.2.1 ∉ g'.2.2 := by
    intro g _ g' hg'
    simp only [inputInitCodes, List.mem_flatMap, List.mem_range] at hg'
    obtain ⟨i, _, hi⟩ := hg'
    split_ifs at hi
    · obtain rfl := List.mem_singleton.mp hi; simp
    · simp at hi
  rw [GateCode.readBit_classicalRun_of_forall_notMem hcl hread, inputInitCodes, List.foldl_flatMap]
  have h0 : readBit (fun _ : Fin W => false) p = false := by
    by_cases hp : p < W
    · rw [readBit_of_lt _ hp]
    · rw [readBit_of_le _ (not_lt.mp hp)]
  rw [h0]
  have hstep : ∀ (b : Bool) (i : ℕ),
      (if x.getD i false = true then [((false, i, []) : GateCode)] else []).foldl
        (fun b g => b ^^ (decide (p = g.2.1) && g.2.2.all (readBit fun _ : Fin W => false))) b =
      (b ^^ (decide (p = i) && x.getD i false)) := by
    intro b i
    cases hx' : x.getD i false <;> simp
  simp_rw [hstep]
  rw [GateCode.foldl_xor_range x.length p _ false fun i _ hne => by simp [Ne.symm hne]]
  by_cases hp : p < x.length
  · simp [hp]
  · simp [hp, List.getD_eq_getElem?_getD]

private theorem classicalRun_inputInitCodes {W : ℕ} {x : List Bool} (hx : x.length ≤ W) :
    GateCode.classicalRun (inputInitCodes x) (fun _ : Fin W => false) = inputState W x := by
  refine funext_readBit fun p => ?_
  rw [readBit_classicalRun_inputInitCodes hx p, readBit_inputState hx p]

private theorem isClassical_bqpPostCodes {m : ℕ} (hm : 0 < m) :
    GateCode.IsClassical (1 + (m + 1)) (bqpPostCodes m) := by
  refine GateCode.IsClassical.append.mpr ⟨?_, GateCode.isClassical_swapCodes (by omega) (by omega)⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact ⟨rfl, by simp [GateCode.WellFormed]⟩
  · exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  · exact ⟨rfl, by simp [GateCode.WellFormed]⟩

private theorem wellFormed_bqpToLPC (F : UniformCircuitFamily) (x : List Bool) :
    (bqpToLPC F x).WellFormed := by
  rw [LPCInstance.wellFormed_iff, StatePrepCircuit.wellFormed_iff]
  refine ⟨?_, by norm_num, by norm_num⟩
  intro g hg
  have hm_pos : 0 < F.width x.length := F.width_pos x.length
  have hx_le : x.length ≤ F.width x.length := F.le_width x.length
  change g ∈ inputInitCodes x ++ [(true, F.width x.length, [])] ++ F.gates x.length ++
    bqpPostCodes (F.width x.length) at hg
  simp only [List.mem_append, List.mem_singleton] at hg
  rcases hg with ((hg | rfl) | hg) | hg
  · exact (isClassical_inputInitCodes (W := 1 + (F.width x.length + 1)) (by omega) g hg).2
  · simp only [GateCode.WellFormed, and_true]; change F.width x.length < 1 + (F.width x.length + 1)
    omega
  · have hwf := F.wellFormed x.length g hg
    have hsh := GateCode.WellFormed.shift (o := 0) (N := 1 + (F.width x.length + 1)) (by omega) hwf
    simpa [GateCode.shift_zero] using hsh
  · exact (isClassical_bqpPostCodes hm_pos g hg).2

section BQPHardPolyTime

attribute [local irreducible] encUnary encBits encBool encPair encList encRat

private theorem polytime_inputInitCodes :
    ComputableInPolyTime inputInitCodes encBits (encList encGateCode) := by
  have hlen : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    ComputableInPolyTime.length_bits
  have hrng : ComputableInPolyTime (fun x : List Bool => List.range x.length)
      encBits (encList encUnary) :=
    hlen.trans ComputableInPolyTime.range
  have hbit : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.getD p.2 false)
      (encPair encBits encUnary) encBool :=
    ComputableInPolyTime.bitsGetD false
  have hgate : ComputableInPolyTime (fun p : List Bool × ℕ => [((false, p.2, []) : GateCode)])
      (encPair encBits encUnary) (encList encGateCode) := by
    have hcode : ComputableInPolyTime (fun p : List Bool × ℕ => ((false, p.2, []) : GateCode))
        (encPair encBits encUnary) encGateCode :=
      ((ComputableInPolyTime.const false).prod
        ((ComputableInPolyTime.snd encBits encUnary).prod
          (ComputableInPolyTime.const []))).of_enc_eq fun _ => rfl
    exact (hcode.prod (ComputableInPolyTime.const [])).trans
      (ComputableInPolyTime.cons encGateCode)
  have hbody : ComputableInPolyTime
      (fun p : List Bool × ℕ => if p.1.getD p.2 false then [((false, p.2, []) : GateCode)] else [])
      (encPair encBits encUnary) (encList encGateCode) :=
    ComputableInPolyTime.ite' hbit hgate (ComputableInPolyTime.const [])
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun x i => if x.getD i false then [((false, i, []) : GateCode)] else []) hrng hbody

private theorem polytime_bqpPostCodes :
    ComputableInPolyTime bqpPostCodes encUnary (encList encGateCode) := by
  have h0 : ComputableInPolyTime (fun _ : ℕ => (0 : ℕ)) encUnary encUnary :=
    ComputableInPolyTime.const 0
  have hm : ComputableInPolyTime (fun m : ℕ => m) encUnary encUnary := ComputableInPolyTime.id'
  have hm1 : ComputableInPolyTime (fun m : ℕ => m + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 1)
  have mkGate {t : ℕ → ℕ} {cs : ℕ → List ℕ}
      (ht : ComputableInPolyTime t encUnary encUnary)
      (hcs : ComputableInPolyTime cs encUnary (encList encUnary)) :
      ComputableInPolyTime (fun m => ((false, t m, cs m) : GateCode)) encUnary encGateCode :=
    ((ComputableInPolyTime.const false).prod (ht.prod hcs)).of_enc_eq fun _ => rfl
  have hcons {a : ℕ → GateCode} {l : ℕ → List GateCode}
      (ha : ComputableInPolyTime a encUnary encGateCode)
      (hl : ComputableInPolyTime l encUnary (encList encGateCode)) :
      ComputableInPolyTime (fun m => a m :: l m) encUnary (encList encGateCode) :=
    (ha.prod hl).trans (ComputableInPolyTime.cons encGateCode)
  have hnil : ComputableInPolyTime (fun _ : ℕ => ([] : List ℕ)) encUnary (encList encUnary) :=
    ComputableInPolyTime.const []
  have hsing {u : ℕ → ℕ} (hu : ComputableInPolyTime u encUnary encUnary) :
      ComputableInPolyTime (fun m => [u m]) encUnary (encList encUnary) :=
    (hu.prod hnil).trans (ComputableInPolyTime.cons encUnary)
  have hpair0m : ComputableInPolyTime (fun m : ℕ => [0, m]) encUnary (encList encUnary) :=
    (h0.prod (hsing hm)).trans (ComputableInPolyTime.cons encUnary)
  have g0 := mkGate h0 hnil
  have gTof := mkGate hm1 hpair0m
  have gSw1 := mkGate h0 (hsing hm1)
  have gSw2 := mkGate hm1 (hsing h0)
  have hall := hcons g0 (hcons gTof (hcons g0 (hcons gSw1 (hcons gSw2
    (hcons gSw1 (ComputableInPolyTime.const []))))))
  exact hall.of_enc_eq fun m => congrArg (encList encGateCode) (by
    simp [bqpPostCodes, GateCode.swapCodes, GateCode.swapWireCodes])

private theorem polytime_bqpToLPC (F : UniformCircuitFamily) :
    ComputableInPolyTime (bqpToLPC F) encBits encLPCInstance := by
  have hlen : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    ComputableInPolyTime.length_bits
  have hm : ComputableInPolyTime (fun x : List Bool => F.width x.length) encBits encUnary :=
    hlen.trans F.computableInPolyTime_width
  have haux : ComputableInPolyTime (fun x : List Bool => F.width x.length + 1) encBits encUnary :=
    ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 1)
  have hH : ComputableInPolyTime
      (fun x : List Bool => [((true, F.width x.length, []) : GateCode)])
      encBits (encList encGateCode) := by
    have hg : ComputableInPolyTime (fun x : List Bool => ((true, F.width x.length, []) : GateCode))
        encBits encGateCode :=
      ((ComputableInPolyTime.const true).prod
        (hm.prod (ComputableInPolyTime.const []))).of_enc_eq fun _ => rfl
    exact (hg.prod (ComputableInPolyTime.const [])).trans (ComputableInPolyTime.cons encGateCode)
  have hF : ComputableInPolyTime (fun x : List Bool => F.gates x.length)
      encBits (encList encGateCode) :=
    hlen.trans F.computableInPolyTime_gates
  have hPost : ComputableInPolyTime (fun x : List Bool => bqpPostCodes (F.width x.length))
      encBits (encList encGateCode) :=
    hm.trans polytime_bqpPostCodes
  have hgates : ComputableInPolyTime (bqpToLPCGates F) encBits (encList encGateCode) :=
    ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' polytime_inputInitCodes hH) hF) hPost
  have hcirc : ComputableInPolyTime (bqpToLPCCircuit F) encBits encStatePrepCircuit :=
    computableInPolyTime_StatePrepCircuit_mk (ComputableInPolyTime.const 1) haux hgates
  exact computableInPolyTime_LPCInstance_mk hcirc (ComputableInPolyTime.const (2 / 3 : ℚ))

end BQPHardPolyTime

/-! ### Exact density matrix computation `ρ_x = p_x |0⟩⟨0| + (1 - p_x) I / 2` -/

private theorem classicalRun_bqpPostCodes {m : ℕ} (hm : 0 < m) (z : Fin (1 + (m + 1)) → Bool)
    (hz : z ⟨m + 1, by omega⟩ = false) :
    let y := GateCode.classicalRun (bqpPostCodes m) z
    readBit y 0 = (!(readBit z 0) && readBit z m) ∧
    readBit y (m + 1) = readBit z 0 ∧
    (∀ i, 0 < i → i ≤ m → readBit y i = readBit z i) := by
  have h0lt : 0 < 1 + (m + 1) := by omega
  have hmlt : m < 1 + (m + 1) := by omega
  have hm1lt : m + 1 < 1 + (m + 1) := by omega
  let uCodes : List GateCode := [(false, 0, []), (false, m + 1, [0, m]), (false, 0, [])]
  have hu0 : readBit (GateCode.classicalRun uCodes z) 0 = readBit z 0 := by
    simp [uCodes, GateCode.readBit_classicalStep, h0lt, hm1lt]
  have hum1 : readBit (GateCode.classicalRun uCodes z) (m + 1) =
      (!(readBit z 0) && readBit z m) := by
    have hz' : readBit z (m + 1) = false := by rw [readBit_of_lt _ hm1lt]; exact hz
    simp [uCodes, GateCode.readBit_classicalStep, h0lt, hm1lt, hz', show m ≠ 0 by omega]
  have hui (i : ℕ) (hi0 : 0 < i) (him : i ≤ m) :
      readBit (GateCode.classicalRun uCodes z) i = readBit z i := by
    refine GateCode.readBit_classicalRun_of_forall_ne (fun g hg => ?_) z
    simp only [uCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp <;> omega
  dsimp only [bqpPostCodes]
  rw [GateCode.classicalRun_append]
  refine ⟨?_, ?_, fun i hi0 him => ?_⟩
  · rw [GateCode.readBit_classicalRun_swapCodes (by omega) hm1lt, hum1]
  · have hswap_right (w : Fin (1 + (m + 1)) → Bool) :
        readBit (GateCode.classicalRun (GateCode.swapCodes (m + 1)) w) (m + 1) = readBit w 0 := by
      simp only [GateCode.swapCodes, GateCode.swapWireCodes, GateCode.classicalRun_cons,
        GateCode.classicalRun_nil, GateCode.readBit_classicalStep, GateCode.target_mk,
        GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true, h0lt, hm1lt,
        and_self, decide_true, Bool.true_and, show m + 1 ≠ 0 by omega]
      cases readBit w 0 <;> cases readBit w (m + 1) <;> rfl
    rw [hswap_right, hu0]
  · rw [GateCode.swapCodes, GateCode.readBit_classicalRun_swapWireCodes_of_ne (by omega) (by omega),
      hui i hi0 him]

private theorem bqpToLPCCircuit_preparedState_apply (F : UniformCircuitFamily) (x : List Bool)
    (a a' : Fin 1 → Bool) :
    (bqpToLPCCircuit F x).preparedState a a' =
      if a = a' then
        if a 0 = false then (((1 + F.acceptProb x) / 2 : ℝ) : ℂ)
        else (((1 - F.acceptProb x) / 2 : ℝ) : ℂ)
      else 0 := by
  let m := F.width x.length
  let N := 1 + (m + 1)
  have hm : 0 < m := F.width_pos x.length
  have hxm : x.length ≤ m := F.le_width x.length
  have hmN : 0 + m ≤ N := by omega
  have hmlt : m < N := by omega
  have hm1lt : m + 1 < N := by omega
  have h0lt : 0 < N := by omega
  let eBlock : Fin m ↪ Fin N := blockEmb 0 hmN
  let ψ : Qubits m := Circuit.run (Circuit.ofCodes m (F.gates x.length)) (inputState m x)
  let s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hs2 : ‖s‖ ^ 2 = (1 / 2 : ℝ) := by
    simp only [s, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hpre_eq :
      let pre := Circuit.eval (Circuit.ofCodes N (inputInitCodes x ++ [(true, m, [])] ++
        F.gates x.length)) (ket fun _ : Fin N => false)
      ∀ z : Fin N → Bool,
        pre.ofLp z = if z ⟨m + 1, hm1lt⟩ = false then s * ψ.ofLp (z ∘ eBlock) else 0 := by
    intro pre z
    dsimp only [pre]
    rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_append,
      Circuit.eval_ofCodes_ket (isClassical_inputInitCodes (W := N) (by omega)),
      classicalRun_inputInitCodes (W := N) (by omega)]
    have hH_eq : ([(true, m, [])] : List GateCode) = hadamardCodes m 1 := rfl
    have hm1le : m + 1 ≤ N := by omega
    have hzero_m : ∀ i : Fin 1, inputState N x (blockEmb m hm1le i) = false := by
      intro i
      rw [← readBit_fin (inputState N x), blockEmb_apply_val, readBit_inputState_of_le (by omega)]
    rw [hH_eq, eval_hadamardCodes_ket hm1le (inputState N x) hzero_m, map_sum]
    have hF_map : Circuit.ofCodes N (F.gates x.length) =
        Circuit.mapWires eBlock (Circuit.ofCodes m (F.gates x.length)) := by
      have hsh := Circuit.ofCodes_map_shift (o := 0) (m := m) (N := N) hmN (F.wellFormed x.length)
      have hmap : List.map (GateCode.shift 0) (F.gates x.length) = F.gates x.length := by
        rw [List.map_congr_left (fun g _ => GateCode.shift_zero g), List.map_id']
      rw [hmap] at hsh
      exact hsh
    rw [hF_map]
    simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, pow_one, Circuit.eval_ket_apply, Circuit.matrix_mapWires]
    have hsum :
        (∑ r : Fin 1 → Bool, s *
          if AgreeOff eBlock z (glue (blockEmb m hm1le) r (inputState N x)) then
            (Circuit.matrix (Circuit.ofCodes m (F.gates x.length)) : Matrix _ _ ℂ)
              (z ∘ eBlock) (glue (blockEmb m hm1le) r (inputState N x) ∘ eBlock)
          else 0) =
        if z ⟨m + 1, hm1lt⟩ = false then
          s * (Circuit.matrix (Circuit.ofCodes m (F.gates x.length)) : Matrix _ _ ℂ)
            (z ∘ eBlock) (inputState m x)
        else 0 := by
      have hcomp (r : Fin 1 → Bool) :
          glue (blockEmb m hm1le) r (inputState N x) ∘ eBlock = inputState m x := by
        funext i
        have hne : ∀ j : Fin 1, blockEmb m hm1le j ≠ eBlock i := fun j hj => by
          have := congrArg Fin.val hj
          simp [blockEmb, eBlock] at this
          omega
        simp only [Function.comp_apply, glue_of_not _ _ _ hne]
        rw [← readBit_fin (inputState N x), ← readBit_fin (inputState m x)]
        dsimp only [eBlock]
        rw [blockEmb_apply_val, Nat.add_zero, readBit_inputState (by omega), readBit_inputState hxm]
      simp_rw [hcomp]
      have hagree (r : Fin 1 → Bool) :
          AgreeOff eBlock z (glue (blockEmb m hm1le) r (inputState N x)) ↔
            z ⟨m, hmlt⟩ = r 0 ∧ z ⟨m + 1, hm1lt⟩ = false := by
        constructor
        · intro h
          have hm_off : ∀ i : Fin m, eBlock i ≠ ⟨m, hmlt⟩ := fun i hi => by
            have := congrArg Fin.val hi; simp [eBlock, blockEmb] at this; omega
          have hm1_off : ∀ i : Fin m, eBlock i ≠ ⟨m + 1, hm1lt⟩ := fun i hi => by
            have := congrArg Fin.val hi; simp [eBlock, blockEmb] at this; omega
          refine ⟨?_, ?_⟩
          · have h1 := h ⟨m, hmlt⟩ hm_off
            have heq : (⟨m, hmlt⟩ : Fin N) = blockEmb m hm1le 0 := Fin.ext (by simp [blockEmb])
            rw [heq] at h1
            rw [glue_apply_emb] at h1
            simpa [heq] using h1
          · have h2 := h ⟨m + 1, hm1lt⟩ hm1_off
            have hne : ∀ j : Fin 1, blockEmb m hm1le j ≠ ⟨m + 1, hm1lt⟩ := fun j hj => by
              have := congrArg Fin.val hj; simp [blockEmb] at this
            rw [glue_of_not _ _ _ hne, ← readBit_fin (inputState N x),
              readBit_inputState_of_le (by dsimp only; omega)] at h2
            exact h2
        · rintro ⟨h1, h2⟩ j hj
          have hj_ge : m ≤ j.val := by
            by_contra hlt
            push Not at hlt
            exact hj ⟨j.val, hlt⟩ (Fin.ext (by simp [eBlock, blockEmb]))
          have hcases : j.val = m ∨ j.val = m + 1 := by omega
          rcases hcases with hjm | hjm1
          · have heq : j = blockEmb m hm1le 0 := Fin.ext (by simp [blockEmb, hjm])
            have heq2 : (⟨m, hmlt⟩ : Fin N) = blockEmb m hm1le 0 := Fin.ext (by simp [blockEmb])
            rw [heq, glue_apply_emb, ← heq2]
            exact h1
          · have heq : j = ⟨m + 1, hm1lt⟩ := Fin.ext hjm1
            subst heq
            have hne : ∀ j' : Fin 1, blockEmb m hm1le j' ≠ ⟨m + 1, hm1lt⟩ := fun j' hj' => by
              have := congrArg Fin.val hj'; simp [blockEmb] at this
            rw [glue_of_not _ _ _ hne, ← readBit_fin (inputState N x),
              readBit_inputState_of_le (by dsimp only; omega)]
            exact h2
      simp_rw [hagree]
      rw [Finset.sum_eq_single (fun _ : Fin 1 => z ⟨m, hmlt⟩)]
      · by_cases hz : z ⟨m + 1, hm1lt⟩ = false
        · simp [hz]
        · simp [hz]
      · intro r _ hr
        have hne : z ⟨m, hmlt⟩ ≠ r 0 := fun heq =>
          hr (funext fun i => by rw [Subsingleton.elim i 0]; exact heq.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    split_ifs <;> simp [ψ, Circuit.run, Circuit.eval_ket_apply]
  -- Now apply the classical post-processing suffix and take partial trace over aux qubits.
  let eSplit := splitRegisterEquiv 1 (m + 1)
  have hpure_apply (z : Fin N → Bool) :
      (bqpToLPCCircuit F x).pureVec.ofLp z =
        let pre := Circuit.eval (Circuit.ofCodes N (inputInitCodes x ++ [(true, m, [])] ++
          F.gates x.length)) (ket fun _ : Fin N => false)
        pre.ofLp (GateCode.classicalUnrun (bqpPostCodes m) z) := by
    rw [StatePrepCircuit.pureVec_eq]
    dsimp only [bqpToLPCCircuit, bqpToLPCGates, Circuit.run]
    rw [Circuit.ofCodes_append, Circuit.eval_append,
      Circuit.eval_ofCodes_apply (isClassical_bqpPostCodes hm)]
  -- For any `b : Fin (m + 1) → Bool`, build the unique pre-image `(y_b, b1_b)` with `z_{m+1} = 0`.
  let zOfAux (b : Fin (m + 1) → Bool) : Fin N → Bool := fun j =>
    if j.val = 0 then b ⟨m, by omega⟩
    else if h1 : j.val ≤ m then b ⟨j.val - 1, by omega⟩
    else false
  let outOfAux (b : Fin (m + 1) → Bool) : Bool :=
    !(b ⟨m, by omega⟩) && b ⟨m - 1, by omega⟩
  have hzOfAux_m1 (b : Fin (m + 1) → Bool) : zOfAux b ⟨m + 1, hm1lt⟩ = false := by
    simp [zOfAux]
  have hrun_zOfAux (b : Fin (m + 1) → Bool) :
      GateCode.classicalRun (bqpPostCodes m) (zOfAux b) =
        eSplit.symm (fun _ => outOfAux b, b) := by
    obtain ⟨h0, hm1, hmid⟩ := classicalRun_bqpPostCodes hm (zOfAux b) (hzOfAux_m1 b)
    refine funext_readBit fun p => ?_
    by_cases hp : p < N
    · by_cases hp0 : p = 0
      · subst hp0
        rw [h0, readBit_of_lt _ h0lt, readBit_of_lt _ hmlt, readBit_of_lt _ hp]
        have h1 : (⟨0, hp⟩ : Fin (1 + (m + 1))) = Fin.castAdd (m + 1) 0 := Fin.ext rfl
        conv_rhs => rw [h1, splitRegisterEquiv_symm_castAdd]
        simp [zOfAux, outOfAux, hm.ne']
      · by_cases hpm : p ≤ m
        · rw [hmid p (by omega) hpm, readBit_of_lt _ hp, readBit_of_lt _ hp]
          have h1 : (⟨p, hp⟩ : Fin (1 + (m + 1))) = Fin.natAdd 1 ⟨p - 1, by omega⟩ :=
            Fin.ext (by simp; omega)
          conv_rhs => rw [h1, splitRegisterEquiv_symm_natAdd]
          simp [zOfAux, hp0, hpm]
        · have hpm1 : p = m + 1 := by omega
          subst hpm1
          rw [hm1, readBit_of_lt _ h0lt, readBit_of_lt _ hp]
          have h1 : (⟨m + 1, hp⟩ : Fin (1 + (m + 1))) = Fin.natAdd 1 ⟨m, by omega⟩ :=
            Fin.ext (by simp; omega)
          conv_rhs => rw [h1, splitRegisterEquiv_symm_natAdd]
          simp [zOfAux]
    · rw [readBit_of_le _ (not_lt.mp hp), readBit_of_le _ (not_lt.mp hp)]
  have hpure_split (c : Fin 1 → Bool) (b : Fin (m + 1) → Bool) :
      (bqpToLPCCircuit F x).pureVec.ofLp (eSplit.symm (c, b)) =
        if c 0 = outOfAux b then s * ψ.ofLp (zOfAux b ∘ eBlock) else 0 := by
    rw [hpure_apply, hpre_eq]
    by_cases hc : c 0 = outOfAux b
    · have hceq : c = fun _ => outOfAux b := funext fun i => by rw [Subsingleton.elim i 0, hc]
      rw [hceq, ← hrun_zOfAux b, GateCode.classicalUnrun_classicalRun (isClassical_bqpPostCodes hm)]
      simp [hzOfAux_m1]
    · rw [ite_eq_right hc]
      split_ifs with hfalse
      · exfalso
        have hrun := classicalRun_bqpPostCodes hm
          (GateCode.classicalUnrun (bqpPostCodes m) (eSplit.symm (c, b))) hfalse
        rw [GateCode.classicalRun_classicalUnrun (isClassical_bqpPostCodes hm)] at hrun
        obtain ⟨hr0, hrm1, hrmid⟩ := hrun
        have h0_eq : readBit (eSplit.symm (c, b)) 0 = c 0 := by
          rw [readBit_of_lt _ h0lt]
          have h1 : (⟨0, h0lt⟩ : Fin (1 + (m + 1))) = Fin.castAdd (m + 1) 0 := Fin.ext rfl
          rw [h1, splitRegisterEquiv_symm_castAdd]
        have hm1_eq : readBit (eSplit.symm (c, b)) (m + 1) = b ⟨m, by omega⟩ := by
          rw [readBit_of_lt _ hm1lt]
          have h1 : (⟨m + 1, hm1lt⟩ : Fin (1 + (m + 1))) = Fin.natAdd 1 ⟨m, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [h1, splitRegisterEquiv_symm_natAdd]
        have hm_eq : readBit (eSplit.symm (c, b)) m = b ⟨m - 1, by omega⟩ := by
          rw [readBit_of_lt _ hmlt]
          have h1 : (⟨m, hmlt⟩ : Fin (1 + (m + 1))) = Fin.natAdd 1 ⟨m - 1, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [h1, splitRegisterEquiv_symm_natAdd]
        have hrm := hrmid m hm le_rfl
        rw [h0_eq, ← hrm1, hm1_eq, ← hrm, hm_eq] at hr0
        exact hc hr0
      · rfl
  -- Evaluate the partial trace sum explicitly.
  rw [StatePrepCircuit.preparedState_apply]
  change ∑ b : Fin (m + 1) → Bool,
      (bqpToLPCCircuit F x).pureVec.ofLp (eSplit.symm (a, b)) *
        star ((bqpToLPCCircuit F x).pureVec.ofLp (eSplit.symm (a', b))) = _
  simp_rw [hpure_split]
  by_cases haa' : a = a'
  · subst haa'
    rw [ite_eq_left rfl]
    -- Biject `b : Fin (m + 1) → Bool` with `(y, b1) : (Fin m → Bool) × Bool`.
    let eAux : ((Fin m → Bool) × Bool) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun ⟨y, b1⟩ k =>
          if hk : k.val < m - 1 then y ⟨k.val + 1, by omega⟩
          else if k.val = m - 1 then b1
          else y ⟨0, hm⟩
        invFun := fun b => (zOfAux b ∘ eBlock, b ⟨m - 1, by omega⟩)
        left_inv := fun ⟨y, b1⟩ => by
          ext i
          · simp only [Function.comp_apply, zOfAux, eBlock, blockEmb_apply_val, Nat.add_zero]
            by_cases hi : i.val = 0
            · have hi' : i = ⟨0, hm⟩ := Fin.ext hi
              subst hi'
              simp [show ¬(m < m - 1) by omega, show m ≠ m - 1 by omega]
            · have hle : i.val ≤ m := by omega
              have hlt : i.val - 1 < m - 1 := by omega
              simp only [hi, ↓reduceIte, hle, ↓reduceDIte, hlt]
              congr 1; exact Fin.ext (by dsimp only; omega)
          · simp
        right_inv := fun b => by
          funext k
          by_cases hk1 : k.val < m - 1
          · simp only [hk1, ↓reduceDIte, Function.comp_apply, zOfAux, eBlock, blockEmb_apply_val,
              Nat.add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              show k.val + 1 ≤ m by omega, Nat.add_sub_cancel]
          · by_cases hk2 : k.val = m - 1
            · dsimp only
              rw [dite_eq_right hk1, ite_eq_left hk2]
              congr 1; exact Fin.ext hk2.symm
            · have hkm : k.val = m := by omega
              have hk' : k = ⟨m, by omega⟩ := Fin.ext hkm
              dsimp only
              rw [dite_eq_right hk1, ite_eq_right hk2, hk']
              simp only [Function.comp_apply, zOfAux, eBlock, blockEmb_apply_val, Nat.add_zero,
                ↓reduceIte] }
    rw [← Fintype.sum_equiv eAux _ _ fun _ => rfl, Fintype.sum_prod_type]
    have hmul_sq (u : ℂ) : u * star u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hterm (y : Fin m → Bool) (b1 : Bool) :
        (if a 0 = outOfAux (eAux (y, b1)) then s * ψ.ofLp (zOfAux (eAux (y, b1)) ∘ eBlock) else 0) *
          star (if a 0 = outOfAux (eAux (y, b1)) then s * ψ.ofLp (zOfAux (eAux (y, b1)) ∘ eBlock)
            else 0) =
        if a 0 = (!(y ⟨0, hm⟩) && b1) then (((1 / 2 * ‖ψ.ofLp y‖ ^ 2 : ℝ)) : ℂ) else 0 := by
      have hz_eq : zOfAux (eAux (y, b1)) ∘ eBlock = y := congrArg Prod.fst (eAux.left_inv (y, b1))
      have hout_eq : outOfAux (eAux (y, b1)) = (!(y ⟨0, hm⟩) && b1) := by
        simp [outOfAux, eAux, show ¬(m < m - 1) by omega, show m ≠ m - 1 by omega]
      rw [hz_eq, hout_eq]
      split_ifs
      · rw [hmul_sq, norm_mul, mul_pow, hs2]
      · simp
    simp_rw [hterm, Fintype.sum_bool]
    have hnorm_sum : ∑ y : Fin m → Bool, ‖ψ.ofLp y‖ ^ 2 = 1 := by
      rw [← measureProb, measureProb_univ, Circuit.norm_run, one_pow]
    have hacc_sum :
        ∑ y : Fin m → Bool, (if y ⟨0, hm⟩ = true then ‖ψ.ofLp y‖ ^ 2 else 0) = F.acceptProb x := by
      change ∑ y : Fin m → Bool, (if y ⟨0, hm⟩ = true then ‖ψ.ofLp y‖ ^ 2 else 0) =
        measureProb ψ (accepting m)
      rw [measureProb, ← Finset.sum_filter]
      congr 1
      ext y
      simp [mem_accepting hm]
    have hrej_sum :
        ∑ y : Fin m → Bool, (if y ⟨0, hm⟩ = false then ‖ψ.ofLp y‖ ^ 2 else 0) =
          1 - F.acceptProb x := by
      rw [← hnorm_sum, ← hacc_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      cases y ⟨0, hm⟩ <;> simp
    cases ha0 : a 0
    · rw [ite_eq_left rfl]
      have hinner (y : Fin m → Bool) :
          ((if false = (!(y ⟨0, hm⟩) && true) then (((1 / 2 * ‖ψ.ofLp y‖ ^ 2 : ℝ)) : ℂ) else 0) +
           if false = (!(y ⟨0, hm⟩) && false) then (((1 / 2 * ‖ψ.ofLp y‖ ^ 2 : ℝ)) : ℂ) else 0) =
          (((if y ⟨0, hm⟩ = true then ‖ψ.ofLp y‖ ^ 2 else 0) +
            (1 / 2) * (if y ⟨0, hm⟩ = false then ‖ψ.ofLp y‖ ^ 2 else 0) : ℝ) : ℂ) := by
        cases y ⟨0, hm⟩ <;> push_cast <;> simp; ring
      simp_rw [hinner, ← Complex.ofReal_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        hacc_sum, hrej_sum]
      congr 1; ring
    · rw [ite_eq_right (by decide : true ≠ false)]
      have hinner (y : Fin m → Bool) :
          ((if true = (!(y ⟨0, hm⟩) && true) then (((1 / 2 * ‖ψ.ofLp y‖ ^ 2 : ℝ)) : ℂ) else 0) +
           if true = (!(y ⟨0, hm⟩) && false) then (((1 / 2 * ‖ψ.ofLp y‖ ^ 2 : ℝ)) : ℂ) else 0) =
          ((((1 / 2) * (if y ⟨0, hm⟩ = false then ‖ψ.ofLp y‖ ^ 2 else 0) : ℝ)) : ℂ) := by
        cases y ⟨0, hm⟩ <;> simp
      simp_rw [hinner, ← Complex.ofReal_sum, ← Finset.mul_sum, hrej_sum]
      congr 1; ring
  · rw [ite_eq_right haa']
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : a 0 ≠ a' 0 := fun h =>
      haa' (funext fun i => by rw [Subsingleton.elim i 0, h])
    by_cases h1 : a 0 = outOfAux b
    · have h2 : a' 0 ≠ outOfAux b := fun h => hne (h1.trans h.symm)
      simp [h1, h2]
    · simp [h1]

/-- Pauli expectations of the `1`-qubit state `ρ_x`: `Tr(X ρ_x) = Tr(Y ρ_x) = 0` and
`Tr(Z ρ_x) = F.acceptProb x` (`main.tex:684-685`). -/
theorem pauliExpect_bqpToLPCCircuit (F : UniformCircuitFamily) (x : List Bool)
    (P : PauliString 1) :
    pauliExpect P (bqpToLPCCircuit F x).preparedState =
      match P 0 with
      | .I => 1
      | .X => 0
      | .Y => 0
      | .Z => (F.acceptProb x : ℂ) := by
  rw [pauliExpect_eq_trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, bqpToLPCCircuit_preparedState_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let e1 : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun b _ => b
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i => by rw [Subsingleton.elim i 0] }
  rw [← Fintype.sum_equiv e1 _ _ fun _ => rfl, Fintype.sum_bool]
  simp only [e1, Equiv.coe_fn_mk, pauliMatrix_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.prod_singleton]
  cases P 0 <;>
    simp only [singlePauliMatrix_I, singlePauliMatrix_X, singlePauliMatrix_Y, singlePauliMatrix_Z,
      pauliX_apply, pauliY_apply, pauliZ_apply, Matrix.one_apply, Bool.not_true, Bool.not_false,
      ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, zero_mul, one_mul, add_zero] <;>
    push_cast <;> ring

/-! ### Proposition 4.6 (`prop:bqp-hard`, `main.tex:665-699`) -/

/-- **Proposition 4.6 (`prop:bqp-hard`, `main.tex:665-699`)**: `LPC` is `BQP`-hard under
deterministic polynomial-time many-one reductions. -/
theorem lpc_bqpHard : BQPHard encLPCInstance LPC := by
  rw [bqpHard_iff]
  intro α encA A hA
  obtain ⟨F, hF⟩ := hA
  have hEnc : ComputableInPolyTime (fun a => encA a) encA encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  refine ⟨fun a => bqpToLPC F (encA a),
    hEnc.trans (polytime_bqpToLPC F),
    fun a ha => ?_, fun a ha => ?_⟩
  · -- YES case: `a ∈ A` implies `F.acceptProb (encA a) ≥ 2 / 3`.
    change a ∈ A at ha
    rw [mem_yes_LPC]
    refine ⟨wellFormed_bqpToLPC F (encA a), fun _ => .Z, ?_, ?_⟩
    · intro heq
      have := congrFun heq 0
      simp [pauliIdentity_apply] at this
    · rw [pauliExpect_bqpToLPCCircuit F (encA a)]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      have hge := (hF a).1 ha
      have hnn : 0 ≤ F.acceptProb (encA a) := F.acceptProb_nonneg (encA a)
      rw [abs_of_nonneg hnn]
      simpa using hge
  · -- NO case: `a ∉ A` implies `F.acceptProb (encA a) ≤ 1 / 3`.
    change a ∉ A at ha
    rw [mem_no_LPC]
    refine ⟨wellFormed_bqpToLPC F (encA a), fun P hP => ?_⟩
    rw [pauliExpect_bqpToLPCCircuit F (encA a)]
    cases hP0 : P 0
    · exfalso
      apply hP
      funext i
      rw [Subsingleton.elim i 0, hP0, pauliIdentity_apply]
    · simp only [norm_zero]; norm_num
    · simp only [norm_zero]; norm_num
    · simp only [Complex.norm_real, Real.norm_eq_abs]
      have hle := (hF a).2 ha
      have hnn : 0 ≤ F.acceptProb (encA a) := F.acceptProb_nonneg (encA a)
      rw [abs_of_nonneg hnn]
      have hrat : ((2 / 3 : ℚ) : ℝ) / 2 = 1 / 3 := by norm_num
      rw [hrat]
      exact hle

end Papers.arxiv_2606_19545
