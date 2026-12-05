module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.UnprovabilityCircuits
public import CslibFrontier.Computability.Complexity.Classes.Constructible
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LogClock
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.TimePolylog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedComplexity
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `PV_1` Circuit Predicates and Krajíček--Oliveira Time Hierarchy (Lemma 3.1)

This module builds on `UnprovabilityCircuits` to provide:

* `evalCircuitBits`, `pvCircuitVal`, `isCircuitCodeOfSize`, `pvIsCircuitSize`, `pvCircBound`,
  `length_encCircuit_le_bound`, and `length_encCircuit_le_log` for canonical `Cslib.Circuits`
  De Morgan circuits inside `PV_1`.
* `advLen` (`⌊n^{2/3}⌋`), `computableInO_advLen_unary`, and `pvAdvLen`.
* `koDiag`, `computableInO_koDiag`, `pvKoDiag`, `IsInDTIMEAdvice`, and `lemma_time_hierarchy`
  (Krajíček--Oliveira Lemma 3.1, `unprovability.tex:31-34`).
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open FirstOrder FirstOrder.Language

/-! ### `PV_1` Circuit Evaluation and Validity Predicates -/

private theorem computableInPolyTime_unaryToNat :
    ComputableInPolyTime (fun n : ℕ => n) encUnary encNat :=
  ComputableInO.unaryToNat.computableInPolyTime
    ⟨fun x => x, by fun_prop, fun n => by simp [encUnary_apply]⟩
    ⟨fun x => x, by fun_prop, fun n => by simp [encUnary_apply]⟩

private theorem computableInPolyTime_binarySucc :
    ComputableInPolyTime (fun n : ℕ => n + 1) encNat encNat :=
  ComputableInPolyTime.binary_add.comp (ComputableInPolyTime.id'.prod (.const 1))

private theorem computableInPolyTime_decodeNatBits :
    ComputableInPolyTime decodeNatBits encBits encNat :=
  computableInO_decodeNatBits.computableInPolyTime
    ⟨fun x => (x + 1) ^ 2, by fun_prop, fun _ => le_rfl⟩
    ⟨fun x => x + 1, by fun_prop, fun _ => le_rfl⟩

private theorem computableInPolyTime_unframeList :
    ComputableInPolyTime unframeList encBits (encList encBits) :=
  computableInO_unframeList.computableInPolyTime
    ⟨fun x => (x + 1) ^ 2, by fun_prop, fun _ => le_rfl⟩
    ⟨fun x => x + 1, by fun_prop, fun _ => le_rfl⟩

private theorem computableInPolyTime_decodeGatesCapped :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => decodeGatesCapped p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) (encList encGate) :=
  computableInO_decodeGatesCapped.computableInPolyTime
    ⟨fun x => (x + 1) ^ 3, by fun_prop, fun p => by
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
      have h2 : p.1.1 + p.1.2 + p.2.length + 1 ≤
          2 * (2 * p.1.1 + 1 + p.1.2) + 1 + p.2.length + 1 := by omega
      exact Nat.pow_le_pow_left h2 3⟩
    ⟨fun x => (x + 1) ^ 2, by fun_prop, fun p => by
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
      have h1 : p.1.1 + p.1.2 + p.2.length + 1 ≤
          2 * (2 * p.1.1 + 1 + p.1.2) + 1 + p.2.length + 1 := by omega
      nlinarith⟩

/-- Total bit-string evaluator for encoded De Morgan circuits `encCircuit 1 ⟨n, C⟩`. -/
@[expose] def evalCircuitBits (cBits x : List Bool) : Bool :=
  let codeBits := dropFrame cBits
  let gates := decodeGatesCapped codeBits.length codeBits.length (unframe codeBits)
  let out := decodeNatBits (unframe (dropFrame codeBits))
  Boolean.evalOutput x gates out

private theorem decodeGatesCapped_encCode {n : ℕ} (C : Circuit Boolean.signature n 1) :
    decodeGatesCapped (encCode C.code).length (encCode C.code).length (encList encGate C.code.1) =
      C.code.1 := by
  have hlen_encCode : (encCode C.code).length =
      2 * (encList encGate C.code.1).length + 1 + (encList encNat C.code.2).length :=
    length_encPair C.code
  have hlen_le : C.code.1.length ≤ (encCode C.code).length := by
    have h1 : C.code.1.length ≤ (encList encGate C.code.1).length := by
      suffices ∀ l : List (Op × List ℕ), l.length ≤ (encList encGate l).length from this _
      intro l; induction l with
      | nil => simp
      | cons g tl ih =>
        rw [encList_cons, List.length_append, length_frame, List.length_cons]; omega
    omega
  have hvalid := (Circuit.isSome_ofCode_iff (σ := Boolean.signature) (n := n) (m := 1)
    (code := C.code)).mp (by rw [Circuit.ofCode_code]; rfl)
  have har : ∀ g ∈ C.code.1, g.2.length = Boolean.signature.Arity g.1 := by
    intro g hg; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg; exact (hvalid.1.getElem j hj).1
  have hw : ∀ g ∈ C.code.1, ∀ w ∈ g.2, (encNat w).length ≤ (encCode C.code).length := by
    intro g hg w hw
    have h1 : (encNat w).length ≤ (encList encNat g.2).length := by
      suffices ∀ l : List ℕ, w ∈ l → (encNat w).length ≤ (encList encNat l).length from this _ hw
      intro l hl; induction l with
      | nil => simp at hl
      | cons a tl ih =>
        rw [encList_cons, List.length_append, length_frame]
        rcases List.mem_cons.mp hl with rfl | hmem
        · omega
        · have := ih hmem; omega
    have h2 : (encList encNat g.2).length ≤ (encGate g).length := by
      have hgLen : (encGate g).length = 2 * (encOp g.1).length + 1 + (encList encNat g.2).length :=
        length_encPair g
      omega
    have h3 : (encGate g).length ≤ (encList encGate C.code.1).length := by
      suffices ∀ l : List (Op × List ℕ), g ∈ l →
          (encGate g).length ≤ (encList encGate l).length from this _ hg
      intro l hl; induction l with
      | nil => simp at hl
      | cons a tl ih =>
        rw [encList_cons, List.length_append, length_frame]
        rcases List.mem_cons.mp hl with rfl | hmem
        · omega
        · have := ih hmem; omega
    omega
  exact decodeGatesCapped_encList hlen_le har hw

theorem evalCircuitBits_encCircuit_evalOutput {n : ℕ} (C : Circuit Boolean.signature n 1)
    (x : List Bool) :
    evalCircuitBits (encCircuit 1 ⟨n, C⟩) x =
      Boolean.evalOutput x C.code.1 (C.outputs 0).toNat := by
  have hdrop : dropFrame (encCircuit 1 ⟨n, C⟩) = encCode C.code :=
    dropFrame_frame_append (encUnary n) (encCode C.code)
  have huf1 : unframe (encCode C.code) = encList encGate C.code.1 :=
    unframe_frame_append (encList encGate C.code.1) (encList encNat C.code.2)
  have hdf1 : dropFrame (encCode C.code) = encList encNat C.code.2 :=
    dropFrame_frame_append (encList encGate C.code.1) (encList encNat C.code.2)
  have hcode2 : C.code.2 = [(C.outputs 0).toNat] := by simp [Circuit.code]
  have huf2 : unframe (encList encNat C.code.2) = encNat (C.outputs 0).toNat := by
    rw [hcode2, encList_cons, encList_nil, List.append_nil]; exact unframe_frame _
  simp only [evalCircuitBits, hdrop, huf1, hdf1, huf2, decodeNatBits_encNat,
    decodeGatesCapped_encCode C]

theorem evalCircuitBits_encCircuit {n : ℕ} (C : Circuit Boolean.signature n 1) (x : List Bool)
    (hx : x.length = n) :
    evalCircuitBits (encCircuit 1 ⟨n, C⟩) x =
      C.eval Boolean.interpretation (BitString.ofList n x) 0 := by
  rw [evalCircuitBits_encCircuit_evalOutput, Circuit.eval_ofList_eq_evalOutput]
  have hcode2 : C.code.2 = [(C.outputs 0).toNat] := by simp [Circuit.code]
  rw [hcode2]
  simp only [Fin.val_zero, List.getD_cons_zero]
  have hpad : (x ++ List.replicate n false).take n = x := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [hpad]

theorem computableInPolyTime_evalCircuitBits :
    ComputableInPolyTime (fun p : List Bool × List Bool => evalCircuitBits p.1 p.2)
      (encPair encBits encBits) encBool := by
  have hc := ComputableInPolyTime.fst encBits encBits
  have hx := ComputableInPolyTime.snd encBits encBits
  have hcb := ComputableInPolyTime.dropFrame.comp hc
  have hlen := ComputableInPolyTime.length_bits.comp hcb
  have hgates := computableInPolyTime_decodeGatesCapped.comp
    ((hlen.prod hlen).prod (ComputableInPolyTime.unframe.comp hcb))
  have hout := computableInPolyTime_decodeNatBits.comp
    (ComputableInPolyTime.unframe.comp (ComputableInPolyTime.dropFrame.comp hcb))
  exact Boolean.computableInPolyTime_evalOutput hx hgates hout

/-- `PV_1` function symbol `CircuitVal(C, x)` evaluating the De Morgan circuit coded by `C` on
the bit string coded by `x`, returning `1` for `true` and `0` for `false`. -/
def pvCircuitVal : PVFunc 0 2 :=
  pvFuncOfPlain (fun v => if evalCircuitBits (codeToBits0 (v 0)) (codeToBits0 (v 1)) then 1 else 0)
    (ComputableInPolyTime.ite'
      (computableInPolyTime_evalCircuitBits.comp
        ((computableInPolyTime_codeToBits0.comp (computableInPolyTime_finVec_apply 0 0)).prod
          (computableInPolyTime_codeToBits0.comp (computableInPolyTime_finVec_apply 0 1))))
      (.const (encOut := encNat) 1) (.const (encOut := encNat) 0))

theorem pvCircuitVal_fn (C x : ℕ) :
    pvCircuitVal.fn ![C, x] = if evalCircuitBits (codeToBits0 C) (codeToBits0 x) then 1 else 0 :=
  pvFuncOfPlain_fn _ _ ![C, x]

/-- Decidable check that `bs` is the canonical `encCircuit 1` encoding of a valid De Morgan circuit
on `n` inputs of size at most `s`. -/
def isCircuitCodeOfSize (n s : ℕ) (bs : List Bool) : Bool :=
  let codeBits := dropFrame bs
  let gates := decodeGatesCapped codeBits.length codeBits.length (unframe codeBits)
  let outs := (unframeList (dropFrame codeBits)).map decodeNatBits
  decide (gates.length ≤ s) &&
  decide (Program.IsCodeFrom Boolean.signature n 0 gates) &&
  decide (outs.length = 1) &&
  decide (outs.getD 0 0 < n + gates.length) &&
  decide (bs = encPair encUnary encCode (n, (gates, outs)))

theorem isCircuitCodeOfSize_eq_true_iff {n s : ℕ} {bs : List Bool} :
    isCircuitCodeOfSize n s bs = true ↔
      ∃ C : Circuit Boolean.signature n 1, C.size ≤ s ∧ bs = encCircuit 1 ⟨n, C⟩ := by
  constructor
  · intro h
    unfold isCircuitCodeOfSize at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hlen, hprog⟩, hout_len⟩, hout_lt⟩, hbs_eq⟩
    set codeBits := dropFrame bs
    set gates := decodeGatesCapped codeBits.length codeBits.length (unframe codeBits)
    set outs := (unframeList (dropFrame codeBits)).map decodeNatBits
    have hmem_out : ∀ i ∈ outs, i < n + gates.length := by
      cases ho : outs with
      | nil => simp [ho] at hout_len
      | cons o tl =>
        cases tl with
        | nil =>
          intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          subst hi
          simpa [ho] using hout_lt
        | cons _ _ => simp [ho] at hout_len
    have hsome : (Circuit.ofCode (σ := Boolean.signature) n 1 (gates, outs)).isSome :=
      Circuit.isSome_ofCode_iff.mpr ⟨hprog, hout_len, hmem_out⟩
    obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hsome
    have hCcode : C.code = (gates, outs) := Circuit.code_of_ofCode_eq_some hC
    refine ⟨C, ?_, ?_⟩
    · have : C.size = gates.length := by rw [← Circuit.length_code_fst C, hCcode]
      omega
    · rw [hbs_eq, encCircuit_apply, hCcode]
  · rintro ⟨C, hsz, rfl⟩
    unfold isCircuitCodeOfSize
    have hdrop : dropFrame (encCircuit 1 ⟨n, C⟩) = encCode C.code :=
      dropFrame_frame_append (encUnary n) (encCode C.code)
    have huf1 : unframe (encCode C.code) = encList encGate C.code.1 :=
      unframe_frame_append (encList encGate C.code.1) (encList encNat C.code.2)
    have hdf1 : dropFrame (encCode C.code) = encList encNat C.code.2 :=
      dropFrame_frame_append (encList encGate C.code.1) (encList encNat C.code.2)
    have hvalid := (Circuit.isSome_ofCode_iff (σ := Boolean.signature) (n := n) (m := 1)
      (code := C.code)).mp (by rw [Circuit.ofCode_code]; rfl)
    have hgates_eq := decodeGatesCapped_encCode C
    have houts_eq : (unframeList (encList encNat C.code.2)).map decodeNatBits = C.code.2 := by
      rw [unframeList_encList, List.map_map]
      conv_rhs => rw [← List.map_id C.code.2]
      exact List.map_congr_left fun w _ => decodeNatBits_encNat w
    simp only [hdrop, huf1, hdf1, hgates_eq, houts_eq, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨by rwa [Circuit.length_code_fst], hvalid.1⟩, hvalid.2.1⟩, ?_⟩, rfl⟩
    have hmem : C.code.2.getD 0 0 ∈ C.code.2 := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    exact hvalid.2.2 _ hmem

/-- Upper bound on the bit-string length of `encCircuit 1 ⟨n, C⟩` when `C.size ≤ s`. -/
def circEncLenBound (n s : ℕ) : ℕ :=
  2 * n + 2 + 2 * (s * (8 * (n + s + 1) + 33)) + 2 * (n + s + 1) + 4

theorem length_encCircuit_le_bound {n s : ℕ} (C : Circuit Boolean.signature n 1)
    (hsz : C.size ≤ s) :
    (encCircuit 1 ⟨n, C⟩).length ≤ circEncLenBound n s := by
  have hvalid := (Circuit.isSome_ofCode_iff (σ := Boolean.signature) (n := n) (m := 1)
    (code := C.code)).mp (by rw [Circuit.ofCode_code]; rfl)
  have hwire_len : ∀ w : ℕ, w < n + C.size → (encNat w).length ≤ n + s + 1 := by
    intro w hw
    have h1 := Universal.length_encNat_le w
    omega
  have hgate_len : ∀ g ∈ C.code.1, (encGate g).length ≤ 4 * (n + s + 1) + 16 := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    have ⟨har, hlt⟩ := hvalid.1.getElem j hj
    have hop : (encOp C.code.1[j].1).length ≤ 4 := by
      cases C.code.1[j].1 with | const b => cases b <;> decide | _ => decide
    have hargs : (encList encNat C.code.1[j].2).length ≤ 2 * (2 * (n + s + 1) + 1) := by
      have har2 : C.code.1[j].2.length ≤ 2 := by
        rw [har]; cases C.code.1[j].1 with | const b => cases b <;> decide | _ => decide
      have hall : ∀ w ∈ C.code.1[j].2, (encNat w).length ≤ n + s + 1 := fun w hw =>
        hwire_len w (by have := hlt w hw; rw [Circuit.length_code_fst] at hj; omega)
      cases hl : C.code.1[j].2 with
      | nil => simp
      | cons a tl =>
        cases tl with
        | nil =>
          have ha := hall a (by simp [hl])
          rw [encList_cons, encList_nil, List.append_nil, length_frame]; omega
        | cons b tl' =>
          cases tl' with
          | nil =>
            have ha := hall a (by simp [hl])
            have hb := hall b (by simp [hl])
            rw [encList_cons, encList_cons, encList_nil, List.append_nil, List.length_append,
              length_frame, length_frame]; omega
          | cons _ _ => simp [hl] at har2
    have hgLen : (encGate C.code.1[j]).length =
        2 * (encOp C.code.1[j].1).length + 1 + (encList encNat C.code.1[j].2).length :=
      length_encPair C.code.1[j]
    omega
  have hgates_len : (encList encGate C.code.1).length ≤ s * (8 * (n + s + 1) + 33) := by
    suffices ∀ l : List (Op × List ℕ), (∀ g ∈ l, (encGate g).length ≤ 4 * (n + s + 1) + 16) →
        (encList encGate l).length ≤ l.length * (8 * (n + s + 1) + 33) by
      have h1 := this C.code.1 hgate_len
      rw [Circuit.length_code_fst] at h1
      exact h1.trans (Nat.mul_le_mul_right _ hsz)
    intro l hl
    induction l with
    | nil => simp
    | cons g tl ih =>
      rw [encList_cons, List.length_append, length_frame, List.length_cons]
      have hg := hl g (List.mem_cons_self ..)
      have htl := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      nlinarith
  have hout_len : (encList encNat C.code.2).length ≤ 2 * (n + s + 1) + 1 := by
    have hcode2 : C.code.2 = [(C.outputs 0).toNat] := by simp [Circuit.code]
    rw [hcode2, encList_cons, encList_nil, List.append_nil, length_frame]
    have hlt := hwire_len (C.outputs 0).toNat (Wire.toNat_lt _)
    omega
  have hcLen : (encCode C.code).length =
      2 * (encList encGate C.code.1).length + 1 + (encList encNat C.code.2).length :=
    length_encPair C.code
  have hlen_eq : (encCircuit 1 ⟨n, C⟩).length = 2 * n + 1 + (encCode C.code).length := by
    rw [encCircuit_apply, length_encPair, encUnary_apply, List.length_replicate]
  simp only [circEncLenBound]
  omega

/-- Tighter `O(m + s * log(m + s + 1))` bound on the bit-string length of `encCircuit 1 ⟨m, C⟩`. -/
theorem length_encCircuit_le_log {m s : ℕ} (C : Circuit Boolean.signature m 1) (hsz : C.size ≤ s) :
    (encCircuit 1 ⟨m, C⟩).length ≤
      2 * m + 2 + 2 * (s * (8 * (m + s).size + 33)) + 2 * (m + s).size + 4 := by
  have hvalid := (Circuit.isSome_ofCode_iff (σ := Boolean.signature) (n := m) (m := 1)
    (code := C.code)).mp (by rw [Circuit.ofCode_code]; rfl)
  have hwire_len : ∀ w : ℕ, w < m + C.size → (encNat w).length ≤ (m + s).size := by
    intro w hw
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le_size (by omega)
  have hgate_len : ∀ g ∈ C.code.1, (encGate g).length ≤ 4 * (m + s).size + 16 := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    have ⟨har, hlt⟩ := hvalid.1.getElem j hj
    have hop : (encOp C.code.1[j].1).length ≤ 4 := by
      cases C.code.1[j].1 with | const b => cases b <;> decide | _ => decide
    have hargs : (encList encNat C.code.1[j].2).length ≤ 2 * (2 * (m + s).size + 1) := by
      have har2 : C.code.1[j].2.length ≤ 2 := by
        rw [har]; cases C.code.1[j].1 with | const b => cases b <;> decide | _ => decide
      have hall : ∀ w ∈ C.code.1[j].2, (encNat w).length ≤ (m + s).size := fun w hw =>
        hwire_len w (by have := hlt w hw; rw [Circuit.length_code_fst] at hj; omega)
      cases hl : C.code.1[j].2 with
      | nil => simp
      | cons a tl =>
        cases tl with
        | nil =>
          have ha := hall a (by simp [hl])
          rw [encList_cons, encList_nil, List.append_nil, length_frame]; omega
        | cons b tl' =>
          cases tl' with
          | nil =>
            have ha := hall a (by simp [hl])
            have hb := hall b (by simp [hl])
            rw [encList_cons, encList_cons, encList_nil, List.append_nil, List.length_append,
              length_frame, length_frame]; omega
          | cons _ _ => simp [hl] at har2
    have hgLen : (encGate C.code.1[j]).length =
        2 * (encOp C.code.1[j].1).length + 1 + (encList encNat C.code.1[j].2).length :=
      length_encPair C.code.1[j]
    omega
  have hgates_len : (encList encGate C.code.1).length ≤ s * (8 * (m + s).size + 33) := by
    suffices ∀ l : List (Op × List ℕ), (∀ g ∈ l, (encGate g).length ≤ 4 * (m + s).size + 16) →
        (encList encGate l).length ≤ l.length * (8 * (m + s).size + 33) by
      have h1 := this C.code.1 hgate_len
      rw [Circuit.length_code_fst] at h1
      exact h1.trans (Nat.mul_le_mul_right _ hsz)
    intro l hl
    induction l with
    | nil => simp
    | cons g tl ih =>
      rw [encList_cons, List.length_append, length_frame, List.length_cons]
      have hg := hl g (List.mem_cons_self ..)
      have htl := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      nlinarith
  have hout_len : (encList encNat C.code.2).length ≤ 2 * (m + s).size + 1 := by
    have hcode2 : C.code.2 = [(C.outputs 0).toNat] := by simp [Circuit.code]
    rw [hcode2, encList_cons, encList_nil, List.append_nil, length_frame]
    have hlt := hwire_len (C.outputs 0).toNat (Wire.toNat_lt _)
    omega
  have hcLen : (encCode C.code).length =
      2 * (encList encGate C.code.1).length + 1 + (encList encNat C.code.2).length :=
    length_encPair C.code
  have hlen_eq : (encCircuit 1 ⟨m, C⟩).length = 2 * m + 1 + (encCode C.code).length := by
    rw [encCircuit_apply, length_encPair, encUnary_apply, List.length_replicate]
  omega

private theorem computableInPolyTime_boolAnd :
    ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2) (encPair encBool encBool) encBool :=
  ComputableInPolyTime.of_finite _

private theorem computableInPolyTime_boolOr :
    ComputableInPolyTime (fun p : Bool × Bool => p.1 || p.2) (encPair encBool encBool) encBool :=
  ComputableInPolyTime.of_finite _

private theorem computableInPolyTime_isCodeFrom :
    ComputableInPolyTime (fun p : ℕ × List (Op × List ℕ) =>
        decide (Program.IsCodeFrom Boolean.signature p.1 0 p.2))
      (encPair encUnary (encList encGate)) encBool := by
  let step : (ℕ × Bool) → (Op × List ℕ) → ℕ × Bool := fun st g =>
    let arOk := match g.1 with
      | .const _ => g.2.isEmpty
      | .not => !g.2.isEmpty && g.2.tail.isEmpty
      | .and | .or => !g.2.isEmpty && !g.2.tail.isEmpty && g.2.tail.tail.isEmpty
    let w0Ok := g.2.isEmpty || decide (g.2.headD 0 < st.1)
    let w1Ok := g.2.tail.isEmpty || decide (g.2.tail.headD 0 < st.1)
    (st.1 + 1, st.2 && arOk && w0Ok && w1Ok)
  have hfold_iff : ∀ (n k : ℕ) (ok : Bool) (gs : List (Op × List ℕ)),
      (gs.foldl step (n + k, ok)).2 = true ↔
        ok = true ∧ Program.IsCodeFrom Boolean.signature n k gs := by
    intro n k ok gs
    induction gs generalizing k ok with
    | nil =>
      rw [List.foldl_nil]
      exact ⟨fun h => ⟨h, Program.isCodeFrom_nil k⟩, fun h => h.1⟩
    | cons g tl ih =>
      simp only [List.foldl_cons, step]
      have heq : n + k + 1 = n + (k + 1) := by omega
      rw [heq, ih (k + 1)]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      rw [Program.isCodeFrom_cons]
      have hloc : ((match g.1 with
            | .const _ => g.2.isEmpty
            | .not => !g.2.isEmpty && g.2.tail.isEmpty
            | .and | .or => !g.2.isEmpty && !g.2.tail.isEmpty && g.2.tail.tail.isEmpty) = true ∧
          (g.2.isEmpty = true ∨ g.2.headD 0 < n + k) ∧
          (g.2.tail.isEmpty = true ∨ g.2.tail.headD 0 < n + k)) ↔
          (g.2.length = Boolean.signature.Arity g.1 ∧ ∀ i ∈ g.2, i < n + k) := by
        cases h1 : g.1 <;> cases h2 : g.2 with
        | nil => simp
        | cons a tl1 =>
          cases tl1 with
          | nil => simp
          | cons b tl2 =>
            cases tl2 <;> simp
      tauto
  have hstep : ComputableInPolyTime (fun q : (ℕ × Bool) × (Op × List ℕ) => step q.1 q.2)
      (encPair (encPair encNat encBool) encGate) (encPair encNat encBool) := by
    have hidx := (ComputableInPolyTime.fst encNat encBool).comp
      (ComputableInPolyTime.fst (encPair encNat encBool) encGate)
    have hok := (ComputableInPolyTime.snd encNat encBool).comp
      (ComputableInPolyTime.fst (encPair encNat encBool) encGate)
    have hg := ComputableInPolyTime.snd (encPair encNat encBool) encGate
    have hop := (ComputableInPolyTime.fst encOp (encList encNat)).comp hg
    have hargs := (ComputableInPolyTime.snd encOp (encList encNat)).comp hg
    have htl1 := (ComputableInPolyTime.listTail encNat).comp hargs
    have htl2 := (ComputableInPolyTime.listTail encNat).comp htl1
    have he0 := (ComputableInPolyTime.listIsEmpty' encNat).comp hargs
    have he1 := (ComputableInPolyTime.listIsEmpty' encNat).comp htl1
    have he2 := (ComputableInPolyTime.listIsEmpty' encNat).comp htl2
    have hnot0 := ComputableInPolyTime.bool_not.comp he0
    have hnot1 := ComputableInPolyTime.bool_not.comp he1
    have har_c := he0
    have har_n := computableInPolyTime_boolAnd.comp (hnot0.prod he1)
    have har_b := computableInPolyTime_boolAnd.comp
      ((computableInPolyTime_boolAnd.comp (hnot0.prod hnot1)).prod he2)
    have harOk := ComputableInPolyTime.finite_cases (tagEncoding := encOp)
      (branch := fun op (q : (ℕ × Bool) × (Op × List ℕ)) =>
        match op with
        | .const _ => q.2.2.isEmpty
        | .not => !q.2.2.isEmpty && q.2.2.tail.isEmpty
        | .and | .or => !q.2.2.isEmpty && !q.2.2.tail.isEmpty && q.2.2.tail.tail.isEmpty)
      hop fun op =>
      match op with
      | .const _ => har_c.of_enc_eq fun _ => rfl
      | .not => har_n.of_enc_eq fun _ => rfl
      | .and | .or => har_b.of_enc_eq fun _ => rfl
    have hw0 := (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hargs
    have hw1 := (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp htl1
    have hw0Ok := computableInPolyTime_boolOr.comp
      (he0.prod (ComputableInPolyTime.binary_lt.comp (hw0.prod hidx)))
    have hw1Ok := computableInPolyTime_boolOr.comp
      (he1.prod (ComputableInPolyTime.binary_lt.comp (hw1.prod hidx)))
    have hnext := computableInPolyTime_binarySucc.comp hidx
    have hok' := computableInPolyTime_boolAnd.comp
      ((computableInPolyTime_boolAnd.comp
        ((computableInPolyTime_boolAnd.comp (hok.prod harOk)).prod hw0Ok)).prod hw1Ok)
    exact (hnext.prod hok').of_enc_eq fun q => by
      rcases q with ⟨⟨idx, ok⟩, ⟨op, args⟩⟩
      simp only [step, Function.comp_apply]
  have hinit : ComputableInPolyTime (fun p : ℕ × List (Op × List ℕ) => (p.1, true))
      (encPair encUnary (encList encGate)) (encPair encNat encBool) :=
    (computableInPolyTime_unaryToNat.comp
      (ComputableInPolyTime.fst encUnary (encList encGate))).prod (.const true)
  have hfold := ComputableInPolyTime.foldl_of_bounded_growth
    (ComputableInPolyTime.snd encUnary (encList encGate)) hinit hstep (growth := 4)
    (fun st g => by
      simp only [step, length_encPair, encBool_apply, List.length_singleton]
      have hsucc : (encNat (st.1 + 1)).length ≤ (encNat st.1).length + 1 := by
        simp only [encNat_apply, Nat.size_eq_bits_len]
        rw [Nat.size_le]
        have := Nat.lt_size_self st.1
        have := Nat.one_le_two_pow (n := st.1.size)
        rw [pow_succ]; omega
      omega)
  exact ((ComputableInPolyTime.snd encNat encBool).comp hfold).of_enc_eq fun p => by
    simp only [Function.comp_apply, encBool_apply, List.cons.injEq, and_true]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    simpa using (hfold_iff p.1 0 true p.2).symm

theorem computableInPolyTime_isCircuitCodeOfSize :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => isCircuitCodeOfSize p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) encBool := by
  have hn := (ComputableInPolyTime.fst encUnary encUnary).comp
    (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits)
  have hs := (ComputableInPolyTime.snd encUnary encUnary).comp
    (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits)
  have hbs := ComputableInPolyTime.snd (encPair encUnary encUnary) encBits
  have hcb := ComputableInPolyTime.dropFrame.comp hbs
  have hlen := ComputableInPolyTime.length_bits.comp hcb
  have hgates := computableInPolyTime_decodeGatesCapped.comp
    ((hlen.prod hlen).prod (ComputableInPolyTime.unframe.comp hcb))
  have hrawOuts := computableInPolyTime_unframeList.comp
    (ComputableInPolyTime.dropFrame.comp hcb)
  have houts := (ComputableInPolyTime.map computableInPolyTime_decodeNatBits).comp hrawOuts
  have hgLen := (ComputableInPolyTime.length_list encGate).comp hgates
  have hoLen := (ComputableInPolyTime.length_list encNat).comp houts
  have hc1 := ComputableInPolyTime.unary_le.comp (hgLen.prod hs)
  have hc2 := computableInPolyTime_isCodeFrom.comp (hn.prod hgates)
  have hc3 := ComputableInPolyTime.decide_eq' hoLen (.const 1)
  have hout0 := (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp houts
  have hsum := computableInPolyTime_unaryToNat.comp
    (ComputableInPolyTime.unary_add.comp (hn.prod hgLen))
  have hc4 := ComputableInPolyTime.binary_lt.comp (hout0.prod hsum)
  have hreenc : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool =>
        let cb := dropFrame p.2
        let gs := decodeGatesCapped cb.length cb.length (unframe cb)
        let os := (unframeList (dropFrame cb)).map decodeNatBits
        encPair encUnary encCode (p.1.1, (gs, os)))
      (encPair (encPair encUnary encUnary) encBits) encBits :=
    (ComputableInPolyTime.of_eq (encIn := encPair encUnary encCode) (encOut := encBits)
      fun _ => rfl).comp (hn.prod (hgates.prod houts))
  have hc5 := ComputableInPolyTime.decide_eq' hbs hreenc
  have hall := computableInPolyTime_boolAnd.comp
    ((computableInPolyTime_boolAnd.comp
      ((computableInPolyTime_boolAnd.comp
        ((computableInPolyTime_boolAnd.comp (hc1.prod hc2)).prod hc3)).prod hc4)).prod hc5)
  exact hall.of_enc_eq fun p => by
    simp only [isCircuitCodeOfSize, Function.comp_apply, encBool_apply, List.cons.injEq, and_true]
    congr 1; congr 1
    cases (unframeList (dropFrame (dropFrame p.2))).map decodeNatBits <;> rfl

private theorem computableInPolyTime_pvIsCircuitSize (c k : ℕ) :
    ComputableInPolyTime
      (fun v : Fin 2 → ℕ =>
        if isCircuitCodeOfSize (v 0).size (c * (v 0).size ^ k) (codeToBits0 (v 1)) then 1 else 0)
      (encFinVec encNat 2) encNat := by
  have hn : ComputableInPolyTime (fun v : Fin 2 → ℕ => (v 0).size)
      (encFinVec encNat 2) encUnary :=
    ComputableInPolyTime.binary_size.comp
      (computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 0)
  have hs' : ComputableInPolyTime (fun v : Fin 2 → ℕ => c * (v 0).size ^ k)
      (encFinVec encNat 2) encUnary :=
    ((ComputableInPolyTime.unary_eval (Polynomial.C c * Polynomial.X ^ k)).comp hn).of_enc_eq
      fun v => by simp [Polynomial.eval_mul, Polynomial.eval_pow]
  have hbs : ComputableInPolyTime (fun v : Fin 2 → ℕ => codeToBits0 (v 1))
      (encFinVec encNat 2) encBits :=
    computableInPolyTime_codeToBits0.comp
      (computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 1)
  have hcond : ComputableInPolyTime
      (fun v : Fin 2 → ℕ =>
        isCircuitCodeOfSize (v 0).size (c * (v 0).size ^ k) (codeToBits0 (v 1)))
      (encFinVec encNat 2) encBool :=
    (computableInPolyTime_isCircuitCodeOfSize.comp ((hn.prod hs').prod hbs)).of_enc_eq
      fun _ => rfl
  exact (ComputableInPolyTime.ite' hcond (.const (encOut := encNat) 1)
    (.const (encOut := encNat) 0)).of_enc_eq fun _ => rfl

/-- `PV_1` predicate `pvIsCircuitSize c k (1^(n), C)` returning `1` iff `codeToBits0 C` is the
canonical encoding `encCircuit 1 ⟨|1^(n)|, circ⟩` of a De Morgan circuit of size `≤ c * |1^(n)|^k`.
-/
def pvIsCircuitSize (c k : ℕ) : PVFunc 0 2 :=
  pvFuncOfPlain
    (fun v => if isCircuitCodeOfSize (v 0).size (c * (v 0).size ^ k) (codeToBits0 (v 1)) then 1
      else 0)
    (computableInPolyTime_pvIsCircuitSize c k)

theorem pvIsCircuitSize_fn (c k u C : ℕ) :
    (pvIsCircuitSize c k).fn ![u, C] =
      if isCircuitCodeOfSize u.size (c * u.size ^ k) (codeToBits0 C) then 1 else 0 :=
  pvFuncOfPlain_fn _ _ ![u, C]

/-- `PV_1` upper bound `2 ^ (circEncLenBound |u| (c * |u|^k) + 1)` on valid circuit codes. -/
def pvCircBound (c k : ℕ) : PVFunc 0 1 :=
  pvFuncOfPlain (fun v => 2 ^ (circEncLenBound (v 0).size (c * (v 0).size ^ k) + 1)) (by
    let p : Polynomial ℕ :=
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 +
      Polynomial.C 2 * ((Polynomial.C c * Polynomial.X ^ k) *
        (Polynomial.C 8 * (Polynomial.X + Polynomial.C c * Polynomial.X ^ k + Polynomial.C 1) +
          Polynomial.C 33)) +
      Polynomial.C 2 * (Polynomial.X + Polynomial.C c * Polynomial.X ^ k + Polynomial.C 1) +
      Polynomial.C 5
    have hn := ComputableInPolyTime.binary_size.comp
      (computableInPolyTime_finVec_apply (enc := encNat) (k := 1) 0 0)
    have hp := (ComputableInPolyTime.unary_eval p).comp hn
    have hpow := ComputableInPolyTime.binary_two_pow.comp hp
    exact hpow.of_enc_eq fun v => by
      simp only [p, Function.comp_apply, circEncLenBound, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow])

theorem pvCircBound_fn (c k u : ℕ) :
    (pvCircBound c k).fn ![u] = 2 ^ (circEncLenBound u.size (c * u.size ^ k) + 1) :=
  pvFuncOfPlain_fn _ _ ![u]

/-- `PV_1` function symbol computing `(codeToBits0 x).length`. -/
def pvCodeBitsLen : PVFunc 0 1 :=
  pvFuncOfPlain (fun v => (codeToBits0 (v 0)).length)
    (computableInPolyTime_unaryToNat.comp
      (ComputableInPolyTime.length_bits.comp
        (computableInPolyTime_codeToBits0.comp
          (computableInPolyTime_finVec_apply (enc := encNat) (k := 1) 0 0))))

theorem pvCodeBitsLen_fn (x : ℕ) : pvCodeBitsLen.fn ![x] = (codeToBits0 x).length :=
  pvFuncOfPlain_fn _ _ ![x]

/-- `PV_1` constant symbol for any standard natural number `c : ℕ`. -/
def pvConstNat (c : ℕ) : PVFunc 0 0 :=
  pvFuncOfPlain (fun _ => c) (.const c)

theorem pvConstNat_fn (c : ℕ) : (pvConstNat c).fn ![] = c := pvFuncOfPlain_fn _ _ ![]

/-- `PV_1` upper bound `2 ^ (|u| + 1)` on bit strings of length `|u|`. -/
def pvBitsOfLenBound : PVFunc 0 1 :=
  pvFuncOfPlain (fun v => 2 ^ ((v 0).size + 1))
    (ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.binary_size.comp
          (computableInPolyTime_finVec_apply (enc := encNat) (k := 1) 0 0)).prod (.const 1))))

theorem pvBitsOfLenBound_fn (u : ℕ) : pvBitsOfLenBound.fn ![u] = 2 ^ (u.size + 1) :=
  pvFuncOfPlain_fn _ _ ![u]

/-! ### Advice Length `⌊n^{2/3}⌋` and KO17 Lemma 3.1 (`lemma_time_hierarchy`) -/

/-- Exact integer `⌊n^{2/3}⌋`: the largest `a ≤ n` with `a^3 ≤ n^2`. -/
def advLen (n : ℕ) : ℕ := Nat.findGreatest (fun a => a ^ 3 ≤ n ^ 2) n

theorem advLen_le (n : ℕ) : advLen n ≤ n := Nat.findGreatest_le n

theorem advLen_cube_le (n : ℕ) : (advLen n) ^ 3 ≤ n ^ 2 :=
  Nat.findGreatest_spec (P := fun a => a ^ 3 ≤ n ^ 2) (m := 0) (Nat.zero_le n) (by norm_num)

theorem lt_succ_advLen_cube {n : ℕ} (hn : 1 ≤ n) : n ^ 2 < (advLen n + 1) ^ 3 := by
  by_contra hle
  push Not at hle
  have hle_n : advLen n + 1 ≤ n := by
    by_contra hgt
    have hge : n ≤ advLen n := by omega
    have hcube : (n + 1) ^ 3 ≤ (advLen n + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have : n ^ 2 < (n + 1) ^ 3 := by nlinarith
    omega
  have := Nat.le_findGreatest (P := fun a => a ^ 3 ≤ n ^ 2) hle_n hle
  change advLen n + 1 ≤ advLen n at this
  omega

theorem advLen_le_of_cube_gt {n m : ℕ} (h : n ^ 2 < (m + 1) ^ 3) : advLen n ≤ m := by
  by_contra hgt
  have h1 : m + 1 ≤ advLen n := by omega
  have h2 : (m + 1) ^ 3 ≤ (advLen n) ^ 3 := Nat.pow_le_pow_left h1 3
  have h3 := advLen_cube_le n
  omega

theorem advLen_foldl_eq (x : List Bool) :
    (x.foldl (fun (st : ℕ × ℕ) _ =>
      let k := st.1 + 1
      if k ^ 3 ≤ x.length ^ 2 then (k, k) else (k, st.2)) (0, 0)).2 = advLen x.length := by
  suffices ∀ (n : ℕ) (l : List Bool) (k b : ℕ), b ≤ k →
      (∀ j ≤ k, j ^ 3 ≤ n ^ 2 ↔ j ≤ b) →
      (l.foldl (fun (st : ℕ × ℕ) _ =>
        let k' := st.1 + 1
        if k' ^ 3 ≤ n ^ 2 then (k', k') else (k', st.2)) (k, b)).2 =
        Nat.findGreatest (fun a => a ^ 3 ≤ n ^ 2) (k + l.length) by
    simpa [advLen] using this x.length x 0 0 le_rfl (by
      intro j hj
      have h0 : j = 0 := by omega
      subst h0
      simp)
  intro n l
  induction l with
  | nil =>
    intro k b hbk hiff
    simp only [List.foldl_nil, List.length_nil, Nat.add_zero]
    symm
    exact le_antisymm
      ((hiff _ (Nat.findGreatest_le k)).mp
        (Nat.findGreatest_spec (P := fun a => a ^ 3 ≤ n ^ 2) (m := 0) (Nat.zero_le k)
          (by norm_num)))
      (Nat.le_findGreatest hbk ((hiff b hbk).mpr le_rfl))
  | cons _ tl ih =>
    intro k b hbk hiff
    simp only [List.foldl_cons, List.length_cons]
    have hstep : k + (tl.length + 1) = (k + 1) + tl.length := by omega
    rw [hstep]
    split_ifs with hcube
    · exact ih (k + 1) (k + 1) le_rfl (fun j hj => by
        refine ⟨fun _ => hj, fun hj' => (Nat.pow_le_pow_left hj' 3).trans hcube⟩)
    · exact ih (k + 1) b (by omega) (fun j hj => by
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact ⟨fun h => absurd h hcube, fun h => by omega⟩
        · exact hiff j (by omega))

/-- Computing `advLen x.length` in unary takes `O((x.length + 1)^2)` time and `O(x.length + 1)`
space. -/
theorem computableInO_advLen_unary :
    ComputableInO (fun x : List Bool => advLen x.length) encBits encUnary
      (fun x => (x.length + 1) ^ 2) (fun x => x.length + 1) := by
  have htest_poly : ComputableInPolyTime
      (fun p : ℕ × ℕ => decide ((p.1 + 1) ^ 3 ≤ p.2 ^ 2))
      (encPair encNat encNat) encBool := by
    have ha := computableInPolyTime_binarySucc.comp (ComputableInPolyTime.fst encNat encNat)
    have hb := ComputableInPolyTime.snd encNat encNat
    have ha3 := ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.binary_mul.comp (ha.prod ha)).prod ha)
    have hb2 := ComputableInPolyTime.binary_mul.comp (hb.prod hb)
    exact (ComputableInPolyTime.binary_le.comp (ha3.prod hb2)).of_enc_eq fun p => by
      simp [pow_succ, pow_zero]
  obtain ⟨e, he⟩ := exists_computableInO_pow_of_polyTime htest_poly
  let step : ℕ → ℕ × ℕ → Bool → ℕ × ℕ := fun n st _ =>
    let k := st.1 + 1
    if k ^ 3 ≤ n ^ 2 then (k, k) else (k, st.2)
  have hstep : ComputableInO (fun q : (ℕ × (ℕ × ℕ)) × Bool => step q.1.1 q.1.2 q.2)
      (encPair (encPair encNat (encPair encNat encNat)) encBool) (encPair encNat encNat)
      (fun q => ((encNat q.1.2.1).length + (encNat q.1.1).length + (encNat q.1.2.2).length + 1) ^
          max e 2)
      (fun q => ((encNat q.1.2.1).length + (encNat q.1.1).length + (encNat q.1.2.2).length + 1) ^
          max e 2) := by
    have hpar := (ComputableInO.fst encNat (encPair encNat encNat)).comp_linear
      (ComputableInO.fst (encPair encNat (encPair encNat encNat)) encBool)
    have hst := (ComputableInO.snd encNat (encPair encNat encNat)).comp_linear
      (ComputableInO.fst (encPair encNat (encPair encNat encNat)) encBool)
    have hk := (ComputableInO.fst encNat encNat).comp_linear hst
    have hb := (ComputableInO.snd encNat encNat).comp_linear hst
    have hk1 := ComputableInO.natSucc.comp' hk
    have hcond := he.comp' (hk.prod hpar)
    have h := hcond.ite (hk1.prod hk1) (hk1.prod hb)
    refine (h.of_enc_eq fun q => by simp [step]).mono (64 * 2 ^ e + 64)
      (fun q => ?_) (fun q => ?_)
    all_goals
    · set S := (encNat q.1.2.1).length + (encNat q.1.1).length + (encNat q.1.2.2).length + 1
      have hS1 : 1 ≤ S := by omega
      have hpow1 : (2 * (encNat q.1.2.1).length + 1 + (encNat q.1.1).length + 1) ^ e ≤
          2 ^ e * S ^ max e 2 := by
        calc (2 * (encNat q.1.2.1).length + 1 + (encNat q.1.1).length + 1) ^ e
            ≤ (2 * S) ^ e := Nat.pow_le_pow_left (by omega) e
          _ = 2 ^ e * S ^ e := mul_pow 2 S e
          _ ≤ 2 ^ e * S ^ max e 2 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (le_max_left e 2))
      have hpow2 : S ^ 2 ≤ S ^ max e 2 := Nat.pow_le_pow_right hS1 (le_max_right e 2)
      have hpowS : S ≤ S ^ 2 := by nlinarith
      have h2e : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      have hM : (64 * 2 ^ e + 64) * (S ^ max e 2 + 1) =
          64 * (2 ^ e * S ^ max e 2) + 64 * 2 ^ e + 64 * S ^ max e 2 + 64 := by ring
      have hS_pow : 1 ≤ S ^ max e 2 := Nat.one_le_pow _ _ hS1
      have h2e_le : 2 ^ e ≤ 2 ^ e * S ^ max e 2 := Nat.le_mul_of_pos_right _ hS_pow
      have hsucc : (encNat (q.1.2.1 + 1)).length ≤ (encNat q.1.2.1).length + 1 := by
        simp only [encNat_apply, Nat.size_eq_bits_len]
        rw [Nat.size_le]
        have := Nat.lt_size_self q.1.2.1
        have := Nat.one_le_two_pow (n := q.1.2.1.size)
        rw [pow_succ]; omega
      have hsq_k : ((encNat q.1.2.1).length + 1) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by omega) 2
      dsimp only [Function.comp_apply]
      simp only [length_encPair, encBool_apply, List.length_singleton]
      split_ifs <;> omega
  have hinv : ∀ (x : List Bool) (i : ℕ), i ≤ x.length →
      let st := (x.take i).foldl (step x.length) (0, 0)
      st.1 = i ∧ st.2 ≤ i := by
    intro x i hi
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [List.take_succ_eq_append_getElem (by omega), List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      set st := (x.take i).foldl (step x.length) (0, 0)
      change (step x.length st x[i]).1 = i + 1 ∧ (step x.length st x[i]).2 ≤ i + 1
      dsimp only [step]
      rw [h1]
      split_ifs <;> exact ⟨rfl, by omega⟩
  obtain ⟨C2, hC2⟩ := exists_pow_length_encNat_le (max e 2)
  let K := 3 ^ max e 2 * C2 + 16
  have hfold := ComputableInO.foldlWith (encIn := encBits) (encP := encNat) (encA := encBool)
    (encL := encBits) (encB := encPair encNat encNat)
    (par := fun x : List Bool => x.length) (list := fun x => x) (init := fun _ => (0, 0))
    (step := step) ComputableInO.lengthNat ComputableInO.id' (.const (0, 0)) hstep
    (R := fun x => K * (x.length + 1))
    (Q := fun x => K * (x.length + 1))
    (B := fun x => 3 * (encNat x.length).length + 2)
    (fun x i hi => by
      obtain ⟨h1, h2⟩ := hinv x i hi.le
      have hn1 : (encNat ((x.take i).foldl (step x.length) (0, 0)).1).length ≤
          (encNat x.length).length := by
        rw [h1]; simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size hi.le
      have hn2 : (encNat ((x.take i).foldl (step x.length) (0, 0)).2).length ≤
          (encNat x.length).length := by
        simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
      have hpow : ((encNat ((x.take i).foldl (step x.length) (0, 0)).1).length +
            (encNat x.length).length +
            (encNat ((x.take i).foldl (step x.length) (0, 0)).2).length + 1) ^ max e 2 ≤
          3 ^ max e 2 * ((encNat x.length).length + 1) ^ max e 2 := by
        calc _ ≤ (3 * ((encNat x.length).length + 1)) ^ max e 2 :=
              Nat.pow_le_pow_left (by omega) _
          _ = _ := mul_pow 3 _ _
      have hcb := hC2 x.length
      have h3m := Nat.mul_le_mul_left (3 ^ max e 2) hcb
      simp only [K]; nlinarith)
    (fun x i hi => by
      obtain ⟨h1, h2⟩ := hinv x i hi.le
      have hn1 : (encNat ((x.take i).foldl (step x.length) (0, 0)).1).length ≤
          (encNat x.length).length := by
        rw [h1]; simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size hi.le
      have hn2 : (encNat ((x.take i).foldl (step x.length) (0, 0)).2).length ≤
          (encNat x.length).length := by
        simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
      have hpow : ((encNat ((x.take i).foldl (step x.length) (0, 0)).1).length +
            (encNat x.length).length +
            (encNat ((x.take i).foldl (step x.length) (0, 0)).2).length + 1) ^ max e 2 ≤
          3 ^ max e 2 * ((encNat x.length).length + 1) ^ max e 2 := by
        calc _ ≤ (3 * ((encNat x.length).length + 1)) ^ max e 2 :=
              Nat.pow_le_pow_left (by omega) _
          _ = _ := mul_pow 3 _ _
      have hcb := hC2 x.length
      have h3m := Nat.mul_le_mul_left (3 ^ max e 2) hcb
      simp only [K]; nlinarith)
    (fun x i hi => by
      obtain ⟨h1, h2⟩ := hinv x i hi
      have hn1 : (encNat ((x.take i).foldl (step x.length) (0, 0)).1).length ≤
          (encNat x.length).length := by
        rw [h1]; simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size hi
      have hn2 : (encNat ((x.take i).foldl (step x.length) (0, 0)).2).length ≤
          (encNat x.length).length := by
        simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
      simp only [length_encPair]; omega)
  have hnat := ((ComputableInO.snd encNat encNat).comp_linear hfold).of_enc_eq
    (g := fun x : List Bool => advLen x.length) fun x => by
      change encNat (advLen x.length) = encNat ((x.foldl (step x.length) (0, 0)).2)
      congr 1
      exact (advLen_foldl_eq x).symm
  have hun := ComputableInO.natToUnary.comp' hnat
  refine hun.mono (16 * K + 32) (fun x => ?_) (fun x => ?_)
  · have hl := Universal.length_encNat_le x.length
    have ha := advLen_le x.length
    simp only [encBits_apply]
    nlinarith
  · have hl := Universal.length_encNat_le x.length
    have ha := advLen_le x.length
    simp only [encBits_apply]
    nlinarith

/-- `PV_1` function symbol computing `advLen |u|` (`⌊|u|^{2/3}⌋`). -/
def pvAdvLen : PVFunc 0 1 :=
  pvFuncOfPlain (fun v => advLen (v 0).size) (by
    have hadv_pt : ComputableInPolyTime (fun x : List Bool => advLen x.length) encBits encUnary :=
      computableInO_advLen_unary.computableInPolyTime
        ⟨fun n => (n + 1) ^ 2, by fun_prop, fun _ => le_rfl⟩
        ⟨fun n => n + 1, by fun_prop, fun _ => le_rfl⟩
    have h1 := hadv_pt.comp
      ((ComputableInPolyTime.of_eq (encIn := encUnary) (encOut := encBits) fun _ => rfl).comp
        (ComputableInPolyTime.binary_size.comp
          (computableInPolyTime_finVec_apply (enc := encNat) (k := 1) 0 0)))
    exact (computableInPolyTime_unaryToNat.comp h1).of_enc_eq fun v => by simp)

theorem pvAdvLen_fn (u : ℕ) : pvAdvLen.fn ![u] = advLen u.size := pvFuncOfPlain_fn _ _ ![u]

/-- Clock `J_d(n) = (n + 1)^d * (Nat.size ((n + 1)^d) + 1)` for KO17 Lemma 3.1. -/
def koClock (d n : ℕ) : ℕ := (n + 1) ^ d * (Nat.size ((n + 1) ^ d) + 1)

theorem timeConstructible_koClock (d : ℕ) : TimeConstructible (koClock d) :=
  (timeConstructible_succ_pow d).mul_size_succ

/-- Diagonalization function `g_{d+1}` of KO17 Lemma 3.1 (`unprovability.tex:31-34`): on input `x`
of length `n` with a short framed machine description `unframe x`, extract advice
`a := (dropFrame x).take (advLen n)` and simulate that machine on `(x, a)` for `koClock d n` steps,
negating the verdict. -/
def koDiag (d : ℕ) (x : List Bool) : Bool :=
  if Diagonal.shortDesc x then
    let a := (dropFrame x).take (advLen x.length)
    let inp := encPair encBits encBits (x, a)
    Diagonal.verdict (universal (decodeDesc (unframe x), inp.map eBit, koClock d x.length))
  else
    false

/-- `koDiag d` is computable in `O((n + 1)^{d+1})` time for every `d ≥ 1`. -/
theorem computableInO_koDiag {d : ℕ} (hd : 1 ≤ d) :
    ComputableInO (koDiag d) encBits encBool
      (fun x => (x.length + 1) ^ (d + 1)) (fun x => (x.length + 1) ^ (d + 1)) := by
  obtain ⟨dd, ed, hdec⟩ := exists_computableInDegree_decodeDesc
  obtain ⟨ce, hce⟩ := hdec.2
  obtain ⟨cA, hcA⟩ := PolynomiallyBounded.exists_le_mul_two_pow (p := fun u => (u + 1) ^ dd)
    (by fun_prop)
  have hu : ComputableInO unframe encBits encBits (fun x => x.length) fun x => x.length :=
    ComputableInO.of_linear (.of_unframe fun _ => rfl)
  have hdesc := hdec.inO.comp hu
  have hadv := computableInO_takeBits' (ComputableInO.dropFrame' ComputableInO.id')
    computableInO_advLen_unary
  have hinp := ComputableInO.id'.prod hadv
  have hsym := Universal.computableInO_map_eBit.comp' hinp
  have hclock := (timeConstructible_koClock d).computableInO
  have hU := computableInO_universal_nlogn.comp (hdesc.prod (hsym.prod hclock))
  have h := Diagonal.computableInO_shortDesc.ite
    (Diagonal.computableInO_verdict_linear.comp hU)
    (ComputableInO.const (encMid := encBool) false)
  obtain ⟨cO, hcO⟩ := hU.length_le
  let Klog := ed * 6 + 4
  obtain ⟨Clog, hClog⟩ := exists_pow_length_encNat_le Klog
  have hlog_le_len : ∀ n : ℕ, Nat.log 2 (n + 1) + 1 ≤ (encNat (n + 1)).length + 1 := by
    intro n
    rw [encNat_apply, Nat.size_eq_bits_len]
    have : Nat.log 2 (n + 1) < (n + 1).size :=
      Nat.lt_size.mpr (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n))
    omega
  have hclock_le : ∀ n : ℕ, koClock d n ≤ (d + 2) * (n + 1) ^ d * (Nat.log 2 (n + 1) + 1) := by
    intro n
    unfold koClock
    have hsz : Nat.size ((n + 1) ^ d) ≤ d * (Nat.log 2 (n + 1) + 1) := by
      rw [Nat.size_le]
      calc (n + 1) ^ d < (2 ^ (Nat.log 2 (n + 1) + 1)) ^ d :=
            Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by norm_num) (n + 1)) (by omega)
        _ = 2 ^ (d * (Nat.log 2 (n + 1) + 1)) := by rw [← pow_mul, mul_comm]
    have h1 : Nat.size ((n + 1) ^ d) + 1 ≤ (d + 2) * (Nat.log 2 (n + 1) + 1) := by
      have : 1 ≤ Nat.log 2 (n + 1) + 1 := Nat.succ_pos _
      calc Nat.size ((n + 1) ^ d) + 1 ≤ d * (Nat.log 2 (n + 1) + 1) + (Nat.log 2 (n + 1) + 1) :=
            Nat.add_le_add hsz this
        _ ≤ d * (Nat.log 2 (n + 1) + 1) + 2 * (Nat.log 2 (n + 1) + 1) := by omega
        _ = (d + 2) * (Nat.log 2 (n + 1) + 1) := by ring
    calc koClock d n = (n + 1) ^ d * (Nat.size ((n + 1) ^ d) + 1) := rfl
      _ ≤ (n + 1) ^ d * ((d + 2) * (Nat.log 2 (n + 1) + 1)) := Nat.mul_le_mul_left _ h1
      _ = (d + 2) * (n + 1) ^ d * (Nat.log 2 (n + 1) + 1) := by ring
  have hlog_clock : ∀ n : ℕ, Nat.log 2 (koClock d n + 1) + 1 ≤
      (2 * d + 6) * (Nat.log 2 (n + 1) + 1) := by
    intro n
    have h1 := hclock_le n
    have h2 : (d + 2) * (Nat.log 2 (n + 1) + 1) < 2 ^ ((d + 2) + (Nat.log 2 (n + 1) + 1)) := by
      have ha : d + 2 < 2 ^ (d + 2) := Nat.lt_two_pow_self
      have hb : Nat.log 2 (n + 1) + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_two_pow_self
      rw [pow_add]
      exact Nat.mul_lt_mul'' ha hb
    have h3 : (n + 1) ^ d < 2 ^ (d * (Nat.log 2 (n + 1) + 1)) := by
      calc (n + 1) ^ d < (2 ^ (Nat.log 2 (n + 1) + 1)) ^ d :=
            Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by norm_num) (n + 1)) (by omega)
        _ = 2 ^ (d * (Nat.log 2 (n + 1) + 1)) := by rw [← pow_mul, mul_comm]
    have h4 : koClock d n + 1 < 2 ^ ((2 * d + 5) * (Nat.log 2 (n + 1) + 1)) := by
      have hprod : (d + 2) * (n + 1) ^ d * (Nat.log 2 (n + 1) + 1) =
          (n + 1) ^ d * ((d + 2) * (Nat.log 2 (n + 1) + 1)) := by ring
      rw [hprod] at h1
      have hlt : koClock d n + 1 ≤ (n + 1) ^ d * ((d + 2) * (Nat.log 2 (n + 1) + 1)) + 1 := by
        omega
      have hlt2 : (n + 1) ^ d * ((d + 2) * (Nat.log 2 (n + 1) + 1)) + 1 ≤
          2 ^ (d * (Nat.log 2 (n + 1) + 1)) * 2 ^ ((d + 2) + (Nat.log 2 (n + 1) + 1)) := by
        have hp1 : (n + 1) ^ d + 1 ≤ 2 ^ (d * (Nat.log 2 (n + 1) + 1)) := h3
        have hp2 : (d + 2) * (Nat.log 2 (n + 1) + 1) + 1 ≤
            2 ^ ((d + 2) + (Nat.log 2 (n + 1) + 1)) := h2
        have hmul := Nat.mul_le_mul hp1 hp2
        have hexp : ((n + 1) ^ d + 1) * ((d + 2) * (Nat.log 2 (n + 1) + 1) + 1) =
            (n + 1) ^ d * ((d + 2) * (Nat.log 2 (n + 1) + 1)) + (n + 1) ^ d +
            (d + 2) * (Nat.log 2 (n + 1) + 1) + 1 := by ring
        omega
      rw [← pow_add] at hlt2
      have hexp : d * (Nat.log 2 (n + 1) + 1) + ((d + 2) + (Nat.log 2 (n + 1) + 1)) <
          (2 * d + 5) * (Nat.log 2 (n + 1) + 1) := by
        have hpos : 1 ≤ Nat.log 2 (n + 1) + 1 := Nat.succ_pos _
        have hstep : d + 2 ≤ (d + 2) * (Nat.log 2 (n + 1) + 1) :=
          Nat.le_mul_of_pos_right _ hpos
        have hrhs : (2 * d + 5) * (Nat.log 2 (n + 1) + 1) =
            d * (Nat.log 2 (n + 1) + 1) + (d + 2) * (Nat.log 2 (n + 1) + 1) +
            3 * (Nat.log 2 (n + 1) + 1) := by ring
        omega
      exact lt_of_le_of_lt (hlt.trans hlt2) (Nat.pow_lt_pow_right (by norm_num) hexp)
    have hlog := Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) h4
    change Nat.log 2 (koClock d n + 1) < _ at hlog
    have hstep : (2 * d + 5) * (Nat.log 2 (n + 1) + 1) ≤ (2 * d + 6) * (Nat.log 2 (n + 1) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  let Tconst := (ce + 3) ^ 6 * ((d + 2) * (2 * d + 6) + 4) * Clog
  let B0 := 16 * Tconst + cA + 64
  let M := (cO + 2) * (B0 + 32) + 32
  have hmain : ∀ x : List Bool,
      Diagonal.shortDesc x = true →
        let a := (dropFrame x).take (advLen x.length)
        let inp := frame x ++ a
        let uin := (decodeDesc (unframe x), inp.map eBit, koClock d x.length)
        (x.length + ((unframe x).length + 1) ^ dd +
          (x.length + (x.length + (x.length + 1) ^ 2 +
            (2 * (dropFrame x).length + 1 + advLen x.length)) + inp.length +
            koClock d x.length) +
          ((eIn uin).length +
            (descLen (decodeDesc (unframe x)) + listMax id (inp.map eBit) + 2) ^ 6 *
              ((koClock d x.length + 1) * (Nat.log 2 (koClock d x.length + 1) + 1))) ≤
          B0 * ((x.length + 1) ^ (d + 1) + 1)) ∧
        ((eOut (universal uin)).length ≤ cO * (B0 * ((x.length + 1) ^ (d + 1) + 1) + 1)) := by
    intro x hs
    have hL : 2 ^ (unframe x).length ≤ x.length := of_decide_eq_true hs
    set ℓ := Nat.log 2 (x.length + 1) + 1
    have hℓ1 : 1 ≤ ℓ := Nat.succ_pos _
    have hpow_ge2 : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ (d + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hpow_ge1 : x.length + 1 ≤ (x.length + 1) ^ (d + 1) := by
      calc x.length + 1 = (x.length + 1) ^ 1 := (pow_one _).symm
        _ ≤ (x.length + 1) ^ (d + 1) := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hLℓ : (unframe x).length + 1 ≤ ℓ :=
      Nat.succ_le_succ (Nat.le_log_of_pow_le (by norm_num) (hL.trans (Nat.le_succ x.length)))
    have hD : descLen (decodeDesc (unframe x)) ≤ ce * ℓ ^ ed :=
      (hce _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLℓ ed))
    have hA : ((unframe x).length + 1) ^ dd ≤ cA * (x.length + 1) :=
      (hcA _).trans (Nat.mul_le_mul_left _ (hL.trans (Nat.le_succ x.length)))
    have hadv_len : ((dropFrame x).take (advLen x.length)).length ≤ x.length :=
      (List.length_take_le _ _).trans (advLen_le x.length)
    have hinp_len : (frame x ++ (dropFrame x).take (advLen x.length)).length ≤
        3 * x.length + 1 := by
      rw [List.length_append, length_frame]; omega
    have hsym_len : (encList encUnary
        ((frame x ++ (dropFrame x).take (advLen x.length)).map eBit)).length ≤
        9 * x.length + 3 := by
      have h1 := length_encList_map_eBit_le (frame x ++ (dropFrame x).take (advLen x.length))
      omega
    have hM : listMax id ((frame x ++ (dropFrame x).take (advLen x.length)).map eBit) ≤ 1 :=
      listMax_le fun a ha => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha; cases b <;> decide
    have hJlen := Universal.length_encNat_le (koClock d x.length)
    have hI : (eIn (decodeDesc (unframe x),
        (frame x ++ (dropFrame x).take (advLen x.length)).map eBit,
        koClock d x.length)).length ≤
        2 * (ce * ℓ ^ ed) + 18 * x.length + koClock d x.length + 10 := by
      have h1 : (eIn (decodeDesc (unframe x),
          (frame x ++ (dropFrame x).take (advLen x.length)).map eBit,
          koClock d x.length)).length =
          2 * descLen (decodeDesc (unframe x)) + 1 +
          (2 * (encList encUnary
            ((frame x ++ (dropFrame x).take (advLen x.length)).map eBit)).length + 1 +
            (encNat (koClock d x.length)).length) := by
        simp [eIn, descLen]
      omega
    have hlog_bnd : ℓ ^ Klog ≤ Clog * (x.length + 2) := by
      calc ℓ ^ Klog ≤ ((encNat (x.length + 1)).length + 1) ^ Klog :=
            Nat.pow_le_pow_left (hlog_le_len x.length) Klog
        _ ≤ Clog * (x.length + 2) := hClog (x.length + 1)
    have hY : (koClock d x.length + 1) * (Nat.log 2 (koClock d x.length + 1) + 1) ≤
        ((d + 2) * (2 * d + 6) + 2 * d + 6) * (x.length + 1) ^ d * ℓ ^ 2 := by
      have hc1 := hclock_le x.length
      have hc2 := hlog_clock x.length
      have hpos : 1 ≤ (x.length + 1) ^ d * ℓ := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) hℓ1
      have h1 : koClock d x.length + 1 ≤ (d + 3) * (x.length + 1) ^ d * ℓ := by
        calc koClock d x.length + 1 ≤ (d + 2) * (x.length + 1) ^ d * ℓ + 1 :=
              Nat.add_le_add_right hc1 1
          _ ≤ (d + 2) * (x.length + 1) ^ d * ℓ + (x.length + 1) ^ d * ℓ :=
              Nat.add_le_add_left hpos _
          _ = (d + 3) * (x.length + 1) ^ d * ℓ := by ring
      have h2 : (d + 3) * (x.length + 1) ^ d * ℓ * ((2 * d + 6) * ℓ) =
          ((d + 2) * (2 * d + 6) + 2 * d + 6) * (x.length + 1) ^ d * ℓ ^ 2 := by ring
      calc (koClock d x.length + 1) * (Nat.log 2 (koClock d x.length + 1) + 1)
          ≤ ((d + 3) * (x.length + 1) ^ d * ℓ) * ((2 * d + 6) * ℓ) := Nat.mul_le_mul h1 hc2
        _ = _ := h2
    have hbase : (descLen (decodeDesc (unframe x)) +
          listMax id ((frame x ++ (dropFrame x).take (advLen x.length)).map eBit) + 2) ^ 6 ≤
        (ce + 3) ^ 6 * ℓ ^ (ed * 6) := by
      have hpow1 : 1 ≤ ℓ ^ ed := Nat.one_le_pow _ _ hℓ1
      have h1 : descLen (decodeDesc (unframe x)) +
          listMax id ((frame x ++ (dropFrame x).take (advLen x.length)).map eBit) + 2 ≤
          (ce + 3) * ℓ ^ ed := by
        have hexp : (ce + 3) * ℓ ^ ed = ce * ℓ ^ ed + 3 * ℓ ^ ed := by ring
        omega
      calc _ ≤ ((ce + 3) * ℓ ^ ed) ^ 6 := Nat.pow_le_pow_left h1 6
        _ = (ce + 3) ^ 6 * ℓ ^ (ed * 6) := by rw [mul_pow, ← pow_mul]
    have hn2_pow : (x.length + 2) * (x.length + 1) ^ d ≤ 2 * (x.length + 1) ^ (d + 1) := by
      have : x.length + 2 ≤ 2 * (x.length + 1) := by omega
      calc (x.length + 2) * (x.length + 1) ^ d ≤ (2 * (x.length + 1)) * (x.length + 1) ^ d :=
            Nat.mul_le_mul_right _ this
        _ = 2 * (x.length + 1) ^ (d + 1) := by rw [pow_succ']; ring
    have hU_term : (descLen (decodeDesc (unframe x)) +
          listMax id ((frame x ++ (dropFrame x).take (advLen x.length)).map eBit) + 2) ^ 6 *
          ((koClock d x.length + 1) * (Nat.log 2 (koClock d x.length + 1) + 1)) ≤
        4 * Tconst * (x.length + 1) ^ (d + 1) := by
      have hpow_sub : ℓ ^ (ed * 6) * ℓ ^ 2 ≤ ℓ ^ Klog := by
        rw [← pow_add]; exact Nat.pow_le_pow_right hℓ1 (by simp [Klog])
      have h2d : (d + 2) * (2 * d + 6) + 2 * d + 6 ≤ 2 * ((d + 2) * (2 * d + 6) + 4) := by
        have : 2 * d + 6 ≤ (d + 2) * (2 * d + 6) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      calc _ ≤ ((ce + 3) ^ 6 * ℓ ^ (ed * 6)) *
            (((d + 2) * (2 * d + 6) + 2 * d + 6) * (x.length + 1) ^ d * ℓ ^ 2) :=
          Nat.mul_le_mul hbase hY
        _ = (ce + 3) ^ 6 * ((d + 2) * (2 * d + 6) + 2 * d + 6) *
            (ℓ ^ (ed * 6) * ℓ ^ 2) * (x.length + 1) ^ d := by ring
        _ ≤ (ce + 3) ^ 6 * (2 * ((d + 2) * (2 * d + 6) + 4)) *
            (Clog * (x.length + 2)) * (x.length + 1) ^ d := by
          have h1 := hpow_sub.trans hlog_bnd
          have h2 := Nat.mul_le_mul_left ((ce + 3) ^ 6) h2d
          have h3 := Nat.mul_le_mul h2 h1
          exact Nat.mul_le_mul_right _ h3
        _ = 2 * Tconst * ((x.length + 2) * (x.length + 1) ^ d) := by simp only [Tconst]; ring
        _ ≤ 2 * Tconst * (2 * (x.length + 1) ^ (d + 1)) := Nat.mul_le_mul_left _ hn2_pow
        _ = 4 * Tconst * (x.length + 1) ^ (d + 1) := by ring
    have hℓ_ed_le : ℓ ^ ed ≤ Clog * (x.length + 2) :=
      (Nat.pow_le_pow_right hℓ1 (by simp [Klog]; omega)).trans hlog_bnd
    have hko_final : koClock d x.length ≤ 2 * Tconst * (x.length + 1) ^ (d + 1) := by
      have h1 := hclock_le x.length
      have h2 : ℓ ≤ Clog * (x.length + 2) :=
        ((show ℓ = ℓ ^ 1 by simp).trans_le (Nat.pow_le_pow_right hℓ1 (by simp [Klog]))).trans
          hlog_bnd
      have h3 : (d + 2) * Clog ≤ Tconst := by
        have ha : 1 ≤ (ce + 3) ^ 6 := Nat.one_le_pow _ _ (by omega)
        have hb : d + 2 ≤ (d + 2) * (2 * d + 6) + 4 :=
          (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_right _ 4)
        have hc := Nat.mul_le_mul ha hb
        have hd' := Nat.mul_le_mul_right Clog hc
        simpa [Tconst] using hd'
      calc koClock d x.length ≤ (d + 2) * (x.length + 1) ^ d * ℓ := h1
        _ ≤ (d + 2) * (x.length + 1) ^ d * (Clog * (x.length + 2)) := Nat.mul_le_mul_left _ h2
        _ = ((d + 2) * Clog) * ((x.length + 2) * (x.length + 1) ^ d) := by ring
        _ ≤ Tconst * (2 * (x.length + 1) ^ (d + 1)) := Nat.mul_le_mul h3 hn2_pow
        _ = 2 * Tconst * (x.length + 1) ^ (d + 1) := by ring
    have hce_final : 2 * (ce * ℓ ^ ed) ≤ 4 * Tconst * (x.length + 1) ^ (d + 1) := by
      have h1 : ce * Clog ≤ Tconst := by
        have ha : ce ≤ (ce + 3) ^ 6 := by
          calc ce ≤ ce + 3 := by omega
            _ = (ce + 3) ^ 1 := (pow_one _).symm
            _ ≤ (ce + 3) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
        have hb : 1 ≤ (d + 2) * (2 * d + 6) + 4 := by omega
        have hc := Nat.mul_le_mul ha hb
        have hd' := Nat.mul_le_mul_right Clog hc
        simpa [Tconst] using hd'
      have hn2 : x.length + 2 ≤ 2 * (x.length + 1) ^ (d + 1) := by omega
      calc 2 * (ce * ℓ ^ ed) ≤ 2 * (ce * (Clog * (x.length + 2))) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left ce hℓ_ed_le)
        _ = 2 * (ce * Clog) * (x.length + 2) := by ring
        _ ≤ 2 * Tconst * (2 * (x.length + 1) ^ (d + 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) hn2
        _ = 4 * Tconst * (x.length + 1) ^ (d + 1) := by ring
    have hdrop_le := length_dropFrame_le x
    have hadv_le := advLen_le x.length
    have hinner :
        x.length + ((unframe x).length + 1) ^ dd +
          (x.length + (x.length + (x.length + 1) ^ 2 +
            (2 * (dropFrame x).length + 1 + advLen x.length)) +
            (frame x ++ (dropFrame x).take (advLen x.length)).length + koClock d x.length) +
          ((eIn (decodeDesc (unframe x),
            (frame x ++ (dropFrame x).take (advLen x.length)).map eBit,
            koClock d x.length)).length +
            (descLen (decodeDesc (unframe x)) +
              listMax id ((frame x ++ (dropFrame x).take (advLen x.length)).map eBit) + 2) ^ 6 *
              ((koClock d x.length + 1) * (Nat.log 2 (koClock d x.length + 1) + 1))) ≤
        B0 * ((x.length + 1) ^ (d + 1) + 1) := by
      have hB0 : B0 * ((x.length + 1) ^ (d + 1) + 1) =
          16 * Tconst * (x.length + 1) ^ (d + 1) + 16 * Tconst +
          cA * (x.length + 1) ^ (d + 1) + cA + 64 * (x.length + 1) ^ (d + 1) + 64 := by
        simp only [B0]; ring
      have hcA_le : cA * (x.length + 1) ≤ cA * (x.length + 1) ^ (d + 1) :=
        Nat.mul_le_mul_left cA hpow_ge1
      have hT1 : 16 * Tconst * (x.length + 1) ^ (d + 1) =
          4 * Tconst * (x.length + 1) ^ (d + 1) + 4 * Tconst * (x.length + 1) ^ (d + 1) +
          2 * Tconst * (x.length + 1) ^ (d + 1) + 2 * Tconst * (x.length + 1) ^ (d + 1) +
          4 * Tconst * (x.length + 1) ^ (d + 1) := by ring
      omega
    refine ⟨hinner, ?_⟩
    have hO := hcO x
    dsimp only [Function.comp_apply, encBits_apply] at hO
    refine hO.trans (Nat.mul_le_mul_left cO (Nat.add_le_add_right ?_ 1))
    have hlin_sq : x.length + 1 ≤ (x.length + 1) ^ 2 := by
      calc x.length + 1 = (x.length + 1) * 1 := (mul_one _).symm
        _ ≤ (x.length + 1) * (x.length + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos _)
        _ = (x.length + 1) ^ 2 := (sq _).symm
    omega
  refine (h.of_enc_eq fun _ => rfl).mono M (fun x => ?_) (fun x => ?_)
  all_goals
  · have hpow_ge1 : x.length + 1 ≤ (x.length + 1) ^ (d + 1) := by
      calc x.length + 1 = (x.length + 1) ^ 1 := (pow_one _).symm
        _ ≤ (x.length + 1) ^ (d + 1) := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hM_eq : M * ((x.length + 1) ^ (d + 1) + 1) =
        cO * (B0 * ((x.length + 1) ^ (d + 1) + 1)) +
        32 * cO * ((x.length + 1) ^ (d + 1) + 1) +
        2 * (B0 * ((x.length + 1) ^ (d + 1) + 1)) + 96 * ((x.length + 1) ^ (d + 1) + 1) := by
      simp only [M]; ring
    have hcO_mul : cO * (B0 * ((x.length + 1) ^ (d + 1) + 1) + 1) =
        cO * (B0 * ((x.length + 1) ^ (d + 1) + 1)) + cO := by ring
    have hcO_le : cO ≤ 32 * cO * ((x.length + 1) ^ (d + 1) + 1) := by
      have : 1 ≤ 32 * ((x.length + 1) ^ (d + 1) + 1) := by omega
      calc cO = cO * 1 := (mul_one _).symm
        _ ≤ cO * (32 * ((x.length + 1) ^ (d + 1) + 1)) := Nat.mul_le_mul_left cO this
        _ = 32 * cO * ((x.length + 1) ^ (d + 1) + 1) := by ring
    have hlin_sq : x.length + 1 ≤ (x.length + 1) ^ 2 := by
      calc x.length + 1 = (x.length + 1) * 1 := (mul_one _).symm
        _ ≤ (x.length + 1) * (x.length + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos _)
        _ = (x.length + 1) ^ 2 := (sq _).symm
    dsimp only [Function.comp_apply, encBits_apply]
    split_ifs with hs
    · obtain ⟨hinner, hO'⟩ := hmain x hs
      omega
    · omega

theorem setOf_koDiag_mem_DTIME {d : ℕ} (hd : 1 ≤ d) :
    {x : List Bool | koDiag d x = true} ∈ DTIME encBits (fun n => (n + 1) ^ (d + 1)) :=
  setOf_mem_DTIME_of_computableInO (computableInO_koDiag hd) fun _ => le_rfl

/-- `PV_1` symbol `g_{d+1}` (`pvKoDiag d hd`) deciding `koDiag d` (`1` for `true`, `0` for `false`).
-/
def pvKoDiag (d : ℕ) (hd : 1 ≤ d) : PVFunc 0 1 :=
  pvFuncOfPlain (fun v => if koDiag d (codeToBits0 (v 0)) then 1 else 0) (by
    have hko_pt : ComputableInPolyTime (koDiag d) encBits encBool :=
      (computableInO_koDiag hd).computableInPolyTime
        ⟨fun n => (n + 1) ^ (d + 1), by fun_prop, fun _ => le_rfl⟩
        ⟨fun n => (n + 1) ^ (d + 1), by fun_prop, fun _ => le_rfl⟩
    exact ComputableInPolyTime.ite'
      (hko_pt.comp (computableInPolyTime_codeToBits0.comp
        (computableInPolyTime_finVec_apply (enc := encNat) (k := 1) 0 0)))
      (.const (encOut := encNat) 1) (.const (encOut := encNat) 0))

theorem pvKoDiag_fn {d : ℕ} (hd : 1 ≤ d) (x : ℕ) :
    (pvKoDiag d hd).fn ![x] = if koDiag d (codeToBits0 x) then 1 else 0 :=
  pvFuncOfPlain_fn _ _ ![x]

/-- A binary `PV_1` symbol `h : PVFunc 0 2` decides a language in `DTIME[n^d]` with `advLen n`
(`⌊n^{2/3}⌋`) advice bits if some multi-tape TM halts within `O((|x| + 1)^d)` steps on every
`(x, a)` with `a.length = advLen x.length` and outputs
`[decide (h.fn ![bitsToCode0 x, bitsToCode0 a] = 1)]`. -/
def IsInDTIMEAdvice (d : ℕ) (h : PVFunc 0 2) : Prop :=
  ∃ (c₁ c₂ k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
    ∀ (x a : List Bool), a.length = advLen x.length →
      (tm.runFrom (tm.initCfg (encPair encBits encBits (x, a)))
        (c₁ * (x.length + 1) ^ d + c₂)).Halted ∧
      (tm.runFrom (tm.initCfg (encPair encBits encBits (x, a)))
        (c₁ * (x.length + 1) ^ d + c₂)).output =
        [decide (h.fn ![bitsToCode0 x, bitsToCode0 a] = 1)]

/-- Helper: a `ComputableInO` certificate for `h` in time `(x.length + 1)^d` on pairs `(x, a)`
with `a.length = advLen x.length` immediately yields `IsInDTIMEAdvice d h`. -/
theorem isInDTIMEAdvice_of_computableInO {d : ℕ} {h : PVFunc 0 2} {T S : List Bool × List Bool → ℕ}
    {C : ℕ}
    (hcomp : ComputableInO (fun p : List Bool × List Bool =>
        decide (h.fn ![bitsToCode0 p.1, bitsToCode0 p.2] = 1))
      (encPair encBits encBits) encBool T S)
    (hT : ∀ x a : List Bool, a.length = advLen x.length → T (x, a) ≤ C * (x.length + 1) ^ d + C) :
    IsInDTIMEAdvice d h := by
  obtain ⟨c, ⟨k, State, hfin, tm, htm⟩, _⟩ := hcomp
  refine ⟨c * C, c * (C + 1), k, State, hfin, tm, fun x a ha => ?_⟩
  have hbound : c * (T (x, a) + 1) ≤ c * C * (x.length + 1) ^ d + c * (C + 1) := by
    have := hT x a ha
    have hmul := Nat.mul_le_mul_left c (Nat.add_le_add_right this 1)
    have heq : c * (C * (x.length + 1) ^ d + C + 1) =
        c * C * (x.length + 1) ^ d + c * (C + 1) := by ring
    omega
  exact (htm (x, a)).runFrom_of_le hbound

/-- First-order `PVLang 0` sentence of KO17 Lemma 3.1 (`unprovability.tex:33`):
`∀ u, ∀ a, c_h ≤ |u| → |codeToBits0 a| = advLen |u| →`
`∃ x ≤ 2^(|u|+1), |codeToBits0 x| = |u| ∧ ¬(h(x, a) = 1 ↔ g(x) = 1)`. -/
def timeHierarchySepSentence (g : PVFunc 0 1) (h : PVFunc 0 2) (c_h : ℕ) : (PVLang 0).Sentence :=
  ∀' ∀'
    ((pvLe pvId (pvFuncT pvId (pvConstNat c_h) ![]) (pvBitLenT pvId (Term.var (Sum.inr 0))) ⊓
      (pvFuncT pvId pvCodeBitsLen ![Term.var (Sum.inr 1)] ='
        pvFuncT pvId pvAdvLen ![Term.var (Sum.inr 0)])) ⟹
      bdEx pvId (pvFuncT pvId pvBitsOfLenBound ![Term.var (Sum.inr 0)])
        ((pvFuncT pvId pvCodeBitsLen ![Term.var (Sum.inr 2)] ='
            pvBitLenT pvId (Term.var (Sum.inr 0))) ⊓
          ∼((pvFuncT pvId h ![Term.var (Sum.inr 2), Term.var (Sum.inr 1)] =' pvOneT pvId) ⇔
            (pvFuncT pvId g ![Term.var (Sum.inr 2)] =' pvOneT pvId))))

theorem realize_timeHierarchySepSentence {M : Type*} [(PVLang 0).Structure M]
    (g : PVFunc 0 1) (h : PVFunc 0 2) (c_h : ℕ) :
    M ⊨ timeHierarchySepSentence g h c_h ↔
      ∀ u a : M,
        Structure.RelMap (pvId.onRelation PVRel.le)
          ![Structure.funMap (pvId.onFunction (pvConstNat c_h)) ![],
            Structure.funMap (pvId.onFunction (pvBitLen 0)) ![u] ] →
        Structure.funMap (pvId.onFunction pvCodeBitsLen) ![a] =
          Structure.funMap (pvId.onFunction pvAdvLen) ![u] →
        ∃ x : M,
          Structure.RelMap (pvId.onRelation PVRel.le)
            ![x, Structure.funMap (pvId.onFunction pvBitsOfLenBound) ![u] ] ∧
          Structure.funMap (pvId.onFunction pvCodeBitsLen) ![x] =
            Structure.funMap (pvId.onFunction (pvBitLen 0)) ![u] ∧
          ¬(Structure.funMap (pvId.onFunction h) ![x, a] =
              Structure.funMap (pvId.onFunction (pvOne 0)) ![] ↔
            Structure.funMap (pvId.onFunction g) ![x] =
              Structure.funMap (pvId.onFunction (pvOne 0)) ![]) := by
  simp only [Sentence.Realize, Formula.Realize, timeHierarchySepSentence,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
    realize_bdEx, realize_pvLe, realize_pvBitLenT, realize_pvOneT, realize_pvFuncT0,
    realize_pvFuncT1, realize_pvFuncT2, Term.realize, Sum.elim_inr, Fin.snoc]
  constructor
  · intro H u a h1 h2
    exact H u a ⟨h1, h2⟩
  · intro H u a ⟨h1, h2⟩
    exact H u a h1 h2

/-- **Lemma (`lemmatimehierarchy`, KO17 Lemma 3.1, `unprovability.tex:31-34`)**:
For every `d ≥ 1`, `pvKoDiag d hd` decides a language in `DTIME[n^{d+1}]`, and for every `PV_1`
symbol `h` deciding a language in `DTIME[n^d]` with `⌊n^{2/3}⌋` advice bits, there exists `c_h ≥ 1`
such that `TPV 0` (`PV_1`) proves `timeHierarchySepSentence (pvKoDiag d hd) h c_h`. -/
theorem lemma_time_hierarchy {d : ℕ} (hd : 1 ≤ d) :
    {x : List Bool | koDiag d x = true} ∈ DTIME encBits (fun n => (n + 1) ^ (d + 1)) ∧
    ∀ (h : PVFunc 0 2), IsInDTIMEAdvice d h →
      ∃ c_h ≥ 1, TPV 0 ⊨ᵇ timeHierarchySepSentence (pvKoDiag d hd) h c_h := by
  refine ⟨setOf_koDiag_mem_DTIME hd, fun h hh => ?_⟩
  obtain ⟨c₁, c₂, k, State, hfin, tm, htm⟩ := hh
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let descBits : List Bool := eDesc (desc eS eBit tm)
  let prefLen : ℕ := 2 * descBits.length + 1
  -- Choose `c_h` large enough for shortness, prefix+advice fitting, and clock domination.
  obtain ⟨Nclk, hNclk⟩ := Filter.eventually_atTop.mp
    (eventually_mul_add_le_mul_size_succ (f := fun n => (n + 1) ^ d)
      (fun n => (Nat.le_succ n).trans (Nat.le_self_pow (by omega) _)) (max c₁ c₂))
  let c_h : ℕ := max (max 1 Nclk) (max (2 ^ descBits.length) (8 * (prefLen + 2) ^ 3))
  refine ⟨c_h, le_trans (le_max_left 1 Nclk) (le_max_left _ _), ?_⟩
  -- Explicit `PV_1` witness term `wit(u, a) := bitsToCode0 (frame descBits ++ a ++ pad)`.
  let witFn : (Fin 2 → ℕ) → ℕ := fun v =>
    let n := (v 0).size
    let a := codeToBits0 (v 1)
    bitsToCode0 (frame descBits ++ a ++ List.replicate (n - prefLen - a.length) false)
  have hwitComp : ComputableInPolyTime witFn (encFinVec encNat 2) encNat := by
    have hn := ComputableInPolyTime.binary_size.comp
      (computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 0)
    have ha := computableInPolyTime_codeToBits0.comp
      (computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 1)
    have halen := ComputableInPolyTime.length_bits.comp ha
    have hpadLen := ComputableInPolyTime.unary_sub.comp
      ((ComputableInPolyTime.unary_sub.comp (hn.prod (.const prefLen))).prod halen)
    have hpad := (ComputableInPolyTime.bitsReplicate false).comp hpadLen
    have hstr := ((ComputableInPolyTime.const (frame descBits)).bitsAppend ha).bitsAppend hpad
    exact computableInPolyTime_bitsToCode0.comp hstr
  let witSym : PVFunc 0 2 := pvFuncOfPlain witFn hwitComp
  -- Prove the universal QF witnessing fact on `ℕ`, then lift to `TPV 0` via `pv0_fact`.
  let fv0 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let fv1 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
  let wT : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := pvFuncT pvId witSym ![fv0, fv1]
  let qfForm : (PVLang 0).Formula (Fin 2) :=
    (pvLe pvId (pvFuncT pvId (pvConstNat c_h) ![]) (pvBitLenT pvId fv0) ⊓
      (pvFuncT pvId pvCodeBitsLen ![fv1] =' pvFuncT pvId pvAdvLen ![fv0])) ⟹
    (pvLe pvId wT (pvFuncT pvId pvBitsOfLenBound ![fv0]) ⊓
      ((pvFuncT pvId pvCodeBitsLen ![wT] =' pvBitLenT pvId fv0) ⊓
        ∼((pvFuncT pvId h ![wT, fv1] =' pvOneT pvId) ⇔
          (pvFuncT pvId (pvKoDiag d hd) ![wT] =' pvOneT pvId))))
  have hqf : qfForm.IsQF := by
    refine ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
      (BoundedFormula.IsAtomic.equal _ _).isQF).imp ?_
    refine (BoundedFormula.IsAtomic.rel _ _).isQF.inf ?_
    refine (BoundedFormula.IsAtomic.equal _ _).isQF.inf ?_
    exact (((BoundedFormula.IsAtomic.equal _ _).isQF.imp
      (BoundedFormula.IsAtomic.equal _ _).isQF).inf
      ((BoundedFormula.IsAtomic.equal _ _).isQF.imp
        (BoundedFormula.IsAtomic.equal _ _).isQF)).not
  have hnat : ∀ v : Fin 2 → ℕ,
      @Formula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin 2) qfForm v := by
    intro v
    let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
    have hrel0 : ∀ a b : ℕ, Structure.RelMap (pvId.onRelation PVRel.le) ![a, b] ↔ a ≤ b :=
      fun a b => pvNatStructure_relMap_le (i := 0) ![a, b]
    have hfun0 : ∀ {k : ℕ} (f : PVFunc 0 k) (w : Fin k → ℕ),
        Structure.funMap (pvId.onFunction f) w = f.fn w := fun f w => pvNatStructure_funMap f w
    simp only [qfForm, wT, fv0, fv1, Formula.Realize, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_iff,
      BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvBitLenT, realize_pvOneT,
      realize_pvFuncT0, realize_pvFuncT1, realize_pvFuncT2, Term.realize, Sum.elim_inl,
      hrel0, hfun0, pvConstNat_fn, pvBitLen_fn, pvCodeBitsLen_fn, pvAdvLen_fn,
      pvBitsOfLenBound_fn, pvOne_fn, pvKoDiag_fn, Matrix.cons_val_zero]
    intro ⟨hge, halen⟩
    set n := (v 0).size
    set a := codeToBits0 (v 1)
    have hge_clk : Nclk ≤ n := le_trans (le_trans (le_max_right 1 Nclk) (le_max_left _ _)) hge
    have hge_short : 2 ^ descBits.length ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hge
    have hge_cube : 8 * (prefLen + 2) ^ 3 ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hge
    have hfit : prefLen + advLen n ≤ n := by
      have hpow_pref : prefLen + 2 ≤ (prefLen + 2) ^ 3 := Nat.le_self_pow (by omega) _
      have hpos_pref : 1 ≤ (prefLen + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
      have hsub_pos : prefLen + 2 ≤ n := by omega
      have hcube_gt : n ^ 2 < (n - prefLen + 1) ^ 3 := by
        have hhalf : n ≤ 2 * (n - prefLen) := by omega
        have hge8 : 8 ≤ n := by omega
        have h1 : 8 * n ^ 2 ≤ n ^ 3 := by
          calc 8 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hge8
            _ = n ^ 3 := by ring
        have h2 : n ^ 3 ≤ (2 * (n - prefLen)) ^ 3 := Nat.pow_le_pow_left hhalf 3
        have h3 : (2 * (n - prefLen)) ^ 3 = 8 * (n - prefLen) ^ 3 := by ring
        have h4 : (n - prefLen) ^ 3 < (n - prefLen + 1) ^ 3 :=
          Nat.pow_lt_pow_left (by omega) (by omega)
        omega
      have hadv := advLen_le_of_cube_gt hcube_gt
      omega
    set x := frame descBits ++ a ++ List.replicate (n - prefLen - a.length) false
    have hx_len : x.length = n := by
      simp only [x, List.length_append, length_frame, List.length_replicate, prefLen]
      omega
    have hwit_eq : witSym.fn ![v 0, v 1] = bitsToCode0 x := pvFuncOfPlain_fn _ _ ![v 0, v 1]
    rw [hwit_eq, codeToBits0_bitsToCode0]
    have hxbnd : bitsToCode0 x ≤ 2 ^ (n + 1) := by
      have h1 : bitsToCode0 x < 2 ^ (bitsToCode0 x).size := Nat.lt_size_self _
      have h2 : 2 ^ (bitsToCode0 x).size ≤ 2 ^ (x.length + 1) :=
        Nat.pow_le_pow_right (by norm_num) (bitsToCode0_size_le x)
      rw [hx_len] at h2
      omega
    refine ⟨hxbnd, hx_len, ?_⟩
    -- Diagonalization step: `koDiag d x = !(decide (h.fn ![bitsToCode0 x, v 1] = 1))`.
    have huf : unframe x = descBits := by
      simp only [x, List.append_assoc, unframe_frame_append]
    have hdf : dropFrame x = a ++ List.replicate (n - prefLen - a.length) false := by
      simp only [x, List.append_assoc, dropFrame_frame_append]
    have htake : (dropFrame x).take (advLen x.length) = a := by
      rw [hdf, hx_len, ← halen, List.take_append_of_le_length le_rfl, List.take_length]
    have hshort : Diagonal.shortDesc x = true := by
      simp [Diagonal.shortDesc, huf, hx_len, hge_short]
    have hclk : c₁ * (x.length + 1) ^ d + c₂ ≤ koClock d x.length := by
      have h1 := hNclk x.length (by rw [hx_len]; exact hge_clk)
      have h2 : c₁ * (x.length + 1) ^ d + c₂ ≤
          max c₁ c₂ * (x.length + 1) ^ d + max c₁ c₂ := by
        have := Nat.mul_le_mul_right ((x.length + 1) ^ d) (le_max_left c₁ c₂)
        have := le_max_right c₁ c₂
        omega
      exact h2.trans h1
    obtain ⟨hhalt, hout⟩ := htm x a (by rw [hx_len]; exact halen)
    have heq_run := MultiTapeTM.runFrom_eq_of_halt tm
      (tm.initCfg (encPair encBits encBits (x, a))) hclk hhalt
    have hhalt_clk : (tm.runFrom (tm.initCfg (encPair encBits encBits (x, a)))
        (koClock d x.length)).Halted := (congrArg Cfg.Halted heq_run).mpr hhalt
    have hout_clk : (tm.runFrom (tm.initCfg (encPair encBits encBits (x, a)))
        (koClock d x.length)).output =
        [decide (h.fn ![bitsToCode0 x, bitsToCode0 a] = 1)] :=
      (congrArg Cfg.output heq_run).trans hout
    have hko : koDiag d x = !(decide (h.fn ![bitsToCode0 x, v 1] = 1)) := by
      dsimp only [koDiag]
      simp only [hshort, ↓reduceIte]
      rw [htake, huf, decodeDesc_eDesc, universal_desc, hout_clk]
      have ha_code : bitsToCode0 a = v 1 := bitsToCode0_codeToBits0 (v 1)
      rw [ha_code]
      simp only [List.map_cons, List.map_nil, Cfg.Halted] at hhalt_clk ⊢
      rw [hhalt_clk]
      cases decide (h.fn ![bitsToCode0 x, v 1] = 1) <;> simp [Diagonal.verdict, eBit]
    rw [hko]
    by_cases hval : h.fn ![bitsToCode0 x, v 1] = 1 <;> simp [hval]
  -- Lift `qfForm` from `ℕ` to every model `M ⊨ TPV 0`.
  rw [Theory.models_sentence_iff]
  intro M
  rw [realize_timeHierarchySepSentence]
  intro u a hge halen
  have hM := pv0_fact (M := M.Carrier) qfForm hqf hnat ![u, a]
  simp only [qfForm, wT, fv0, fv1, Formula.Realize, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_iff,
    BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvBitLenT, realize_pvOneT,
    realize_pvFuncT0, realize_pvFuncT1, realize_pvFuncT2, Term.realize, Sum.elim_inl,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hM
  obtain ⟨hbnd, hlen, hneq⟩ := hM ⟨hge, halen⟩
  exact ⟨Structure.funMap (pvId.onFunction witSym) ![u, a], hbnd, hlen, hneq⟩

end Papers.arxiv_2602_19934
