module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carmosino, Ngu Dang, Tim Jackman,
   "Convergent Gate Elimination and Constructive Circuit Lower Bounds", arXiv:2602.17942,
   https://arxiv.org/abs/2602.17942. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17942.ParityRefuterRaw
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Size

/-!
# Polynomial-Time Complexity of the Constructive Parity Refuter

This module certifies that the constructive gate-elimination parity refuter `refuteParity`
(formalized in `ParityRefuter.lean` and simulated on list-based encodings in
`ParityRefuterRaw.lean`) runs in deterministic multi-tape Turing machine polynomial time with
respect to the canonical `CslibFrontier` Boolean circuit encoding `Boolean.encCircuit 1`.

## Main definitions

* `encRawVal`, `encRawGate`, `encRawDAG`, `encRawState`: canonical binary/unary/list encodings for
  the raw DAG and state types of `ParityRefuterRaw.lean`.

## Main results

* `computableInPolyTime_rawRefuteParity`: `rawRefuteParity` is computable in polynomial time.
* `computableInPolyTime_refuteParity`: `refuteParity` is computable in polynomial time on
  `Boolean.encCircuit 1` to `Turing.MultiTapeTM.encBits`.
* `xor_constructive_lower_bound_polyTime`: Theorem `\label{thm:xor-refuter}` — there exists a
  polynomial-time refuter producing for every `n ≥ 2` and every `n`-input De Morgan circuit `C`
  with binary-gate cost `< 3 * (n - 1)` an input `x : BitString n` with `C(x) ≠ XOR_n(x)`.
* `xor_constructive_lower_bound_polyTime_of_size_lt`: total-size corollary (`C.size < 3 * (n - 1)`).
-/

public section

namespace Papers.arxiv_2602_17942

open Cslib Cslib.Circuits Turing.MultiTapeTM

/-! ## 1. Encodings and Length Bounds -/

/-- Canonical encoding of `RawVal`: `(isConst, isGate, idx, flag)` with binary `idx`. -/
abbrev encRawVal : RawVal ↪ List Bool :=
  encPair encBool (encPair encBool (encPair encNat encBool))

/-- Canonical encoding of `RawGate`: `(isOr, lhs, rhs)`. -/
abbrev encRawGate : RawGate ↪ List Bool :=
  encPair encBool (encPair encRawVal encRawVal)

/-- Canonical encoding of `RawDAG`: `(numInputs, gates, output)` with unary `numInputs`. -/
abbrev encRawDAG : RawDAG ↪ List Bool :=
  encPair encUnary (encPair (encList encRawGate) encRawVal)

/-- Canonical encoding of `RawState` with unary variable indices in the restriction stack. -/
abbrev encRawState : RawState ↪ List Bool :=
  encPair encBool (encPair encBits (encPair encBool
    (encPair encRawDAG (encList (encPair encUnary encBool)))))

private theorem length_encNat_mono {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size h

private theorem length_encNat_le_add_one (n : ℕ) : (encNat n).length ≤ n + 1 := by
  have h := length_encNat_le_log2 (j := n) (N := n) le_rfl
  exact h.trans (Nat.add_le_add_right (Nat.log2_le_self n) 1)

private theorem length_encRawVal (v : RawVal) :
    (encRawVal v).length = 2 * (encNat v.2.2.1).length + 8 := by
  simp only [encRawVal, length_encPair, encBool_apply, List.length_singleton]
  omega

private theorem length_encRawGate (g : RawGate) :
    (encRawGate g).length =
      4 * (encNat g.2.1.2.2.1).length + 2 * (encNat g.2.2.2.2.1).length + 28 := by
  simp only [encRawGate, length_encPair, encBool_apply, List.length_singleton]
  omega

private theorem length_encNat_le_encRawVal (v : RawVal) :
    (encNat v.2.2.1).length ≤ (encRawVal v).length := by
  rw [length_encRawVal]; omega

private theorem length_encNat_lhs_le_encRawGate (g : RawGate) :
    (encNat g.2.1.2.2.1).length ≤ (encRawGate g).length := by
  rw [length_encRawGate]; omega

private theorem length_encNat_rhs_le_encRawGate (g : RawGate) :
    (encNat g.2.2.2.2.1).length ≤ (encRawGate g).length := by
  rw [length_encRawGate]; omega

private theorem length_encRawGate_le_of_bitBound {K : ℕ} {g : RawGate}
    (h1 : (encNat g.2.1.2.2.1).length ≤ K) (h2 : (encNat g.2.2.2.2.1).length ≤ K) :
    (encRawGate g).length ≤ 6 * K + 28 := by
  rw [length_encRawGate]; omega

private def BitBoundedDAG (M S K : ℕ) (D : RawDAG) : Prop :=
  D.1 ≤ M ∧ D.2.1.length ≤ S ∧
  (∀ g ∈ D.2.1, (encNat g.2.1.2.2.1).length ≤ K ∧ (encNat g.2.2.2.2.1).length ≤ K) ∧
  (encNat D.2.2.2.2.1).length ≤ K

private theorem bitBoundedDAG_of_encLength (D : RawDAG) :
    BitBoundedDAG (encRawDAG D).length (encRawDAG D).length (encRawDAG D).length D := by
  have h1 : D.1 ≤ (encRawDAG D).length := by
    have := length_le_encPair_left encUnary (encPair (encList encRawGate) encRawVal) D
    simpa only [encUnary_apply, List.length_replicate] using this
  have hr : (encPair (encList encRawGate) encRawVal D.2).length ≤ (encRawDAG D).length :=
    length_le_encPair_right encUnary (encPair (encList encRawGate) encRawVal) D
  have hgl : (encList encRawGate D.2.1).length ≤ (encRawDAG D).length :=
    (length_le_encPair_left (encList encRawGate) encRawVal D.2).trans hr
  have hout : (encRawVal D.2.2).length ≤ (encRawDAG D).length :=
    (length_le_encPair_right (encList encRawGate) encRawVal D.2).trans hr
  refine ⟨h1,
    (SizedListEncoding.length_le (encA := encRawGate) (encL := encList encRawGate) D.2.1).trans hgl,
    fun g hg ↦ ?_, (length_encNat_le_encRawVal D.2.2).trans hout⟩
  have hge : (encRawGate g).length ≤ (encRawDAG D).length :=
    (SizedListEncoding.length_elem_le (encA := encRawGate) (encL := encList encRawGate)
      D.2.1 g hg).trans hgl
  exact ⟨(length_encNat_lhs_le_encRawGate g).trans hge,
    (length_encNat_rhs_le_encRawGate g).trans hge⟩

private theorem length_encRawDAG_of_bitBounded {M S K : ℕ} {D : RawDAG}
    (hD : BitBoundedDAG M S K D) :
    (encRawDAG D).length ≤ 2 * M + 2 * S * (12 * K + 57) + 2 * K + 10 := by
  rcases hD with ⟨hM, hS, hG, hO⟩
  have hlist : (encList encRawGate D.2.1).length ≤ S * (12 * K + 57) := by
    have hl := length_encList_le encRawGate D.2.1 (b := 6 * K + 28) fun g hg ↦
      length_encRawGate_le_of_bitBound (hG g hg).1 (hG g hg).2
    have hm : D.2.1.length * (12 * K + 57) ≤ S * (12 * K + 57) := Nat.mul_le_mul_right _ hS
    nlinarith
  have hv : (encRawVal D.2.2).length ≤ 2 * K + 8 := by rw [length_encRawVal]; omega
  have hp1 : (encRawDAG D).length =
      2 * (encUnary D.1).length + 1 + (encPair (encList encRawGate) encRawVal D.2).length :=
    length_encPair D
  have hp2 : (encPair (encList encRawGate) encRawVal D.2).length =
      2 * (encList encRawGate D.2.1).length + 1 + (encRawVal D.2.2).length :=
    length_encPair D.2
  have hu : (encUnary D.1).length = D.1 := by simp [encUnary_apply]
  nlinarith

private theorem bitBoundedDAG_rawGcStep {M S K : ℕ} {D : RawDAG}
    (hD : BitBoundedDAG M S K D) : BitBoundedDAG M S K (rawGcStep D) :=
  rawGcStep_preserve_index_pred (fun k ↦ (encNat k).length ≤ K)
    (fun _ _ hab hb ↦ (length_encNat_mono hab).trans hb) hD.1 hD.2.1 hD.2.2.1 hD.2.2.2

private theorem length_encRawDAG_of_bounded {M S B : ℕ} {D : RawDAG}
    (hD : D.Bounded M S B) :
    (encRawDAG D).length ≤ 2 * M + 2 * S * (12 * (B + 1) + 57) + 2 * (B + 1) + 10 := by
  rcases hD with ⟨hM, hS, hG, hO⟩
  refine length_encRawDAG_of_bitBounded ⟨hM, hS, fun g hg ↦ ?_,
    (length_encNat_mono hO).trans (length_encNat_le_add_one B)⟩
  exact ⟨(length_encNat_mono (hG g hg).1).trans (length_encNat_le_add_one B),
    (length_encNat_mono (hG g hg).2).trans (length_encNat_le_add_one B)⟩

private theorem length_encRawState_of_bounded {M S B : ℕ} {st : RawState}
    (h1 : st.2.1.length ≤ M) (hD : st.2.2.2.1.Bounded M S B)
    (hstk_len : st.2.2.2.2.length ≤ M) (hstk_mem : ∀ pb ∈ st.2.2.2.2, pb.1 ≤ M) :
    (encRawState st).length ≤
      2 * M + 4 * (2 * M + 2 * S * (12 * (B + 1) + 57) + 2 * (B + 1) + 10) +
        M * (4 * M + 5) + 10 := by
  have hdag := length_encRawDAG_of_bounded hD
  have hstk : (encList (encPair encUnary encBool) st.2.2.2.2).length ≤ M * (4 * M + 5) := by
    have hl := length_encList_le (encPair encUnary encBool) st.2.2.2.2 (b := 2 * M + 2)
      fun pb hpb ↦ by
        simp only [length_encPair, encUnary_apply, List.length_replicate, encBool_apply,
          List.length_singleton]
        have := hstk_mem pb hpb
        omega
    have hm : st.2.2.2.2.length * (4 * M + 5) ≤ M * (4 * M + 5) := Nat.mul_le_mul_right _ hstk_len
    nlinarith
  have hp1 : (encRawState st).length =
      2 * (encBool st.1).length + 1 +
        (encPair encBits (encPair encBool (encPair encRawDAG
          (encList (encPair encUnary encBool)))) st.2).length := length_encPair st
  have hp2 : (encPair encBits (encPair encBool (encPair encRawDAG
        (encList (encPair encUnary encBool)))) st.2).length =
      2 * (encBits st.2.1).length + 1 +
        (encPair encBool (encPair encRawDAG
          (encList (encPair encUnary encBool))) st.2.2).length := length_encPair st.2
  have hp3 : (encPair encBool (encPair encRawDAG
        (encList (encPair encUnary encBool))) st.2.2).length =
      2 * (encBool st.2.2.1).length + 1 +
        (encPair encRawDAG (encList (encPair encUnary encBool)) st.2.2.2).length :=
    length_encPair st.2.2
  have hp4 : (encPair encRawDAG (encList (encPair encUnary encBool)) st.2.2.2).length =
      2 * (encRawDAG st.2.2.2.1).length + 1 +
        (encList (encPair encUnary encBool) st.2.2.2.2).length := length_encPair st.2.2.2
  have hb1 : (encBool st.1).length = 1 := by simp [encBool_apply]
  have hb2 : (encBool st.2.2.1).length = 1 := by simp [encBool_apply]
  have hbits : (encBits st.2.1).length = st.2.1.length := rfl
  nlinarith

/-! ## 2. Polynomial-Time Certification of Raw DAG Primitives -/

private theorem cp_rawNegVal :
    ComputableInPolyTime rawNegVal encRawVal encRawVal := by
  have h : ComputableInPolyTime (fun v : RawVal ↦ (v.1, v.2.1, v.2.2.1, !v.2.2.2))
      encRawVal encRawVal := by
    polytime
  exact h.of_enc_eq fun _ ↦ rfl

private theorem cp_rawSmartBin :
    ComputableInPolyTime
      (fun p : List RawGate × Bool × RawVal × RawVal ↦ rawSmartBin p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encList encRawGate) (encPair encBool (encPair encRawVal encRawVal)))
      (encPair (encList encRawGate) encRawVal) := by
  have h : ComputableInPolyTime
      (fun p : List RawGate × Bool × RawVal × RawVal ↦
        if p.2.2.1.1 then
          if p.2.2.1.2.2.2 == p.2.1 then (p.1, (true, false, 0, p.2.1))
          else (p.1, p.2.2.2)
        else if p.2.2.2.1 then
          if p.2.2.2.2.2.2 == p.2.1 then (p.1, (true, false, 0, p.2.1))
          else (p.1, p.2.2.1)
        else if (p.2.2.1.2.1 == p.2.2.2.2.1) && (p.2.2.1.2.2.1 == p.2.2.2.2.2.1) then
          if p.2.2.1.2.2.2 == p.2.2.2.2.2.2 then (p.1, p.2.2.1)
          else (p.1, (true, false, 0, p.2.1))
        else
          (p.1 ++ [(p.2.1, p.2.2.1, p.2.2.2)], (false, true, p.1.length, false)))
      (encPair (encList encRawGate) (encPair encBool (encPair encRawVal encRawVal)))
      (encPair (encList encRawGate) encRawVal) := by
    polytime
  exact h.of_enc_eq fun _ ↦ rfl

private theorem cp_rawMapWire :
    ComputableInPolyTime
      (fun p : ℕ × List RawVal × ℕ ↦ rawMapWire p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encRawVal) encNat)) encRawVal := by
  have pN : ComputableInPolyTime (fun p : ℕ × List RawVal × ℕ ↦ p.1)
      (encPair encUnary (encPair (encList encRawVal) encNat)) encUnary :=
    ComputableInPolyTime.fst encUnary (encPair (encList encRawVal) encNat)
  have pWm : ComputableInPolyTime (fun p : ℕ × List RawVal × ℕ ↦ p.2.1)
      (encPair encUnary (encPair (encList encRawVal) encNat)) (encList encRawVal) :=
    (ComputableInPolyTime.snd encUnary (encPair (encList encRawVal) encNat)).fst'
  have pW : ComputableInPolyTime (fun p : ℕ × List RawVal × ℕ ↦ p.2.2)
      (encPair encUnary (encPair (encList encRawVal) encNat)) encNat :=
    (ComputableInPolyTime.snd encUnary (encPair (encList encRawVal) encNat)).snd'
  have hlt := ComputableInPolyTime.binary_lt' pW (ComputableInPolyTime.unary_to_binary.comp pN)
  have hsub := ComputableInPolyTime.binary_sub' pW (ComputableInPolyTime.unary_to_binary.comp pN)
  have hget := ComputableInPolyTime.listGetD_binary (encA := encRawVal)
    (encL := encList encRawVal) defaultRawVal pWm hsub
  have hinp : ComputableInPolyTime
      (fun p : ℕ × List RawVal × ℕ ↦ (false, false, p.2.2, false))
      (encPair encUnary (encPair (encList encRawVal) encNat)) encRawVal :=
    (ComputableInPolyTime.const false).prod
      ((ComputableInPolyTime.const false).prod (pW.prod (ComputableInPolyTime.const false)))
  exact (ComputableInPolyTime.ite_decide hlt hinp hget).of_enc_eq fun _ ↦ rfl

private theorem cp_rawCompileStep :
    ComputableInPolyTime
      (fun p : (ℕ × (List RawGate × List RawVal)) × (Boolean.Op × List ℕ) ↦
        rawCompileStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encPair (encList encRawGate) (encList encRawVal)))
        Boolean.encGate)
      (encPair (encList encRawGate) (encList encRawVal)) := by
  let encIn := encPair (encPair encUnary (encPair (encList encRawGate) (encList encRawVal)))
    Boolean.encGate
  have h1 := ComputableInPolyTime.fst
    (encPair encUnary (encPair (encList encRawGate) (encList encRawVal))) Boolean.encGate
  have h2 := ComputableInPolyTime.snd
    (encPair encUnary (encPair (encList encRawGate) (encList encRawVal))) Boolean.encGate
  have pN := h1.fst'
  have pGs := h1.snd'.fst'
  have pWm := h1.snd'.snd'
  have pOp := h2.fst'
  have pArgs := h2.snd'
  have hmap := cp_rawMapWire
  have hneg := cp_rawNegVal
  have hsb := cp_rawSmartBin
  have harg0 := ComputableInPolyTime.listGetDWithInput pArgs (ComputableInPolyTime.const 0) 0
  have harg1 := ComputableInPolyTime.listGetDWithInput pArgs (ComputableInPolyTime.const 1) 0
  have hw0 := hmap.comp (pN.prod (pWm.prod harg0))
  have hw1 := hmap.comp (pN.prod (pWm.prod harg1))
  let br : Boolean.Op → ((ℕ × (List RawGate × List RawVal)) × (Boolean.Op × List ℕ)) →
      List RawGate × List RawVal := fun op p ↦
    match op with
    | .const b => (p.1.2.1, p.1.2.2 ++ [(true, false, 0, b)])
    | .not => (p.1.2.1, p.1.2.2 ++ [rawNegVal (rawMapWire p.1.1 p.1.2.2 (p.2.2.getD 0 0))])
    | .and =>
      let sb := rawSmartBin p.1.2.1 false (rawMapWire p.1.1 p.1.2.2 (p.2.2.getD 0 0))
        (rawMapWire p.1.1 p.1.2.2 (p.2.2.getD 1 0))
      (sb.1, p.1.2.2 ++ [sb.2])
    | .or =>
      let sb := rawSmartBin p.1.2.1 true (rawMapWire p.1.1 p.1.2.2 (p.2.2.getD 0 0))
        (rawMapWire p.1.1 p.1.2.2 (p.2.2.getD 1 0))
      (sb.1, p.1.2.2 ++ [sb.2])
  have hbr : ∀ op, ComputableInPolyTime (br op) encIn
      (encPair (encList encRawGate) (encList encRawVal)) := by
    intro op
    cases op with
    | const b =>
      exact pGs.prod ((ComputableInPolyTime.snoc encRawVal).comp
        (pWm.prod (ComputableInPolyTime.const (true, false, 0, b))))
    | not =>
      exact pGs.prod ((ComputableInPolyTime.snoc encRawVal).comp (pWm.prod (hneg.comp hw0)))
    | and =>
      have hs := hsb.comp (pGs.prod ((ComputableInPolyTime.const false).prod (hw0.prod hw1)))
      exact hs.fst'.prod ((ComputableInPolyTime.snoc encRawVal).comp (pWm.prod hs.snd'))
    | or =>
      have hs := hsb.comp (pGs.prod ((ComputableInPolyTime.const true).prod (hw0.prod hw1)))
      exact hs.fst'.prod ((ComputableInPolyTime.snoc encRawVal).comp (pWm.prod hs.snd'))
  exact ComputableInPolyTime.finite_cases pOp hbr

private theorem rawCompile_take_enc_le
    (inp : ℕ × (List (Boolean.Op × List ℕ) × List ℕ)) (i : ℕ) :
    (encPair (encList encRawGate) (encList encRawVal)
      ((inp.2.1.take i).foldl (rawCompileStep inp.1) ([], []))).length ≤
      120 * ((encPair encUnary Boolean.encCode inp).length + 1) ^ 2 := by
  rcases inp with ⟨n, gates, outs⟩
  set L := (encPair encUnary Boolean.encCode (n, gates, outs)).length
  have hnL : n ≤ L := by
    have := length_le_encPair_left encUnary Boolean.encCode (n, gates, outs)
    simpa only [encUnary_apply, List.length_replicate] using this
  have hgL : gates.length ≤ L := by
    have h1 := length_le_encPair_right encUnary Boolean.encCode (n, gates, outs)
    have h2 := length_le_encPair_left (encList Boolean.encGate) (encList encNat) (gates, outs)
    have h3 := SizedListEncoding.length_le (encA := Boolean.encGate)
      (encL := encList Boolean.encGate) gates
    exact h3.trans (h2.trans h1)
  rcases rawCompile_take_bounded n L hnL gates hgL i with ⟨hr1, hr2, hrg, hrv⟩
  set res := (gates.take i).foldl (rawCompileStep n) ([], [])
  have hg_enc : (encList encRawGate res.1).length ≤ L * (2 * (6 * (2 * L + 1) + 28) + 1) := by
    have hl := length_encList_le encRawGate res.1 (b := 6 * (2 * L + 1) + 28) fun g hg ↦
      length_encRawGate_le_of_bitBound
        ((length_encNat_mono (hrg g hg).1).trans (length_encNat_le_add_one _))
        ((length_encNat_mono (hrg g hg).2).trans (length_encNat_le_add_one _))
    exact hl.trans (Nat.mul_le_mul_right _ hr1)
  have hv_enc : (encList encRawVal res.2).length ≤ L * (2 * (2 * (2 * L + 1) + 8) + 1) := by
    have hl := length_encList_le encRawVal res.2 (b := 2 * (2 * L + 1) + 8) fun v hv ↦ by
      rw [length_encRawVal]
      have := (length_encNat_mono (hrv v hv)).trans (length_encNat_le_add_one (2 * L))
      omega
    exact hl.trans (Nat.mul_le_mul_right _ hr2)
  rw [length_encPair]
  nlinarith

private theorem cp_rawCompile_fold :
    ComputableInPolyTime
      (fun inp : ℕ × (List (Boolean.Op × List ℕ) × List ℕ) ↦
        inp.2.1.foldl (rawCompileStep inp.1) ([], []))
      (encPair encUnary Boolean.encCode)
      (encPair (encList encRawGate) (encList encRawVal)) :=
  @ComputableInPolyTime.foldlWith _ _ _ _
    (encPair encUnary Boolean.encCode) Boolean.encGate
    (encPair (encList encRawGate) (encList encRawVal)) (encList Boolean.encGate) encUnary
    _ _ (fun inp ↦ inp.1) (fun inp ↦ inp.2.1) (fun _ ↦ ([], [])) rawCompileStep
    (ComputableInPolyTime.fst encUnary Boolean.encCode)
    ((ComputableInPolyTime.snd encUnary Boolean.encCode).fst')
    (ComputableInPolyTime.const ([], [])) cp_rawCompileStep
    (fun inp ↦ 120 * ((encPair encUnary Boolean.encCode inp).length + 1) ^ 2)
    (PolyBounded.of_forall_le 120 2 fun _ ↦ le_rfl)
    (fun inp i _ ↦ rawCompile_take_enc_le inp i)

private theorem cp_rawCompile :
    ComputableInPolyTime
      (fun inp : ℕ × (List (Boolean.Op × List ℕ) × List ℕ) ↦
        rawCompile inp.1 inp.2.1 inp.2.2)
      (encPair encUnary Boolean.encCode) encRawDAG := by
  have pN : ComputableInPolyTime
      (fun inp : ℕ × (List (Boolean.Op × List ℕ) × List ℕ) ↦ inp.1)
      (encPair encUnary Boolean.encCode) encUnary :=
    ComputableInPolyTime.fst encUnary Boolean.encCode
  have pOuts : ComputableInPolyTime
      (fun inp : ℕ × (List (Boolean.Op × List ℕ) × List ℕ) ↦ inp.2.2)
      (encPair encUnary Boolean.encCode) (encList encNat) :=
    (ComputableInPolyTime.snd encUnary Boolean.encCode).snd'
  have hout0 : ComputableInPolyTime
      (fun inp : ℕ × (List (Boolean.Op × List ℕ) × List ℕ) ↦ inp.2.2.getD 0 0)
      (encPair encUnary Boolean.encCode) encNat :=
    ComputableInPolyTime.listGetDWithInput pOuts (ComputableInPolyTime.const 0) 0
  have hout : ComputableInPolyTime
      (fun inp : ℕ × (List (Boolean.Op × List ℕ) × List ℕ) ↦
        rawMapWire inp.1 (inp.2.1.foldl (rawCompileStep inp.1) ([], [])).2 (inp.2.2.getD 0 0))
      (encPair encUnary Boolean.encCode) encRawVal :=
    cp_rawMapWire.comp' (pN.prod (cp_rawCompile_fold.snd'.prod hout0))
  have hres := pN.prod (cp_rawCompile_fold.fst'.prod hout)
  exact hres.of_enc_eq fun _ ↦ rfl

private theorem cp_rawValReadsGate :
    ComputableInPolyTime (fun p : RawVal × ℕ ↦ rawValReadsGate p.1 p.2)
      (encPair encRawVal encUnary) encBool := by
  let pV := ComputableInPolyTime.fst encRawVal encUnary
  let pD := ComputableInPolyTime.snd encRawVal encUnary
  have heq := ComputableInPolyTime.beq pV.snd'.snd'.fst'
    (ComputableInPolyTime.unary_to_binary.comp pD)
  have hb := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_not.comp pV.fst').prod pV.snd'.fst')
  exact (ComputableInPolyTime.bool_and.comp (hb.prod heq)).of_enc_eq fun _ ↦ rfl

private theorem cp_rawGateReadsGate :
    ComputableInPolyTime (fun p : RawGate × ℕ ↦ rawGateReadsGate p.1 p.2)
      (encPair encRawGate encUnary) encBool := by
  let pG := ComputableInPolyTime.fst encRawGate encUnary
  let pD := ComputableInPolyTime.snd encRawGate encUnary
  have h1 := cp_rawValReadsGate
  exact (ComputableInPolyTime.bool_or' (h1.comp (pG.snd'.fst'.prod pD))
    (h1.comp (pG.snd'.snd'.prod pD))).of_enc_eq fun _ ↦ rfl

private theorem cp_rawGateHasReader :
    ComputableInPolyTime (fun p : RawDAG × ℕ ↦ rawGateHasReader p.1 p.2)
      (encPair encRawDAG encUnary) encBool := by
  let pDAG := ComputableInPolyTime.fst encRawDAG encUnary
  let pD := ComputableInPolyTime.snd encRawDAG encUnary
  have hrg := cp_rawGateReadsGate
  have hrv := cp_rawValReadsGate
  have hany : ComputableInPolyTime
      (fun p : RawDAG × ℕ ↦ p.1.2.1.any fun g ↦ rawGateReadsGate g p.2)
      (encPair encRawDAG encUnary) encBool :=
    ComputableInPolyTime.anyWith (encP := encUnary) (encA := encRawGate)
      (test := fun q : ℕ × RawGate ↦ rawGateReadsGate q.2 q.1)
      (hrg.comp ((ComputableInPolyTime.snd encUnary encRawGate).prod
        (ComputableInPolyTime.fst encUnary encRawGate)))
      pD pDAG.snd'.fst'
  have hout := hrv.comp (pDAG.snd'.snd'.prod pD)
  exact (ComputableInPolyTime.bool_or' hout hany).of_enc_eq fun _ ↦ rfl

private theorem cp_rawShiftVal :
    ComputableInPolyTime (fun p : ℕ × RawVal ↦ rawShiftVal p.1 p.2)
      (encPair encUnary encRawVal) encRawVal := by
  have pD := ComputableInPolyTime.fst encUnary encRawVal
  have pV := ComputableInPolyTime.snd encUnary encRawVal
  have hd := ComputableInPolyTime.unary_to_binary.comp pD
  have hidx := pV.snd'.snd'.fst'
  have hlt := ComputableInPolyTime.binary_lt' hidx hd
  have hsub := ComputableInPolyTime.binary_sub' hidx (ComputableInPolyTime.const 1)
  have hnewIdx := ComputableInPolyTime.ite_decide hlt hidx hsub
  have hshifted : ComputableInPolyTime
      (fun p : ℕ × RawVal ↦
        (false, true, if p.2.2.2.1 < p.1 then p.2.2.2.1 else p.2.2.2.1 - 1, p.2.2.2.2))
      (encPair encUnary encRawVal) encRawVal :=
    (ComputableInPolyTime.const false).prod
      ((ComputableInPolyTime.const true).prod (hnewIdx.prod pV.snd'.snd'.snd'))
  have hcond := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_not.comp pV.fst').prod pV.snd'.fst')
  exact (ComputableInPolyTime.ite' hcond hshifted pV).of_enc_eq fun _ ↦ rfl

private theorem cp_rawShiftGate :
    ComputableInPolyTime (fun p : ℕ × RawGate ↦ rawShiftGate p.1 p.2)
      (encPair encUnary encRawGate) encRawGate := by
  have pD := ComputableInPolyTime.fst encUnary encRawGate
  have pG := ComputableInPolyTime.snd encUnary encRawGate
  have hsv := cp_rawShiftVal
  exact (pG.fst'.prod ((hsv.comp (pD.prod pG.snd'.fst')).prod
    (hsv.comp (pD.prod pG.snd'.snd')))).of_enc_eq fun _ ↦ rfl

private def rawGcBody (D : RawDAG) (d : ℕ) : RawDAG :=
  (D.1,
    (List.range (D.2.1.length - 1)).map fun k ↦
      rawShiftGate d (D.2.1.getD (if k < d then k else k + 1) defaultRawGate),
    rawShiftVal d D.2.2)

private theorem cp_rawGcBody :
    ComputableInPolyTime (fun p : RawDAG × ℕ ↦ rawGcBody p.1 p.2)
      (encPair encRawDAG encUnary) encRawDAG := by
  have pDAG := ComputableInPolyTime.fst encRawDAG encUnary
  have pD := ComputableInPolyTime.snd encRawDAG encUnary
  have hmap : ComputableInPolyTime
      (fun p : RawDAG × ℕ ↦
        (List.range (p.1.2.1.length - 1)).map fun k ↦
          rawShiftGate p.2 (p.1.2.1.getD (if k < p.2 then k else k + 1) defaultRawGate))
      (encPair encRawDAG encUnary) (encList encRawGate) := by
    have hinner : ComputableInPolyTime
        (fun q : (RawDAG × ℕ) × ℕ ↦
          rawShiftGate q.1.2
            (q.1.1.2.1.getD (if q.2 < q.1.2 then q.2 else q.2 + 1) defaultRawGate))
        (encPair (encPair encRawDAG encUnary) encUnary) encRawGate := by
      have q1 := ComputableInPolyTime.fst (encPair encRawDAG encUnary) encUnary
      have qK := ComputableInPolyTime.snd (encPair encRawDAG encUnary) encUnary
      have hidx := ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.unary_lt' qK q1.snd')
        qK (ComputableInPolyTime.unary_succ.comp qK)
      have hget := ComputableInPolyTime.listGetDWithInput q1.fst'.snd'.fst' hidx defaultRawGate
      exact cp_rawShiftGate.comp' (q1.snd'.prod hget)
    exact ComputableInPolyTime.mapWith (encP := encPair encRawDAG encUnary) (encA := encUnary)
      (encB := encRawGate) hinner ComputableInPolyTime.id'
      (ComputableInPolyTime.unary_range'
        (ComputableInPolyTime.unary_sub'
          ((ComputableInPolyTime.length_list encRawGate).comp' pDAG.snd'.fst')
          (ComputableInPolyTime.const 1)))
  have hout := cp_rawShiftVal.comp' (pD.prod pDAG.snd'.snd')
  unfold rawGcBody
  exact pDAG.fst'.prod (hmap.prod hout)

private theorem cp_rawGcStep :
    ComputableInPolyTime rawGcStep encRawDAG encRawDAG := by
  have pId := ComputableInPolyTime.id' (encIn := encRawDAG)
  have hfind : ComputableInPolyTime
      (fun D : RawDAG ↦ (List.range D.2.1.length).find? fun d ↦ !rawGateHasReader D d)
      encRawDAG (encOption encUnary) :=
    ComputableInPolyTime.findWithInput
      (ComputableInPolyTime.unary_range'
        ((ComputableInPolyTime.length_list encRawGate).comp' pId.snd'.fst'))
      (ComputableInPolyTime.bool_not.comp' cp_rawGateHasReader)
  have hopt := ComputableInPolyTime.optionElimWithInput hfind ComputableInPolyTime.id' cp_rawGcBody
  refine hopt.of_enc_eq fun D ↦ congrArg encRawDAG ?_
  cases h : (List.range D.2.1.length).find? (fun d ↦ !rawGateHasReader D d) with
  | none => exact rawGcStep_of_find_none h
  | some d => exact rawGcStep_of_find_some h

private theorem cp_rawGc : ComputableInPolyTime rawGc encRawDAG encRawDAG := by
  let pId := ComputableInPolyTime.id' (encIn := encRawDAG)
  have hstep := cp_rawGcStep
  have h : ComputableInPolyTime (fun D : RawDAG ↦ rawGcStep^[D.2.1.length] D)
      encRawDAG encRawDAG := by
    refine ComputableInPolyTime.iterate
      ((ComputableInPolyTime.length_list encRawGate).comp pId.snd'.fst')
      ComputableInPolyTime.id' hstep
      (bound := fun D ↦ 130 * ((encRawDAG D).length + 1) ^ 2)
      (PolyBounded.of_forall_le 130 2 fun _ ↦ le_rfl) ?_
    intro D i _
    have hiter : ∀ k, BitBoundedDAG (encRawDAG D).length (encRawDAG D).length
        (encRawDAG D).length (rawGcStep^[k] D) := by
      intro k
      induction k with
      | zero => exact bitBoundedDAG_of_encLength D
      | succ k ih => rw [Function.iterate_succ_apply']; exact bitBoundedDAG_rawGcStep ih
    have h := length_encRawDAG_of_bitBounded (hiter i)
    set L := (encRawDAG D).length
    nlinarith
  exact h.of_enc_eq fun _ ↦ rfl

private theorem cp_rawRestrictVal :
    ComputableInPolyTime
      (fun p : (ℕ × Bool) × List RawVal × RawVal ↦ rawRestrictVal p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encBool) (encPair (encList encRawVal) encRawVal))
      encRawVal := by
  have h1 := ComputableInPolyTime.fst (encPair encUnary encBool)
    (encPair (encList encRawVal) encRawVal)
  have h2 := ComputableInPolyTime.snd (encPair encUnary encBool)
    (encPair (encList encRawVal) encRawVal)
  have pP := h1.fst'
  have pB := h1.snd'
  have pGm := h2.fst'
  have pV := h2.snd'
  have hneg := cp_rawNegVal
  have hpBin := ComputableInPolyTime.unary_to_binary.comp pP
  have hidx := pV.snd'.snd'.fst'
  have hget := ComputableInPolyTime.listGetD_binary (encA := encRawVal)
    (encL := encList encRawVal) defaultRawVal pGm hidx
  have hgateBr := ComputableInPolyTime.ite' pV.snd'.snd'.snd' (hneg.comp hget) hget
  have hbeq := ComputableInPolyTime.beq hidx hpBin
  have hlt := ComputableInPolyTime.binary_lt' hidx hpBin
  have hsub := ComputableInPolyTime.binary_sub' hidx (ComputableInPolyTime.const 1)
  have hcompIdx := ComputableInPolyTime.ite_decide hlt hidx hsub
  have hconstB : ComputableInPolyTime
      (fun p : (ℕ × Bool) × List RawVal × RawVal ↦ (true, false, 0, p.1.2))
      (encPair (encPair encUnary encBool) (encPair (encList encRawVal) encRawVal)) encRawVal :=
    (ComputableInPolyTime.const true).prod
      ((ComputableInPolyTime.const false).prod ((ComputableInPolyTime.const 0).prod pB))
  have hinpNew : ComputableInPolyTime
      (fun p : (ℕ × Bool) × List RawVal × RawVal ↦
        (false, false, if p.2.2.2.2.1 < p.1.1 then p.2.2.2.2.1 else p.2.2.2.2.1 - 1, false))
      (encPair (encPair encUnary encBool) (encPair (encList encRawVal) encRawVal)) encRawVal :=
    (ComputableInPolyTime.const false).prod
      ((ComputableInPolyTime.const false).prod
        (hcompIdx.prod (ComputableInPolyTime.const false)))
  have hinpW := ComputableInPolyTime.ite' hbeq hconstB hinpNew
  have hinpBr := ComputableInPolyTime.ite' pV.snd'.snd'.snd' (hneg.comp hinpW) hinpW
  exact (ComputableInPolyTime.ite' pV.fst' pV
    (ComputableInPolyTime.ite' pV.snd'.fst' hgateBr hinpBr)).of_enc_eq fun _ ↦ rfl

private theorem cp_rawRestrictStep :
    ComputableInPolyTime
      (fun p : ((ℕ × Bool) × (List RawGate × List RawVal)) × RawGate ↦
        rawRestrictStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair
        (encPair (encPair encUnary encBool) (encPair (encList encRawGate) (encList encRawVal)))
        encRawGate)
      (encPair (encList encRawGate) (encList encRawVal)) := by
  have h1 := ComputableInPolyTime.fst
    (encPair (encPair encUnary encBool)
      (encPair (encList encRawGate) (encList encRawVal))) encRawGate
  have pG := ComputableInPolyTime.snd
    (encPair (encPair encUnary encBool)
      (encPair (encList encRawGate) (encList encRawVal))) encRawGate
  let pPB := h1.fst'
  let pGs := h1.snd'.fst'
  let pGm := h1.snd'.snd'
  have hrv := cp_rawRestrictVal
  have hsb := cp_rawSmartBin
  have hu := hrv.comp (pPB.prod (pGm.prod pG.snd'.fst'))
  have hv := hrv.comp (pPB.prod (pGm.prod pG.snd'.snd'))
  have hs := hsb.comp (pGs.prod (pG.fst'.prod (hu.prod hv)))
  exact (hs.fst'.prod ((ComputableInPolyTime.snoc encRawVal).comp
    (pGm.prod hs.snd'))).of_enc_eq fun _ ↦ rfl

private theorem cp_rawRestrictRaw :
    ComputableInPolyTime (fun p : RawDAG × ℕ × Bool ↦ rawRestrictRaw p.1 p.2.1 p.2.2)
      (encPair encRawDAG (encPair encUnary encBool)) encRawDAG := by
  let pDAG := ComputableInPolyTime.fst encRawDAG (encPair encUnary encBool)
  let pPB := ComputableInPolyTime.snd encRawDAG (encPair encUnary encBool)
  have hstep := cp_rawRestrictStep
  have hrv := cp_rawRestrictVal
  have hfold : ComputableInPolyTime
      (fun p : RawDAG × ℕ × Bool ↦ p.1.2.1.foldl (rawRestrictStep p.2.1 p.2.2) ([], []))
      (encPair encRawDAG (encPair encUnary encBool))
      (encPair (encList encRawGate) (encList encRawVal)) := by
    refine ComputableInPolyTime.foldlWith (encA := encRawGate) (encL := encList encRawGate)
      (par := fun p : RawDAG × ℕ × Bool ↦ p.2) (list := fun p ↦ p.1.2.1)
      (init := fun _ ↦ ([], [])) (step := fun pb acc g ↦ rawRestrictStep pb.1 pb.2 acc g)
      pPB pDAG.snd'.fst' (ComputableInPolyTime.const ([], [])) hstep
      (B := fun p ↦ 120 * ((encPair encRawDAG (encPair encUnary encBool) p).length + 1) ^ 2)
      (PolyBounded.of_forall_le 120 2 fun _ ↦ le_rfl) ?_
    rintro ⟨D, p, b⟩ i hi
    set L := (encPair encRawDAG (encPair encUnary encBool) (D, p, b)).length
    have hDL : (encRawDAG D).length ≤ L :=
      length_le_encPair_left encRawDAG (encPair encUnary encBool) (D, p, b)
    have hbb := bitBoundedDAG_of_encLength D
    have hK : ∀ g ∈ D.2.1,
        (encNat g.2.1.2.2.1).length ≤ L + 1 ∧ (encNat g.2.2.2.2.1).length ≤ L + 1 :=
      fun g hg ↦ ⟨(hbb.2.2.1 g hg).1.trans (by omega), (hbb.2.2.1 g hg).2.trans (by omega)⟩
    have htk : (D.2.1.take i).length ≤ L := by have := hbb.2.1; simp; omega
    rcases rawRestrictStep_foldl_preserve_index_pred (fun k ↦ (encNat k).length ≤ L + 1)
        (fun _ _ hab hb ↦ (length_encNat_mono hab).trans hb)
        (fun k hk ↦ (length_encNat_mono hk).trans (length_encNat_le_add_one L))
        p b (D.2.1.take i) htk (fun g hg ↦ hK g (List.mem_of_mem_take hg)) with
      ⟨hr1, hr2, hrg, hrv2⟩
    set res := (D.2.1.take i).foldl (rawRestrictStep p b) ([], [])
    have hg_enc : (encList encRawGate res.1).length ≤ L * (2 * (6 * (L + 1) + 28) + 1) := by
      have hl := length_encList_le encRawGate res.1 (b := 6 * (L + 1) + 28) fun g hg ↦
        length_encRawGate_le_of_bitBound (hrg g hg).1 (hrg g hg).2
      exact hl.trans (Nat.mul_le_mul_right _ hr1)
    have hv_enc : (encList encRawVal res.2).length ≤ L * (2 * (2 * (L + 1) + 8) + 1) := by
      have hl := length_encList_le encRawVal res.2 (b := 2 * (L + 1) + 8) fun v hv ↦ by
        rw [length_encRawVal]; have := hrv2 v hv; omega
      exact hl.trans (Nat.mul_le_mul_right _ hr2)
    rw [length_encPair]
    nlinarith
  have hout := hrv.comp (pPB.prod (hfold.snd'.prod pDAG.snd'.snd'))
  exact ((ComputableInPolyTime.unary_sub' pDAG.fst' (ComputableInPolyTime.const 1)).prod
    (hfold.fst'.prod hout)).of_enc_eq fun _ ↦ rfl

private theorem cp_rawRestrict :
    ComputableInPolyTime (fun p : RawDAG × ℕ × Bool ↦ rawRestrict p.1 p.2.1 p.2.2)
      (encPair encRawDAG (encPair encUnary encBool)) encRawDAG :=
  cp_rawGc.comp cp_rawRestrictRaw

private theorem cp_rawEvalVal :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × RawVal ↦ rawEvalVal p.1 p.2.1 p.2.2)
      (encPair encBits (encPair encBits encRawVal)) encBool := by
  let pX := ComputableInPolyTime.fst encBits (encPair encBits encRawVal)
  let p2 := ComputableInPolyTime.snd encBits (encPair encBits encRawVal)
  let pVals := p2.fst'
  let pV := p2.snd'
  have hgi := ComputableInPolyTime.binary_min_unary'
    (ComputableInPolyTime.length_bits.comp pVals) pV.snd'.snd'.fst'
  have hxi := ComputableInPolyTime.binary_min_unary'
    (ComputableInPolyTime.length_bits.comp pX) pV.snd'.snd'.fst'
  have hgb := ComputableInPolyTime.bitsGetDWithInput pVals hgi false
  have hxb := ComputableInPolyTime.bitsGetDWithInput pX hxi false
  have hbase := ComputableInPolyTime.ite' pV.snd'.fst' hgb hxb
  have hxor := ComputableInPolyTime.bool_xor.comp (hbase.prod pV.snd'.snd'.snd')
  exact (ComputableInPolyTime.ite' pV.fst' pV.snd'.snd'.snd' hxor).of_enc_eq fun _ ↦ rfl

private theorem cp_rawEval :
    ComputableInPolyTime (fun p : RawDAG × List Bool ↦ rawEval p.1 p.2)
      (encPair encRawDAG encBits) encBool := by
  let pDAG := ComputableInPolyTime.fst encRawDAG encBits
  let pX := ComputableInPolyTime.snd encRawDAG encBits
  have hev := cp_rawEvalVal
  have hstep : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × RawGate ↦
        q.1.2 ++ [evalBinBool q.2.1 (rawEvalVal q.1.1 q.1.2 q.2.2.1)
          (rawEvalVal q.1.1 q.1.2 q.2.2.2)])
      (encPair (encPair encBits encBits) encRawGate) encBits := by
    let q1 := ComputableInPolyTime.fst (encPair encBits encBits) encRawGate
    let qG := ComputableInPolyTime.snd (encPair encBits encBits) encRawGate
    have ha := hev.comp (q1.fst'.prod (q1.snd'.prod qG.snd'.fst'))
    have hb := hev.comp (q1.fst'.prod (q1.snd'.prod qG.snd'.snd'))
    have hbin : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × RawGate ↦
          evalBinBool q.2.1 (rawEvalVal q.1.1 q.1.2 q.2.2.1) (rawEvalVal q.1.1 q.1.2 q.2.2.2))
        (encPair (encPair encBits encBits) encRawGate) encBool :=
      (ComputableInPolyTime.ite' qG.fst'
        (ComputableInPolyTime.bool_or' ha hb)
        (ComputableInPolyTime.bool_and.comp (ha.prod hb))).of_enc_eq fun _ ↦ rfl
    exact ComputableInPolyTime.bitsAppend q1.snd'
      (ComputableInPolyTime.bitsCons hbin (ComputableInPolyTime.const []))
  have hfold : ComputableInPolyTime
      (fun p : RawDAG × List Bool ↦
        p.1.2.1.foldl (fun acc g ↦
          acc ++ [evalBinBool g.1 (rawEvalVal p.2 acc g.2.1) (rawEvalVal p.2 acc g.2.2)]) [])
      (encPair encRawDAG encBits) encBits :=
    ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encRawGate)
      (encL := encList encRawGate)
      (par := fun p : RawDAG × List Bool ↦ p.2) (list := fun p ↦ p.1.2.1)
      (init := fun _ ↦ [])
      (step := fun x acc g ↦ acc ++ [evalBinBool g.1 (rawEvalVal x acc g.2.1)
        (rawEvalVal x acc g.2.2)])
      pX pDAG.snd'.fst' (ComputableInPolyTime.const []) hstep
      (growth := fun _ ↦ 1) (PolyBounded.const 1) fun _ acc _ _ ↦ by
        simp [encBits]
  exact (hev.comp (pX.prod (hfold.prod pDAG.snd'.snd'))).of_enc_eq fun _ ↦ rfl

private theorem cp_rawParity : ComputableInPolyTime rawParity encBits encBool :=
  (ComputableInPolyTime.bitsFoldlWithInput xor ComputableInPolyTime.id'
    (ComputableInPolyTime.const false)).of_enc_eq fun _ ↦ rfl

private theorem cp_rawInsertBit :
    ComputableInPolyTime (fun p : (ℕ × Bool) × List Bool ↦ rawInsertBit p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBool) encBits) encBits := by
  let pXs := ComputableInPolyTime.snd (encPair encUnary encBool) encBits
  have h : ComputableInPolyTime
      (fun p : (ℕ × Bool) × List Bool ↦
        (List.range (p.2.length + 1)).map fun i ↦
          if i == p.1.1 then p.1.2 else p.2.getD (if i < p.1.1 then i else i - 1) false)
      (encPair (encPair encUnary encBool) encBits) encBits := by
    refine ComputableInPolyTime.mapToBitsWithInput
      (ComputableInPolyTime.unary_range'
        (ComputableInPolyTime.unary_succ.comp (ComputableInPolyTime.length_bits.comp pXs))) ?_
    let q1 := ComputableInPolyTime.fst (encPair (encPair encUnary encBool) encBits) encUnary
    let qI := ComputableInPolyTime.snd (encPair (encPair encUnary encBool) encBits) encUnary
    have hbeq := ComputableInPolyTime.unary_beq qI q1.fst'.fst'
    have hlt := ComputableInPolyTime.unary_lt' qI q1.fst'.fst'
    have hsub := ComputableInPolyTime.unary_sub' qI (ComputableInPolyTime.const 1)
    have hidx := ComputableInPolyTime.ite_decide hlt qI hsub
    have hget := ComputableInPolyTime.bitsGetDWithInput q1.snd' hidx false
    exact ComputableInPolyTime.ite' hbeq q1.fst'.snd' hget
  exact h.of_enc_eq fun _ ↦ rfl

private theorem cp_rawFlipBit :
    ComputableInPolyTime (fun p : List Bool × ℕ ↦ rawFlipBit p.1 p.2)
      (encPair encBits encUnary) encBits := by
  let pXs := ComputableInPolyTime.fst encBits encUnary
  have h : ComputableInPolyTime
      (fun p : List Bool × ℕ ↦
        (List.range p.1.length).map fun i ↦
          if i == p.2 then !(p.1.getD i false) else p.1.getD i false)
      (encPair encBits encUnary) encBits := by
    refine ComputableInPolyTime.mapToBitsWithInput
      (ComputableInPolyTime.unary_range' (ComputableInPolyTime.length_bits.comp pXs)) ?_
    let q1 := ComputableInPolyTime.fst (encPair encBits encUnary) encUnary
    let qI := ComputableInPolyTime.snd (encPair encBits encUnary) encUnary
    have hbeq := ComputableInPolyTime.unary_beq qI q1.snd'
    have hget := ComputableInPolyTime.bitsGetDWithInput q1.fst' qI false
    exact ComputableInPolyTime.ite' hbeq (ComputableInPolyTime.bool_not.comp hget) hget
  exact h.of_enc_eq fun _ ↦ rfl

private theorem cp_rawValIsInput :
    ComputableInPolyTime (fun p : RawVal × ℕ ↦ rawValIsInput p.1 p.2)
      (encPair encRawVal encUnary) encBool := by
  let pV := ComputableInPolyTime.fst encRawVal encUnary
  let pP := ComputableInPolyTime.snd encRawVal encUnary
  have heq := ComputableInPolyTime.beq pV.snd'.snd'.fst'
    (ComputableInPolyTime.unary_to_binary.comp pP)
  have hb := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_not.comp pV.fst').prod
      (ComputableInPolyTime.bool_not.comp pV.snd'.fst'))
  exact (ComputableInPolyTime.bool_and.comp (hb.prod heq)).of_enc_eq fun _ ↦ rfl

private theorem cp_rawGateReadsInput :
    ComputableInPolyTime (fun p : RawGate × ℕ ↦ rawGateReadsInput p.1 p.2)
      (encPair encRawGate encUnary) encBool := by
  let pG := ComputableInPolyTime.fst encRawGate encUnary
  let pP := ComputableInPolyTime.snd encRawGate encUnary
  have h1 := cp_rawValIsInput
  exact (ComputableInPolyTime.bool_or' (h1.comp (pG.snd'.fst'.prod pP))
    (h1.comp (pG.snd'.snd'.prod pP))).of_enc_eq fun _ ↦ rfl

private theorem cp_rawFixingVal :
    ComputableInPolyTime (fun p : RawGate × ℕ ↦ rawFixingVal p.1 p.2)
      (encPair encRawGate encUnary) encBool := by
  let pG := ComputableInPolyTime.fst encRawGate encUnary
  let pP := ComputableInPolyTime.snd encRawGate encUnary
  have h1 := cp_rawValIsInput
  exact (ComputableInPolyTime.ite' (h1.comp (pG.snd'.fst'.prod pP))
    (ComputableInPolyTime.bool_xor.comp (pG.fst'.prod pG.snd'.fst'.snd'.snd'.snd'))
    (ComputableInPolyTime.bool_xor.comp
      (pG.fst'.prod pG.snd'.snd'.snd'.snd'.snd'))).of_enc_eq fun _ ↦ rfl

private theorem cp_rawRefuteBase2 :
    ComputableInPolyTime (fun p : Bool × RawDAG ↦ rawRefuteBase2 p.1 p.2)
      (encPair encBool encRawDAG) encBits := by
  let pS := ComputableInPolyTime.fst encBool encRawDAG
  let pD := ComputableInPolyTime.snd encBool encRawDAG
  have hev := cp_rawEval
  have hpar := cp_rawParity
  have hchk : ∀ c : List Bool, ComputableInPolyTime
      (fun p : Bool × RawDAG ↦ rawEval p.2 c != xor p.1 (rawParity c))
      (encPair encBool encRawDAG) encBool := fun c ↦
    ComputableInPolyTime.bne
      (hev.comp (pD.prod (ComputableInPolyTime.const c)))
      (ComputableInPolyTime.bool_xor.comp (pS.prod (hpar.comp (ComputableInPolyTime.const c))))
  exact (ComputableInPolyTime.ite' (hchk [false, false]) (ComputableInPolyTime.const [false, false])
    (ComputableInPolyTime.ite' (hchk [false, true]) (ComputableInPolyTime.const [false, true])
      (ComputableInPolyTime.ite' (hchk [true, false]) (ComputableInPolyTime.const [true, false])
        (ComputableInPolyTime.const [true, true])))).of_enc_eq fun _ ↦ rfl

/-! ## 3. Polynomial-Time Certification of Algorithm 2 and Theorem `\label{thm:xor-refuter}` -/

private def rawRefuteP (Dt : RawDAG) : ℕ :=
  min Dt.1 (Dt.2.1.headD defaultRawGate).2.1.2.2.1

private def rawRefuteQ (Dt : RawDAG) : ℕ :=
  min Dt.1 (Dt.2.1.headD defaultRawGate).2.2.2.2.1

private def rawRefuteLaterPred (st : RawState) (g : ℕ) : Bool :=
  let Dt := rawGc st.2.2.2.1
  rawGateReadsInput (Dt.2.1.getD g defaultRawGate) (rawRefuteP Dt)

private def rawRefuteSome (st : RawState) (f : ℕ) : RawState :=
  let Dt := rawGc st.2.2.2.1
  let p := rawRefuteP Dt
  let bp := rawFixingVal (Dt.2.1.getD f defaultRawGate) p
  (false, st.2.1, xor st.2.2.1 bp, rawRestrict Dt p bp, (p, bp) :: st.2.2.2.2)

private def rawRefuteNone (st : RawState) : RawState :=
  let Dt := rawGc st.2.2.2.1
  let g0 := Dt.2.1.headD defaultRawGate
  let p := rawRefuteP Dt
  let q := rawRefuteQ Dt
  let bq := xor g0.1 g0.2.2.2.2.2
  let x0 := (List.range Dt.1).map fun i ↦ (i == q) && bq
  let res := if rawEval Dt x0 != xor st.2.2.1 (rawParity x0) then x0 else rawFlipBit x0 p
  (true, res, st.2.2.1, Dt, st.2.2.2.2)

private def rawRefuteEmpty (st : RawState) : RawState :=
  (false, st.2.1, st.2.2.1, rawRestrict (rawGc st.2.2.2.1) 0 false, (0, false) :: st.2.2.2.2)

private theorem cp_rawRefuteP :
    ComputableInPolyTime rawRefuteP encRawDAG encUnary := by
  have pD := ComputableInPolyTime.id' (encIn := encRawDAG)
  have hg0 := (ComputableInPolyTime.headD (encA := encRawGate) (encL := encList encRawGate)
    defaultRawGate).comp' pD.snd'.fst'
  unfold rawRefuteP
  exact ComputableInPolyTime.binary_min_unary' pD.fst' hg0.snd'.fst'.snd'.snd'.fst'

private theorem cp_rawRefuteQ :
    ComputableInPolyTime rawRefuteQ encRawDAG encUnary := by
  have pD := ComputableInPolyTime.id' (encIn := encRawDAG)
  have hg0 := (ComputableInPolyTime.headD (encA := encRawGate) (encL := encList encRawGate)
    defaultRawGate).comp' pD.snd'.fst'
  unfold rawRefuteQ
  exact ComputableInPolyTime.binary_min_unary' pD.fst' hg0.snd'.snd'.snd'.snd'.fst'

private theorem cp_rawRefuteLaterPred :
    ComputableInPolyTime (fun p : RawState × ℕ ↦ rawRefuteLaterPred p.1 p.2)
      (encPair encRawState encUnary) encBool := by
  have q1 := ComputableInPolyTime.fst encRawState encUnary
  have qG := ComputableInPolyTime.snd encRawState encUnary
  have hDt := cp_rawGc.comp' q1.snd'.snd'.snd'.fst'
  have hget := ComputableInPolyTime.listGetDWithInput hDt.snd'.fst' qG defaultRawGate
  have hp := cp_rawRefuteP.comp' hDt
  have h := cp_rawGateReadsInput.comp' (hget.prod hp)
  exact h.of_enc_eq fun _ ↦ rfl

private theorem cp_rawRefuteSome :
    ComputableInPolyTime (fun p : RawState × ℕ ↦ rawRefuteSome p.1 p.2)
      (encPair encRawState encUnary) encRawState := by
  have q1 := ComputableInPolyTime.fst encRawState encUnary
  have qF := ComputableInPolyTime.snd encRawState encUnary
  have hDt := cp_rawGc.comp' q1.snd'.snd'.snd'.fst'
  have hp := cp_rawRefuteP.comp' hDt
  have hget := ComputableInPolyTime.listGetDWithInput hDt.snd'.fst' qF defaultRawGate
  have hbp := cp_rawFixingVal.comp' (hget.prod hp)
  have hDnew := cp_rawRestrict.comp' (hDt.prod (hp.prod hbp))
  have hsign := ComputableInPolyTime.bool_xor.comp' (q1.snd'.snd'.fst'.prod hbp)
  have hstk := ComputableInPolyTime.cons' (hp.prod hbp) q1.snd'.snd'.snd'.snd'
  unfold rawRefuteSome
  exact (ComputableInPolyTime.const false).prod
    (q1.snd'.fst'.prod (hsign.prod (hDnew.prod hstk)))

private theorem cp_rawRefuteNone :
    ComputableInPolyTime rawRefuteNone encRawState encRawState := by
  have pSt := ComputableInPolyTime.id' (encIn := encRawState)
  have hDt := cp_rawGc.comp' pSt.snd'.snd'.snd'.fst'
  have hg0 := (ComputableInPolyTime.headD (encA := encRawGate) (encL := encList encRawGate)
    defaultRawGate).comp' hDt.snd'.fst'
  have hp := cp_rawRefuteP.comp' hDt
  have hq := cp_rawRefuteQ.comp' hDt
  have hbq := ComputableInPolyTime.bool_xor.comp' (hg0.fst'.prod hg0.snd'.snd'.snd'.snd'.snd')
  have hx0 : ComputableInPolyTime
      (fun st : RawState ↦
        let Dt := rawGc st.2.2.2.1
        let g0 := Dt.2.1.headD defaultRawGate
        (List.range Dt.1).map fun i ↦ (i == rawRefuteQ Dt) && xor g0.1 g0.2.2.2.2.2)
      encRawState encBits := by
    refine ComputableInPolyTime.mapToBitsWithInput
      (ComputableInPolyTime.unary_range' hDt.fst') ?_
    have q1 := ComputableInPolyTime.fst encRawState encUnary
    have qI := ComputableInPolyTime.snd encRawState encUnary
    exact ComputableInPolyTime.bool_and.comp'
      ((ComputableInPolyTime.unary_beq qI (hq.comp' q1)).prod (hbq.comp' q1))
  have hchk := ComputableInPolyTime.bne
    (cp_rawEval.comp' (hDt.prod hx0))
    (ComputableInPolyTime.bool_xor.comp' (pSt.snd'.snd'.fst'.prod (cp_rawParity.comp' hx0)))
  have hresBits := ComputableInPolyTime.ite' hchk hx0 (cp_rawFlipBit.comp' (hx0.prod hp))
  unfold rawRefuteNone
  exact (ComputableInPolyTime.const true).prod
    (hresBits.prod (pSt.snd'.snd'.fst'.prod (hDt.prod pSt.snd'.snd'.snd'.snd')))

private theorem cp_rawRefuteEmpty :
    ComputableInPolyTime rawRefuteEmpty encRawState encRawState := by
  have pSt := ComputableInPolyTime.id' (encIn := encRawState)
  have hDt := cp_rawGc.comp' pSt.snd'.snd'.snd'.fst'
  have hDnew := cp_rawRestrict.comp' (hDt.prod
    ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.const false)))
  have hstk := ComputableInPolyTime.cons' (ComputableInPolyTime.const (0, false))
    pSt.snd'.snd'.snd'.snd'
  unfold rawRefuteEmpty
  exact (ComputableInPolyTime.const false).prod
    (pSt.snd'.fst'.prod (pSt.snd'.snd'.fst'.prod (hDnew.prod hstk)))

private theorem cp_rawRefuteStep :
    ComputableInPolyTime rawRefuteStep encRawState encRawState := by
  have pSt := ComputableInPolyTime.id' (encIn := encRawState)
  have hDt := cp_rawGc.comp' pSt.snd'.snd'.snd'.fst'
  have hposFilter : ComputableInPolyTime
      (fun st : RawState ↦
        (List.range (rawGc st.2.2.2.1).2.1.length).filter (fun g ↦ decide (0 < g)))
      encRawState (encList encUnary) :=
    (ComputableInPolyTime.filter
      (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0)
        ComputableInPolyTime.id')).comp'
      (ComputableInPolyTime.unary_range'
        ((ComputableInPolyTime.length_list encRawGate).comp' hDt.snd'.fst'))
  have hlater := ComputableInPolyTime.findWithInput hposFilter cp_rawRefuteLaterPred
  have hnonempty := ComputableInPolyTime.optionElimWithInput hlater cp_rawRefuteNone
    cp_rawRefuteSome
  have hmain := ComputableInPolyTime.ite' pSt.fst' ComputableInPolyTime.id'
    (ComputableInPolyTime.ite'
      ((ComputableInPolyTime.listIsEmpty' encRawGate).comp' hDt.snd'.fst')
      cp_rawRefuteEmpty hnonempty)
  refine hmain.of_enc_eq fun st ↦ congrArg encRawState ?_
  rcases st with ⟨done, ans, sign, D, stack⟩
  cases done with
  | true => exact rawRefuteStep_done_true ans sign D stack
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hemp : (rawGc D).2.1.isEmpty with
    | true =>
      simp only [↓reduceIte]
      exact rawRefuteStep_empty ans sign D stack hemp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hfind : ((List.range (rawGc D).2.1.length).filter (fun g ↦ decide (0 < g))).find?
          (rawRefuteLaterPred (false, ans, sign, D, stack)) with
      | none => exact rawRefuteStep_none ans sign D stack hemp hfind
      | some f => exact rawRefuteStep_some ans sign D stack hemp hfind

private theorem cp_rawUnwind :
    ComputableInPolyTime (fun p : List (ℕ × Bool) × List Bool ↦ rawUnwind p.1 p.2)
      (encPair (encList (encPair encUnary encBool)) encBits) encBits := by
  have hins := cp_rawInsertBit
  exact (ComputableInPolyTime.foldl_of_bounded_growth (encA := encPair encUnary encBool)
    (encL := encList (encPair encUnary encBool))
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
    (hins.comp ((ComputableInPolyTime.snd encBits (encPair encUnary encBool)).prod
      (ComputableInPolyTime.fst encBits (encPair encUnary encBool))))
    (growth := 1) fun acc pb ↦ by
      simp [encBits]).of_enc_eq fun _ ↦ rfl

/-- The raw list-based Algorithm 2 refuter `rawRefuteParity` is computable in polynomial time. -/
theorem computableInPolyTime_rawRefuteParity :
    ComputableInPolyTime rawRefuteParity (encPair encUnary Boolean.encCode) encBits := by
  let pN := ComputableInPolyTime.fst encUnary Boolean.encCode
  have hcomp := cp_rawCompile
  have hev := cp_rawEval
  have hpar := cp_rawParity
  have hstep := cp_rawRefuteStep
  have hbase2 := cp_rawRefuteBase2
  have hunw := cp_rawUnwind
  have hfin : ComputableInPolyTime
      (fun inp : ℕ × (List (Boolean.Op × List ℕ) × List ℕ) ↦
        rawRefuteStep^[inp.1 - 2] (false, [], false, rawCompile inp.1 inp.2.1 inp.2.2, []))
      (encPair encUnary Boolean.encCode) encRawState := by
    refine ComputableInPolyTime.iterate
      (ComputableInPolyTime.unary_sub' pN (ComputableInPolyTime.const 2))
      ((ComputableInPolyTime.const false).prod
        ((ComputableInPolyTime.const []).prod
          ((ComputableInPolyTime.const false).prod
            (hcomp.prod (ComputableInPolyTime.const [])))))
      hstep
      (bound := fun inp ↦ 400 * ((encPair encUnary Boolean.encCode inp).length + 1) ^ 2)
      (PolyBounded.of_forall_le 400 2 fun _ ↦ le_rfl) ?_
    rintro ⟨n, gates, outs⟩ i hi
    set L := (encPair encUnary Boolean.encCode (n, gates, outs)).length
    have hnL : n ≤ L := by
      have := length_le_encPair_left encUnary Boolean.encCode (n, gates, outs)
      simpa only [encUnary_apply, List.length_replicate] using this
    have hgL : gates.length ≤ L := by
      have h1 := length_le_encPair_right encUnary Boolean.encCode (n, gates, outs)
      have h2 := length_le_encPair_left (encList Boolean.encGate) (encList encNat) (gates, outs)
      have h3 := SizedListEncoding.length_le (encA := Boolean.encGate)
        (encL := encList Boolean.encGate) gates
      exact h3.trans (h2.trans h1)
    have hiter : ∀ k,
        let st := rawRefuteStep^[k] (false, [], false, rawCompile n gates outs, [])
        st.2.1.length ≤ n ∧ st.2.2.2.1.Bounded n gates.length (n + gates.length) ∧
        st.2.2.2.2.length ≤ k ∧ ∀ pb ∈ st.2.2.2.2, pb.1 ≤ n := by
      intro k
      induction k with
      | zero =>
        exact ⟨Nat.zero_le _, rawCompile_bounded n gates outs, le_rfl, by simp⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact rawRefuteStep_bounded (Nat.le_add_left _ _) ih
    rcases hiter i with ⟨h1, hD, hstk_len, hstk_mem⟩
    have hlen := length_encRawState_of_bounded (M := n) (S := gates.length) (B := n + gates.length)
      h1 hD (hstk_len.trans (by omega)) hstk_mem
    nlinarith
  have hbase := ComputableInPolyTime.ite' hfin.fst' hfin.snd'.fst'
    (hbase2.comp (hfin.snd'.snd'.fst'.prod hfin.snd'.snd'.snd'.fst'))
  have hmain := hunw.comp (hfin.snd'.snd'.snd'.snd'.prod hbase)
  have hn1 : ComputableInPolyTime
      (fun inp : ℕ × (List (Boolean.Op × List ℕ) × List ℕ) ↦
        if rawEval (rawCompile inp.1 inp.2.1 inp.2.2) [false] != rawParity [false] then [false]
        else [true])
      (encPair encUnary Boolean.encCode) encBits :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.bne
        (hev.comp (hcomp.prod (ComputableInPolyTime.const [false])))
        (hpar.comp (ComputableInPolyTime.const [false])))
      (ComputableInPolyTime.const [false])
      (ComputableInPolyTime.const [true])
  exact (ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_beq pN (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const [])
    (ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_beq pN (ComputableInPolyTime.const 1))
      hn1 hmain)).of_enc_eq fun _ ↦ rfl

/-- **Polynomial-time computability of `refuteParity`**: the constructive De Morgan parity refuter
is computable in deterministic multi-tape Turing machine polynomial time with respect to the
canonical `CslibFrontier` Boolean circuit encoding `Boolean.encCircuit 1`. -/
theorem computableInPolyTime_refuteParity :
    ComputableInPolyTime
      (fun c : Σ n, Circuit Boolean.signature n 1 ↦ List.ofFn (refuteParity c.2))
      (Boolean.encCircuit 1) encBits := by
  have hraw := computableInPolyTime_rawRefuteParity.comp (Boolean.computableInPolyTime_arity_code 1)
  have heq : (rawRefuteParity ∘ fun c : Σ n, Circuit Boolean.signature n 1 ↦ (c.1, c.2.code)) =
      fun c : Σ n, Circuit Boolean.signature n 1 ↦ List.ofFn (refuteParity c.2) := by
    funext c
    exact rawRefuteParity_eq_refuteParity c
  rwa [heq] at hraw

/-- **Theorem `\label{thm:xor-refuter}` (Constructive Circuit Lower Bound for Parity)**:
there is a deterministic polynomial-time algorithm that, given any `n`-input De Morgan circuit `C`
with `n ≥ 2` and binary-gate size `< 3 * (n - 1)`, outputs an input `x ∈ {0, 1}^n` such that
`C(x) ≠ XOR_n(x)`. -/
theorem xor_constructive_lower_bound_polyTime :
    ∃ R : ∀ n, Circuit Boolean.signature n 1 → BitString n,
      ComputableInPolyTime
        (fun c : Σ n, Circuit Boolean.signature n 1 ↦ List.ofFn (R c.1 c.2))
        (Boolean.encCircuit 1) encBits ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (C : Circuit Boolean.signature n 1),
        C.program.cost Boolean.binaryCost < 3 * (n - 1) →
        C.eval Boolean.interpretation (R n C) 0 ≠ parity n (R n C) :=
  ⟨fun _ C ↦ refuteParity C, computableInPolyTime_refuteParity,
    fun _ hn C hlt ↦ refuteParity_spec hn C hlt⟩

/-- Total-size corollary of Theorem `\label{thm:xor-refuter}`: any De Morgan circuit with total
gate count `C.size < 3 * (n - 1)` is refuted in polynomial time by `refuteParity`. -/
theorem xor_constructive_lower_bound_polyTime_of_size_lt :
    ∃ R : ∀ n, Circuit Boolean.signature n 1 → BitString n,
      ComputableInPolyTime
        (fun c : Σ n, Circuit Boolean.signature n 1 ↦ List.ofFn (R c.1 c.2))
        (Boolean.encCircuit 1) encBits ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (C : Circuit Boolean.signature n 1),
        C.size < 3 * (n - 1) →
        C.eval Boolean.interpretation (R n C) 0 ≠ parity n (R n C) :=
  ⟨fun _ C ↦ refuteParity C, computableInPolyTime_refuteParity,
    fun _ hn C hlt ↦ refuteParity_of_size_lt hn C hlt⟩

end Papers.arxiv_2602_17942
