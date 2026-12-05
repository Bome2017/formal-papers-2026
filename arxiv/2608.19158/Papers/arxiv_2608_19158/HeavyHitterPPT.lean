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

public import Papers.arxiv_2608_19158.ApproxExpectation

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.Adaptive
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD

/-!
# Strict PPT Heavy-Hitter Finder for Quantum Query Weights

This module formalizes Corollary `claim:find_heavy` (`oracle-implications.tex:121-128`) of
`arXiv:2608.19158` via dyadic branch-and-prune over `approxSetSumProg`, uniformly supporting both
`PromiseBPP = PromiseBQP` and `PromiseQNC ⊆ PromiseQuasi` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2608_19158.incLSB`, `dyadicLoBits`, `dyadicHiBits`, `decodeLeafWord`:
  polynomial-time dyadic interval endpoint and leaf-word encoders on `(m + 1)`-bit LSB registers.
* `Papers.arxiv_2608_19158.heavyActiveCap`, `heavyEstConf`, `heavyHitterProg`:
  branch-and-prune heavy-hitter finder parameterized by a strict PPT circuit decider `dec`.

## Main results

* `Papers.arxiv_2608_19158.isPPTOn_heavyHitterProg`: strict PPT certificate for
  `heavyHitterProg`.
* `Papers.arxiv_2608_19158.heavyHitterProg_word_length_le`: every word returned in the support
  has length at most `C.queryWidth`.
* `Papers.arxiv_2608_19158.heavyHitterProg_correct`: unified error bound establishing both
  clauses of `claim:find_heavy` simultaneously.
* `Papers.arxiv_2608_19158.claim_find_heavy`: formal statement of Corollary `claim:find_heavy`
  assuming `PromiseBPP = PromiseBQP`.
-/

public section

open scoped BigOperators ENNReal
open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Complexity Cslib.Probability
open Turing.MultiTapeTM

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Dyadic Interval Bit-Vector Encoders and Leaf Decoding -/

/-- Index of the first `false` bit in `bits`, or `bits.length` if all bits are `true`. -/
@[expose] def firstFalseIdx (bits : List Bool) : ℕ :=
  ((List.range bits.length).find? fun i ↦ !bits.getD i false).getD bits.length

/-- Index of the first `true` bit in `bits`, or `bits.length` if all bits are `false`. -/
@[expose] def firstTrueIdx (bits : List Bool) : ℕ :=
  ((List.range bits.length).find? fun i ↦ bits.getD i false).getD bits.length

/-- Increment a little-endian bit vector by `1`, saturating at all `true` (`2^n - 1`). -/
@[expose] def incLSB (bits : List Bool) : List Bool :=
  let k := firstFalseIdx bits
  if k < bits.length then
    List.replicate k false ++ true :: bits.drop (k + 1)
  else
    List.replicate bits.length true

/-- Little-endian `(m + 1)`-bit lower endpoint of the dyadic interval indexed by MSB prefix `p`. -/
@[expose] def dyadicLoBits (m : ℕ) (p : List Bool) : List Bool :=
  List.replicate (m + 1 - p.length) false ++ p.reverse

/-- Little-endian `(m + 1)`-bit upper endpoint (capped at `2^(m+1) - 1`) of the dyadic interval
indexed by MSB prefix `p`. -/
@[expose] def dyadicHiBits (m : ℕ) (p : List Bool) : List Bool :=
  let r := p.reverse
  if firstFalseIdx r < r.length then
    List.replicate (m + 1 - p.length) false ++ incLSB r
  else
    List.replicate (m + 1) true

/-- Numeric lower endpoint `2 ^ (m + 1 - p.length) * lsbValue p.reverse`. -/
@[expose] def dyadicLo (m : ℕ) (p : List Bool) : ℕ :=
  2 ^ (m + 1 - p.length) * lsbValue p.reverse

/-- Numeric upper endpoint capped at `2 ^ (m + 1) - 1`. -/
@[expose] def dyadicHi (m : ℕ) (p : List Bool) : ℕ :=
  min (2 ^ (m + 1) - 1) (2 ^ (m + 1 - p.length) * (lsbValue p.reverse + 1))

/-- Decode an `(m + 1)`-bit MSB prefix leaf `p` (with `lsbValue p.reverse < 2^(m+1) - 1`) into
the unique query word `w` with `encodeQueryNat w = lsbValue p.reverse + 1`. -/
@[expose] def decodeLeafWord (p : List Bool) : List Bool :=
  let msb := (incLSB p.reverse).reverse
  let k := firstTrueIdx msb
  (msb.drop (k + 1)).reverse

private lemma lsbValue_append (u v : List Bool) :
    lsbValue (u ++ v) = lsbValue u + 2 ^ u.length * lsbValue v := by
  induction u with
  | nil => simp [lsbValue]
  | cons b rest ih =>
    simp only [List.cons_append, lsbValue, ih, List.length_cons, pow_succ]
    ring

private lemma lsbValue_replicate_false (k : ℕ) : lsbValue (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, lsbValue, ih]

private lemma lsbValue_replicate_true (k : ℕ) :
    lsbValue (List.replicate k true) = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, lsbValue, Bool.toNat_true, ih, pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 two_pos
    omega

private lemma lsbValue_inj_of_length_eq {u v : List Bool} (hlen : u.length = v.length)
    (hval : lsbValue u = lsbValue v) : u = v := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons _ _ => simp at hlen
  | cons a u' ih =>
    cases v with
    | nil => simp at hlen
    | cons b v' =>
      simp only [lsbValue] at hval
      have hab : a = b := by
        cases a <;> cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] at hval <;>
          first | rfl | omega
      subst hab
      congr 1
      exact ih (by simpa using hlen) (by omega)

lemma length_incLSB (bits : List Bool) : (incLSB bits).length = bits.length := by
  unfold incLSB
  dsimp only
  split_ifs with h
  · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_drop]
    omega
  · simp

private lemma firstFalseIdx_spec (bits : List Bool) :
    let k := firstFalseIdx bits
    k ≤ bits.length ∧
    (∀ j < k, bits.getD j false = true) ∧
    (k < bits.length → bits.getD k false = false) := by
  dsimp only [firstFalseIdx]
  cases hf : (List.range bits.length).find? fun i ↦ !bits.getD i false with
  | none =>
    simp only [Option.getD_none]
    refine ⟨le_rfl, fun j hj ↦ ?_, fun h ↦ absurd h (lt_irrefl _)⟩
    have hnf := List.find?_eq_none.mp hf j (List.mem_range.mpr hj)
    simpa using hnf
  | some k =>
    simp only [Option.getD_some]
    have hk_mem : k < bits.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hk_sat : bits.getD k false = false := by
      have := List.find?_some (p := fun i ↦ !bits.getD i false) hf; simpa using this
    obtain ⟨_, l₁, l₂, hsplit, hbef⟩ := List.find?_eq_some_iff_append.mp hf
    have hl₁_len : l₁.length = k := by
      have hget := congrArg (·[l₁.length]?) hsplit
      have hlt : l₁.length < bits.length := by
        have := congrArg List.length hsplit
        simp only [List.length_range, List.length_append, List.length_cons] at this
        omega
      simp only [List.getElem?_range hlt, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hget
      exact hget
    refine ⟨hk_mem.le, fun j hj ↦ ?_, fun _ ↦ hk_sat⟩
    have hj_mem : j ∈ l₁ := by
      have hget := congrArg (·[j]?) hsplit
      rw [List.getElem?_range (lt_trans hj hk_mem),
        List.getElem?_append_left (by omega)] at hget
      have hjl₁ : j < l₁.length := by omega
      rw [List.getElem?_eq_getElem hjl₁, Option.some.injEq] at hget
      rw [hget]
      exact List.getElem_mem hjl₁
    have hnb := hbef j hj_mem
    simpa using hnb

private lemma firstTrueIdx_spec (bits : List Bool) :
    let k := firstTrueIdx bits
    k ≤ bits.length ∧
    (∀ j < k, bits.getD j false = false) ∧
    (k < bits.length → bits.getD k false = true) := by
  dsimp only [firstTrueIdx]
  cases hf : (List.range bits.length).find? fun i ↦ bits.getD i false with
  | none =>
    simp only [Option.getD_none]
    refine ⟨le_rfl, fun j hj ↦ ?_, fun h ↦ absurd h (lt_irrefl _)⟩
    have hnf := List.find?_eq_none.mp hf j (List.mem_range.mpr hj)
    simpa using hnf
  | some k =>
    simp only [Option.getD_some]
    have hk_mem : k < bits.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hk_sat : bits.getD k false = true := List.find?_some (p := fun i ↦ bits.getD i false) hf
    obtain ⟨_, l₁, l₂, hsplit, hbef⟩ := List.find?_eq_some_iff_append.mp hf
    have hl₁_len : l₁.length = k := by
      have hget := congrArg (·[l₁.length]?) hsplit
      have hlt : l₁.length < bits.length := by
        have := congrArg List.length hsplit
        simp only [List.length_range, List.length_append, List.length_cons] at this
        omega
      simp only [List.getElem?_range hlt, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hget
      exact hget
    refine ⟨hk_mem.le, fun j hj ↦ ?_, fun _ ↦ hk_sat⟩
    have hj_mem : j ∈ l₁ := by
      have hget := congrArg (·[j]?) hsplit
      rw [List.getElem?_range (lt_trans hj hk_mem),
        List.getElem?_append_left (by omega)] at hget
      have hjl₁ : j < l₁.length := by omega
      rw [List.getElem?_eq_getElem hjl₁, Option.some.injEq] at hget
      rw [hget]
      exact List.getElem_mem hjl₁
    have hnb := hbef j hj_mem
    simpa using hnb

lemma lsbValue_incLSB (bits : List Bool) :
    lsbValue (incLSB bits) = min (2 ^ bits.length - 1) (lsbValue bits + 1) := by
  obtain ⟨hk_le, htrue, hfalse⟩ := firstFalseIdx_spec bits
  set k := firstFalseIdx bits
  by_cases hk : k < bits.length
  · have hbits_eq : bits = List.replicate k true ++ false :: bits.drop (k + 1) := by
      refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simp [hik]), List.getElem_replicate]
        have := htrue i hik
        rwa [List.getD_eq_getElem _ _ hi₁] at this
      · by_cases hieq : i = k
        · subst hieq
          simp only [List.getElem_append_right (by simp : (List.replicate k true).length ≤ k),
            List.length_replicate, Nat.sub_self, List.getElem_cons_zero]
          have := hfalse hk
          rwa [List.getD_eq_getElem _ _ hk] at this
        · have hidx : i - (List.replicate k true).length = (i - k - 1) + 1 := by simp; omega
          rw [List.getElem_append_right (by simp; omega)]
          simp only [hidx, List.getElem_cons_succ, List.getElem_drop]
          congr 1; omega
    have hinc_eq : incLSB bits = List.replicate k false ++ true :: bits.drop (k + 1) := by
      unfold incLSB; exact ite_eq_left hk
    have hv_bits : lsbValue bits = (2 ^ k - 1) + 2 ^ k * (2 * lsbValue (bits.drop (k + 1))) := by
      conv_lhs => rw [hbits_eq]
      rw [lsbValue_append, List.length_replicate, lsbValue_replicate_true]
      simp [lsbValue]
    have hv_inc : lsbValue (incLSB bits) =
        2 ^ k * (1 + 2 * lsbValue (bits.drop (k + 1))) := by
      rw [hinc_eq, lsbValue_append, List.length_replicate, lsbValue_replicate_false, zero_add]
      simp [lsbValue]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 two_pos
    have hstep : lsbValue (incLSB bits) = lsbValue bits + 1 := by
      rw [hv_inc, hv_bits, mul_add, mul_one]; omega
    have hlt : lsbValue (incLSB bits) < 2 ^ bits.length := by
      rw [← length_incLSB bits]; exact lsbValue_lt_two_pow _
    rw [hstep, min_eq_right (by omega)]
  · have hk_eq : k = bits.length := by omega
    have hbits_eq : bits = List.replicate bits.length true := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      rw [List.getElem_replicate]
      have := htrue i (by omega)
      rwa [List.getD_eq_getElem _ _ hi] at this
    have hinc_eq : incLSB bits = List.replicate bits.length true := by
      unfold incLSB; exact ite_eq_right hk
    have hv_bits : lsbValue bits = 2 ^ bits.length - 1 := by
      conv_lhs => rw [hbits_eq]
      exact lsbValue_replicate_true bits.length
    rw [hinc_eq, lsbValue_replicate_true, hv_bits]
    exact (min_eq_left (by omega)).symm

lemma lsbValue_dyadicLoBits {m : ℕ} {p : List Bool} (hp : p.length ≤ m + 1) :
    lsbValue ((List.range (m + 1)).map fun k ↦ (dyadicLoBits m p).getD k false) =
      dyadicLo m p := by
  have hlen : (dyadicLoBits m p).length = m + 1 := by
    simp only [dyadicLoBits, List.length_append, List.length_replicate, List.length_reverse]
    omega
  have hmap : (List.range (m + 1)).map (fun k ↦ (dyadicLoBits m p).getD k false) =
      dyadicLoBits m p := by
    refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ (by omega)
  rw [hmap, dyadicLoBits, lsbValue_append, List.length_replicate, lsbValue_replicate_false,
    zero_add, dyadicLo]

lemma lsbValue_dyadicHiBits {m : ℕ} {p : List Bool} (hp : p.length ≤ m + 1) :
    lsbValue ((List.range (m + 1)).map fun k ↦ (dyadicHiBits m p).getD k false) =
      dyadicHi m p := by
  have hlen : (dyadicHiBits m p).length = m + 1 := by
    unfold dyadicHiBits
    dsimp only
    split_ifs
    · simp only [List.length_append, List.length_replicate, length_incLSB, List.length_reverse]
      omega
    · simp
  have hmap : (List.range (m + 1)).map (fun k ↦ (dyadicHiBits m p).getD k false) =
      dyadicHiBits m p := by
    refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ (by omega)
  rw [hmap]
  unfold dyadicHiBits dyadicHi
  dsimp only
  obtain ⟨hk_le, htrue, hfalse⟩ := firstFalseIdx_spec p.reverse
  by_cases hk : firstFalseIdx p.reverse < p.reverse.length
  · rw [ite_eq_left hk, lsbValue_append, List.length_replicate, lsbValue_replicate_false, zero_add,
      lsbValue_incLSB, List.length_reverse]
    have hlt_val : lsbValue p.reverse + 1 ≤ 2 ^ p.length - 1 := by
      have hne : p.reverse ≠ List.replicate p.length true := by
        intro heq
        have hf := hfalse hk
        rw [List.getD_eq_getElem _ _ hk] at hf
        simp only [heq, List.getElem_replicate] at hf
        cases hf
      have hlt2 := lsbValue_lt_two_pow p.reverse
      rw [List.length_reverse] at hlt2
      by_contra hge
      have heq_val : lsbValue p.reverse = 2 ^ p.length - 1 := by omega
      have hrep := lsbValue_inj_of_length_eq (by simp)
        (heq_val.trans (lsbValue_replicate_true p.length).symm)
      exact hne hrep
    rw [min_eq_right hlt_val]
    have hmul_le : 2 ^ (m + 1 - p.length) * (lsbValue p.reverse + 1) ≤ 2 ^ (m + 1) - 1 := by
      have h1 : 2 ^ (m + 1 - p.length) * (lsbValue p.reverse + 1) ≤
          2 ^ (m + 1 - p.length) * (2 ^ p.length - 1) := Nat.mul_le_mul_left _ hlt_val
      have h2 : 2 ^ (m + 1 - p.length) * 2 ^ p.length = 2 ^ (m + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hp]
      have h3 : 1 ≤ 2 ^ (m + 1 - p.length) := Nat.one_le_pow _ 2 two_pos
      have h4 : 1 ≤ 2 ^ p.length := Nat.one_le_pow _ 2 two_pos
      have hsub : 2 ^ (m + 1 - p.length) * (2 ^ p.length - 1) =
          2 ^ (m + 1) - 2 ^ (m + 1 - p.length) := by
        rw [Nat.mul_sub_left_distrib, h2, mul_one]
      omega
    exact (min_eq_right hmul_le).symm
  · rw [ite_eq_right hk, lsbValue_replicate_true]
    have hrep : p.reverse = List.replicate p.length true := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      rw [List.getElem_replicate]
      have hi' : i < p.reverse.length := by simpa using hi
      have := htrue i (by omega)
      rwa [List.getD_eq_getElem _ _ hi'] at this
    rw [hrep, lsbValue_replicate_true]
    have h4 : 1 ≤ 2 ^ p.length := Nat.one_le_pow _ 2 two_pos
    have h2 : 2 ^ (m + 1 - p.length) * (2 ^ p.length - 1 + 1) = 2 ^ (m + 1) := by
      rw [Nat.sub_add_cancel h4, ← pow_add, Nat.sub_add_cancel hp]
    rw [h2]
    exact (min_eq_left (by omega)).symm

lemma length_decodeLeafWord_le {m : ℕ} {p : List Bool} (hp : p.length = m + 1) :
    (decodeLeafWord p).length ≤ m := by
  unfold decodeLeafWord
  simp only [List.length_reverse, List.length_drop, length_incLSB, hp]
  omega

lemma decodeLeafWord_eq_queryWordOfFin {m : ℕ} {p : List Bool} (hp : p.length = m + 1)
    (hlt : lsbValue p.reverse < 2 ^ (m + 1) - 1) :
    decodeLeafWord p = queryWordOfFin m ⟨lsbValue p.reverse, hlt⟩ := by
  set bBits := incLSB p.reverse
  have hb_len : bBits.length = m + 1 := by rw [length_incLSB, List.length_reverse, hp]
  have hb_val : lsbValue bBits = lsbValue p.reverse + 1 := by
    rw [lsbValue_incLSB, List.length_reverse, hp, min_eq_right (by omega)]
  set msb := bBits.reverse
  obtain ⟨hk_le, hfalse, htrue⟩ := firstTrueIdx_spec msb
  set k := firstTrueIdx msb
  have hk_lt : k < msb.length := by
    by_contra hge
    have hk_eq : k = msb.length := by omega
    have hmsb_false : msb = List.replicate msb.length false := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      rw [List.getElem_replicate]
      have := hfalse i (by omega)
      rwa [List.getD_eq_getElem _ _ hi] at this
    have hb_false : bBits = List.replicate (m + 1) false := by
      have : bBits = msb.reverse := by simp [msb]
      rw [this, hmsb_false, List.reverse_replicate, List.length_reverse, hb_len]
    rw [hb_false, lsbValue_replicate_false] at hb_val
    omega
  have hmsb_eq : msb = List.replicate k false ++ true :: msb.drop (k + 1) := by
    refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
    by_cases hik : i < k
    · rw [List.getElem_append_left (by simp [hik]), List.getElem_replicate]
      have := hfalse i hik
      rwa [List.getD_eq_getElem _ _ hi₁] at this
    · by_cases hieq : i = k
      · subst hieq
        simp only [List.getElem_append_right (by simp : (List.replicate k false).length ≤ k),
          List.length_replicate, Nat.sub_self, List.getElem_cons_zero]
        have := htrue hk_lt
        rwa [List.getD_eq_getElem _ _ hk_lt] at this
      · have hidx : i - (List.replicate k false).length = (i - k - 1) + 1 := by simp; omega
        rw [List.getElem_append_right (by simp; omega)]
        simp only [hidx, List.getElem_cons_succ, List.getElem_drop]
        congr 1; omega
  have hb_split : bBits = (decodeLeafWord p ++ [true]) ++ List.replicate k false := by
    have h1 : bBits = msb.reverse := by simp [msb]
    rw [h1, hmsb_eq, List.reverse_append, List.reverse_cons, List.reverse_replicate]
    simp [decodeLeafWord, bBits, msb, k, List.append_assoc]
  have henc : encodeQueryNat (decodeLeafWord p) = lsbValue p.reverse + 1 := by
    have h2 : lsbValue bBits = encodeQueryNat (decodeLeafWord p) := by
      rw [hb_split, lsbValue_append, lsbValue_append, lsbValue_replicate_false,
        encodeQueryNat_eq_add_pow]
      simp [lsbValue]
    omega
  have hdec := decodeQueryNat_encodeQueryNat (decodeLeafWord p)
  rw [henc] at hdec
  have hq := decodeQueryNat_succ_eq_some m ⟨lsbValue p.reverse, hlt⟩
  simp only [hdec, Option.some.injEq] at hq
  exact hq

/-! ### Part 2: Polynomial-Time Certificates for Dyadic Helpers -/

private lemma pt_bitsReverse : ComputableInPolyTime (List.reverse (α := Bool)) encBits encBits := by
  obtain ⟨hfwd, hrev⟩ := bits_encList_polyTime encBool
  exact (hrev.comp ((ComputableInPolyTime.listReverse encBool).comp hfwd)).of_enc_eq fun _ ↦ rfl

private lemma pt_bitsReplicate {α : Type} {encIn : α ↪ List Bool}
    {count : α → ℕ} {val : α → Bool}
    (hc : ComputableInPolyTime count encIn encUnary)
    (hv : ComputableInPolyTime val encIn encBool) :
    ComputableInPolyTime (fun a ↦ List.replicate (count a) (val a)) encIn encBits := by
  obtain ⟨_, hrev⟩ := bits_encList_polyTime encBool
  exact (hrev.comp (ComputableInPolyTime.replicate hc hv)).of_enc_eq fun _ ↦ rfl

private lemma pt_firstFalseIdx : ComputableInPolyTime firstFalseIdx encBits encUnary := by
  have hrange : ComputableInPolyTime (fun bits : List Bool ↦ List.range bits.length)
      encBits (encList encUnary) :=
    ComputableInPolyTime.range.comp ComputableInPolyTime.length_bits
  have htest : ComputableInPolyTime (fun q : List Bool × ℕ ↦ !q.1.getD q.2 false)
      (encPair encBits encUnary) encBool :=
    ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsGetDWithInput ComputableInPolyTime.id'.fst'
        ComputableInPolyTime.id'.snd' false)
  have hfind := ComputableInPolyTime.findWithInput (test := fun bits i ↦ !bits.getD i false)
    hrange htest
  exact ((ComputableInPolyTime.optionGetD encUnary).comp
    (hfind.prod ComputableInPolyTime.length_bits)).of_enc_eq fun _ ↦ rfl

private lemma pt_firstTrueIdx : ComputableInPolyTime firstTrueIdx encBits encUnary := by
  have hrange : ComputableInPolyTime (fun bits : List Bool ↦ List.range bits.length)
      encBits (encList encUnary) :=
    ComputableInPolyTime.range.comp ComputableInPolyTime.length_bits
  have htest : ComputableInPolyTime (fun q : List Bool × ℕ ↦ q.1.getD q.2 false)
      (encPair encBits encUnary) encBool :=
    ComputableInPolyTime.bitsGetDWithInput ComputableInPolyTime.id'.fst'
      ComputableInPolyTime.id'.snd' false
  have hfind := ComputableInPolyTime.findWithInput (test := fun bits i ↦ bits.getD i false)
    hrange htest
  exact ((ComputableInPolyTime.optionGetD encUnary).comp
    (hfind.prod ComputableInPolyTime.length_bits)).of_enc_eq fun _ ↦ rfl

private lemma pt_incLSB : ComputableInPolyTime incLSB encBits encBits := by
  have hcond : ComputableInPolyTime
      (fun bits : List Bool ↦ decide (firstFalseIdx bits < bits.length)) encBits encBool :=
    ComputableInPolyTime.unary_lt' pt_firstFalseIdx ComputableInPolyTime.length_bits
  have hdrop : ComputableInPolyTime (fun bits : List Bool ↦ bits.drop (firstFalseIdx bits + 1))
      encBits encBits :=
    ComputableInPolyTime.bitsDropWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.unary_add' pt_firstFalseIdx (ComputableInPolyTime.const 1))
  have hthen : ComputableInPolyTime
      (fun bits : List Bool ↦ List.replicate (firstFalseIdx bits) false ++
        (List.replicate 1 true ++ bits.drop (firstFalseIdx bits + 1)))
      encBits encBits :=
    ComputableInPolyTime.bitsAppend
      (pt_bitsReplicate pt_firstFalseIdx (ComputableInPolyTime.const false))
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) hdrop)
  have helse : ComputableInPolyTime (fun bits : List Bool ↦ List.replicate bits.length true)
      encBits encBits :=
    pt_bitsReplicate ComputableInPolyTime.length_bits (ComputableInPolyTime.const true)
  exact (ComputableInPolyTime.ite' hcond hthen helse).of_enc_eq fun bits ↦ by
    apply congrArg encBits
    unfold incLSB
    by_cases h : firstFalseIdx bits < bits.length <;> simp [h]

private lemma pt_dyadicLoBits :
    ComputableInPolyTime (fun q : ℕ × List Bool ↦ dyadicLoBits q.1 q.2)
      (encPair encUnary encBits) encBits := by
  have hm1 : ComputableInPolyTime (fun q : ℕ × List Bool ↦ q.1 + 1)
      (encPair encUnary encBits) encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id'.fst' (ComputableInPolyTime.const 1)
  have hlen : ComputableInPolyTime (fun q : ℕ × List Bool ↦ q.2.length)
      (encPair encUnary encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp ComputableInPolyTime.id'.snd'
  have hsub := ComputableInPolyTime.unary_sub' hm1 hlen
  have hrev : ComputableInPolyTime (fun q : ℕ × List Bool ↦ q.2.reverse)
      (encPair encUnary encBits) encBits :=
    pt_bitsReverse.comp ComputableInPolyTime.id'.snd'
  exact (ComputableInPolyTime.bitsAppend
    (pt_bitsReplicate hsub (ComputableInPolyTime.const false)) hrev).of_enc_eq fun _ ↦ rfl

private lemma pt_dyadicHiBits :
    ComputableInPolyTime (fun q : ℕ × List Bool ↦ dyadicHiBits q.1 q.2)
      (encPair encUnary encBits) encBits := by
  have hm1 : ComputableInPolyTime (fun q : ℕ × List Bool ↦ q.1 + 1)
      (encPair encUnary encBits) encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id'.fst' (ComputableInPolyTime.const 1)
  have hrev : ComputableInPolyTime (fun q : ℕ × List Bool ↦ q.2.reverse)
      (encPair encUnary encBits) encBits :=
    pt_bitsReverse.comp ComputableInPolyTime.id'.snd'
  have hcond : ComputableInPolyTime
      (fun q : ℕ × List Bool ↦ decide (firstFalseIdx q.2.reverse < q.2.reverse.length))
      (encPair encUnary encBits) encBool :=
    ComputableInPolyTime.unary_lt' (pt_firstFalseIdx.comp hrev)
      (ComputableInPolyTime.length_bits.comp hrev)
  have hlen : ComputableInPolyTime (fun q : ℕ × List Bool ↦ q.2.length)
      (encPair encUnary encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp ComputableInPolyTime.id'.snd'
  have hthen := ComputableInPolyTime.bitsAppend
    (pt_bitsReplicate (ComputableInPolyTime.unary_sub' hm1 hlen)
      (ComputableInPolyTime.const false))
    (pt_incLSB.comp hrev)
  have helse := pt_bitsReplicate hm1 (ComputableInPolyTime.const true)
  exact (ComputableInPolyTime.ite' hcond hthen helse).of_enc_eq fun q ↦ by
    apply congrArg encBits
    unfold dyadicHiBits
    dsimp only
    by_cases h : firstFalseIdx q.2.reverse < q.2.reverse.length
    · rw [ite_eq_left (decide_eq_true h), ite_eq_left h]; rfl
    · have hnd : ¬ (decide (firstFalseIdx q.2.reverse < q.2.reverse.length) = true) := by
        rw [decide_eq_true_eq]; exact h
      rw [ite_eq_right hnd, ite_eq_right h]

private lemma pt_decodeLeafWord : ComputableInPolyTime decodeLeafWord encBits encBits := by
  have hmsb : ComputableInPolyTime (fun p : List Bool ↦ (incLSB p.reverse).reverse)
      encBits encBits :=
    pt_bitsReverse.comp (pt_incLSB.comp pt_bitsReverse)
  have hk := ComputableInPolyTime.unary_add' (pt_firstTrueIdx.comp hmsb)
    (ComputableInPolyTime.const 1)
  have hdrop := ComputableInPolyTime.bitsDropWithInput hmsb hk
  exact (pt_bitsReverse.comp hdrop).of_enc_eq fun _ ↦ rfl

/-! ### Part 3: Branch-and-Prune Heavy-Hitter Program (`claim:find_heavy`) -/

/-- Active-list cap `B = 2 * C.effectiveRounds * C.effectiveSlots * max invTau 1`. -/
@[expose] def heavyActiveCap (C : LayeredOracleCircuit) (invTau : ℕ) : ℕ :=
  2 * (C.effectiveRounds * C.effectiveSlots) * max invTau 1

/-- Per-interval confidence parameter for `heavyHitterProg`. -/
@[expose] def heavyEstConf (C : LayeredOracleCircuit) (invTau conf : ℕ) : ℕ :=
  conf + Nat.clog 2 (2 * heavyActiveCap C invTau * (C.queryWidth + 1)) + 1

/-- Input type for `heavyHitterProg`: `((C, x), (invTau, (conf, budget)))`. -/
abbrev HeavyIn := (LayeredOracleCircuit × List Bool) × (ℕ × ℕ × ℕ)

/-- Canonical polynomial-time encoding for `HeavyIn`. -/
abbrev encHeavyIn : HeavyIn ↪ List Bool :=
  encPair (encPair encLayeredOracleCircuit encBits) (encPair encUnary (encPair encUnary encUnary))

/-- One dyadic branching-and-pruning level of `heavyHitterProg`. -/
noncomputable def heavyStep (dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool)
    (p : HeavyIn) (active : List (List Bool)) : ProbComp (List (List Bool)) :=
  let C := p.1.1
  let x := p.1.2
  let invTau := p.2.1
  let conf := p.2.2.1
  let budget := p.2.2.2
  let m := C.queryWidth
  let B := heavyActiveCap C invTau
  let invEst := 4 * max invTau 1
  let confEst := heavyEstConf C invTau conf
  let denom := approxSetSumDenom C invEst confEst
  let children := active.flatMap fun pref ↦ [pref ++ [false], pref ++ [true]]
  do
    let vals ← children.mapM fun pref ↦
      approxSetSumProg dec
        ((C, x), ((dyadicLoBits m pref, dyadicHiBits m pref), (invEst, confEst, budget)))
    let kept := ((children.zip vals).filter fun q ↦
      decide (3 * denom ≤ q.2 * invEst)).map Prod.fst
    pure (kept.take B)

/-- Generic strict PPT heavy-hitter finder (`claim:find_heavy`): runs `C.queryWidth + 1` levels
of dyadic branch-and-prune using `approxSetSumProg` and returns the decoded word of the first
surviving leaf, or `none` if none survive. -/
noncomputable def heavyHitterProg (dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool)
    (p : HeavyIn) : ProbComp (Option (List Bool)) :=
  do
    let leaves ← OracleComp.iterate (p.1.1.queryWidth + 1) (heavyStep dec p) [[]]
    pure ((leaves.map decodeLeafWord).head?)

private lemma pt_queryWidth :
    ComputableInPolyTime LayeredOracleCircuit.queryWidth encLayeredOracleCircuit encUnary := by
  fun_prop

private lemma pt_heavyActiveCap :
    ComputableInPolyTime (fun p : HeavyIn ↦ heavyActiveCap p.1.1 p.2.1) encHeavyIn encUnary := by
  have hC : ComputableInPolyTime (fun p : HeavyIn ↦ p.1.1) encHeavyIn encLayeredOracleCircuit :=
    ComputableInPolyTime.id'.fst'.fst'
  have hP := ComputableInPolyTime.unary_mul'
    (computableInPolyTime_effectiveRounds.comp hC)
    (computableInPolyTime_effectiveSlots.comp hC)
  have hinv : ComputableInPolyTime (fun p : HeavyIn ↦ max p.2.1 1) encHeavyIn encUnary :=
    pt_max_unary_one.comp ComputableInPolyTime.id'.snd'.fst'
  exact (ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hP) hinv).of_enc_eq
    fun _ ↦ rfl

private lemma pt_heavyEstConf :
    ComputableInPolyTime (fun p : HeavyIn ↦ heavyEstConf p.1.1 p.2.1 p.2.2.1)
      encHeavyIn encUnary := by
  have hC : ComputableInPolyTime (fun p : HeavyIn ↦ p.1.1) encHeavyIn encLayeredOracleCircuit :=
    ComputableInPolyTime.id'.fst'.fst'
  have hconf : ComputableInPolyTime (fun p : HeavyIn ↦ p.2.2.1) encHeavyIn encUnary :=
    ComputableInPolyTime.id'.snd'.snd'.fst'
  have hm1 := ComputableInPolyTime.unary_add'
    (pt_queryWidth.comp hC) (ComputableInPolyTime.const 1)
  have harg := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) pt_heavyActiveCap) hm1
  have hlog := computableInPolyTime_clog2.comp harg
  exact (ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' hconf hlog) (ComputableInPolyTime.const 1)).of_enc_eq
    fun _ ↦ rfl

private lemma pt_approxSetSumDenom :
    ComputableInPolyTime (fun q : LayeredOracleCircuit × ℕ × ℕ ↦ approxSetSumDenom q.1 q.2.1 q.2.2)
      (encPair encLayeredOracleCircuit (encPair encUnary encUnary)) encUnary := by
  let encQ := encPair encLayeredOracleCircuit (encPair encUnary encUnary)
  have hC : ComputableInPolyTime (fun q : LayeredOracleCircuit × ℕ × ℕ ↦ q.1)
      encQ encLayeredOracleCircuit := ComputableInPolyTime.id'.fst'
  have hi : ComputableInPolyTime (fun q : LayeredOracleCircuit × ℕ × ℕ ↦ q.2.1)
      encQ encUnary := ComputableInPolyTime.id'.snd'.fst'
  have hc : ComputableInPolyTime (fun q : LayeredOracleCircuit × ℕ × ℕ ↦ q.2.2)
      encQ encUnary := ComputableInPolyTime.id'.snd'.snd'
  have hP := ComputableInPolyTime.unary_mul'
    (computableInPolyTime_effectiveRounds.comp hC)
    (computableInPolyTime_effectiveSlots.comp hC)
  have htau := ComputableInPolyTime.unary_mul' hP (pt_max_unary_one.comp hi)
  have hconf := ComputableInPolyTime.unary_add' hc (computableInPolyTime_clog2.comp hP)
  have h2m := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
    (pt_max_unary_one.comp htau)
  have hS := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 8)
      (ComputableInPolyTime.unary_add' hconf (ComputableInPolyTime.const 2)))
    ((ComputableInPolyTime.unary_pow 2).comp h2m)
  have hE := pt_estGrid.comp h2m
  exact (ComputableInPolyTime.unary_mul' hS hE).of_enc_eq fun q ↦ by
    apply congrArg encUnary
    rfl

private lemma isPPTOn_heavyStep
    {dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool}
    (hdec : IsPPTOn (encPair (encPair encLayeredCircuit encBits) encUnary) encBool dec) :
    IsPPTOn (encPair encHeavyIn (encList encBits)) (encList encBits)
      (fun pair ↦ heavyStep dec pair.1 pair.2) := by
  let encS := encPair encHeavyIn (encList encBits)
  have hp : ComputableInPolyTime (fun s : HeavyIn × List (List Bool) ↦ s.1) encS encHeavyIn :=
    ComputableInPolyTime.id'.fst'
  have hact : ComputableInPolyTime (fun s : HeavyIn × List (List Bool) ↦ s.2) encS
      (encList encBits) := ComputableInPolyTime.id'.snd'
  have hch_one : ComputableInPolyTime
      (fun pref : List Bool ↦ [pref ++ [false], pref ++ [true]])
      encBits (encList encBits) := by
    have hf := ComputableInPolyTime.bitsAppend ComputableInPolyTime.id'
      (ComputableInPolyTime.const [false])
    have ht := ComputableInPolyTime.bitsAppend ComputableInPolyTime.id'
      (ComputableInPolyTime.const [true])
    exact ComputableInPolyTime.cons' hf
      (ComputableInPolyTime.cons' ht (ComputableInPolyTime.const ([] : List (List Bool))))
  have hchildren : ComputableInPolyTime
      (fun s : HeavyIn × List (List Bool) ↦
        s.2.flatMap fun pref ↦ [pref ++ [false], pref ++ [true]])
      encS (encList encBits) :=
    ComputableInPolyTime.flatMapWithInput hact
      (hch_one.comp ComputableInPolyTime.id'.snd')
  let encQ := encPair encS encBits
  have hq1 : ComputableInPolyTime (fun q : (HeavyIn × List (List Bool)) × List Bool ↦ q.1.1)
      encQ encHeavyIn := ComputableInPolyTime.id'.fst'.fst'
  have hqpref : ComputableInPolyTime (fun q : (HeavyIn × List (List Bool)) × List Bool ↦ q.2)
      encQ encBits := ComputableInPolyTime.id'.snd'
  have hC : ComputableInPolyTime (fun q : (HeavyIn × List (List Bool)) × List Bool ↦ q.1.1.1.1)
      encQ encLayeredOracleCircuit := ComputableInPolyTime.id'.fst'.fst'.fst'.fst'
  have hx : ComputableInPolyTime (fun q : (HeavyIn × List (List Bool)) × List Bool ↦ q.1.1.1.2)
      encQ encBits := ComputableInPolyTime.id'.fst'.fst'.fst'.snd'
  have hm := pt_queryWidth.comp hC
  have hlo := pt_dyadicLoBits.comp (hm.prod hqpref)
  have hhi := pt_dyadicHiBits.comp (hm.prod hqpref)
  have hinvEst : ComputableInPolyTime
      (fun q : (HeavyIn × List (List Bool)) × List Bool ↦ 4 * max q.1.1.2.1 1) encQ encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4)
      (pt_max_unary_one.comp ComputableInPolyTime.id'.fst'.fst'.snd'.fst')
  have hconfEst := pt_heavyEstConf.comp hq1
  dsimp only [Function.comp_def] at hlo hhi hconfEst
  have hbud : ComputableInPolyTime (fun q : (HeavyIn × List (List Bool)) × List Bool ↦
      q.1.1.2.2.2) encQ encUnary :=
    ComputableInPolyTime.id'.fst'.fst'.snd'.snd'.snd'
  have harg : ComputableInPolyTime
      (fun q : (HeavyIn × List (List Bool)) × List Bool ↦
        ((q.1.1.1.1, q.1.1.1.2),
         ((dyadicLoBits q.1.1.1.1.queryWidth q.2, dyadicHiBits q.1.1.1.1.queryWidth q.2),
          (4 * max q.1.1.2.1 1, heavyEstConf q.1.1.1.1 q.1.1.2.1 q.1.1.2.2.1, q.1.1.2.2.2))))
      encQ encApproxSetSumIn :=
    (hC.prod hx).prod ((hlo.prod hhi).prod (hinvEst.prod (hconfEst.prod hbud)))
  have hcall : IsPPTOn encQ encUnary (fun q ↦ approxSetSumProg dec
      ((q.1.1.1.1, q.1.1.1.2),
       ((dyadicLoBits q.1.1.1.1.queryWidth q.2, dyadicHiBits q.1.1.1.1.queryWidth q.2),
        (4 * max q.1.1.2.1 1, heavyEstConf q.1.1.1.1 q.1.1.2.1 q.1.1.2.2.1, q.1.1.2.2.2)))) :=
    (isPPTOn_approxSetSumProg hdec).preprocess harg
  have hmapM := IsPPTOn.mapMWith (input := encS) (element := encBits) (output := encUnary)
    (program := fun s pref ↦ approxSetSumProg dec
      ((s.1.1.1, s.1.1.2),
       ((dyadicLoBits s.1.1.1.queryWidth pref, dyadicHiBits s.1.1.1.queryWidth pref),
        (4 * max s.1.2.1 1, heavyEstConf s.1.1.1 s.1.2.1 s.1.2.2.1, s.1.2.2.2))))
    hcall hchildren
  -- Postprocess `(s, vals)` into `kept.take B`.
  let encPost := encPair encS (encList encUnary)
  have hps : ComputableInPolyTime (fun r : (HeavyIn × List (List Bool)) × List ℕ ↦ r.1)
      encPost encS := ComputableInPolyTime.id'.fst'
  have hvals : ComputableInPolyTime (fun r : (HeavyIn × List (List Bool)) × List ℕ ↦ r.2)
      encPost (encList encUnary) := ComputableInPolyTime.id'.snd'
  have hzip : ComputableInPolyTime
      (fun r : (HeavyIn × List (List Bool)) × List ℕ ↦
        (r.1.2.flatMap fun pref ↦ [pref ++ [false], pref ++ [true]]).zip r.2)
      encPost (encList (encPair encBits encUnary)) :=
    (ComputableInPolyTime.zip encBits encUnary).comp ((hchildren.comp hps).prod hvals)
  have hinvEstP : ComputableInPolyTime
      (fun r : (HeavyIn × List (List Bool)) × List ℕ ↦ 4 * max r.1.1.2.1 1) encPost encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4)
      (pt_max_unary_one.comp ComputableInPolyTime.id'.fst'.fst'.snd'.fst')
  have hdenomP : ComputableInPolyTime
      (fun r : (HeavyIn × List (List Bool)) × List ℕ ↦
        approxSetSumDenom r.1.1.1.1 (4 * max r.1.1.2.1 1)
          (heavyEstConf r.1.1.1.1 r.1.1.2.1 r.1.1.2.2.1))
      encPost encUnary := by
    have h := pt_approxSetSumDenom.comp
      (ComputableInPolyTime.id'.fst'.fst'.fst'.fst'.prod
        (hinvEstP.prod (pt_heavyEstConf.comp (hp.comp hps))))
    dsimp only [Function.comp_def] at h
    exact h
  have htestF : ComputableInPolyTime
      (fun u : ((HeavyIn × List (List Bool)) × List ℕ) × (List Bool × ℕ) ↦
        decide (3 * approxSetSumDenom u.1.1.1.1.1 (4 * max u.1.1.1.2.1 1)
            (heavyEstConf u.1.1.1.1.1 u.1.1.1.2.1 u.1.1.1.2.2.1) ≤
          u.2.2 * (4 * max u.1.1.1.2.1 1)))
      (encPair encPost (encPair encBits encUnary)) encBool := by
    let encU := encPair encPost (encPair encBits encUnary)
    have hu1 : ComputableInPolyTime (fun u : ((HeavyIn × List (List Bool)) × List ℕ) ×
        (List Bool × ℕ) ↦ u.1) encU encPost := ComputableInPolyTime.id'.fst'
    have hu22 : ComputableInPolyTime (fun u : ((HeavyIn × List (List Bool)) × List ℕ) ×
        (List Bool × ℕ) ↦ u.2.2) encU encUnary := ComputableInPolyTime.id'.snd'.snd'
    have h := ComputableInPolyTime.unary_le.comp
      ((ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3)
          (hdenomP.comp hu1)).prod
        (ComputableInPolyTime.unary_mul' hu22 (hinvEstP.comp hu1)))
    dsimp only [Function.comp_def] at h
    exact h
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun (r : (HeavyIn × List (List Bool)) × List ℕ) (q : List Bool × ℕ) ↦
      decide (3 * approxSetSumDenom r.1.1.1.1 (4 * max r.1.1.2.1 1)
          (heavyEstConf r.1.1.1.1 r.1.1.2.1 r.1.1.2.2.1) ≤
        q.2 * (4 * max r.1.1.2.1 1)))
    hzip htestF
  have hkept : ComputableInPolyTime
      (fun r : (HeavyIn × List (List Bool)) × List ℕ ↦
        (((r.1.2.flatMap fun pref ↦ [pref ++ [false], pref ++ [true]]).zip r.2).filter fun q ↦
          decide (3 * approxSetSumDenom r.1.1.1.1 (4 * max r.1.1.2.1 1)
            (heavyEstConf r.1.1.1.1 r.1.1.2.1 r.1.1.2.2.1) ≤
            q.2 * (4 * max r.1.1.2.1 1))).map Prod.fst)
      encPost (encList encBits) :=
    ComputableInPolyTime.mapWith (encP := encUnit)
      (ComputableInPolyTime.id'.snd'.fst') (ComputableInPolyTime.const ()) hfilt
  have hcapP : ComputableInPolyTime
      (fun r : (HeavyIn × List (List Bool)) × List ℕ ↦ heavyActiveCap r.1.1.1.1 r.1.1.2.1)
      encPost encUnary := by
    have h := pt_heavyActiveCap.comp (hp.comp hps)
    dsimp only [Function.comp_def] at h
    exact h
  have htake := ComputableInPolyTime.listTakeWithInput hkept hcapP
  exact (hmapM.map_with htake).congr fun s ↦ by
    unfold heavyStep
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map]
    rfl

/-- Strict PPT certificate for `heavyHitterProg` from any strict PPT decider `dec`. -/
theorem isPPTOn_heavyHitterProg
    {dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool}
    (hdec : IsPPTOn (encPair (encPair encLayeredCircuit encBits) encUnary) encBool dec) :
    IsPPTOn encHeavyIn (encOption encBits) (heavyHitterProg dec) := by
  have hcount : ComputableInPolyTime (fun p : HeavyIn ↦ p.1.1.queryWidth + 1)
      encHeavyIn encUnary :=
    ComputableInPolyTime.unary_add'
      (pt_queryWidth.comp ComputableInPolyTime.id'.fst'.fst')
      (ComputableInPolyTime.const 1)
  have hinit : ComputableInPolyTime (fun _ : HeavyIn ↦ ([[]] : List (List Bool)))
      encHeavyIn (encList encBits) :=
    ComputableInPolyTime.const ([[]] : List (List Bool))
  let inv : HeavyIn → ℕ → List (List Bool) → Prop :=
    fun p i active ↦ active.length ≤ heavyActiveCap p.1.1 p.2.1 ∧ ∀ pref ∈ active, pref.length = i
  have hB_ge : ∀ p : HeavyIn, 1 ≤ heavyActiveCap p.1.1 p.2.1 := fun p ↦ by
    unfold heavyActiveCap
    have hR : 1 ≤ p.1.1.effectiveRounds := by rw [p.1.1.effectiveRounds_eq]; omega
    have hT : 1 ≤ p.1.1.effectiveSlots := by rw [p.1.1.effectiveSlots_eq]; omega
    have hi : 1 ≤ max p.2.1 1 := le_max_right _ _
    have hP : 1 ≤ p.1.1.effectiveRounds * p.1.1.effectiveSlots := Nat.mul_pos hR hT
    nlinarith
  have hbase : ∀ p : HeavyIn, inv p 0 [[]] := fun p ↦
    ⟨by simpa using hB_ge p, fun pref hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; rfl⟩
  have hpres : ∀ p i active, i < p.1.1.queryWidth + 1 → inv p i active →
      ∀ next ∈ (ProbComp.eval (heavyStep dec p active)).support, inv p (i + 1) next := by
    intro p i active _ ⟨_, hlen_i⟩ next hnext
    unfold heavyStep at hnext
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hnext
    obtain ⟨vals, _, hpure⟩ := hnext
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hpure
    subst hpure
    refine ⟨List.length_take_le _ _, fun pref hpref ↦ ?_⟩
    have hmem_map := List.mem_of_mem_take hpref
    obtain ⟨q, hq_filt, rfl⟩ := List.mem_map.mp hmem_map
    have hq_zip := (List.mem_filter.mp hq_filt).1
    have hq_ch := (List.of_mem_zip hq_zip).1
    obtain ⟨parent, hpar, hch⟩ := List.mem_flatMap.mp hq_ch
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with h | h <;> rw [h] <;> simp [hlen_i parent hpar]
  have hB_poly : PolyBounded (fun p : HeavyIn ↦ (encHeavyIn p).length)
      (fun p ↦ heavyActiveCap p.1.1 p.2.1) := by
    simpa [encUnary_apply, List.length_replicate] using pt_heavyActiveCap.polyBounded_length
  have hm1_poly : PolyBounded (fun p : HeavyIn ↦ (encHeavyIn p).length)
      (fun p ↦ p.1.1.queryWidth + 1) := by
    simpa [encUnary_apply, List.length_replicate] using hcount.polyBounded_length
  have hsize : PolyBounded (fun p : HeavyIn ↦ (encHeavyIn p).length)
      (fun p ↦ heavyActiveCap p.1.1 p.2.1 * (2 * (p.1.1.queryWidth + 1) + 1)) :=
    hB_poly.mul (((PolyBounded.const 2).mul hm1_poly).add (.const 1))
  have hbound : ∀ p i active, i ≤ p.1.1.queryWidth + 1 → inv p i active →
      (encList encBits active).length ≤
        heavyActiveCap p.1.1 p.2.1 * (2 * (p.1.1.queryWidth + 1) + 1) := by
    intro p i active hi ⟨hlen_act, hlen_each⟩
    rw [length_encList]
    have hle_sum : (active.map fun a ↦ 2 * (encBits a).length + 1).sum ≤
        (active.map fun _ ↦ 2 * (p.1.1.queryWidth + 1) + 1).sum :=
      List.sum_le_sum fun a ha ↦ by
        simp only [encBits_apply]
        have := hlen_each a ha
        omega
    refine hle_sum.trans ?_
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hlen_act
  have hloop := (IsPPTOn.iterateWith_spec hcount hinit (isPPTOn_heavyStep hdec) inv hbase hpres
    hsize hbound).1
  have hpost : ComputableInPolyTime (fun leaves : List (List Bool) ↦
      (leaves.map decodeLeafWord).head?) (encList encBits) (encOption encBits) :=
    ComputableInPolyTime.listHead?WithInput
      (ComputableInPolyTime.mapWith (encP := encUnit)
        (pt_decodeLeafWord.comp (ComputableInPolyTime.snd encUnit encBits))
        (ComputableInPolyTime.const ()) ComputableInPolyTime.id')
  exact (hloop.map hpost).congr fun p ↦ by
    unfold heavyHitterProg
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map]
    rfl

/-- Every word returned in the support of `heavyHitterProg` has length at most `C.queryWidth`. -/
theorem heavyHitterProg_word_length_le
    (dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool) (p : HeavyIn) {w : List Bool}
    (hw : some w ∈ (ProbComp.eval (heavyHitterProg dec p)).support) :
    w.length ≤ p.1.1.queryWidth := by
  unfold heavyHitterProg at hw
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hw
  obtain ⟨leaves, hleaves, hpure⟩ := hw
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hpure
  have hinv : ∀ pref ∈ leaves, pref.length = p.1.1.queryWidth + 1 := by
    have hstep_inv := ProbComp.iterate_invariant (p.1.1.queryWidth + 1) (heavyStep dec p) [[]]
      (fun i act ↦ ∀ pref ∈ act, pref.length = i)
      (fun pref hp ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; rfl)
      (fun i _ act hact next hnext ↦ by
        unfold heavyStep at hnext
        rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hnext
        obtain ⟨vals, _, hp⟩ := hnext
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp
        subst hp
        intro pref hpref
        obtain ⟨q, hq_f, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hpref)
        have hq_ch := (List.of_mem_zip (List.mem_filter.mp hq_f).1).1
        obtain ⟨par, hpar, hch⟩ := List.mem_flatMap.mp hq_ch
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
        rcases hch with h | h <;> rw [h] <;> simp [hact par hpar])
      leaves hleaves
    exact hstep_inv
  cases leaves with
  | nil => simp at hpure
  | cons pref rest =>
    simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hpure
    subst hpure
    exact length_decodeLeafWord_le (hinv pref (List.mem_cons_self ..))

/-! ### Part 4: Accuracy and Failure-Probability Analysis (`claim:find_heavy`) -/

private lemma dyadic_disjoint_sum_le {m ℓ : ℕ}
    {W : Fin (2 ^ (m + 1) - 1) → ℝ} (hW : ∀ i, 0 ≤ W i)
    {L : List (List Bool)} (hnd : L.Nodup) (hlen : ∀ p ∈ L, p.length = ℓ) :
    (L.map fun p ↦ intervalWeight W (dyadicLo m p) (dyadicHi m p)).sum ≤
      ∑ i : Fin (2 ^ (m + 1) - 1), W i := by
  have hswap : (L.map fun p ↦ intervalWeight W (dyadicLo m p) (dyadicHi m p)).sum =
      ∑ i : Fin (2 ^ (m + 1) - 1),
        (L.map fun p ↦ if dyadicLo m p ≤ i.val ∧ i.val < dyadicHi m p then W i else 0).sum := by
    clear hnd hlen
    induction L with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, intervalWeight_eq, ← Finset.sum_add_distrib]
  rw [hswap]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  -- At most one prefix `p ∈ L` contains `i.val`.
  have huniq : ∀ p₁ ∈ L, ∀ p₂ ∈ L,
      (dyadicLo m p₁ ≤ i.val ∧ i.val < dyadicHi m p₁) →
      (dyadicLo m p₂ ≤ i.val ∧ i.val < dyadicHi m p₂) → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ ⟨hlo₁, hhi₁⟩ ⟨hlo₂, hhi₂⟩
    have hl₁ := hlen p₁ hp₁
    have hl₂ := hlen p₂ hp₂
    have hhi₁' : i.val < 2 ^ (m + 1 - ℓ) * (lsbValue p₁.reverse + 1) := by
      rw [dyadicHi, hl₁] at hhi₁; exact lt_of_lt_of_le hhi₁ (min_le_right _ _)
    have hhi₂' : i.val < 2 ^ (m + 1 - ℓ) * (lsbValue p₂.reverse + 1) := by
      rw [dyadicHi, hl₂] at hhi₂; exact lt_of_lt_of_le hhi₂ (min_le_right _ _)
    rw [dyadicLo, hl₁] at hlo₁
    rw [dyadicLo, hl₂] at hlo₂
    have hpow : 0 < 2 ^ (m + 1 - ℓ) := Nat.pow_pos two_pos
    have hv_eq : lsbValue p₁.reverse = lsbValue p₂.reverse := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 ^ (m + 1 - ℓ) * (lsbValue p₁.reverse + 1) ≤
            2 ^ (m + 1 - ℓ) * lsbValue p₂.reverse := Nat.mul_le_mul_left _ hlt
        omega
      · have : 2 ^ (m + 1 - ℓ) * (lsbValue p₂.reverse + 1) ≤
            2 ^ (m + 1 - ℓ) * lsbValue p₁.reverse := Nat.mul_le_mul_left _ hgt
        omega
    have hrev_eq := lsbValue_inj_of_length_eq (by simp [hl₁, hl₂]) hv_eq
    simpa using congrArg List.reverse hrev_eq
  have hle_one : ∀ (xs : List (List Bool)), xs.Nodup →
      (∀ p₁ ∈ xs, ∀ p₂ ∈ xs,
        (dyadicLo m p₁ ≤ i.val ∧ i.val < dyadicHi m p₁) →
        (dyadicLo m p₂ ≤ i.val ∧ i.val < dyadicHi m p₂) → p₁ = p₂) →
      (xs.map fun p ↦ if dyadicLo m p ≤ i.val ∧ i.val < dyadicHi m p then W i else 0).sum ≤
        W i := by
    intro xs hxs_nd hxs_u
    induction xs with
    | nil => simp [hW i]
    | cons a rest ih =>
      simp only [List.nodup_cons] at hxs_nd
      simp only [List.map_cons, List.sum_cons]
      by_cases ha : dyadicLo m a ≤ i.val ∧ i.val < dyadicHi m a
      · rw [ite_eq_left ha]
        have hzero : (rest.map fun p ↦
            if dyadicLo m p ≤ i.val ∧ i.val < dyadicHi m p then W i else 0).sum = 0 := by
          have hall : ∀ p ∈ rest, ¬ (dyadicLo m p ≤ i.val ∧ i.val < dyadicHi m p) := by
            intro p hp hpi
            have := hxs_u a (List.mem_cons_self ..) p (List.mem_cons_of_mem _ hp) ha hpi
            exact hxs_nd.1 (this ▸ hp)
          clear ih hxs_nd hxs_u
          induction rest with
          | nil => simp
          | cons b bs ihb =>
            simp only [List.map_cons, List.sum_cons, ite_eq_right (hall b (List.mem_cons_self ..)),
              zero_add]
            exact ihb fun p hp ↦ hall p (List.mem_cons_of_mem _ hp)
        linarith
      · rw [ite_eq_right ha, zero_add]
        exact ih hxs_nd.2 fun p₁ hp₁ p₂ hp₂ ↦
          hxs_u p₁ (List.mem_cons_of_mem _ hp₁) p₂ (List.mem_cons_of_mem _ hp₂)
  exact hle_one L hnd huniq

private lemma dyadic_children_cover {m : ℕ} {p : List Bool} (hp : p.length < m + 1)
    {i : Fin (2 ^ (m + 1) - 1)} (hlo : dyadicLo m p ≤ i.val) (hhi : i.val < dyadicHi m p) :
    ∃ b : Bool,
      dyadicLo m (p ++ [b]) ≤ i.val ∧ i.val < dyadicHi m (p ++ [b]) := by
  have hhi_raw : i.val < 2 ^ (m + 1 - p.length) * (lsbValue p.reverse + 1) :=
    lt_of_lt_of_le hhi (min_le_right _ _)
  set h := m - p.length
  have hpow : 2 ^ (m + 1 - p.length) = 2 ^ h * 2 := by
    rw [show m + 1 - p.length = h + 1 by omega, pow_succ]
  have hlen_c : ∀ b : Bool, m + 1 - (p ++ [b]).length = h := fun b ↦ by simp [h]
  have hval_c : ∀ b : Bool, lsbValue (p ++ [b]).reverse = b.toNat + 2 * lsbValue p.reverse :=
    fun b ↦ by simp [lsbValue]
  by_cases hlt : i.val < 2 ^ h * (2 * lsbValue p.reverse + 1)
  · refine ⟨false, ?_, ?_⟩
    · rw [dyadicLo, hlen_c, hval_c]; simp only [Bool.toNat_false, zero_add]
      rw [dyadicLo, hpow] at hlo; linarith
    · rw [dyadicHi, hlen_c, hval_c]; simp only [Bool.toNat_false, zero_add, lt_min_iff]
      exact ⟨i.isLt, hlt⟩
  · refine ⟨true, ?_, ?_⟩
    · rw [dyadicLo, hlen_c, hval_c]; simp only [Bool.toNat_true]; linarith
    · rw [dyadicHi, hlen_c, hval_c]; simp only [Bool.toNat_true, lt_min_iff]
      refine ⟨i.isLt, ?_⟩
      rw [hpow] at hhi_raw; linarith

/-- **Core unified accuracy and failure-probability guarantee for `heavyHitterProg`**:
whenever `dec` correctly decides every amplified hash-substituted prefix-interval circuit at
`budget`, `heavyHitterProg` fails the joint heavy-hitter postcondition
- every returned `some w` equals `queryWordOfFin C.queryWidth i` for some `i` with
  `1 / (2 * invTau) < 𝔼 y, slotTotalIndexWeight y i`, AND
- returning `none` implies `∀ i, 𝔼 y, slotTotalIndexWeight y i < 1 / invTau`
with probability at most `(1 / 2) ^ conf`. -/
theorem heavyHitterProg_correct
    {dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool}
    {C : LayeredOracleCircuit} {x : List Bool} (hC : C.WellFormed x.length)
    {invTau conf budget : ℕ} (hinv : 1 ≤ invTau)
    (hdec_ok : ∀ (aBits bBits : List Bool) (r : Fin C.effectiveRounds) (j : Fin C.effectiveSlots),
      let P := prefixIntervalCircuit C x r.val j.val aBits bBits
      let invInner := C.effectiveRounds * C.effectiveSlots * max (4 * max invTau 1) 1
      ∀ words : Fin (2 * (P.effectiveRounds * P.effectiveSlots)) →
          BitString (2 * trinomialLimb P.queryWidth),
        let H := substHashCircuit P (trinomialLimb P.queryWidth) ((List.ofFn words).map List.ofFn)
        ∀ idx < estGrid (2 * max invInner 1),
          let A := qncAmplify H [] (estAmpCopies (2 * max invInner 1))
            ((idx + 1) * (8 * estGrid (2 * max invInner 1)))
          (2 / 3 ≤ A.acceptProb [] → 2 / 3 ≤ Pr[dec ((A, []), budget)]) ∧
          (A.acceptProb [] ≤ 1 / 3 → Pr[dec ((A, []), budget)] ≤ 1 / 3)) :
    let m := C.queryWidth
    let W : Fin (2 ^ (m + 1) - 1) → ℝ := fun i ↦
      𝔼 y : Fin (2 ^ (m + 1) - 1) → Bool, (C.toParallelQuantumAlg x).slotTotalIndexWeight y i
    ((ProbComp.eval (heavyHitterProg dec ((C, x), (invTau, conf, budget)))).toOuterMeasure
      {res | ¬ ((∀ w, res = some w →
                  ∃ i : Fin (2 ^ (m + 1) - 1),
                    w = queryWordOfFin m i ∧ (1 : ℝ) / (2 * (invTau : ℝ)) < W i) ∧
                (res = none →
                  ∀ i : Fin (2 ^ (m + 1) - 1), W i < (1 : ℝ) / (invTau : ℝ)))}).toReal ≤
      (1 / 2 : ℝ) ^ conf := by
  intro m W
  set R := C.effectiveRounds
  set T := C.effectiveSlots
  set P := R * T
  set B := heavyActiveCap C invTau
  set invEst := 4 * max invTau 1
  set confEst := heavyEstConf C invTau conf
  set denom := approxSetSumDenom C invEst confEst
  have hR_pos : 0 < R := by dsimp only [R]; rw [C.effectiveRounds_eq]; omega
  have hT_pos : 0 < T := by dsimp only [T]; rw [C.effectiveSlots_eq]; omega
  have hP_pos : 0 < P := Nat.mul_pos hR_pos hT_pos
  have hinvR : (0 : ℝ) < invTau := by exact_mod_cast (by omega : 0 < invTau)
  have hinvEst_eq : invEst = 4 * invTau := by simp [invEst, max_eq_left hinv]
  have hinvEst_pos : 1 ≤ invEst := by omega
  have hB_eq : B = 2 * P * invTau := by simp [B, heavyActiveCap, max_eq_left hinv, P, R, T]
  have hB_pos : 1 ≤ B := by nlinarith
  have hdenom_pos : (0 : ℝ) < denom := by
    simp only [denom, approxSetSumDenom_eq, approxExpDenom_eq, approxExpSamples_eq, estGrid_eq]
    have : 1 ≤ max (C.effectiveRounds * C.effectiveSlots * max invEst 1) 1 := le_max_right _ _
    positivity
  have hW_nonneg : ∀ i, 0 ≤ W i := fun i ↦
    Finset.expect_nonneg fun y _ ↦ (C.toParallelQuantumAlg x).slotTotalIndexWeight_nonneg y i
  have hW_sum_le : ∑ i : Fin (2 ^ (m + 1) - 1), W i ≤ (P : ℝ) := by
    simp only [W]
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_le (by simp) fun y _ ↦ ?_
    have := (C.toParallelQuantumAlg x).sum_slotTotalIndexWeight_le y
    simpa [P, R, T, Nat.cast_mul] using this
  let GoodState (ℓ : ℕ) (active : List (List Bool)) : Prop :=
    active.Nodup ∧ active.length ≤ B ∧ (∀ p ∈ active, p.length = ℓ) ∧
    (1 ≤ ℓ → ∀ p ∈ active, (1 : ℝ) / (2 * (invTau : ℝ)) <
      intervalWeight W (dyadicLo m p) (dyadicHi m p)) ∧
    (∀ i : Fin (2 ^ (m + 1) - 1), (1 : ℝ) / (invTau : ℝ) ≤ W i →
      ∃ p ∈ active, dyadicLo m p ≤ i.val ∧ i.val < dyadicHi m p)
  -- Per-level failure bound given `GoodState ℓ active`.
  have hstep_good : ∀ (ℓ : ℕ), ℓ < m + 1 → ∀ active : List (List Bool), GoodState ℓ active →
      ((ProbComp.eval (heavyStep dec ((C, x), (invTau, conf, budget)) active)).toOuterMeasure
        {next | ¬ GoodState (ℓ + 1) next}).toReal ≤
        (2 * B : ℝ) * (1 / 2 : ℝ) ^ confEst := by
    intro ℓ hℓ active ⟨hnd, hlen_B, hlen_ℓ, hgt_ℓ, hcov⟩
    let children := active.flatMap fun pref ↦ [pref ++ [false], pref ++ [true]]
    have hch_len : children.length ≤ 2 * B := by
      have : children.length = 2 * active.length := by
        simp [children, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
          mul_comm]
      omega
    have hch_each : ∀ q ∈ children, q.length = ℓ + 1 := by
      intro q hq
      obtain ⟨par, hpar, hmem⟩ := List.mem_flatMap.mp hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> simp [hlen_ℓ par hpar]
    have hch_nd : children.Nodup := by
      have hgen_nd : ∀ (xs : List (List Bool)), xs.Nodup →
          (xs.flatMap fun pref ↦ [pref ++ [false], pref ++ [true]]).Nodup := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons a rest ih =>
          simp only [List.nodup_cons] at hxs
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
            List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false, not_or, not_exists,
            not_and]
          refine ⟨⟨?_, ?_⟩, ?_, ih hxs.2⟩
          · intro heq; have := List.append_inj_right' heq rfl; simp at this
          · intro par hpar
            exact ⟨fun h1 ↦ hxs.1 ((List.append_inj_left' h1 rfl) ▸ hpar),
              fun h2 ↦ by have := List.append_inj_right' h2 rfl; simp at this⟩
          · intro par hpar
            exact ⟨fun h1 ↦ by have := List.append_inj_right' h1 rfl; simp at this,
              fun h2 ↦ hxs.1 ((List.append_inj_left' h2 rfl) ▸ hpar)⟩
      exact hgen_nd active hnd
    let prog (pref : List Bool) : ProbComp ℕ :=
      approxSetSumProg dec
        ((C, x), ((dyadicLoBits m pref, dyadicHiBits m pref), (invEst, confEst, budget)))
    let goodV (pref : List Bool) (v : ℕ) : Prop :=
      |(v : ℝ) / denom - intervalWeight W (dyadicLo m pref) (dyadicHi m pref)| <
        1 / (invEst : ℝ)
    have hmap_err : ((ProbComp.eval (children.mapM prog)).toOuterMeasure
        {vals | ¬ List.Forall₂ goodV children vals}).toReal ≤
        (2 * B : ℝ) * (1 / 2 : ℝ) ^ confEst := by
      have hm := toOuterMeasure_mapM_bad_le prog goodV children
        (err := (1 / 2 : ℝ) ^ confEst) (by positivity) fun pref hpref ↦ by
        have hplen : pref.length ≤ m + 1 := by have := hch_each pref hpref; omega
        have herr := approxSetSumProg_error_le hC hinvEst_pos (aBits := dyadicLoBits m pref)
          (bBits := dyadicHiBits m pref) (conf := confEst) (budget := budget)
          (hdec_ok (dyadicLoBits m pref) (dyadicHiBits m pref))
        dsimp only at herr
        rw [lsbValue_dyadicLoBits hplen, lsbValue_dyadicHiBits hplen] at herr
        refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun v hv ↦ ?_).trans herr
        simp only [Set.mem_ofPred_eq, goodV, not_lt] at hv ⊢
        exact hv
      refine hm.trans ?_
      have hcast : (children.length : ℝ) ≤ (2 * B : ℝ) := by exact_mod_cast hch_len
      gcongr
    unfold heavyStep
    dsimp only
    rw [ProbComp.eval_bind]
    let post (vals : List ℕ) : List (List Bool) :=
      (((children.zip vals).filter fun q ↦ decide (3 * denom ≤ q.2 * invEst)).map Prod.fst).take B
    have hmap_eq : (ProbComp.eval (children.mapM prog)).bind
        (fun vals ↦ ProbComp.eval (pure (post vals))) =
        (ProbComp.eval (children.mapM prog)).map post := by
      simp only [ProbComp.eval_pure]; rfl
    change (((ProbComp.eval (children.mapM prog)).bind
      (fun vals ↦ ProbComp.eval (pure (post vals)))).toOuterMeasure _).toReal ≤ _
    rw [hmap_eq, PMF.toOuterMeasure_map_apply]
    refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun vals hbad ↦ ?_).trans hmap_err
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hbad ⊢
    intro hfa
    apply hbad
    -- Deduce `GoodState (ℓ + 1) (post vals)` deterministically from `hfa`.
    let kept := ((children.zip vals).filter fun q ↦ decide (3 * denom ≤ q.2 * invEst)).map Prod.fst
    have hkept_sub : ∀ q ∈ kept, q ∈ children := fun q hq ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact (List.of_mem_zip (List.mem_filter.mp hp).1).1
    have hkept_nd : kept.Nodup := by
      have hlen_v : children.length = vals.length := hfa.length_eq
      have hsublist : kept.Sublist children := by
        have h1 := List.Sublist.map Prod.fst (List.filter_sublist (l := children.zip vals)
          (p := fun q ↦ decide (3 * denom ≤ q.2 * invEst)))
        rwa [List.map_fst_zip (by omega)] at h1
      exact hch_nd.sublist hsublist
    have hkept_wt : ∀ q ∈ kept,
        (1 : ℝ) / (2 * (invTau : ℝ)) < intervalWeight W (dyadicLo m q) (dyadicHi m q) := by
      intro q hq
      obtain ⟨⟨q', v⟩, hqf, rfl⟩ := List.mem_map.mp hq
      have hqz := (List.mem_filter.mp hqf).1
      have hqd : 3 * denom ≤ v * invEst := of_decide_eq_true (List.mem_filter.mp hqf).2
      obtain ⟨idx, hidx_z, hget_z⟩ := List.mem_iff_getElem.mp hqz
      rw [List.length_zip] at hidx_z
      have hidx_c : idx < children.length := lt_of_lt_of_le hidx_z (Nat.min_le_left _ _)
      have hidx_v : idx < vals.length := lt_of_lt_of_le hidx_z (Nat.min_le_right _ _)
      simp only [List.getElem_zip, Prod.mk.injEq] at hget_z
      have hgv : goodV q' v := by
        have := (List.forall₂_iff_get.mp hfa).2 idx hidx_c hidx_v
        simpa only [List.get_eq_getElem, hget_z.1, hget_z.2] using this
      have hinvEstR : (invEst : ℝ) = 4 * (invTau : ℝ) := by exact_mod_cast hinvEst_eq
      have hqdR : 3 * (denom : ℝ) ≤ (v : ℝ) * (4 * (invTau : ℝ)) := by
        have : ((3 * denom : ℕ) : ℝ) ≤ ((v * invEst : ℕ) : ℝ) := by exact_mod_cast hqd
        push_cast at this; rwa [hinvEstR] at this
      have hv_ge : 3 / (4 * (invTau : ℝ)) ≤ (v : ℝ) / (denom : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hdenom_pos]; linarith
      dsimp only [goodV] at hgv
      rw [hinvEstR, abs_lt] at hgv
      have hdiff : 3 / (4 * (invTau : ℝ)) - 1 / (4 * (invTau : ℝ)) = 1 / (2 * (invTau : ℝ)) := by
        field_simp [hinvR.ne']; ring
      linarith
    have hkept_len : kept.length ≤ B := by
      by_cases hemp : kept = []
      · simp [hemp]
      · have hpos_k : 0 < kept.length := List.length_pos_iff.mpr hemp
        have hsum_gt : (kept.length : ℝ) * ((1 : ℝ) / (2 * (invTau : ℝ))) <
            (kept.map fun q ↦ intervalWeight W (dyadicLo m q) (dyadicHi m q)).sum := by
          have hgen : ∀ (xs : List (List Bool)), 0 < xs.length →
              (∀ q ∈ xs, (1 : ℝ) / (2 * (invTau : ℝ)) <
                intervalWeight W (dyadicLo m q) (dyadicHi m q)) →
              (xs.length : ℝ) * ((1 : ℝ) / (2 * (invTau : ℝ))) <
                (xs.map fun q ↦ intervalWeight W (dyadicLo m q) (dyadicHi m q)).sum := by
            intro xs hpx hgt
            induction xs with
            | nil => simp at hpx
            | cons a rest ih =>
              simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
              have ha := hgt a (List.mem_cons_self ..)
              cases rest with
              | nil =>
                simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.cast_zero, zero_add,
                  one_mul, add_zero]
                exact ha
              | cons b bs =>
                have hr := ih (Nat.succ_pos _) fun q hq ↦ hgt q (List.mem_cons_of_mem _ hq)
                linarith
          exact hgen kept hpos_k hkept_wt
        have hsum_le : (kept.map fun q ↦ intervalWeight W (dyadicLo m q) (dyadicHi m q)).sum ≤
            (P : ℝ) :=
          (dyadic_disjoint_sum_le hW_nonneg hkept_nd
            (fun q hq ↦ hch_each q (hkept_sub q hq))).trans hW_sum_le
        have hlt_B : (kept.length : ℝ) < (B : ℝ) := by
          have hB_cast : (B : ℝ) = 2 * (P : ℝ) * (invTau : ℝ) := by
            rw [hB_eq]; push_cast; ring
          rw [hB_cast]
          have : (kept.length : ℝ) / (2 * (invTau : ℝ)) < (P : ℝ) := by
            have h1 : (kept.length : ℝ) * (1 / (2 * (invTau : ℝ))) =
                (kept.length : ℝ) / (2 * (invTau : ℝ)) := by ring
            linarith
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (invTau : ℝ))).mp this
          linarith
        exact_mod_cast hlt_B.le
    have htake_eq : post vals = kept := List.take_of_length_le hkept_len
    rw [htake_eq]
    refine ⟨hkept_nd, hkept_len, fun q hq ↦ hch_each q (hkept_sub q hq), fun _ ↦ hkept_wt,
      fun i hi ↦ ?_⟩
    obtain ⟨par, hpar, hlo_p, hhi_p⟩ := hcov i hi
    obtain ⟨b, hlo_c, hhi_c⟩ :=
      dyadic_children_cover (by rw [hlen_ℓ par hpar]; exact hℓ) hlo_p hhi_p
    set q := par ++ [b]
    have hq_ch : q ∈ children := List.mem_flatMap.mpr ⟨par, hpar, by cases b <;> simp [q]⟩
    obtain ⟨idx, hidx_c, hget_q⟩ := List.mem_iff_getElem.mp hq_ch
    have hidx_v : idx < vals.length := by rw [← hfa.length_eq]; exact hidx_c
    set v := vals[idx]
    have hgv : goodV q v := by
      have := (List.forall₂_iff_get.mp hfa).2 idx hidx_c hidx_v
      simpa only [List.get_eq_getElem, hget_q] using this
    have hw_ge : (1 : ℝ) / (invTau : ℝ) ≤ intervalWeight W (dyadicLo m q) (dyadicHi m q) :=
      hi.trans (le_intervalWeight_of_mem hW_nonneg hlo_c hhi_c)
    have hinvEstR : (invEst : ℝ) = 4 * (invTau : ℝ) := by exact_mod_cast hinvEst_eq
    dsimp only [goodV] at hgv
    rw [hinvEstR, abs_lt] at hgv
    have h34 : 3 / (4 * (invTau : ℝ)) < (v : ℝ) / (denom : ℝ) := by
      have : 1 / (invTau : ℝ) - 1 / (4 * (invTau : ℝ)) = 3 / (4 * (invTau : ℝ)) := by
        field_simp [hinvR.ne']; ring
      linarith
    have hnat_ge : 3 * denom ≤ v * invEst := by
      have hR_le : 3 * (denom : ℝ) < (v : ℝ) * (4 * (invTau : ℝ)) := by
        have := (div_lt_div_iff₀ (by positivity) hdenom_pos).mp h34
        linarith
      have : ((3 * denom : ℕ) : ℝ) ≤ ((v * invEst : ℕ) : ℝ) := by
        push_cast; rw [hinvEstR]; linarith
      exact_mod_cast this
    have hq_kept : q ∈ kept := by
      refine List.mem_map.mpr ⟨(q, v), List.mem_filter.mpr ⟨?_, decide_eq_true hnat_ge⟩, rfl⟩
      exact List.mem_iff_getElem.mpr ⟨idx, by simp [hidx_c, hidx_v], by simp [hget_q, v]⟩
    exact ⟨q, hq_kept, hlo_c, hhi_c⟩
  -- Induct failure bound over `ℓ = 0 .. m + 1`.
  have hiter_bad : ∀ ℓ ≤ m + 1,
      ((ProbComp.eval (OracleComp.iterate ℓ (heavyStep dec ((C, x), (invTau, conf, budget)))
        [[]])).toOuterMeasure {act | ¬ GoodState ℓ act}).toReal ≤
        (ℓ : ℝ) * ((2 * B : ℝ) * (1 / 2 : ℝ) ^ confEst) := by
    intro ℓ hℓ
    induction ℓ with
    | zero =>
      simp only [OracleComp.iterate_zero, ProbComp.eval_pure, Nat.cast_zero, zero_mul]
      rw [PMF.toOuterMeasure_pure_apply]
      have h0 : GoodState 0 [[]] := by
        refine ⟨by simp, by simpa using hB_pos, fun p hp ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; rfl,
          fun h ↦ by omega, fun i _ ↦ ⟨[], by simp, ?_, ?_⟩⟩
        · simp [dyadicLo, lsbValue]
        · rw [dyadicHi]
          simp only [List.length_nil, Nat.sub_zero, List.reverse_nil, lsbValue, zero_add,
            mul_one, lt_min_iff]
          exact ⟨i.isLt, by omega⟩
      simp [h0]
    | succ ℓ ih =>
      rw [OracleComp.iterate_succ, ProbComp.eval_bind]
      have h1 := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
        (ProbComp.eval (OracleComp.iterate ℓ
          (heavyStep dec ((C, x), (invTau, conf, budget))) [[]]))
        (fun act ↦ ProbComp.eval (heavyStep dec ((C, x), (invTau, conf, budget)) act))
        {act | GoodState ℓ act} {next | ¬ GoodState (ℓ + 1) next}
        (error := (2 * B : ℝ) * (1 / 2 : ℝ) ^ confEst) (by positivity)
        (fun act _ hgood ↦ hstep_good ℓ (by omega) act hgood)
      have hcompl : {act : List (List Bool) | GoodState ℓ act}ᶜ =
          {act : List (List Bool) | ¬ GoodState ℓ act} := rfl
      rw [hcompl] at h1
      have hprev := ih (by omega)
      simp only [Nat.cast_add, Nat.cast_one]
      linarith
  have hfinal_bad : ((ProbComp.eval (OracleComp.iterate (m + 1)
      (heavyStep dec ((C, x), (invTau, conf, budget))) [[]])).toOuterMeasure
      {leaves | ¬ GoodState (m + 1) leaves}).toReal ≤ (1 / 2 : ℝ) ^ conf := by
    refine (hiter_bad (m + 1) le_rfl).trans ?_
    have hrew : ((m + 1 : ℕ) : ℝ) * ((2 * B : ℝ) * (1 / 2 : ℝ) ^ confEst) =
        ((2 * B * (m + 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ confEst := by push_cast; ring
    rw [hrew]
    have hpow_le : (1 / 2 : ℝ) ^ confEst ≤
        (1 / 2 : ℝ) ^ (conf + Nat.clog 2 (2 * B * (m + 1))) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (by dsimp only [confEst, heavyEstConf, B, m]; omega)
    exact (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)).trans
      (nat_mul_half_pow_clog_le (2 * B * (m + 1)) conf)
  -- Project from `leaves` to `(leaves.map decodeLeafWord).head?`.
  unfold heavyHitterProg
  dsimp only
  rw [ProbComp.eval_bind]
  have hmap_eq : (ProbComp.eval (OracleComp.iterate (m + 1)
      (heavyStep dec ((C, x), (invTau, conf, budget))) [[]])).bind
      (fun leaves ↦ ProbComp.eval (pure (leaves.map decodeLeafWord).head?)) =
      (ProbComp.eval (OracleComp.iterate (m + 1)
        (heavyStep dec ((C, x), (invTau, conf, budget))) [[]])).map
        (fun leaves ↦ (leaves.map decodeLeafWord).head?) := by
    simp only [ProbComp.eval_pure]; rfl
  change (((ProbComp.eval (OracleComp.iterate (m + 1)
    (heavyStep dec ((C, x), (invTau, conf, budget))) [[]])).bind
    (fun leaves ↦ ProbComp.eval (pure (leaves.map decodeLeafWord).head?))).toOuterMeasure
    _).toReal ≤ _
  rw [hmap_eq, PMF.toOuterMeasure_map_apply]
  refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun leaves hbad ↦ ?_).trans hfinal_bad
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hbad ⊢
  intro hgood
  apply hbad
  rcases hgood with ⟨_, _, hlen_m1, hgt_half, hcov⟩
  constructor
  · intro w hw
    cases leaves with
    | nil => simp at hw
    | cons p rest =>
      simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hw
      subst hw
      have hp_len : p.length = m + 1 := hlen_m1 p (List.mem_cons_self ..)
      have hp_gt := hgt_half (Nat.succ_pos m) p (List.mem_cons_self ..)
      have hlo_eq : dyadicLo m p = lsbValue p.reverse := by simp [dyadicLo, hp_len]
      have hlt_N : lsbValue p.reverse < 2 ^ (m + 1) - 1 := by
        by_contra hge
        have hhi_le : dyadicHi m p ≤ dyadicLo m p := by
          rw [hlo_eq, dyadicHi]; exact (min_le_left _ _).trans (not_lt.mp hge)
        have hzero : intervalWeight W (dyadicLo m p) (dyadicHi m p) = 0 := by
          rw [intervalWeight_eq]
          refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
        linarith [show (0 : ℝ) < 1 / (2 * (invTau : ℝ)) by positivity]
      have hhi_eq : dyadicHi m p = lsbValue p.reverse + 1 := by
        rw [dyadicHi, hp_len, Nat.sub_self, pow_zero, one_mul, min_eq_right (by omega)]
      set i : Fin (2 ^ (m + 1) - 1) := ⟨lsbValue p.reverse, hlt_N⟩
      refine ⟨i, decodeLeafWord_eq_queryWordOfFin hp_len hlt_N, ?_⟩
      rw [hlo_eq, hhi_eq] at hp_gt
      rwa [intervalWeight_singleton W i] at hp_gt
  · intro hnone i
    by_contra hge
    push Not at hge
    obtain ⟨p, hp, _, _⟩ := hcov i hge
    cases leaves with
    | nil => simp at hp
    | cons _ _ => simp at hnone

/-- **Corollary (`claim:find_heavy`, `oracle-implications.tex:121-128`)**: assuming
`PromiseBPP = PromiseBQP`, there is a strict PPT algorithm taking `(C, x)` and unary
`(invTau, conf)` that returns `some w` (`w = queryWordOfFin C.queryWidth i`) with expected
slot-summed query weight `> 1 / (2 * invTau)` whenever some coordinate has weight `≥ 1 / invTau`,
and returns `none` whenever no coordinate has weight `> 1 / (2 * invTau)`, except with probability
`≤ (1 / 2) ^ conf`. -/
theorem claim_find_heavy (hEq : PromiseBPP = PromiseBQP) :
    ∃ find : (LayeredOracleCircuit × List Bool) × (ℕ × ℕ) → ProbComp (Option (List Bool)),
      IsPPTOn (encPair (encPair encLayeredOracleCircuit encBits) (encPair encUnary encUnary))
        (encOption encBits) find ∧
      (∀ C x invTau conf w,
        some w ∈ (ProbComp.eval (find ((C, x), (invTau, conf)))).support →
          w.length ≤ C.queryWidth) ∧
      ∀ C x invTau conf, C.WellFormed x.length → 1 ≤ invTau →
        let m := C.queryWidth
        let W : Fin (2 ^ (m + 1) - 1) → ℝ := fun i ↦
          𝔼 y : Fin (2 ^ (m + 1) - 1) → Bool, (C.toParallelQuantumAlg x).slotTotalIndexWeight y i
        ((ProbComp.eval (find ((C, x), (invTau, conf)))).toOuterMeasure
          {res | ¬ ((∀ w, res = some w →
                      ∃ i : Fin (2 ^ (m + 1) - 1),
                        w = queryWordOfFin m i ∧ (1 : ℝ) / (2 * (invTau : ℝ)) < W i) ∧
                    (res = none →
                      ∀ i : Fin (2 ^ (m + 1) - 1), W i < (1 : ℝ) / (invTau : ℝ)))}).toReal ≤
          (1 / 2 : ℝ) ^ conf := by
  have hmem : CircuitAcceptPromise ∈ PromiseBPP := hEq.symm ▸ circuitAcceptPromise_mem_PromiseBQP
  obtain ⟨M, hM, hMyes, hMno⟩ := (mem_PromiseBPP_iff_exists_isPPTOn).mp hmem
  let dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool :=
    fun p ↦ M (encodeBQPCircuit p.1.1 p.1.2)
  have hdec : IsPPTOn (encPair (encPair encLayeredCircuit encBits) encUnary) encBool dec :=
    hM.preprocess (computableInPolyTime_encodeBQPCircuit.comp ComputableInPolyTime.id'.fst')
  let find : (LayeredOracleCircuit × List Bool) × (ℕ × ℕ) → ProbComp (Option (List Bool)) :=
    fun p ↦ heavyHitterProg dec (p.1, (p.2.1, p.2.2, 0))
  have hfind : IsPPTOn
      (encPair (encPair encLayeredOracleCircuit encBits) (encPair encUnary encUnary))
      (encOption encBits) find :=
    (isPPTOn_heavyHitterProg hdec).preprocess
      (ComputableInPolyTime.id'.fst'.prod
        (ComputableInPolyTime.id'.snd'.fst'.prod
          (ComputableInPolyTime.id'.snd'.snd'.prod (ComputableInPolyTime.const 0))))
  have hdec_all : ∀ (A : LayeredCircuit), A.WellFormed 0 →
      (2 / 3 ≤ A.acceptProb [] → 2 / 3 ≤ Pr[dec ((A, []), 0)]) ∧
      (A.acceptProb [] ≤ 1 / 3 → Pr[dec ((A, []), 0)] ≤ 1 / 3) := fun A hAwf ↦ by
    constructor
    · intro hyes
      exact hMyes (encodeBQPCircuit A [])
        (mem_CircuitAcceptPromise_yes.mpr ⟨A, [], hAwf, rfl, hyes⟩)
    · intro hno
      have hnot := hMno (encodeBQPCircuit A [])
        (mem_CircuitAcceptPromise_no.mpr ⟨A, [], hAwf, rfl, hno⟩)
      rw [ProbComp.probability_not] at hnot
      linarith
  refine ⟨find, hfind, fun C x invTau conf w hw ↦
    heavyHitterProg_word_length_le dec ((C, x), (invTau, conf, 0)) hw,
    fun C x invTau conf hC hinv ↦
      heavyHitterProg_correct hC hinv fun aBits bBits r j words idx _ ↦ ?_⟩
  have hPwf : (prefixIntervalCircuit C x r.val j.val aBits bBits).WellFormed 0 :=
    wellFormed_prefixIntervalCircuit hC r.val j.val aBits bBits
  have hHwf : (substHashCircuit (prefixIntervalCircuit C x r.val j.val aBits bBits)
      (trinomialLimb (prefixIntervalCircuit C x r.val j.val aBits bBits).queryWidth)
      ((List.ofFn words).map List.ofFn)).WellFormed ([] : List Bool).length :=
    wellFormed_substHashCircuit hPwf
      (trinomialLimb_pos (prefixIntervalCircuit C x r.val j.val aBits bBits).queryWidth)
      (le_two_mul_trinomialLimb (prefixIntervalCircuit C x r.val j.val aBits bBits).queryWidth) _
  exact hdec_all _ (wellFormed_qncAmplify (x := []) hHwf _ _)

end Papers.arxiv_2608_19158
