module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, Alejandro B.
   Galván, Michaela A. Polley, David Shuster, "Enumerating separable derangements",
   arXiv:2608.27583, https://arxiv.org/abs/2608.27583. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.Computability.Encoding

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Num.Lemmas

/-!
# Fixed-Width Binary Arithmetic and Table Addressing in Polynomial Time

Polynomial-time `List Bool` fixed-width binary arithmetic and slot-addressed table primitives built
on `PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine` to support the dynamic
programming algorithm of `arXiv:2608.27583`.

## Main declarations

- `bitsToNat`, `toEncodeNatBits`, `toEncodeNatBits_eq_encodeNat`, `cip_toEncodeNatBits`:
  little-endian binary decoding and conversion to canonical `Computability.encodeNat`.
- `addBits`, `shiftBits`, `mulBits`, `sliceBits`, `oneBits`: fixed-width binary primitives with
  width preservation, exact `bitsToNat` semantics without overflow, and `ComputableInPolyTime`
  witnesses.
- `slotIdx`, `tableLen`, `getSlot`, `setSlot`, `setRowTriple`: packing a `3 × (n+1) × (n+1)` table
  of `w`-bit little-endian integers into a single `List Bool`, with `ComputableInPolyTime`
  combinators.

## Source correspondence

Internal bit-vector arithmetic and array-table primitives supporting the Introduction Theorem
(`paper_draft_2.tex:64-67`) and Section 5.1 (`paper_draft_2.tex:451-504`).
-/

public section

namespace Papers.arxiv_2608_27583

open Computability

/-! ### List indexing helper and local `ComputableInPolyTime` combinator helpers -/

private lemma list_getD_map_range {α : Type*} (d : α) (m : ℕ) (f : ℕ → α) {idx : ℕ}
    (hidx : idx < m) : ((List.range m).map f).getD idx d = f idx := by
  have hlen : idx < ((List.range m).map f).length := by simp [hidx]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
    List.getElem_map, List.getElem_range]

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma cip_const_nat {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (c : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun _ ↦ c) :=
  computableInPolyTime_const ea unaryUnit c

private lemma cip_const_bool {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (b : Bool) :
    ComputableInPolyTime ea encodeBool (fun _ ↦ b) :=
  computableInPolyTime_const ea encodeBool b

private lemma cip_const_bits {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : List Bool) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun _ ↦ L) :=
  computableInPolyTime_const ea (id : List Bool → List Bool) L

private lemma cip_add {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma cip_sub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma cip_mul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma cip_le_nat {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma cip_lt_nat {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma cip_eq_nat {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma cip_length_bits {α αΓ : Type} {ea : α → List αΓ} {L : α → List Bool}
    (hL : ComputableInPolyTime ea (id : List Bool → List Bool) L) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (L x).length) :=
  hL.comp (computableInPolyTime_length (id : List Bool → List Bool))

private lemma cip_cons {α αΓ : Type} {ea : α → List αΓ} {b : α → Bool} {L : α → List Bool}
    (hb : ComputableInPolyTime ea encodeBool b)
    (hL : ComputableInPolyTime ea (id : List Bool → List Bool) L) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ b x :: L x) :=
  (hb.prodMk hL).comp computableInPolyTime_list_cons

private lemma cip_headD {α αΓ : Type} {ea : α → List αΓ} {L : α → List Bool}
    (hL : ComputableInPolyTime ea (id : List Bool → List Bool) L) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (L x).headD false) :=
  hL.comp computableInPolyTime_list_headD

private lemma cip_tail {α αΓ : Type} {ea : α → List αΓ} {L : α → List Bool}
    (hL : ComputableInPolyTime ea (id : List Bool → List Bool) L) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ (L x).tail) :=
  hL.comp computableInPolyTime_list_tail

private lemma cip_reverse {α αΓ : Type} {ea : α → List αΓ} {L : α → List Bool}
    (hL : ComputableInPolyTime ea (id : List Bool → List Bool) L) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ (L x).reverse) :=
  hL.comp computableInPolyTime_list_reverse

private lemma cip_replicate {α αΓ : Type} {ea : α → List αΓ} {n : α → ℕ} {b : α → Bool}
    (hn : ComputableInPolyTime ea unaryUnit n) (hb : ComputableInPolyTime ea encodeBool b) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ List.replicate (n x) (b x)) :=
  (hn.prodMk hb).comp computableInPolyTime_list_replicate

private lemma cip_getD {α αΓ : Type} {ea : α → List αΓ} {L : α → List Bool} {i : α → ℕ}
    (hL : ComputableInPolyTime ea (id : List Bool → List Bool) L)
    (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (L x).getD (i x) false) :=
  (hL.prodMk hi).comp computableInPolyTime_list_getD

/-! ### Little-endian binary decoding and canonical `encodeNat` conversion -/

/-- Little-endian natural number value of a Boolean bit list. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Little-endian decoding of the empty bit list is `0`. -/
theorem bitsToNat_nil : bitsToNat [] = 0 := by rfl

/-- Little-endian decoding of `b :: bs`. -/
theorem bitsToNat_cons (b : Bool) (bs : List Bool) :
    bitsToNat (b :: bs) = (if b then 1 else 0) + 2 * bitsToNat bs := by rfl

/-- Little-endian decoding distributes over list append via `2 ^ bs.length`. -/
theorem bitsToNat_append (bs cs : List Bool) :
    bitsToNat (bs ++ cs) = bitsToNat bs + 2 ^ bs.length * bitsToNat cs := by
  induction bs with
  | nil => simp [bitsToNat_nil]
  | cons b bs ih =>
    simp only [List.cons_append, bitsToNat_cons, ih, List.length_cons, pow_succ']
    rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc]

/-- Any `w`-bit list decodes strictly below `2 ^ w`. -/
theorem bitsToNat_lt_two_pow (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsToNat_nil]
  | cons b bs ih =>
    simp only [bitsToNat_cons, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

/-- An all-`false` bit list decodes to `0`. -/
theorem bitsToNat_replicate_false (k : ℕ) : bitsToNat (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, bitsToNat_cons, ih]

/-- Value of the first `j` little-endian bits of `bs`. -/
def bitsToNatPrefix (bs : List Bool) : ℕ → ℕ
  | 0 => 0
  | j + 1 => bitsToNatPrefix bs j + if bs.getD j false then 2 ^ j else 0

/-- Zero-length prefix of `bitsToNatPrefix` is `0`. -/
theorem bitsToNatPrefix_zero (bs : List Bool) : bitsToNatPrefix bs 0 = 0 := by rfl

/-- Step recurrence for `bitsToNatPrefix`. -/
theorem bitsToNatPrefix_succ (bs : List Bool) (j : ℕ) :
    bitsToNatPrefix bs (j + 1) = bitsToNatPrefix bs j + if bs.getD j false then 2 ^ j else 0 := by
  rfl

/-- `bitsToNatPrefix bs` is monotone in the prefix length. -/
theorem bitsToNatPrefix_mono (bs : List Bool) : Monotone (bitsToNatPrefix bs) :=
  monotone_nat_of_le_succ fun j ↦ by simp [bitsToNatPrefix_succ]

private lemma list_take_succ_of_lt {α : Type*} (bs : List α) {j : ℕ} (hj : j < bs.length) :
    bs.take (j + 1) = bs.take j ++ [bs[j]] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [List.length_cons] at hj
      simp only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ]
      exact congrArg (x :: ·) (ih (by omega))

/-- `bitsToNatPrefix bs j` equals `bitsToNat (bs.take j)`. -/
theorem bitsToNatPrefix_eq_take (bs : List Bool) (j : ℕ) :
    bitsToNatPrefix bs j = bitsToNat (bs.take j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [bitsToNatPrefix_succ, ih]
    by_cases hj : j < bs.length
    · have htake : bs.take (j + 1) = bs.take j ++ [bs[j]] := list_take_succ_of_lt bs hj
      have hget : bs.getD j false = bs[j] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      have hlen : (bs.take j).length = j := List.length_take_of_le hj.le
      rw [htake, bitsToNat_append, hlen, hget]
      cases bs[j] <;> simp [bitsToNat_cons, bitsToNat_nil]
    · have hlen : bs.length ≤ j := by omega
      have hget : bs.getD j false = false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none]
      rw [List.take_of_length_le hlen, List.take_of_length_le (by omega : bs.length ≤ j + 1),
        hget]
      simp

/-- Full-length prefix equals `bitsToNat bs`. -/
theorem bitsToNatPrefix_length (bs : List Bool) :
    bitsToNatPrefix bs bs.length = bitsToNat bs := by
  rw [bitsToNatPrefix_eq_take, List.take_length]

/-- Prefix values with `k ≤ bs.length` are bounded above by `bitsToNat bs`. -/
theorem bitsToNatPrefix_le_of_length_le {bs : List Bool} {k : ℕ} (hk : k ≤ bs.length) :
    bitsToNatPrefix bs k ≤ bitsToNat bs := by
  rw [← bitsToNatPrefix_length bs]
  exact bitsToNatPrefix_mono bs hk

/-- If bit `j` of `bs` is `true`, then `2 ^ j ≤ bitsToNat bs`. -/
theorem ge_two_pow_of_getD_true {bs : List Bool} {j : ℕ} (h : bs.getD j false = true) :
    2 ^ j ≤ bitsToNat bs := by
  have hj : j < bs.length := by
    by_contra hge
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none] at h
    cases h
  have htake : bs = bs.take j ++ bs[j] :: bs.drop (j + 1) := by
    have := List.take_append_drop j bs
    have hdrop : bs.drop j = bs[j] :: bs.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [← hdrop]; exact this.symm
  have hget : bs[j] = true := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at h
    exact h
  conv_rhs => rw [htake]
  rw [bitsToNat_append, List.length_take_of_le hj.le, hget, bitsToNat_cons]
  simp only [↓reduceIte]
  have hpos : 1 ≤ 1 + 2 * bitsToNat (bs.drop (j + 1)) := by omega
  calc 2 ^ j = 2 ^ j * 1 := (Nat.mul_one _).symm
    _ ≤ 2 ^ j * (1 + 2 * bitsToNat (bs.drop (j + 1))) := Nat.mul_le_mul_left _ hpos
    _ ≤ bitsToNat (bs.take j) + 2 ^ j * (1 + 2 * bitsToNat (bs.drop (j + 1))) :=
      Nat.le_add_left _ _

private lemma encodeNat_bit_pos {b : Bool} {m : ℕ} (hm : 0 < m) :
    encodeNat ((if b then 1 else 0) + 2 * m) = b :: encodeNat m := by
  have hcast_m : ((m : ℕ) : Num) ≠ 0 := by
    intro h0
    have := congrArg (fun x : Num ↦ (x : ℕ)) h0
    simp only [Num.to_of_nat] at this
    change m = 0 at this
    omega
  obtain ⟨p, hp⟩ : ∃ p : PosNum, ((m : ℕ) : Num) = Num.pos p := by
    cases hnum : ((m : ℕ) : Num) with
    | zero => exact absurd hnum hcast_m
    | pos p => exact ⟨p, rfl⟩
  have hbit : Nat.bit b m = (if b then 1 else 0) + 2 * m := by
    cases b <;> simp [Nat.bit, two_mul, add_comm]
  have hnum_eq : (((if b then 1 else 0) + 2 * m : ℕ) : Num) =
      if b then Num.pos p.bit1 else Num.pos p.bit0 := by
    rw [← hbit]
    change Num.ofNat' (Nat.bit b m) = _
    rw [Num.ofNat'_bit]
    change cond b Num.bit1 Num.bit0 ((m : ℕ) : Num) = _
    rw [hp]
    cases b <;> rfl
  change encodeNum (((if b then 1 else 0) + 2 * m : ℕ) : Num) = b :: encodeNum ((m : ℕ) : Num)
  rw [hnum_eq, hp]
  cases b <;> rfl

private def stripLeadingFalse : List Bool → List Bool
  | [] => []
  | false :: t => stripLeadingFalse t
  | true :: t => true :: t

private def stripStepFn (s : List Bool) : List Bool :=
  if s.headD false then s else s.tail

private lemma iterUnary_iterate {α : Type} (f : List Bool → List Bool)
    (init : α → List Bool) (x : α) (k : ℕ) :
    iterUnary (fun p : (α × ℕ) × List Bool ↦ f p.2) init x k = f^[k] (init x) := by
  induction k with
  | zero => rw [iterUnary_zero]; rfl
  | succ k ih => rw [iterUnary_succ, ih, Function.iterate_succ_apply']

private lemma length_iterate_stripStepFn (s : List Bool) (k : ℕ) :
    (stripStepFn^[k] s).length ≤ s.length := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine (ih _).trans ?_
    dsimp only [stripStepFn]
    split_ifs
    · exact le_rfl
    · rw [List.length_tail]; omega

private lemma iterate_stripStepFn_true (t : List Bool) (k : ℕ) :
    stripStepFn^[k] (true :: t) = true :: t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

private lemma iterate_stripStepFn_eq (s : List Bool) (k : ℕ) (hs : s.length ≤ k) :
    stripStepFn^[k] s = stripLeadingFalse s := by
  induction k generalizing s with
  | zero =>
    obtain rfl : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases s with
    | nil => exact ih [] (by simp)
    | cons b t =>
      cases b
      · exact ih t (by simp at hs; omega)
      · exact iterate_stripStepFn_true t k

/-- Strips trailing `false` bits from a little-endian Boolean list via `iterUnary`, producing the
canonical `Computability.encodeNat` representation. -/
def toEncodeNatBits (L : List Bool) : List Bool :=
  (iterUnary (fun p : (List Bool × ℕ) × List Bool ↦ stripStepFn p.2) id
    L.reverse L.reverse.length).reverse

/-- Stripping leading big-endian zero bits produces `Computability.encodeNat (bitsToNat L)`. -/
theorem toEncodeNatBits_eq_encodeNat (L : List Bool) :
    toEncodeNatBits L = encodeNat (bitsToNat L) := by
  rw [toEncodeNatBits, iterUnary_iterate]
  dsimp only [id_eq]
  rw [iterate_stripStepFn_eq L.reverse L.reverse.length le_rfl]
  have hstrip : ∀ xs : List Bool,
      (stripLeadingFalse xs.reverse).reverse = encodeNat (bitsToNat xs) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      rw [bitsToNat_cons, List.reverse_cons]
      by_cases hx0 : bitsToNat xs = 0
      · rw [hx0] at ih ⊢
        have hnil : stripLeadingFalse xs.reverse = [] := by
          have h0 : encodeNat 0 = [] := rfl
          rw [h0] at ih
          simpa using congrArg List.reverse ih
        have hall : ∀ ys : List Bool, stripLeadingFalse ys = [] →
            stripLeadingFalse (ys ++ [b]) = if b then [true] else [] := by
          intro ys hys
          induction ys with
          | nil => cases b <;> rfl
          | cons c ys ihys =>
            cases c
            · exact ihys hys
            · cases hys
        rw [hall xs.reverse hnil]
        have h0 : encodeNat 0 = [] := rfl
        have h1 : encodeNat 1 = [true] := rfl
        cases b <;> simp [h0, h1]
      · have hpos : 0 < bitsToNat xs := Nat.pos_of_ne_zero hx0
        have hne : encodeNat (bitsToNat xs) ≠ [] := by
          cases hnum : ((bitsToNat xs : ℕ) : Num) with
          | zero =>
            have h0 := congrArg (fun x : Num ↦ (x : ℕ)) hnum
            simp only [Num.to_of_nat] at h0
            change bitsToNat xs = 0 at h0
            omega
          | pos p =>
            rw [show encodeNat (bitsToNat xs) = encodeNum (Num.pos p) by
              change encodeNum ((bitsToNat xs : ℕ) : Num) = _; rw [hnum]]
            exact encodePosNum_nonempty p
        have hhead : ∃ t, stripLeadingFalse xs.reverse = true :: t := by
          cases hsf : stripLeadingFalse xs.reverse with
          | nil =>
            have h0 : encodeNat (bitsToNat xs) = [] := by rw [← ih, hsf]; rfl
            exact absurd h0 hne
          | cons c t =>
            have hc : ∀ ys : List Bool, stripLeadingFalse ys = c :: t → c = true := by
              intro ys hys
              induction ys with
              | nil => cases hys
              | cons d ds ihds =>
                cases d
                · exact ihds hys
                · simp only [stripLeadingFalse] at hys
                  exact (List.cons.inj hys).1.symm
            exact ⟨t, hc xs.reverse hsf ▸ rfl⟩
        rcases hhead with ⟨t, ht⟩
        have hcat : ∀ ys : List Bool, stripLeadingFalse ys = true :: t →
            stripLeadingFalse (ys ++ [b]) = stripLeadingFalse ys ++ [b] := by
          intro ys hys
          induction ys with
          | nil => cases hys
          | cons c ys ihys =>
            cases c
            · exact ihys hys
            · simp [stripLeadingFalse]
        rw [hcat xs.reverse ht, List.reverse_append, List.reverse_singleton,
          List.singleton_append, ih, encodeNat_bit_pos hpos]
  exact hstrip L

/-- Polynomial-time witness for `toEncodeNatBits`. -/
theorem cip_toEncodeNatBits :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      toEncodeNatBits := by
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ stripStepFn p.2) :=
    ComputableInPolyTime.ite (cip_headD psnd) psnd (cip_tail psnd)
  have hiter := (cip_length_bits (computableInPolyTime_id _)).iterate_unary
    (computableInPolyTime_id _) (step := fun p ↦ stripStepFn p.2) hstep Polynomial.X
    fun L j _ ↦ by
      rw [iterUnary_iterate]
      simpa using length_iterate_stripStepFn L j
  exact ((cip_reverse (computableInPolyTime_id _)).comp hiter).comp
    computableInPolyTime_list_reverse

/-! ### Fixed-width addition `addBits` -/

private def addStep (p : (((ℕ × List Bool) × List Bool) × ℕ) × List Bool) : List Bool :=
  let c := p.2.headD false
  let a := p.1.1.1.2.getD p.1.2 false
  let b := p.1.1.2.getD p.1.2 false
  let sumBit := !((!(a == b)) == c)
  let nextCarry := (a && b) || ((a || b) && c)
  nextCarry :: (sumBit :: p.2.tail)

/-- Fixed-width `w`-bit little-endian addition. -/
def addBits (w : ℕ) (xs ys : List Bool) : List Bool :=
  (iterUnary addStep (fun _ ↦ [false]) ((w, xs), ys) w).tail.reverse

private lemma addStep_inv (w : ℕ) (xs ys : List Bool) (j : ℕ) :
    ∃ carry outRev,
      iterUnary addStep (fun _ ↦ [false]) ((w, xs), ys) j = carry :: outRev ∧
      outRev.length = j ∧
      bitsToNat outRev.reverse + (if carry then 2 ^ j else 0) =
        bitsToNatPrefix xs j + bitsToNatPrefix ys j := by
  induction j with
  | zero => exact ⟨false, [], by rw [iterUnary_zero], rfl, rfl⟩
  | succ j ih =>
    rcases ih with ⟨c, outRev, hiter, hlen, hval⟩
    rw [iterUnary_succ, hiter]
    dsimp only [addStep]
    refine ⟨(xs.getD j false && ys.getD j false) ||
        ((xs.getD j false || ys.getD j false) && c),
      (!((!(xs.getD j false == ys.getD j false)) == c)) :: outRev, rfl, by simp [hlen], ?_⟩
    rw [List.reverse_cons, bitsToNat_append, List.length_reverse, hlen, bitsToNatPrefix_succ,
      bitsToNatPrefix_succ]
    have hstep :
        (if (!((!(xs.getD j false == ys.getD j false)) == c)) = true then 2 ^ j else 0) +
          (if ((xs.getD j false && ys.getD j false) ||
            ((xs.getD j false || ys.getD j false) && c)) = true then 2 ^ (j + 1) else 0) =
        (if xs.getD j false = true then 2 ^ j else 0) +
          (if ys.getD j false = true then 2 ^ j else 0) + (if c = true then 2 ^ j else 0) := by
      cases xs.getD j false <;> cases ys.getD j false <;> cases c <;> simp [pow_succ'] <;> omega
    generalize (!((!(xs.getD j false == ys.getD j false)) == c)) = sb at hstep ⊢
    have hbit : bitsToNat [sb] = if sb = true then 1 else 0 := by
      rw [bitsToNat_cons, bitsToNat_nil, mul_zero, add_zero]
    rw [hbit]
    cases sb <;>
      simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_zero] at hstep ⊢ <;> omega

/-- Fixed-width bit addition preserves width `w`. -/
theorem length_addBits (w : ℕ) (xs ys : List Bool) : (addBits w xs ys).length = w := by
  rcases addStep_inv w xs ys w with ⟨_, outRev, hiter, hlen, _⟩
  simp [addBits, hiter, hlen]

/-- Correctness of `addBits` when `bitsToNat xs + bitsToNat ys < 2 ^ w`. -/
theorem bitsToNat_addBits {w : ℕ} {xs ys : List Bool}
    (hx : xs.length = w) (hy : ys.length = w) (hsum : bitsToNat xs + bitsToNat ys < 2 ^ w) :
    bitsToNat (addBits w xs ys) = bitsToNat xs + bitsToNat ys := by
  rcases addStep_inv w xs ys w with ⟨carry, outRev, hiter, _, hval⟩
  have hx_pre : bitsToNatPrefix xs w = bitsToNat xs := by rw [← hx, bitsToNatPrefix_length]
  have hy_pre : bitsToNatPrefix ys w = bitsToNat ys := by rw [← hy, bitsToNatPrefix_length]
  rw [hx_pre, hy_pre] at hval
  have hc : carry = false := by
    cases carry
    · rfl
    · simp only [↓reduceIte] at hval; omega
  rw [hc] at hval
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hval
  simpa [addBits, hiter] using hval

private lemma cip_addBits_raw :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun q ↦ addBits q.1.1 q.1.2 q.2) := by
  let encα := encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
    (id : List Bool → List Bool)
  let enc := encodeProdList (encodeProdList encα unaryUnit) (id : List Bool → List Bool)
  have hxs : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp psnd
  have hys : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hj : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
  have hc : ComputableInPolyTime enc encodeBool (fun p ↦ p.2.headD false) := cip_headD psnd
  have ha : ComputableInPolyTime enc encodeBool (fun p ↦ p.1.1.1.2.getD p.1.2 false) :=
    cip_getD hxs hj
  have hb : ComputableInPolyTime enc encodeBool (fun p ↦ p.1.1.2.getD p.1.2 false) :=
    cip_getD hys hj
  have hsum : ComputableInPolyTime enc encodeBool
      (fun p ↦ !((!(p.1.1.1.2.getD p.1.2 false == p.1.1.2.getD p.1.2 false)) ==
        p.2.headD false)) :=
    ((ha.beq_bool hb).not.beq_bool hc).not
  have hcarry : ComputableInPolyTime enc encodeBool
      (fun p ↦ (p.1.1.1.2.getD p.1.2 false && p.1.1.2.getD p.1.2 false) ||
        ((p.1.1.1.2.getD p.1.2 false || p.1.1.2.getD p.1.2 false) && p.2.headD false)) :=
    (ha.and hb).or ((ha.or hb).and hc)
  have hstep : ComputableInPolyTime enc (id : List Bool → List Bool) addStep :=
    cip_cons hcarry (cip_cons hsum (cip_tail psnd))
  have hbound : ComputableInPolyTime encα unaryUnit (fun q ↦ q.1.1) := pfst.comp pfst
  have hinit : ComputableInPolyTime encα (id : List Bool → List Bool) (fun _ ↦ [false]) :=
    cip_const_bits encα [false]
  have hiter := hbound.iterate_unary hinit hstep (Polynomial.X + Polynomial.C 1)
    fun q j hj ↦ by
      rcases addStep_inv q.1.1 q.1.2 q.2 j with ⟨_, outRev, hEq, hlen, _⟩
      rw [hEq, List.length_cons, hlen]
      simp only [encα, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        length_encodeProdList, length_unaryUnit, id_eq]
      change j + 1 ≤ q.1.1 + q.1.2.length + q.2.length + 1
      omega
  exact cip_reverse (cip_tail hiter)

/-- Polynomial-time combinator for fixed-width `addBits`. -/
theorem cip_addBits {α αΓ : Type} {ea : α → List αΓ}
    {w : α → ℕ} {xs ys : α → List Bool}
    (hw : ComputableInPolyTime ea unaryUnit w)
    (hxs : ComputableInPolyTime ea (id : List Bool → List Bool) xs)
    (hys : ComputableInPolyTime ea (id : List Bool → List Bool) ys) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ addBits (w x) (xs x) (ys x)) :=
  ((hw.prodMk hxs).prodMk hys).comp cip_addBits_raw

/-! ### Fixed-width left shift `shiftBits` and multiplication `mulBits` -/

/-- Fixed-width `w`-bit little-endian left shift by `j` bits. -/
def shiftBits (w : ℕ) (xs : List Bool) (j : ℕ) : List Bool :=
  (List.range w).map (fun i ↦ if decide (i < j) then false else xs.getD (i - j) false)

/-- Fixed-width left shift preserves width `w`. -/
theorem length_shiftBits (w : ℕ) (xs : List Bool) (j : ℕ) : (shiftBits w xs j).length = w := by
  simp [shiftBits]

private lemma getD_shiftBits_lt {w : ℕ} (xs : List Bool) (j i : ℕ) (hiw : i < w) :
    (shiftBits w xs j).getD i false = if i < j then false else xs.getD (i - j) false := by
  rw [shiftBits, list_getD_map_range false w _ hiw]
  simp

private lemma bitsToNatPrefix_shiftBits_le (w : ℕ) (xs : List Bool) (j k : ℕ) (hkw : k ≤ w)
    (hkj : k ≤ j) : bitsToNatPrefix (shiftBits w xs j) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bitsToNatPrefix_succ, ih (by omega) (by omega), getD_shiftBits_lt xs j k (by omega),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : k < j) h)]
    simp

private lemma bitsToNatPrefix_shiftBits_ge (w : ℕ) (xs : List Bool) (j k : ℕ) (hjk : j ≤ k)
    (hkw : k ≤ w) :
    bitsToNatPrefix (shiftBits w xs j) k = 2 ^ j * bitsToNatPrefix xs (k - j) := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp [bitsToNatPrefix_zero]
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · rw [Nat.sub_self, bitsToNatPrefix_shiftBits_le w xs (k + 1) (k + 1) hkw le_rfl]
      simp [bitsToNatPrefix_zero]
    · have hget := getD_shiftBits_lt xs j k (by omega : k < w)
      have hnot : ¬ k < j := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)] at hget
      rw [bitsToNatPrefix_succ, ih (by omega) (by omega), hget,
        show k + 1 - j = (k - j) + 1 by omega, bitsToNatPrefix_succ, mul_add]
      congr 1
      cases xs.getD (k - j) false
      · simp
      · simp only [↓reduceIte]
        rw [← pow_add, show j + (k - j) = k by omega]

/-- Correctness of `shiftBits` when `bitsToNat xs * 2 ^ j < 2 ^ w`. -/
theorem bitsToNat_shiftBits {w : ℕ} {xs : List Bool} {j : ℕ} (hx : xs.length = w)
    (hfit : bitsToNat xs * 2 ^ j < 2 ^ w) :
    bitsToNat (shiftBits w xs j) = bitsToNat xs * 2 ^ j := by
  rw [← bitsToNatPrefix_length (shiftBits w xs j), length_shiftBits]
  rcases le_or_gt j w with hjw | hwj
  · rw [bitsToNatPrefix_shiftBits_ge w xs j w hjw le_rfl, mul_comm]
    congr 1
    have hzero : ∀ t, w - j ≤ t → xs.getD t false = false := by
      intro t ht
      by_contra hne
      have htrue : xs.getD t false = true := Bool.eq_true_of_not_eq_false hne
      have h2t : 2 ^ t ≤ bitsToNat xs := ge_two_pow_of_getD_true htrue
      have hpow : 2 ^ w ≤ 2 ^ (t + j) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul : 2 ^ (t + j) ≤ bitsToNat xs * 2 ^ j := by
        rw [pow_add]; exact Nat.mul_le_mul_right _ h2t
      omega
    have heq : ∀ m, w - j ≤ m → bitsToNatPrefix xs m = bitsToNatPrefix xs (w - j) := by
      intro m hm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      induction d with
      | zero => rfl
      | succ d ihd =>
        rw [← Nat.add_assoc, bitsToNatPrefix_succ, ihd (by omega), hzero _ (by omega)]
        simp
    have hx_pre : bitsToNatPrefix xs w = bitsToNat xs := by rw [← hx, bitsToNatPrefix_length]
    rw [← hx_pre]
    exact (heq w (Nat.sub_le w j)).symm
  · have hx0 : bitsToNat xs = 0 := by
      have h2 : 2 ^ w < 2 ^ j := Nat.pow_lt_pow_right (by decide) hwj
      by_contra hne
      have h1 : 1 ≤ bitsToNat xs := Nat.pos_of_ne_zero hne
      have : 2 ^ j ≤ bitsToNat xs * 2 ^ j := Nat.le_mul_of_pos_left _ h1
      omega
    rw [bitsToNatPrefix_shiftBits_le w xs j w le_rfl hwj.le, hx0, zero_mul]

/-- Polynomial-time combinator for fixed-width `shiftBits`. -/
theorem cip_shiftBits {α αΓ : Type} {ea : α → List αΓ}
    {w : α → ℕ} {xs : α → List Bool} {j : α → ℕ}
    (hw : ComputableInPolyTime ea unaryUnit w)
    (hxs : ComputableInPolyTime ea (id : List Bool → List Bool) xs)
    (hj : ComputableInPolyTime ea unaryUnit j) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ shiftBits (w x) (xs x) (j x)) := by
  let enc := encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool)) unaryUnit
  have hraw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q ↦ shiftBits q.1.1 q.1.2 q.2) := by
    let encp := encodeProdList enc unaryUnit
    have hbw : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1) := pfst.comp pfst
    have hi : ComputableInPolyTime encp unaryUnit (fun p ↦ p.2) := psnd
    have hq_j : ComputableInPolyTime encp unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
    have hq_xs : ComputableInPolyTime encp (id : List Bool → List Bool) (fun p ↦ p.1.1.2) :=
      (pfst.comp pfst).comp psnd
    have hf : ComputableInPolyTime encp encodeBool
        (fun p ↦ if decide (p.2 < p.1.2) then false else p.1.1.2.getD (p.2 - p.1.2) false) :=
      ComputableInPolyTime.ite (cip_lt_nat hi hq_j)
        (cip_const_bool encp false) (cip_getD hq_xs (cip_sub hi hq_j))
    exact hbw.build_bool_list hf
  exact ((hw.prodMk hxs).prodMk hj).comp hraw

private def mulStep (p : (((ℕ × List Bool) × List Bool) × ℕ) × List Bool) : List Bool :=
  if p.1.1.2.getD p.1.2 false then
    addBits p.1.1.1.1 p.2 (shiftBits p.1.1.1.1 p.1.1.1.2 p.1.2)
  else p.2

/-- Fixed-width `w`-bit little-endian multiplication. -/
def mulBits (w : ℕ) (xs ys : List Bool) : List Bool :=
  iterUnary mulStep (fun q ↦ List.replicate q.1.1 false) ((w, xs), ys) w

private lemma length_iterUnary_mulStep (w : ℕ) (xs ys : List Bool) (k : ℕ) :
    (iterUnary mulStep (fun q ↦ List.replicate q.1.1 false) ((w, xs), ys) k).length = w := by
  induction k with
  | zero => rw [iterUnary_zero]; simp
  | succ k ih =>
    rw [iterUnary_succ]
    dsimp only [mulStep]
    split_ifs
    · exact length_addBits w _ _
    · exact ih

/-- Fixed-width multiplication preserves width `w`. -/
theorem length_mulBits (w : ℕ) (xs ys : List Bool) : (mulBits w xs ys).length = w :=
  length_iterUnary_mulStep w xs ys w

/-- Correctness of `mulBits` when `bitsToNat xs * bitsToNat ys < 2 ^ w`. -/
theorem bitsToNat_mulBits {w : ℕ} {xs ys : List Bool}
    (hx : xs.length = w) (hy : ys.length = w) (hprod : bitsToNat xs * bitsToNat ys < 2 ^ w) :
    bitsToNat (mulBits w xs ys) = bitsToNat xs * bitsToNat ys := by
  have hinv : ∀ k ≤ w,
      bitsToNat (iterUnary mulStep (fun q ↦ List.replicate q.1.1 false) ((w, xs), ys) k) =
        bitsToNat xs * bitsToNatPrefix ys k := by
    intro k hk
    induction k with
    | zero => rw [iterUnary_zero]; simp [bitsToNat_replicate_false, bitsToNatPrefix_zero]
    | succ k ih =>
      rw [iterUnary_succ, bitsToNatPrefix_succ, mul_add]
      dsimp only [mulStep]
      have hlen_acc :
          (iterUnary mulStep (fun q ↦ List.replicate q.1.1 false) ((w, xs), ys) k).length = w :=
        length_iterUnary_mulStep w xs ys k
      cases hbit : ys.getD k false
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
        exact ih (by omega)
      · simp only [↓reduceIte]
        have h2k : 2 ^ k ≤ bitsToNat ys := ge_two_pow_of_getD_true hbit
        have hfit : bitsToNat xs * 2 ^ k < 2 ^ w :=
          lt_of_le_of_lt (Nat.mul_le_mul_left _ h2k) hprod
        have hsh := bitsToNat_shiftBits hx hfit
        have hpre : bitsToNatPrefix ys (k + 1) ≤ bitsToNat ys := by
          calc bitsToNatPrefix ys (k + 1)
              ≤ bitsToNatPrefix ys ys.length := bitsToNatPrefix_mono ys (by omega)
            _ = bitsToNat ys := bitsToNatPrefix_length ys
        have hsum_le : bitsToNat xs * bitsToNatPrefix ys k + bitsToNat xs * 2 ^ k < 2 ^ w := by
          calc bitsToNat xs * bitsToNatPrefix ys k + bitsToNat xs * 2 ^ k
              = bitsToNat xs * (bitsToNatPrefix ys k + 2 ^ k) := by rw [← Nat.mul_add]
            _ = bitsToNat xs * bitsToNatPrefix ys (k + 1) := by
              rw [bitsToNatPrefix_succ, hbit]; rfl
            _ ≤ bitsToNat xs * bitsToNat ys := Nat.mul_le_mul_left _ hpre
            _ < 2 ^ w := hprod
        have hacc := ih (by omega)
        rw [bitsToNat_addBits hlen_acc (length_shiftBits w xs k) (by omega), hacc, hsh]
  have hres := hinv w le_rfl
  have hy_pre : bitsToNatPrefix ys w = bitsToNat ys := by rw [← hy, bitsToNatPrefix_length]
  rw [hy_pre] at hres
  exact hres

private lemma cip_mulBits_raw :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun q ↦ mulBits q.1.1 q.1.2 q.2) := by
  let encα := encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
    (id : List Bool → List Bool)
  let enc := encodeProdList (encodeProdList encα unaryUnit) (id : List Bool → List Bool)
  have hw : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pfst
  have hxs : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp psnd
  have hys : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hj : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
  have hacc : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.2) := psnd
  have hstep : ComputableInPolyTime enc (id : List Bool → List Bool) mulStep :=
    ComputableInPolyTime.ite (cip_getD hys hj)
      (cip_addBits hw hacc (cip_shiftBits hw hxs hj)) hacc
  have hbound : ComputableInPolyTime encα unaryUnit (fun q ↦ q.1.1) := pfst.comp pfst
  have hinit : ComputableInPolyTime encα (id : List Bool → List Bool)
      (fun q ↦ List.replicate q.1.1 false) :=
    cip_replicate hbound (cip_const_bool encα false)
  exact hbound.iterate_unary hinit hstep Polynomial.X fun q k _ ↦ by
    rw [length_iterUnary_mulStep]
    simp only [encα, Polynomial.eval_X, length_encodeProdList, length_unaryUnit, id_eq]
    change q.1.1 ≤ q.1.1 + q.1.2.length + q.2.length
    omega

/-- Polynomial-time combinator for fixed-width `mulBits`. -/
theorem cip_mulBits {α αΓ : Type} {ea : α → List αΓ}
    {w : α → ℕ} {xs ys : α → List Bool}
    (hw : ComputableInPolyTime ea unaryUnit w)
    (hxs : ComputableInPolyTime ea (id : List Bool → List Bool) xs)
    (hys : ComputableInPolyTime ea (id : List Bool → List Bool) ys) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ mulBits (w x) (xs x) (ys x)) :=
  ((hw.prodMk hxs).prodMk hys).comp cip_mulBits_raw

/-! ### Bit-table slicing, unit constant `oneBits`, and slot addressing -/

/-- Extracts `len` bits from `L` starting at offset `off` (padding with `false`). -/
def sliceBits (L : List Bool) (off len : ℕ) : List Bool :=
  (List.range len).map (fun b ↦ L.getD (off + b) false)

/-- `sliceBits L off len` returns a bit list of length `len`. -/
theorem length_sliceBits (L : List Bool) (off len : ℕ) : (sliceBits L off len).length = len := by
  simp [sliceBits]

/-- Left slice of an appended pair `a ++ b` recovers `a` when `a.length = w`. -/
theorem sliceBits_append_left {a b : List Bool} {w : ℕ} (ha : a.length = w) :
    sliceBits (a ++ b) 0 w = a := by
  refine List.ext_getElem (by simp [length_sliceBits, ha]) fun i hi _ ↦ ?_
  rw [length_sliceBits] at hi
  simp only [sliceBits, List.getElem_map, List.getElem_range, zero_add]
  have hi' : i < a.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi',
    List.getElem?_eq_getElem hi', Option.getD_some]

/-- Right slice of an appended pair `a ++ b` recovers `b` when `a.length = w` and `b.length = w`. -/
theorem sliceBits_append_right {a b : List Bool} {w : ℕ}
    (ha : a.length = w) (hb : b.length = w) : sliceBits (a ++ b) w w = b := by
  refine List.ext_getElem (by simp [length_sliceBits, hb]) fun i hi _ ↦ ?_
  rw [length_sliceBits] at hi
  simp only [sliceBits, List.getElem_map, List.getElem_range]
  have hi' : i < b.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ha,
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi', Option.getD_some]

/-- Polynomial-time combinator for `sliceBits`. -/
theorem cip_sliceBits {α αΓ : Type} {ea : α → List αΓ}
    {L : α → List Bool} {off len : α → ℕ}
    (hL : ComputableInPolyTime ea (id : List Bool → List Bool) L)
    (hoff : ComputableInPolyTime ea unaryUnit off)
    (hlen : ComputableInPolyTime ea unaryUnit len) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ sliceBits (L x) (off x) (len x)) := by
  let enc := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
  have hraw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q ↦ sliceBits q.1.1 q.1.2 q.2) := by
    let encp := encodeProdList enc unaryUnit
    have hblen : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2) := psnd
    have hf : ComputableInPolyTime encp encodeBool (fun p ↦ p.1.1.1.getD (p.1.1.2 + p.2) false) :=
      cip_getD ((pfst.comp pfst).comp pfst) (cip_add ((pfst.comp pfst).comp psnd) psnd)
    exact hblen.build_bool_list hf
  exact ((hL.prodMk hoff).prodMk hlen).comp hraw

/-- Fixed-width `w`-bit representation of `1`. -/
def oneBits (w : ℕ) : List Bool :=
  (List.range w).map (fun i ↦ decide (i = 0))

/-- `oneBits w` has length `w`. -/
theorem length_oneBits (w : ℕ) : (oneBits w).length = w := by simp [oneBits]

/-- `oneBits w` decodes to `1` whenever `1 ≤ w`. -/
theorem bitsToNat_oneBits {w : ℕ} (hw : 1 ≤ w) : bitsToNat (oneBits w) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hw
  rw [oneBits, show m + 1 = Nat.succ m by rfl, List.range_succ_eq_map, List.map_cons,
    bitsToNat_cons]
  simp only [decide_true, ↓reduceIte, List.map_map, Function.comp_def, Nat.succ_ne_zero,
    decide_false, List.map_const', bitsToNat_replicate_false, mul_zero, add_zero]

/-- Polynomial-time combinator for `oneBits`. -/
theorem cip_oneBits {α αΓ : Type} {ea : α → List αΓ} {w : α → ℕ}
    (hw : ComputableInPolyTime ea unaryUnit w) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ oneBits (w x)) := by
  have hraw : ComputableInPolyTime unaryUnit (id : List Bool → List Bool) oneBits := by
    let encp := encodeProdList unaryUnit unaryUnit
    exact (computableInPolyTime_id unaryUnit).build_bool_list
      (cip_eq_nat psnd (cip_const_nat encp 0))
  exact hw.comp hraw

/-- Linear slot index `(t * (n + 1) + r) * (n + 1) + j` in a `3 × (n+1) × (n+1)` table. -/
def slotIdx (n t r j : ℕ) : ℕ :=
  (t * (n + 1) + r) * (n + 1) + j

/-- Total bit length `3 * (n + 1) * (n + 1) * w` of a slot table with entry width `w`. -/
def tableLen (n w : ℕ) : ℕ :=
  3 * (n + 1) * (n + 1) * w

theorem tableLen_def (n w : ℕ) : tableLen n w = 3 * (n + 1) * (n + 1) * w := by rfl

/-- Reads the `w`-bit integer stored at slot `(t, r, j)` of `tbl`. -/
def getSlot (n w : ℕ) (tbl : List Bool) (t r j : ℕ) : List Bool :=
  sliceBits tbl (slotIdx n t r j * w) w

/-- Writes `val` (of width `w`) into slot `(t, r, j)` of `tbl`. -/
def setSlot (n w : ℕ) (tbl : List Bool) (t r j : ℕ) (val : List Bool) : List Bool :=
  let base := slotIdx n t r j * w
  (List.range tbl.length).map fun pos ↦
    if decide (base ≤ pos) && decide (pos < base + w) then val.getD (pos - base) false
    else tbl.getD pos false

/-- Writes all three table entries `(v₀, v₁, v₂)` at row `r` and column `j`. -/
def setRowTriple (n w : ℕ) (tbl : List Bool) (r j : ℕ) (v₀ v₁ v₂ : List Bool) : List Bool :=
  setSlot n w (setSlot n w (setSlot n w tbl 0 r j v₀) 1 r j v₁) 2 r j v₂

/-- `getSlot` returns a bit list of width `w`. -/
theorem length_getSlot (n w : ℕ) (tbl : List Bool) (t r j : ℕ) :
    (getSlot n w tbl t r j).length = w :=
  length_sliceBits _ _ _

/-- `setSlot` preserves table bit length. -/
theorem length_setSlot (n w : ℕ) (tbl : List Bool) (t r j : ℕ) (val : List Bool) :
    (setSlot n w tbl t r j val).length = tbl.length := by
  simp [setSlot]

/-- `setRowTriple` preserves table bit length. -/
theorem length_setRowTriple (n w : ℕ) (tbl : List Bool) (r j : ℕ) (v₀ v₁ v₂ : List Bool) :
    (setRowTriple n w tbl r j v₀ v₁ v₂).length = tbl.length := by
  simp [setRowTriple, length_setSlot]

private lemma slotIdx_lt {n t r j : ℕ} (ht : t < 3) (hr : r ≤ n) (hj : j ≤ n) :
    slotIdx n t r j < 3 * (n + 1) * (n + 1) := by
  rw [slotIdx]
  have ht2 : t ≤ 2 := by omega
  have h1 : t * (n + 1) + r < 3 * (n + 1) := by
    calc t * (n + 1) + r ≤ 2 * (n + 1) + n := Nat.add_le_add (Nat.mul_le_mul_right _ ht2) hr
      _ < 3 * (n + 1) := by rw [Nat.add_one_mul 2 (n + 1)]; omega
  calc (t * (n + 1) + r) * (n + 1) + j
      < (t * (n + 1) + r) * (n + 1) + (n + 1) := by omega
    _ = (t * (n + 1) + r + 1) * (n + 1) := by rw [Nat.add_one_mul]
    _ ≤ 3 * (n + 1) * (n + 1) := Nat.mul_le_mul_right _ h1

private lemma slotIdx_inj {n t₁ r₁ j₁ t₂ r₂ j₂ : ℕ}
    (hr₁ : r₁ ≤ n) (hj₁ : j₁ ≤ n) (hr₂ : r₂ ≤ n) (hj₂ : j₂ ≤ n)
    (heq : slotIdx n t₁ r₁ j₁ = slotIdx n t₂ r₂ j₂) :
    t₁ = t₂ ∧ r₁ = r₂ ∧ j₁ = j₂ := by
  have hn1 : 0 < n + 1 := Nat.succ_pos n
  have hj1 : j₁ = slotIdx n t₁ r₁ j₁ % (n + 1) := by
    rw [slotIdx, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hj2 : j₂ = slotIdx n t₂ r₂ j₂ % (n + 1) := by
    rw [slotIdx, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hj_eq : j₁ = j₂ := by rw [hj1, hj2, heq]
  subst hj_eq
  rw [slotIdx, slotIdx] at heq
  have hq : t₁ * (n + 1) + r₁ = t₂ * (n + 1) + r₂ :=
    Nat.eq_of_mul_eq_mul_right hn1 (by omega)
  have hr_eq : r₁ = r₂ := by
    have h1 : r₁ = (t₁ * (n + 1) + r₁) % (n + 1) := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : r₂ = (t₂ * (n + 1) + r₂) % (n + 1) := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2, hq]
  subst hr_eq
  exact ⟨Nat.eq_of_mul_eq_mul_right hn1 (by omega), rfl, rfl⟩

/-- Reading back the same slot after `setSlot` returns `val`. -/
theorem getSlot_setSlot_self {n w : ℕ} {tbl : List Bool} {t r j : ℕ} {val : List Bool}
    (htbl : tbl.length = tableLen n w) (hval : val.length = w)
    (ht : t < 3) (hr : r ≤ n) (hj : j ≤ n) :
    getSlot n w (setSlot n w tbl t r j val) t r j = val := by
  refine List.ext_getElem (by rw [length_getSlot, hval]) fun b hb _ ↦ ?_
  rw [length_getSlot] at hb
  have hslot : slotIdx n t r j < 3 * (n + 1) * (n + 1) := slotIdx_lt ht hr hj
  have hpos_lt : slotIdx n t r j * w + b < tbl.length := by
    rw [htbl, tableLen]
    have : slotIdx n t r j * w + w ≤ 3 * (n + 1) * (n + 1) * w := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hslot
    omega
  simp only [getSlot, sliceBits, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa [length_setSlot] using hpos_lt), Option.getD_some]
  simp only [setSlot, List.getElem_map, List.getElem_range]
  have h1 : slotIdx n t r j * w ≤ slotIdx n t r j * w + b := by omega
  have h2 : slotIdx n t r j * w + b < slotIdx n t r j * w + w := by omega
  simp only [h1, decide_true, h2, Bool.and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  have hbv : b < val.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbv, Option.getD_some]

/-- `setSlot` leaves all distinct slots `(t', r', j') ≠ (t, r, j)` unchanged. -/
theorem getSlot_setSlot_ne {n w : ℕ} {tbl : List Bool} {t r j t' r' j' : ℕ}
    {val : List Bool} (hr : r ≤ n) (hj : j ≤ n) (hr' : r' ≤ n) (hj' : j' ≤ n)
    (hne : t ≠ t' ∨ r ≠ r' ∨ j ≠ j') :
    getSlot n w (setSlot n w tbl t r j val) t' r' j' = getSlot n w tbl t' r' j' := by
  have hidx_ne : slotIdx n t r j ≠ slotIdx n t' r' j' := by
    intro heq
    obtain ⟨h1, h2, h3⟩ := slotIdx_inj hr hj hr' hj' heq
    omega
  refine List.ext_getElem (by simp [length_getSlot]) fun b hb _ ↦ ?_
  rw [length_getSlot] at hb
  simp only [getSlot, sliceBits, List.getElem_map, List.getElem_range]
  set pos := slotIdx n t' r' j' * w + b
  by_cases hpos : pos < tbl.length
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa [length_setSlot] using hpos), Option.getD_some]
    simp only [setSlot, List.getElem_map, List.getElem_range]
    have hdisj : ¬ (slotIdx n t r j * w ≤ pos ∧ pos < slotIdx n t r j * w + w) := by
      intro ⟨hlo, hhi⟩
      rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
      · have : (slotIdx n t r j + 1) * w ≤ slotIdx n t' r' j' * w := Nat.mul_le_mul_right _ hlt
        rw [Nat.add_one_mul] at this
        omega
      · have : (slotIdx n t' r' j' + 1) * w ≤ slotIdx n t r j * w := Nat.mul_le_mul_right _ hgt
        rw [Nat.add_one_mul] at this
        omega
    have hfalse : (decide (slotIdx n t r j * w ≤ pos) &&
        decide (pos < slotIdx n t r j * w + w)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_contra h
      push Not at h
      exact hdisj h
    rw [hfalse]
    rfl
  · have hlen : (setSlot n w tbl t r j val).length ≤ pos := by
      rw [length_setSlot]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]

/-- Reading slot `0` at `(r, j)` after `setRowTriple` returns `v₀`. -/
theorem getSlot_setRowTriple_self_0 {n w : ℕ} {tbl : List Bool} {r j : ℕ} {v₀ v₁ v₂ : List Bool}
    (htbl : tbl.length = tableLen n w) (hv : v₀.length = w) (hr : r ≤ n) (hj : j ≤ n) :
    getSlot n w (setRowTriple n w tbl r j v₀ v₁ v₂) 0 r j = v₀ := by
  rw [setRowTriple,
    getSlot_setSlot_ne hr hj hr hj (Or.inl (by decide)),
    getSlot_setSlot_ne hr hj hr hj (Or.inl (by decide)),
    getSlot_setSlot_self htbl hv (by decide) hr hj]

/-- Reading slot `1` at `(r, j)` after `setRowTriple` returns `v₁`. -/
theorem getSlot_setRowTriple_self_1 {n w : ℕ} {tbl : List Bool} {r j : ℕ} {v₀ v₁ v₂ : List Bool}
    (htbl : tbl.length = tableLen n w) (hv : v₁.length = w) (hr : r ≤ n) (hj : j ≤ n) :
    getSlot n w (setRowTriple n w tbl r j v₀ v₁ v₂) 1 r j = v₁ := by
  have htbl1 : (setSlot n w tbl 0 r j v₀).length = tableLen n w := by
    rw [length_setSlot, htbl]
  rw [setRowTriple,
    getSlot_setSlot_ne hr hj hr hj (Or.inl (by decide)),
    getSlot_setSlot_self htbl1 hv (by decide) hr hj]

/-- Reading slot `2` at `(r, j)` after `setRowTriple` returns `v₂`. -/
theorem getSlot_setRowTriple_self_2 {n w : ℕ} {tbl : List Bool} {r j : ℕ} {v₀ v₁ v₂ : List Bool}
    (htbl : tbl.length = tableLen n w) (hv : v₂.length = w) (hr : r ≤ n) (hj : j ≤ n) :
    getSlot n w (setRowTriple n w tbl r j v₀ v₁ v₂) 2 r j = v₂ := by
  have htbl2 : (setSlot n w (setSlot n w tbl 0 r j v₀) 1 r j v₁).length = tableLen n w := by
    rw [length_setSlot, length_setSlot, htbl]
  rw [setRowTriple, getSlot_setSlot_self htbl2 hv (by decide) hr hj]

/-- `setRowTriple` at `(r, j)` leaves all distinct entries `(r', j') ≠ (r, j)` unchanged. -/
theorem getSlot_setRowTriple_ne {n w : ℕ} {tbl : List Bool} {r j t' r' j' : ℕ}
    {v₀ v₁ v₂ : List Bool} (hr : r ≤ n) (hj : j ≤ n) (hr' : r' ≤ n) (hj' : j' ≤ n)
    (hne : r ≠ r' ∨ j ≠ j') :
    getSlot n w (setRowTriple n w tbl r j v₀ v₁ v₂) t' r' j' = getSlot n w tbl t' r' j' := by
  rw [setRowTriple,
    getSlot_setSlot_ne hr hj hr' hj' (Or.inr hne),
    getSlot_setSlot_ne hr hj hr' hj' (Or.inr hne),
    getSlot_setSlot_ne hr hj hr' hj' (Or.inr hne)]

/-- Polynomial-time combinator for `slotIdx`. -/
theorem cip_slotIdx {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {n t r j : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit n) (ht : ComputableInPolyTime ea unaryUnit t)
    (hr : ComputableInPolyTime ea unaryUnit r) (hj : ComputableInPolyTime ea unaryUnit j) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ slotIdx (n x) (t x) (r x) (j x)) :=
  let hn1 := cip_add hn (cip_const_nat ea 1)
  cip_add (cip_mul (cip_add (cip_mul ht hn1) hr) hn1) hj

/-- Polynomial-time combinator for `tableLen`. -/
theorem cip_tableLen {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {n w : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit n) (hw : ComputableInPolyTime ea unaryUnit w) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ tableLen (n x) (w x)) :=
  let hn1 := cip_add hn (cip_const_nat ea 1)
  cip_mul (cip_mul (cip_mul (cip_const_nat ea 3) hn1) hn1) hw

/-- Polynomial-time combinator for `getSlot`. -/
theorem cip_getSlot {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {n w : α → ℕ} {tbl : α → List Bool} {t r j : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit n) (hw : ComputableInPolyTime ea unaryUnit w)
    (htbl : ComputableInPolyTime ea (id : List Bool → List Bool) tbl)
    (ht : ComputableInPolyTime ea unaryUnit t) (hr : ComputableInPolyTime ea unaryUnit r)
    (hj : ComputableInPolyTime ea unaryUnit j) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ getSlot (n x) (w x) (tbl x) (t x) (r x) (j x)) :=
  cip_sliceBits htbl (cip_mul (cip_slotIdx hn ht hr hj) hw) hw

/-- Polynomial-time combinator for `setSlot`. -/
theorem cip_setSlot {α αΓ : Type} {ea : α → List αΓ}
    {n w : α → ℕ} {tbl : α → List Bool} {t r j : α → ℕ} {val : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit n) (hw : ComputableInPolyTime ea unaryUnit w)
    (htbl : ComputableInPolyTime ea (id : List Bool → List Bool) tbl)
    (ht : ComputableInPolyTime ea unaryUnit t) (hr : ComputableInPolyTime ea unaryUnit r)
    (hj : ComputableInPolyTime ea unaryUnit j)
    (hval : ComputableInPolyTime ea (id : List Bool → List Bool) val) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ setSlot (n x) (w x) (tbl x) (t x) (r x) (j x) (val x)) := by
  let enc := encodeProdList
    (encodeProdList (encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit)
      (id : List Bool → List Bool)) (encodeProdList unaryUnit unaryUnit)) unaryUnit)
    (id : List Bool → List Bool)
  have hraw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q ↦ setSlot q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2) := by
    let encp := encodeProdList enc unaryUnit
    have hqn : ComputableInPolyTime encp unaryUnit (fun p ↦ p.1.1.1.1.1.1) :=
      ((((pfst.comp pfst).comp pfst).comp pfst).comp pfst).comp pfst
    have hqw : ComputableInPolyTime encp unaryUnit (fun p ↦ p.1.1.1.1.1.2) :=
      ((((pfst.comp pfst).comp pfst).comp pfst).comp pfst).comp psnd
    have hqtbl : ComputableInPolyTime encp (id : List Bool → List Bool) (fun p ↦ p.1.1.1.1.2) :=
      (((pfst.comp pfst).comp pfst).comp pfst).comp psnd
    have hqt : ComputableInPolyTime encp unaryUnit (fun p ↦ p.1.1.1.2.1) :=
      (((pfst.comp pfst).comp pfst).comp psnd).comp pfst
    have hqr : ComputableInPolyTime encp unaryUnit (fun p ↦ p.1.1.1.2.2) :=
      (((pfst.comp pfst).comp pfst).comp psnd).comp psnd
    have hqj : ComputableInPolyTime encp unaryUnit (fun p ↦ p.1.1.2) :=
      (pfst.comp pfst).comp psnd
    have hqval : ComputableInPolyTime encp (id : List Bool → List Bool) (fun p ↦ p.1.2) :=
      pfst.comp psnd
    have hpos : ComputableInPolyTime encp unaryUnit (fun p ↦ p.2) := psnd
    have hbase := cip_mul (cip_slotIdx hqn hqt hqr hqj) hqw
    have hcond : ComputableInPolyTime encp encodeBool
        (fun p ↦ decide (slotIdx p.1.1.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2 *
            p.1.1.1.1.1.2 ≤ p.2) &&
          decide (p.2 < slotIdx p.1.1.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2 *
            p.1.1.1.1.1.2 + p.1.1.1.1.1.2)) :=
      (cip_le_nat hbase hpos).and (cip_lt_nat hpos (cip_add hbase hqw))
    have hf := ComputableInPolyTime.ite hcond
      (cip_getD hqval (cip_sub hpos hbase)) (cip_getD hqtbl hpos)
    have hlen : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1.1.2.length) :=
      cip_length_bits (((pfst.comp pfst).comp pfst).comp psnd)
    exact hlen.build_bool_list hf
  exact (((((hn.prodMk hw).prodMk htbl).prodMk (ht.prodMk hr)).prodMk hj).prodMk hval).comp hraw

/-- Polynomial-time combinator for `setRowTriple`. -/
theorem cip_setRowTriple {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {n w : α → ℕ} {tbl : α → List Bool} {r j : α → ℕ} {v₀ v₁ v₂ : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit n) (hw : ComputableInPolyTime ea unaryUnit w)
    (htbl : ComputableInPolyTime ea (id : List Bool → List Bool) tbl)
    (hr : ComputableInPolyTime ea unaryUnit r) (hj : ComputableInPolyTime ea unaryUnit j)
    (hv₀ : ComputableInPolyTime ea (id : List Bool → List Bool) v₀)
    (hv₁ : ComputableInPolyTime ea (id : List Bool → List Bool) v₁)
    (hv₂ : ComputableInPolyTime ea (id : List Bool → List Bool) v₂) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ setRowTriple (n x) (w x) (tbl x) (r x) (j x) (v₀ x) (v₁ x) (v₂ x)) :=
  cip_setSlot hn hw
    (cip_setSlot hn hw (cip_setSlot hn hw htbl (cip_const_nat ea 0) hr hj hv₀)
      (cip_const_nat ea 1) hr hj hv₁)
    (cip_const_nat ea 2) hr hj hv₂

end Papers.arxiv_2608_27583
