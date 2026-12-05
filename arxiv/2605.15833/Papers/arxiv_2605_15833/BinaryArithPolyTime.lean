module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Lahtin, Viktor Zamaraev, "Exploration
   of $k$-edge-deficient temporal graphs in linear time", arXiv:2605.15833 (v1),
   https://arxiv.org/abs/2605.15833v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15833.SubroutinesPolyTime

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Binary Arithmetic and Exact Rational Ratio Check

This module formalizes fixed-width LSB-first binary natural-number arithmetic on `List Bool` in
deterministic polynomial time on `Turing.FinTM2`, together with the exact rational epoch-ratio
check `isGoodRatioBool` used in Section 3.1 of Ivan Lahtin and Viktor Zamaraev, *"Exploration of
$k$-edge-deficient temporal graphs in linear time"* (`arXiv:2605.15833v1`), proved under standard
Lean axioms.

## Main declarations

* `binDecode`, `binDecode_lt_two_pow`: decoding of LSB-first bit vectors to `ℕ`.
* `binSucc`, `binOfNat`, `binAdd`, `binShiftLeft`, `binMul`, `binPow`, `binLe`: polynomial-time
  `B`-bit binary arithmetic operations and comparison on `List Bool`.
* `isGoodRatioBool`, `computableInPolyTime_isGoodRatioBool_of`, `isGoodRatioBool_eq_true_iff`:
  polynomial-time exact integer check for `72 * k * r * (6 * k - 1)^r ≤ 11 * (6 * k)^r`.
* `isGoodRatioBool_of_ge_numEpochs`: completeness of `isGoodRatioBool k r` for `numEpochs k ≤ r`.
* `card_coveringTuples_ge_one_twelfth_of_goodRatio`: the `1/12` covering-tuple density bound
  from any `ρ` satisfying `isGoodRatioBool k ρ = true`.

## Source correspondence

* `main.tex`, Section 2.2 and
  Section 3.1 (`\label{lem:known-span-exploration}`, lines 552–594): exact polynomial-time ratio
  verification for the `1/12` covering-tuple density condition without floating-point logarithms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_15833

open SimpleGraph Computability Turing

private abbrev PBool := (id : List Bool → List Bool)
private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma finite_of_poly {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : ComputableInPolyTime ea eb f) : Finite αΓ := by
  rcases computableInPolyTime_iff.mp h with ⟨M⟩; let _ := M.tm.Γk₀Fin
  exact Finite.of_equiv _ M.inputAlphabet
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (c : β) : ComputableInPolyTime ea eb (fun _ ↦ c) :=
  computableInPolyTime_const ea eb c
private lemma padd {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x + fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_add_unary
private lemma psub {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x - fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_sub_unary
private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x * fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_mul_unary
private lemma psucc {α αΓ : Type} {ea : α → List αΓ} {fa : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x + 1) :=
  ha.comp computableInPolyTime_succ_unary
private lemma peq {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (fa x = fb x)) :=
  (ha.prodMk hb).comp computableInPolyTime_eq_unary
private lemma plt {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (fa x < fb x)) :=
  (ha.prodMk hb).comp computableInPolyTime_lt_unary
private lemma ple {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (fa x ≤ fb x)) :=
  (ha.prodMk hb).comp computableInPolyTime_le_unary
private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {fl : α → List Bool} {fi : α → ℕ}
    (hl : ComputableInPolyTime ea PBool fl) (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (fl x).getD (fi x) false) :=
  (hl.prodMk hi).comp computableInPolyTime_list_getD
private lemma pset {α αΓ : Type} {ea : α → List αΓ} {fl : α → List Bool} {fi : α → ℕ}
    {fb : α → Bool} (hl : ComputableInPolyTime ea PBool fl)
    (hi : ComputableInPolyTime ea unaryUnit fi) (hb : ComputableInPolyTime ea encodeBool fb) :
    ComputableInPolyTime ea PBool (fun x ↦ (fl x).set (fi x) (fb x)) :=
  ((hl.prodMk hi).prodMk hb).comp computableInPolyTime_list_set
private lemma prep {α αΓ : Type} {ea : α → List αΓ} {fn : α → ℕ} {fb : α → Bool}
    (hn : ComputableInPolyTime ea unaryUnit fn) (hb : ComputableInPolyTime ea encodeBool fb) :
    ComputableInPolyTime ea PBool (fun x ↦ List.replicate (fn x) (fb x)) :=
  (hn.prodMk hb).comp computableInPolyTime_list_replicate
private lemma pfirst {α αΓ : Type} {ea : α → List αΓ} {fM : α → ℕ} (fQ : α → ℕ → Bool)
    (hM : ComputableInPolyTime ea unaryUnit fM)
    (hQ : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool (fun p ↦ fQ p.1 p.2)) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ firstTrueLt (fM x) (fQ x)) :=
  computableInPolyTime_firstTrueLt_of hM hQ

private def sliceBool (off len : ℕ) (st : List Bool) : List Bool :=
  (List.range len).map (fun k ↦ st.getD (off + k) false)

@[simp] private lemma length_sliceBool (off len : ℕ) (st : List Bool) :
    (sliceBool off len st).length = len := by simp [sliceBool]

private lemma sliceBool_zero_eq_take {B : ℕ} {st : List Bool} (hB : B ≤ st.length) :
    sliceBool 0 B st = st.take B := by
  refine List.ext_getElem (by simp [hB]) fun k hk₁ _ ↦ ?_
  simp only [sliceBool, List.length_map, List.length_range] at hk₁
  simp only [sliceBool, List.getElem_map, List.getElem_range, zero_add, List.getElem_take]
  exact List.getD_eq_getElem st false (by omega)

private lemma poly_sliceBool {α αΓ : Type} {ea : α → List αΓ} {foff flen : α → ℕ}
    {fst : α → List Bool} (hoff : ComputableInPolyTime ea unaryUnit foff)
    (hlen : ComputableInPolyTime ea unaryUnit flen) (hst : ComputableInPolyTime ea PBool fst) :
    ComputableInPolyTime ea PBool (fun x ↦ sliceBool (foff x) (flen x) (fst x)) := by
  have : Finite αΓ := finite_of_poly hoff
  exact hlen.build_bool_list (pgetD (pfst.comp hst) (padd (pfst.comp hoff) psnd))

/-! ### 1. Binary Decoding `binDecode` -/

/-- Decode an LSB-first bit list into a natural number. -/
def binDecode (bits : List Bool) : ℕ :=
  bits.foldr (fun b acc ↦ 2 * acc + if b then 1 else 0) 0

theorem binDecode_def (bits : List Bool) :
    binDecode bits = bits.foldr (fun b acc ↦ 2 * acc + if b then 1 else 0) 0 := by rfl

@[simp] theorem binDecode_nil : binDecode [] = 0 := by rfl

@[simp] theorem binDecode_cons (b : Bool) (bs : List Bool) :
    binDecode (b :: bs) = 2 * binDecode bs + if b then 1 else 0 := by rfl

/-- Any `n`-bit binary vector decodes to a natural number strictly less than `2 ^ n`. -/
theorem binDecode_lt_two_pow (bits : List Bool) : binDecode bits < 2 ^ bits.length := by
  induction bits with
  | nil => simp
  | cons b bs ih =>
    simp only [binDecode_cons, List.length_cons, pow_succ']
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private lemma binDecode_append (a b : List Bool) :
    binDecode (a ++ b) = binDecode a + 2 ^ a.length * binDecode b := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, binDecode_cons, List.length_cons, ih, pow_succ']
    cases x <;> ring

private lemma binDecode_replicate_false (n : ℕ) : binDecode (List.replicate n false) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

private lemma binDecode_replicate_true (n : ℕ) :
    binDecode (List.replicate n true) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, pow_succ']; omega

private lemma binDecode_take_le (bits : List Bool) (m : ℕ) :
    binDecode (bits.take m) ≤ binDecode bits := by
  calc binDecode (bits.take m)
    _ ≤ binDecode (bits.take m) + 2 ^ (bits.take m).length * binDecode (bits.drop m) :=
        Nat.le_add_right _ _
    _ = binDecode (bits.take m ++ bits.drop m) := (binDecode_append _ _).symm
    _ = binDecode bits := by rw [List.take_append_drop]

private lemma binDecode_take_succ {bits : List Bool} {j : ℕ} (hj : j < bits.length) :
    binDecode (bits.take (j + 1)) =
      binDecode (bits.take j) + 2 ^ j * (if bits.getD j false then 1 else 0) := by
  rw [List.take_succ_eq_append_getElem hj, binDecode_append,
    List.length_take_of_le (Nat.le_of_lt hj), List.getD_eq_getElem bits false hj]
  simp

private lemma eq_of_length_eq_getD {a b : List Bool} {B : ℕ}
    (ha : a.length = B) (hb : b.length = B)
    (h : ∀ i < B, a.getD i false = b.getD i false) : a = b :=
  List.ext_getElem (by omega) fun i hi₁ hi₂ ↦ by
    have := h i (by omega)
    rwa [List.getD_eq_getElem a false hi₁, List.getD_eq_getElem b false hi₂] at this

/-! ### 2. Increment `binSucc` and Natural Encoding `binOfNat` -/

/-- Increment a `B`-bit LSB-first binary vector modulo `2 ^ B`. -/
def binSucc (B : ℕ) (a : List Bool) : List Bool :=
  let k := firstTrueLt B (fun i ↦ !(a.getD i false))
  (List.range B).map fun i ↦
    if decide (i < k) then false else if decide (i = k) then true else a.getD i false

theorem binSucc_def (B : ℕ) (a : List Bool) :
    binSucc B a =
      let k := firstTrueLt B (fun i ↦ !(a.getD i false))
      (List.range B).map fun i ↦
        if decide (i < k) then false
        else if decide (i = k) then true else a.getD i false := by rfl

/-- The output of `binSucc B a` always has length `B`. -/
@[simp] theorem length_binSucc (B : ℕ) (a : List Bool) : (binSucc B a).length = B := by
  simp [binSucc]

/-- Incrementing a `B`-bit vector adds `1` modulo `2 ^ B`. -/
theorem binDecode_binSucc {B : ℕ} {a : List Bool} (ha : a.length = B) :
    binDecode (binSucc B a) = (binDecode a + 1) % 2 ^ B := by
  classical
  let Q : ℕ → Bool := fun i ↦ !(a.getD i false)
  by_cases hex : ∃ j < B, Q j = true
  · obtain ⟨hk_lt, hk_true, hk_min⟩ := firstTrueLt_spec hex
    set k := firstTrueLt B Q
    have ha_k : a.getD k false = false := by
      change !(a.getD k false) = true at hk_true; simpa using hk_true
    have ha_lt : ∀ i < k, a.getD i false = true := fun i hi ↦ by
      have hm := hk_min i hi; dsimp only [Q] at hm; simpa using hm
    have hdrop_len : (a.drop (k + 1)).length = B - (k + 1) := by simp [ha]
    have ha_eq : a = List.replicate k true ++ (false :: a.drop (k + 1)) := by
      refine List.ext_getElem (by simp [ha, hdrop_len]; omega) fun i hi₁ hi₂ ↦ ?_
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simp [hik]), List.getElem_replicate]
        have hgi := ha_lt i hik
        rwa [List.getD_eq_getElem a false hi₁] at hgi
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate]
        by_cases heq : i = k
        · subst heq; simp only [Nat.sub_self, List.getElem_cons_zero]
          rwa [← List.getD_eq_getElem a false hi₁]
        · rw [List.getElem_cons]; split_ifs with hz
          · omega
          · rw [List.getElem_drop]; congr 1; omega
    have hs_eq : binSucc B a = List.replicate k false ++ (true :: a.drop (k + 1)) := by
      refine List.ext_getElem (by simp [hdrop_len]; omega) fun i hi₁ hi₂ ↦ ?_
      simp only [binSucc, List.getElem_map, List.getElem_range]
      change (if decide (i < k) then false else if decide (i = k) then true
        else a.getD i false) = _
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simp [hik]), List.getElem_replicate]
        simp [hik]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate]
        by_cases heq : i = k
        · subst heq; simp
        · have hiB : i < B := by simpa using hi₁
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd (of_decide_eq_true h) hik),
            ite_eq_right_iff.mpr (fun h ↦ absurd (of_decide_eq_true h) heq),
            List.getElem_cons]
          split_ifs with hz
          · omega
          · rw [List.getElem_drop, List.getD_eq_getElem a false (by omega)]
            congr 1; omega
    have hs_decode : binDecode (binSucc B a) = binDecode a + 1 := by
      conv_lhs => rw [hs_eq]
      conv_rhs => rw [ha_eq]
      rw [binDecode_append, binDecode_append, List.length_replicate, List.length_replicate,
        binDecode_replicate_false, binDecode_cons, binDecode_cons]
      have hrep := binDecode_replicate_true k
      simp only [↓reduceIte, Bool.false_eq_true, add_zero, zero_add]
      rw [Nat.mul_add, mul_one]
      omega
    rw [hs_decode, Nat.mod_eq_of_lt]
    simpa [← hs_decode, length_binSucc] using binDecode_lt_two_pow (binSucc B a)
  · have hfalse : ∀ j < B, Q j = false := fun j hj ↦
      Bool.eq_false_iff.mpr fun hQ ↦ hex ⟨j, hj, hQ⟩
    have hk_eq : firstTrueLt B Q = B := firstTrueLt_eq_of_forall_false hfalse
    have ha_eq : a = List.replicate B true := eq_of_length_eq_getD ha (by simp) fun i hi ↦ by
      have hi_t := hfalse i hi
      simp only [Q, Bool.not_eq_false'] at hi_t
      rw [hi_t, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_replicate]
    have hs_eq : binSucc B a = List.replicate B false := by
      refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
      simp only [binSucc, List.length_map, List.length_range] at hi₁
      simp only [binSucc, List.getElem_map, List.getElem_range, List.getElem_replicate]
      rw [show firstTrueLt B (fun i ↦ !a.getD i false) = B from hk_eq]
      simp [hi₁]
    rw [hs_eq, ha_eq, binDecode_replicate_false, binDecode_replicate_true, Nat.mod_self]

/-- Parameterized polynomial-time combinator for `binSucc`. -/
theorem computableInPolyTime_binSucc_of {α αΓ : Type} {ea : α → List αΓ}
    {fB : α → ℕ} {fa : α → List Bool}
    (hB : ComputableInPolyTime ea unaryUnit fB)
    (ha : ComputableInPolyTime ea (id : List Bool → List Bool) fa) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ binSucc (fB x) (fa x)) := by
  have : Finite αΓ := finite_of_poly hB
  have hk := pfirst (fun x i ↦ !((fa x).getD i false)) hB (pgetD (pfst.comp ha) psnd).not
  exact (hB.build_bool_list
    (ComputableInPolyTime.ite (plt psnd (pfst.comp hk)) (pconst _ encodeBool false)
      (ComputableInPolyTime.ite (peq psnd (pfst.comp hk)) (pconst _ encodeBool true)
        (pgetD (pfst.comp ha) psnd)))).of_eq fun _ ↦ rfl

private def binOfNatInit (p : ℕ × ℕ) : List Bool := List.replicate p.1 false
private def binOfNatStep (q : ((ℕ × ℕ) × ℕ) × List Bool) : List Bool := binSucc q.1.1.1 q.2

/-- Encode `x : ℕ` as a `B`-bit LSB-first binary vector via `x` applications of `binSucc`. -/
def binOfNat (B x : ℕ) : List Bool :=
  iterUnary binOfNatStep binOfNatInit (B, x) x

private lemma length_iterUnary_binOfNatStep (B x m : ℕ) :
    (iterUnary binOfNatStep binOfNatInit (B, x) m).length = B := by
  cases m with
  | zero => simp [iterUnary_zero, binOfNatInit]
  | succ m => simp [iterUnary_succ, binOfNatStep]

/-- The output of `binOfNat B x` always has length `B`. -/
@[simp] theorem length_binOfNat (B x : ℕ) : (binOfNat B x).length = B :=
  length_iterUnary_binOfNatStep B x x

private lemma binDecode_iterUnary_binOfNat (B x m : ℕ) :
    binDecode (iterUnary binOfNatStep binOfNatInit (B, x) m) = m % 2 ^ B := by
  induction m with
  | zero => simp [iterUnary_zero, binOfNatInit, binDecode_replicate_false]
  | succ m ih =>
    rw [iterUnary_succ, binOfNatStep,
      binDecode_binSucc (length_iterUnary_binOfNatStep B x m), ih, Nat.mod_add_mod]

/-- When `x < 2 ^ B`, `binOfNat B x` decodes back to `x`. -/
theorem binDecode_binOfNat {B x : ℕ} (hx : x < 2 ^ B) : binDecode (binOfNat B x) = x := by
  rw [binOfNat, binDecode_iterUnary_binOfNat, Nat.mod_eq_of_lt hx]

/-- Parameterized polynomial-time combinator for `binOfNat`. -/
theorem computableInPolyTime_binOfNat_of {α αΓ : Type} {ea : α → List αΓ}
    {fB fx : α → ℕ} (hB : ComputableInPolyTime ea unaryUnit fB)
    (hx : ComputableInPolyTime ea unaryUnit fx) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun p ↦ binOfNat (fB p) (fx p)) := by
  have : Finite αΓ := finite_of_poly hB
  let enc0 := encodeProdList unaryUnit unaryUnit
  have hinit : ComputableInPolyTime enc0 PBool binOfNatInit :=
    prep pfst (pconst enc0 encodeBool false)
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList enc0 unaryUnit) PBool) PBool
      binOfNatStep :=
    computableInPolyTime_binSucc_of ((pfst.comp pfst).comp pfst) psnd
  have hbase : ComputableInPolyTime enc0 PBool (fun p ↦ binOfNat p.1 p.2) :=
    psnd.iterate_unary hinit hstep Polynomial.X fun ⟨B, x⟩ j _ ↦ by
      rw [length_iterUnary_binOfNatStep]; simp
  exact (hB.prodMk hx).comp hbase

/-! ### 3. Ripple-Carry Addition `binAdd` -/

private def binAddInit (p : (ℕ × List Bool) × List Bool) : List Bool :=
  List.replicate (p.1.1 + 1) false

private def binAddStep (q : (((ℕ × List Bool) × List Bool) × ℕ) × List Bool) : List Bool :=
  let B := q.1.1.1.1; let a := q.1.1.1.2; let b := q.1.1.2; let j := q.1.2; let st := q.2
  let ai := a.getD j false; let bi := b.getD j false; let ci := st.getD B false
  let sum := ai == (bi == ci)
  let carry := (ai && bi) || (ci && (ai || bi))
  (st.set j sum).set B carry

/-- Add two `B`-bit LSB-first binary vectors using `B`-step ripple-carry addition. -/
def binAdd (B : ℕ) (a b : List Bool) : List Bool :=
  sliceBool 0 B (iterUnary binAddStep binAddInit ((B, a), b) B)

/-- The output of `binAdd B a b` always has length `B`. -/
@[simp] theorem length_binAdd (B : ℕ) (a b : List Bool) : (binAdd B a b).length = B :=
  length_sliceBool 0 B _

private lemma length_iterUnary_binAddStep (B : ℕ) (a b : List Bool) (m : ℕ) :
    (iterUnary binAddStep binAddInit ((B, a), b) m).length = B + 1 := by
  induction m with
  | zero => simp [iterUnary_zero, binAddInit]
  | succ m ih => simp [iterUnary_succ, binAddStep, ih]

private lemma fullAdder_eq (ai bi ci : Bool) :
    (if (ai == (bi == ci)) then 1 else 0) +
        2 * (if ((ai && bi) || (ci && (ai || bi))) then 1 else 0) =
      (if ai then 1 else 0) + (if bi then 1 else 0) + (if ci then 1 else 0) := by
  cases ai <;> cases bi <;> cases ci <;> rfl

/-- When `binDecode a + binDecode b < 2 ^ B`, `binAdd B a b` decodes to
`binDecode a + binDecode b`. -/
theorem binDecode_binAdd {B : ℕ} {a b : List Bool} (ha : a.length = B) (hb : b.length = B)
    (hlt : binDecode a + binDecode b < 2 ^ B) :
    binDecode (binAdd B a b) = binDecode a + binDecode b := by
  have hinv : ∀ j ≤ B,
      let st := iterUnary binAddStep binAddInit ((B, a), b) j
      binDecode (st.take j) + 2 ^ j * (if st.getD B false then 1 else 0) =
        binDecode (a.take j) + binDecode (b.take j) := by
    intro j hj; induction j with
    | zero => simp [iterUnary_zero, binAddInit]
    | succ j ih =>
      have hjB : j < B := hj
      have hlen_j : (iterUnary binAddStep binAddInit ((B, a), b) j).length = B + 1 :=
        length_iterUnary_binAddStep B a b j
      set st := iterUnary binAddStep binAddInit ((B, a), b) j
      set st' := iterUnary binAddStep binAddInit ((B, a), b) (j + 1)
      have hlen_st' : st'.length = B + 1 := length_iterUnary_binAddStep B a b (j + 1)
      let ai := a.getD j false; let bi := b.getD j false; let ci := st.getD B false
      let sum := ai == (bi == ci); let carry := (ai && bi) || (ci && (ai || bi))
      have hst'_def : st' = (st.set j sum).set B carry := by
        rw [show st' = binAddStep ((((B, a), b), j), st) from iterUnary_succ _ _ _ _]; rfl
      have htake_eq : st'.take j = st.take j := by
        refine List.ext_getElem (by simp [hlen_j, hlen_st']) fun i hi₁ _ ↦ ?_
        have hij : i < j := by simp [hlen_st'] at hi₁; omega
        rw [List.getElem_take, List.getElem_take]
        simp only [hst'_def, List.getElem_set_ne (by omega : B ≠ i),
          List.getElem_set_ne (by omega : j ≠ i)]
      have hget_j : st'.getD j false = sum := by
        rw [hst'_def, List.getD_eq_getElem _ _ (by simp [hlen_j]; omega),
          List.getElem_set_ne (by omega), List.getElem_set_self (by simp [hlen_j]; omega)]
      have hget_B : st'.getD B false = carry := by
        rw [hst'_def, List.getD_eq_getElem _ _ (by simp [hlen_j]),
          List.getElem_set_self (by simp [hlen_j])]
      have htake_succ : binDecode (st'.take (j + 1)) =
          binDecode (st.take j) + 2 ^ j * (if sum then 1 else 0) := by
        rw [binDecode_take_succ (by omega), htake_eq, hget_j]
      have ha_succ := binDecode_take_succ (bits := a) (j := j) (by omega)
      have hb_succ := binDecode_take_succ (bits := b) (j := j) (by omega)
      have hadd := fullAdder_eq ai bi ci
      have hih := ih (Nat.le_of_lt hjB)
      dsimp only at hih ⊢
      rw [htake_succ, hget_B, ha_succ, hb_succ]
      calc binDecode (st.take j) + 2 ^ j * (if sum then 1 else 0) +
            2 ^ (j + 1) * (if carry then 1 else 0)
        _ = binDecode (st.take j) +
            2 ^ j * ((if sum then 1 else 0) + 2 * (if carry then 1 else 0)) := by
            rw [pow_succ']; ring
        _ = binDecode (st.take j) + 2 ^ j * (if ci then 1 else 0) +
            2 ^ j * (if ai then 1 else 0) + 2 ^ j * (if bi then 1 else 0) := by
            rw [hadd]; ring
        _ = (binDecode (a.take j) + 2 ^ j * (if ai then 1 else 0)) +
            (binDecode (b.take j) + 2 ^ j * (if bi then 1 else 0)) := by
            rw [hih]; ring
  have hB := hinv B le_rfl
  dsimp only at hB
  set stB := iterUnary binAddStep binAddInit ((B, a), b) B
  have hlenB : stB.length = B + 1 := length_iterUnary_binAddStep B a b B
  have hslice : sliceBool 0 B stB = stB.take B := sliceBool_zero_eq_take (by omega)
  have ha_take : a.take B = a := List.take_of_length_le (le_of_eq ha)
  have hb_take : b.take B = b := List.take_of_length_le (le_of_eq hb)
  rw [ha_take, hb_take] at hB
  have hcarry0 : stB.getD B false = false := by
    by_contra htrue
    have h1 : stB.getD B false = true := Bool.eq_true_of_not_eq_false htrue
    rw [h1] at hB; simp only [↓reduceIte, mul_one] at hB
    have h2 : 2 ^ B ≤ binDecode a + binDecode b := by omega
    exact Nat.not_lt_of_ge h2 hlt
  rw [binAdd, hslice]; rw [hcarry0] at hB; simpa using hB

/-- Parameterized polynomial-time combinator for `binAdd`. -/
theorem computableInPolyTime_binAdd_of {α αΓ : Type} {ea : α → List αΓ}
    {fB : α → ℕ} {fa fb : α → List Bool}
    (hB : ComputableInPolyTime ea unaryUnit fB)
    (ha : ComputableInPolyTime ea (id : List Bool → List Bool) fa)
    (hb : ComputableInPolyTime ea (id : List Bool → List Bool) fb) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ binAdd (fB x) (fa x) (fb x)) := by
  have : Finite αΓ := finite_of_poly hB
  let enc0 := encodeProdList (encodeProdList unaryUnit PBool) PBool
  have hB0 : ComputableInPolyTime enc0 unaryUnit (fun p ↦ p.1.1) := pfst.comp pfst
  have hinit : ComputableInPolyTime enc0 PBool binAddInit :=
    prep (psucc hB0) (pconst enc0 encodeBool false)
  let encS := encodeProdList (encodeProdList enc0 unaryUnit) PBool
  have hpS : ComputableInPolyTime encS enc0 (fun q ↦ q.1.1) := pfst.comp pfst
  have hBS := hpS.comp hB0
  have haS : ComputableInPolyTime encS PBool (fun q ↦ q.1.1.1.2) := hpS.comp (pfst.comp psnd)
  have hbS : ComputableInPolyTime encS PBool (fun q ↦ q.1.1.2) := hpS.comp psnd
  have hjS : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hai := pgetD haS hjS
  have hbi := pgetD hbS hjS
  have hci := pgetD psnd hBS
  have hsum := hai.beq_bool (hbi.beq_bool hci)
  have hcarry := (hai.and hbi).or (hci.and (hai.or hbi))
  have hstep : ComputableInPolyTime encS PBool binAddStep :=
    (pset (pset psnd hjS hsum) hBS hcarry).of_eq fun _ ↦ rfl
  have hiter : ComputableInPolyTime enc0 PBool
      (fun p ↦ iterUnary binAddStep binAddInit p p.1.1) :=
    hB0.iterate_unary hinit hstep (Polynomial.X + Polynomial.C 1) fun ⟨⟨B, a⟩, b⟩ j _ ↦ by
      rw [length_iterUnary_binAddStep]
      simp only [enc0, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        length_encodeProdList, length_unaryUnit]; omega
  have hbase : ComputableInPolyTime enc0 PBool (fun p ↦ binAdd p.1.1 p.1.2 p.2) :=
    (poly_sliceBool (pconst enc0 unaryUnit 0) hB0 hiter).of_eq fun _ ↦ rfl
  exact ((hB.prodMk ha).prodMk hb).comp hbase

/-! ### 4. Bitwise Left Shift `binShiftLeft`, Multiplication `binMul`, and Power `binPow` -/

/-- Left-shift a `B`-bit LSB-first binary vector by `j` bit positions (zero-filling low bits). -/
def binShiftLeft (B j : ℕ) (a : List Bool) : List Bool :=
  (List.range B).map fun i ↦ if decide (j ≤ i) then a.getD (i - j) false else false

theorem binShiftLeft_def (B j : ℕ) (a : List Bool) :
    binShiftLeft B j a =
      (List.range B).map fun i ↦ if decide (j ≤ i) then a.getD (i - j) false else false := by rfl

/-- The output of `binShiftLeft B j a` always has length `B`. -/
@[simp] theorem length_binShiftLeft (B j : ℕ) (a : List Bool) :
    (binShiftLeft B j a).length = B := by simp [binShiftLeft]

/-- Left-shifting a `B`-bit vector by `j` multiplies its value by `2 ^ j` modulo `2 ^ B`. -/
theorem binDecode_binShiftLeft {B : ℕ} (j : ℕ) {a : List Bool} (ha : a.length = B) :
    binDecode (binShiftLeft B j a) = (binDecode a * 2 ^ j) % 2 ^ B := by
  by_cases hjB : B ≤ j
  · have hzero : binShiftLeft B j a = List.replicate B false := by
      refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
      simp only [binShiftLeft, List.length_map, List.length_range] at hi₁
      simp [binShiftLeft, show ¬ j ≤ i by omega]
    rw [hzero, binDecode_replicate_false, show j = (j - B) + B by omega, pow_add, ← mul_assoc,
      Nat.mul_mod_left]
  · have hjlt : j < B := Nat.lt_of_not_ge hjB
    have hsplit : binShiftLeft B j a = List.replicate j false ++ a.take (B - j) := by
      refine List.ext_getElem (by simp [ha]; omega) fun i hi₁ hi₂ ↦ ?_
      simp only [binShiftLeft, List.length_map, List.length_range] at hi₁
      simp only [binShiftLeft, List.getElem_map, List.getElem_range]
      by_cases hij : i < j
      · rw [List.getElem_append_left (by simp [hij]), List.getElem_replicate]
        simp [show ¬ j ≤ i by omega]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate, List.getElem_take]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : j ≤ i) (by simpa using h)),
          List.getD_eq_getElem a false (by omega)]
    have ha_split : binDecode a =
        binDecode (a.take (B - j)) + 2 ^ (B - j) * binDecode (a.drop (B - j)) := by
      conv_lhs => rw [← List.take_append_drop (B - j) a]
      rw [binDecode_append, List.length_take_of_le (by omega)]
    have hlt_pow : binDecode (a.take (B - j)) * 2 ^ j < 2 ^ B := by
      have h1 : binDecode (a.take (B - j)) < 2 ^ (B - j) := by
        simpa [ha, show B - j ≤ B by omega] using binDecode_lt_two_pow (a.take (B - j))
      calc binDecode (a.take (B - j)) * 2 ^ j
        _ < 2 ^ (B - j) * 2 ^ j := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
        _ = 2 ^ B := by rw [← pow_add, show B - j + j = B by omega]
    rw [hsplit, binDecode_append, List.length_replicate, binDecode_replicate_false, zero_add,
      ha_split, add_mul, mul_right_comm (2 ^ (B - j)) _ (2 ^ j), ← pow_add,
      show B - j + j = B by omega, mul_comm (2 ^ B), Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hlt_pow, mul_comm]

/-- Parameterized polynomial-time combinator for `binShiftLeft`. -/
theorem computableInPolyTime_binShiftLeft_of {α αΓ : Type} {ea : α → List αΓ}
    {fB fj : α → ℕ} {fa : α → List Bool}
    (hB : ComputableInPolyTime ea unaryUnit fB) (hj : ComputableInPolyTime ea unaryUnit fj)
    (ha : ComputableInPolyTime ea (id : List Bool → List Bool) fa) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ binShiftLeft (fB x) (fj x) (fa x)) := by
  have : Finite αΓ := finite_of_poly hB
  exact (hB.build_bool_list
    (ComputableInPolyTime.ite (ple (pfst.comp hj) psnd)
      (pgetD (pfst.comp ha) (psub psnd (pfst.comp hj)))
      (pconst _ encodeBool false))).of_eq fun _ ↦ rfl

private def binMulInit (p : (ℕ × List Bool) × List Bool) : List Bool :=
  List.replicate p.1.1 false

private def binMulStep (q : (((ℕ × List Bool) × List Bool) × ℕ) × List Bool) : List Bool :=
  let B := q.1.1.1.1; let a := q.1.1.1.2; let b := q.1.1.2; let j := q.1.2; let acc := q.2
  if b.getD j false then binAdd B acc (binShiftLeft B j a) else acc

/-- Multiply two `B`-bit LSB-first binary vectors via `B`-step shift-and-add. -/
def binMul (B : ℕ) (a b : List Bool) : List Bool :=
  iterUnary binMulStep binMulInit ((B, a), b) B

private lemma length_iterUnary_binMulStep (B : ℕ) (a b : List Bool) (m : ℕ) :
    (iterUnary binMulStep binMulInit ((B, a), b) m).length = B := by
  induction m with
  | zero => simp [iterUnary_zero, binMulInit]
  | succ m ih =>
    rw [iterUnary_succ]; dsimp only [binMulStep]; split_ifs <;> simp [ih]

/-- The output of `binMul B a b` always has length `B`. -/
@[simp] theorem length_binMul (B : ℕ) (a b : List Bool) : (binMul B a b).length = B :=
  length_iterUnary_binMulStep B a b B

/-- When `binDecode a * binDecode b < 2 ^ B`, `binMul B a b` decodes to
`binDecode a * binDecode b`. -/
theorem binDecode_binMul {B : ℕ} {a b : List Bool} (ha : a.length = B) (hb : b.length = B)
    (hlt : binDecode a * binDecode b < 2 ^ B) :
    binDecode (binMul B a b) = binDecode a * binDecode b := by
  have hinv : ∀ j ≤ B,
      binDecode (iterUnary binMulStep binMulInit ((B, a), b) j) =
        binDecode a * binDecode (b.take j) := by
    intro j hj; induction j with
    | zero => simp [iterUnary_zero, binMulInit, binDecode_replicate_false]
    | succ j ih =>
      have hjB : j < B := hj
      rw [iterUnary_succ]; dsimp only [binMulStep]
      have hih := ih (Nat.le_of_lt hjB)
      have hb_succ := binDecode_take_succ (bits := b) (j := j) (by omega)
      have hlen_acc := length_iterUnary_binMulStep B a b j
      by_cases hbit : b.getD j false = true
      · have hle_b : binDecode (b.take (j + 1)) ≤ binDecode b := binDecode_take_le b (j + 1)
        have hprod_lt : binDecode a * binDecode (b.take (j + 1)) < 2 ^ B :=
          lt_of_le_of_lt (Nat.mul_le_mul_left _ hle_b) hlt
        have hpow_le : 2 ^ j ≤ binDecode (b.take (j + 1)) := by
          rw [hb_succ, hbit]; simp only [↓reduceIte, mul_one]; omega
        have hsh_lt : binDecode a * 2 ^ j < 2 ^ B :=
          lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow_le) hprod_lt
        have hsh_dec : binDecode (binShiftLeft B j a) = binDecode a * 2 ^ j := by
          rw [binDecode_binShiftLeft j ha, Nat.mod_eq_of_lt hsh_lt]
        have hsum_lt : binDecode (iterUnary binMulStep binMulInit ((B, a), b) j) +
            binDecode (binShiftLeft B j a) < 2 ^ B := by
          rw [hih, hsh_dec]
          rw [hb_succ, hbit] at hprod_lt
          simp only [↓reduceIte, mul_one, mul_add] at hprod_lt
          exact hprod_lt
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbit h),
          binDecode_binAdd hlen_acc (length_binShiftLeft B j a) hsum_lt,
          hih, hsh_dec, hb_succ, hbit]
        simp only [↓reduceIte, mul_one]; ring
      · have hbf : b.getD j false = false := Bool.eq_false_iff.mpr hbit
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hbit), hih, hb_succ, hbf]; simp
  have hb_take : b.take B = b := List.take_of_length_le (le_of_eq hb)
  simpa [binMul, hb_take] using hinv B le_rfl

/-- Parameterized polynomial-time combinator for `binMul`. -/
theorem computableInPolyTime_binMul_of {α αΓ : Type} {ea : α → List αΓ}
    {fB : α → ℕ} {fa fb : α → List Bool}
    (hB : ComputableInPolyTime ea unaryUnit fB)
    (ha : ComputableInPolyTime ea (id : List Bool → List Bool) fa)
    (hb : ComputableInPolyTime ea (id : List Bool → List Bool) fb) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ binMul (fB x) (fa x) (fb x)) := by
  have : Finite αΓ := finite_of_poly hB
  let enc0 := encodeProdList (encodeProdList unaryUnit PBool) PBool
  have hB0 : ComputableInPolyTime enc0 unaryUnit (fun p ↦ p.1.1) := pfst.comp pfst
  have hinit : ComputableInPolyTime enc0 PBool binMulInit :=
    prep hB0 (pconst enc0 encodeBool false)
  let encS := encodeProdList (encodeProdList enc0 unaryUnit) PBool
  have hpS : ComputableInPolyTime encS enc0 (fun q ↦ q.1.1) := pfst.comp pfst
  have hBS := hpS.comp hB0
  have haS : ComputableInPolyTime encS PBool (fun q ↦ q.1.1.1.2) := hpS.comp (pfst.comp psnd)
  have hbS : ComputableInPolyTime encS PBool (fun q ↦ q.1.1.2) := hpS.comp psnd
  have hjS : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hstep : ComputableInPolyTime encS PBool binMulStep :=
    (ComputableInPolyTime.ite (pgetD hbS hjS)
      (computableInPolyTime_binAdd_of hBS psnd (computableInPolyTime_binShiftLeft_of hBS hjS haS))
      psnd).of_eq fun _ ↦ rfl
  have hbase : ComputableInPolyTime enc0 PBool (fun p ↦ binMul p.1.1 p.1.2 p.2) :=
    hB0.iterate_unary hinit hstep Polynomial.X fun ⟨⟨B, a⟩, b⟩ j _ ↦ by
      rw [length_iterUnary_binMulStep]; simp [enc0]
  exact ((hB.prodMk ha).prodMk hb).comp hbase

private def binPowInit (p : (ℕ × List Bool) × ℕ) : List Bool := binOfNat p.1.1 1
private def binPowStep (q : (((ℕ × List Bool) × ℕ) × ℕ) × List Bool) : List Bool :=
  binMul q.1.1.1.1 q.2 q.1.1.1.2

/-- Raise a `B`-bit LSB-first binary vector `a` to exponent `r` via `r` multiplications. -/
def binPow (B : ℕ) (a : List Bool) (r : ℕ) : List Bool :=
  iterUnary binPowStep binPowInit ((B, a), r) r

private lemma length_iterUnary_binPowStep (B : ℕ) (a : List Bool) (r m : ℕ) :
    (iterUnary binPowStep binPowInit ((B, a), r) m).length = B := by
  cases m with
  | zero => simp [iterUnary_zero, binPowInit]
  | succ m => simp [iterUnary_succ, binPowStep]

/-- The output of `binPow B a r` always has length `B`. -/
@[simp] theorem length_binPow (B : ℕ) (a : List Bool) (r : ℕ) : (binPow B a r).length = B :=
  length_iterUnary_binPowStep B a r r

/-- When `0 < B` and `(binDecode a) ^ r < 2 ^ B`, `binPow B a r` decodes to
`(binDecode a) ^ r`. -/
theorem binDecode_binPow {B : ℕ} {a : List Bool} {r : ℕ} (hB : 0 < B) (ha : a.length = B)
    (hlt : (binDecode a) ^ r < 2 ^ B) :
    binDecode (binPow B a r) = (binDecode a) ^ r := by
  have h1lt : 1 < 2 ^ B := by
    have : 2 ≤ 2 ^ B := Nat.le_self_pow (Nat.ne_of_gt hB) 2
    omega
  have hinv : ∀ j, (binDecode a) ^ j < 2 ^ B →
      binDecode (iterUnary binPowStep binPowInit ((B, a), r) j) = (binDecode a) ^ j := by
    intro j hj; induction j with
    | zero => simpa [iterUnary_zero, binPowInit] using binDecode_binOfNat h1lt
    | succ j ih =>
      have hj_lt : (binDecode a) ^ j < 2 ^ B := by
        by_cases ha0 : binDecode a = 0
        · cases j with
          | zero => simpa using h1lt
          | succ j => rw [ha0, zero_pow (Nat.succ_ne_zero j)]; positivity
        · exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ha0))
            (by simpa [pow_succ] using hj)
      rw [iterUnary_succ, binPowStep]
      have hih := ih hj_lt
      have hmul_lt : binDecode (iterUnary binPowStep binPowInit ((B, a), r) j) * binDecode a <
          2 ^ B := by
        rwa [hih, ← pow_succ]
      rw [binDecode_binMul (length_iterUnary_binPowStep B a r j) ha hmul_lt, hih, pow_succ]
  exact hinv r hlt

/-- Parameterized polynomial-time combinator for `binPow`. -/
theorem computableInPolyTime_binPow_of {α αΓ : Type} {ea : α → List αΓ}
    {fB : α → ℕ} {fa : α → List Bool} {fr : α → ℕ}
    (hB : ComputableInPolyTime ea unaryUnit fB)
    (ha : ComputableInPolyTime ea (id : List Bool → List Bool) fa)
    (hr : ComputableInPolyTime ea unaryUnit fr) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ binPow (fB x) (fa x) (fr x)) := by
  have : Finite αΓ := finite_of_poly hB
  let enc0 := encodeProdList (encodeProdList unaryUnit PBool) unaryUnit
  have hB0 : ComputableInPolyTime enc0 unaryUnit (fun p ↦ p.1.1) := pfst.comp pfst
  have hinit : ComputableInPolyTime enc0 PBool binPowInit :=
    computableInPolyTime_binOfNat_of hB0 (pconst enc0 unaryUnit 1)
  let encS := encodeProdList (encodeProdList enc0 unaryUnit) PBool
  have hpS : ComputableInPolyTime encS enc0 (fun q ↦ q.1.1) := pfst.comp pfst
  have hstep : ComputableInPolyTime encS PBool binPowStep :=
    computableInPolyTime_binMul_of (hpS.comp hB0) psnd (hpS.comp (pfst.comp psnd))
  have hbase : ComputableInPolyTime enc0 PBool (fun p ↦ binPow p.1.1 p.1.2 p.2) :=
    psnd.iterate_unary hinit hstep Polynomial.X fun ⟨⟨B, a⟩, r⟩ j _ ↦ by
      rw [length_iterUnary_binPowStep]; simp
  exact ((hB.prodMk ha).prodMk hr).comp hbase

/-! ### 5. Binary Comparison `binLe` -/

/-- Compare two `B`-bit LSB-first binary vectors (`binDecode a ≤ binDecode b`). -/
def binLe (B : ℕ) (a b : List Bool) : Bool :=
  let j₀ := firstTrueLt B (fun j ↦ a.getD (B - 1 - j) false != b.getD (B - 1 - j) false)
  decide (j₀ = B) || b.getD (B - 1 - j₀) false

theorem binLe_def (B : ℕ) (a b : List Bool) :
    binLe B a b =
      let j₀ := firstTrueLt B (fun j ↦ a.getD (B - 1 - j) false != b.getD (B - 1 - j) false)
      decide (j₀ = B) || b.getD (B - 1 - j₀) false := by rfl

private lemma binDecode_lt_of_hi_eq {p B : ℕ} {a b : List Bool}
    (ha : a.length = B) (hb : b.length = B) (hp : p < B)
    (hhi : ∀ i, p < i → i < B → a.getD i false = b.getD i false)
    (hap : a.getD p false = false) (hbp : b.getD p false = true) :
    binDecode a < binDecode b := by
  have hdrop : a.drop (p + 1) = b.drop (p + 1) := by
    refine List.ext_getElem (by simp [ha, hb]) fun k hk₁ _ ↦ ?_
    simp only [List.length_drop, ha] at hk₁
    rw [List.getElem_drop, List.getElem_drop,
      ← List.getD_eq_getElem a false (by omega), ← List.getD_eq_getElem b false (by omega)]
    exact hhi (p + 1 + k) (by omega) (by omega)
  have ha_eq : a = a.take p ++ (false :: a.drop (p + 1)) := by
    conv_lhs => rw [← List.take_append_drop p a]
    congr 1
    rw [List.drop_eq_getElem_cons (i := p) (l := a) (by omega),
      ← List.getD_eq_getElem a false (by omega), hap]
  have hb_eq : b = b.take p ++ (true :: b.drop (p + 1)) := by
    conv_lhs => rw [← List.take_append_drop p b]
    congr 1
    rw [List.drop_eq_getElem_cons (i := p) (l := b) (by omega),
      ← List.getD_eq_getElem b false (by omega), hbp]
  have htake_a : (a.take p).length = p := List.length_take_of_le (by omega)
  have htake_b : (b.take p).length = p := List.length_take_of_le (by omega)
  have hlt_a : binDecode (a.take p) < 2 ^ p := by
    simpa [htake_a] using binDecode_lt_two_pow (a.take p)
  calc binDecode a
    _ = binDecode (a.take p) + 2 ^ p * (2 * binDecode (a.drop (p + 1))) := by
        conv_lhs => rw [ha_eq]; rw [binDecode_append, htake_a, binDecode_cons]; simp
    _ < 2 ^ p + 2 ^ p * (2 * binDecode (a.drop (p + 1))) := Nat.add_lt_add_right hlt_a _
    _ ≤ binDecode (b.take p) + 2 ^ p * (2 * binDecode (b.drop (p + 1)) + 1) := by
        rw [hdrop]; nlinarith [Nat.zero_le (binDecode (b.take p))]
    _ = binDecode b := by
        conv_rhs => rw [hb_eq]; rw [binDecode_append, htake_b, binDecode_cons]; simp

/-- For `B`-bit vectors `a` and `b`, `binLe B a b = true` iff `binDecode a ≤ binDecode b`. -/
theorem binLe_eq_true_iff {B : ℕ} {a b : List Bool} (ha : a.length = B) (hb : b.length = B) :
    binLe B a b = true ↔ binDecode a ≤ binDecode b := by
  let Q : ℕ → Bool := fun j ↦ a.getD (B - 1 - j) false != b.getD (B - 1 - j) false
  by_cases hex : ∃ j < B, Q j = true
  · obtain ⟨hj₀_lt, hj₀_true, hj₀_min⟩ := firstTrueLt_spec hex
    set j₀ := firstTrueLt B Q
    set p := B - 1 - j₀
    have hp_lt : p < B := by omega
    have hhi : ∀ i, p < i → i < B → a.getD i false = b.getD i false := fun i hi₁ hi₂ ↦ by
      have hm := hj₀_min (B - 1 - i) (by omega)
      simp only [Q, bne_eq_false_iff_eq, show B - 1 - (B - 1 - i) = i by omega] at hm
      exact hm
    have hne : a.getD p false ≠ b.getD p false := by
      change (a.getD p false != b.getD p false) = true at hj₀_true
      simpa [bne_iff_ne] using hj₀_true
    have hle_eq : binLe B a b = b.getD p false := by
      rw [binLe_def]
      change (decide (j₀ = B) || b.getD p false) = b.getD p false
      simp [show j₀ ≠ B by omega]
    rw [hle_eq]
    cases hbp : b.getD p false
    · have hap : a.getD p false = true := by
        cases h : a.getD p false <;> [exact absurd (h.trans hbp.symm) hne; rfl]
      have hgt : binDecode b < binDecode a :=
        binDecode_lt_of_hi_eq hb ha hp_lt (fun i h1 h2 ↦ (hhi i h1 h2).symm) hbp hap
      simp [Nat.not_le_of_gt hgt]
    · have hap : a.getD p false = false := by
        cases h : a.getD p false <;> [rfl; exact absurd (h.trans hbp.symm) hne]
      have hlt : binDecode a < binDecode b := binDecode_lt_of_hi_eq ha hb hp_lt hhi hap hbp
      simp [Nat.le_of_lt hlt]
  · have hfalse : ∀ j < B, Q j = false := fun j hj ↦
      Bool.eq_false_iff.mpr fun hQ ↦ hex ⟨j, hj, hQ⟩
    have hj₀_eq : firstTrueLt B Q = B := firstTrueLt_eq_of_forall_false hfalse
    have hab : a = b := eq_of_length_eq_getD ha hb fun i hi ↦ by
      have hm := hfalse (B - 1 - i) (by omega)
      simp only [Q, bne_eq_false_iff_eq, show B - 1 - (B - 1 - i) = i by omega] at hm
      exact hm
    rw [binLe_def]
    have hj₀' : firstTrueLt B (fun j ↦ a.getD (B - 1 - j) false != b.getD (B - 1 - j) false) =
        B := hj₀_eq
    dsimp only; rw [hj₀']; simp [hab]

/-- Parameterized polynomial-time combinator for `binLe`. -/
theorem computableInPolyTime_binLe_of {α αΓ : Type} {ea : α → List αΓ}
    {fB : α → ℕ} {fa fb : α → List Bool}
    (hB : ComputableInPolyTime ea unaryUnit fB)
    (ha : ComputableInPolyTime ea (id : List Bool → List Bool) fa)
    (hb : ComputableInPolyTime ea (id : List Bool → List Bool) fb) :
    ComputableInPolyTime ea encodeBool (fun x ↦ binLe (fB x) (fa x) (fb x)) := by
  have : Finite αΓ := finite_of_poly hB
  have hj₀ := pfirst (fun x j ↦
      (fa x).getD (fB x - 1 - j) false != (fb x).getD (fB x - 1 - j) false) hB <|
    ((pgetD (pfst.comp ha) (psub (psub (pfst.comp hB) (pconst _ unaryUnit 1)) psnd)).beq_bool
      (pgetD (pfst.comp hb) (psub (psub (pfst.comp hB) (pconst _ unaryUnit 1)) psnd))).not.of_eq
      fun p ↦ by simp [bne]
  exact ((peq hj₀ hB).or (pgetD hb (psub (psub hB (pconst ea unaryUnit 1)) hj₀))).of_eq
    fun _ ↦ rfl

/-! ### 6. Exact Rational Threshold Check `isGoodRatioBool` -/

/-- Exact polynomial-time check whether `72 * k * r * (6 * k - 1)^r ≤ 11 * (6 * k)^r` holds
for positive integers `k, r` (returning `false` if `k = 0 ∨ r = 0`). -/
def isGoodRatioBool (k r : ℕ) : Bool :=
  if decide (k = 0) || decide (r = 0) then false
  else
    let M := max k r
    let B := (M + 3) * (M + 3) + 10
    let lhs := binMul B
      (binMul B (binMul B (binOfNat B 72) (binOfNat B k)) (binOfNat B r))
      (binPow B (binOfNat B (6 * k - 1)) r)
    let rhs := binMul B (binOfNat B 11) (binPow B (binOfNat B (6 * k)) r)
    binLe B lhs rhs

theorem isGoodRatioBool_def (k r : ℕ) :
    isGoodRatioBool k r =
      if decide (k = 0) || decide (r = 0) then false
      else
        let M := max k r
        let B := (M + 3) * (M + 3) + 10
        let lhs := binMul B
          (binMul B (binMul B (binOfNat B 72) (binOfNat B k)) (binOfNat B r))
          (binPow B (binOfNat B (6 * k - 1)) r)
        let rhs := binMul B (binOfNat B 11) (binPow B (binOfNat B (6 * k)) r)
        binLe B lhs rhs := by rfl

/-- Parameterized polynomial-time combinator for `isGoodRatioBool`. -/
theorem computableInPolyTime_isGoodRatioBool_of {α αΓ : Type} {ea : α → List αΓ}
    {fk fr : α → ℕ} (hk : ComputableInPolyTime ea unaryUnit fk)
    (hr : ComputableInPolyTime ea unaryUnit fr) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isGoodRatioBool (fk x) (fr x)) := by
  have : Finite αΓ := finite_of_poly hk
  have hzero := pconst ea unaryUnit 0
  have hbad := (peq hk hzero).or (peq hr hzero)
  have hM : ComputableInPolyTime ea unaryUnit (fun x ↦ max (fk x) (fr x)) :=
    (ComputableInPolyTime.ite (ple hk hr) hr hk).of_eq fun x ↦ by
      by_cases h : fk x ≤ fr x
      · simp [h]
      · simp [h, Nat.le_of_not_ge h]
  have hM3 := padd hM (pconst ea unaryUnit 3)
  have hB := padd (pmul hM3 hM3) (pconst ea unaryUnit 10)
  have h72 := computableInPolyTime_binOfNat_of hB (pconst ea unaryUnit 72)
  have hkB := computableInPolyTime_binOfNat_of hB hk
  have hrB := computableInPolyTime_binOfNat_of hB hr
  have h6k := pmul (pconst ea unaryUnit 6) hk
  have h6km1 := psub h6k (pconst ea unaryUnit 1)
  have hlhs := computableInPolyTime_binMul_of hB
    (computableInPolyTime_binMul_of hB (computableInPolyTime_binMul_of hB h72 hkB) hrB)
    (computableInPolyTime_binPow_of hB (computableInPolyTime_binOfNat_of hB h6km1) hr)
  have hrhs := computableInPolyTime_binMul_of hB
    (computableInPolyTime_binOfNat_of hB (pconst ea unaryUnit 11))
    (computableInPolyTime_binPow_of hB (computableInPolyTime_binOfNat_of hB h6k) hr)
  exact (ComputableInPolyTime.ite hbad (pconst ea encodeBool false)
    (computableInPolyTime_binLe_of hB hlhs hrhs)).of_eq fun _ ↦ rfl

private lemma six_mul_lt_two_pow_add_three (M : ℕ) : 6 * M < 2 ^ (M + 3) := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    have h8 : 8 ≤ 2 ^ (M + 3) := by
      calc (8 : ℕ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (M + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [show M + 1 + 3 = (M + 3) + 1 by omega, pow_succ']
    omega

/-- For positive `k` and `r`, `isGoodRatioBool k r = true` holds if and only if
`72 * k * r * (6 * k - 1) ^ r ≤ 11 * (6 * k) ^ r`. -/
theorem isGoodRatioBool_eq_true_iff {k r : ℕ} (hk : 0 < k) (hr : 0 < r) :
    isGoodRatioBool k r = true ↔ 72 * k * r * (6 * k - 1) ^ r ≤ 11 * (6 * k) ^ r := by
  let M := max k r
  let B := (M + 3) * (M + 3) + 10
  have hB_pos : 0 < B := by positivity
  have hkM : k ≤ M := le_max_left k r
  have hrM : r ≤ M := le_max_right k r
  have h6M : 6 * M < 2 ^ (M + 3) := six_mul_lt_two_pow_add_three M
  have hk_lt : k < 2 ^ (M + 3) := by omega
  have hr_lt : r < 2 ^ (M + 3) := by omega
  have h6k_lt : 6 * k < 2 ^ (M + 3) := by omega
  have h72_lt : 72 < 2 ^ 7 := by norm_num
  have h11_lt : 11 < 2 ^ 4 := by norm_num
  have hpow6k_lt : (6 * k) ^ r < 2 ^ ((M + 3) * M) := by
    calc (6 * k) ^ r < (2 ^ (M + 3)) ^ r := Nat.pow_lt_pow_left h6k_lt (Nat.ne_of_gt hr)
      _ ≤ (2 ^ (M + 3)) ^ M := Nat.pow_le_pow_right (by norm_num) hrM
      _ = 2 ^ ((M + 3) * M) := (pow_mul 2 (M + 3) M).symm
  have hpow6km1_lt : (6 * k - 1) ^ r < 2 ^ ((M + 3) * M) :=
    lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.sub_le _ 1) r) hpow6k_lt
  have hB_exp1 : 7 + (M + 3) + (M + 3) + (M + 3) * M ≤ B := by
    dsimp only [B]; nlinarith
  have hB_exp2 : 4 + (M + 3) * M ≤ B := by
    dsimp only [B]; nlinarith
  have hLHS_lt : 72 * k * r * (6 * k - 1) ^ r < 2 ^ B := by
    calc 72 * k * r * (6 * k - 1) ^ r
      _ < 2 ^ 7 * 2 ^ (M + 3) * 2 ^ (M + 3) * 2 ^ ((M + 3) * M) := by gcongr
      _ = 2 ^ (7 + (M + 3) + (M + 3) + (M + 3) * M) := by
          simp only [← pow_add]
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB_exp1
  have hRHS_lt : 11 * (6 * k) ^ r < 2 ^ B := by
    calc 11 * (6 * k) ^ r
      _ < 2 ^ 4 * 2 ^ ((M + 3) * M) := by gcongr
      _ = 2 ^ (4 + (M + 3) * M) := (pow_add 2 4 ((M + 3) * M)).symm
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB_exp2
  have hpow_m1_pos : 0 < (6 * k - 1) ^ r := Nat.pow_pos (by omega)
  have hpow_6k_pos : 0 < (6 * k) ^ r := Nat.pow_pos (by positivity)
  have h72kr_ltB : 72 * k * r < 2 ^ B :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hpow_m1_pos) hLHS_lt
  have hpowm1_ltB : (6 * k - 1) ^ r < 2 ^ B :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) hLHS_lt
  have hpow6k_ltB : (6 * k) ^ r < 2 ^ B :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by norm_num)) hRHS_lt
  have d72 : binDecode (binOfNat B 72) = 72 := binDecode_binOfNat (by nlinarith)
  have dk : binDecode (binOfNat B k) = k := binDecode_binOfNat (by nlinarith)
  have dr : binDecode (binOfNat B r) = r := binDecode_binOfNat (by nlinarith)
  have d72k : binDecode (binMul B (binOfNat B 72) (binOfNat B k)) = 72 * k := by
    rw [binDecode_binMul (length_binOfNat B 72) (length_binOfNat B k)
      (by rw [d72, dk]; nlinarith), d72, dk]
  have d72kr : binDecode (binMul B (binMul B (binOfNat B 72) (binOfNat B k)) (binOfNat B r)) =
      72 * k * r := by
    rw [binDecode_binMul (length_binMul _ _ _) (length_binOfNat B r)
      (by rw [d72k, dr]; exact h72kr_ltB), d72k, dr]
  have d6km1 : binDecode (binOfNat B (6 * k - 1)) = 6 * k - 1 :=
    binDecode_binOfNat
      (lt_of_le_of_lt (Nat.le_self_pow (Nat.ne_of_gt hr) (6 * k - 1)) hpowm1_ltB)
  have dpowm1 : binDecode (binPow B (binOfNat B (6 * k - 1)) r) = (6 * k - 1) ^ r := by
    rw [binDecode_binPow hB_pos (length_binOfNat B _) (by rw [d6km1]; exact hpowm1_ltB), d6km1]
  have dLHS : binDecode (binMul B
      (binMul B (binMul B (binOfNat B 72) (binOfNat B k)) (binOfNat B r))
      (binPow B (binOfNat B (6 * k - 1)) r)) = 72 * k * r * (6 * k - 1) ^ r := by
    rw [binDecode_binMul (length_binMul _ _ _) (length_binPow _ _ _)
      (by rw [d72kr, dpowm1]; exact hLHS_lt), d72kr, dpowm1]
  have d11 : binDecode (binOfNat B 11) = 11 :=
    binDecode_binOfNat (lt_of_le_of_lt (Nat.le_mul_of_pos_right 11 hpow_6k_pos) hRHS_lt)
  have d6k : binDecode (binOfNat B (6 * k)) = 6 * k :=
    binDecode_binOfNat (lt_of_le_of_lt (Nat.le_self_pow (Nat.ne_of_gt hr) (6 * k)) hpow6k_ltB)
  have dpow6k : binDecode (binPow B (binOfNat B (6 * k)) r) = (6 * k) ^ r := by
    rw [binDecode_binPow hB_pos (length_binOfNat B _) (by rw [d6k]; exact hpow6k_ltB), d6k]
  have dRHS : binDecode (binMul B (binOfNat B 11) (binPow B (binOfNat B (6 * k)) r)) =
      11 * (6 * k) ^ r := by
    rw [binDecode_binMul (length_binOfNat B 11) (length_binPow _ _ _)
      (by rw [d11, dpow6k]; exact hRHS_lt), d11, dpow6k]
  have hcond : (decide (k = 0) || decide (r = 0)) = false := by
    simp [Nat.ne_of_gt hk, Nat.ne_of_gt hr]
  rw [isGoodRatioBool_def, hcond]
  change binLe B _ _ = true ↔ _
  rw [binLe_eq_true_iff (length_binMul _ _ _) (length_binMul _ _ _), dLHS, dRHS]

/-- Completeness of `isGoodRatioBool`: every `r ≥ numEpochs k` satisfies
`isGoodRatioBool k r = true`. -/
theorem isGoodRatioBool_of_ge_numEpochs {k r : ℕ} (hk : 0 < k) (hr : numEpochs k ≤ r) :
    isGoodRatioBool k r = true := by
  have hr_pos : 0 < r := lt_of_lt_of_le (numEpochs_pos hk) hr
  rw [isGoodRatioBool_eq_true_iff hk hr_pos]
  have hreal : (72 * (k : ℝ) * (r : ℝ)) * (((6 * k - 1 : ℕ) : ℝ) ^ r) ≤
      11 * ((6 * (k : ℝ)) ^ r) := by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h6k_pos : (0 : ℝ) < 6 * (k : ℝ) := by positivity
    have h6k_ge1 : (1 : ℝ) ≤ 6 * (k : ℝ) := by linarith
    have hsub : ((6 * k - 1 : ℕ) : ℝ) = 6 * (k : ℝ) * (1 - 1 / (6 * (k : ℝ))) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 6 * k), Nat.cast_one]
      push_cast; field_simp
    have hnonneg : 0 ≤ 1 - 1 / (6 * (k : ℝ)) := by
      have : 1 / (6 * (k : ℝ)) ≤ 1 := div_le_one_of_le₀ h6k_ge1 (le_of_lt h6k_pos)
      linarith
    have hexp1 : 1 - 1 / (6 * (k : ℝ)) ≤ Real.exp (-(1 / (6 * (k : ℝ)))) := by
      linarith [Real.add_one_le_exp (-(1 / (6 * (k : ℝ))))]
    have hpow_exp : (1 - 1 / (6 * (k : ℝ))) ^ r ≤ Real.exp (-(r : ℝ) / (6 * (k : ℝ))) := by
      calc (1 - 1 / (6 * (k : ℝ))) ^ r
        _ ≤ (Real.exp (-(1 / (6 * (k : ℝ))))) ^ r := pow_le_pow_left₀ hnonneg hexp1 r
        _ = Real.exp ((r : ℝ) * (-(1 / (6 * (k : ℝ))))) := (Real.exp_nat_mul _ r).symm
        _ = Real.exp (-(r : ℝ) / (6 * (k : ℝ))) := by congr 1; ring
    have h6kr := six_mul_exp_le_eleven_twelfths_of_ge_numEpochs hk hr
    calc (72 * (k : ℝ) * (r : ℝ)) * (((6 * k - 1 : ℕ) : ℝ) ^ r)
      _ = 12 * ((6 * (k : ℝ) * (r : ℝ)) * (1 - 1 / (6 * (k : ℝ))) ^ r) *
          (6 * (k : ℝ)) ^ r := by rw [hsub, mul_pow]; ring
      _ ≤ 12 * ((6 * (k : ℝ) * (r : ℝ)) * Real.exp (-(r : ℝ) / (6 * (k : ℝ)))) *
          (6 * (k : ℝ)) ^ r := by gcongr
      _ ≤ 12 * (11 / 12) * (6 * (k : ℝ)) ^ r := by gcongr
      _ = 11 * (6 * (k : ℝ)) ^ r := by ring
  exact_mod_cast hreal

/-- Covering-tuple `1/12` density bound whenever the epoch count `ρ` satisfies
`isGoodRatioBool k ρ = true`. -/
theorem card_coveringTuples_ge_one_twelfth_of_goodRatio {V : Type*}
    {G : TemporalGraph V} {Δ t ρ N : ℕ} {T : SimpleGraph V} {k : ℕ}
    (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N)
    (hk : 0 < k) (hρ : 0 < ρ) (ht : t = roundaboutSteps N k)
    (hratio : isGoodRatioBool k ρ = true)
    (hdef : ∀ (j : Fin ρ) (s : Fin t),
      IsKEdgeDeficientSnapshot k T (G.snapshot (E.roundaboutSnaps j s))) :
    (allActiveTuples E tour).card ≤ 12 * (coveringTuples E tour).card := by
  classical
  let All := allActiveTuples E tour
  let Cov := coveringTuples E tour
  let Bad := All.filter fun tup ↦
    ¬ ∀ I ∈ refinementIntervals E tour, IsIntervalCoveringTuple E tour I tup
  have hCov_eq : Cov = All.filter fun tup ↦
      ∀ I ∈ refinementIntervals E tour, IsIntervalCoveringTuple E tour I tup := by
    ext tup; simp [Cov, All, mem_coveringTuples_iff]
  have hpart : Cov.card + Bad.card = All.card := by
    rw [hCov_eq]; exact Finset.card_filter_add_card_filter_not _
  let F (I : Finset (Fin N)) := All.filter (IsIntervalMissingTuple E tour I)
  have hBad_sub : Bad ⊆ (refinementIntervals E tour).biUnion F := fun tup htup ↦ by
    rcases Finset.mem_filter.mp htup with ⟨htup_all, hnot_all⟩
    push Not at hnot_all
    rcases hnot_all with ⟨I, hI, hnot_cov⟩
    exact Finset.mem_biUnion.mpr ⟨I, hI, Finset.mem_filter.mpr
      ⟨htup_all, (isIntervalMissingTuple_iff E tour I tup).mpr
        fun j hj ↦ hnot_cov ((isIntervalCoveringTuple_iff E tour I tup).mpr ⟨j, hj⟩)⟩⟩
  have hF_card : ∀ I ∈ refinementIntervals E tour,
      (F I).card ≤ ∏ j : Fin ρ, ((epochActiveSet E tour j).card - 1) := by
    intro I hI
    choose g hg_mem hg_cov using fun j : Fin ρ ↦ exists_agent_visiting_interval E tour j hI
    have hsub : F I ⊆ Fintype.piFinset (fun j ↦ (epochActiveSet E tour j).erase (g j)) :=
      fun tup htup ↦ by
        rcases Finset.mem_filter.mp htup with ⟨htup_all, hmiss⟩
        rw [Fintype.mem_piFinset]
        intro j
        exact Finset.mem_erase.mpr
          ⟨fun heq ↦ (isIntervalMissingTuple_iff E tour I tup).mp hmiss j (heq ▸ hg_cov j),
           (mem_allActiveTuples_iff E tour tup).mp htup_all j⟩
    calc (F I).card
      _ ≤ (Fintype.piFinset (fun j ↦ (epochActiveSet E tour j).erase (g j))).card :=
          Finset.card_le_card hsub
      _ = ∏ j : Fin ρ, ((epochActiveSet E tour j).card - 1) := by
          rw [Fintype.card_piFinset]
          exact Finset.prod_congr rfl fun j _ ↦ Finset.card_erase_of_mem (hg_mem j)
  have hBad_le : Bad.card ≤ (refinementIntervals E tour).card *
      ∏ j : Fin ρ, ((epochActiveSet E tour j).card - 1) := by
    calc Bad.card
      _ ≤ ((refinementIntervals E tour).biUnion F).card := Finset.card_le_card hBad_sub
      _ ≤ ∑ I ∈ refinementIntervals E tour, (F I).card := Finset.card_biUnion_le
      _ ≤ ∑ _I ∈ refinementIntervals E tour,
            ∏ j : Fin ρ, ((epochActiveSet E tour j).card - 1) := Finset.sum_le_sum hF_card
      _ = (refinementIntervals E tour).card *
            ∏ j : Fin ρ, ((epochActiveSet E tour j).card - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hS_ge1 : ∀ j : Fin ρ, 1 ≤ (epochActiveSet E tour j).card := fun j ↦
    Finset.card_pos.mpr (epochActiveSet_nonempty E tour j)
  have hS_le6k : ∀ j : Fin ρ, (epochActiveSet E tour j).card ≤ 6 * k := fun j ↦
    card_epochActiveSet_le_six_mul E tour hk ht (hdef j)
  have hd_le : (refinementIntervals E tour).card ≤ 6 * k * ρ := by
    calc (refinementIntervals E tour).card
      _ ≤ (refinementSet E tour).card := card_refinementIntervals_le E tour
      _ ≤ ∑ j : Fin ρ, (epochActiveSet E tour j).card := by
          rw [refinementSet_def]; exact Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin ρ, (6 * k) := Finset.sum_le_sum (fun j _ ↦ hS_le6k j)
      _ = 6 * k * ρ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hterm : ∀ j : Fin ρ,
      ((epochActiveSet E tour j).card - 1) * (6 * k) ≤
        (epochActiveSet E tour j).card * (6 * k - 1) := fun j ↦ by
    obtain ⟨s, hs⟩ : ∃ s, (epochActiveSet E tour j).card = s + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hS_ge1 j))
    obtain ⟨d, hd⟩ : ∃ d, 6 * k = (s + 1) + d := Nat.exists_eq_add_of_le (hs ▸ hS_le6k j)
    rw [hs, hd, show s + 1 + d - 1 = s + d by omega]
    simp only [Nat.add_sub_cancel]
    nlinarith
  have hprod_le : (∏ j : Fin ρ, ((epochActiveSet E tour j).card - 1)) * (6 * k) ^ ρ ≤
      All.card * (6 * k - 1) ^ ρ := by
    have h1 : (∏ j : Fin ρ, ((epochActiveSet E tour j).card - 1)) * (6 * k) ^ ρ =
        ∏ j : Fin ρ, (((epochActiveSet E tour j).card - 1) * (6 * k)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : All.card * (6 * k - 1) ^ ρ =
        ∏ j : Fin ρ, ((epochActiveSet E tour j).card * (6 * k - 1)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1; change (allActiveTuples E tour).card = _; rw [card_allActiveTuples]
    rw [h1, h2]
    exact Finset.prod_le_prod fun j _ ↦ hterm j
  have hratio_nat := (isGoodRatioBool_eq_true_iff hk hρ).mp hratio
  have hbad_pow : 12 * Bad.card * (6 * k) ^ ρ ≤ 11 * All.card * (6 * k) ^ ρ := by
    calc 12 * Bad.card * (6 * k) ^ ρ
      _ ≤ 12 * ((refinementIntervals E tour).card *
            ∏ j : Fin ρ, ((epochActiveSet E tour j).card - 1)) * (6 * k) ^ ρ := by gcongr
      _ ≤ 12 * (6 * k * ρ * ∏ j : Fin ρ, ((epochActiveSet E tour j).card - 1)) * (6 * k) ^ ρ := by
          gcongr
      _ = 72 * k * ρ * ((∏ j : Fin ρ, ((epochActiveSet E tour j).card - 1)) * (6 * k) ^ ρ) := by
          ring
      _ ≤ 72 * k * ρ * (All.card * (6 * k - 1) ^ ρ) := Nat.mul_le_mul_left _ hprod_le
      _ = (72 * k * ρ * (6 * k - 1) ^ ρ) * All.card := by ring
      _ ≤ (11 * (6 * k) ^ ρ) * All.card := Nat.mul_le_mul_right _ hratio_nat
      _ = 11 * All.card * (6 * k) ^ ρ := by ring
  have hbad_final : 12 * Bad.card ≤ 11 * All.card :=
    Nat.le_of_mul_le_mul_right hbad_pow (Nat.pow_pos (by positivity))
  change All.card ≤ 12 * Cov.card
  omega

end Papers.arxiv_2605_15833
