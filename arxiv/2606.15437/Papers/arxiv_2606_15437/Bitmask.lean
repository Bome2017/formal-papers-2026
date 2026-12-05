module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran,
   "GPU-Accelerated Search and Certification of Bounded Indistinguishability in Finite Kripke
   Semantics", arXiv:2606.15437, https://arxiv.org/abs/2606.15437. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15437.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-! # Bitmask Model of Finite Kripke Evaluation and Complexity Analysis

This module formalizes Section 3 (`sec:bitmask`, `main.tex:271-339`) and the fused RPN evaluation
kernel of Section 4 (`alg:scan`, `main.tex:340-375`) of `arXiv:2606.15437`.

## Main definitions

* `Papers.arxiv_2606_15437.encodeSet`: bitmask encoding `∑_{w ∈ S} 2^w` of a subset of `Fin n`.
* `Papers.arxiv_2606_15437.evalBitmask`: recursive bitwise Kripke evaluator.
* `Papers.arxiv_2606_15437.RpnOp`, `Papers.arxiv_2606_15437.compileRpn`,
  `Papers.arxiv_2606_15437.execRpn`: RPN bytecode compiler and step-and-stack-instrumented
  stack machine evaluator.
* `Papers.arxiv_2606_15437.scanLayer`: fused corpus scan over a list of `n`-world frames and
  all `2^(k*n)` valuations decoded from the loop index (`alg:scan`).

## Main results

* `Papers.arxiv_2606_15437.modal_bitmask_box_iff` and
  `Papers.arxiv_2606_15437.modal_bitmask_dia_iff`: Lemma 1 (`lem:modal`, `main.tex:284-292`).
* `Papers.arxiv_2606_15437.bitmask_eval_correct`,
  `Papers.arxiv_2606_15437.frameValid_iff_bitmask_full`, and
  `Papers.arxiv_2606_15437.countermodel_iff_bit_zero`: Theorem 1 (`thm:correct`,
  `main.tex:300-306`).
* `Papers.arxiv_2606_15437.execRpn_compile_spec`, `Papers.arxiv_2606_15437.eval_wordOps_bound`,
  and `Papers.arxiv_2606_15437.scanLayer_correct_and_complexity`: Proposition 1
  (`prop:complexity`, `main.tex:316-325`) and functional correctness of Algorithm 1 (`alg:scan`).
-/

public section

namespace Papers.arxiv_2606_15437

universe v

/-! ### Bitmask Encoding of Finite World Sets -/

/-- The all-ones `n`-bit mask `full = 2^n - 1` (`main.tex:276`). -/
@[expose]
def fullMask (n : ℕ) : ℕ := 2 ^ n - 1

/-- Bitwise complement of an `n`-bit mask, `full & (~x)` realized in `ℕ` as
`fullMask n ^^^ (x &&& fullMask n)` (`main.tex:276`). -/
@[expose]
def bcomp (n x : ℕ) : ℕ := fullMask n ^^^ (x &&& fullMask n)

/-- Bitwise subset order on nonnegative integer masks: every set bit of `x` is set in `y`. -/
@[expose]
def bitmaskSubset (x y : ℕ) : Prop :=
  ∀ i : ℕ, x.testBit i = true → y.testBit i = true

/-- Bitmask integer encoding `Ŝ = ∑_{w ∈ S} 2^w` of a decidable predicate on `Fin n`
(`main.tex:275`). -/
@[expose]
def encodeSet (n : ℕ) (S : Fin n → Prop) [DecidablePred S] : ℕ :=
  ∑ w : Fin n, if S w then 2 ^ w.val else 0

/-- Congruence for `encodeSet` independent of the chosen `DecidablePred` instances. -/
theorem encodeSet_congr {n : ℕ} {S T : Fin n → Prop} [DecidablePred S] [DecidablePred T]
    (h : ∀ w, S w ↔ T w) : encodeSet n S = encodeSet n T := by
  simp only [encodeSet]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hS : S w
  · simp [hS, (h w).mp hS]
  · simp [hS, mt (h w).mpr hS]

/-- Bit `i` of `fullMask n = 2^n - 1` is `true` iff `i < n`. -/
theorem testBit_fullMask (n i : ℕ) : (fullMask n).testBit i = decide (i < n) := by
  simp only [fullMask, Nat.testBit_two_pow_sub_one]

/-- `fullMask n` is strictly less than `2^n`. -/
theorem fullMask_lt_two_pow (n : ℕ) : fullMask n < 2 ^ n :=
  Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos

/-- Bit `i` of `bcomp n x` is `!x.testBit i` for `i < n` and `false` for `i ≥ n`. -/
theorem testBit_bcomp (n x i : ℕ) :
    (bcomp n x).testBit i = (decide (i < n) && !x.testBit i) := by
  simp only [bcomp, Nat.testBit_xor, Nat.testBit_and, testBit_fullMask]
  cases decide (i < n) <;> cases x.testBit i <;> rfl

/-- `x &&& fullMask n` is always strictly less than `2^n`. -/
theorem land_fullMask_lt_two_pow (n x : ℕ) : x &&& fullMask n < 2 ^ n := by
  have hle : x &&& fullMask n ≤ fullMask n := Nat.and_le_right
  exact lt_of_le_of_lt hle (fullMask_lt_two_pow n)

/-- `bcomp n x` is always strictly less than `2^n`. -/
theorem bcomp_lt_two_pow (n x : ℕ) : bcomp n x < 2 ^ n :=
  Nat.xor_lt_two_pow (fullMask_lt_two_pow n) (land_fullMask_lt_two_pow n x)

private lemma sum_fin_ite_two_pow_lt (n : ℕ) (f : Fin n → Bool) :
    (∑ w : Fin n, if f w then 2 ^ w.val else 0) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hprev := ih (fun w => f w.castSucc)
    have hlast : (if f (Fin.last k) = true then 2 ^ k else 0) ≤ 2 ^ k := by
      split_ifs <;> simp
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

private lemma testBit_add_mul_two_pow {m a k i : ℕ} (hm : m < 2 ^ k) :
    (m + a * 2 ^ k).testBit i = if i < k then m.testBit i else a.testBit (i - k) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (le_of_lt hi)]
    have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
    have hdiv : (m + a * 2 ^ k) / 2 ^ i = m / 2 ^ i + a * 2 ^ (k - i) := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm a (2 ^ i), Nat.mul_assoc,
        Nat.add_mul_div_left _ _ hpos]
    have heven : 2 ∣ 2 ^ (k - i) := by
      obtain ⟨t, ht⟩ : ∃ t, k - i = t + 1 := ⟨k - i - 1, by omega⟩
      rw [ht, Nat.pow_succ]
      exact Nat.dvd_mul_left 2 _
    rw [hdiv, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right heven a),
      add_zero, Nat.mod_mod]
  · simp only [hi, ↓reduceIte]
    have hle : k ≤ i := Nat.not_lt.mp hi
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hle]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hdiv : (m + a * 2 ^ k) / 2 ^ i = a / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hpos,
        Nat.div_eq_of_lt hm, zero_add]
    rw [hdiv]

private lemma testBit_sum_fin_ite_two_pow (n : ℕ) (f : Fin n → Bool) (i : ℕ) :
    (∑ w : Fin n, if f w then 2 ^ w.val else 0).testBit i =
      if hi : i < n then f ⟨i, hi⟩ else false := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hprev_lt : (∑ w : Fin k, if f w.castSucc then 2 ^ w.val else 0) < 2 ^ k :=
      sum_fin_ite_two_pow_lt k (fun w => f w.castSucc)
    have hlast : (if f (Fin.last k) = true then 2 ^ k else 0) =
        (f (Fin.last k)).toNat * 2 ^ k := by
      cases f (Fin.last k) <;> simp
    rw [hlast, testBit_add_mul_two_pow hprev_lt, ih (fun w => f w.castSucc)]
    by_cases hi : i < k
    · have hlt : i < k + 1 := Nat.lt_succ_of_lt hi
      simp [hi, hlt]
    · simp only [hi, ↓reduceIte]
      by_cases hik : i = k
      · subst hik
        have hlt : i < i + 1 := Nat.lt_succ_self i
        have hEqFin : (⟨i, hlt⟩ : Fin (i + 1)) = Fin.last i := rfl
        simp only [hlt, ↓reduceDIte, Nat.sub_self, hEqFin]
        cases f (Fin.last i) <;> rfl
      · have hge : ¬(i < k + 1) := by omega
        have hpos : 1 ≤ i - k := by omega
        simp only [hge, ↓reduceDIte]
        have hlt2 : (f (Fin.last k)).toNat < 2 ^ (i - k) := by
          have h2 : 2 ≤ 2 ^ (i - k) :=
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ (i - k) := Nat.pow_le_pow_right (by omega) hpos
          cases f (Fin.last k) <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
        exact Nat.testBit_lt_two_pow hlt2

/-- Bit `i` of `encodeSet n S` indicates membership `S ⟨i, hi⟩` for `i < n` and is `false`
for `i ≥ n`. -/
theorem testBit_encodeSet (n : ℕ) (S : Fin n → Prop) [DecidablePred S] (i : ℕ) :
    (encodeSet n S).testBit i = if hi : i < n then decide (S ⟨i, hi⟩) else false := by
  have hEq : encodeSet n S = ∑ w : Fin n, if decide (S w) then 2 ^ w.val else 0 := by
    simp only [encodeSet, decide_eq_true_eq]
  rw [hEq, testBit_sum_fin_ite_two_pow]

/-- Bit `w.val` of `encodeSet n S` equals `decide (S w)`. -/
@[simp]
theorem testBit_encodeSet_fin (n : ℕ) (S : Fin n → Prop) [DecidablePred S] (w : Fin n) :
    (encodeSet n S).testBit w.val = decide (S w) := by
  rw [testBit_encodeSet]
  simp [w.isLt]

/-- `encodeSet n S` is strictly less than `2^n`. -/
theorem encodeSet_lt_two_pow (n : ℕ) (S : Fin n → Prop) [DecidablePred S] :
    encodeSet n S < 2 ^ n := by
  have hEq : encodeSet n S = ∑ w : Fin n, if decide (S w) then 2 ^ w.val else 0 := by
    simp only [encodeSet, decide_eq_true_eq]
  rw [hEq]
  exact sum_fin_ite_two_pow_lt n (fun w => decide (S w))

/-- Bridge to `BitVec n`: the `BitVec n` corresponding to `encodeSet n S` has exact integer
value `encodeSet n S` and LSB `i` equal to `decide (S ⟨i, hi⟩)`. -/
theorem bitVec_ofNat_encodeSet (n : ℕ) (S : Fin n → Prop) [DecidablePred S] :
    (BitVec.ofNat n (encodeSet n S)).toNat = encodeSet n S ∧
    ∀ (w : Fin n), (BitVec.ofNat n (encodeSet n S)).getLsbD w.val = decide (S w) := by
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (encodeSet_lt_two_pow n S)]
  · intro w
    rw [BitVec.getLsbD_ofNat, decide_eq_true w.isLt, Bool.true_and, testBit_encodeSet_fin]

/-- `encodeSet n S = fullMask n` iff every world satisfies `S`. -/
theorem encodeSet_eq_fullMask_iff (n : ℕ) (S : Fin n → Prop) [DecidablePred S] :
    encodeSet n S = fullMask n ↔ ∀ w : Fin n, S w := by
  constructor
  · intro h w
    have hb := congrArg (fun x => x.testBit w.val) h
    rw [testBit_encodeSet_fin, testBit_fullMask, decide_eq_true w.isLt] at hb
    exact of_decide_eq_true hb
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_encodeSet, testBit_fullMask]
    by_cases hi : i < n
    · simp [hi, h ⟨i, hi⟩]
    · simp [hi]

/-- Encoding of the universal predicate is `fullMask n`. -/
theorem encodeSet_true (n : ℕ) : encodeSet n (fun _ => True) = fullMask n :=
  (encodeSet_eq_fullMask_iff n (fun _ => True)).mpr (fun _ => trivial)

/-- Encoding of the empty predicate is `0`. -/
theorem encodeSet_false (n : ℕ) : encodeSet n (fun _ => False) = 0 := by
  simp [encodeSet]

/-- Bitwise complement of `encodeSet n S` encodes the complement predicate `¬S`. -/
theorem bcomp_encodeSet (n : ℕ) (S : Fin n → Prop) [DecidablePred S] :
    bcomp n (encodeSet n S) = encodeSet n (fun w => ¬S w) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_bcomp, testBit_encodeSet, testBit_encodeSet]
  by_cases hi : i < n <;> simp [hi]

/-- Bitwise AND of two encoded sets encodes their intersection. -/
theorem land_encodeSet (n : ℕ) (S T : Fin n → Prop) [DecidablePred S] [DecidablePred T] :
    encodeSet n S &&& encodeSet n T = encodeSet n (fun w => S w ∧ T w) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_encodeSet, testBit_encodeSet, testBit_encodeSet]
  by_cases hi : i < n <;> simp [hi]

/-- Bitwise OR of two encoded sets encodes their union. -/
theorem lor_encodeSet (n : ℕ) (S T : Fin n → Prop) [DecidablePred S] [DecidablePred T] :
    encodeSet n S ||| encodeSet n T = encodeSet n (fun w => S w ∨ T w) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, testBit_encodeSet, testBit_encodeSet, testBit_encodeSet]
  by_cases hi : i < n <;> simp [hi]

/-- Bitwise `bcomp S ||| T` encodes implication `S w → T w`. -/
theorem bcomp_lor_encodeSet (n : ℕ) (S T : Fin n → Prop) [DecidablePred S] [DecidablePred T] :
    bcomp n (encodeSet n S) ||| encodeSet n T = encodeSet n (fun w => S w → T w) := by
  rw [bcomp_encodeSet, lor_encodeSet]
  exact encodeSet_congr (fun _ => imp_iff_not_or.symm)

/-- Masking an already `< 2^n` integer with `fullMask n` is the identity. -/
theorem land_fullMask_of_lt {n x : ℕ} (hx : x < 2 ^ n) : x &&& fullMask n = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_fullMask]
  by_cases hi : i < n
  · simp [hi]
  · have hfalse : x.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hi)))
    simp [hi, hfalse]

/-- For masks `< 2^n`, bitwise subset `x ⊆ y` is equivalent to `x & bcomp n y = 0`. -/
theorem bitmaskSubset_iff_and_bcomp_eq_zero {n x y : ℕ} (hx : x < 2 ^ n) :
    bitmaskSubset x y ↔ (x &&& bcomp n y) = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, testBit_bcomp, Nat.zero_testBit]
    cases hxi : x.testBit i with
    | false => rfl
    | true =>
      have hyi := h i hxi
      simp [hyi]
  · intro h i hxi
    have hi : i < n := by
      by_contra hge
      have hfalse : x.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx
        (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
      rw [hfalse] at hxi
      exact Bool.false_ne_true hxi
    have hb := congrArg (fun z => z.testBit i) h
    rw [Nat.testBit_and, testBit_bcomp, Nat.zero_testBit, hxi, decide_eq_true hi] at hb
    simpa using hb

/-- Bitwise subset `x ⊆ y` is equivalent to `x & y = x`. -/
theorem bitmaskSubset_iff_and_eq_left {x y : ℕ} :
    bitmaskSubset x y ↔ (x &&& y) = x := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hxi : x.testBit i with
    | false => rfl
    | true => simp [h i hxi]
  · intro h i hxi
    have hb := congrArg (fun z => z.testBit i) h
    rw [Nat.testBit_and, hxi] at hb
    simpa using hb

/-! ### Bitmask Representation of Finite Frames, Valuations, and Evaluation -/

/-- Successor bitmask array `succ[w] = {v | R(w, v)}̂` of a finite frame (`main.tex:277`). -/
@[expose]
def succMask {n : ℕ} (F : FinFrame n) [DecidableRel F.rel] (w : Fin n) : ℕ :=
  encodeSet n (fun v => F.rel w v)

/-- Bit `i` of `succMask F w` indicates `F.rel w ⟨i, hi⟩` for `i < n` and is `false` otherwise. -/
theorem testBit_succMask {n : ℕ} (F : FinFrame n) [DecidableRel F.rel] (w : Fin n) (i : ℕ) :
    (succMask F w).testBit i = if hi : i < n then decide (F.rel w ⟨i, hi⟩) else false :=
  testBit_encodeSet n (fun v => F.rel w v) i

/-- Valuation bitmask `V_mask[p] = {w | V(w, p)}̂` of a finite valuation (`main.tex:277-278`). -/
@[expose]
def valMask {n : ℕ} {Atom : Type v} (V : FinVal n Atom)
    [∀ p, DecidablePred (fun w => V w p)] (p : Atom) : ℕ :=
  encodeSet n (fun w => V w p)

/-- Reconstruct a `FinFrame n` from a successor bitmask array `succ : Fin n → ℕ`. -/
@[expose]
def frameOfSuccMask (n : ℕ) (succ : Fin n → ℕ) : FinFrame n where
  rel w v := (succ w).testBit v.val = true

/-- Reconstruct a `FinVal n Atom` from a valuation bitmask map `val : Atom → ℕ`. -/
@[expose]
def valOfMask (n : ℕ) {Atom : Type v} (val : Atom → ℕ) : FinVal n Atom :=
  fun w p => (val p).testBit w.val = true

/-- Recovering a frame from its successor masks yields the original frame. -/
theorem frameOfSuccMask_succMask {n : ℕ} (F : FinFrame n) [DecidableRel F.rel] :
    frameOfSuccMask n (succMask F) = F := by
  ext w v
  simp [frameOfSuccMask, succMask]

/-- Recovering a valuation from its valuation masks yields the original valuation. -/
theorem valOfMask_valMask {n : ℕ} {Atom : Type v} (V : FinVal n Atom)
    [∀ p, DecidablePred (fun w => V w p)] :
    valOfMask n (valMask V) = V := by
  funext w p
  simp [valOfMask, valMask]

/-- The bitwise modal evaluator recurrence (`main.tex:278-282`). -/
@[expose]
def evalBitmask (n : ℕ) {Atom : Type v} (succ : Fin n → ℕ) (val : Atom → ℕ) :
    ModalFormula Atom → ℕ
  | .top => fullMask n
  | .bot => 0
  | .atom p => val p &&& fullMask n
  | .not φ => bcomp n (evalBitmask n succ val φ)
  | .and φ ψ => evalBitmask n succ val φ &&& evalBitmask n succ val ψ
  | .or φ ψ => evalBitmask n succ val φ ||| evalBitmask n succ val ψ
  | .imp φ ψ => bcomp n (evalBitmask n succ val φ) ||| evalBitmask n succ val ψ
  | .box φ =>
      let compMask := bcomp n (evalBitmask n succ val φ)
      ∑ w : Fin n, if (succ w &&& compMask) = 0 then 2 ^ w.val else 0
  | .dia φ =>
      let m := evalBitmask n succ val φ
      ∑ w : Fin n, if (succ w &&& m) ≠ 0 then 2 ^ w.val else 0

/-- **Lemma 1 (Modal bitmask identities, `lem:modal`, `eq:box`, `main.tex:284-292`)**:
For every finite model on `n` worlds and each world `w`,
`w ∈ ⟦□φ⟧ ↔ succ[w] & bcomp(⟦φ⟧̂) = 0 ↔ succ[w] ⊆ ⟦φ⟧̂`. -/
theorem modal_bitmask_box_iff {n : ℕ} {Atom : Type v} (M : FinModel n Atom)
    [DecidableRel M.rel] (φ : ModalFormula Atom)
    [DecidablePred (fun v => Satisfies M v φ)] (w : Fin n) :
    (w ∈ truthSet M (.box φ) ↔
      (succMask M.toKripkeFrame w &&& bcomp n (encodeSet n (fun v => Satisfies M v φ))) = 0) ∧
    ((succMask M.toKripkeFrame w &&& bcomp n (encodeSet n (fun v => Satisfies M v φ))) = 0 ↔
      bitmaskSubset (succMask M.toKripkeFrame w) (encodeSet n (fun v => Satisfies M v φ))) := by
  have hSub := (bitmaskSubset_iff_and_bcomp_eq_zero (n := n)
    (x := succMask M.toKripkeFrame w) (y := encodeSet n (fun v => Satisfies M v φ))
    (encodeSet_lt_two_pow n _)).symm
  refine ⟨?_, hSub⟩
  rw [hSub]
  constructor
  · intro h i hi
    have hlt : i < n := by
      by_contra hge
      rw [succMask, testBit_encodeSet] at hi
      simp [hge] at hi
    rw [succMask, testBit_encodeSet] at hi
    simp only [hlt, ↓reduceDIte] at hi
    rw [testBit_encodeSet]
    simp only [hlt, ↓reduceDIte, decide_eq_true_eq]
    exact h ⟨i, hlt⟩ (of_decide_eq_true hi)
  · intro h v hv
    have hi : (succMask M.toKripkeFrame w).testBit v.val = true := by
      rw [succMask, testBit_encodeSet_fin, decide_eq_true hv]
    have hv' := h v.val hi
    rw [testBit_encodeSet_fin] at hv'
    exact of_decide_eq_true hv'

/-- **Lemma 1 (Modal bitmask identities, `lem:modal`, `eq:dia`, `main.tex:284-292`)**:
For every finite model on `n` worlds and each world `w`,
`w ∈ ⟦◇φ⟧ ↔ succ[w] & ⟦φ⟧̂ ≠ 0`. -/
theorem modal_bitmask_dia_iff {n : ℕ} {Atom : Type v} (M : FinModel n Atom)
    [DecidableRel M.rel] (φ : ModalFormula Atom)
    [DecidablePred (fun v => Satisfies M v φ)] (w : Fin n) :
    w ∈ truthSet M (.dia φ) ↔
      (succMask M.toKripkeFrame w &&& encodeSet n (fun v => Satisfies M v φ)) ≠ 0 := by
  constructor
  · rintro ⟨v, hv, hφ⟩ hZero
    have hb := congrArg (fun z => z.testBit v.val) hZero
    rw [Nat.testBit_and, succMask, testBit_encodeSet_fin, testBit_encodeSet_fin,
      decide_eq_true hv, decide_eq_true hφ, Nat.zero_testBit] at hb
    exact Bool.noConfusion hb
  · intro hNe
    by_contra hNo
    apply hNe
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, succMask, testBit_encodeSet, testBit_encodeSet, Nat.zero_testBit]
    by_cases hi : i < n
    · simp only [hi, ↓reduceDIte]
      by_cases hRel : M.rel w ⟨i, hi⟩
      · have hNot : ¬Satisfies M ⟨i, hi⟩ φ := fun hSat => hNo ⟨⟨i, hi⟩, hRel, hSat⟩
        simp [hRel, hNot]
      · simp [hRel]
    · simp [hi]

private lemma bitmask_eval_correct_classical {n : ℕ} {Atom : Type v} (M : FinModel n Atom)
    [DecidableRel M.rel] [∀ p, DecidablePred (fun w => M.val w p)]
    (φ : ModalFormula Atom) :
    evalBitmask n (succMask M.toKripkeFrame) (valMask M.val) φ =
      @encodeSet n (fun w => Satisfies M w φ) (Classical.decPred _) := by
  classical
  induction φ with
  | top =>
    calc evalBitmask n (succMask M.toKripkeFrame) (valMask M.val) .top
        = fullMask n := rfl
      _ = encodeSet n (fun _ => True) := (encodeSet_true n).symm
      _ = @encodeSet n (fun w => Satisfies M w .top) (Classical.decPred _) :=
            encodeSet_congr (fun _ => Iff.rfl)
  | bot =>
    calc evalBitmask n (succMask M.toKripkeFrame) (valMask M.val) .bot
        = 0 := rfl
      _ = encodeSet n (fun _ => False) := (encodeSet_false n).symm
      _ = @encodeSet n (fun w => Satisfies M w .bot) (Classical.decPred _) :=
            encodeSet_congr (fun _ => Iff.rfl)
  | atom p =>
    calc evalBitmask n (succMask M.toKripkeFrame) (valMask M.val) (.atom p)
        = valMask M.val p &&& fullMask n := rfl
      _ = valMask M.val p := land_fullMask_of_lt (encodeSet_lt_two_pow n _)
      _ = @encodeSet n (fun w => Satisfies M w (.atom p)) (Classical.decPred _) :=
            encodeSet_congr (fun _ => Iff.rfl)
  | not φ ih =>
    calc evalBitmask n (succMask M.toKripkeFrame) (valMask M.val) (.not φ)
        = bcomp n (evalBitmask n (succMask M.toKripkeFrame) (valMask M.val) φ) := rfl
      _ = bcomp n (@encodeSet n (fun w => Satisfies M w φ) (Classical.decPred _)) := by rw [ih]
      _ = @encodeSet n (fun w => ¬Satisfies M w φ) _ := bcomp_encodeSet n _
      _ = @encodeSet n (fun w => Satisfies M w (.not φ)) (Classical.decPred _) :=
            encodeSet_congr (fun _ => Iff.rfl)
  | and φ ψ ih₁ ih₂ =>
    calc evalBitmask n (succMask M.toKripkeFrame) (valMask M.val) (.and φ ψ)
        = evalBitmask n (succMask M.toKripkeFrame) (valMask M.val) φ &&&
            evalBitmask n (succMask M.toKripkeFrame) (valMask M.val) ψ := rfl
      _ = @encodeSet n (fun w => Satisfies M w φ) (Classical.decPred _) &&&
            @encodeSet n (fun w => Satisfies M w ψ) (Classical.decPred _) := by rw [ih₁, ih₂]
      _ = @encodeSet n (fun w => Satisfies M w φ ∧ Satisfies M w ψ) _ := land_encodeSet n _ _
      _ = @encodeSet n (fun w => Satisfies M w (.and φ ψ)) (Classical.decPred _) :=
            encodeSet_congr (fun _ => Iff.rfl)
  | or φ ψ ih₁ ih₂ =>
    calc evalBitmask n (succMask M.toKripkeFrame) (valMask M.val) (.or φ ψ)
        = evalBitmask n (succMask M.toKripkeFrame) (valMask M.val) φ |||
            evalBitmask n (succMask M.toKripkeFrame) (valMask M.val) ψ := rfl
      _ = @encodeSet n (fun w => Satisfies M w φ) (Classical.decPred _) |||
            @encodeSet n (fun w => Satisfies M w ψ) (Classical.decPred _) := by rw [ih₁, ih₂]
      _ = @encodeSet n (fun w => Satisfies M w φ ∨ Satisfies M w ψ) _ := lor_encodeSet n _ _
      _ = @encodeSet n (fun w => Satisfies M w (.or φ ψ)) (Classical.decPred _) :=
            encodeSet_congr (fun _ => Iff.rfl)
  | imp φ ψ ih₁ ih₂ =>
    calc evalBitmask n (succMask M.toKripkeFrame) (valMask M.val) (.imp φ ψ)
        = bcomp n (evalBitmask n (succMask M.toKripkeFrame) (valMask M.val) φ) |||
            evalBitmask n (succMask M.toKripkeFrame) (valMask M.val) ψ := rfl
      _ = bcomp n (@encodeSet n (fun w => Satisfies M w φ) (Classical.decPred _)) |||
            @encodeSet n (fun w => Satisfies M w ψ) (Classical.decPred _) := by rw [ih₁, ih₂]
      _ = @encodeSet n (fun w => Satisfies M w φ → Satisfies M w ψ) _ := bcomp_lor_encodeSet n _ _
      _ = @encodeSet n (fun w => Satisfies M w (.imp φ ψ)) (Classical.decPred _) :=
            encodeSet_congr (fun _ => Iff.rfl)
  | box φ ih =>
    have hBox : ∀ w : Fin n,
        (succMask M.toKripkeFrame w &&&
          bcomp n (@encodeSet n (fun v => Satisfies M v φ) (Classical.decPred _))) = 0 ↔
        Satisfies M w (.box φ) :=
      fun w => (@modal_bitmask_box_iff n Atom M _ φ (Classical.decPred _) w).1.symm
    calc evalBitmask n (succMask M.toKripkeFrame) (valMask M.val) (.box φ)
        = encodeSet n (fun w => (succMask M.toKripkeFrame w &&&
            bcomp n (evalBitmask n (succMask M.toKripkeFrame) (valMask M.val) φ)) = 0) := rfl
      _ = encodeSet n (fun w => (succMask M.toKripkeFrame w &&&
            bcomp n (@encodeSet n (fun v => Satisfies M v φ) (Classical.decPred _))) = 0) := by
              rw [ih]
      _ = @encodeSet n (fun w => Satisfies M w (.box φ)) (Classical.decPred _) :=
            encodeSet_congr hBox
  | dia φ ih =>
    have hDia : ∀ w : Fin n,
        (succMask M.toKripkeFrame w &&&
          @encodeSet n (fun v => Satisfies M v φ) (Classical.decPred _)) ≠ 0 ↔
        Satisfies M w (.dia φ) :=
      fun w => (@modal_bitmask_dia_iff n Atom M _ φ (Classical.decPred _) w).symm
    calc evalBitmask n (succMask M.toKripkeFrame) (valMask M.val) (.dia φ)
        = encodeSet n (fun w => (succMask M.toKripkeFrame w &&&
            evalBitmask n (succMask M.toKripkeFrame) (valMask M.val) φ) ≠ 0) := rfl
      _ = encodeSet n (fun w => (succMask M.toKripkeFrame w &&&
            @encodeSet n (fun v => Satisfies M v φ) (Classical.decPred _)) ≠ 0) := by
              rw [ih]
      _ = @encodeSet n (fun w => Satisfies M w (.dia φ)) (Classical.decPred _) :=
            encodeSet_congr hDia

/-- **Theorem 1 (Correctness, `thm:correct`, `main.tex:300-314`)**:
For every formula `φ` and model `M` on `n` worlds, the integer computed by `evalBitmask`
equals `⟦φ⟧^M̂ = encodeSet n (fun w => Satisfies M w φ)`. -/
theorem bitmask_eval_correct {n : ℕ} {Atom : Type v} (M : FinModel n Atom)
    [DecidableRel M.rel] [∀ p, DecidablePred (fun w => M.val w p)]
    (φ : ModalFormula Atom) [inst : DecidablePred (fun w => Satisfies M w φ)] :
    evalBitmask n (succMask M.toKripkeFrame) (valMask M.val) φ =
      encodeSet n (fun w => Satisfies M w φ) :=
  (bitmask_eval_correct_classical M φ).trans
    (@encodeSet_congr n _ _ (Classical.decPred _) inst (fun _ => Iff.rfl))

/-- **Theorem 1, part 2 (`thm:correct`, `main.tex:303-304`)**:
`F ⊨ φ` iff the computed bitmask equals `fullMask n` under every valuation mask. -/
theorem frameValid_iff_bitmask_full {n : ℕ} {Atom : Type v} (F : FinFrame n)
    [DecidableRel F.rel] (φ : ModalFormula Atom) :
    FrameValid F φ ↔
      ∀ val : Atom → ℕ, (∀ p, val p < 2 ^ n) → evalBitmask n (succMask F) val φ = fullMask n := by
  classical
  rw [frameValid_iff]
  constructor
  · intro hVal val hLt
    let M : FinModel n Atom := ⟨F, valOfMask n val⟩
    have hMask : valMask M.val = val := by
      funext p
      apply Nat.eq_of_testBit_eq
      intro i
      rw [valMask, testBit_encodeSet]
      by_cases hi : i < n
      · simp only [hi, ↓reduceDIte, M, valOfMask]
        by_cases hb : (val p).testBit i = true <;> simp [hb]
      · simp only [hi, ↓reduceDIte]
        exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (hLt p)
          (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hi)))).symm
    rw [← hMask, bitmask_eval_correct M φ, encodeSet_eq_fullMask_iff]
    exact hVal M.val
  · intro hMask V w
    let M : FinModel n Atom := ⟨F, V⟩
    have hEq := hMask (valMask V) (fun p => encodeSet_lt_two_pow n (fun u => V u p))
    rw [bitmask_eval_correct M φ, encodeSet_eq_fullMask_iff] at hEq
    exact hEq w

/-- **Theorem 1, part 3 (`thm:correct`, `main.tex:304-305`)**:
`(F, V, w)` is a countermodel to `φ` iff bit `w` of the computed bitmask is `0`. -/
theorem countermodel_iff_bit_zero {n : ℕ} {Atom : Type v} (M : FinModel n Atom)
    [DecidableRel M.rel] [∀ p, DecidablePred (fun w => M.val w p)]
    (φ : ModalFormula Atom) (w : Fin n) :
    ¬Satisfies M w φ ↔
      (evalBitmask n (succMask M.toKripkeFrame) (valMask M.val) φ).testBit w.val = false := by
  classical
  rw [bitmask_eval_correct M φ, testBit_encodeSet_fin, decide_eq_false_iff_not]

/-! ### RPN Stack Machine (`alg:scan`) and Complexity Analysis (`prop:complexity`) -/

/-- Reverse Polish Notation bytecode instruction for the bitmask stack machine
(`main.tex:347, 379`). -/
inductive RpnOp (Atom : Type v) : Type v where
  /-- Push `fullMask n`. -/
  | pushTop
  /-- Push `0`. -/
  | pushBot
  /-- Push valuation mask of atom `p`. -/
  | pushVar (p : Atom)
  /-- Bitwise complement `bcomp n`. -/
  | opNot
  /-- Bitwise conjunction `&&&`. -/
  | opAnd
  /-- Bitwise disjunction `|||`. -/
  | opOr
  /-- Bitwise implication `bcomp n x ||| y`. -/
  | opImp
  /-- Modal necessity `□` loop over all `n` worlds. -/
  | opBox
  /-- Modal possibility `◇` loop over all `n` worlds. -/
  | opDia
  deriving DecidableEq

/-- Compile a `ModalFormula` into RPN bytecode (`main.tex:379`). -/
@[expose]
def compileRpn {Atom : Type v} : ModalFormula Atom → List (RpnOp Atom)
  | .top => [.pushTop]
  | .bot => [.pushBot]
  | .atom p => [.pushVar p]
  | .not φ => compileRpn φ ++ [.opNot]
  | .and φ ψ => compileRpn φ ++ compileRpn ψ ++ [.opAnd]
  | .or φ ψ => compileRpn φ ++ compileRpn ψ ++ [.opOr]
  | .imp φ ψ => compileRpn φ ++ compileRpn ψ ++ [.opImp]
  | .box φ => compileRpn φ ++ [.opBox]
  | .dia φ => compileRpn φ ++ [.opDia]

/-- Word-operation cost of a single RPN instruction on an `n`-world model (`main.tex:318-328`):
each propositional/constant/variable op is `O(1)` word ops, and each modal op executes an
`O(n)` loop over the `n` worlds. -/
@[expose]
def rpnOpWordCost (n : ℕ) {Atom : Type v} : RpnOp Atom → ℕ
  | .pushTop => 1
  | .pushBot => 1
  | .pushVar _ => 2
  | .opNot => 2
  | .opAnd => 1
  | .opOr => 1
  | .opImp => 3
  | .opBox => 1 + 4 * n
  | .opDia => 4 * n

/-- Execution state of the instrumented RPN stack machine: operand stack, cumulative word
operations executed, and peak stack depth reached. -/
@[ext]
structure RpnState : Type where
  /-- Current bitmask operand stack. -/
  stack : List ℕ
  /-- Cumulative primitive word operations executed. -/
  wordOps : ℕ
  /-- Maximum stack depth observed during execution. -/
  peakStack : ℕ

/-- Execute one RPN bytecode instruction on `RpnState`. -/
@[expose]
def stepRpn (n : ℕ) {Atom : Type v} (succ : Fin n → ℕ) (val : Atom → ℕ)
    (st : RpnState) (op : RpnOp Atom) : RpnState :=
  let nextStack :=
    match op, st.stack with
    | .pushTop, stk => fullMask n :: stk
    | .pushBot, stk => 0 :: stk
    | .pushVar p, stk => (val p &&& fullMask n) :: stk
    | .opNot, x :: stk => bcomp n x :: stk
    | .opAnd, y :: x :: stk => (x &&& y) :: stk
    | .opOr, y :: x :: stk => (x ||| y) :: stk
    | .opImp, y :: x :: stk => (bcomp n x ||| y) :: stk
    | .opBox, x :: stk =>
        let cm := bcomp n x
        (∑ w : Fin n, if (succ w &&& cm) = 0 then 2 ^ w.val else 0) :: stk
    | .opDia, x :: stk =>
        (∑ w : Fin n, if (succ w &&& x) ≠ 0 then 2 ^ w.val else 0) :: stk
    | _, stk => stk
  { stack := nextStack
    wordOps := st.wordOps + rpnOpWordCost n op
    peakStack := max st.peakStack nextStack.length }

/-- Execute a sequence of RPN instructions from an initial state. -/
@[expose]
def execRpn (n : ℕ) {Atom : Type v} (succ : Fin n → ℕ) (val : Atom → ℕ)
    (ops : List (RpnOp Atom)) (st : RpnState) : RpnState :=
  ops.foldl (stepRpn n succ val) st

private lemma execRpn_append (n : ℕ) {Atom : Type v} (succ : Fin n → ℕ) (val : Atom → ℕ)
    (ops₁ ops₂ : List (RpnOp Atom)) (st : RpnState) :
    execRpn n succ val (ops₁ ++ ops₂) st = execRpn n succ val ops₂ (execRpn n succ val ops₁ st) :=
  List.foldl_append

/-- Exact cumulative word-operation count of executing `ops`. -/
@[expose]
def rpnProgramWordOps (n : ℕ) {Atom : Type v} (ops : List (RpnOp Atom)) : ℕ :=
  (ops.map (rpnOpWordCost n)).sum

private lemma execRpn_wordOps (n : ℕ) {Atom : Type v} (succ : Fin n → ℕ) (val : Atom → ℕ)
    (ops : List (RpnOp Atom)) (st : RpnState) :
    (execRpn n succ val ops st).wordOps = st.wordOps + rpnProgramWordOps n ops := by
  induction ops generalizing st with
  | nil => simp [execRpn, rpnProgramWordOps]
  | cons op rest ih =>
    have hStep : execRpn n succ val (op :: rest) st =
        execRpn n succ val rest (stepRpn n succ val st op) := rfl
    rw [hStep, ih]
    simp only [stepRpn, rpnProgramWordOps, List.map_cons, List.sum_cons]
    omega

/-- Functional correctness and peak-stack bound of the compiled RPN stack machine (`alg:scan`). -/
theorem execRpn_compile_spec (n : ℕ) {Atom : Type v} (succ : Fin n → ℕ) (val : Atom → ℕ)
    (φ : ModalFormula Atom) (st : RpnState) :
    (execRpn n succ val (compileRpn φ) st).stack =
      evalBitmask n succ val φ :: st.stack ∧
    (execRpn n succ val (compileRpn φ) st).peakStack ≤
      max st.peakStack (st.stack.length + φ.nodeCount) := by
  induction φ generalizing st with
  | top | bot | atom _ =>
    simp [compileRpn, execRpn, stepRpn, evalBitmask]
  | not φ ih | box φ ih | dia φ ih =>
    obtain ⟨hStk, hPeak⟩ := ih st
    set st1 := execRpn n succ val (compileRpn φ) st
    have hRun : ∀ op : RpnOp Atom,
        execRpn n succ val (compileRpn φ ++ [op]) st = stepRpn n succ val st1 op := by
      intro op; rw [execRpn_append]; rfl
    rw [compileRpn, hRun]
    simp only [stepRpn, hStk, evalBitmask, ModalFormula.nodeCount_not, ModalFormula.nodeCount_box,
      ModalFormula.nodeCount_dia, List.length_cons, true_and]
    refine max_le (hPeak.trans (max_le_max_left _ (by omega))) (le_max_of_le_right ?_)
    have := φ.nodeCount_pos; omega
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ =>
    obtain ⟨hStk1, hPeak1⟩ := ih₁ st
    set st1 := execRpn n succ val (compileRpn φ) st
    obtain ⟨hStk2, hPeak2⟩ := ih₂ st1
    set st2 := execRpn n succ val (compileRpn ψ) st1
    have hRun : ∀ op : RpnOp Atom,
        execRpn n succ val (compileRpn φ ++ compileRpn ψ ++ [op]) st =
          stepRpn n succ val st2 op := by
      intro op; rw [execRpn_append, execRpn_append]; rfl
    rw [compileRpn, hRun]
    simp only [stepRpn, hStk2, hStk1, evalBitmask, ModalFormula.nodeCount_and,
      ModalFormula.nodeCount_or, ModalFormula.nodeCount_imp, List.length_cons, true_and]
    have hLen1 : st1.stack.length = st.stack.length + 1 := by simp [hStk1]
    have hP1 : st1.peakStack ≤
        max st.peakStack (st.stack.length + (1 + φ.nodeCount + ψ.nodeCount)) :=
      hPeak1.trans (max_le_max_left _ (by omega))
    have hP2 : st2.peakStack ≤
        max st.peakStack (st.stack.length + (1 + φ.nodeCount + ψ.nodeCount)) :=
      hPeak2.trans (max_le hP1 (le_max_of_le_right (by rw [hLen1]; omega)))
    refine max_le hP2 (le_max_of_le_right ?_)
    have := φ.nodeCount_pos; omega

private lemma rpnProgramWordOps_append (n : ℕ) {Atom : Type v} (ops₁ ops₂ : List (RpnOp Atom)) :
    rpnProgramWordOps n (ops₁ ++ ops₂) = rpnProgramWordOps n ops₁ + rpnProgramWordOps n ops₂ := by
  simp [rpnProgramWordOps]

private lemma rpnProgramWordOps_singleton (n : ℕ) {Atom : Type v} (op : RpnOp Atom) :
    rpnProgramWordOps n [op] = rpnOpWordCost n op := by
  simp [rpnProgramWordOps]

/-- **Proposition 1, per-model bound (`prop:complexity`, `main.tex:316-319`)**:
Evaluating `φ` on one `n`-world model via the compiled RPN bitmask stack machine costs at most
`4 * (|φ| + d * n)` word operations (i.e., `O(|φ| + d * n)`) and at most `|φ|` stack words. -/
theorem eval_wordOps_bound (n : ℕ) {Atom : Type v} (succ : Fin n → ℕ) (val : Atom → ℕ)
    (φ : ModalFormula Atom) :
    let res := execRpn n succ val (compileRpn φ) ⟨[], 0, 0⟩
    res.stack = [evalBitmask n succ val φ] ∧
    res.wordOps ≤ 4 * (φ.nodeCount + φ.modalCount * n) ∧
    res.peakStack ≤ φ.nodeCount := by
  have hOps : rpnProgramWordOps n (compileRpn φ) ≤ 4 * (φ.nodeCount + φ.modalCount * n) := by
    induction φ with
    | top | bot | atom _ =>
      simp [compileRpn, rpnProgramWordOps, rpnOpWordCost]
    | not φ ih =>
      rw [compileRpn, rpnProgramWordOps_append, rpnProgramWordOps_singleton]
      simp only [rpnOpWordCost, ModalFormula.nodeCount_not, ModalFormula.modalCount_not]
      omega
    | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ =>
      rw [compileRpn, rpnProgramWordOps_append, rpnProgramWordOps_append,
        rpnProgramWordOps_singleton]
      simp only [rpnOpWordCost, ModalFormula.nodeCount_and, ModalFormula.nodeCount_or,
        ModalFormula.nodeCount_imp, ModalFormula.modalCount_and, ModalFormula.modalCount_or,
        ModalFormula.modalCount_imp]
      nlinarith
    | box φ ih | dia φ ih =>
      rw [compileRpn, rpnProgramWordOps_append, rpnProgramWordOps_singleton]
      simp only [rpnOpWordCost, ModalFormula.nodeCount_box, ModalFormula.nodeCount_dia,
        ModalFormula.modalCount_box, ModalFormula.modalCount_dia]
      nlinarith
  have hSpec := execRpn_compile_spec n succ val φ ⟨[], 0, 0⟩
  refine ⟨hSpec.1, ?_, ?_⟩
  · rw [execRpn_wordOps]; simpa using hOps
  · simpa using hSpec.2

/-! ### Valuation Enumeration & Fused Layer Scan (`alg:scan`, `prop:complexity`) -/

/-- Decode the `n`-bit valuation mask for variable `i : Fin k` directly from valuation loop
index `v ∈ {0, ..., 2^(k*n) - 1}` via shifts and masks (`main.tex:365, 378`). -/
@[expose]
def decodeValMask (n k : ℕ) (v : ℕ) (i : Fin k) : ℕ :=
  (v >>> (i.val * n)) &&& fullMask n

/-- Every decoded variable mask is strictly less than `2^n`. -/
theorem decodeValMask_lt_two_pow (n k : ℕ) (v : ℕ) (i : Fin k) :
    decodeValMask n k v i < 2 ^ n :=
  land_fullMask_lt_two_pow n _

/-- Encode a `k`-variable valuation mask tuple `val : Fin k → ℕ` (each `< 2^n`) into a single
valuation index `< 2^(k*n)`. -/
@[expose]
def encodeValIndex (n k : ℕ) (val : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, (val i &&& fullMask n) * 2 ^ (i.val * n)

private lemma encodeValIndex_lt (n k : ℕ) (val : Fin k → ℕ) :
    encodeValIndex n k val < 2 ^ (k * n) := by
  induction k with
  | zero => simp [encodeValIndex]
  | succ m ih =>
    simp only [encodeValIndex, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    have hprev : (∑ i : Fin m, (val i.castSucc &&& fullMask n) * 2 ^ (i.val * n)) <
        2 ^ (m * n) := ih (fun i => val i.castSucc)
    have hlast_mask : val (Fin.last m) &&& fullMask n ≤ 2 ^ n - 1 := by
      have hlt := land_fullMask_lt_two_pow n (val (Fin.last m))
      omega
    have hmul : (val (Fin.last m) &&& fullMask n) * 2 ^ (m * n) ≤
        (2 ^ n - 1) * 2 ^ (m * n) := Nat.mul_le_mul_right _ hlast_mask
    have hexp : 2 ^ ((m + 1) * n) = 2 ^ n * 2 ^ (m * n) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
    have hsub : (2 ^ n - 1) * 2 ^ (m * n) + 2 ^ (m * n) = 2 ^ n * 2 ^ (m * n) := by
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      zify [hpos]
      ring
    omega

private lemma testBit_encodeValIndex (n k : ℕ) (val : Fin k → ℕ) (i : Fin k) (j : ℕ) (hj : j < n) :
    (encodeValIndex n k val).testBit (i.val * n + j) = (val i).testBit j := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [encodeValIndex, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    set low := ∑ t : Fin m, (val t.castSucc &&& fullMask n) * 2 ^ (t.val * n)
    have hlow_lt : low < 2 ^ (m * n) := encodeValIndex_lt n m (fun t => val t.castSucc)
    rw [testBit_add_mul_two_pow hlow_lt]
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.val_last]
      have hnotlt : ¬(m * n + j < m * n) := by omega
      simp only [hnotlt, ↓reduceIte, Nat.add_sub_cancel_left, Nat.testBit_and, testBit_fullMask,
        decide_eq_true hj, Bool.and_true]
    · intro t
      simp only [Fin.val_castSucc]
      have hlt : t.val * n + j < m * n := by
        have ht : t.val + 1 ≤ m := t.isLt
        calc t.val * n + j < t.val * n + n := Nat.add_lt_add_left hj _
          _ = (t.val + 1) * n := by ring
          _ ≤ m * n := Nat.mul_le_mul_right n ht
      simp only [hlt, ↓reduceIte]
      exact ih (fun s => val s.castSucc) t

/-- `decodeValMask` is a left inverse to `encodeValIndex` for `< 2^n` valuation masks, so
iterating `v ∈ Fin (2^(k*n))` enumerates every `k`-variable valuation on `n` worlds. -/
theorem decodeValMask_encodeValIndex {n k : ℕ} {val : Fin k → ℕ} (hLt : ∀ i, val i < 2 ^ n)
    (i : Fin k) :
    decodeValMask n k (encodeValIndex n k val) i = val i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [decodeValMask, Nat.testBit_and, Nat.testBit_shiftRight, testBit_fullMask]
  by_cases hj : j < n
  · rw [decide_eq_true hj, Bool.and_true]
    exact testBit_encodeValIndex n k val i j hj
  · rw [decide_eq_false hj, Bool.and_false]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (hLt i)
      (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hj)))).symm

/-- Frame validity over `Fin k` atoms is decided exactly by sweeping `v : Fin (2^(k*n))`. -/
theorem frameValid_iff_forall_valIndex {n k : ℕ} (F : FinFrame n) [DecidableRel F.rel]
    (φ : ModalFormula (Fin k)) :
    FrameValid F φ ↔
      ∀ v : Fin (2 ^ (k * n)),
        evalBitmask n (succMask F) (decodeValMask n k v.val) φ = fullMask n := by
  rw [frameValid_iff_bitmask_full F φ]
  constructor
  · intro h v
    exact h (decodeValMask n k v.val) (decodeValMask_lt_two_pow n k v.val)
  · intro h val hLt
    have hIdx := h ⟨encodeValIndex n k val, encodeValIndex_lt n k val⟩
    have hFun : decodeValMask n k (encodeValIndex n k val) = val :=
      funext (decodeValMask_encodeValIndex hLt)
    simpa [hFun] using hIdx

/-- Output and resource accounting of scanning a list of `n`-world frames (`alg:scan`,
`prop:complexity`). -/
@[ext]
structure LayerScanResult (F : ℕ) : Type where
  /-- Total number of falsifying `(frame, valuation)` pairs (`fail[b]`). -/
  failCount : ℕ
  /-- First failing frame index in `Fin F`, or `none` (`first[b] = ∞`) if all pass. -/
  firstFail : Option (Fin F)
  /-- Cumulative primitive word operations executed across the scan. -/
  totalWordOps : ℕ
  /-- Words occupied by the resident frame table `|F| * n`. -/
  frameTableWords : ℕ
  /-- Peak stack words needed by the RPN evaluator. -/
  evalStackWords : ℕ

/-- Inner valuation loop of Algorithm 1 (`alg:scan`) for a single frame. -/
@[expose]
def scanFrameVals (n k : ℕ) (succ : Fin n → ℕ) (φ : ModalFormula (Fin k)) : ℕ × ℕ :=
  let prog := compileRpn φ
  let numVals := 2 ^ (k * n)
  let full := fullMask n
  (List.finRange numVals).foldl
    (fun (acc : ℕ × ℕ) (v : Fin numVals) =>
      let res := execRpn n succ (decodeValMask n k v.val) prog ⟨[], 0, 0⟩
      let mask := res.stack.headD 0
      let lf := if mask ≠ full then acc.1 + 1 else acc.1
      (lf, acc.2 + res.wordOps + 2))
    (0, 0)

/-- Single-step accumulator update of Algorithm 1 (`alg:scan`) for one frame index. -/
@[expose]
def stepFrameScan {n k F : ℕ} (frames : List (Fin n → ℕ)) (hF : frames.length = F)
    (φ : ModalFormula (Fin k)) (acc : ℕ × Option (Fin F) × ℕ) (idx : Fin F) :
    ℕ × Option (Fin F) × ℕ :=
  let (lf, ops) := scanFrameVals n k (frames.get (idx.cast hF.symm)) φ
  let newFirst := match acc.2.1 with
    | some i => some i
    | none => if lf > 0 then some idx else none
  (acc.1 + lf, newFirst, acc.2.2 + ops)

/-- Execute the single-formula scan of Algorithm 1 (`alg:scan`, `main.tex:353-375`) over a list
of `n`-world frame successor-mask arrays and all `2^(k*n)` valuations, without materializing any
valuation array or `(frame × valuation)` truth tensor. -/
@[expose]
def scanLayer (n k : ℕ) (frames : List (Fin n → ℕ)) (φ : ModalFormula (Fin k)) :
    LayerScanResult frames.length :=
  let folded :=
    (List.finRange frames.length).foldl (stepFrameScan frames rfl φ) (0, none, 0)
  { failCount := folded.1
    firstFail := folded.2.1
    totalWordOps := folded.2.2
    frameTableWords := frames.length * n
    evalStackWords := φ.nodeCount }

private lemma foldl_vals_spec {n k : ℕ} (succ : Fin n → ℕ) (φ : ModalFormula (Fin k))
    (vs : List (Fin (2 ^ (k * n)))) (init : ℕ × ℕ) :
    let out := vs.foldl
      (fun (acc : ℕ × ℕ) (v : Fin (2 ^ (k * n))) =>
        let res := execRpn n succ (decodeValMask n k v.val) (compileRpn φ) ⟨[], 0, 0⟩
        let mask := res.stack.headD 0
        let lf := if mask ≠ fullMask n then acc.1 + 1 else acc.1
        (lf, acc.2 + res.wordOps + 2))
      init
    out.1 = init.1 + (vs.countP fun v =>
      decide (evalBitmask n succ (decodeValMask n k v.val) φ ≠ fullMask n)) ∧
    out.2 ≤ init.2 + vs.length * (4 * (φ.nodeCount + φ.modalCount * n) + 2) := by
  induction vs generalizing init with
  | nil => simp
  | cons v rest ih =>
    simp only [List.foldl_cons, List.countP_cons, List.length_cons]
    have hEval := eval_wordOps_bound n succ (decodeValMask n k v.val) φ
    have hHead : (execRpn n succ (decodeValMask n k v.val) (compileRpn φ)
        ⟨[], 0, 0⟩).stack.headD 0 =
        evalBitmask n succ (decodeValMask n k v.val) φ := by
      rw [hEval.1]; rfl
    have hOps : (execRpn n succ (decodeValMask n k v.val) (compileRpn φ) ⟨[], 0, 0⟩).wordOps ≤
        4 * (φ.nodeCount + φ.modalCount * n) := hEval.2.1
    set nextInit : ℕ × ℕ :=
      (if (execRpn n succ (decodeValMask n k v.val) (compileRpn φ) ⟨[], 0, 0⟩).stack.headD 0 ≠
          fullMask n then init.1 + 1 else init.1,
       init.2 + (execRpn n succ (decodeValMask n k v.val) (compileRpn φ) ⟨[], 0, 0⟩).wordOps + 2)
    obtain ⟨h1, h2⟩ := ih nextInit
    refine ⟨?_, ?_⟩
    · rw [h1]
      dsimp only [nextInit]
      rw [hHead]
      by_cases hNe : evalBitmask n succ (decodeValMask n k v.val) φ ≠ fullMask n
      · simp [hNe]; omega
      · simp [hNe]
    · refine h2.trans ?_
      dsimp only [nextInit]
      have hMul : (rest.length + 1) * (4 * (φ.nodeCount + φ.modalCount * n) + 2) =
          rest.length * (4 * (φ.nodeCount + φ.modalCount * n) + 2) +
            (4 * (φ.nodeCount + φ.modalCount * n) + 2) := by ring
      omega

private lemma scanFrameVals_spec {n k : ℕ} (succ : Fin n → ℕ) (φ : ModalFormula (Fin k)) :
    (scanFrameVals n k succ φ).1 =
      ((List.finRange (2 ^ (k * n))).countP fun v =>
        decide (evalBitmask n succ (decodeValMask n k v.val) φ ≠ fullMask n)) ∧
    (scanFrameVals n k succ φ).2 ≤
      2 ^ (k * n) * (4 * (φ.nodeCount + φ.modalCount * n) + 2) := by
  have h := foldl_vals_spec succ φ (List.finRange (2 ^ (k * n))) (0, 0)
  simpa [scanFrameVals] using h

private lemma foldl_stepFrameScan_some_pres {n k : ℕ} (frames : List (Fin n → ℕ))
    (φ : ModalFormula (Fin k)) (l : List (Fin frames.length))
    (a b : ℕ) (s : Fin frames.length) :
    (l.foldl (stepFrameScan frames rfl φ) (a, some s, b)).2.1 = some s := by
  induction l generalizing a b with
  | nil => rfl
  | cons _ tl ih => exact ih _ _

private lemma foldl_frames_spec {n k : ℕ} (frames : List (Fin n → ℕ)) (φ : ModalFormula (Fin k))
    (idxs : List (Fin frames.length))
    (hPair : idxs.Pairwise (fun a b => a.val < b.val))
    (init : ℕ × Option (Fin frames.length) × ℕ) :
    let out := idxs.foldl (stepFrameScan frames rfl φ) init
    out.1 = init.1 + (idxs.map fun idx => (scanFrameVals n k (frames.get idx) φ).1).sum ∧
    out.2.2 ≤ init.2.2 + idxs.length *
      (2 ^ (k * n) * (4 * (φ.nodeCount + φ.modalCount * n) + 2)) ∧
    (init.2.1 = none →
      (out.2.1 = none ↔ ∀ idx ∈ idxs, (scanFrameVals n k (frames.get idx) φ).1 = 0) ∧
      (∀ i, out.2.1 = some i → i ∈ idxs ∧ 0 < (scanFrameVals n k (frames.get i) φ).1 ∧
        ∀ j ∈ idxs, j.val < i.val → (scanFrameVals n k (frames.get j) φ).1 = 0)) := by
  induction idxs generalizing init with
  | nil =>
    refine ⟨by simp, by simp, fun hNone => ?_⟩
    simp [hNone]
  | cons idx rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons]
    obtain ⟨hIdxLt, hRestPair⟩ := List.pairwise_cons.mp hPair
    have hPFOps := (scanFrameVals_spec (frames.get idx) φ).2
    have hStepEq : stepFrameScan frames rfl φ init idx =
        (init.1 + (scanFrameVals n k (frames.get idx) φ).1,
         match init.2.1 with
         | some i => some i
         | none => if (scanFrameVals n k (frames.get idx) φ).1 > 0 then some idx else none,
         init.2.2 + (scanFrameVals n k (frames.get idx) φ).2) := by
      simp only [stepFrameScan, Fin.cast_refl, id_eq]; cases init.2.1 <;> rfl
    obtain ⟨hSum, hOps, hFirst⟩ := ih hRestPair (stepFrameScan frames rfl φ init idx)
    refine ⟨?_, ?_, ?_⟩
    · rw [hSum, hStepEq]; dsimp only; omega
    · refine hOps.trans ?_
      rw [hStepEq]; dsimp only
      have hMul : (rest.length + 1) * (2 ^ (k * n) * (4 * (φ.nodeCount + φ.modalCount * n) + 2)) =
          rest.length * (2 ^ (k * n) * (4 * (φ.nodeCount + φ.modalCount * n) + 2)) +
            2 ^ (k * n) * (4 * (φ.nodeCount + φ.modalCount * n) + 2) := by ring
      omega
    · intro hInitNone
      by_cases hPos : (scanFrameVals n k (frames.get idx) φ).1 > 0
      · have hStepSome : stepFrameScan frames rfl φ init idx =
            (init.1 + (scanFrameVals n k (frames.get idx) φ).1, some idx,
             init.2.2 + (scanFrameVals n k (frames.get idx) φ).2) := by
          rw [hStepEq, hInitNone]
          simp only [hPos, ↓reduceIte]
        rw [hStepSome, foldl_stepFrameScan_some_pres]
        refine ⟨⟨fun h => absurd h (Option.some_ne_none idx),
          fun hAll => absurd (hAll idx List.mem_cons_self) (Nat.ne_of_gt hPos)⟩, ?_⟩
        intro i hi
        have hEq : i = idx := (Option.some.inj hi).symm
        subst hEq
        refine ⟨List.mem_cons_self, hPos, fun j hj hlt => ?_⟩
        rcases List.mem_cons.mp hj with rfl | hjRest
        · exact absurd hlt (lt_irrefl _)
        · exact absurd (hIdxLt j hjRest) (Nat.not_lt.mpr (le_of_lt hlt))
      · have hZero : (scanFrameVals n k (frames.get idx) φ).1 = 0 := by omega
        have hNextNone : (stepFrameScan frames rfl φ init idx).2.1 = none := by
          rw [hStepEq, hInitNone]
          simp only [hPos, ↓reduceIte]
        obtain ⟨hNoneIff, hSomeSpec⟩ := hFirst hNextNone
        refine ⟨?_, ?_⟩
        · rw [hNoneIff]
          constructor
          · intro hAll j hj
            rcases List.mem_cons.mp hj with rfl | hjRest
            · exact hZero
            · exact hAll j hjRest
          · intro hAll j hj
            exact hAll j (List.mem_cons_of_mem idx hj)
        · intro i hi
          obtain ⟨hiRest, hiPos, hiMin⟩ := hSomeSpec i hi
          refine ⟨List.mem_cons_of_mem idx hiRest, hiPos, fun j hj hlt => ?_⟩
          rcases List.mem_cons.mp hj with rfl | hjRest
          · exact hZero
          · exact hiMin j hjRest hlt

private lemma nat_list_sum_eq_zero_iff (l : List ℕ) : l.sum = 0 ↔ ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.sum_cons, Nat.add_eq_zero_iff, ih, List.mem_cons, forall_eq_or_imp]

private lemma pairwise_finRange_lt (m : ℕ) :
    (List.finRange m).Pairwise (fun a b => a.val < b.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_finRange]
  exact hij

/-- Clean functional correctness & **Proposition 1 (Complexity, `prop:complexity`,
`main.tex:316-332`)** for the fused scan (`alg:scan`):
1. `failCount = 0` iff every frame in `frames` validates `φ`.
2. `firstFail = some idx` iff `idx` is the minimum index of a failing frame in `frames`.
3. Total word operations are bounded by `6 * |F| * 2^(k*n) * (|φ| + d * n)`, i.e.,
   `O(|F| * 2^(k*n) * (|φ| + d * n))`.
4. Resident frame-table memory is `|F| * n` words and evaluation stack memory is `|φ|` words
   (independent of `2^(k*n)`; no `(frame × valuation)` truth tensor is allocated). -/
theorem scanLayer_correct_and_complexity {n k : ℕ} (frames : List (FinFrame n))
    [∀ F : FinFrame n, DecidableRel F.rel] (φ : ModalFormula (Fin k)) :
    let masks := frames.map (fun F => succMask F)
    let res := scanLayer n k masks φ
    (res.failCount = 0 ↔ ∀ F ∈ frames, FrameValid F φ) ∧
    (res.firstFail = none ↔ ∀ F ∈ frames, FrameValid F φ) ∧
    (∀ i : Fin masks.length, res.firstFail = some i →
      ¬FrameValid (frames.get (i.cast (List.length_map _))) φ ∧
      ∀ j : Fin masks.length, j.val < i.val →
        FrameValid (frames.get (j.cast (List.length_map _))) φ) ∧
    res.totalWordOps ≤ 6 * (frames.length * 2 ^ (k * n) * (φ.nodeCount + φ.modalCount * n)) ∧
    res.frameTableWords = frames.length * n ∧
    res.evalStackWords = φ.nodeCount := by
  intro masks res
  have hLen : masks.length = frames.length := List.length_map _
  have hFrameValid : ∀ idx : Fin masks.length,
      (scanFrameVals n k (masks.get idx) φ).1 = 0 ↔
      FrameValid (frames.get (idx.cast hLen)) φ := by
    intro idx
    rw [(scanFrameVals_spec (masks.get idx) φ).1, List.countP_eq_zero]
    have hGet : masks.get idx = succMask (frames.get (idx.cast hLen)) := by
      simp [masks]
    rw [hGet, frameValid_iff_forall_valIndex]
    constructor
    · intro h v
      by_contra hNe
      exact h v (List.mem_finRange v) (decide_eq_true hNe)
    · intro h v _ hNe
      exact (of_decide_eq_true hNe) (h v)
  obtain ⟨hSum, hOps, hFirstFn⟩ :=
    foldl_frames_spec masks φ (List.finRange masks.length) (pairwise_finRange_lt _) (0, none, 0)
  obtain ⟨hNoneIff, hSomeSpec⟩ := hFirstFn rfl
  have hFailZero : res.failCount = 0 ↔ ∀ F ∈ frames, FrameValid F φ := by
    dsimp only [res, scanLayer]
    rw [hSum, zero_add, nat_list_sum_eq_zero_iff]
    constructor
    · intro h F hF
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hF
      have hj := h _ (List.mem_map_of_mem (List.mem_finRange (j.cast hLen.symm)))
      rw [hFrameValid] at hj
      simpa using hj
    · intro h x hx
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hx
      rw [hFrameValid]
      exact h _ (List.get_mem frames _)
  have hFirstNone : res.firstFail = none ↔ ∀ F ∈ frames, FrameValid F φ := by
    dsimp only [res, scanLayer]
    rw [hNoneIff]
    constructor
    · intro h F hF
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hF
      have hj := h (j.cast hLen.symm) (List.mem_finRange _)
      rw [hFrameValid] at hj
      simpa using hj
    · intro h idx _
      rw [hFrameValid]
      exact h _ (List.get_mem frames _)
  refine ⟨hFailZero, hFirstNone, ?_, ?_, ?_, rfl⟩
  · intro i hi
    obtain ⟨_, hPos, hMin⟩ := hSomeSpec i hi
    refine ⟨?_, ?_⟩
    · intro hVal
      have := (hFrameValid i).mpr hVal
      omega
    · intro j hlt
      have hZero := hMin j (List.mem_finRange j) hlt
      exact (hFrameValid j).mp hZero
  · have hPosNode : 1 ≤ φ.nodeCount := φ.nodeCount_pos
    have hBound : 4 * (φ.nodeCount + φ.modalCount * n) + 2 ≤
        6 * (φ.nodeCount + φ.modalCount * n) := by omega
    calc res.totalWordOps
        ≤ 0 + (List.finRange masks.length).length *
            (2 ^ (k * n) * (4 * (φ.nodeCount + φ.modalCount * n) + 2)) := hOps
      _ = frames.length * (2 ^ (k * n) * (4 * (φ.nodeCount + φ.modalCount * n) + 2)) := by
            simp [hLen]
      _ ≤ frames.length * (2 ^ (k * n) * (6 * (φ.nodeCount + φ.modalCount * n))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hBound)
      _ = 6 * (frames.length * 2 ^ (k * n) * (φ.nodeCount + φ.modalCount * n)) := by ring
  · simp [res, scanLayer, hLen]

end Papers.arxiv_2606_15437
