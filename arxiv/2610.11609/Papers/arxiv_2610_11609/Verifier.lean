module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Ota, Takayuki Osa, Tatsuya Harada,
   "Three Improved Lower Bounds for Binary Error-Correcting Codes", arXiv:2610.11609 (v1),
   https://arxiv.org/abs/2610.11609. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Popcount
public import Papers.arxiv_2610_11609.Basic

/-!
# MSB-First Integer Word Encoding and Kernel-Verified Exhaustive Code Checker

This module formalizes the binary word representation and exhaustive pairwise-distance verifier
from Section 4 of Kazuki Ota, Takayuki Osa, and Tatsuya Harada,
*Three Improved Lower Bounds for Binary Error-Correcting Codes* (`arXiv:2610.11609v1`):

1. **MSB-first integer representation of $n$-bit words**: `wordToBits` decodes a nonnegative
   integer $w < 2^n$ into `{0, 1}^n` (`Fin n → Fin 2`) with most significant bit first;
   `bitsToWord` is its two-sided inverse; and `hammingDist_wordToBits` identifies
   `hammingDist (wordToBits n x) (wordToBits n y)` with `Nat.bitHammingDist x y`.
2. **Fast kernel-computable popcount and exhaustive pairwise verifier**: `fastPopcount28` computes
   the Hamming weight of 28-bit words via 4-bit nibble lookup and agrees with `Nat.popcount` on
   all $x < 2^{28}$; `verifyWordList` checks length, distinctness, $n$-bit range, and all
   $\binom{M}{2}$ pairwise Hamming distances; and `verifyWordList_sound` proves that any passing
   word list yields a binary $(n, M, d)$ code and the bound $M \le A_2(n, d)$.

## Main declarations

* `Papers.arxiv_2610_11609.wordToBits`, `Papers.arxiv_2610_11609.wordToBits_apply`,
  `Papers.arxiv_2610_11609.bitsToWord`, `Papers.arxiv_2610_11609.bitsToWord_apply`,
  `Papers.arxiv_2610_11609.wordToBits_bitsToWord`,
  `Papers.arxiv_2610_11609.bitsToWord_wordToBits`,
  `Papers.arxiv_2610_11609.hammingDist_wordToBits`,
  `Papers.arxiv_2610_11609.wordToBits_injOn`.
* `Papers.arxiv_2610_11609.fastPopcount28`,
  `Papers.arxiv_2610_11609.fastPopcount28_eq_popcount`,
  `Papers.arxiv_2610_11609.verifyWordList`,
  `Papers.arxiv_2610_11609.verifyWordList_sound`.

## Source correspondence

* `code_arxiv.tex` (`arXiv:2610.11609v1`, Section 4, lines 200–214):
  * Integer-to-binary word convention: `wordToBits`, `bitsToWord`, `wordToBits_bitsToWord`,
    `bitsToWord_wordToBits`, `hammingDist_wordToBits`.
  * Exhaustive verification routine `check(words, n, M, d)`: `verifyWordList`,
    `verifyWordList_sound`.
-/

public section

namespace Papers.arxiv_2610_11609

open Finset

/-! ### 1. MSB-first $n$-bit word representation -/

/-- Decodes a natural number `w` into an `n`-bit binary word (`Fin n → Fin 2`) with the most
significant bit at index `0` and least significant bit at index `n - 1`. -/
@[expose] def wordToBits (n w : ℕ) (i : Fin n) : Fin 2 :=
  if w.testBit (n - 1 - i.val) then 1 else 0

/-- Evaluation of `wordToBits` at coordinate `i`. -/
@[simp]
theorem wordToBits_apply (n w : ℕ) (i : Fin n) :
    wordToBits n w i = if w.testBit (n - 1 - i.val) then 1 else 0 := rfl

/-- Encodes an `n`-bit binary word `x : Fin n → Fin 2` as a natural number with most significant
bit first. -/
@[expose] def bitsToWord (n : ℕ) (x : Fin n → Fin 2) : ℕ :=
  ∑ i : Fin n, (x i).val * 2 ^ (n - 1 - i.val)

/-- Definitional expansion of `bitsToWord`. -/
theorem bitsToWord_apply (n : ℕ) (x : Fin n → Fin 2) :
    bitsToWord n x = ∑ i : Fin n, (x i).val * 2 ^ (n - 1 - i.val) := rfl

private lemma bitsToWord_succ (n : ℕ) (x : Fin (n + 1) → Fin 2) :
    bitsToWord (n + 1) x = (x 0).val * 2 ^ n + bitsToWord n (Fin.tail x) := by
  simp only [bitsToWord, Fin.sum_univ_succ, Fin.val_zero, Nat.add_sub_cancel, tsub_zero,
    Fin.val_succ, Fin.tail]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  omega

private lemma bitsToWord_lt_two_pow (n : ℕ) (x : Fin n → Fin 2) :
    bitsToWord n x < 2 ^ n := by
  induction n with
  | zero => simp [bitsToWord]
  | succ n ih =>
    rw [bitsToWord_succ, pow_succ']
    have h0 : (x 0).val ≤ 1 := by omega
    have hm : (x 0).val * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) h0
    have htail := ih (Fin.tail x)
    omega

private lemma testBit_bitsToWord (n : ℕ) (x : Fin n → Fin 2) (k : ℕ) :
    (bitsToWord n x).testBit k =
      if hk : k < n then decide (x ⟨n - 1 - k, by omega⟩ = 1) else false := by
  induction n generalizing k with
  | zero => simp [bitsToWord]
  | succ n ih =>
    rw [bitsToWord_succ]
    have htail_lt : bitsToWord n (Fin.tail x) < 2 ^ n := bitsToWord_lt_two_pow n (Fin.tail x)
    rcases Nat.lt_or_ge (x 0).val 1 with h0 | h1
    · have hv0 : (x 0).val = 0 := by omega
      have hx0 : x 0 = 0 := Fin.ext hv0
      rw [hv0, zero_mul, zero_add, ih]
      split_ifs with hkn hk1 hk2
      · dsimp [Fin.tail]
        congr 3
        refine Fin.ext ?_
        dsimp
        omega
      · exfalso
        omega
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk2) with hkeq | hlt
        · have hidx : (⟨n + 1 - 1 - k, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by dsimp; omega)
          rw [hidx, hx0]
          simp
        · exact absurd hlt hkn
      · rfl
    · have hv1 : (x 0).val = 1 := by omega
      have hx1 : x 0 = 1 := Fin.ext hv1
      have hpow1 : 2 ^ n + bitsToWord n (Fin.tail x) = 2 ^ n * 1 + bitsToWord n (Fin.tail x) := by
        rw [Nat.mul_one]
      rw [hv1, one_mul, hpow1, Nat.two_pow_add_eq_or_of_lt (by simpa using htail_lt),
        Nat.testBit_or, Nat.mul_one, Nat.testBit_two_pow, ih]
      split_ifs with hkn hk1 hk2
      · have hne : n ≠ k := by omega
        simp only [hne, decide_false, Bool.false_or]
        dsimp [Fin.tail]
        congr 3
        refine Fin.ext ?_
        dsimp
        omega
      · exfalso
        omega
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk2) with hkeq | hlt
        · have hidx : (⟨n + 1 - 1 - k, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by dsimp; omega)
          rw [hidx, hx1]
          simp [hkeq]
        · exact absurd hlt hkn
      · have hne : n ≠ k := by omega
        simp [hne]

/-- Encoding a binary word via `bitsToWord` and decoding via `wordToBits` recovers the word. -/
@[simp]
theorem wordToBits_bitsToWord (n : ℕ) (x : Fin n → Fin 2) :
    wordToBits n (bitsToWord n x) = x := by
  funext i
  have hi : n - 1 - i.val < n := by omega
  simp only [wordToBits_apply, testBit_bitsToWord, hi, ↓reduceDIte]
  have hidx : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  rw [hidx]
  have hxi : x i = 0 ∨ x i = 1 := by
    generalize x i = v
    fin_cases v <;> simp
  rcases hxi with h | h <;> simp [h]

/-- Decoding an integer `w < 2 ^ n` via `wordToBits` and re-encoding via `bitsToWord` recovers
`w`. -/
theorem bitsToWord_wordToBits {n w : ℕ} (hw : w < 2 ^ n) :
    bitsToWord n (wordToBits n w) = w := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_bitsToWord]
  split_ifs with hk
  · rw [wordToBits_apply]
    have hidx : n - 1 - (n - 1 - k) = k := by omega
    rw [hidx]
    cases w.testBit k <;> simp
  · have hge : n ≤ k := by omega
    have hlt2 : w < 2 ^ k := lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) hge)
    rw [Nat.testBit_lt_two_pow hlt2]

/-- For `n`-bit words `x, y < 2 ^ n`, the Hamming distance between `wordToBits n x` and
`wordToBits n y` coincides with `Nat.bitHammingDist x y`. -/
theorem hammingDist_wordToBits {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    hammingDist (wordToBits n x) (wordToBits n y) = Nat.bitHammingDist x y := by
  rw [Nat.bitHammingDist_def, Nat.popcount_eq_card_filter_range]
  have hxor : x ^^^ y < 2 ^ n := Nat.xor_lt_two_pow hx hy
  have hrange :
      ((Finset.range (x ^^^ y)).filter fun k ↦ (x ^^^ y).testBit k = true) =
        (Finset.range n).filter fun k ↦ (x ^^^ y).testBit k = true := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hk⟩
      refine ⟨?_, hk⟩
      by_contra hkn
      have hge : n ≤ k := by omega
      have hlt : x ^^^ y < 2 ^ k := lt_of_lt_of_le hxor (Nat.pow_le_pow_right (by omega) hge)
      rw [Nat.testBit_lt_two_pow hlt] at hk
      exact Bool.false_ne_true hk
    · rintro ⟨_, hk⟩
      refine ⟨?_, hk⟩
      by_contra hkz
      have hge : x ^^^ y ≤ k := by omega
      rw [Nat.testBit_eq_false_of_lt (lt_of_le_of_lt hge (Nat.lt_two_pow_self))] at hk
      exact Bool.false_ne_true hk
  rw [hrange, hammingDist]
  refine Finset.card_bij (fun i _ ↦ n - 1 - i.val) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi
    rw [wordToBits_apply, wordToBits_apply] at hi
    rw [Finset.mem_filter, Finset.mem_range, Nat.testBit_xor]
    refine ⟨by omega, ?_⟩
    have hne := hi.2
    cases hbx : x.testBit (n - 1 - i.val) <;> cases hby : y.testBit (n - 1 - i.val) <;>
      simp_all
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by omega)
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range, Nat.testBit_xor] at hk
    refine ⟨⟨n - 1 - k, by omega⟩, ?_, by dsimp; omega⟩
    rw [Finset.mem_filter, wordToBits_apply, wordToBits_apply]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hidx : n - 1 - (n - 1 - k) = k := by omega
    rw [hidx]
    have hxor_k := hk.2
    cases hbx : x.testBit k <;> cases hby : y.testBit k <;> simp_all

/-- The decoding map `wordToBits n` is injective on `{w : ℕ | w < 2 ^ n}`. -/
theorem wordToBits_injOn (n : ℕ) : Set.InjOn (wordToBits n) {w : ℕ | w < 2 ^ n} := by
  intro x hx y hy hxy
  have hd : hammingDist (wordToBits n x) (wordToBits n y) = 0 := by
    rw [hxy, hammingDist_self]
  rw [hammingDist_wordToBits hx hy, Nat.bitHammingDist_eq_zero_iff] at hd
  exact hd

/-! ### 2. Fast kernel-computable popcount and exhaustive pairwise verifier -/

/-- Population count of a 4-bit nibble `b &&& 15`. -/
@[expose] def nibblePopcount (b : ℕ) : ℕ :=
  match b &&& 15 with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | 5 => 2
  | 6 => 2
  | 7 => 3
  | 8 => 1
  | 9 => 2
  | 10 => 2
  | 11 => 3
  | 12 => 2
  | 13 => 3
  | 14 => 3
  | _ => 4

private lemma nibblePopcount_eq_popcount {b : ℕ} (hb : b < 16) :
    nibblePopcount b = b.popcount := by
  have h_all : ∀ k ∈ List.range 16, nibblePopcount k = k.bitIndices.length := by decide
  rw [Nat.popcount_eq_length_bitIndices]
  exact h_all b (List.mem_range.mpr hb)

/-- Computable binary Hamming weight for natural numbers `x < 2 ^ 28`, summing seven 4-bit
nibbles. -/
@[expose] def fastPopcount28 (x : ℕ) : ℕ :=
  nibblePopcount x +
    nibblePopcount (x >>> 4) +
    nibblePopcount (x >>> 8) +
    nibblePopcount (x >>> 12) +
    nibblePopcount (x >>> 16) +
    nibblePopcount (x >>> 20) +
    nibblePopcount (x >>> 24)

private lemma popcount_eq_low_add_shift_four (x : ℕ) :
    x.popcount = (x &&& 15).popcount + (x >>> 4).popcount := by
  have h15 : 15 = 2 ^ 4 - 1 := rfl
  have h0 : x = (x &&& 15) + 2 ^ 4 * (x >>> 4) := by
    rw [h15, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    exact (Nat.mod_add_div x (2 ^ 4)).symm
  have hdisj : (x &&& 15) &&& (2 ^ 4 * (x >>> 4)) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit, mul_comm, Nat.testBit_mul_two_pow]
    by_cases hk : k < 4
    · simp [hk]
    · have hlt : x &&& 15 < 2 ^ 4 := by
        rw [h15, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_lt x (by decide)
      have hltk : x &&& 15 < 2 ^ k :=
        lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow hltk]
      simp
  conv_lhs => rw [h0]
  rw [Nat.popcount_add_eq_iff_land_eq_zero.mpr hdisj, Nat.popcount_two_pow_mul]

private lemma nibblePopcount_eq_and_popcount (x : ℕ) :
    nibblePopcount x = (x &&& 15).popcount := by
  have hlt : x &&& 15 < 16 := by
    have h15 : 15 = 2 ^ 4 - 1 := rfl
    rw [h15, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt x (by decide)
  have h1 : nibblePopcount x = nibblePopcount (x &&& 15) := by
    simp [nibblePopcount, Nat.and_assoc]
  rw [h1, nibblePopcount_eq_popcount hlt]

/-- On all `x < 2 ^ 28`, `fastPopcount28 x` equals `x.popcount`. -/
theorem fastPopcount28_eq_popcount {x : ℕ} (hx : x < 2 ^ 28) :
    fastPopcount28 x = x.popcount := by
  have hs1 := popcount_eq_low_add_shift_four x
  have hs2 := popcount_eq_low_add_shift_four (x >>> 4)
  have hs3 := popcount_eq_low_add_shift_four (x >>> 8)
  have hs4 := popcount_eq_low_add_shift_four (x >>> 12)
  have hs5 := popcount_eq_low_add_shift_four (x >>> 16)
  have hs6 := popcount_eq_low_add_shift_four (x >>> 20)
  have hs7 := popcount_eq_low_add_shift_four (x >>> 24)
  rw [← Nat.shiftRight_add] at hs2 hs3 hs4 hs5 hs6 hs7
  simp only [Nat.reduceAdd] at hs2 hs3 hs4 hs5 hs6 hs7
  have hzero : x >>> 28 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hx
  rw [hzero, Nat.popcount_zero, add_zero] at hs7
  simp only [fastPopcount28, nibblePopcount_eq_and_popcount]
  omega

/-- Checks that `p` holds for all elements of `xs` via structurally recursive binary splitting
of depth `fuel`, ensuring native Lean kernel reduction with $O(\mathrm{fuel})$ call depth. -/
@[expose] def treeAllFuel {α : Type*} (p : α → Bool) : ℕ → List α → Bool
  | 0, xs => xs.all p
  | _ + 1, [] => true
  | _ + 1, [x] => p x
  | k + 1, xs =>
    let half := xs.length / 2
    treeAllFuel p k (xs.take half) && treeAllFuel p k (xs.drop half)

/-- Balanced binary splitting `treeAllFuel` agrees with `List.all`. -/
theorem treeAllFuel_eq_all {α : Type*} (p : α → Bool) (fuel : ℕ) (xs : List α) :
    treeAllFuel p fuel xs = xs.all p := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons x tl =>
      cases tl with
      | nil => simp [treeAllFuel]
      | cons y zs =>
        let xs := x :: y :: zs
        have h1 : treeAllFuel p k (xs.take (xs.length / 2)) =
            (xs.take (xs.length / 2)).all p := ih _
        have h2 : treeAllFuel p k (xs.drop (xs.length / 2)) =
            (xs.drop (xs.length / 2)).all p := ih _
        change (treeAllFuel p k (xs.take (xs.length / 2)) &&
          treeAllFuel p k (xs.drop (xs.length / 2))) = xs.all p
        rw [h1, h2, ← List.all_append, List.take_append_drop]

/-- Checks that every pair `(a, b)` with `a ∈ left` and `b ∈ right` has fast Hamming distance
at least `d`, using structurally recursive binary splitting of depth `fuel`. -/
@[expose] def checkCrossDistFuel (d fuel : ℕ) (left right : List ℕ) : Bool :=
  treeAllFuel
    (fun a ↦ treeAllFuel (fun b ↦ decide (d ≤ fastPopcount28 (a ^^^ b))) fuel right)
    fuel left

/-- Soundness of `checkCrossDistFuel`: any two lists passing `checkCrossDistFuel d fuel left right`
satisfy `d ≤ fastPopcount28 (a ^^^ b)` for all `a ∈ left` and `b ∈ right`. -/
theorem checkCrossDistFuel_sound {d fuel : ℕ} {left right : List ℕ}
    (h : checkCrossDistFuel d fuel left right = true) :
    ∀ a ∈ left, ∀ b ∈ right, d ≤ fastPopcount28 (a ^^^ b) := by
  simp only [checkCrossDistFuel, treeAllFuel_eq_all, List.all_eq_true] at h
  intro a ha b hb
  exact decide_eq_true_eq.mp (h a ha b hb)

/-- Combines pairwise distance certificates for `left`, `right`, and all cross pairs
`left × right` into a single `List.Pairwise` certificate for `left ++ right`. -/
theorem pairwise_append_of_cross {d : ℕ} {left right : List ℕ}
    (hleft : left.Pairwise (fun x y ↦ d ≤ fastPopcount28 (x ^^^ y)))
    (hright : right.Pairwise (fun x y ↦ d ≤ fastPopcount28 (x ^^^ y)))
    (hcross : ∀ a ∈ left, ∀ b ∈ right, d ≤ fastPopcount28 (a ^^^ b)) :
    (left ++ right).Pairwise (fun x y ↦ d ≤ fastPopcount28 (x ^^^ y)) :=
  List.pairwise_append.mpr ⟨hleft, hright, hcross⟩

/-- Checks that every unordered pair of distinct-position entries in `xs` has fast Hamming
distance at least `d`, using structurally recursive binary splitting of depth `fuel`. -/
@[expose] def checkAllPairsDistFuel (d : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | _ + 1, [_] => true
  | k + 1, xs =>
    let half := xs.length / 2
    let left := xs.take half
    let right := xs.drop half
    checkAllPairsDistFuel d k left &&
      checkAllPairsDistFuel d k right &&
      checkCrossDistFuel d 8 left right

/-- Exhaustive verifier matching Section 4 of `arXiv:2610.11609v1`: verifies that `words` has
length `M`, consists of `M` pairwise distinct integers strictly below `2 ^ n`, and every
unordered pair has fast binary Hamming distance at least `d`. -/
@[expose] def verifyWordList (n M d : ℕ) (words : List ℕ) : Bool :=
  decide (words.length = M) &&
    treeAllFuel (fun w ↦ decide (w < 2 ^ n)) 8 words &&
    checkAllPairsDistFuel d 8 words

/-- Soundness of `checkAllPairsDistFuel`: any list passing `checkAllPairsDistFuel d fuel xs`
has pairwise fast Hamming distance at least `d`. -/
theorem checkAllPairsDistFuel_sound {d fuel : ℕ} (xs : List ℕ)
    (h : checkAllPairsDistFuel d fuel xs = true) :
    xs.Pairwise (fun x y ↦ d ≤ fastPopcount28 (x ^^^ y)) := by
  induction fuel generalizing xs with
  | zero => simp [checkAllPairsDistFuel] at h
  | succ k ih =>
    cases xs with
    | nil => exact List.Pairwise.nil
    | cons x tl =>
      cases tl with
      | nil => exact List.pairwise_singleton _ _
      | cons y zs =>
        let xs := x :: y :: zs
        change (checkAllPairsDistFuel d k (xs.take (xs.length / 2)) &&
          checkAllPairsDistFuel d k (xs.drop (xs.length / 2)) &&
          checkCrossDistFuel d 8 (xs.take (xs.length / 2))
            (xs.drop (xs.length / 2))) = true at h
        rw [Bool.and_eq_true, Bool.and_eq_true] at h
        obtain ⟨⟨hleft, hright⟩, hcross⟩ := h
        rw [← List.take_append_drop ((x :: y :: zs).length / 2) (x :: y :: zs)]
        exact pairwise_append_of_cross (ih _ hleft) (ih _ hright)
          (checkCrossDistFuel_sound hcross)

private lemma nodup_of_pairwise_pos_dist {d : ℕ} (hd : 1 ≤ d) {xs : List ℕ}
    (hpw : xs.Pairwise (fun x y ↦ d ≤ fastPopcount28 (x ^^^ y))) :
    xs.Nodup := by
  induction hpw with
  | nil => exact List.nodup_nil
  | @cons a l hhead htail ih =>
    refine List.nodup_cons.mpr ⟨fun ha ↦ ?_, ih⟩
    have hle := hhead a ha
    have h0 : fastPopcount28 (0 : ℕ) = 0 := by decide
    rw [Nat.xor_self, h0] at hle
    omega

private lemma pairwise_symm_forall {α : Type*} {R : α → α → Prop}
    (hsymm : ∀ x y, R x y → R y x) {xs : List α} (hpw : xs.Pairwise R) :
    ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → R x y := by
  induction hpw with
  | nil => intro x hx; simp at hx
  | @cons a l hhead htail ih =>
    intro x hx y hy hxy
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact (hxy rfl).elim
      · exact hhead y hy'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact hsymm y x (hhead x hx')
      · exact ih x hx' y hy' hxy

/-- Soundness of pairwise distance verification from an explicit `List.Pairwise` certificate:
for `n ≤ 28` and `1 ≤ d`, any word list of length `M` bounded below `2 ^ n` whose pairs satisfy
`d ≤ fastPopcount28 (x ^^^ y)` decodes to a binary `(n, M, d)` code and yields
$M \le A_2(n, d)$. -/
theorem verifyWordList_of_pairwise {n M d : ℕ} (hn : n ≤ 28) (hd : 1 ≤ d) {words : List ℕ}
    (hlen : words.length = M) (hbound : ∀ w ∈ words, w < 2 ^ n)
    (hpw : words.Pairwise (fun x y ↦ d ≤ fastPopcount28 (x ^^^ y))) :
    IsBinaryCode n M d (words.map (wordToBits n)).toFinset ∧
      M ≤ TauCeti.maxHammingCodeCard 2 n d := by
  have hnodup : words.Nodup := nodup_of_pairwise_pos_dist hd hpw
  have hmap_nodup : (words.map (wordToBits n)).Nodup := by
    refine hnodup.map_on ?_
    intro x hx y hy hxy
    exact wordToBits_injOn n (hbound x hx) (hbound y hy) hxy
  let S : Finset (Fin n → Fin 2) := (words.map (wordToBits n)).toFinset
  have hcard : S.card = M := by
    rw [List.toFinset_card_of_nodup hmap_nodup, List.length_map, hlen]
  have hpall := pairwise_symm_forall (fun x y h ↦ by rwa [Nat.xor_comm]) hpw
  have hdist : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → d ≤ hammingDist u v := by
    intro u hu v hv huv
    rw [List.mem_toFinset, List.mem_map] at hu hv
    rcases hu with ⟨x, hx, rfl⟩
    rcases hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h ↦ huv (congrArg (wordToBits n) h)
    have hlt28 : x ^^^ y < 2 ^ 28 :=
      lt_of_lt_of_le (Nat.xor_lt_two_pow (hbound x hx) (hbound y hy))
        (Nat.pow_le_pow_right (by omega) hn)
    rw [hammingDist_wordToBits (hbound x hx) (hbound y hy), Nat.bitHammingDist_def,
      ← fastPopcount28_eq_popcount hlt28]
    exact hpall x hx y hy hxy
  have hcode : IsBinaryCode n M d S := ⟨hcard, hdist⟩
  exact ⟨hcode, hcode.card_le_maxHammingCodeCard⟩

/-- Soundness of `verifyWordList`: for `n ≤ 28` and `1 ≤ d`, any word list passing
`verifyWordList n M d words` decodes via `wordToBits n` to a binary `(n, M, d)` code and
establishes $M \le A_2(n, d)$. -/
theorem verifyWordList_sound {n M d : ℕ} (hn : n ≤ 28) (hd : 1 ≤ d) {words : List ℕ}
    (hver : verifyWordList n M d words = true) :
    IsBinaryCode n M d (words.map (wordToBits n)).toFinset ∧
      M ≤ TauCeti.maxHammingCodeCard 2 n d := by
  simp only [verifyWordList, treeAllFuel_eq_all, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hver
  obtain ⟨⟨hlen, hbound⟩, hpairs⟩ := hver
  exact verifyWordList_of_pairwise hn hd hlen hbound (checkAllPairsDistFuel_sound words hpairs)

end Papers.arxiv_2610_11609
