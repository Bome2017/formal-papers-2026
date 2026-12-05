module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Valentini, Marco Chiani, "Practical
   Low-Weight Codes for Energy-Efficient Bus Encoding", arXiv:2606.14203 (v1),
   https://arxiv.org/abs/2606.14203v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Binary Words, Hamming Weight Counting, and Finite Tail-Sum Expectations

Foundational definitions and combinatorial identities for binary bus-encoding schemes over
$\mathbb{F}_2^n$.

## Main declarations

- `Word`: binary $n$-tuples `Fin n → ZMod 2`.
- `bitNot`: bitwise complement $\overline{\mathbf{x}}$ over $\mathbb{F}_2^n$.
- `appendWord`, `splitLeft`, `splitRight`: concatenation and splitting of binary words.
- `circShift`, `circUnshift`: circular shift by $s$ positions and its inverse.
- `wordIndexEquiv`: canonical bijection `Fin (2 ^ b) ≃ Word b` via binary bit expansion.
- `card_hammingNorm_eq`: the number of binary $n$-tuples of Hamming weight $d$ is $\binom{n}{d}$.
- `sum_tail_indicator`: discrete tail-sum formula $\sum_{m < M} \mathbf{1}_{m < X} = X$ for
  $X \le M$.

## Source correspondence

- Notation and preliminaries in `submittedICC2026Final.tex`, Section I (`sec:preliminary`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_14203

/-- Binary word of length $n$ over $\mathbb{F}_2$. -/
abbrev Word (n : ℕ) := Fin n → ZMod 2

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma word_add_self {n : ℕ} (y : Word n) : y + y = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (y i)

/-- Bitwise complement of a binary word. -/
def bitNot {n : ℕ} (x : Word n) : Word n := fun i ↦ x i + 1

@[simp]
theorem bitNot_apply {n : ℕ} (x : Word n) (i : Fin n) : bitNot x i = x i + 1 := by
  unfold bitNot
  rfl

@[simp]
theorem bitNot_bitNot {n : ℕ} (x : Word n) : bitNot (bitNot x) = x := by
  ext i
  simp only [bitNot_apply]
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rw [add_assoc, h, add_zero]

theorem bitNot_involutive (n : ℕ) : Function.Involutive (@bitNot n) := bitNot_bitNot

theorem bitNot_bijective (n : ℕ) : Function.Bijective (@bitNot n) :=
  (bitNot_involutive n).bijective

theorem bitNot_eq_add_one {n : ℕ} (x : Word n) : bitNot x = x + 1 := by
  unfold bitNot
  rfl

/-- Concatenation $\mathbf{a} \,\|\, \mathbf{b}$ of a $k$-bit word and a $b$-bit word. -/
def appendWord {k b : ℕ} (u : Word k) (a : Word b) : Word (k + b) := Fin.append u a

/-- Left $k$-bit prefix of a $(k + b)$-bit word. -/
def splitLeft {k b : ℕ} (x : Word (k + b)) : Word k := fun i ↦ x (Fin.castAdd b i)

/-- Right $b$-bit suffix of a $(k + b)$-bit word. -/
def splitRight {k b : ℕ} (x : Word (k + b)) : Word b := fun j ↦ x (Fin.natAdd k j)

theorem splitLeft_apply {k b : ℕ} (x : Word (k + b)) (i : Fin k) :
    splitLeft x i = x (Fin.castAdd b i) := by
  unfold splitLeft
  rfl

theorem splitRight_apply {k b : ℕ} (x : Word (k + b)) (j : Fin b) :
    splitRight x j = x (Fin.natAdd k j) := by
  unfold splitRight
  rfl

@[simp]
theorem appendWord_castAdd {k b : ℕ} (u : Word k) (a : Word b) (i : Fin k) :
    appendWord u a (Fin.castAdd b i) = u i := by
  simp [appendWord]

@[simp]
theorem appendWord_natAdd {k b : ℕ} (u : Word k) (a : Word b) (j : Fin b) :
    appendWord u a (Fin.natAdd k j) = a j := by
  simp [appendWord]

@[simp]
theorem splitLeft_appendWord {k b : ℕ} (u : Word k) (a : Word b) :
    splitLeft (appendWord u a) = u := by
  ext i
  simp [splitLeft, appendWord]

@[simp]
theorem splitRight_appendWord {k b : ℕ} (u : Word k) (a : Word b) :
    splitRight (appendWord u a) = a := by
  ext j
  simp [splitRight, appendWord]

@[simp]
theorem appendWord_split {k b : ℕ} (x : Word (k + b)) :
    appendWord (splitLeft x) (splitRight x) = x := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
    simp [appendWord, splitLeft, splitRight]

theorem appendWord_add {k b : ℕ} (u₁ u₂ : Word k) (a₁ a₂ : Word b) :
    appendWord (u₁ + u₂) (a₁ + a₂) = appendWord u₁ a₁ + appendWord u₂ a₂ := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [appendWord]

theorem bitNot_appendWord {k b : ℕ} (u : Word k) (a : Word b) :
    bitNot (appendWord u a) = appendWord (bitNot u) (bitNot a) := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [appendWord, bitNot]

/-- Equivalence splitting `Word (k + b)` into `Word k × Word b`. -/
def wordSplitEquiv (k b : ℕ) : Word (k + b) ≃ Word k × Word b where
  toFun x := (splitLeft x, splitRight x)
  invFun p := appendWord p.1 p.2
  left_inv x := appendWord_split x
  right_inv p := by simp

/-- Hamming distance in characteristic 2 equals Hamming weight of bitwise XOR. -/
theorem hammingDist_eq_hammingNorm_add {n : ℕ} (x y : Word n) :
    hammingDist x y = hammingNorm (x + y) := by
  rw [hammingDist_eq_hammingNorm]
  congr 1
  ext i
  have h : -x i = x i := neg_eq_iff_add_eq_zero.mpr (CharTwo.add_self_eq_zero (x i))
  simp [h]

/-- Hamming distance to the bitwise complement is `n - hammingDist x y`. -/
theorem hammingDist_bitNot_left {n : ℕ} (x y : Word n) :
    hammingDist (bitNot x) y = n - hammingDist x y := by
  unfold hammingDist bitNot
  have hcomp :
      Finset.univ.filter (fun i : Fin n ↦ x i + 1 ≠ y i) =
      (Finset.univ.filter (fun i : Fin n ↦ x i ≠ y i))ᶜ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, ne_eq]
    rcases zmod2_cases (x i) with hxi | hxi <;>
      rcases zmod2_cases (y i) with hyi | hyi <;>
      · simp only [Decidable.not_not]
        rw [hxi, hyi]
        decide
  rw [hcomp, Finset.card_compl, Fintype.card_fin]

/-- Hamming distance decomposes additively across concatenation. -/
theorem hammingDist_appendWord {k b : ℕ} (u₁ u₂ : Word k) (a₁ a₂ : Word b) :
    hammingDist (appendWord u₁ a₁) (appendWord u₂ a₂) =
      hammingDist u₁ u₂ + hammingDist a₁ a₂ := by
  unfold hammingDist appendWord
  have hset :
      Finset.univ.filter (fun i : Fin (k + b) ↦ Fin.append u₁ a₁ i ≠ Fin.append u₂ a₂ i) =
      (Finset.univ.filter (fun j : Fin k ↦ u₁ j ≠ u₂ j)).map (Fin.castAddEmb b) ∪
      (Finset.univ.filter (fun j : Fin b ↦ a₁ j ≠ a₂ j)).map (Fin.natAddEmb k) := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [Fin.append_left, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map, Fin.castAddEmb_apply, Fin.castAdd_inj, exists_eq_right,
        Fin.natAddEmb_apply]
      constructor
      · intro h
        exact Or.inl h
      · rintro (h | ⟨r, _, hr⟩)
        · exact h
        · exact absurd (congrArg Fin.val hr) (by simp; omega)
    · simp only [Fin.append_right, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.natAdd_inj, exists_eq_right]
      constructor
      · intro h
        exact Or.inr h
      · rintro (⟨r, _, hr⟩ | h)
        · exact absurd (congrArg Fin.val hr) (by simp; omega)
        · exact h
  rw [hset, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
  rcases hi₁ with ⟨j₁, _, rfl⟩
  rcases hi₂ with ⟨j₂, _, hEq⟩
  exact absurd (congrArg Fin.val hEq) (by simp; omega)

/-- Circular left shift of a binary word of length $k$ by $s$ positions. -/
def circShift {k : ℕ} (u : Word k) (s : ℕ) : Word k :=
  fun i ↦ u ⟨(i.1 + s) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩

@[simp]
theorem circShift_apply {k : ℕ} (u : Word k) (s : ℕ) (i : Fin k) :
    circShift u s i =
      u ⟨(i.1 + s) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩ := by
  unfold circShift
  rfl

/-- Inverse circular shift of a binary word of length $k$ by $s$ positions. -/
def circUnshift {k : ℕ} (u : Word k) (s : ℕ) : Word k :=
  fun i ↦
    u ⟨(i.1 + (k - s % k)) % k,
      Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩

@[simp]
theorem circUnshift_circShift {k : ℕ} (u : Word k) (s : ℕ) :
    circUnshift (circShift u s) s = u := by
  ext i
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  simp only [circUnshift, circShift]
  congr 1
  ext
  simp only [Nat.mod_add_mod]
  have hs : s % k < k := Nat.mod_lt s hk
  have hdiv : k * (s / k) + s % k = s := Nat.div_add_mod s k
  have h1 : i.1 + (k - s % k) + s = i.1 + (s / k + 1) * k := by
    calc
      i.1 + (k - s % k) + s
        = i.1 + (k - s % k) + (k * (s / k) + s % k) := by rw [hdiv]
      _ = i.1 + (s / k + 1) * k := by ring_nf; omega
  rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]

/-- Canonical $b$-bit binary representation of an index $i \in \mathrm{Fin}(2^b)$. -/
def natToWord (b : ℕ) (i : Fin (2 ^ b)) : Word b :=
  fun j ↦ if i.1.testBit j.1 then 1 else 0

/-- Decoding a $b$-bit binary word back to its integer index in $\mathrm{Fin}(2^b)$. -/
def wordToNat {b : ℕ} (a : Word b) : Fin (2 ^ b) :=
  ⟨∑ j : Fin b, (if a j = 1 then 2 ^ j.1 else 0), by
    induction b with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have htail : ∑ i : Fin m, (if a i.castSucc = 1 then 2 ^ i.1 else 0) < 2 ^ m :=
        ih (fun i ↦ a i.castSucc)
      split_ifs <;> simp [pow_succ] <;> omega⟩

private lemma testBit_sum_powers {b : ℕ} (a : Word b) (j : Fin b) :
    (∑ r : Fin b, (if a r = 1 then 2 ^ r.1 else 0)).testBit j.1 = decide (a j = 1) := by
  induction b with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ]
    have hsum :
        ∑ i : Fin m, (if a i.succ = 1 then 2 ^ (i.1 + 1) else 0) =
          2 * ∑ i : Fin m, (if a i.succ = 1 then 2 ^ i.1 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp [pow_succ, Nat.mul_comm]
    rw [hsum]
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.val_zero, Nat.testBit_zero]
      split_ifs with h0 <;> simp [h0, Nat.add_mod]
    · intro j'
      simp only [Fin.val_succ]
      split_ifs with h0
      · rw [Nat.add_comm 1, Nat.testBit_succ]
        have hdiv : (2 * (∑ i : Fin m, if a i.succ = 1 then 2 ^ i.1 else 0) + 1) / 2 =
            ∑ i : Fin m, if a i.succ = 1 then 2 ^ i.1 else 0 := by omega
        rw [hdiv]
        exact ih (fun i ↦ a i.succ) j'
      · rw [zero_add, Nat.testBit_succ, Nat.mul_div_right _ (by decide)]
        exact ih (fun i ↦ a i.succ) j'

@[simp]
theorem natToWord_wordToNat {b : ℕ} (a : Word b) : natToWord b (wordToNat a) = a := by
  ext j
  simp only [natToWord, wordToNat, testBit_sum_powers]
  rcases zmod2_cases (a j) with haj | haj <;> simp [haj]

@[simp]
theorem wordToNat_natToWord (b : ℕ) (i : Fin (2 ^ b)) : wordToNat (natToWord b i) = i := by
  ext
  simp only [wordToNat, natToWord]
  have hstep : ∀ (m : ℕ) (x : ℕ), x < 2 ^ m →
      (∑ j : Fin m,
        if (if x.testBit j.1 then (1 : ZMod 2) else 0) = 1 then 2 ^ j.1 else 0) = x := by
    intro m
    induction m with
    | zero =>
      intro x hx
      simp at hx
      simp [hx]
    | succ m ih =>
      intro x hx
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ]
      have htail :
          (∑ j : Fin m,
            if (if x.testBit (j.1 + 1) then (1 : ZMod 2) else 0) = 1 then 2 ^ (j.1 + 1) else 0) =
          2 * (∑ j : Fin m,
            if (if (x / 2).testBit j.1 then (1 : ZMod 2) else 0) = 1 then 2 ^ j.1 else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Nat.testBit_succ]
        split_ifs <;> simp [pow_succ, Nat.mul_comm]
      rw [htail, ih (x / 2) (by rw [pow_succ, Nat.mul_comm] at hx; exact Nat.div_lt_of_lt_mul hx)]
      simp only [Nat.testBit_zero]
      by_cases hmod : x % 2 = 1
      · simp [hmod]
        omega
      · have hmod0 : x % 2 = 0 := by omega
        simp [hmod0]
        omega
  exact hstep b i.1 i.2

/-- Bijection between `Fin (2 ^ b)` and $b$-bit binary words `Word b`. -/
def wordIndexEquiv (b : ℕ) : Fin (2 ^ b) ≃ Word b where
  toFun := natToWord b
  invFun := wordToNat
  left_inv := wordToNat_natToWord b
  right_inv := natToWord_wordToNat

/-- Cardinality of `Word n` is $2^n$. -/
theorem card_word (n : ℕ) : Fintype.card (Word n) = 2 ^ n := by
  simp [Word]

/-- The number of binary $n$-tuples of Hamming weight $d$ is $\binom{n}{d}$. -/
theorem card_hammingNorm_eq (n d : ℕ) :
    (Finset.univ.filter (fun x : Word n ↦ hammingNorm x = d)).card = n.choose d := by
  have hbij :
      (Finset.univ.filter (fun x : Word n ↦ hammingNorm x = d)).card =
      ((Finset.univ : Finset (Fin n)).powersetCard d).card := by
    refine Finset.card_bij (fun x _ ↦ Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hx⟩
    · intro x₁ _ x₂ _ hEq
      ext i
      have hi : i ∈ Finset.univ.filter (fun j : Fin n ↦ x₁ j ≠ 0) ↔
          i ∈ Finset.univ.filter (fun j : Fin n ↦ x₂ j ≠ 0) := by rw [hEq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hi
      rcases zmod2_cases (x₁ i) with hx₁ | hx₁ <;>
        rcases zmod2_cases (x₂ i) with hx₂ | hx₂ <;> simp_all
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i ↦ if i ∈ s then 1 else 0, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hammingNorm]
        have hflt :
            Finset.univ.filter (fun i : Fin n ↦ (if i ∈ s then (1 : ZMod 2) else 0) ≠ 0) = s := by
          ext i
          simp
        rw [hflt, hs.2]
      · ext i
        simp
  rw [hbij, Finset.card_powersetCard, Finset.card_fin]

/-- The number of binary $n$-tuples at Hamming distance $d$ from a fixed word $y$ is $\binom{n}{d}$.
-/
theorem card_hammingDist_eq {n : ℕ} (y : Word n) (d : ℕ) :
    (Finset.univ.filter (fun x : Word n ↦ hammingDist x y = d)).card = n.choose d := by
  have hbij :
      (Finset.univ.filter (fun x : Word n ↦ hammingDist x y = d)).card =
      (Finset.univ.filter (fun z : Word n ↦ hammingNorm z = d)).card := by
    refine Finset.card_bij (fun x _ ↦ x + y) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        hammingDist_eq_hammingNorm_add] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ hEq
      exact add_right_cancel hEq
    · intro z hz
      refine ⟨z + y, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          hammingDist_eq_hammingNorm_add] at hz ⊢
        rwa [add_assoc, word_add_self y, add_zero]
      · rw [add_assoc, word_add_self y, add_zero]
  rw [hbij, card_hammingNorm_eq]

/-- Discrete tail-sum identity $\sum_{m < M} \mathbf{1}_{m < X} = X$ whenever $X \le M$. -/
theorem sum_tail_indicator {M X : ℕ} (hXM : X ≤ M) :
    (∑ m ∈ Finset.range M, (if m < X then (1 : ℝ) else 0)) = (X : ℝ) := by
  have hflt : Finset.range M ∩ Finset.Iio X = Finset.range X := by
    ext m
    simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_Iio]
    omega
  have hcard : (Finset.range M).filter (fun m ↦ m < X) = Finset.range X := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [Finset.sum_boole, hcard, Finset.card_range]

end Papers.arxiv_2606_14203
