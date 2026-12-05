module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "Counting with Hiccup
   Sequences", arXiv:2610.13908, https://arxiv.org/abs/2610.13908v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2610_13908.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order

/-!
# Characteristic Word, Fokkink–Joshi Morphism, and Missing-Value Series for Hiccup Sequences

This module formalizes Section 3.0 and Subsection 3.1 of Benoît Cloitre, *Counting with Hiccup
Sequences* (`arXiv:2610.13908v1`).

For $q \ge 1$, let $a_q$ be the $(0, q + 2, 1, 2)$-hiccup sequence and let
$c_q(1) < c_q(2) < \cdots$ enumerate its missing positive integers. We formalize:

1. **Characteristic word and the Fokkink–Joshi morphism**: the $\{0, 1\}$-valued characteristic
   word $w_q$ (`HiccupSequence.hiccupCharWord`), its finite block concatenation prefixes
   $\prod_{m = 0}^{M - 1} (0 1^m)^q$ (`HiccupSequence.hiccupWordBlock`), and the 3-letter morphism
   $\beta \mapsto \beta 0^q 1$, $0 \mapsto 0 1$, $1 \mapsto 1$ (`HiccupSequence.FJLetter`,
   `HiccupSequence.fjStep`, `HiccupSequence.fjMorph`, `HiccupSequence.fjWord`) whose iterates from
   $\beta$ (after replacing $\beta \mapsto 0$) produce prefixes of $w_q$.
2. **Rational generating functions of missing values and partitions for $q = 3$**: the formal power
   series $G_q(X) = \sum_{j \ge 1} c_q(j) X^{j - 1}$ (`HiccupSequence.hiccupComplSeries`) and the
   ceiling-gap series $\sum_{j \ge 1} \lceil j / q \rceil X^j$ (`HiccupSequence.hiccupGapSeries`),
   their formal rational identities over commutative rings and analytic convergence on
   $\{z \in \mathbb{C} : \lVert z \rVert < 1\}$, the specialization
   $1 + \sum_{j \ge 1} c_3(j) z^j = (1 + z^5) / ((1 - z)(1 - z^2)(1 - z^3))$, the floor formula
   $c_3(j) = 1 + \lfloor j(j + 1) / 6 \rfloor$, and the combinatorial interpretation of $c_3(j)$ as
   the number of partitions of $j$ into parts $1, 2, 3$ and at most one part $5$ (together with the
   complement relation between $a_3$ and the values of this partition function).

## Main declarations

* `HiccupSequence.hiccupCharWord`, `HiccupSequence.hiccupWordBlock`,
  `HiccupSequence.length_hiccupWordBlock`, `HiccupSequence.getElem_hiccupWordBlock`.
* `HiccupSequence.FJLetter`, `HiccupSequence.fjStep`, `HiccupSequence.fjMorph`,
  `HiccupSequence.fjProjLetter`, `HiccupSequence.fjWord`,
  `HiccupSequence.fjWord_eq_hiccupWordBlock_append`,
  `HiccupSequence.getElem_fjWord_eq_hiccupCharWord`.
* `HiccupSequence.hiccupComplSeries`, `HiccupSequence.hiccupGapSeries`,
  `HiccupSequence.one_sub_X_mul_one_sub_X_pow_mul_hiccupGapSeries`,
  `HiccupSequence.one_sub_X_sq_mul_one_sub_X_pow_mul_hiccupComplSeries`,
  `HiccupSequence.hiccupComplSeries_eq_inverse`,
  `HiccupSequence.hasSum_hiccupCompl_mul_pow`, `HiccupSequence.tsum_hiccupCompl_mul_pow`.
* `HiccupSequence.prod_one_sub_X_mul_one_add_X_mul_hiccupComplSeries_three`,
  `HiccupSequence.one_add_X_mul_hiccupComplSeries_three_eq_inverse`,
  `HiccupSequence.hasSum_one_add_hiccupCompl_three`, `HiccupSequence.hiccupCompl_three_eq`,
  `HiccupSequence.intCast_hiccupCompl_three_eq_floor`,
  `HiccupSequence.hiccupThreePartTupleEquivMultiset`,
  `HiccupSequence.hiccupCompl_three_eq_natCard_partTuple`,
  `HiccupSequence.hiccupCompl_three_eq_natCard_multiset`,
  `HiccupSequence.hiccupRange_three_eq_compl_partCount`.

## Source correspondence

* Section 3, Characteristic word `w_q` and Equation `(3.1)`:
  `HiccupSequence.hiccupCharWord`, `HiccupSequence.hiccupWordBlock`,
  `HiccupSequence.length_hiccupWordBlock`,
  `HiccupSequence.length_hiccupWordBlock_eq_hiccupBlockStart`,
  `HiccupSequence.getElem_hiccupWordBlock`.
* Section 3, Fokkink–Joshi morphism:
  `HiccupSequence.FJLetter`, `HiccupSequence.fjStep`, `HiccupSequence.fjMorph`,
  `HiccupSequence.fjProjLetter`, `HiccupSequence.fjWord`,
  `HiccupSequence.fjWord_eq_hiccupWordBlock_append`,
  `HiccupSequence.getElem_fjWord_eq_hiccupCharWord`.
* Subsection 3.1, Gap series and Equation `(3.2)`:
  `HiccupSequence.hiccupGapSeries`, `HiccupSequence.hiccupComplSeries`,
  `HiccupSequence.one_sub_X_mul_one_sub_X_pow_mul_hiccupGapSeries`,
  `HiccupSequence.one_sub_X_sq_mul_one_sub_X_pow_mul_hiccupComplSeries`,
  `HiccupSequence.hiccupComplSeries_eq_inverse`,
  `HiccupSequence.hasSum_hiccupCompl_mul_pow`, `HiccupSequence.tsum_hiccupCompl_mul_pow`.
* Subsection 3.1, Equation `(3.3)`, `A008748` closed formula, and
  partition interpretation:
  `HiccupSequence.prod_one_sub_X_mul_one_add_X_mul_hiccupComplSeries_three`,
  `HiccupSequence.one_add_X_mul_hiccupComplSeries_three_eq_inverse`,
  `HiccupSequence.hasSum_one_add_hiccupCompl_three`,
  `HiccupSequence.hiccupCompl_three_eq`, `HiccupSequence.intCast_hiccupCompl_three_eq_floor`,
  `HiccupSequence.map_hiccupCompl_three_ten`,
  `HiccupSequence.hiccupThreePartTupleEquivMultiset`,
  `HiccupSequence.hiccupCompl_three_eq_natCard_partTuple`,
  `HiccupSequence.hiccupCompl_three_eq_natCard_multiset`,
  `HiccupSequence.hiccupRange_three_eq_compl_partCount`.

## Formalization Notes

None.
-/

@[expose] public section

namespace HiccupSequence

/-! ### Section 3.0: Characteristic Word and the Fokkink–Joshi Morphism -/

/-- Characteristic word $w_q(n)$ of the $(0, q + 2, 1, 2)$-hiccup sequence $a_q$: equal to $0$ when
$n$ belongs to the missing positive integer set $\mathbb{N}_{\ge 1} \setminus \mathrm{im}(a_q)$ and
$1$ otherwise. -/
noncomputable def hiccupCharWord (q n : ℕ) : ℕ := by
  classical
  exact if n ∈ hiccupMissingSet 0 (q + 2) 1 2 then 0 else 1

theorem hiccupCharWord_def (q n : ℕ) [Decidable (n ∈ hiccupMissingSet 0 (q + 2) 1 2)] :
    hiccupCharWord q n = if n ∈ hiccupMissingSet 0 (q + 2) 1 2 then 0 else 1 := by
  classical
  simp [hiccupCharWord]

/-- At index $0$, the characteristic word $w_q$ evaluates to $1$ since $0$ is not a missing positive
integer. -/
@[grind =]
theorem hiccupCharWord_zero (q : ℕ) : hiccupCharWord q 0 = 1 := by
  classical
  rw [hiccupCharWord_def, ite_eq_right]
  rw [mem_hiccupMissingSet_iff]
  omega

@[simp, grind =]
theorem hiccupCharWord_of_mem_missingSet {q n : ℕ}
    (h : n ∈ hiccupMissingSet 0 (q + 2) 1 2) : hiccupCharWord q n = 0 := by
  classical
  rw [hiccupCharWord_def, ite_eq_left h]

@[simp, grind =]
theorem hiccupCharWord_of_notMem_missingSet {q n : ℕ}
    (h : n ∉ hiccupMissingSet 0 (q + 2) 1 2) : hiccupCharWord q n = 1 := by
  classical
  rw [hiccupCharWord_def, ite_eq_right h]

/-- At any value in the range of $a_q$, the characteristic word $w_q$ takes the value $1$. -/
theorem hiccupCharWord_of_mem_hiccupRange {q n : ℕ}
    (h : n ∈ hiccupRange 0 (q + 2) 1 2) : hiccupCharWord q n = 1 := by
  refine hiccupCharWord_of_notMem_missingSet fun hm ↦ ?_
  exact (mem_hiccupMissingSet_iff.mp hm).2 h

/-- For $n \ge 1$, $w_q(a_q(n)) = 1$. -/
theorem hiccupCharWord_stdHiccupSeq {q n : ℕ} (hn : 1 ≤ n) :
    hiccupCharWord q (stdHiccupSeq q n) = 1 := by
  rw [stdHiccupSeq_def]
  exact hiccupCharWord_of_mem_hiccupRange (hiccupSeq_mem_hiccupRange hn)

/-- For $q, j \ge 1$, $w_q(c_q(j)) = 0$. -/
theorem hiccupCharWord_hiccupCompl {q j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) :
    hiccupCharWord q (hiccupCompl q j) = 0 :=
  hiccupCharWord_of_mem_missingSet (hiccupCompl_mem_missingSet hq hj)

/-- Characterization of the zeros of $w_q$. -/
theorem hiccupCharWord_eq_zero_iff {q n : ℕ} :
    hiccupCharWord q n = 0 ↔ n ∈ hiccupMissingSet 0 (q + 2) 1 2 := by
  classical
  rw [hiccupCharWord_def]
  split_ifs with h <;> simp [h]

/-- Characterization of the positive indices where $w_q(n) = 1$. -/
theorem hiccupCharWord_eq_one_iff {q n : ℕ} (hn : 1 ≤ n) :
    hiccupCharWord q n = 1 ↔ n ∈ hiccupRange 0 (q + 2) 1 2 := by
  classical
  rw [hiccupCharWord_def]
  split_ifs with h
  · simp [(mem_hiccupMissingSet_iff.mp h).2]
  · simp only [true_iff]
    by_contra hnr
    exact h (mem_hiccupMissingSet_iff.mpr ⟨hn, hnr⟩)

/-- Concatenation $\prod_{m = 0}^{M - 1} (0 1^m)^q$ of the first $M$ blocks of the characteristic
word $w_q$. -/
def hiccupWordBlock (q M : ℕ) : List ℕ :=
  (List.range M).flatMap fun m ↦ (List.replicate q (0 :: List.replicate m 1)).flatten

theorem hiccupWordBlock_def (q M : ℕ) :
    hiccupWordBlock q M =
      (List.range M).flatMap fun m ↦ (List.replicate q (0 :: List.replicate m 1)).flatten := rfl

@[simp, grind =]
theorem hiccupWordBlock_zero (q : ℕ) : hiccupWordBlock q 0 = [] := rfl

@[simp, grind =]
theorem hiccupWordBlock_succ (q M : ℕ) :
    hiccupWordBlock q (M + 1) =
      hiccupWordBlock q M ++ (List.replicate q (0 :: List.replicate M 1)).flatten := by
  simp [hiccupWordBlock_def, List.range_succ]

private lemma two_mul_tri_nat (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma tri_succ_eq (M : ℕ) : (M + 1) * (M + 2) / 2 = M * (M + 1) / 2 + (M + 1) := by
  have h1 := two_mul_tri_nat M
  have h2 := two_mul_tri_nat (M + 1)
  have h3 : (M + 1) * (M + 2) = M * (M + 1) + 2 * (M + 1) := by ring
  omega

private lemma length_replicate_zero_ones_flatten (q m : ℕ) :
    (List.replicate q (0 :: List.replicate m 1)).flatten.length = q * (m + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append, List.length_cons,
      List.length_replicate, ih]
    ring

/-- The length of `hiccupWordBlock q M` is $q M (M + 1) / 2$. -/
@[simp, grind =]
theorem length_hiccupWordBlock (q M : ℕ) :
    (hiccupWordBlock q M).length = q * (M * (M + 1) / 2) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [hiccupWordBlock_succ, List.length_append, ih, length_replicate_zero_ones_flatten,
      tri_succ_eq, Nat.mul_add]
    ring

/-- The length of `hiccupWordBlock q M` equals $B_q(M + 1) - 1$. -/
theorem length_hiccupWordBlock_eq_hiccupBlockStart (q M : ℕ) :
    (hiccupWordBlock q M).length = hiccupBlockStart q (M + 1) - 1 := by
  rw [length_hiccupWordBlock, hiccupBlockStart_def, Nat.add_sub_cancel, Nat.mul_comm (M + 1) M]
  omega

private lemma getElem_zero_cons_replicate (m k : ℕ) (hk : k < m + 1) :
    (0 :: List.replicate m 1)[k]'(by simp; omega) = if k = 0 then 0 else 1 := by
  cases k with
  | zero => rfl
  | succ k => simp

private lemma getElem_replicate_zero_ones_flatten {q m k : ℕ}
    (hk : k < (List.replicate q (0 :: List.replicate m 1)).flatten.length) :
    (List.replicate q (0 :: List.replicate m 1)).flatten[k]'hk =
      if k % (m + 1) = 0 then 0 else 1 := by
  induction q generalizing k with
  | zero => simp at hk
  | succ q ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    have hlen_head : (0 :: List.replicate m 1).length = m + 1 := by simp
    rcases lt_or_ge k (m + 1) with hlt | hge
    · rw [List.getElem_append_left (by omega), getElem_zero_cons_replicate m k hlt,
        Nat.mod_eq_of_lt hlt]
    · have hk_tail : k - (m + 1) < (List.replicate q (0 :: List.replicate m 1)).flatten.length := by
        simp only [List.replicate_succ, List.flatten_cons, List.length_append, hlen_head] at hk
        omega
      rw [List.getElem_append_right (by omega)]
      simp only [hlen_head]
      rw [ih hk_tail]
      have hmod : k % (m + 1) = (k - (m + 1)) % (m + 1) := by
        conv_lhs => rw [show k = (k - (m + 1)) + (m + 1) by omega]
        exact Nat.add_mod_right _ _
      rw [hmod]

/-- Every entry of the finite block concatenation `hiccupWordBlock q M` ($q \ge 1$) agrees with the
characteristic word $w_q$: for $1 \le n \le |\mathrm{hiccupWordBlock}(q, M)|$, the $(n - 1)$-st
0-indexed entry equals `hiccupCharWord q n`. -/
theorem getElem_hiccupWordBlock {q M n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    (hlen : n ≤ (hiccupWordBlock q M).length) :
    (hiccupWordBlock q M)[n - 1]'(by omega) = hiccupCharWord q n := by
  classical
  induction M with
  | zero => simp at hlen; omega
  | succ M ih =>
    rcases le_or_gt n (hiccupWordBlock q M).length with hle | hgt
    · simp only [hiccupWordBlock_succ]
      rw [List.getElem_append_left (by omega)]
      exact ih hle
    · simp only [hiccupWordBlock_succ]
      rw [List.getElem_append_right (by omega), getElem_replicate_zero_ones_flatten]
      have hlenM : (hiccupWordBlock q M).length = hiccupBlockStart q (M + 1) - 1 :=
        length_hiccupWordBlock_eq_hiccupBlockStart q M
      have hlenM1 : (hiccupWordBlock q (M + 1)).length = hiccupBlockStart q (M + 2) - 1 :=
        length_hiccupWordBlock_eq_hiccupBlockStart q (M + 1)
      have hBM_pos : 1 ≤ hiccupBlockStart q (M + 1) := by
        rw [hiccupBlockStart_def]; omega
      have hn_Ico : n ∈ Set.Ico (hiccupBlockStart q (M + 1)) (hiccupBlockStart q (M + 2)) := by
        rw [Set.mem_Ico]; omega
      have hk_eq : n - 1 - (hiccupWordBlock q M).length = n - hiccupBlockStart q (M + 1) := by
        omega
      rw [hk_eq, hiccupCharWord_def]
      have hmem_iff : n ∈ hiccupMissingSet 0 (q + 2) 1 2 ↔
          (n - hiccupBlockStart q (M + 1)) % (M + 1) = 0 := by
        have hinter := Set.ext_iff.mp
          (hiccupMissingSet_inter_Ico_hiccupBlockStart hq (m := M + 1) (by omega)) n
        simp only [Set.mem_sep_iff, hn_Ico, true_and, Set.mem_image, Set.mem_Iio] at hinter
        rw [hinter]
        constructor
        · rintro ⟨r, _, rfl⟩
          rw [Nat.add_sub_cancel_left, Nat.mul_mod_left]
        · intro hmod
          set k := n - hiccupBlockStart q (M + 1)
          have hsucc := hiccupBlockStart_succ (q := q) (m := M + 1) (by omega)
          have hk_lt : k < q * (M + 1) := by
            have hB : hiccupBlockStart q (M + 1 + 1) =
                hiccupBlockStart q (M + 1) + q * (M + 1) := hsucc
            have hlt : n < hiccupBlockStart q (M + 1 + 1) := by
              rw [show M + 1 + 1 = M + 2 from rfl]
              exact hn_Ico.2
            omega
          refine ⟨k / (M + 1), Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk_lt), ?_⟩
          have hdiv := Nat.div_add_mod k (M + 1)
          rw [hmod, add_zero, Nat.mul_comm] at hdiv
          omega
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hmem_iff.mpr h1) h2
      · exact absurd (hmem_iff.mp h2) h1
      · rfl

/-- Three-letter alphabet $\{\beta, 0, 1\}$ for the Fokkink–Joshi morphism generating $w_q$. -/
inductive FJLetter : Type
  /-- Distinguished initial symbol $\beta$. -/
  | beta : FJLetter
  /-- Letter $0$ encoding missing integers. -/
  | zero : FJLetter
  /-- Letter $1$ encoding values in the range of $a_q$. -/
  | one : FJLetter
  deriving DecidableEq, Repr

/-- Single-letter substitution of the Fokkink–Joshi morphism: $\beta \mapsto \beta 0^q 1$,
$0 \mapsto 0 1$, $1 \mapsto 1$. -/
def fjStep (q : ℕ) : FJLetter → List FJLetter
  | .beta => [.beta] ++ List.replicate q .zero ++ [.one]
  | .zero => [.zero, .one]
  | .one => [.one]

@[simp, grind =]
theorem fjStep_beta (q : ℕ) :
    fjStep q .beta = .beta :: (List.replicate q .zero ++ [.one]) := rfl

@[simp, grind =]
theorem fjStep_zero (q : ℕ) : fjStep q .zero = [.zero, .one] := rfl

@[simp, grind =]
theorem fjStep_one (q : ℕ) : fjStep q .one = [.one] := rfl

/-- Word-level Fokkink–Joshi morphism lifting `fjStep q` by concatenation. -/
def fjMorph (q : ℕ) (w : List FJLetter) : List FJLetter :=
  w.flatMap (fjStep q)

theorem fjMorph_def (q : ℕ) (w : List FJLetter) : fjMorph q w = w.flatMap (fjStep q) := rfl

@[simp, grind =]
theorem fjMorph_nil (q : ℕ) : fjMorph q [] = [] := rfl

@[simp, grind =]
theorem fjMorph_cons (q : ℕ) (a : FJLetter) (w : List FJLetter) :
    fjMorph q (a :: w) = fjStep q a ++ fjMorph q w := rfl

@[simp, grind =]
theorem fjMorph_append (q : ℕ) (u v : List FJLetter) :
    fjMorph q (u ++ v) = fjMorph q u ++ fjMorph q v := by
  simp [fjMorph_def]

/-- Coding map replacing $\beta \mapsto 0$, $0 \mapsto 0$, and $1 \mapsto 1$. -/
def fjProjLetter : FJLetter → ℕ
  | .beta => 0
  | .zero => 0
  | .one => 1

@[simp, grind =] theorem fjProjLetter_beta : fjProjLetter .beta = 0 := rfl
@[simp, grind =] theorem fjProjLetter_zero : fjProjLetter .zero = 0 := rfl
@[simp, grind =] theorem fjProjLetter_one : fjProjLetter .one = 1 := rfl

/-- The binary word obtained by iterating `fjMorph q` $M$ times on $[\beta]$ and replacing $\beta$
by $0$. -/
def fjWord (q M : ℕ) : List ℕ :=
  ((fjMorph q)^[M] [.beta]).map fjProjLetter

theorem fjWord_def (q M : ℕ) :
    fjWord q M = ((fjMorph q)^[M] [.beta]).map fjProjLetter := rfl

@[simp, grind =]
theorem fjWord_zero (q : ℕ) : fjWord q 0 = [0] := rfl

private lemma fjMorph_replicate_one (q m : ℕ) :
    fjMorph q (List.replicate m .one) = List.replicate m .one := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih]

private lemma fjMorph_zero_ones (q m : ℕ) :
    fjMorph q (.zero :: List.replicate m .one) = .zero :: List.replicate (m + 1) .one := by
  rw [fjMorph_cons, fjStep_zero, fjMorph_replicate_one, List.replicate_succ]
  rfl

private lemma fjMorph_replicate_block (q r m : ℕ) :
    fjMorph q (List.replicate r (.zero :: List.replicate m .one)).flatten =
      (List.replicate r (.zero :: List.replicate (m + 1) .one)).flatten := by
  induction r with
  | zero => rfl
  | succ r ihr =>
    simp only [List.replicate_succ, List.flatten_cons, fjMorph_append, fjMorph_zero_ones, ihr]

private lemma fjMorph_block (q m : ℕ) :
    fjMorph q ((List.replicate q (.zero :: List.replicate m .one)).flatten ++ [.one]) =
      (List.replicate q (.zero :: List.replicate (m + 1) .one)).flatten ++ [.one] := by
  rw [fjMorph_append, fjMorph_cons, fjStep_one, fjMorph_nil, List.append_nil,
    fjMorph_replicate_block]

private lemma iterate_fjMorph_beta (q M : ℕ) :
    (fjMorph q)^[M] [.beta] =
      .beta :: ((List.range M).flatMap fun m ↦
        (List.replicate q (.zero :: List.replicate m .one)).flatten ++ [.one]) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [Function.iterate_succ_apply', ih, fjMorph_cons, fjStep_beta]
    have htail : ∀ k, fjMorph q ((List.range k).flatMap fun m ↦
          (List.replicate q (.zero :: List.replicate m .one)).flatten ++ [.one]) =
        (List.range k).flatMap fun m ↦
          (List.replicate q (.zero :: List.replicate (m + 1) .one)).flatten ++ [.one] := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [List.range_succ, List.flatMap_append, fjMorph_append, ihk, List.flatMap_append]
        congr 1
        simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using fjMorph_block q k
    rw [htail M]
    simp only [List.cons_append, List.cons.injEq, true_and]
    rw [List.range_succ_eq_map]
    simp only [List.flatMap_cons, List.flatMap_map, List.replicate_zero]
    have hq0 : (List.replicate q [FJLetter.zero]).flatten = List.replicate q .zero := by
      induction q with
      | zero => rfl
      | succ q => simp [List.replicate_succ]
    rw [hq0]

private lemma map_fjProjLetter_block (q m : ℕ) :
    ((List.replicate q (FJLetter.zero :: List.replicate m .one)).flatten).map fjProjLetter =
      (List.replicate q (0 :: List.replicate m 1)).flatten := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.map_append, List.map_cons,
      fjProjLetter_zero, List.map_replicate, fjProjLetter_one, ih]

private lemma comm_replicate_flatten {α : Type*} (q : ℕ) (u : List α) :
    u ++ (List.replicate q u).flatten = (List.replicate q u).flatten ++ u := by
  induction q with
  | zero => simp
  | succ q ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    calc
      u ++ (u ++ (List.replicate q u).flatten)
        = u ++ ((List.replicate q u).flatten ++ u) := by rw [ih]
      _ = (u ++ (List.replicate q u).flatten) ++ u := (List.append_assoc _ _ _).symm

private lemma replicate_append_singleton {α : Type*} (M : ℕ) (a : α) :
    List.replicate M a ++ [a] = List.replicate (M + 1) a := by
  induction M with
  | zero => rfl
  | succ k ihk => simp [List.replicate_succ, ihk]

/-- Iterating the Fokkink–Joshi morphism $M$ times on $[\beta]$ and replacing $\beta$ by $0$ yields
`hiccupWordBlock q M ++ (0 :: List.replicate M 1)`. -/
theorem fjWord_eq_hiccupWordBlock_append (q M : ℕ) :
    fjWord q M = hiccupWordBlock q M ++ (0 :: List.replicate M 1) := by
  rw [fjWord_def, iterate_fjMorph_beta, List.map_cons, fjProjLetter_beta]
  induction M with
  | zero => rfl
  | succ M ih =>
    simp only [List.range_succ, List.flatMap_append, List.map_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, map_fjProjLetter_block, List.map_cons, fjProjLetter_one,
      List.map_nil]
    rw [← List.cons_append, ih, hiccupWordBlock_succ]
    set u := 0 :: List.replicate M 1
    have hu1 : u ++ [1] = 0 :: List.replicate (M + 1) 1 := by
      simp only [u, List.cons_append, replicate_append_singleton]
    calc
      (hiccupWordBlock q M ++ u) ++ ((List.replicate q u).flatten ++ [1])
        = hiccupWordBlock q M ++ (u ++ (List.replicate q u).flatten) ++ [1] := by
            simp [List.append_assoc]
      _ = hiccupWordBlock q M ++ ((List.replicate q u).flatten ++ u) ++ [1] := by
            rw [comm_replicate_flatten]
      _ = (hiccupWordBlock q M ++ (List.replicate q u).flatten) ++ (u ++ [1]) := by
            simp [List.append_assoc]
      _ = _ := by rw [hu1]

/-- Taking the first $|\mathrm{hiccupWordBlock}(q, M)|$ letters of `fjWord q M` recovers
`hiccupWordBlock q M`. -/
theorem take_fjWord_eq_hiccupWordBlock (q M : ℕ) :
    (fjWord q M).take (hiccupWordBlock q M).length = hiccupWordBlock q M := by
  rw [fjWord_eq_hiccupWordBlock_append, List.take_left]

/-- Exact length of the $M$-th Fokkink–Joshi iterate word `fjWord q M`. -/
@[simp, grind =]
theorem length_fjWord (q M : ℕ) :
    (fjWord q M).length = q * (M * (M + 1) / 2) + M + 1 := by
  rw [fjWord_eq_hiccupWordBlock_append, List.length_append, length_hiccupWordBlock,
    List.length_cons, List.length_replicate]
  omega

/-- Morphism characterization of the characteristic word $w_q$: for $q \ge 1$ and every
$1 \le n \le |\mathrm{fjWord}(q, M)|$, the $(n - 1)$-st entry of `fjWord q M` equals
`hiccupCharWord q n`. -/
theorem getElem_fjWord_eq_hiccupCharWord {q M n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    (hlen : n ≤ (fjWord q M).length) :
    (fjWord q M)[n - 1]'(by omega) = hiccupCharWord q n := by
  have hprefix : hiccupWordBlock q (M + 1) =
      fjWord q M ++ (List.replicate (q - 1) (0 :: List.replicate M 1)).flatten := by
    rw [hiccupWordBlock_succ, fjWord_eq_hiccupWordBlock_append, List.append_assoc]
    congr 1
    conv_lhs => rw [show q = (q - 1) + 1 by omega, List.replicate_succ]
    rfl
  have hlen_next : n ≤ (hiccupWordBlock q (M + 1)).length := by
    rw [hprefix, List.length_append]; omega
  have hget := getElem_hiccupWordBlock hq hn hlen_next
  rw [← hget]
  simp only [hprefix]
  rw [List.getElem_append_left (by omega)]

/-! ### Subsection 3.1: Generating Function of Missing Values and Partitions for `q = 3` -/

section MissingValuesGF

/-- Formal generating function $G_q(X) = \sum_{j \ge 1} c_q(j) X^{j - 1}$ of the missing positive
integers of $a_q$. -/
noncomputable def hiccupComplSeries (R : Type*) [Semiring R] (q : ℕ) : PowerSeries R :=
  PowerSeries.mk fun m ↦ (hiccupCompl q (m + 1) : R)

theorem hiccupComplSeries_def (R : Type*) [Semiring R] (q : ℕ) :
    hiccupComplSeries R q = PowerSeries.mk fun m ↦ (hiccupCompl q (m + 1) : R) := rfl

@[simp, grind =]
theorem coeff_hiccupComplSeries (R : Type*) [Semiring R] (q m : ℕ) :
    PowerSeries.coeff m (hiccupComplSeries R q) = (hiccupCompl q (m + 1) : R) :=
  PowerSeries.coeff_mk m _

@[simp, grind =]
theorem constantCoeff_hiccupComplSeries (R : Type*) [Semiring R] (q : ℕ) :
    PowerSeries.constantCoeff (hiccupComplSeries R q) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hiccupComplSeries, zero_add,
    hiccupCompl_one, Nat.cast_one]

/-- Formal ceiling-gap power series $\sum_{j \ge 1} \lceil j / q \rceil X^j$ with $j$-th coefficient
$\lfloor (j + q - 1) / q \rfloor$ for $j \ge 1$ and $0$ at $j = 0$. -/
noncomputable def hiccupGapSeries (R : Type*) [Semiring R] (q : ℕ) : PowerSeries R :=
  PowerSeries.mk fun j ↦ if j = 0 then 0 else (((j + q - 1) / q : ℕ) : R)

theorem hiccupGapSeries_def (R : Type*) [Semiring R] (q : ℕ) :
    hiccupGapSeries R q =
      PowerSeries.mk fun j ↦ if j = 0 then 0 else (((j + q - 1) / q : ℕ) : R) := rfl

/-- Coefficient formula for `HiccupSequence.hiccupGapSeries`: $0$ at degree $0$ and
$\lfloor (j + q - 1) / q \rfloor$ for $j \ge 1$. -/
theorem coeff_hiccupGapSeries (R : Type*) [Semiring R] (q j : ℕ) :
    PowerSeries.coeff j (hiccupGapSeries R q) =
      if j = 0 then 0 else (((j + q - 1) / q : ℕ) : R) :=
  PowerSeries.coeff_mk j _

@[simp, grind =]
theorem coeff_hiccupGapSeries_zero (R : Type*) [Semiring R] (q : ℕ) :
    PowerSeries.coeff 0 (hiccupGapSeries R q) = 0 := by
  rw [coeff_hiccupGapSeries]; simp

@[simp, grind =]
theorem coeff_hiccupGapSeries_succ (R : Type*) [Semiring R] (q m : ℕ) :
    PowerSeries.coeff (m + 1) (hiccupGapSeries R q) = (((m + q) / q : ℕ) : R) := by
  rw [coeff_hiccupGapSeries, ite_eq_right (Nat.succ_ne_zero m),
    show m + 1 + q - 1 = m + q by omega]

@[simp, grind =]
theorem constantCoeff_hiccupGapSeries (R : Type*) [Semiring R] (q : ℕ) :
    PowerSeries.constantCoeff (hiccupGapSeries R q) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hiccupGapSeries_zero]

/-- For $q, j \ge 1$, the $j$-th integer coefficient of `hiccupGapSeries ℤ q` equals the rational
ceiling $\lceil j / q \rceil$. -/
theorem coeff_hiccupGapSeries_int_eq_ceil {q j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) :
    PowerSeries.coeff j (hiccupGapSeries ℤ q) = ⌈(j : ℚ) / q⌉ := by
  rw [coeff_hiccupGapSeries, ite_eq_right (by omega), ← intCast_hiccupCompl_succ_sub hq hj,
    hiccupCompl_succ_eq hq hj]
  push_cast
  ring

private lemma coeff_one_sub_X_pow_mul {R : Type*} [CommRing R] (k n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff n ((1 - PowerSeries.X ^ k) * f) =
      PowerSeries.coeff n f - if k ≤ n then PowerSeries.coeff (n - k) f else 0 := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']

/-- Summing the consecutive complement gaps in $R[\![X]\!]$: for $q \ge 1$,
$(1 - X) G_q(X) = 1 + \sum_{j \ge 1} \lceil j / q \rceil X^j$. -/
theorem one_sub_X_mul_hiccupComplSeries (R : Type*) [CommRing R] {q : ℕ} (hq : 1 ≤ q) :
    (1 - PowerSeries.X) * hiccupComplSeries R q = 1 + hiccupGapSeries R q := by
  ext n
  rw [← pow_one (PowerSeries.X : PowerSeries R), coeff_one_sub_X_pow_mul, map_add,
    PowerSeries.coeff_one, coeff_hiccupGapSeries]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn1 : 1 ≤ n := by omega
    simp only [hn1, ↓reduceIte, hn0, zero_add, coeff_hiccupComplSeries]
    rw [show n - 1 + 1 = n by omega, hiccupCompl_succ_eq hq hn1, Nat.cast_add, add_sub_cancel_left]

/-- Rational generating function identity for the ceiling-gap series over any commutative ring `R`
($q \ge 1$): $(1 - X)(1 - X^q) \sum_{j \ge 1} \lceil j / q \rceil X^j = X$. -/
theorem one_sub_X_mul_one_sub_X_pow_mul_hiccupGapSeries (R : Type*) [CommRing R] {q : ℕ}
    (hq : 1 ≤ q) :
    (1 - PowerSeries.X) * (1 - PowerSeries.X ^ q) * hiccupGapSeries R q = PowerSeries.X := by
  have hstep : (1 - PowerSeries.X ^ q) * hiccupGapSeries R q =
      PowerSeries.mk fun n ↦ if n = 0 then (0 : R) else 1 := by
    ext n
    rw [coeff_one_sub_X_pow_mul, PowerSeries.coeff_mk]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [show ¬ q ≤ 0 by omega]
    · simp only [hn0, ↓reduceIte, coeff_hiccupGapSeries]
      rcases lt_or_ge n q with hlt | hge
      · have hnot : ¬ q ≤ n := by omega
        have hdiv : (n + q - 1) / q = 1 :=
          le_antisymm (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)))
            (Nat.div_pos (by omega) hq)
        simp [hnot, hdiv]
      · simp only [hge, ↓reduceIte]
        rcases eq_or_lt_of_le hge with rfl | hgt
        · have hdiv : (q + q - 1) / q = 1 :=
            le_antisymm (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)))
              (Nat.div_pos (by omega) hq)
          simp [hdiv]
        · have hsub0 : n - q ≠ 0 := by omega
          simp only [hsub0, ↓reduceIte]
          have hdiv : (n + q - 1) / q = (n - q + q - 1) / q + 1 := by
            rw [show n + q - 1 = (n - q + q - 1) + q by omega, Nat.add_div_right _ hq]
          rw [hdiv, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
  rw [mul_assoc, hstep]
  ext n
  rw [← pow_one (PowerSeries.X : PowerSeries R), coeff_one_sub_X_pow_mul, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_mk]
  rcases n with _ | _ | k <;> simp [PowerSeries.coeff_mk]

/-- Cleared-denominator formal power series identity for $G_q(X)$ over any commutative ring `R`
($q \ge 1$): $(1 - X)^2 (1 - X^q) G_q(X) = (1 - X)(1 - X^q) + X$. -/
theorem one_sub_X_sq_mul_one_sub_X_pow_mul_hiccupComplSeries (R : Type*) [CommRing R] {q : ℕ}
    (hq : 1 ≤ q) :
    (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ q) * hiccupComplSeries R q =
      (1 - PowerSeries.X) * (1 - PowerSeries.X ^ q) + PowerSeries.X := by
  calc
    (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ q) * hiccupComplSeries R q
      = (1 - PowerSeries.X) * (1 - PowerSeries.X ^ q) *
          ((1 - PowerSeries.X) * hiccupComplSeries R q) := by ring
    _ = (1 - PowerSeries.X) * (1 - PowerSeries.X ^ q) * (1 + hiccupGapSeries R q) := by
          rw [one_sub_X_mul_hiccupComplSeries R hq]
    _ = (1 - PowerSeries.X) * (1 - PowerSeries.X ^ q) +
          (1 - PowerSeries.X) * (1 - PowerSeries.X ^ q) * hiccupGapSeries R q := by
          rw [mul_add, mul_one]
    _ = (1 - PowerSeries.X) * (1 - PowerSeries.X ^ q) + PowerSeries.X := by
          rw [one_sub_X_mul_one_sub_X_pow_mul_hiccupGapSeries R hq]

/-- `1 - X` is a unit in `R⟦X⟧` over any commutative ring `R`. -/
theorem isUnit_one_sub_X (R : Type*) [CommRing R] :
    IsUnit (1 - (PowerSeries.X : PowerSeries R)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, PowerSeries.constantCoeff_X, sub_zero]
  exact isUnit_one

/-- For $q \ge 1$, `1 - X ^ q` is a unit in `R⟦X⟧` over any commutative ring `R`. -/
theorem isUnit_one_sub_X_pow (R : Type*) [CommRing R] {q : ℕ} (hq : 1 ≤ q) :
    IsUnit (1 - (PowerSeries.X : PowerSeries R) ^ q) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X,
    zero_pow (by omega), sub_zero]
  exact isUnit_one

/-- Rational formal power series representation of $G_q(X)$ ($q \ge 1$) over any commutative ring
`R` (including `ℚ`) via `Ring.inverse`:
$G_q(X) = (1 - X)^{-1} + X ((1 - X)^2 (1 - X^q))^{-1}$. -/
theorem hiccupComplSeries_eq_inverse (R : Type*) [CommRing R] {q : ℕ} (hq : 1 ≤ q) :
    hiccupComplSeries R q =
      Ring.inverse (1 - PowerSeries.X) +
        PowerSeries.X * Ring.inverse ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ q)) := by
  set u : PowerSeries R := 1 - PowerSeries.X
  set v : PowerSeries R := 1 - PowerSeries.X ^ q
  have hu : IsUnit u := isUnit_one_sub_X R
  have hv : IsUnit v := isUnit_one_sub_X_pow R hq
  have hw : IsUnit (u ^ 2 * v) := (hu.pow 2).mul hv
  refine hw.mul_left_cancel ?_
  rw [one_sub_X_sq_mul_one_sub_X_pow_mul_hiccupComplSeries R hq, mul_add]
  have h1 : u ^ 2 * v * Ring.inverse u = u * v := by
    rw [sq, mul_right_comm (u * u) v, mul_assoc u u, Ring.mul_inverse_cancel u hu, mul_one]
  have h2 : u ^ 2 * v * (PowerSeries.X * Ring.inverse (u ^ 2 * v)) = PowerSeries.X := by
    rw [mul_left_comm, Ring.mul_inverse_cancel _ hw, mul_one]
  rw [h1, h2]

/-- Specialization of `hiccupComplSeries_eq_inverse` to `PowerSeries ℚ` ($q \ge 1$). -/
theorem hiccupComplSeries_rat_eq_inverse {q : ℕ} (hq : 1 ≤ q) :
    hiccupComplSeries ℚ q =
      Ring.inverse (1 - PowerSeries.X) +
        PowerSeries.X * Ring.inverse ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ q)) :=
  hiccupComplSeries_eq_inverse ℚ hq

/-- Analytic shift helper: subtracting the $k$-delayed series multiplies a convergent power series
by $1 - z^k$. -/
private lemma hasSum_one_sub_pow_mul_complex {a : ℕ → ℂ} {z S : ℂ} (k : ℕ)
    (hf : HasSum (fun n ↦ a n * z ^ n) S) :
    HasSum (fun n ↦ (a n - if k ≤ n then a (n - k) else 0) * z ^ n) ((1 - z ^ k) * S) := by
  let b : ℕ → ℂ := fun n ↦ (if k ≤ n then a (n - k) else 0) * z ^ n
  have hb_shift : HasSum (fun n ↦ b (n + k)) (z ^ k * S) := by
    refine (hf.mul_left (z ^ k)).congr_fun fun n ↦ ?_
    simp only [b, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]
    ring
  have hb_range : ∑ i ∈ Finset.range k, b i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [b, not_le.mpr (Finset.mem_range.mp hi)]
  have hb : HasSum b (z ^ k * S) := by
    rw [← hasSum_nat_add_iff' k, hb_range, sub_zero]
    exact hb_shift
  have hsub := hf.sub hb
  have heq : S - z ^ k * S = (1 - z ^ k) * S := by ring
  rw [heq] at hsub
  refine hsub.congr_fun fun n ↦ ?_
  simp only [b]; ring

private lemma summable_of_nat_quad_bound {u : ℕ → ℕ} {C : ℕ} {z : ℂ} (hz : ‖z‖ < 1)
    (hbound : ∀ n, u n ≤ C + C * n ^ 2) :
    Summable fun n : ℕ ↦ (u n : ℂ) * z ^ n := by
  have hg0 : Summable fun n : ℕ ↦ (C : ℝ) * ‖z ^ n‖ :=
    (summable_norm_geometric_of_norm_lt_one hz).mul_left (C : ℝ)
  have hg2 : Summable fun n : ℕ ↦ (C : ℝ) * ‖(n : ℂ) ^ 2 * z ^ n‖ :=
    (summable_norm_pow_mul_geometric_of_norm_lt_one 2 hz).mul_left (C : ℝ)
  refine Summable.of_norm_bounded (hg0.add hg2) fun n ↦ ?_
  rw [norm_mul, Complex.norm_natCast, norm_mul, Complex.norm_pow, Complex.norm_pow,
    Complex.norm_natCast]
  have hb : (u n : ℝ) ≤ (C : ℝ) + (C : ℝ) * (n : ℝ) ^ 2 := by exact_mod_cast hbound n
  have hz_nonneg : 0 ≤ ‖z‖ ^ n := pow_nonneg (norm_nonneg z) n
  nlinarith

private lemma hiccupCompl_quad_bound {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    hiccupCompl q (m + 1) ≤ (2 * q + 2) + (2 * q + 2) * m ^ 2 := by
  rw [hiccupCompl_eq_div_mod hq (by omega), Nat.add_sub_cancel]
  have hdiv_le : m / q ≤ m := Nat.div_le_self m q
  have hmod_le : m % q ≤ q := Nat.le_of_lt (Nat.mod_lt m hq)
  have htri_le : (m / q) * (m / q + 1) / 2 ≤ m ^ 2 + m := by
    have h1 : (m / q) * (m / q + 1) / 2 ≤ (m / q) * (m / q + 1) := Nat.div_le_self _ 2
    have h2 : (m / q) * (m / q + 1) ≤ m * (m + 1) :=
      Nat.mul_le_mul hdiv_le (Nat.add_le_add_right hdiv_le 1)
    nlinarith
  have hmul1 : q * ((m / q) * (m / q + 1) / 2) ≤ q * (m ^ 2 + m) :=
    Nat.mul_le_mul_left q htri_le
  have hmul2 : (m % q) * (m / q + 1) ≤ q * (m + 1) :=
    Nat.mul_le_mul hmod_le (Nat.add_le_add_right hdiv_le 1)
  have hm2 : 2 * m ≤ m ^ 2 + 1 := by rcases m with _ | m <;> [simp; nlinarith]
  calc
    1 + q * ((m / q) * (m / q + 1) / 2) + (m % q) * (m / q + 1)
      ≤ 1 + q * (m ^ 2 + m) + q * (m + 1) := by omega
    _ = 1 + q + q * m ^ 2 + q * (2 * m) := by ring
    _ ≤ 1 + q + q * m ^ 2 + q * (m ^ 2 + 1) := Nat.add_le_add_left (Nat.mul_le_mul_left q hm2) _
    _ = 1 + 2 * q + 2 * q * m ^ 2 := by ring
    _ ≤ (2 * q + 2) + (2 * q + 2) * m ^ 2 := by
          have h2 : 2 * q * m ^ 2 ≤ (2 * q + 2) * m ^ 2 := Nat.mul_le_mul_right _ (by omega)
          omega

/-- Summability of the complex missing-value power series $\sum_{m \ge 0} c_q(m + 1) z^m$ on the
open unit disk $\lVert z \rVert < 1$ ($q \ge 1$). -/
theorem summable_hiccupCompl_mul_pow {q : ℕ} {z : ℂ} (hq : 1 ≤ q) (hz : ‖z‖ < 1) :
    Summable fun m : ℕ ↦ (hiccupCompl q (m + 1) : ℂ) * z ^ m :=
  summable_of_nat_quad_bound hz (hiccupCompl_quad_bound hq)

private lemma one_sub_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  have hz1 : z = 1 := (sub_eq_zero.mp h).symm
  rw [hz1, norm_one] at hz
  exact lt_irrefl 1 hz

private lemma one_sub_pow_ne_zero_of_norm_lt_one {q : ℕ} {z : ℂ} (hq : 1 ≤ q) (hz : ‖z‖ < 1) :
    1 - z ^ q ≠ 0 :=
  one_sub_ne_zero_of_norm_lt_one <| by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by omega)

/-- Analytic generating function of the missing positive integers of $a_q$ on the open unit disk
$\lVert z \rVert < 1$ ($q \ge 1$):
$\sum_{m = 0}^\infty c_q(m + 1) z^m = (1 - z)^{-1} + z / ((1 - z)^2 (1 - z^q))$. -/
theorem hasSum_hiccupCompl_mul_pow {q : ℕ} {z : ℂ} (hq : 1 ≤ q) (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ ↦ (hiccupCompl q (m + 1) : ℂ) * z ^ m)
      ((1 - z)⁻¹ + z / ((1 - z) ^ 2 * (1 - z ^ q))) := by
  have hsum := (summable_hiccupCompl_mul_pow hq hz).hasSum
  set S : ℂ := ∑' m : ℕ, (hiccupCompl q (m + 1) : ℂ) * z ^ m
  have h1 := hasSum_one_sub_pow_mul_complex 1 hsum
  rw [pow_one] at h1
  let d : ℕ → ℂ := fun n ↦ if n = 0 then 0 else (((n + q - 1) / q : ℕ) : ℂ)
  have hd_step : HasSum (fun n ↦ (if n = 0 then (1 : ℂ) else d n) * z ^ n) ((1 - z) * S) := by
    refine h1.congr_fun fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn1 : 1 ≤ n := by omega
      simp only [hn1, ↓reduceIte, hn0, d, show n - 1 + 1 = n by omega,
        hiccupCompl_succ_eq hq hn1, Nat.cast_add, add_sub_cancel_left]
  have hconst : HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℂ) * z ^ n else 0) 1 := by
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp [hn0]
  have hd : HasSum (fun n ↦ d n * z ^ n) ((1 - z) * S - 1) := by
    refine (hd_step.sub hconst).congr_fun fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [d]
    · simp [d, hn0]
  have h2 := hasSum_one_sub_pow_mul_complex q hd
  have hones : HasSum (fun n ↦ (if n = 0 then (0 : ℂ) else 1) * z ^ n)
      ((1 - z ^ q) * ((1 - z) * S - 1)) := by
    refine h2.congr_fun fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [d, show ¬ q ≤ 0 by omega]
    · congr 1
      simp only [hn0, ↓reduceIte, d]
      rcases lt_or_ge n q with hlt | hge
      · have hnot : ¬ q ≤ n := by omega
        have hdiv : (n + q - 1) / q = 1 :=
          le_antisymm (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)))
            (Nat.div_pos (by omega) hq)
        simp [hnot, hdiv]
      · simp only [hge, ↓reduceIte]
        rcases eq_or_lt_of_le hge with rfl | hgt
        · have hdiv : (q + q - 1) / q = 1 :=
            le_antisymm (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)))
              (Nat.div_pos (by omega) hq)
          simp [hdiv]
        · have hsub0 : n - q ≠ 0 := by omega
          simp only [hsub0, ↓reduceIte]
          have hdiv : (n + q - 1) / q = (n - q + q - 1) / q + 1 := by
            rw [show n + q - 1 = (n - q + q - 1) + q by omega, Nat.add_div_right _ hq]
          rw [hdiv, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
  have h3 := hasSum_one_sub_pow_mul_complex 1 hones
  rw [pow_one] at h3
  have hsingle : HasSum (fun n : ℕ ↦ if n = 1 then z else (0 : ℂ))
      ((1 - z) * ((1 - z ^ q) * ((1 - z) * S - 1))) := by
    refine h3.congr_fun fun n ↦ ?_
    rcases n with _ | _ | k <;> simp
  have heq : (1 - z) * ((1 - z ^ q) * ((1 - z) * S - 1)) = z :=
    hsingle.unique (hasSum_ite_eq (1 : ℕ) z)
  have h1z : 1 - z ≠ 0 := one_sub_ne_zero_of_norm_lt_one hz
  have h1zq : 1 - z ^ q ≠ 0 := one_sub_pow_ne_zero_of_norm_lt_one hq hz
  have hS : S = (1 - z)⁻¹ + z / ((1 - z) ^ 2 * (1 - z ^ q)) := by
    field_simp [h1z, h1zq]
    linear_combination heq
  rwa [← hS]

/-- `tsum` evaluation of $G_q(z) = \sum_{m = 0}^\infty c_q(m + 1) z^m$ for $\lVert z \rVert < 1$
($q \ge 1$). -/
theorem tsum_hiccupCompl_mul_pow {q : ℕ} {z : ℂ} (hq : 1 ≤ q) (hz : ‖z‖ < 1) :
    (∑' m : ℕ, (hiccupCompl q (m + 1) : ℂ) * z ^ m) =
      (1 - z)⁻¹ + z / ((1 - z) ^ 2 * (1 - z ^ q)) :=
  (hasSum_hiccupCompl_mul_pow hq hz).tsum_eq

/-! #### Specialization `q = 3` and `A008748` Partitions -/

/-- Cleared-denominator generating function identity for $1 + X G_3(X)$ over any commutative ring
`R`: $(1 - X)(1 - X^2)(1 - X^3)(1 + X G_3(X)) = 1 + X^5$. -/
theorem prod_one_sub_X_mul_one_add_X_mul_hiccupComplSeries_three (R : Type*) [CommRing R] :
    (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
        (1 + PowerSeries.X * hiccupComplSeries R 3) =
      1 + PowerSeries.X ^ 5 := by
  have h3 := one_sub_X_sq_mul_one_sub_X_pow_mul_hiccupComplSeries R (q := 3) (by decide)
  calc
    (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
        (1 + PowerSeries.X * hiccupComplSeries R 3)
      = (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) +
          (1 + PowerSeries.X) * PowerSeries.X *
            ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 3) * hiccupComplSeries R 3) := by ring
    _ = (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) +
          (1 + PowerSeries.X) * PowerSeries.X *
            ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 3) + PowerSeries.X) := by rw [h3]
    _ = 1 + PowerSeries.X ^ 5 := by ring

/-- Rational formal power series representation of $1 + X G_3(X)$ over any commutative ring `R`
(including `ℚ`) via `Ring.inverse`. -/
theorem one_add_X_mul_hiccupComplSeries_three_eq_inverse (R : Type*) [CommRing R] :
    1 + PowerSeries.X * hiccupComplSeries R 3 =
      (1 + PowerSeries.X ^ 5) *
        Ring.inverse ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3)) := by
  set P : PowerSeries R :=
    (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3)
  have hP : IsUnit P :=
    ((isUnit_one_sub_X R).mul (isUnit_one_sub_X_pow R (by decide))).mul
      (isUnit_one_sub_X_pow R (by decide))
  refine hP.mul_left_cancel ?_
  rw [prod_one_sub_X_mul_one_add_X_mul_hiccupComplSeries_three R, mul_left_comm,
    Ring.mul_inverse_cancel _ hP, mul_one]

/-- Analytic generating function $1 + \sum_{j \ge 1} c_3(j) z^j = (1 + z^5) / ((1 - z)(1 - z^2)
(1 - z^3))$ for $\lVert z \rVert < 1$ in $\mathbb{C}$. -/
theorem hasSum_one_add_hiccupCompl_three {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ ↦ (if j = 0 then (1 : ℂ) else (hiccupCompl 3 j : ℂ)) * z ^ j)
      ((1 + z ^ 5) / ((1 - z) * (1 - z ^ 2) * (1 - z ^ 3))) := by
  have hg := (hasSum_hiccupCompl_mul_pow (q := 3) (by decide) hz).mul_left z
  let f : ℕ → ℂ := fun j ↦ (if j = 0 then (1 : ℂ) else (hiccupCompl 3 j : ℂ)) * z ^ j
  have hf_shift : HasSum (fun m ↦ f (m + 1))
      (z * ((1 - z)⁻¹ + z / ((1 - z) ^ 2 * (1 - z ^ 3)))) := by
    refine hg.congr_fun fun m ↦ ?_
    simp only [f, Nat.succ_ne_zero, ↓reduceIte, pow_succ]
    ring
  have hf : HasSum f (z * ((1 - z)⁻¹ + z / ((1 - z) ^ 2 * (1 - z ^ 3))) + 1) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
    simpa [f] using hf_shift
  have h1 : 1 - z ≠ 0 := one_sub_ne_zero_of_norm_lt_one hz
  have h2 : 1 - z ^ 2 ≠ 0 := one_sub_pow_ne_zero_of_norm_lt_one (by decide) hz
  have h3 : 1 - z ^ 3 ≠ 0 := one_sub_pow_ne_zero_of_norm_lt_one (by decide) hz
  have halg : z * ((1 - z)⁻¹ + z / ((1 - z) ^ 2 * (1 - z ^ 3))) + 1 =
      (1 + z ^ 5) / ((1 - z) * (1 - z ^ 2) * (1 - z ^ 3)) := by
    have h12 : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
    have h1zplus : 1 + z ≠ 0 := fun h0 ↦ h2 (by rw [h12, h0, mul_zero])
    rw [h12]
    field_simp [h1, h1zplus, h3]
    ring
  rwa [halg] at hf

/-- Closed floor formula $c_3(j) = 1 + \lfloor j(j + 1) / 6 \rfloor$ for $j \ge 1$. -/
theorem hiccupCompl_three_eq {j : ℕ} (hj : 1 ≤ j) :
    hiccupCompl 3 j = 1 + j * (j + 1) / 6 := by
  set m := (j - 1) / 3
  set r := (j - 1) % 3
  have hr : r < 3 := Nat.mod_lt _ (by decide)
  have hdiv : j - 1 = 3 * m + r := (Nat.div_add_mod (j - 1) 3).symm
  rw [hiccupCompl_eq_closed (by decide) hj hdiv hr]
  have hj_eq : j = 3 * m + r + 1 := by omega
  rw [hj_eq]
  rcases Nat.even_or_odd m with ⟨k, hm⟩ | ⟨k, hm⟩
  · rw [hm]
    have htri : (k + k) * (k + k + 1) / 2 = k * (2 * k + 1) := by
      rw [show (k + k) * (k + k + 1) = 2 * (k * (2 * k + 1)) by ring,
        Nat.mul_div_right _ (by decide)]
    rw [htri]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with hr0 | hr1 | hr2
    · rw [hr0, show (3 * (k + k) + 0 + 1) * (3 * (k + k) + 0 + 1 + 1) =
        2 + 6 * (3 * k * (2 * k + 1)) by ring, Nat.add_mul_div_left _ _ (by decide)]
      simp; ring
    · rw [hr1, show (3 * (k + k) + 1 + 1) * (3 * (k + k) + 1 + 1 + 1) =
        6 * (3 * k * (2 * k + 1) + (2 * k + 1)) by ring, Nat.mul_div_right _ (by decide)]
      ring
    · rw [hr2, show (3 * (k + k) + 2 + 1) * (3 * (k + k) + 2 + 1 + 1) =
        6 * (3 * k * (2 * k + 1) + 2 * (2 * k + 1)) by ring, Nat.mul_div_right _ (by decide)]
      ring
  · rw [hm]
    have htri : (2 * k + 1) * (2 * k + 1 + 1) / 2 = (2 * k + 1) * (k + 1) := by
      rw [show (2 * k + 1) * (2 * k + 1 + 1) = 2 * ((2 * k + 1) * (k + 1)) by ring,
        Nat.mul_div_right _ (by decide)]
    rw [htri]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with hr0 | hr1 | hr2
    · rw [hr0, show (3 * (2 * k + 1) + 0 + 1) * (3 * (2 * k + 1) + 0 + 1 + 1) =
        2 + 6 * (3 * (2 * k + 1) * (k + 1)) by ring, Nat.add_mul_div_left _ _ (by decide)]
      simp; ring
    · rw [hr1, show (3 * (2 * k + 1) + 1 + 1) * (3 * (2 * k + 1) + 1 + 1 + 1) =
        0 + 6 * (3 * (2 * k + 1) * (k + 1) + (2 * k + 2)) by ring,
        Nat.add_mul_div_left _ _ (by decide)]
      simp; ring
    · rw [hr2, show (3 * (2 * k + 1) + 2 + 1) * (3 * (2 * k + 1) + 2 + 1 + 1) =
        0 + 6 * (3 * (2 * k + 1) * (k + 1) + 2 * (2 * k + 2)) by ring,
        Nat.add_mul_div_left _ _ (by decide)]
      simp; ring

/-- Rational-floor formulation $c_3(j) = 1 + \lfloor j(j + 1) / 6 \rfloor$ in $\mathbb{Z}$ for
$j \ge 1$. -/
theorem intCast_hiccupCompl_three_eq_floor {j : ℕ} (hj : 1 ≤ j) :
    (hiccupCompl 3 j : ℤ) = 1 + ⌊((j : ℚ) * (j + 1)) / 6⌋ := by
  rw [hiccupCompl_three_eq hj, Nat.cast_add, Nat.cast_one]
  congr 1
  symm
  rw [Int.floor_eq_iff]
  have h1 : (j * (j + 1) / 6) * 6 ≤ j * (j + 1) := Nat.div_mul_le_self _ 6
  have h2 : j * (j + 1) < (j * (j + 1) / 6 + 1) * 6 := by
    simpa [Nat.mul_comm] using Nat.lt_mul_div_succ (j * (j + 1)) (by decide : 0 < 6)
  rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Verification of the first ten missing positive integers of $a_3$:
$1, 2, 3, 4, 6, 8, 10, 13, 16, 19$. -/
theorem map_hiccupCompl_three_ten :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (hiccupCompl 3) =
      [1, 2, 3, 4, 6, 8, 10, 13, 16, 19] := by
  have eval10 : ∀ j ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ),
      hiccupCompl 3 j = 1 + j * (j + 1) / 6 := fun j hj ↦
    hiccupCompl_three_eq (by simp at hj; omega)
  rw [List.map_congr_left eval10]
  decide

/-- Bijection between multiplicity tuples $(a, b, c, d) \in \mathbb{N}^4$ satisfying $d \le 1$ and
$a + 2 b + 3 c + 5 d = j$ and multisets of parts from $\{1, 2, 3, 5\}$ containing at most one $5$
and summing to $j$. -/
def hiccupThreePartTupleEquivMultiset (j : ℕ) :
    {p : ℕ × ℕ × ℕ × ℕ | p.2.2.2 ≤ 1 ∧ p.1 + 2 * p.2.1 + 3 * p.2.2.1 + 5 * p.2.2.2 = j} ≃
      {m : Multiset ℕ |
        (∀ x ∈ m, x ∈ ({1, 2, 3, 5} : Finset ℕ)) ∧ m.count 5 ≤ 1 ∧ m.sum = j} where
  toFun p :=
    ⟨Multiset.replicate p.1.1 1 + Multiset.replicate p.1.2.1 2 +
        Multiset.replicate p.1.2.2.1 3 + Multiset.replicate p.1.2.2.2 5, by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        simp only [Multiset.mem_add] at hx
        rcases hx with ((hx | hx) | hx) | hx <;> simp [Multiset.eq_of_mem_replicate hx]
      · simp [Multiset.count_add, Multiset.count_replicate, p.2.1]
      · simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
        linarith [p.2.2]⟩
  invFun m :=
    ⟨(m.1.count 1, m.1.count 2, m.1.count 3, m.1.count 5), by
      refine ⟨m.2.2.1, ?_⟩
      have hdecomp : m.1 = Multiset.replicate (m.1.count 1) 1 +
          Multiset.replicate (m.1.count 2) 2 + Multiset.replicate (m.1.count 3) 3 +
          Multiset.replicate (m.1.count 5) 5 := by
        ext x
        simp only [Multiset.count_add, Multiset.count_replicate]
        by_cases hx : x ∈ ({1, 2, 3, 5} : Finset ℕ)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> simp
        · have h0 : m.1.count x = 0 := Multiset.count_eq_zero.mpr fun hmem ↦ hx (m.2.1 x hmem)
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          rcases hx with ⟨h1, h2, h3, h5⟩
          simp [h0, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h5]
      have hsum := congrArg Multiset.sum hdecomp
      rw [m.2.2.2] at hsum
      simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
      linarith⟩
  left_inv p := by ext <;> simp [Multiset.count_add, Multiset.count_replicate]
  right_inv m := by
    ext x
    simp only [Multiset.count_add, Multiset.count_replicate]
    by_cases hx : x ∈ ({1, 2, 3, 5} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    · have h0 : m.1.count x = 0 := Multiset.count_eq_zero.mpr fun hmem ↦ hx (m.2.1 x hmem)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rcases hx with ⟨h1, h2, h3, h5⟩
      simp [h0, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h5]

@[simp]
theorem hiccupThreePartTupleEquivMultiset_apply (j : ℕ)
    (p : {p : ℕ × ℕ × ℕ × ℕ | p.2.2.2 ≤ 1 ∧ p.1 + 2 * p.2.1 + 3 * p.2.2.1 + 5 * p.2.2.2 = j}) :
    (hiccupThreePartTupleEquivMultiset j p).1 =
      Multiset.replicate p.1.1 1 + Multiset.replicate p.1.2.1 2 +
        Multiset.replicate p.1.2.2.1 3 + Multiset.replicate p.1.2.2.2 5 := rfl

@[simp]
theorem hiccupThreePartTupleEquivMultiset_symm_apply (j : ℕ)
    (m : {m : Multiset ℕ |
      (∀ x ∈ m, x ∈ ({1, 2, 3, 5} : Finset ℕ)) ∧ m.count 5 ≤ 1 ∧ m.sum = j}) :
    ((hiccupThreePartTupleEquivMultiset j).symm m).1 =
      (m.1.count 1, m.1.count 2, m.1.count 3, m.1.count 5) := rfl

private def partStepFinset {α : Type*} (c : ℕ) (S : ℕ → Finset α) (w : α → ℕ) (j : ℕ) :
    Finset (ℕ × α) :=
  (Finset.Iic j ×ˢ S j).filter fun p ↦ c * p.1 + w p.2 = j

private lemma mem_partStepFinset {α : Type*} {c : ℕ} {S : ℕ → Finset α} {w : α → ℕ}
    {j : ℕ} {p : ℕ × α} :
    p ∈ partStepFinset c S w j ↔ p.1 ≤ j ∧ p.2 ∈ S j ∧ c * p.1 + w p.2 = j := by
  simp only [partStepFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
  tauto

private lemma card_partStepFinset_eq {α : Type*} {c : ℕ} (hc : 1 ≤ c)
    {S : ℕ → Finset α} (hS : ∀ n a, a ∈ S n ↔ a ∈ S 0)
    (w : α → ℕ) (j : ℕ) :
    ((partStepFinset c S w j).card : ℤ) -
        (if c ≤ j then ((partStepFinset c S w (j - c)).card : ℤ) else 0) =
      ((S j).filter fun a ↦ w a = j).card := by
  classical
  have hSmono : ∀ {m n a}, a ∈ S m ↔ a ∈ S n := fun {m n a} ↦ (hS m a).trans (hS n a).symm
  rcases lt_or_ge j c with hlt | hge
  · simp only [not_le.mpr hlt, ↓reduceIte, sub_zero, Nat.cast_inj]
    refine Finset.card_nbij' (fun p ↦ p.2) (fun a ↦ (0, a)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, mem_partStepFinset] at hp
      have hp0 : p.1 = 0 := by nlinarith [hp.2.2]
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨hp.2.1, by simpa [hp0] using hp.2.2⟩
    · intro a ha
      rw [Finset.mem_coe, Finset.mem_filter] at ha
      rw [Finset.mem_coe, mem_partStepFinset]
      exact ⟨Nat.zero_le j, ha.1, by simp [ha.2]⟩
    · intro p hp
      rw [Finset.mem_coe, mem_partStepFinset] at hp
      have hp0 : p.1 = 0 := by nlinarith [hp.2.2]
      ext <;> [exact hp0.symm; rfl]
    · intro _ _; rfl
  · simp only [hge, ↓reduceIte, sub_eq_iff_eq_add]
    norm_cast
    rw [← Finset.card_filter_add_card_filter_not (fun p : ℕ × α ↦ p.1 = 0)
      (s := partStepFinset c S w j)]
    congr 1
    · refine Finset.card_nbij' (fun p ↦ p.2) (fun a ↦ (0, a)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, mem_partStepFinset] at hp
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨hp.1.2.1, by simpa [hp.2] using hp.1.2.2⟩
      · intro a ha
        rw [Finset.mem_coe, Finset.mem_filter] at ha
        simp only [Finset.mem_coe, Finset.mem_filter, mem_partStepFinset]
        exact ⟨⟨Nat.zero_le j, ha.1, by simp [ha.2]⟩, True.intro⟩
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter] at hp
        ext <;> [exact hp.2.symm; rfl]
      · intro _ _; rfl
    · refine Finset.card_nbij' (fun p ↦ (p.1 - 1, p.2)) (fun p ↦ (p.1 + 1, p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, mem_partStepFinset] at hp ⊢
        rcases hp with ⟨⟨_, hSmem, hsum⟩, ha0⟩
        have hsum' : c * (p.1 - 1) + w p.2 = j - c := by
          have : c * p.1 = c * (p.1 - 1) + c := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
          omega
        exact ⟨by nlinarith, hSmono.mp hSmem, hsum'⟩
      · intro p hp
        rw [Finset.mem_coe, mem_partStepFinset] at hp
        simp only [Finset.mem_coe, Finset.mem_filter, mem_partStepFinset]
        have hsum' : c * (p.1 + 1) + w p.2 = j := by rw [Nat.mul_add_one]; omega
        exact ⟨⟨by nlinarith, hSmono.mp hp.2.1, hsum'⟩, by omega⟩
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, mem_partStepFinset] at hp
        ext <;> [dsimp only; rfl]
        omega
      · intro p _; ext <;> [dsimp only; rfl]; omega

private def part1235Finset (j : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.Iic j ×ˢ (Finset.Iic j ×ˢ (Finset.Iic j ×ˢ Finset.Iic 1))).filter
    fun p ↦ p.1 + 2 * p.2.1 + 3 * p.2.2.1 + 5 * p.2.2.2 = j

private def part5Finset (j : ℕ) : Finset ℕ :=
  (Finset.Iic 1).filter fun d ↦ 5 * d = j

private lemma natCard_partTuple_eq_card_part1235Finset (j : ℕ) :
    Nat.card {p : ℕ × ℕ × ℕ × ℕ |
      p.2.2.2 ≤ 1 ∧ p.1 + 2 * p.2.1 + 3 * p.2.2.1 + 5 * p.2.2.2 = j} =
      (part1235Finset j).card := by
  have heq :
      {p : ℕ × ℕ × ℕ × ℕ |
        p.2.2.2 ≤ 1 ∧ p.1 + 2 * p.2.1 + 3 * p.2.2.1 + 5 * p.2.2.2 = j} ≃
        {p // p ∈ part1235Finset j} :=
    Equiv.subtypeEquivRight fun p ↦ by
      simp only [Set.mem_ofPred_eq, part1235Finset, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Iic]
      exact ⟨fun ⟨hd, hsum⟩ ↦ ⟨⟨by omega, by omega, by omega, hd⟩, hsum⟩,
        fun ⟨⟨_, _, _, hd⟩, hsum⟩ ↦ ⟨hd, hsum⟩⟩
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma card_part5Finset (j : ℕ) :
    ((part5Finset j).card : ℤ) = PowerSeries.coeff j (1 + (PowerSeries.X : PowerSeries ℤ) ^ 5) := by
  have h1 : Finset.Iic (1 : ℕ) = {0, 1} := by decide
  rw [part5Finset, h1, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  rcases eq_or_ne j 0 with rfl | hj0
  · decide
  · rcases eq_or_ne j 5 with rfl | hj5
    · decide
    · simp only [hj0, hj5, ↓reduceIte, add_zero]
      have hempty : ({0, 1} : Finset ℕ).filter (fun d ↦ 5 * d = j) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl <;> omega
      simp [hempty]

private lemma card_part1235Finset_eq_coeff (j : ℕ) :
    ((part1235Finset j).card : ℤ) =
      PowerSeries.coeff j (1 + PowerSeries.X * hiccupComplSeries ℤ 3) := by
  let S235 : ℕ → Finset (ℕ × ℕ × ℕ) := fun _ ↦
    Finset.Iic j ×ˢ (Finset.Iic j ×ˢ Finset.Iic 1)
  let S35 : ℕ → Finset (ℕ × ℕ) := fun _ ↦ Finset.Iic j ×ˢ Finset.Iic 1
  let S5 : ℕ → Finset ℕ := fun _ ↦ Finset.Iic 1
  let w235 : ℕ × ℕ × ℕ → ℕ := fun q ↦ 2 * q.1 + 3 * q.2.1 + 5 * q.2.2
  let w35 : ℕ × ℕ → ℕ := fun q ↦ 3 * q.1 + 5 * q.2
  let w5 : ℕ → ℕ := fun d ↦ 5 * d
  have hpart1 : part1235Finset j = partStepFinset 1 S235 w235 j := by
    ext p
    simp only [part1235Finset, mem_partStepFinset, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Iic, S235, w235, one_mul]
    exact ⟨fun ⟨⟨hp1, hb, hc, hd⟩, hsum⟩ ↦ ⟨hp1, ⟨by omega, by omega, hd⟩, by omega⟩,
      fun ⟨hp1, ⟨_, _, hd⟩, hsum⟩ ↦ ⟨⟨hp1, by omega, by omega, hd⟩, by omega⟩⟩
  have hpart2 : ∀ n ≤ j,
      (S235 n).filter (fun a ↦ w235 a = n) = partStepFinset 2 S35 w35 n := by
    intro n hn
    ext q
    simp only [mem_partStepFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic,
      S235, S35, w235, w35]
    exact ⟨fun ⟨⟨hq1, hq2, hq3⟩, hsum⟩ ↦ ⟨by omega, ⟨by omega, hq3⟩, by omega⟩,
      fun ⟨hq1, ⟨_, hq3⟩, hsum⟩ ↦ ⟨⟨by omega, by omega, hq3⟩, by omega⟩⟩
  have hpart3 : ∀ n ≤ j,
      (S35 n).filter (fun a ↦ w35 a = n) = partStepFinset 3 S5 w5 n := by
    intro n hn
    ext q
    simp only [mem_partStepFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic,
      S35, S5, w35, w5]
    exact ⟨fun ⟨⟨hq1, hq2⟩, hsum⟩ ↦ ⟨by omega, hq2, by omega⟩,
      fun ⟨hq1, hq2, hsum⟩ ↦ ⟨⟨by omega, hq2⟩, by omega⟩⟩
  have hpart5 : ∀ n, (S5 n).filter (fun d ↦ w5 d = n) = part5Finset n := fun _ ↦ rfl
  let F1235 : PowerSeries ℤ := PowerSeries.mk fun n ↦ (partStepFinset 1 S235 w235 n).card
  let F235 : PowerSeries ℤ := PowerSeries.mk fun n ↦ (partStepFinset 2 S35 w35 n).card
  let F35 : PowerSeries ℤ := PowerSeries.mk fun n ↦ (partStepFinset 3 S5 w5 n).card
  let F5 : PowerSeries ℤ := PowerSeries.mk fun n ↦ (part5Finset n).card
  have hdvd1 : PowerSeries.X ^ (j + 1) ∣ (1 - PowerSeries.X) * F1235 - F235 := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, sub_eq_zero, ← pow_one (PowerSeries.X : PowerSeries ℤ), coeff_one_sub_X_pow_mul]
    simp only [F1235, F235, PowerSeries.coeff_mk]
    rw [card_partStepFinset_eq (c := 1) le_rfl (fun _ _ ↦ Iff.rfl) w235 n,
      hpart2 n (Nat.lt_succ_iff.mp hn)]
  have hdvd2 : PowerSeries.X ^ (j + 1) ∣ (1 - PowerSeries.X ^ 2) * F235 - F35 := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, sub_eq_zero, coeff_one_sub_X_pow_mul]
    simp only [F235, F35, PowerSeries.coeff_mk]
    rw [card_partStepFinset_eq (c := 2) (by decide) (fun _ _ ↦ Iff.rfl) w35 n,
      hpart3 n (Nat.lt_succ_iff.mp hn)]
  have h3 : (1 - PowerSeries.X ^ 3) * F35 = F5 := by
    ext n
    rw [coeff_one_sub_X_pow_mul]
    simp only [F35, F5, PowerSeries.coeff_mk]
    rw [card_partStepFinset_eq (c := 3) (by decide) (fun _ _ ↦ Iff.rfl) w5 n, hpart5 n]
  have h5 : F5 = 1 + PowerSeries.X ^ 5 := by
    ext n; rw [PowerSeries.coeff_mk]; exact card_part5Finset n
  have hdvd : PowerSeries.X ^ (j + 1) ∣
      (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) * F1235 -
        (1 + PowerSeries.X ^ 5) := by
    have hid :
        (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) * F1235 -
            (1 + PowerSeries.X ^ 5) =
          (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
              ((1 - PowerSeries.X) * F1235 - F235) +
            (1 - PowerSeries.X ^ 3) * ((1 - PowerSeries.X ^ 2) * F235 - F35) +
            ((1 - PowerSeries.X ^ 3) * F35 - (1 + PowerSeries.X ^ 5)) := by ring
    rw [hid]
    refine dvd_add (dvd_add (dvd_mul_of_dvd_right hdvd1 _) (dvd_mul_of_dvd_right hdvd2 _)) ?_
    rw [h3, h5, sub_self]
    exact dvd_zero _
  have hunit : IsUnit
      ((1 - (PowerSeries.X : PowerSeries ℤ)) * (1 - PowerSeries.X ^ 2) *
        (1 - PowerSeries.X ^ 3)) :=
    ((isUnit_one_sub_X ℤ).mul (isUnit_one_sub_X_pow ℤ (by decide))).mul
      (isUnit_one_sub_X_pow ℤ (by decide))
  have hdvd_diff : PowerSeries.X ^ (j + 1) ∣
      F1235 - (1 + PowerSeries.X * hiccupComplSeries ℤ 3) := by
    rw [← prod_one_sub_X_mul_one_add_X_mul_hiccupComplSeries_three ℤ, ← mul_sub] at hdvd
    obtain ⟨u, hu⟩ := hunit
    rw [← hu] at hdvd
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using
      dvd_mul_of_dvd_right hdvd (u⁻¹ : (PowerSeries ℤ)ˣ).val
  have hc0 : PowerSeries.coeff j (F1235 - (1 + PowerSeries.X * hiccupComplSeries ℤ 3)) = 0 :=
    PowerSeries.X_pow_dvd_iff.mp hdvd_diff j (Nat.lt_succ_self j)
  rw [map_sub, sub_eq_zero] at hc0
  simpa [F1235, hpart1] using hc0

/-- Partition interpretation of $c_3(j)$ ($j \ge 1$) via multiplicity tuples: $c_3(j)$ equals the
number of tuples $(a, b, c, d) \in \mathbb{N}^4$ with $d \le 1$ and $a + 2 b + 3 c + 5 d = j$. -/
theorem hiccupCompl_three_eq_natCard_partTuple {j : ℕ} (hj : 1 ≤ j) :
    hiccupCompl 3 j =
      Nat.card {p : ℕ × ℕ × ℕ × ℕ |
        p.2.2.2 ≤ 1 ∧ p.1 + 2 * p.2.1 + 3 * p.2.2.1 + 5 * p.2.2.2 = j} := by
  rw [natCard_partTuple_eq_card_part1235Finset]
  have h := card_part1235Finset_eq_coeff j
  rw [map_add, PowerSeries.coeff_one, ite_eq_right (by omega), zero_add,
    ← pow_one (PowerSeries.X : PowerSeries ℤ), PowerSeries.coeff_X_pow_mul',
    ite_eq_left hj, coeff_hiccupComplSeries, Nat.sub_add_cancel hj] at h
  exact Int.ofNat.inj h.symm

/-- Partition interpretation of $c_3(j)$ ($j \ge 1$) via multisets: $c_3(j)$ equals the number of
multisets of parts in $\{1, 2, 3, 5\}$ containing at most one part $5$ and summing to $j$. -/
theorem hiccupCompl_three_eq_natCard_multiset {j : ℕ} (hj : 1 ≤ j) :
    hiccupCompl 3 j =
      Nat.card {m : Multiset ℕ |
        (∀ x ∈ m, x ∈ ({1, 2, 3, 5} : Finset ℕ)) ∧ m.count 5 ≤ 1 ∧ m.sum = j} := by
  rw [hiccupCompl_three_eq_natCard_partTuple hj]
  exact Nat.card_congr (hiccupThreePartTupleEquivMultiset j)

/-- The $(0, 5, 1, 2)$-hiccup sequence $a_3$ enumerates the positive integers that are not values
of the $\{1, 2, 3, \le 1 \times 5\}$-partition counting function (`OEIS A008748`). -/
theorem hiccupRange_three_eq_compl_partCount :
    hiccupRange 0 5 1 2 =
      {n : ℕ | 1 ≤ n ∧ n ∉ Set.range fun j : ℕ ↦
        Nat.card {m : Multiset ℕ |
          (∀ x ∈ m, x ∈ ({1, 2, 3, 5} : Finset ℕ)) ∧ m.count 5 ≤ 1 ∧ m.sum = j}} := by
  have hrange : (Set.range fun j : ℕ ↦
      Nat.card {m : Multiset ℕ |
        (∀ x ∈ m, x ∈ ({1, 2, 3, 5} : Finset ℕ)) ∧ m.count 5 ≤ 1 ∧ m.sum = j}) =
      hiccupMissingSet 0 5 1 2 := by
    rw [← image_hiccupCompl_Ici_one (q := 3) (by decide)]
    ext n
    simp only [Set.mem_range, Set.mem_image, Set.mem_Ici]
    constructor
    · rintro ⟨j, rfl⟩
      rcases eq_or_ne j 0 with rfl | hj0
      · refine ⟨1, le_rfl, ?_⟩
        rw [hiccupCompl_one, ← Nat.card_congr (hiccupThreePartTupleEquivMultiset 0),
          natCard_partTuple_eq_card_part1235Finset]
        have h0 := card_part1235Finset_eq_coeff 0
        rw [map_add, PowerSeries.coeff_one, ite_eq_left rfl,
          ← pow_one (PowerSeries.X : PowerSeries ℤ), PowerSeries.coeff_X_pow_mul',
          ite_eq_right (by omega), add_zero] at h0
        omega
      · have hj1 : 1 ≤ j := by omega
        exact ⟨j, hj1, hiccupCompl_three_eq_natCard_multiset hj1⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, (hiccupCompl_three_eq_natCard_multiset hj).symm⟩
  rw [hrange]
  ext n
  simp only [Set.mem_ofPred_eq, mem_hiccupMissingSet_iff, not_and, not_not]
  constructor
  · intro hn
    rcases mem_hiccupRange_iff.mp hn with ⟨i, hi, rfl⟩
    have := le_hiccupSeq (j := 0) (x := 5) (y := 1) (z := 2) hi
    exact ⟨by omega, fun _ ↦ hiccupSeq_mem_hiccupRange hi⟩
  · exact fun ⟨hn1, h⟩ ↦ h hn1

end MissingValuesGF

end HiccupSequence
