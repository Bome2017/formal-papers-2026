module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Iju, Takashi Nakamura, "Double
   $L$-values of Negative Weight Admitting Series Representations", arXiv:2607.15037,
   https://arxiv.org/abs/2607.15037. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import PaperLib.Data.Nat.Popcount
public import PaperLib.NumberTheory.Cyclotomic.PrimeAutomorphism
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

import TauCeti.NumberTheory.Cyclotomic.Adjoin

/-!
# Thue–Morse Preliminaries and Periodic Cyclotomic Coefficient Sequences

This module formalizes Section 2 and the periodic-sequence construction and non-vanishing theory of
Section 3 from Daiki Iju and Takashi Nakamura, *Double $L$-values of Negative Weight Admitting
Series Representations* (`arXiv:2607.15037`, `IN_paper.tex` lines 143–269), proved in Lean with
standard axioms.

For each integer $l \ge 0$, the paper constructs periodic sequences $f_1$ and $f_2$ of period
$2^{l+3}$ taking values in $\mathbb{Q}$ and the $2^{l+2}$-th cyclotomic field
$\mathbb{Q}(\xi_{2^{l+2}}) \subseteq \mathbb{C}$, where $\xi_m = \exp(2\pi i / m)$:
- Section 2 introduces the sets $O, E \subseteq \mathbb{N}$ of odious and evil integers, the
  $\{0, 1\}$-valued Thue–Morse sequence $t_j$, Prouhet's equal-power-sum partition of
  $\{0, 1, \dots, 2^l - 1\}$ for $0 \le k < l$, and explicit numerical evaluations at $l = 2, 3$.
- Section 3 defines the indicator sequence $f_1 \in \mathcal{F}(\mathfrak{R}_{2^{l+3}}; \mathbb{Q})$
  and character sums $g_{j1}, g_{j2} \in \mathcal{F}(\mathfrak{R}_{2^{l+3}};
  \mathbb{Q}(\xi_{2^{l+2}}))$ and $h_j \in \mathcal{F}(\mathfrak{R}_{2^{l+2}};
  \mathbb{Q}(\xi_{2^{l+2}}))$, forms
  $f_2 = \sum_{j=0}^{2^l - 1} (-1)^{t_j} (g_{j1} + g_{j2} - h_j)$, evaluates $g_{j1}, g_{j2}, h_j$
  in closed piecewise form on $\mathbb{Z}$ and $\mathbb{N}$, lifts all sequences into
  `Complex.cyclotomicIntermediateField (2 ^ (l + 2))`, and proves that $f_1$ and $f_2$ take nonzero
  values at infinitely many natural numbers for all $l \ge 0$.

## Main declarations

- `Papers.arxiv_2607_15037.odiousSet`, `Papers.arxiv_2607_15037.evilSet`,
  `Papers.arxiv_2607_15037.thueMorseSeq`: odious and evil sets and the $\{0, 1\}$-valued
  Thue–Morse sequence, bridged to `TauCeti.thueMorse` and `TauCeti.thueMorseSign`.
- `Papers.arxiv_2607_15037.prouhetSetA`, `Papers.arxiv_2607_15037.prouhetSetB`,
  `Papers.arxiv_2607_15037.sum_prouhetSetA_pow_eq_sum_prouhetSetB_pow`,
  `Papers.arxiv_2607_15037.sum_neg_one_pow_thueMorseSeq_mul_pow_eq_zero`,
  `Papers.arxiv_2607_15037.sum_neg_one_pow_thueMorseSeq_mul_pow_self_ne_zero`: Prouhet's dyadic
  equal-power-sum partition, vanishing of signed power sums for $k < l$, and sharpness at $k = l$.
- `Papers.arxiv_2607_15037.cyclotomicIntermediateField_two_pow_eq_adjoin_exp`,
  `Papers.arxiv_2607_15037.I_mem_cyclotomicIntermediateField_two_pow_add_two`: identification of
  `Complex.cyclotomicIntermediateField (2 ^ (l + 2))` with $\mathbb{Q}(\exp(2\pi i / 2^{l+2}))$ and
  membership $i \in \mathbb{Q}(\xi_{2^{l+2}})$.
- `Papers.arxiv_2607_15037.seqF1`, `Papers.arxiv_2607_15037.seqG1`,
  `Papers.arxiv_2607_15037.seqG2`, `Papers.arxiv_2607_15037.seqH`,
  `Papers.arxiv_2607_15037.seqF2`, and their `Complex.cyclotomicIntermediateField (2 ^ (l + 2))`
  lifts `seqF1Field`, `seqG1Field`, `seqG2Field`, `seqHField`, `seqF2Field`.
- `Papers.arxiv_2607_15037.seqF2_one_of_one_le`, `Papers.arxiv_2607_15037.seqF2_two_pow_succ`,
  `Papers.arxiv_2607_15037.seqF2_ne_zero`, `Papers.arxiv_2607_15037.infinite_support_seqF2`,
  `Papers.arxiv_2607_15037.infinite_support_seqF1`: non-vanishing and infinite support of $f_2$
  and $f_1$ for all $l \in \mathbb{N}$.

## Source correspondence

- Section 2 (`IN_paper.tex` lines 143–196,
  Example 2.1): `odiousSet`, `evilSet`, `thueMorseSeq`, `neg_one_pow_thueMorseSeq`, `prouhetSetA`,
  `prouhetSetB`, `sum_prouhetSetA_pow_eq_sum_prouhetSetB_pow`,
  `sum_neg_one_pow_thueMorseSeq_mul_pow_eq_zero`, `prouhetSetA_two`, `prouhetSetB_two`,
  `prouhetSetA_three`, `prouhetSetB_three`, and power-sum evaluations at $l = 2, 3$.
- Section 3 (`IN_paper.tex` lines 200–269,
  and line 140): `seqF1`, `seqF1_eq_normalized_char_sum`, `seqG1`, `seqG2`, `seqH`, `seqF2`,
  `seqG1_intCast`, `seqG2_intCast`, `seqH_intCast`, `seqF1Field`–`seqF2Field`,
  `seqF2_one_of_one_le`, `seqF2_two_pow_succ`, `seqF2_ne_zero`, `infinite_support_seqF2`,
  `infinite_support_seqF1`.

## Formalization Notes

1. **Missing normalization factor $1 / 2^{l+3}$ in the character-sum formula for $f_1(m)$
   (`arXiv:2607.15037`, `IN_paper.tex` line 202)**: Line 202 writes
   $f_1(m) := \sum_{k=0}^{2^{l+3}-1} \xi_{2^{l+3}}^{km}$ for the indicator of $m \equiv 0
   \pmod{2^{l+3}}$ (used with value $1$ on line 401). At $m = 0$, the unnormalized sum equals
   $2^{l+3} \ne f_1(0) = 1$ (`unnormalized_char_sum_ne_seqF1_zero`); dividing by $2^{l+3}$ gives the
   indicator (`seqF1_eq_normalized_char_sum`, `seqF1_intCast_eq_normalized_exp_sum`).
2. **Boundary case $l = 0$ in the proof of Lemma 3.1 (`arXiv:2607.15037`, `IN_paper.tex`
   line 266)**: Line 266 evaluates $f_2(1) = (-1)^{t_1}(-h_1(1)) = 1/2$, which requires $1 \le l$
   (`seqF2_one_of_one_le`); at $l = 0$, $f_2(1) = 0 \ne 1/2$ (`seqF2_zero_one`,
   `seqF2_zero_one_ne_half`). Evaluating at $m = 2^{l+1}$ gives $f_2(2^{l+1}) = 1/2$ uniformly for
   all $l \ge 0$ (`seqF2_two_pow_succ`), establishing Lemma 3.1 unconditionally for all $l \in
   \mathbb{N}$ (`seqF2_ne_zero`, `infinite_support_seqF2`).
-/

public section

namespace Papers.arxiv_2607_15037

/-! ### Section 2: Evil and odious numbers, Thue–Morse sequence, and Prouhet's partition -/

/-- The set $O \subseteq \mathbb{N}$ of odious natural numbers, i.e., natural numbers with an odd
number of $1$'s in their binary expansion. -/
def odiousSet : Set ℕ := {n : ℕ | n.IsOdious}

/-- The set $E \subseteq \mathbb{N}$ of evil natural numbers, i.e., natural numbers with an even
number of $1$'s in their binary expansion. -/
def evilSet : Set ℕ := {n : ℕ | n.IsEvil}

/-- Definitional expansion of `odiousSet`. -/
theorem odiousSet_def : odiousSet = {n : ℕ | n.IsOdious} := by rfl

/-- Definitional expansion of `evilSet`. -/
theorem evilSet_def : evilSet = {n : ℕ | n.IsEvil} := by rfl

/-- Membership in `odiousSet` is equivalent to `Nat.IsOdious`. -/
@[simp, grind =]
theorem mem_odiousSet {n : ℕ} : n ∈ odiousSet ↔ n.IsOdious := by rfl

/-- Membership in `evilSet` is equivalent to `Nat.IsEvil`. -/
@[simp, grind =]
theorem mem_evilSet {n : ℕ} : n ∈ evilSet ↔ n.IsEvil := by rfl

/-- The natural number $0$ belongs to `evilSet`. -/
theorem zero_mem_evilSet : 0 ∈ evilSet := by simp

/-- The sets of odious and evil natural numbers are disjoint. -/
theorem disjoint_odiousSet_evilSet : Disjoint odiousSet evilSet :=
  Set.disjoint_left.mpr fun n ho he ↦ Nat.not_isEvil_and_isOdious n ⟨he, ho⟩

/-- Every natural number belongs to either `odiousSet` or `evilSet`. -/
theorem odiousSet_union_evilSet : odiousSet ∪ evilSet = Set.univ := by
  ext n; simp only [Set.mem_union, mem_odiousSet, mem_evilSet, Set.mem_univ, iff_true]
  exact (Nat.isEvil_or_isOdious n).symm

/-- The $\{0, 1\}$-valued Thue–Morse sequence $t_j$ ($j \in \mathbb{N}$), equal to $1$ when $j$ is
odious and $0$ when $j$ is evil. -/
def thueMorseSeq (j : ℕ) : ℕ := if j.IsOdious then 1 else 0

/-- Definitional expansion of `thueMorseSeq`. -/
theorem thueMorseSeq_def (j : ℕ) : thueMorseSeq j = if j.IsOdious then 1 else 0 := by rfl

/-- The Thue–Morse value `thueMorseSeq j` equals $1$ if and only if $j \in \mathrm{odiousSet}$. -/
theorem thueMorseSeq_eq_one_iff {j : ℕ} : thueMorseSeq j = 1 ↔ j ∈ odiousSet := by
  rw [thueMorseSeq_def, mem_odiousSet]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- The Thue–Morse value `thueMorseSeq j` equals $0$ if and only if $j \in \mathrm{evilSet}$. -/
theorem thueMorseSeq_eq_zero_iff {j : ℕ} : thueMorseSeq j = 0 ↔ j ∈ evilSet := by
  rw [thueMorseSeq_def, mem_evilSet, ← Nat.not_isOdious_iff_isEvil]; split_ifs with h
  · exact iff_of_false (by decide) (not_not.mpr h)
  · exact iff_of_true rfl h

/-- The $\{0, 1\}$-valued sequence `thueMorseSeq` agrees with `Bool.toNat` applied to
`TauCeti.thueMorse`. -/
theorem thueMorseSeq_eq_toNat_thueMorse (j : ℕ) :
    thueMorseSeq j = (TauCeti.thueMorse j).toNat := by
  rw [thueMorseSeq_def, TauCeti.thueMorse_def]
  have hiff : j.IsOdious ↔ (Nat.digits 2 j).sum % 2 = 1 := by
    rw [Nat.isOdious_iff, Nat.odd_iff, Nat.popcount_eq_sum_digits_two]
  split_ifs with h
  · simp [hiff.mp h]
  · simp [hiff.not.mp h]

/-- Raising $-1$ in any ring $R$ to `thueMorseSeq j` produces `(TauCeti.thueMorseSign j : R)`. -/
@[simp, grind =]
theorem neg_one_pow_thueMorseSeq {R : Type*} [Ring R] (j : ℕ) :
    (-1 : R) ^ thueMorseSeq j = (TauCeti.thueMorseSign j : R) := by
  rw [thueMorseSeq_eq_toNat_thueMorse, TauCeti.thueMorseSign_def]
  cases TauCeti.thueMorse j <;> simp

/-- At $j = 0$, the $\{0, 1\}$-valued Thue–Morse sequence takes the value $0$. -/
theorem thueMorseSeq_zero : thueMorseSeq 0 = 0 := by
  rw [thueMorseSeq_eq_toNat_thueMorse, TauCeti.thueMorse_zero]; rfl

/-- At $j = 1$, the $\{0, 1\}$-valued Thue–Morse sequence takes the value $1$. -/
theorem thueMorseSeq_one : thueMorseSeq 1 = 1 := by
  rw [thueMorseSeq_eq_toNat_thueMorse, TauCeti.thueMorse_one]; rfl

/-- Prouhet's odious subset $A = \{a \in \{0, \dots, 2^l - 1\} \mid t_a = 1\}$ of $[0, 2^l)$. -/
def prouhetSetA (l : ℕ) : Finset ℕ := (Finset.range (2 ^ l)).filter (fun a ↦ thueMorseSeq a = 1)

/-- Prouhet's evil subset $B = \{b \in \{0, \dots, 2^l - 1\} \mid t_b = 0\}$ of $[0, 2^l)$. -/
def prouhetSetB (l : ℕ) : Finset ℕ := (Finset.range (2 ^ l)).filter (fun b ↦ thueMorseSeq b = 0)

/-- Definitional expansion of `prouhetSetA`. -/
theorem prouhetSetA_def (l : ℕ) :
    prouhetSetA l = (Finset.range (2 ^ l)).filter (fun a ↦ thueMorseSeq a = 1) := by rfl

/-- Definitional expansion of `prouhetSetB`. -/
theorem prouhetSetB_def (l : ℕ) :
    prouhetSetB l = (Finset.range (2 ^ l)).filter (fun b ↦ thueMorseSeq b = 0) := by rfl

/-- Membership characterization for `prouhetSetA l`. -/
@[simp, grind =]
theorem mem_prouhetSetA {l a : ℕ} : a ∈ prouhetSetA l ↔ a < 2 ^ l ∧ thueMorseSeq a = 1 := by
  simp [prouhetSetA_def]

/-- Membership characterization for `prouhetSetB l`. -/
@[simp, grind =]
theorem mem_prouhetSetB {l b : ℕ} : b ∈ prouhetSetB l ↔ b < 2 ^ l ∧ thueMorseSeq b = 0 := by
  simp [prouhetSetB_def]

/-- The Prouhet subsets `prouhetSetA l` and `prouhetSetB l` are disjoint. -/
theorem disjoint_prouhetSetA_prouhetSetB (l : ℕ) : Disjoint (prouhetSetA l) (prouhetSetB l) := by
  refine Finset.disjoint_left.mpr fun n ha hb ↦ ?_
  rw [mem_prouhetSetA] at ha; rw [mem_prouhetSetB] at hb; omega

/-- The Prouhet subsets `prouhetSetA l` and `prouhetSetB l` partition `Finset.range (2 ^ l)`. -/
theorem prouhetSetA_union_prouhetSetB (l : ℕ) :
    prouhetSetA l ∪ prouhetSetB l = Finset.range (2 ^ l) := by
  ext n; simp only [Finset.mem_union, mem_prouhetSetA, mem_prouhetSetB, Finset.mem_range,
    thueMorseSeq_def]; split_ifs <;> omega

private lemma prouhetSetA_eq_filter_thueMorse (l : ℕ) :
    prouhetSetA l = (Finset.range (2 ^ l)).filter (fun a ↦ TauCeti.thueMorse a) := by
  ext a; simp only [mem_prouhetSetA, Finset.mem_filter, Finset.mem_range,
    thueMorseSeq_eq_toNat_thueMorse]; cases TauCeti.thueMorse a <;> simp

private lemma prouhetSetB_eq_filter_not_thueMorse (l : ℕ) :
    prouhetSetB l = (Finset.range (2 ^ l)).filter (fun b ↦ !TauCeti.thueMorse b) := by
  ext b; simp only [mem_prouhetSetB, Finset.mem_filter, Finset.mem_range,
    thueMorseSeq_eq_toNat_thueMorse]; cases TauCeti.thueMorse b <;> simp

/-- Prouhet's equal-power-sum identity: for every $k < l$, the $k$-th power sums over
`prouhetSetA l` and `prouhetSetB l` coincide (with $0^0 = 1$). -/
theorem sum_prouhetSetA_pow_eq_sum_prouhetSetB_pow {l k : ℕ} (hk : k < l) :
    ∑ a ∈ prouhetSetA l, a ^ k = ∑ b ∈ prouhetSetB l, b ^ k := by
  rw [prouhetSetA_eq_filter_thueMorse, prouhetSetB_eq_filter_not_thueMorse]
  exact (TauCeti.sum_filter_not_thueMorse_pow_eq hk).symm

/-- Signed alternating form of Prouhet's identity: in any commutative ring $R$, for all $k < l$,
$\sum_{j=0}^{2^l - 1} (-1)^{t_j} j^k = 0$. -/
theorem sum_neg_one_pow_thueMorseSeq_mul_pow_eq_zero {R : Type*} [CommRing R] {l k : ℕ}
    (hk : k < l) :
    ∑ j ∈ Finset.range (2 ^ l), (-1 : R) ^ thueMorseSeq j * (j : R) ^ k = 0 := by
  simp_rw [neg_one_pow_thueMorseSeq]; exact TauCeti.sum_thueMorseSign_mul_pow_eq_zero hk

/-- Degree sharpness of Prouhet's identity: at the critical exponent $k = l$, the signed $l$-th
power sum $\sum_{j=0}^{2^l - 1} (-1)^{t_j} j^l$ in $\mathbb{Z}$ is nonzero for every $l \in
\mathbb{N}$. -/
theorem sum_neg_one_pow_thueMorseSeq_mul_pow_self_ne_zero (l : ℕ) :
    ∑ j ∈ Finset.range (2 ^ l), (-1 : ℤ) ^ thueMorseSeq j * (j : ℤ) ^ l ≠ 0 := by
  simp_rw [neg_one_pow_thueMorseSeq, Int.cast_id]
  exact TauCeti.sum_thueMorseSign_mul_pow_self_ne_zero l

/-! ### Explicit Prouhet power-sum evaluations at $l = 2$ and $l = 3$ -/

private lemma thueMorse_two_val : TauCeti.thueMorse 2 = true := TauCeti.thueMorse_two_pow 1
private lemma thueMorse_three_val : TauCeti.thueMorse 3 = false := by
  rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, TauCeti.thueMorse_two_mul_add_one, TauCeti.thueMorse_one]
  rfl
private lemma thueMorse_four_val : TauCeti.thueMorse 4 = true := TauCeti.thueMorse_two_pow 2
private lemma thueMorse_five_val : TauCeti.thueMorse 5 = false := by
  rw [show (5 : ℕ) = 2 * 2 + 1 from rfl, TauCeti.thueMorse_two_mul_add_one, thueMorse_two_val]; rfl
private lemma thueMorse_six_val : TauCeti.thueMorse 6 = false := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, TauCeti.thueMorse_two_mul, thueMorse_three_val]
private lemma thueMorse_seven_val : TauCeti.thueMorse 7 = true := by
  rw [show (7 : ℕ) = 2 * 3 + 1 from rfl, TauCeti.thueMorse_two_mul_add_one, thueMorse_three_val]
  rfl

/-- At $l = 2$, Prouhet's odious set `prouhetSetA 2` is $\{1, 2\}$. -/
theorem prouhetSetA_two : prouhetSetA 2 = {1, 2} := by
  rw [prouhetSetA_eq_filter_thueMorse, (by decide : Finset.range (2 ^ 2) = {0, 1, 2, 3})]
  simp [Finset.filter_insert, Finset.filter_singleton, thueMorse_two_val, thueMorse_three_val]

/-- At $l = 2$, Prouhet's evil set `prouhetSetB 2` is $\{0, 3\}$. -/
theorem prouhetSetB_two : prouhetSetB 2 = {0, 3} := by
  rw [prouhetSetB_eq_filter_not_thueMorse, (by decide : Finset.range (2 ^ 2) = {0, 1, 2, 3})]
  simp [Finset.filter_insert, Finset.filter_singleton, thueMorse_two_val, thueMorse_three_val]

/-- At $l = 2$ and $k = 0$, $\sum_{a \in A} a^0 = 1^0 + 2^0 = 2$. -/
theorem sum_prouhetSetA_two_pow_zero : ∑ a ∈ prouhetSetA 2, a ^ 0 = 2 := by
  rw [prouhetSetA_two]; norm_num

/-- At $l = 2$ and $k = 0$, $\sum_{b \in B} b^0 = 0^0 + 3^0 = 2$. -/
theorem sum_prouhetSetB_two_pow_zero : ∑ b ∈ prouhetSetB 2, b ^ 0 = 2 := by
  rw [prouhetSetB_two]; norm_num

/-- At $l = 2$ and $k = 1$, $\sum_{a \in A} a^1 = 1^1 + 2^1 = 3$. -/
theorem sum_prouhetSetA_two_pow_one : ∑ a ∈ prouhetSetA 2, a ^ 1 = 3 := by
  rw [prouhetSetA_two]; norm_num

/-- At $l = 2$ and $k = 1$, $\sum_{b \in B} b^1 = 0^1 + 3^1 = 3$. -/
theorem sum_prouhetSetB_two_pow_one : ∑ b ∈ prouhetSetB 2, b ^ 1 = 3 := by
  rw [prouhetSetB_two]; norm_num

/-- At $l = 3$, Prouhet's odious set `prouhetSetA 3` is $\{1, 2, 4, 7\}$. -/
theorem prouhetSetA_three : prouhetSetA 3 = {1, 2, 4, 7} := by
  have hr : Finset.range (2 ^ 3) = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
  rw [prouhetSetA_eq_filter_thueMorse, hr]
  simp [Finset.filter_insert, Finset.filter_singleton, thueMorse_two_val, thueMorse_three_val,
    thueMorse_four_val, thueMorse_five_val, thueMorse_six_val, thueMorse_seven_val]

/-- At $l = 3$, Prouhet's evil set `prouhetSetB 3` is $\{0, 3, 5, 6\}$. -/
theorem prouhetSetB_three : prouhetSetB 3 = {0, 3, 5, 6} := by
  have hr : Finset.range (2 ^ 3) = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
  rw [prouhetSetB_eq_filter_not_thueMorse, hr]
  simp [Finset.filter_insert, Finset.filter_singleton, thueMorse_two_val, thueMorse_three_val,
    thueMorse_four_val, thueMorse_five_val, thueMorse_six_val, thueMorse_seven_val]

/-- At $l = 3$ and $k = 0$, $\sum_{a \in A} a^0 = 1^0 + 2^0 + 4^0 + 7^0 = 4$. -/
theorem sum_prouhetSetA_three_pow_zero : ∑ a ∈ prouhetSetA 3, a ^ 0 = 4 := by
  rw [prouhetSetA_three]; norm_num

/-- At $l = 3$ and $k = 0$, $\sum_{b \in B} b^0 = 0^0 + 3^0 + 5^0 + 6^0 = 4$. -/
theorem sum_prouhetSetB_three_pow_zero : ∑ b ∈ prouhetSetB 3, b ^ 0 = 4 := by
  rw [prouhetSetB_three]; norm_num

/-- At $l = 3$ and $k = 1$, $\sum_{a \in A} a^1 = 1^1 + 2^1 + 4^1 + 7^1 = 14$. -/
theorem sum_prouhetSetA_three_pow_one : ∑ a ∈ prouhetSetA 3, a ^ 1 = 14 := by
  rw [prouhetSetA_three]; norm_num

/-- At $l = 3$ and $k = 1$, $\sum_{b \in B} b^1 = 0^1 + 3^1 + 5^1 + 6^1 = 14$. -/
theorem sum_prouhetSetB_three_pow_one : ∑ b ∈ prouhetSetB 3, b ^ 1 = 14 := by
  rw [prouhetSetB_three]; norm_num

/-- At $l = 3$ and $k = 2$, $\sum_{a \in A} a^2 = 1^2 + 2^2 + 4^2 + 7^2 = 70$. -/
theorem sum_prouhetSetA_three_pow_two : ∑ a ∈ prouhetSetA 3, a ^ 2 = 70 := by
  rw [prouhetSetA_three]; norm_num

/-- At $l = 3$ and $k = 2$, $\sum_{b \in B} b^2 = 0^2 + 3^2 + 5^2 + 6^2 = 70$. -/
theorem sum_prouhetSetB_three_pow_two : ∑ b ∈ prouhetSetB 3, b ^ 2 = 70 := by
  rw [prouhetSetB_three]; norm_num

/-! ### Section 3: Cyclotomic field $\mathbb{Q}(\xi_{2^{l+2}})$ and character-sum helpers -/

/-- The $2^{l+2}$-th cyclotomic field `Complex.cyclotomicIntermediateField (2 ^ (l + 2))` coincides
with the simple subfield $\mathbb{Q}(\exp(2\pi i / 2^{l+2})) \subseteq \mathbb{C}$. -/
theorem cyclotomicIntermediateField_two_pow_eq_adjoin_exp (l : ℕ) :
    Complex.cyclotomicIntermediateField (2 ^ (l + 2)) =
      IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / (2 ^ (l + 2) : ℂ))} := by
  have hn : 2 ^ (l + 2) ≠ 0 := by positivity
  have : NeZero (2 ^ (l + 2)) := ⟨hn⟩
  have hprim : IsPrimitiveRoot
      (Complex.exp (2 * Real.pi * Complex.I / (2 ^ (l + 2) : ℂ))) (2 ^ (l + 2)) := by
    simpa using Complex.isPrimitiveRoot_exp (2 ^ (l + 2)) hn
  rw [Complex.cyclotomicIntermediateField_eq_adjoin_of_ne_zero hn,
    hprim.adjoin_singleton_eq_adjoin_nth_roots]

/-- For every $l \in \mathbb{N}$, the imaginary unit $i$ belongs to
`Complex.cyclotomicIntermediateField (2 ^ (l + 2))` since $4 \mid 2^{l+2}$ and $i^4 = 1$. -/
theorem I_mem_cyclotomicIntermediateField_two_pow_add_two (l : ℕ) :
    Complex.I ∈ Complex.cyclotomicIntermediateField (2 ^ (l + 2)) := by
  have : NeZero (2 ^ (l + 2)) := ⟨by positivity⟩
  refine Complex.mem_cyclotomicIntermediateField_of_pow_eq_one ?_
  rw [show l + 2 = 2 + l by omega, pow_add, pow_mul, show 2 ^ 2 = 4 from rfl,
    Complex.I_pow_four, one_pow]

private lemma stdAddChar_intCast_eq_exp_zpow (N : ℕ) [NeZero N] (a : ℤ) :
    ZMod.stdAddChar (N := N) (a : ZMod N) =
      (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))) ^ a := by
  rw [ZMod.stdAddChar_coe, ← Complex.exp_int_mul]; congr 1; ring

private lemma sum_range_pow_mul_sub_one (z : ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range N, z ^ k) * (z - 1) = z ^ N - 1 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring

private lemma sum_range_stdAddChar_pow (N : ℕ) [NeZero N] (x : ZMod N) :
    ∑ k ∈ Finset.range N, (ZMod.stdAddChar x) ^ k = if x = 0 then (N : ℂ) else 0 := by
  split_ifs with hx
  · subst hx; simp
  · have hne1 : ZMod.stdAddChar x ≠ 1 := fun h1 ↦ hx <| ZMod.injective_stdAddChar <| by
      rwa [(ZMod.stdAddChar (N := N)).map_zero_eq_one]
    have hpow : (ZMod.stdAddChar x) ^ N = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
        AddChar.map_zero_eq_one]
    have hmul : (∑ k ∈ Finset.range N, (ZMod.stdAddChar x) ^ k) * (ZMod.stdAddChar x - 1) = 0 := by
      rw [sum_range_pow_mul_sub_one, hpow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne1)

/-! ### Periodic indicator sequence $f_1$ and its normalized character-sum expansion -/

/-- The periodic indicator sequence $f_1 \in \mathcal{F}(\mathbb{Z}/2^{l+3}\mathbb{Z}; \mathbb{Q})$,
equal to $1$ at $0 \bmod 2^{l+3}$ and $0$ otherwise. -/
def seqF1 (l : ℕ) (x : ZMod (2 ^ (l + 3))) : ℚ := if x = 0 then 1 else 0

/-- Definitional expansion of `seqF1`. -/
theorem seqF1_def (l : ℕ) (x : ZMod (2 ^ (l + 3))) : seqF1 l x = if x = 0 then 1 else 0 := by rfl

/-- Evaluation of `seqF1 l` at $0 \in \mathbb{Z}/2^{l+3}\mathbb{Z}$. -/
@[simp, grind =]
theorem seqF1_zero (l : ℕ) : seqF1 l 0 = 1 := by simp [seqF1]

/-- Evaluation of `seqF1 l` away from $0 \in \mathbb{Z}/2^{l+3}\mathbb{Z}$. -/
theorem seqF1_of_ne_zero {l : ℕ} {x : ZMod (2 ^ (l + 3))} (hx : x ≠ 0) : seqF1 l x = 0 := by
  simp [seqF1, hx]

/-- On an integer $m \in \mathbb{Z}$, `seqF1 l m` equals $1$ if $2^{l+3} \mid m$ and $0$
otherwise. -/
theorem seqF1_intCast (l : ℕ) (m : ℤ) :
    seqF1 l (m : ZMod (2 ^ (l + 3))) = if (2 ^ (l + 3) : ℤ) ∣ m then 1 else 0 := by
  simp only [seqF1_def, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, Nat.cast_ofNat]

/-- On a natural number $m \in \mathbb{N}$, `seqF1 l m` equals $1$ if $2^{l+3} \mid m$ and $0$
otherwise. -/
theorem seqF1_natCast (l : ℕ) (m : ℕ) :
    seqF1 l (m : ZMod (2 ^ (l + 3))) = if 2 ^ (l + 3) ∣ m then 1 else 0 := by
  simp only [seqF1_def, ZMod.natCast_eq_zero_iff]

/-- The sum of `seqF1 l` over a full residue system $\mathbb{Z}/2^{l+3}\mathbb{Z}$ equals $1$. -/
theorem sum_seqF1_eq_one (l : ℕ) : ∑ y : ZMod (2 ^ (l + 3)), seqF1 l y = 1 := by simp [seqF1]

/-- The sum of `seqF1 l` over $\mathbb{Z}/2^{l+3}\mathbb{Z}$ is nonzero. -/
theorem sum_seqF1_ne_zero (l : ℕ) : ∑ y : ZMod (2 ^ (l + 3)), seqF1 l y ≠ 0 := by
  rw [sum_seqF1_eq_one]; exact one_ne_zero

/-- Normalized character-sum representation of `seqF1`: for every
$x \in \mathbb{Z}/2^{l+3}\mathbb{Z}$, $(f_1(x) : \mathbb{C}) = \frac{1}{2^{l+3}}
\sum_{k=0}^{2^{l+3}-1} \psi_{2^{l+3}}(kx)$. -/
theorem seqF1_eq_normalized_char_sum (l : ℕ) (x : ZMod (2 ^ (l + 3))) :
    (seqF1 l x : ℂ) = (1 / (2 ^ (l + 3) : ℂ)) *
        ∑ k ∈ Finset.range (2 ^ (l + 3)), ZMod.stdAddChar ((k : ZMod (2 ^ (l + 3))) * x) := by
  have hsum : ∑ k ∈ Finset.range (2 ^ (l + 3)), ZMod.stdAddChar ((k : ZMod (2 ^ (l + 3))) * x) =
      ∑ k ∈ Finset.range (2 ^ (l + 3)), (ZMod.stdAddChar x) ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  rw [hsum, sum_range_stdAddChar_pow, seqF1_def]
  have hne : (2 ^ (l + 3) : ℂ) ≠ 0 := pow_ne_zero _ two_ne_zero
  split_ifs
  · push_cast; field_simp
  · simp

/-- Normalized exponential-sum representation of `seqF1 l` evaluated at $m \in \mathbb{Z}$ in terms
of $\xi_{2^{l+3}} = \exp(2\pi i / 2^{l+3})$. -/
theorem seqF1_intCast_eq_normalized_exp_sum (l : ℕ) (m : ℤ) :
    (seqF1 l (m : ZMod (2 ^ (l + 3))) : ℂ) = (1 / (2 ^ (l + 3) : ℂ)) *
        ∑ k ∈ Finset.range (2 ^ (l + 3)),
          (Complex.exp (2 * Real.pi * Complex.I / (2 ^ (l + 3) : ℂ))) ^ ((k : ℤ) * m) := by
  rw [seqF1_eq_normalized_char_sum]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcast : ((k : ZMod (2 ^ (l + 3))) * (m : ZMod (2 ^ (l + 3)))) =
      (((k : ℤ) * m : ℤ) : ZMod (2 ^ (l + 3))) := by push_cast; rfl
  rw [hcast, stdAddChar_intCast_eq_exp_zpow]; push_cast; rfl

/-- At $m = 0$, the unnormalized character sum $\sum_{k=0}^{2^{l+3}-1} \xi_{2^{l+3}}^{k \cdot 0}$
evaluates to $2^{l+3}$ and therefore differs from `(seqF1 l 0 : ℂ) = 1` for every $l \in
\mathbb{N}$. -/
theorem unnormalized_char_sum_ne_seqF1_zero (l : ℕ) :
    (∑ k ∈ Finset.range (2 ^ (l + 3)),
      (Complex.exp (2 * Real.pi * Complex.I / (2 ^ (l + 3) : ℂ))) ^ (k * 0)) ≠
      (seqF1 l 0 : ℂ) := by
  simp only [mul_zero, pow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_pow, Nat.cast_ofNat, seqF1_zero, Rat.cast_one]
  exact mod_cast (Nat.one_lt_pow (by omega : l + 3 ≠ 0) (by omega : 1 < 2)).ne'

/-- Finite Fourier coefficient of `seqF1 l`: for every $a \in \mathbb{Z}/2^{l+3}\mathbb{Z}$,
$\frac{1}{2^{l+3}} \sum_{y} f_1(y) \psi_{2^{l+3}}(-ay) = \frac{1}{2^{l+3}}$. -/
theorem fourierCoeff_seqF1 (l : ℕ) (a : ZMod (2 ^ (l + 3))) :
    (1 / (2 ^ (l + 3) : ℂ)) *
        ∑ y : ZMod (2 ^ (l + 3)), (seqF1 l y : ℂ) * ZMod.stdAddChar (-(a * y)) =
      1 / (2 ^ (l + 3) : ℂ) := by simp [seqF1, apply_ite]

/-! ### Periodic character sums $g_{j1}, g_{j2}, h_j$ and the Thue–Morse combination $f_2$ -/

/-- The periodic sequence $g_{j1} : \mathbb{Z}/2^{l+3}\mathbb{Z} \to \mathbb{C}$, defined by
$\frac{1}{2^{l+1}} \sum_{k=0}^{2^{l+1}-1} \xi_{2^{l+2}}^{-j(4k+1)} \xi_{2^{l+3}}^{(4k+1)x}$. -/
noncomputable def seqG1 (l j : ℕ) (x : ZMod (2 ^ (l + 3))) : ℂ :=
  (1 / (2 ^ (l + 1) : ℂ)) * ∑ k ∈ Finset.range (2 ^ (l + 1)),
    ZMod.stdAddChar (N := 2 ^ (l + 2)) (-((j * (4 * k + 1) : ℕ) : ZMod (2 ^ (l + 2)))) *
      ZMod.stdAddChar (N := 2 ^ (l + 3)) (((4 * k + 1 : ℕ) : ZMod (2 ^ (l + 3))) * x)

/-- The periodic sequence $g_{j2} : \mathbb{Z}/2^{l+3}\mathbb{Z} \to \mathbb{C}$, defined by
$\frac{1}{2^{l+1}} \sum_{k=0}^{2^{l+1}-1} \xi_{2^{l+2}}^{-j(4k+3)} \xi_{2^{l+3}}^{(4k+3)x}$. -/
noncomputable def seqG2 (l j : ℕ) (x : ZMod (2 ^ (l + 3))) : ℂ :=
  (1 / (2 ^ (l + 1) : ℂ)) * ∑ k ∈ Finset.range (2 ^ (l + 1)),
    ZMod.stdAddChar (N := 2 ^ (l + 2)) (-((j * (4 * k + 3) : ℕ) : ZMod (2 ^ (l + 2)))) *
      ZMod.stdAddChar (N := 2 ^ (l + 3)) (((4 * k + 3 : ℕ) : ZMod (2 ^ (l + 3))) * x)

/-- The periodic sequence $h_j : \mathbb{Z}/2^{l+2}\mathbb{Z} \to \mathbb{C}$, defined by
$\frac{1}{2^{l+2}} \sum_{k=0}^{2^{l+1}-1} \xi_{2^{l+2}}^{-j(2k+1)} \xi_{2^{l+2}}^{(2k+1)x}$. -/
noncomputable def seqH (l j : ℕ) (x : ZMod (2 ^ (l + 2))) : ℂ :=
  (1 / (2 ^ (l + 2) : ℂ)) * ∑ k ∈ Finset.range (2 ^ (l + 1)),
    ZMod.stdAddChar (N := 2 ^ (l + 2)) (-((j * (2 * k + 1) : ℕ) : ZMod (2 ^ (l + 2)))) *
      ZMod.stdAddChar (N := 2 ^ (l + 2)) (((2 * k + 1 : ℕ) : ZMod (2 ^ (l + 2))) * x)

/-- The Thue–Morse-weighted periodic sequence $f_2 : \mathbb{Z}/2^{l+3}\mathbb{Z} \to \mathbb{C}$,
defined by $\sum_{j=0}^{2^l - 1} (-1)^{t_j} (g_{j1}(x) + g_{j2}(x) - h_j(x \bmod 2^{l+2}))$. -/
noncomputable def seqF2 (l : ℕ) (x : ZMod (2 ^ (l + 3))) : ℂ :=
  ∑ j ∈ Finset.range (2 ^ l), (-1 : ℂ) ^ thueMorseSeq j *
    (seqG1 l j x + seqG2 l j x -
      seqH l j (ZMod.castHom (pow_dvd_pow 2 (by omega : l + 2 ≤ l + 3)) (ZMod (2 ^ (l + 2))) x))

/-- Definitional expansion of `seqG1`. -/
theorem seqG1_def (l j : ℕ) (x : ZMod (2 ^ (l + 3))) :
    seqG1 l j x = (1 / (2 ^ (l + 1) : ℂ)) * ∑ k ∈ Finset.range (2 ^ (l + 1)),
      ZMod.stdAddChar (N := 2 ^ (l + 2)) (-((j * (4 * k + 1) : ℕ) : ZMod (2 ^ (l + 2)))) *
        ZMod.stdAddChar (N := 2 ^ (l + 3)) (((4 * k + 1 : ℕ) : ZMod (2 ^ (l + 3))) * x) := by rfl

/-- Definitional expansion of `seqG2`. -/
theorem seqG2_def (l j : ℕ) (x : ZMod (2 ^ (l + 3))) :
    seqG2 l j x = (1 / (2 ^ (l + 1) : ℂ)) * ∑ k ∈ Finset.range (2 ^ (l + 1)),
      ZMod.stdAddChar (N := 2 ^ (l + 2)) (-((j * (4 * k + 3) : ℕ) : ZMod (2 ^ (l + 2)))) *
        ZMod.stdAddChar (N := 2 ^ (l + 3)) (((4 * k + 3 : ℕ) : ZMod (2 ^ (l + 3))) * x) := by rfl

/-- Definitional expansion of `seqH`. -/
theorem seqH_def (l j : ℕ) (x : ZMod (2 ^ (l + 2))) :
    seqH l j x = (1 / (2 ^ (l + 2) : ℂ)) * ∑ k ∈ Finset.range (2 ^ (l + 1)),
      ZMod.stdAddChar (N := 2 ^ (l + 2)) (-((j * (2 * k + 1) : ℕ) : ZMod (2 ^ (l + 2)))) *
        ZMod.stdAddChar (N := 2 ^ (l + 2)) (((2 * k + 1 : ℕ) : ZMod (2 ^ (l + 2))) * x) := by rfl

/-- Definitional expansion of `seqF2`. -/
theorem seqF2_def (l : ℕ) (x : ZMod (2 ^ (l + 3))) :
    seqF2 l x = ∑ j ∈ Finset.range (2 ^ l), (-1 : ℂ) ^ thueMorseSeq j *
      (seqG1 l j x + seqG2 l j x -
        seqH l j (ZMod.castHom (pow_dvd_pow 2 (by omega : l + 2 ≤ l + 3))
          (ZMod (2 ^ (l + 2))) x)) := by rfl

private lemma char_sum_four_mul_add_eq_exp_sum (l j r : ℕ) (m : ℤ) :
    (1 / (2 ^ (l + 1) : ℂ)) * ∑ k ∈ Finset.range (2 ^ (l + 1)),
        ZMod.stdAddChar (N := 2 ^ (l + 2)) (-((j * (4 * k + r) : ℕ) : ZMod (2 ^ (l + 2)))) *
          ZMod.stdAddChar (N := 2 ^ (l + 3))
            (((4 * k + r : ℕ) : ZMod (2 ^ (l + 3))) * (m : ZMod (2 ^ (l + 3)))) =
      (1 / (2 ^ (l + 1) : ℂ)) * ∑ k ∈ Finset.range (2 ^ (l + 1)),
        (Complex.exp (2 * Real.pi * Complex.I / (2 ^ (l + 2) : ℂ))) ^
          (-((j : ℤ) * (4 * (k : ℤ) + (r : ℤ)))) *
        (Complex.exp (2 * Real.pi * Complex.I / (2 ^ (l + 3) : ℂ))) ^
          ((4 * (k : ℤ) + (r : ℤ)) * m) := by
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (-((j * (4 * k + r) : ℕ) : ZMod (2 ^ (l + 2)))) =
      ((-((j : ℤ) * (4 * (k : ℤ) + (r : ℤ))) : ℤ) : ZMod (2 ^ (l + 2))) := by push_cast; rfl
  have h2 : (((4 * k + r : ℕ) : ZMod (2 ^ (l + 3))) * (m : ZMod (2 ^ (l + 3)))) =
      ((((4 * (k : ℤ) + (r : ℤ)) * m) : ℤ) : ZMod (2 ^ (l + 3))) := by push_cast; rfl
  rw [h1, h2, stdAddChar_intCast_eq_exp_zpow, stdAddChar_intCast_eq_exp_zpow]; push_cast; rfl

/-- Exponential-sum formula for `seqG1 l j` evaluated at $m \in \mathbb{Z}$ in terms of integer
powers of $\exp(2\pi i / 2^{l+2})$ and $\exp(2\pi i / 2^{l+3})$. -/
theorem seqG1_intCast_eq_exp_sum (l j : ℕ) (m : ℤ) :
    seqG1 l j (m : ZMod (2 ^ (l + 3))) =
      (1 / (2 ^ (l + 1) : ℂ)) * ∑ k ∈ Finset.range (2 ^ (l + 1)),
        (Complex.exp (2 * Real.pi * Complex.I / (2 ^ (l + 2) : ℂ))) ^
          (-((j : ℤ) * (4 * (k : ℤ) + 1))) *
        (Complex.exp (2 * Real.pi * Complex.I / (2 ^ (l + 3) : ℂ))) ^
          ((4 * (k : ℤ) + 1) * m) := by
  simpa [seqG1_def] using char_sum_four_mul_add_eq_exp_sum l j 1 m

/-- Exponential-sum formula for `seqG2 l j` evaluated at $m \in \mathbb{Z}$ in terms of integer
powers of $\exp(2\pi i / 2^{l+2})$ and $\exp(2\pi i / 2^{l+3})$. -/
theorem seqG2_intCast_eq_exp_sum (l j : ℕ) (m : ℤ) :
    seqG2 l j (m : ZMod (2 ^ (l + 3))) =
      (1 / (2 ^ (l + 1) : ℂ)) * ∑ k ∈ Finset.range (2 ^ (l + 1)),
        (Complex.exp (2 * Real.pi * Complex.I / (2 ^ (l + 2) : ℂ))) ^
          (-((j : ℤ) * (4 * (k : ℤ) + 3))) *
        (Complex.exp (2 * Real.pi * Complex.I / (2 ^ (l + 3) : ℂ))) ^
          ((4 * (k : ℤ) + 3) * m) := by
  simpa [seqG2_def] using char_sum_four_mul_add_eq_exp_sum l j 3 m

/-- Exponential-sum formula for `seqH l j` evaluated at $m \in \mathbb{Z}$ in terms of integer
powers of $\exp(2\pi i / 2^{l+2})$. -/
theorem seqH_intCast_eq_exp_sum (l j : ℕ) (m : ℤ) :
    seqH l j (m : ZMod (2 ^ (l + 2))) =
      (1 / (2 ^ (l + 2) : ℂ)) * ∑ k ∈ Finset.range (2 ^ (l + 1)),
        (Complex.exp (2 * Real.pi * Complex.I / (2 ^ (l + 2) : ℂ))) ^
          (-((j : ℤ) * (2 * (k : ℤ) + 1))) *
        (Complex.exp (2 * Real.pi * Complex.I / (2 ^ (l + 2) : ℂ))) ^
          ((2 * (k : ℤ) + 1) * m) := by
  rw [seqH_def]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (-((j * (2 * k + 1) : ℕ) : ZMod (2 ^ (l + 2)))) =
      ((-((j : ℤ) * (2 * (k : ℤ) + 1)) : ℤ) : ZMod (2 ^ (l + 2))) := by push_cast; rfl
  have h2 : (((2 * k + 1 : ℕ) : ZMod (2 ^ (l + 2))) * (m : ZMod (2 ^ (l + 2)))) =
      ((((2 * (k : ℤ) + 1) * m) : ℤ) : ZMod (2 ^ (l + 2))) := by push_cast; rfl
  rw [h1, h2, stdAddChar_intCast_eq_exp_zpow, stdAddChar_intCast_eq_exp_zpow]; push_cast; rfl

/-! ### Closed-form piecewise evaluations on $\mathbb{Z}$ and $\mathbb{N}$ -/

private lemma char_sum_four_mul_add_intCast (l j r : ℕ) (m : ℤ) :
    (1 / (2 ^ (l + 1) : ℂ)) * ∑ k ∈ Finset.range (2 ^ (l + 1)),
        ZMod.stdAddChar (N := 2 ^ (l + 2)) (-((j * (4 * k + r) : ℕ) : ZMod (2 ^ (l + 2)))) *
          ZMod.stdAddChar (N := 2 ^ (l + 3))
            (((4 * k + r : ℕ) : ZMod (2 ^ (l + 3))) * (m : ZMod (2 ^ (l + 3)))) =
      if (2 ^ (l + 1) : ℤ) ∣ (m - 2 * (j : ℤ)) then
        (Complex.I ^ r) ^ ((m - 2 * (j : ℤ)) / (2 ^ (l + 1) : ℤ)) else 0 := by
  have h2pow : (2 ^ (l + 1) : ℂ) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hpow2 : (2 ^ (l + 2) : ℂ) = 2 * (2 ^ (l + 1) : ℂ) := by ring
  have hpow3 : (2 ^ (l + 3) : ℂ) = 4 * (2 ^ (l + 1) : ℂ) := by ring
  have hterm : ∀ k : ℕ,
      ZMod.stdAddChar (N := 2 ^ (l + 2)) (-((j * (4 * k + r) : ℕ) : ZMod (2 ^ (l + 2)))) *
          ZMod.stdAddChar (N := 2 ^ (l + 3))
            (((4 * k + r : ℕ) : ZMod (2 ^ (l + 3))) * (m : ZMod (2 ^ (l + 3)))) =
        Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) * ((m - 2 * (j : ℤ) : ℤ) : ℂ)) /
            (2 ^ (l + 3) : ℂ)) *
          (ZMod.stdAddChar (N := 2 ^ (l + 1)) ((m - 2 * (j : ℤ) : ℤ) : ZMod (2 ^ (l + 1)))) ^ k :=
    fun k ↦ by
      have h1 : (-((j * (4 * k + r) : ℕ) : ZMod (2 ^ (l + 2)))) =
          ((-((j : ℤ) * (4 * (k : ℤ) + (r : ℤ))) : ℤ) : ZMod (2 ^ (l + 2))) := by push_cast; rfl
      have h2 : (((4 * k + r : ℕ) : ZMod (2 ^ (l + 3))) * (m : ZMod (2 ^ (l + 3)))) =
          ((((4 * (k : ℤ) + (r : ℤ)) * m) : ℤ) : ZMod (2 ^ (l + 3))) := by push_cast; rfl
      rw [h1, h2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe,
        ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; rw [hpow2, hpow3]; field_simp [h2pow]; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_range_stdAddChar_pow, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_pow, Nat.cast_ofNat]
  split_ifs with hdvd
  · obtain ⟨q, hq⟩ := hdvd
    have hdiv : (m - 2 * (j : ℤ)) / (2 ^ (l + 1) : ℤ) = q := by
      rw [hq, Int.mul_ediv_cancel_left _ (by positivity)]
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) * (((2 ^ (l + 1) : ℤ) * q : ℤ) : ℂ)) /
          (2 ^ (l + 3) : ℂ)) = Complex.exp ((q : ℂ) * ((r : ℂ) * (Real.pi / 2 * Complex.I))) := by
      congr 1; push_cast; rw [hpow3]; field_simp [h2pow]; ring
    rw [hdiv, hq, hexp, Complex.exp_int_mul, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
    field_simp [h2pow]
  · simp

/-- Closed-form piecewise evaluation of `seqG1 l j` on $m \in \mathbb{Z}$: equal to
$i^{(m - 2j)/2^{l+1}}$ when $2^{l+1} \mid (m - 2j)$ and $0$ otherwise. -/
theorem seqG1_intCast (l j : ℕ) (m : ℤ) :
    seqG1 l j (m : ZMod (2 ^ (l + 3))) =
      if (2 ^ (l + 1) : ℤ) ∣ (m - 2 * (j : ℤ)) then
        Complex.I ^ ((m - 2 * (j : ℤ)) / (2 ^ (l + 1) : ℤ)) else 0 := by
  simpa [seqG1_def] using char_sum_four_mul_add_intCast l j 1 m

/-- Closed-form piecewise evaluation of `seqG2 l j` on $m \in \mathbb{Z}$: equal to
$(-i)^{(m - 2j)/2^{l+1}}$ when $2^{l+1} \mid (m - 2j)$ and $0$ otherwise. -/
theorem seqG2_intCast (l j : ℕ) (m : ℤ) :
    seqG2 l j (m : ZMod (2 ^ (l + 3))) =
      if (2 ^ (l + 1) : ℤ) ∣ (m - 2 * (j : ℤ)) then
        (-Complex.I) ^ ((m - 2 * (j : ℤ)) / (2 ^ (l + 1) : ℤ)) else 0 := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [show 3 = 2 + 1 from rfl, pow_add, pow_one, Complex.I_sq]; ring
  simpa [seqG2_def, hI3] using char_sum_four_mul_add_intCast l j 3 m

/-- Closed-form piecewise evaluation of `seqH l j` on $m \in \mathbb{Z}$: equal to
$(-1)^{(m - j)/2^{l+1}} / 2$ when $2^{l+1} \mid (m - j)$ and $0$ otherwise. -/
theorem seqH_intCast (l j : ℕ) (m : ℤ) :
    seqH l j (m : ZMod (2 ^ (l + 2))) =
      if (2 ^ (l + 1) : ℤ) ∣ (m - (j : ℤ)) then
        ((-1 : ℂ) ^ ((m - (j : ℤ)) / (2 ^ (l + 1) : ℤ))) / 2 else 0 := by
  rw [seqH_def]
  have h2pow : (2 ^ (l + 1) : ℂ) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hpow2 : (2 ^ (l + 2) : ℂ) = 2 * (2 ^ (l + 1) : ℂ) := by ring
  have hterm : ∀ k : ℕ,
      ZMod.stdAddChar (N := 2 ^ (l + 2)) (-((j * (2 * k + 1) : ℕ) : ZMod (2 ^ (l + 2)))) *
          ZMod.stdAddChar (N := 2 ^ (l + 2))
            (((2 * k + 1 : ℕ) : ZMod (2 ^ (l + 2))) * (m : ZMod (2 ^ (l + 2)))) =
        Complex.exp (2 * Real.pi * Complex.I * ((m - (j : ℤ) : ℤ) : ℂ) / (2 ^ (l + 2) : ℂ)) *
          (ZMod.stdAddChar (N := 2 ^ (l + 1)) ((m - (j : ℤ) : ℤ) : ZMod (2 ^ (l + 1)))) ^ k :=
    fun k ↦ by
      have h1 : (-((j * (2 * k + 1) : ℕ) : ZMod (2 ^ (l + 2)))) =
          ((-((j : ℤ) * (2 * (k : ℤ) + 1)) : ℤ) : ZMod (2 ^ (l + 2))) := by push_cast; rfl
      have h2 : (((2 * k + 1 : ℕ) : ZMod (2 ^ (l + 2))) * (m : ZMod (2 ^ (l + 2)))) =
          ((((2 * (k : ℤ) + 1) * m) : ℤ) : ZMod (2 ^ (l + 2))) := by push_cast; rfl
      rw [h1, h2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe,
        ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; rw [hpow2]; field_simp [h2pow]; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_range_stdAddChar_pow, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_pow, Nat.cast_ofNat]
  split_ifs with hdvd
  · obtain ⟨q, hq⟩ := hdvd
    have hdiv : (m - (j : ℤ)) / (2 ^ (l + 1) : ℤ) = q := by
      rw [hq, Int.mul_ediv_cancel_left _ (by positivity)]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (((2 ^ (l + 1) : ℤ) * q : ℤ) : ℂ) /
        (2 ^ (l + 2) : ℂ)) = Complex.exp ((q : ℂ) * (Real.pi * Complex.I)) := by
      congr 1; push_cast; rw [hpow2]; field_simp [h2pow]
    rw [hdiv, hq, hexp, Complex.exp_int_mul, Complex.exp_pi_mul_I, hpow2]; field_simp [h2pow]
  · simp

/-- Closed-form piecewise evaluation of `seqG1 l j` at a natural number $m \in \mathbb{N}$. -/
theorem seqG1_natCast (l j m : ℕ) :
    seqG1 l j (m : ZMod (2 ^ (l + 3))) =
      if (2 ^ (l + 1) : ℤ) ∣ ((m : ℤ) - 2 * (j : ℤ)) then
        Complex.I ^ (((m : ℤ) - 2 * (j : ℤ)) / (2 ^ (l + 1) : ℤ)) else 0 := by
  simpa using seqG1_intCast l j (m : ℤ)

/-- Closed-form piecewise evaluation of `seqG2 l j` at a natural number $m \in \mathbb{N}$. -/
theorem seqG2_natCast (l j m : ℕ) :
    seqG2 l j (m : ZMod (2 ^ (l + 3))) =
      if (2 ^ (l + 1) : ℤ) ∣ ((m : ℤ) - 2 * (j : ℤ)) then
        (-Complex.I) ^ (((m : ℤ) - 2 * (j : ℤ)) / (2 ^ (l + 1) : ℤ)) else 0 := by
  simpa using seqG2_intCast l j (m : ℤ)

/-- Closed-form piecewise evaluation of `seqH l j` at a natural number $m \in \mathbb{N}$. -/
theorem seqH_natCast (l j m : ℕ) :
    seqH l j (m : ZMod (2 ^ (l + 2))) =
      if (2 ^ (l + 1) : ℤ) ∣ ((m : ℤ) - (j : ℤ)) then
        ((-1 : ℂ) ^ (((m : ℤ) - (j : ℤ)) / (2 ^ (l + 1) : ℤ))) / 2 else 0 := by
  simpa using seqH_intCast l j (m : ℤ)

/-- Evaluation of `seqF2 l` on $m \in \mathbb{Z}$, simplifying the modular projection
$\mathbb{Z}/2^{l+3}\mathbb{Z} \to \mathbb{Z}/2^{l+2}\mathbb{Z}$. -/
theorem seqF2_intCast (l : ℕ) (m : ℤ) :
    seqF2 l (m : ZMod (2 ^ (l + 3))) =
      ∑ j ∈ Finset.range (2 ^ l), (-1 : ℂ) ^ thueMorseSeq j *
        (seqG1 l j (m : ZMod (2 ^ (l + 3))) + seqG2 l j (m : ZMod (2 ^ (l + 3))) -
          seqH l j (m : ZMod (2 ^ (l + 2)))) := by rw [seqF2_def]; simp

/-- Evaluation of `seqF2 l` on $m \in \mathbb{N}$, simplifying the modular projection
$\mathbb{Z}/2^{l+3}\mathbb{Z} \to \mathbb{Z}/2^{l+2}\mathbb{Z}$. -/
theorem seqF2_natCast (l m : ℕ) :
    seqF2 l (m : ZMod (2 ^ (l + 3))) =
      ∑ j ∈ Finset.range (2 ^ l), (-1 : ℂ) ^ thueMorseSeq j *
        (seqG1 l j (m : ZMod (2 ^ (l + 3))) + seqG2 l j (m : ZMod (2 ^ (l + 3))) -
          seqH l j (m : ZMod (2 ^ (l + 2)))) := by simpa using seqF2_intCast l (m : ℤ)

/-- On the arithmetic progression $2^{l+1} m + 2j$, `seqG1 l j` evaluates to $i^m$. -/
theorem seqG1_two_pow_mul_add_two_mul (l j m : ℕ) :
    seqG1 l j ((2 ^ (l + 1) * m + 2 * j : ℕ) : ZMod (2 ^ (l + 3))) = Complex.I ^ m := by
  rw [seqG1_natCast]
  have hsub : ((2 ^ (l + 1) * m + 2 * j : ℕ) : ℤ) - 2 * (j : ℤ) = (2 ^ (l + 1) : ℤ) * (m : ℤ) := by
    push_cast; ring
  have hdvd : (2 ^ (l + 1) : ℤ) ∣ (2 ^ (l + 1) : ℤ) * (m : ℤ) := dvd_mul_right _ _
  simp only [hsub, hdvd, ite_true]; rw [Int.mul_ediv_cancel_left _ (by positivity), zpow_natCast]

/-- On the arithmetic progression $2^{l+1} m + 2j$, `seqG2 l j` evaluates to $(-i)^m$. -/
theorem seqG2_two_pow_mul_add_two_mul (l j m : ℕ) :
    seqG2 l j ((2 ^ (l + 1) * m + 2 * j : ℕ) : ZMod (2 ^ (l + 3))) = (-Complex.I) ^ m := by
  rw [seqG2_natCast]
  have hsub : ((2 ^ (l + 1) * m + 2 * j : ℕ) : ℤ) - 2 * (j : ℤ) = (2 ^ (l + 1) : ℤ) * (m : ℤ) := by
    push_cast; ring
  have hdvd : (2 ^ (l + 1) : ℤ) ∣ (2 ^ (l + 1) : ℤ) * (m : ℤ) := dvd_mul_right _ _
  simp only [hsub, hdvd, ite_true]; rw [Int.mul_ediv_cancel_left _ (by positivity), zpow_natCast]

/-- On the arithmetic progression $2^{l+1} m + j$, `seqH l j` evaluates to $(-1)^m / 2$. -/
theorem seqH_two_pow_mul_add (l j m : ℕ) :
    seqH l j ((2 ^ (l + 1) * m + j : ℕ) : ZMod (2 ^ (l + 2))) = (-1 : ℂ) ^ m / 2 := by
  rw [seqH_natCast]
  have hsub : ((2 ^ (l + 1) * m + j : ℕ) : ℤ) - (j : ℤ) = (2 ^ (l + 1) : ℤ) * (m : ℤ) := by
    push_cast; ring
  have hdvd : (2 ^ (l + 1) : ℤ) ∣ (2 ^ (l + 1) : ℤ) * (m : ℤ) := dvd_mul_right _ _
  simp only [hsub, hdvd, ite_true]; rw [Int.mul_ediv_cancel_left _ (by positivity), zpow_natCast]

/-! ### Cyclotomic-field-valued lifts in $\mathbb{Q}(\xi_{2^{l+2}})$ -/

/-- Every value of `seqF1 l` (coerced to $\mathbb{C}$) belongs to
`Complex.cyclotomicIntermediateField (2 ^ (l + 2))`. -/
theorem seqF1_mem_cyclotomicIntermediateField (l : ℕ) (x : ZMod (2 ^ (l + 3))) :
    (seqF1 l x : ℂ) ∈ Complex.cyclotomicIntermediateField (2 ^ (l + 2)) :=
  (Complex.cyclotomicIntermediateField (2 ^ (l + 2))).algebraMap_mem (seqF1 l x)

/-- Every value of `seqG1 l j` belongs to `Complex.cyclotomicIntermediateField (2 ^ (l + 2))`. -/
theorem seqG1_mem_cyclotomicIntermediateField (l j : ℕ) (x : ZMod (2 ^ (l + 3))) :
    seqG1 l j x ∈ Complex.cyclotomicIntermediateField (2 ^ (l + 2)) := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective x; rw [seqG1_intCast]
  split_ifs
  · exact zpow_mem (I_mem_cyclotomicIntermediateField_two_pow_add_two l) _
  · exact zero_mem _

/-- Every value of `seqG2 l j` belongs to `Complex.cyclotomicIntermediateField (2 ^ (l + 2))`. -/
theorem seqG2_mem_cyclotomicIntermediateField (l j : ℕ) (x : ZMod (2 ^ (l + 3))) :
    seqG2 l j x ∈ Complex.cyclotomicIntermediateField (2 ^ (l + 2)) := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective x; rw [seqG2_intCast]
  split_ifs
  · exact zpow_mem (neg_mem (I_mem_cyclotomicIntermediateField_two_pow_add_two l)) _
  · exact zero_mem _

/-- Every value of `seqH l j` belongs to `Complex.cyclotomicIntermediateField (2 ^ (l + 2))`. -/
theorem seqH_mem_cyclotomicIntermediateField (l j : ℕ) (x : ZMod (2 ^ (l + 2))) :
    seqH l j x ∈ Complex.cyclotomicIntermediateField (2 ^ (l + 2)) := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective x; rw [seqH_intCast]
  split_ifs
  · exact div_mem (zpow_mem (neg_mem (one_mem _)) _) (ofNat_mem _ 2)
  · exact zero_mem _

/-- Every value of `seqF2 l` belongs to `Complex.cyclotomicIntermediateField (2 ^ (l + 2))`. -/
theorem seqF2_mem_cyclotomicIntermediateField (l : ℕ) (x : ZMod (2 ^ (l + 3))) :
    seqF2 l x ∈ Complex.cyclotomicIntermediateField (2 ^ (l + 2)) := by
  rw [seqF2_def]; refine sum_mem fun j _ ↦ mul_mem (pow_mem (neg_mem (one_mem _)) _) ?_
  exact sub_mem (add_mem (seqG1_mem_cyclotomicIntermediateField l j x)
    (seqG2_mem_cyclotomicIntermediateField l j x)) (seqH_mem_cyclotomicIntermediateField l j _)

/-- Lift of `seqF1 l` to `Complex.cyclotomicIntermediateField (2 ^ (l + 2))`. -/
noncomputable def seqF1Field (l : ℕ) (x : ZMod (2 ^ (l + 3))) :
    Complex.cyclotomicIntermediateField (2 ^ (l + 2)) :=
  ⟨(seqF1 l x : ℂ), seqF1_mem_cyclotomicIntermediateField l x⟩

/-- Lift of `seqG1 l j` to `Complex.cyclotomicIntermediateField (2 ^ (l + 2))`. -/
noncomputable def seqG1Field (l j : ℕ) (x : ZMod (2 ^ (l + 3))) :
    Complex.cyclotomicIntermediateField (2 ^ (l + 2)) :=
  ⟨seqG1 l j x, seqG1_mem_cyclotomicIntermediateField l j x⟩

/-- Lift of `seqG2 l j` to `Complex.cyclotomicIntermediateField (2 ^ (l + 2))`. -/
noncomputable def seqG2Field (l j : ℕ) (x : ZMod (2 ^ (l + 3))) :
    Complex.cyclotomicIntermediateField (2 ^ (l + 2)) :=
  ⟨seqG2 l j x, seqG2_mem_cyclotomicIntermediateField l j x⟩

/-- Lift of `seqH l j` to `Complex.cyclotomicIntermediateField (2 ^ (l + 2))`. -/
noncomputable def seqHField (l j : ℕ) (x : ZMod (2 ^ (l + 2))) :
    Complex.cyclotomicIntermediateField (2 ^ (l + 2)) :=
  ⟨seqH l j x, seqH_mem_cyclotomicIntermediateField l j x⟩

/-- Lift of `seqF2 l` to `Complex.cyclotomicIntermediateField (2 ^ (l + 2))`. -/
noncomputable def seqF2Field (l : ℕ) (x : ZMod (2 ^ (l + 3))) :
    Complex.cyclotomicIntermediateField (2 ^ (l + 2)) :=
  ⟨seqF2 l x, seqF2_mem_cyclotomicIntermediateField l x⟩

/-- Definitional expansion of `seqF1Field`. -/
theorem seqF1Field_def (l : ℕ) (x : ZMod (2 ^ (l + 3))) :
    seqF1Field l x = ⟨(seqF1 l x : ℂ), seqF1_mem_cyclotomicIntermediateField l x⟩ := by rfl

/-- Definitional expansion of `seqG1Field`. -/
theorem seqG1Field_def (l j : ℕ) (x : ZMod (2 ^ (l + 3))) :
    seqG1Field l j x = ⟨seqG1 l j x, seqG1_mem_cyclotomicIntermediateField l j x⟩ := by rfl

/-- Definitional expansion of `seqG2Field`. -/
theorem seqG2Field_def (l j : ℕ) (x : ZMod (2 ^ (l + 3))) :
    seqG2Field l j x = ⟨seqG2 l j x, seqG2_mem_cyclotomicIntermediateField l j x⟩ := by rfl

/-- Definitional expansion of `seqHField`. -/
theorem seqHField_def (l j : ℕ) (x : ZMod (2 ^ (l + 2))) :
    seqHField l j x = ⟨seqH l j x, seqH_mem_cyclotomicIntermediateField l j x⟩ := by rfl

/-- Definitional expansion of `seqF2Field`. -/
theorem seqF2Field_def (l : ℕ) (x : ZMod (2 ^ (l + 3))) :
    seqF2Field l x = ⟨seqF2 l x, seqF2_mem_cyclotomicIntermediateField l x⟩ := by rfl

/-- Coercing `seqF1Field l x` to $\mathbb{C}$ recovers `(seqF1 l x : ℂ)`. -/
@[simp, grind =]
theorem coe_seqF1Field_apply (l : ℕ) (x : ZMod (2 ^ (l + 3))) :
    (seqF1Field l x : ℂ) = (seqF1 l x : ℂ) := by rfl

/-- Coercing `seqG1Field l j x` to $\mathbb{C}$ recovers `seqG1 l j x`. -/
@[simp, grind =]
theorem coe_seqG1Field_apply (l j : ℕ) (x : ZMod (2 ^ (l + 3))) :
    (seqG1Field l j x : ℂ) = seqG1 l j x := by rfl

/-- Coercing `seqG2Field l j x` to $\mathbb{C}$ recovers `seqG2 l j x`. -/
@[simp, grind =]
theorem coe_seqG2Field_apply (l j : ℕ) (x : ZMod (2 ^ (l + 3))) :
    (seqG2Field l j x : ℂ) = seqG2 l j x := by rfl

/-- Coercing `seqHField l j x` to $\mathbb{C}$ recovers `seqH l j x`. -/
@[simp, grind =]
theorem coe_seqHField_apply (l j : ℕ) (x : ZMod (2 ^ (l + 2))) :
    (seqHField l j x : ℂ) = seqH l j x := by rfl

/-- Coercing `seqF2Field l x` to $\mathbb{C}$ recovers `seqF2 l x`. -/
@[simp, grind =]
theorem coe_seqF2Field_apply (l : ℕ) (x : ZMod (2 ^ (l + 3))) :
    (seqF2Field l x : ℂ) = seqF2 l x := by rfl

/-- Inside `Complex.cyclotomicIntermediateField (2 ^ (l + 2))`, `seqF2Field l x` decomposes as
$\sum_{j=0}^{2^l - 1} (-1)^{t_j} (g_{j1}(x) + g_{j2}(x) - h_j(x \bmod 2^{l+2}))$. -/
theorem seqF2Field_apply (l : ℕ) (x : ZMod (2 ^ (l + 3))) :
    seqF2Field l x =
      ∑ j ∈ Finset.range (2 ^ l), (-1) ^ thueMorseSeq j *
        (seqG1Field l j x + seqG2Field l j x -
          seqHField l j
            (ZMod.castHom (pow_dvd_pow 2 (by omega : l + 2 ≤ l + 3)) (ZMod (2 ^ (l + 2))) x)) := by
  ext; simp [seqF2_def]

/-! ### Non-vanishing and infinite support of $f_2$ and $f_1$ -/

private lemma eq_zero_of_dvd_of_abs_lt {d x : ℤ} (hd : d ∣ x) (hlo : -d < x) (hhi : x < d) :
    x = 0 := by
  obtain ⟨q, rfl⟩ := hd; rcases lt_trichotomy q 0 with hq | rfl | hq
  · have : q ≤ -1 := by omega
    nlinarith
  · simp
  · have : 1 ≤ q := by omega
    nlinarith

private lemma two_pow_succ_not_dvd_one_sub_two_mul (l j : ℕ) :
    ¬ ((2 ^ (l + 1) : ℤ) ∣ ((1 : ℤ) - 2 * (j : ℤ))) := by
  rintro ⟨q, hq⟩
  have heven : (2 : ℤ) ∣ (2 ^ (l + 1) : ℤ) * q := ⟨(2 ^ l : ℤ) * q, by rw [pow_succ']; ring⟩
  rw [← hq] at heven; omega

/-- For every $l \ge 1$, `seqF2 l 1` evaluates to $1 / 2$. -/
theorem seqF2_one_of_one_le {l : ℕ} (hl : 1 ≤ l) : seqF2 l 1 = 1 / 2 := by
  have h1cast : (1 : ZMod (2 ^ (l + 3))) = ((1 : ℕ) : ZMod (2 ^ (l + 3))) := by norm_num
  have h1mem : 1 ∈ Finset.range (2 ^ l) :=
    Finset.mem_range.mpr (Nat.one_lt_pow (by omega) (by omega))
  rw [h1cast, seqF2_natCast, Finset.sum_eq_single 1]
  · have hndvd1 : ¬ ((2 ^ (l + 1) : ℤ) ∣ ((1 : ℤ) - 2 * (1 : ℤ))) :=
      two_pow_succ_not_dvd_one_sub_two_mul l 1
    rw [thueMorseSeq_one, seqG1_natCast, seqG2_natCast, seqH_natCast]
    simp only [Nat.cast_one, hndvd1, ite_false, sub_self, dvd_zero, ite_true, Int.zero_ediv,
      zpow_zero]; ring
  · intro j hj hjne
    have hjlt : (j : ℤ) < (2 ^ l : ℤ) := by exact_mod_cast Finset.mem_range.mp hj
    have hndvdH : ¬ ((2 ^ (l + 1) : ℤ) ∣ ((1 : ℤ) - (j : ℤ))) := fun hd ↦ by
      have hpow : (2 ^ (l + 1) : ℤ) = 2 * (2 ^ l : ℤ) := by ring
      have hpos : (0 : ℤ) < (2 ^ l : ℤ) := by positivity
      have hz := eq_zero_of_dvd_of_abs_lt hd (by omega) (by omega); omega
    rw [seqG1_natCast, seqG2_natCast, seqH_natCast]
    simp only [Nat.cast_one, two_pow_succ_not_dvd_one_sub_two_mul l j, hndvdH, ite_false, add_zero,
      sub_zero, mul_zero]
  · exact fun hnotmem ↦ (hnotmem h1mem).elim

/-- For every $l \ge 1$ and $T \in \mathbb{N}$, `seqF2 l (1 + 2 ^ (l + 3) * T)` equals $1 / 2$. -/
theorem seqF2_one_add_mul_period_of_one_le {l : ℕ} (hl : 1 ≤ l) (T : ℕ) :
    seqF2 l (1 + 2 ^ (l + 3) * T : ℕ) = 1 / 2 := by
  have hper : ((1 + 2 ^ (l + 3) * T : ℕ) : ZMod (2 ^ (l + 3))) = 1 := by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, Nat.cast_one]
  rw [hper, seqF2_one_of_one_le hl]

/-- At the boundary parameter $l = 0$, `seqF2 0 1` equals $0$ (since the sum over $0 \le j < 2^0$
contains only the $j = 0$ term). -/
theorem seqF2_zero_one : seqF2 0 1 = 0 := by
  have h1cast : (1 : ZMod (2 ^ (0 + 3))) = ((1 : ℕ) : ZMod (2 ^ (0 + 3))) := by norm_num
  rw [h1cast, seqF2_natCast, show 2 ^ 0 = 1 from rfl, Finset.sum_range_one,
    seqG1_natCast, seqG2_natCast, seqH_natCast]; simp

/-- At $l = 0$, `seqF2 0 1` is not equal to $1 / 2$. -/
theorem seqF2_zero_one_ne_half : seqF2 0 1 ≠ 1 / 2 := by rw [seqF2_zero_one]; norm_num

/-- Uniform evaluation for every $l \in \mathbb{N}$ (including $l = 0$): at $m = 2^{l+1}$,
`seqF2 l (2 ^ (l + 1))` equals $1 / 2$. -/
theorem seqF2_two_pow_succ (l : ℕ) : seqF2 l (2 ^ (l + 1) : ℕ) = 1 / 2 := by
  have h0mem : 0 ∈ Finset.range (2 ^ l) := Finset.mem_range.mpr (by positivity)
  rw [seqF2_natCast, Finset.sum_eq_single 0]
  · rw [thueMorseSeq_zero, seqG1_natCast, seqG2_natCast, seqH_natCast]
    simp only [Nat.cast_zero, mul_zero, sub_zero, Nat.cast_pow, Nat.cast_ofNat, dvd_refl, ite_true,
      Int.ediv_self (by positivity : (2 ^ (l + 1) : ℤ) ≠ 0), zpow_one]; ring
  · intro j hj hj0
    have hjlt : (j : ℤ) < (2 ^ l : ℤ) := by exact_mod_cast Finset.mem_range.mp hj
    have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
    have hpow : (2 ^ (l + 1) : ℤ) = 2 * (2 ^ l : ℤ) := by ring
    have hndvdG : ¬ ((2 ^ (l + 1) : ℤ) ∣ ((2 ^ (l + 1) : ℤ) - 2 * (j : ℤ))) := fun hd ↦ by
      have hz := eq_zero_of_dvd_of_abs_lt hd (by omega) (by omega); omega
    have hndvdH : ¬ ((2 ^ (l + 1) : ℤ) ∣ ((2 ^ (l + 1) : ℤ) - (j : ℤ))) := fun hd ↦ by
      have hz := eq_zero_of_dvd_of_abs_lt hd (by omega) (by omega); omega
    rw [seqG1_natCast, seqG2_natCast, seqH_natCast]
    simp only [Nat.cast_pow, Nat.cast_ofNat, hndvdG, hndvdH, ite_false, add_zero, sub_zero,
      mul_zero]
  · exact fun hnotmem ↦ (hnotmem h0mem).elim

/-- Uniform periodic evaluation for every $l, T \in \mathbb{N}$:
`seqF2 l (2 ^ (l + 1) + 2 ^ (l + 3) * T)` equals $1 / 2$. -/
theorem seqF2_two_pow_succ_add_mul_period (l T : ℕ) :
    seqF2 l (2 ^ (l + 1) + 2 ^ (l + 3) * T : ℕ) = 1 / 2 := by
  have hper : ((2 ^ (l + 1) + 2 ^ (l + 3) * T : ℕ) : ZMod (2 ^ (l + 3))) =
      ((2 ^ (l + 1) : ℕ) : ZMod (2 ^ (l + 3))) := by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  rw [hper, seqF2_two_pow_succ]

/-- For every $l \in \mathbb{N}$, the periodic sequence `seqF1 l` is not identically zero. -/
theorem seqF1_ne_zero (l : ℕ) : seqF1 l ≠ 0 := fun h ↦
  one_ne_zero (seqF1_zero l ▸ congrFun h 0)

/-- For every $l \in \mathbb{N}$, the cyclotomic lift `seqF1Field l` is not identically zero. -/
theorem seqF1Field_ne_zero (l : ℕ) : seqF1Field l ≠ 0 := fun h ↦ by
  have h0 := congrArg ((↑) : Complex.cyclotomicIntermediateField (2 ^ (l + 2)) → ℂ) (congrFun h 0)
  rw [coe_seqF1Field_apply, seqF1_zero, Rat.cast_one] at h0; exact one_ne_zero h0

/-- For every $l \in \mathbb{N}$, the periodic sequence `seqF2 l` is not identically zero. -/
theorem seqF2_ne_zero (l : ℕ) : seqF2 l ≠ 0 := fun h ↦ by
  have hval : seqF2 l (2 ^ (l + 1) : ℕ) = 0 := congrFun h (2 ^ (l + 1) : ℕ)
  rw [seqF2_two_pow_succ] at hval; norm_num at hval

/-- For every $l \in \mathbb{N}$, the cyclotomic lift `seqF2Field l` is not identically zero. -/
theorem seqF2Field_ne_zero (l : ℕ) : seqF2Field l ≠ 0 := fun h ↦ by
  have hval := congrArg ((↑) : Complex.cyclotomicIntermediateField (2 ^ (l + 2)) → ℂ)
    (congrFun h (2 ^ (l + 1) : ℕ))
  rw [coe_seqF2Field_apply, seqF2_two_pow_succ] at hval; norm_num at hval

/-- For every $l \in \mathbb{N}$, the support $\{m \in \mathbb{N} \mid f_2(m) \ne 0\}$ of
`seqF2 l` on $\mathbb{N}$ is infinite. -/
theorem infinite_support_seqF2 (l : ℕ) : {m : ℕ | seqF2 l m ≠ 0}.Infinite := by
  refine (Set.infinite_range_of_injective (f := fun T ↦ 2 ^ (l + 1) + 2 ^ (l + 3) * T)
    fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel h)).mono ?_
  rintro m ⟨T, rfl⟩; rw [Set.mem_ofPred_eq, seqF2_two_pow_succ_add_mul_period]; norm_num

/-- For every $l \in \mathbb{N}$, the support $\{m \in \mathbb{N} \mid f_2(m) \ne 0\}$ of the
cyclotomic lift `seqF2Field l` on $\mathbb{N}$ is infinite. -/
theorem infinite_support_seqF2Field (l : ℕ) : {m : ℕ | seqF2Field l m ≠ 0}.Infinite := by
  refine (infinite_support_seqF2 l).mono fun m hm ↦ ?_
  rw [Set.mem_ofPred_eq] at hm ⊢; intro h0; apply hm
  simpa [coe_seqF2Field_apply] using
    congrArg ((↑) : Complex.cyclotomicIntermediateField (2 ^ (l + 2)) → ℂ) h0

/-- For every $l \in \mathbb{N}$, the support $\{m \in \mathbb{N} \mid f_1(m) \ne 0\}$ of
`seqF1 l` on $\mathbb{N}$ is infinite. -/
theorem infinite_support_seqF1 (l : ℕ) : {m : ℕ | seqF1 l m ≠ 0}.Infinite := by
  refine (Set.infinite_range_of_injective (f := fun T ↦ 2 ^ (l + 3) * T)
    fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left (by positivity) h).mono ?_
  rintro m ⟨T, rfl⟩
  have hdvd : 2 ^ (l + 3) ∣ 2 ^ (l + 3) * T := dvd_mul_right _ _
  rw [Set.mem_ofPred_eq, seqF1_natCast]; simp only [hdvd, ite_true]; exact one_ne_zero

/-- For every $l \in \mathbb{N}$, the support $\{m \in \mathbb{N} \mid f_1(m) \ne 0\}$ of the
cyclotomic lift `seqF1Field l` on $\mathbb{N}$ is infinite. -/
theorem infinite_support_seqF1Field (l : ℕ) : {m : ℕ | seqF1Field l m ≠ 0}.Infinite := by
  refine (infinite_support_seqF1 l).mono fun m hm ↦ ?_
  rw [Set.mem_ofPred_eq] at hm ⊢; intro h0; apply hm; apply Rat.cast_eq_zero (α := ℂ).mp
  simpa [coe_seqF1Field_apply] using
    congrArg ((↑) : Complex.cyclotomicIntermediateField (2 ^ (l + 2)) → ℂ) h0

end Papers.arxiv_2607_15037
