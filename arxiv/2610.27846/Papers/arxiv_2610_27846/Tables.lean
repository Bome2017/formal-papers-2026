module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter P. Pálfy, Alex D. Simonyi, "Finite
   groups with large sum of element orders compared to cyclic groups", arXiv:2610.27846,
   https://arxiv.org/abs/2610.27846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27846.Defs

import PaperLib.GroupTheory.ElementOrderSum.SpecificGroups
import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.PGroup.OddCyclicMaximal
import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
import Mathlib.Tactic.Positivity
import Papers.arxiv_2610_27846.ExceptionalCases
import Papers.arxiv_2610_27846.Preliminaries
import Papers.arxiv_2610_27846.TableEvaluations
import Papers.arxiv_2610_27846.TableIndexTwoEvaluations

/-!
# Table 1 and Table 2 Converse Evaluations and Disjointness for `arXiv:2610.27846`

Computes exact orders, `NoCyclicSylowInCenter`, exact $\psi'$ formulas, and interval bounds for
all $12$ families of Table 1 and all $13$ sporadic groups of Table 2 in Pálfy--Simonyi,
"Finite groups with large sum of element orders compared to cyclic groups" (`arXiv:2610.27846`),
proving that every group in either table satisfies `NoCyclicSylowInCenter` and $\psi'(G) > 1/3$,
and that Table 1 and Table 2 are mutually disjoint.

## Main declarations

* `Papers.arxiv_2610_27846.table1_row1_props` ..
  `Papers.arxiv_2610_27846.table1_row12_props`: exact order, `NoCyclicSylowInCenter`, exact
  $\psi'$, and interval bounds (with the sharp bound $59/147$ in Row 12) for Table 1.
* `Papers.arxiv_2610_27846.table2_row1_props` ..
  `Papers.arxiv_2610_27846.table2_row13_props`: exact order, `NoCyclicSylowInCenter`, exact
  $\psi'$ value, and $1/3 < \psi'$ for Table 2.
* `Papers.arxiv_2610_27846.table1_noCyclicSylowInCenter_and_gt_one_div_three`,
  `Papers.arxiv_2610_27846.table2_noCyclicSylowInCenter_and_gt_one_div_three`: converse
  implications from Table 1 and Table 2 to `NoCyclicSylowInCenter G` and $1/3 < \psi'(G)$.
* `Papers.arxiv_2610_27846.inTable1_inTable2_disjoint`: Table 1 and Table 2 are disjoint.

## Source correspondence

Citing `Largesum.tex` (`arXiv:2610.27846`):

* Lines 141--174 (Table 1, Rows 1--12): `table1_row1_props` .. `table1_row12_props`,
  `table1_noCyclicSylowInCenter_and_gt_one_div_three`, `inTable1_inTable2_disjoint`.
* Lines 178--212 (Table 2, Rows 1--13): `table2_row1_props` .. `table2_row13_props`,
  `table2_noCyclicSylowInCenter_and_gt_one_div_three`.

## Formalization Notes

Table 1 Row 12 (`Largesum.tex:171`) states $\psi'(D_{2m}) \in (1/3, 133/333]$ for odd $m \ge 11$,
which fails at $m = 15$ ($D_{30}$): `table1_row12_props` records the sharp upper bound $59/147$
(from `Preliminaries.lean`).
-/

public section

namespace Papers.arxiv_2610_27846

open Multiplicative (toAdd ofAdd)

/-! ### Arithmetic Helpers for Table Evaluations -/

section Helpers

private lemma zmod_card_eq'' (n : ℕ) : Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma cyclic_pow_mono_inv {p k₀ k : ℕ} (hp : p.Prime) (hk : k₀ ≤ k) :
    (1 : ℚ) / (Nat.cyclicElementOrderSum (p ^ k) : ℚ) ≤
      1 / (Nat.cyclicElementOrderSum (p ^ k₀) : ℚ) := by
  have hpos0 : (0 : ℚ) < Nat.cyclicElementOrderSum (p ^ k₀) :=
    Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos (pow_pos hp.pos k₀))
  have hmono : Nat.cyclicElementOrderSum (p ^ k₀) ≤ Nat.cyclicElementOrderSum (p ^ k) :=
    Nat.cyclicElementOrderSum_mono_dvd (Nat.pow_dvd_pow p hk) (pow_pos hp.pos k)
  exact one_div_le_one_div_of_le hpos0 (by exact_mod_cast hmono)

private lemma cyclic_val_three : (Nat.cyclicElementOrderSum 3 : ℚ) = 7 := by norm_num

private lemma cyclic_val_five : (Nat.cyclicElementOrderSum 5 : ℚ) = 21 := by
  have h := (by decide : Nat.Prime 5).cast_cyclicElementOrderSum_pow 1
  rw [pow_one] at h; rw [h]; norm_num

private lemma cyclic_val_seven : (Nat.cyclicElementOrderSum 7 : ℚ) = 43 := by
  have h := (by decide : Nat.Prime 7).cast_cyclicElementOrderSum_pow 1
  rw [pow_one] at h; rw [h]; norm_num

private lemma cyclic_val_nine : (Nat.cyclicElementOrderSum 9 : ℚ) = 61 := by
  have h := Nat.prime_three.cast_cyclicElementOrderSum_pow 2
  rw [show (3 : ℕ) ^ 2 = 9 by decide] at h; rw [h]; norm_num

private lemma cyclic_val_eleven : (Nat.cyclicElementOrderSum 11 : ℚ) = 111 := by
  have h := (by decide : Nat.Prime 11).cast_cyclicElementOrderSum_pow 1
  rw [pow_one] at h; rw [h]; norm_num

private lemma cyclic_val_fifteen : (Nat.cyclicElementOrderSum 15 : ℚ) = 147 := by
  rw [show (15 : ℕ) = 3 * 5 by decide, (by decide : Nat.Coprime 3 5).cyclicElementOrderSum_mul]
  push_cast; rw [cyclic_val_three, cyclic_val_five]; norm_num

private lemma cyclic_val_two_pow_one : (Nat.cyclicElementOrderSum (2 ^ 1) : ℚ) = 3 := by
  norm_num

private lemma cyclic_val_two_pow_two : (Nat.cyclicElementOrderSum (2 ^ 2) : ℚ) = 11 := by
  rw [Nat.prime_two.cast_cyclicElementOrderSum_pow 2]; norm_num

private lemma cyclic_val_two_pow_three : (Nat.cyclicElementOrderSum (2 ^ 3) : ℚ) = 43 := by
  rw [Nat.prime_two.cast_cyclicElementOrderSum_pow 3]; norm_num

private lemma cyclic_val_two_pow_four : (Nat.cyclicElementOrderSum (2 ^ 4) : ℚ) = 171 := by
  rw [Nat.prime_two.cast_cyclicElementOrderSum_pow 4]; norm_num

private lemma cyclic_val_two_pow_five : (Nat.cyclicElementOrderSum (2 ^ 5) : ℚ) = 683 := by
  rw [Nat.prime_two.cast_cyclicElementOrderSum_pow 5]; norm_num

private lemma cyclic_val_three_pow_one : (Nat.cyclicElementOrderSum (3 ^ 1) : ℚ) = 7 := by
  norm_num

private lemma cyclic_val_three_pow_two : (Nat.cyclicElementOrderSum (3 ^ 2) : ℚ) = 61 := by
  rw [Nat.prime_three.cast_cyclicElementOrderSum_pow 2]; norm_num

private lemma cyclic_val_three_pow_three : (Nat.cyclicElementOrderSum (3 ^ 3) : ℚ) = 547 := by
  rw [Nat.prime_three.cast_cyclicElementOrderSum_pow 3]; norm_num

private lemma two_pow_psi_rewrite {a : ℕ} :
    ((2 : ℚ) ^ (2 * a) + 5) / ((2 : ℚ) ^ (2 * a + 1) + 1) =
      1 / 2 + (3 / 2) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) := by
  have hcyc : (Nat.cyclicElementOrderSum (2 ^ a) : ℚ) = ((2 : ℚ) ^ (2 * a + 1) + 1) / 3 := by
    rw [Nat.prime_two.cast_cyclicElementOrderSum_pow a]; norm_num
  have hden : (0 : ℚ) < (2 : ℚ) ^ (2 * a + 1) + 1 := by positivity
  rw [hcyc, pow_succ']
  field_simp [hden.ne']
  ring

private lemma split_psi_rewrite {a : ℕ} (ha : 1 ≤ a) (r : ℚ) :
    ((2 : ℚ) ^ (2 * a - 1) + 1) / ((2 : ℚ) ^ (2 * a + 1) + 1) +
      r * ((3 * (2 : ℚ) ^ (2 * a - 1)) / ((2 : ℚ) ^ (2 * a + 1) + 1)) =
      (1 + 3 * r) / 4 + ((1 - r) / 4) *
        (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) := by
  have hcyc : (Nat.cyclicElementOrderSum (2 ^ a) : ℚ) = ((2 : ℚ) ^ (2 * a + 1) + 1) / 3 := by
    rw [Nat.prime_two.cast_cyclicElementOrderSum_pow a]; norm_num
  have hpow : (2 : ℚ) ^ (2 * a + 1) = 4 * (2 : ℚ) ^ (2 * a - 1) := by
    rw [show 2 * a + 1 = (2 * a - 1) + 2 by omega, pow_add]; ring
  have hden : (0 : ℚ) < (2 : ℚ) ^ (2 * a + 1) + 1 := by positivity
  rw [hcyc, hpow]
  field_simp [hden.ne']
  ring

private lemma prime_pow_linear_bounds {p k₀ k : ℕ} (hp : p.Prime) (hk : k₀ ≤ k)
    {q c d : ℚ} (hq : q = c + d * (1 / (Nat.cyclicElementOrderSum (p ^ k) : ℚ))) (hd : 0 < d) :
    c < q ∧ q ≤ c + d * (1 / (Nat.cyclicElementOrderSum (p ^ k₀) : ℚ)) := by
  have hpos : (0 : ℚ) < Nat.cyclicElementOrderSum (p ^ k) :=
    Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos (pow_pos hp.pos k))
  have hinv := cyclic_pow_mono_inv hp hk
  refine ⟨?_, ?_⟩
  · rw [hq]; nlinarith [div_pos (by norm_num : (0 : ℚ) < 1) hpos]
  · rw [hq]; nlinarith

end Helpers

/-! ### Table 1 Properties (Rows 1--12) -/

section Table1Rows

/-- **Table 1 Row 1** (`Largesum.tex:148`): for $a \ge 1, b \ge 1$, the group
$G = C_{3^{b-1}} \times (C_3 \rtimes C_{2^a})$ has order $2^a 3^b$, satisfies
`NoCyclicSylowInCenter`, and has $\psi'(G) = \frac{1}{3} + (\frac{5}{3} + \frac{1}{\psi(2^a)})
\frac{1}{\psi(3^b)} \in (1/3, 13/21]$. -/
theorem table1_row1_props {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let G := Multiplicative (ZMod (3 ^ (b - 1))) ×
      SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha)
    Nat.card G = 2 ^ a * 3 ^ b ∧ NoCyclicSylowInCenter G ∧
    Group.normalizedElementOrderSum G =
      1 / 3 + (5 / 3 + 1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) *
        (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)) ∧
    1 / 3 < Group.normalizedElementOrderSum G ∧
    Group.normalizedElementOrderSum G ≤ 13 / 21 := by
  intro G
  have : NeZero (3 ^ (b - 1)) := ⟨pow_ne_zero _ (by decide)⟩
  have hcard : Nat.card G = 2 ^ a * 3 ^ b := by
    rw [Nat.card_prod, zmod_card_eq'', split_nat_card ha,
      show 3 ^ b = 3 ^ (b - 1) * 3 by rw [← pow_succ, Nat.sub_add_cancel hb]]
    ring
  have hpsi := row1_psiPrime_eq ha hb
  have hpos3 : (0 : ℚ) < Nat.cyclicElementOrderSum (3 ^ b) :=
    Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos (pow_pos (by decide) b))
  have hinv2 : 1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ) ≤ 1 / 3 := by
    simpa [cyclic_val_two_pow_one] using cyclic_pow_mono_inv Nat.prime_two ha
  have hinv3 : 1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ) ≤ 1 / 7 := by
    simpa [cyclic_val_three_pow_one] using cyclic_pow_mono_inv Nat.prime_three hb
  refine ⟨hcard, row1_noCyclicSylowInCenter ha hb, hpsi, ?_, ?_⟩
  · rw [hpsi]
    have h1 : (0 : ℚ) < 5 / 3 + 1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ) := by positivity
    nlinarith [div_pos (by norm_num : (0 : ℚ) < 1) hpos3]
  · rw [hpsi]
    have h1 : 5 / 3 + 1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ) ≤ 2 := by linarith
    have h2 : (0 : ℚ) ≤ 1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ) := by positivity
    nlinarith

/-- **Table 1 Row 2** (`Largesum.tex:151`): for $a \ge 2$, $C_{2^{a-1}} \times C_2$ has order
$2^a$, satisfies `NoCyclicSylowInCenter`, and has $\psi' = \frac{1}{2} + \frac{3}{2\psi(2^a)}
\in (1/2, 7/11] \subseteq (1/3, \infty)$. -/
theorem table1_row2_props {a : ℕ} (ha : 2 ≤ a) :
    let G := Multiplicative (ZMod (2 ^ (a - 1))) × Multiplicative (ZMod 2)
    Nat.card G = 2 ^ a ∧ NoCyclicSylowInCenter G ∧
    Group.normalizedElementOrderSum G =
      1 / 2 + (3 / 2) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) ∧
    1 / 2 < Group.normalizedElementOrderSum G ∧
    Group.normalizedElementOrderSum G ≤ 7 / 11 ∧
    1 / 3 < Group.normalizedElementOrderSum G := by
  intro G
  have hinfo := IsPGroup.exists_isCyclic_index_eq_two_prod_two_pow ha
  have e : G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (a - 1))) :=
    MulEquiv.prodComm
  have hcard : Nat.card G = 2 ^ a := (Nat.card_congr e.toEquiv).trans hinfo.1
  have hnc : ¬ IsCyclic G := fun hc ↦ hinfo.2.1 (isCyclic_of_surjective e.toMonoidHom e.surjective)
  have hpg : IsPGroup 2 G := IsPGroup.iff_card.mpr ⟨a, hcard⟩
  have hpsi : Group.normalizedElementOrderSum G =
      1 / 2 + (3 / 2) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) := by
    rw [Group.normalizedElementOrderSum_congr e,
      Group.normalizedElementOrderSum_zmod_two_prod_two_pow (by omega), two_pow_psi_rewrite]
  have hb := prime_pow_linear_bounds Nat.prime_two ha hpsi (by norm_num)
  rw [cyclic_val_two_pow_two] at hb
  exact ⟨hcard, noCyclicSylowInCenter_of_isPGroup Nat.prime_two hpg hnc, hpsi,
    hb.1, by linarith, by linarith⟩

/-- **Table 1 Row 3** (`Largesum.tex:153`): for $a \ge 4$, $M_{2^a}$ has order $2^a$, satisfies
`NoCyclicSylowInCenter`, and has $\psi' = \frac{1}{2} + \frac{3}{2\psi(2^a)} \in (1/2, 29/57]
\subseteq (1/3, \infty)$. -/
theorem table1_row3_props {a : ℕ} (ha : 4 ≤ a) :
    let G := ModularMaximalCyclicGroup 2 (a - 3)
    Nat.card G = 2 ^ a ∧ NoCyclicSylowInCenter G ∧
    Group.normalizedElementOrderSum G =
      1 / 2 + (3 / 2) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) ∧
    1 / 2 < Group.normalizedElementOrderSum G ∧
    Group.normalizedElementOrderSum G ≤ 29 / 57 ∧
    1 / 3 < Group.normalizedElementOrderSum G := by
  intro G
  have hinfo := IsPGroup.exists_isCyclic_index_eq_two_modular ha
  have hpg : IsPGroup 2 G := IsPGroup.iff_card.mpr ⟨a, hinfo.1⟩
  have hpsi : Group.normalizedElementOrderSum G =
      1 / 2 + (3 / 2) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) := by
    rw [ModularMaximalCyclicGroup.normalizedElementOrderSum_two_sub_three ha, two_pow_psi_rewrite]
  have hb := prime_pow_linear_bounds Nat.prime_two ha hpsi (by norm_num)
  rw [cyclic_val_two_pow_four] at hb
  exact ⟨hinfo.1, noCyclicSylowInCenter_of_isPGroup Nat.prime_two hpg hinfo.2.1, hpsi,
    hb.1, by linarith, by linarith⟩

/-- **Table 1 Row 4** (`Largesum.tex:155`): for $a \ge 1$, $C_5 \rtimes C_{2^a}$ has order
$2^a \cdot 5$, satisfies `NoCyclicSylowInCenter`, and has $\psi' = \frac{3}{7} +
\frac{4}{21 \psi(2^a)} \in (3/7, 31/63] \subseteq (1/3, \infty)$. -/
theorem table1_row4_props {a : ℕ} (ha : 1 ≤ a) :
    let G := SplitMetacyclicGroup 5 (2 ^ a) (invUnit 5) (invUnit_pow_two_pow 5 ha)
    Nat.card G = 2 ^ a * 5 ∧ NoCyclicSylowInCenter G ∧
    Group.normalizedElementOrderSum G =
      3 / 7 + (4 / 21) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) ∧
    3 / 7 < Group.normalizedElementOrderSum G ∧
    Group.normalizedElementOrderSum G ≤ 31 / 63 ∧
    1 / 3 < Group.normalizedElementOrderSum G := by
  intro G
  have hcard : Nat.card G = 2 ^ a * 5 := by rw [split_nat_card ha, mul_comm]
  have hpsi : Group.normalizedElementOrderSum G =
      3 / 7 + (4 / 21) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) := by
    rw [split_psiPrime_eq (by decide) (by decide) ha, cyclic_val_five, split_psi_rewrite ha]
    ring
  have hb := prime_pow_linear_bounds Nat.prime_two ha hpsi (by norm_num)
  rw [cyclic_val_two_pow_one] at hb
  exact ⟨hcard, split_noCyclicSylowInCenter (by decide) (by decide) ha, hpsi,
    hb.1, by linarith, by linarith⟩

/-- **Table 1 Row 5** (`Largesum.tex:157`): for $b \ge 1$, $(C_2 \times C_2) \rtimes C_{3^b}$ has
order $2^2 \cdot 3^b$, satisfies `NoCyclicSylowInCenter`, and has $\psi' = \frac{13}{33} +
\frac{2}{33 \psi(3^b)} \in (13/33, 31/77] \subseteq (1/3, \infty)$. -/
theorem table1_row5_props {b : ℕ} (hb : 1 ≤ b) :
    let G := V4SemidirectCyclic b hb
    Nat.card G = 2 ^ 2 * 3 ^ b ∧ NoCyclicSylowInCenter G ∧
    Group.normalizedElementOrderSum G =
      13 / 33 + (2 / 33) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)) ∧
    13 / 33 < Group.normalizedElementOrderSum G ∧
    Group.normalizedElementOrderSum G ≤ 31 / 77 ∧
    1 / 3 < Group.normalizedElementOrderSum G := by
  intro G
  have hpsi := v4Semidirect_psiPrime_eq hb
  have hbn := prime_pow_linear_bounds Nat.prime_three hb hpsi (by norm_num)
  rw [cyclic_val_three_pow_one] at hbn
  exact ⟨v4Semidirect_nat_card hb, v4Semidirect_noCyclicSylowInCenter hb, hpsi,
    hbn.1, by linarith, by linarith⟩

/-- **Table 1 Row 6** (`Largesum.tex:159`): for $a \ge 1$, $C_7 \rtimes C_{2^a}$ has order
$2^a \cdot 7$, satisfies `NoCyclicSylowInCenter`, and has $\psi' = \frac{16}{43} +
\frac{9}{43 \psi(2^a)} \in (16/43, 19/43] \subseteq (1/3, \infty)$. -/
theorem table1_row6_props {a : ℕ} (ha : 1 ≤ a) :
    let G := SplitMetacyclicGroup 7 (2 ^ a) (invUnit 7) (invUnit_pow_two_pow 7 ha)
    Nat.card G = 2 ^ a * 7 ∧ NoCyclicSylowInCenter G ∧
    Group.normalizedElementOrderSum G =
      16 / 43 + (9 / 43) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) ∧
    16 / 43 < Group.normalizedElementOrderSum G ∧
    Group.normalizedElementOrderSum G ≤ 19 / 43 ∧
    1 / 3 < Group.normalizedElementOrderSum G := by
  intro G
  have hcard : Nat.card G = 2 ^ a * 7 := by rw [split_nat_card ha, mul_comm]
  have hpsi : Group.normalizedElementOrderSum G =
      16 / 43 + (9 / 43) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) := by
    rw [split_psiPrime_eq (by decide) (by decide) ha, cyclic_val_seven, split_psi_rewrite ha]
    ring
  have hb := prime_pow_linear_bounds Nat.prime_two ha hpsi (by norm_num)
  rw [cyclic_val_two_pow_one] at hb
  exact ⟨hcard, split_noCyclicSylowInCenter (by decide) (by decide) ha, hpsi,
    hb.1, by linarith, by linarith⟩

/-- **Table 1 Row 7** (`Largesum.tex:161`): for $a \ge 1$, $C_9 \rtimes C_{2^a}$ has order
$2^a \cdot 3^2$, satisfies `NoCyclicSylowInCenter`, and has $\psi' = \frac{22}{61} +
\frac{13}{61 \psi(2^a)} \in (22/61, 79/183] \subseteq (1/3, \infty)$. -/
theorem table1_row7_props {a : ℕ} (ha : 1 ≤ a) :
    let G := SplitMetacyclicGroup 9 (2 ^ a) (invUnit 9) (invUnit_pow_two_pow 9 ha)
    Nat.card G = 2 ^ a * 3 ^ 2 ∧ NoCyclicSylowInCenter G ∧
    Group.normalizedElementOrderSum G =
      22 / 61 + (13 / 61) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) ∧
    22 / 61 < Group.normalizedElementOrderSum G ∧
    Group.normalizedElementOrderSum G ≤ 79 / 183 ∧
    1 / 3 < Group.normalizedElementOrderSum G := by
  intro G
  have hcard : Nat.card G = 2 ^ a * 3 ^ 2 := by rw [split_nat_card ha]; ring
  have hpsi : Group.normalizedElementOrderSum G =
      22 / 61 + (13 / 61) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) := by
    rw [split_psiPrime_eq (by decide) (by decide) ha, cyclic_val_nine, split_psi_rewrite ha]
    ring
  have hb := prime_pow_linear_bounds Nat.prime_two ha hpsi (by norm_num)
  rw [cyclic_val_two_pow_one] at hb
  exact ⟨hcard, split_noCyclicSylowInCenter (by decide) (by decide) ha, hpsi,
    hb.1, by linarith, by linarith⟩

/-- **Table 1 Row 8** (`Largesum.tex:163`): for $a \ge 2$, $C_{2^{a-1}} \times D_6$ has order
$2^a \cdot 3$, satisfies `NoCyclicSylowInCenter`, and has $\psi' = \frac{5}{14} +
\frac{11}{14 \psi(2^a)} \in (5/14, 3/7] \subseteq (1/3, \infty)$. -/
theorem table1_row8_props {a : ℕ} (ha : 2 ≤ a) :
    let G := Multiplicative (ZMod (2 ^ (a - 1))) × DihedralGroup 3
    Nat.card G = 2 ^ a * 3 ∧ NoCyclicSylowInCenter G ∧
    Group.normalizedElementOrderSum G =
      5 / 14 + (11 / 14) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) ∧
    5 / 14 < Group.normalizedElementOrderSum G ∧
    Group.normalizedElementOrderSum G ≤ 3 / 7 ∧
    1 / 3 < Group.normalizedElementOrderSum G := by
  intro G
  obtain ⟨hcard, hZ, hpsi⟩ := zmod_prod_dihedral3_props ha
  have hb := prime_pow_linear_bounds Nat.prime_two ha hpsi (by norm_num)
  rw [cyclic_val_two_pow_two] at hb
  exact ⟨hcard, hZ, hpsi, hb.1, by linarith, by linarith⟩

/-- **Table 1 Row 9** (`Largesum.tex:165`): for $a \ge 4$, $C_3 \rtimes M_{2^a}$ has order
$2^a \cdot 3$, satisfies `NoCyclicSylowInCenter`, and has $\psi' = \frac{5}{14} +
\frac{11}{14 \psi(2^a)} \in (5/14, 433/1197] \subseteq (1/3, \infty)$. -/
theorem table1_row9_props {a : ℕ} (ha : 4 ≤ a) :
    let G := C3SemidirectMod2 (a - 3)
    Nat.card G = 2 ^ a * 3 ∧ NoCyclicSylowInCenter G ∧
    Group.normalizedElementOrderSum G =
      5 / 14 + (11 / 14) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) ∧
    5 / 14 < Group.normalizedElementOrderSum G ∧
    Group.normalizedElementOrderSum G ≤ 433 / 1197 ∧
    1 / 3 < Group.normalizedElementOrderSum G := by
  intro G
  obtain ⟨hcard, hZ, hpsi⟩ := c3SemidirectMod2_props ha
  have hb := prime_pow_linear_bounds Nat.prime_two ha hpsi (by norm_num)
  rw [cyclic_val_two_pow_four] at hb
  exact ⟨hcard, hZ, hpsi, hb.1, by linarith, by linarith⟩

/-- **Table 1 Row 10** (`Largesum.tex:167`): for $b \ge 2$, $C_{3^{b-1}} \times C_3$ has order
$3^b$, satisfies `NoCyclicSylowInCenter`, and has $\psi' = \frac{1}{3} + \frac{14}{3\psi(3^b)}
\in (1/3, 25/61]$. -/
theorem table1_row10_props {b : ℕ} (hb : 2 ≤ b) :
    let G := Multiplicative (ZMod (3 ^ (b - 1))) × Multiplicative (ZMod 3)
    Nat.card G = 3 ^ b ∧ NoCyclicSylowInCenter G ∧
    Group.normalizedElementOrderSum G =
      1 / 3 + (14 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)) ∧
    1 / 3 < Group.normalizedElementOrderSum G ∧
    Group.normalizedElementOrderSum G ≤ 25 / 61 := by
  intro G
  have hinfo := IsPGroup.exists_isCyclic_index_eq_prime_prod_pow Nat.prime_three hb
  have e : G ≃* Multiplicative (ZMod 3) × Multiplicative (ZMod (3 ^ (b - 1))) :=
    MulEquiv.prodComm
  have hcard : Nat.card G = 3 ^ b := (Nat.card_congr e.toEquiv).trans hinfo.1
  have hnc : ¬ IsCyclic G := fun hc ↦ hinfo.2.1 (isCyclic_of_surjective e.toMonoidHom e.surjective)
  have hpg : IsPGroup 3 G := IsPGroup.iff_card.mpr ⟨b, hcard⟩
  have hpsi : Group.normalizedElementOrderSum G =
      1 / 3 + (14 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)) := by
    have h := lemma2_normalized_zmod_prime_pow_prod_prime Nat.prime_three hb
    norm_num at h
    simpa [one_div] using h
  have hbn := prime_pow_linear_bounds Nat.prime_three hb hpsi (by norm_num)
  rw [cyclic_val_three_pow_two] at hbn
  exact ⟨hcard, noCyclicSylowInCenter_of_isPGroup Nat.prime_three hpg hnc, hpsi,
    hbn.1, by linarith⟩

/-- **Table 1 Row 11** (`Largesum.tex:169`): for $b \ge 3$, $M_{3^b}$ has order $3^b$, satisfies
`NoCyclicSylowInCenter`, and has
$\psi' = \frac{1}{3} + \frac{14}{3\psi(3^b)} \in (1/3, 187/547]$. -/
theorem table1_row11_props {b : ℕ} (hb : 3 ≤ b) :
    let G := ModularMaximalCyclicGroup 3 (b - 3)
    Nat.card G = 3 ^ b ∧ NoCyclicSylowInCenter G ∧
    Group.normalizedElementOrderSum G =
      1 / 3 + (14 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)) ∧
    1 / 3 < Group.normalizedElementOrderSum G ∧
    Group.normalizedElementOrderSum G ≤ 187 / 547 := by
  intro G
  have hinfo := IsPGroup.exists_isCyclic_index_eq_prime_modular Nat.prime_three hb
  have hpg : IsPGroup 3 G := IsPGroup.iff_card.mpr ⟨b, hinfo.1⟩
  have h4 := lemma4_noncyclic_three_group hinfo.1 hinfo.2.1 hinfo.2.2
  have hbn := prime_pow_linear_bounds Nat.prime_three hb h4.1 (by norm_num)
  rw [cyclic_val_three_pow_three] at hbn
  exact ⟨hinfo.1, noCyclicSylowInCenter_of_isPGroup Nat.prime_three hpg hinfo.2.1,
    h4.1, h4.2.1, by linarith⟩

/-- **Table 1 Row 12** (`Largesum.tex:171`, with sharp upper bound repair from
`Preliminaries.lean`): for odd $m \ge 11$, $D_{2m}$ has order $2m$, satisfies
`NoCyclicSylowInCenter`, and has
$\psi'(D_{2m}) = \frac{1}{3} + \frac{2}{3} \frac{m}{\psi(m)} \in (1/3, 59/147]$. -/
theorem table1_row12_props {m : ℕ} (hm : 11 ≤ m) (hodd : Odd m) :
    let G := DihedralGroup m
    Nat.card G = 2 * m ∧ NoCyclicSylowInCenter G ∧
    Group.normalizedElementOrderSum G =
      1 / 3 + (2 / 3) * ((m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ)) ∧
    1 / 3 < Group.normalizedElementOrderSum G ∧
    Group.normalizedElementOrderSum G ≤ 59 / 147 := by
  intro G
  have hcard : Nat.card G = 2 * m := by rw [DihedralGroup.nat_card, mul_comm]
  exact ⟨hcard, dihedral_noCyclicSylowInCenter (by omega),
    dihedral_normalizedElementOrderSum_of_odd (by omega) hodd,
    dihedral_normalizedElementOrderSum_gt_one_div_three (by omega) hodd,
    dihedral_normalizedElementOrderSum_le_sharp hm hodd⟩

end Table1Rows

/-! ### Table 2 Properties (Rows 1--13) -/

section Table2Rows

/-- **Table 2 Row 1**: $Q_8$ has order $8$, `NoCyclicSylowInCenter`, and $\psi' = 27/43$. -/
theorem table2_row1_props :
    Nat.card (QuaternionGroup 2) = 8 ∧ NoCyclicSylowInCenter (QuaternionGroup 2) ∧
    Group.normalizedElementOrderSum (QuaternionGroup 2) = 27 / 43 ∧
    1 / 3 < Group.normalizedElementOrderSum (QuaternionGroup 2) := by
  have hinfo := IsPGroup.exists_isCyclic_index_eq_two_quaternion (n := 3) (by decide)
  have hcard : Nat.card (QuaternionGroup 2) = 8 := by simpa using hinfo.1
  have hpg : IsPGroup 2 (QuaternionGroup 2) := IsPGroup.iff_card.mpr ⟨3, hcard⟩
  have hpsi : Group.normalizedElementOrderSum (QuaternionGroup 2) = 27 / 43 :=
    Group.normalizedElementOrderSum_quaternionGroup_two
  exact ⟨hcard, noCyclicSylowInCenter_of_isPGroup Nat.prime_two hpg hinfo.2.1, hpsi, by linarith⟩

/-- **Table 2 Row 2**: $D_8$ has order $8$, `NoCyclicSylowInCenter`, and $\psi' = 19/43$. -/
theorem table2_row2_props :
    Nat.card (DihedralGroup 4) = 8 ∧ NoCyclicSylowInCenter (DihedralGroup 4) ∧
    Group.normalizedElementOrderSum (DihedralGroup 4) = 19 / 43 ∧
    1 / 3 < Group.normalizedElementOrderSum (DihedralGroup 4) := by
  have hcard : Nat.card (DihedralGroup 4) = 8 := by rw [DihedralGroup.nat_card]
  have hpsi : Group.normalizedElementOrderSum (DihedralGroup 4) = 19 / 43 := by
    have h := DihedralGroup.normalizedElementOrderSum_two_pow (n := 3) (by decide)
    norm_num at h; exact h
  exact ⟨hcard, dihedral_noCyclicSylowInCenter (by decide), hpsi, by linarith⟩

/-- **Table 2 Row 3**: $Q_{16}$ has order $16$, `NoCyclicSylowInCenter`, and $\psi' = 25/57$. -/
theorem table2_row3_props :
    Nat.card (QuaternionGroup 4) = 16 ∧ NoCyclicSylowInCenter (QuaternionGroup 4) ∧
    Group.normalizedElementOrderSum (QuaternionGroup 4) = 25 / 57 ∧
    1 / 3 < Group.normalizedElementOrderSum (QuaternionGroup 4) := by
  have hinfo := IsPGroup.exists_isCyclic_index_eq_two_quaternion (n := 4) (by decide)
  have hcard : Nat.card (QuaternionGroup 4) = 16 := by simpa using hinfo.1
  have hpg : IsPGroup 2 (QuaternionGroup 4) := IsPGroup.iff_card.mpr ⟨4, hcard⟩
  have hpsi : Group.normalizedElementOrderSum (QuaternionGroup 4) = 25 / 57 := by
    have h := QuaternionGroup.normalizedElementOrderSum_two_pow (n := 4) (by decide)
    norm_num at h; exact h
  exact ⟨hcard, noCyclicSylowInCenter_of_isPGroup Nat.prime_two hpg hinfo.2.1, hpsi, by linarith⟩

/-- **Table 2 Row 4**: $C_3 \rtimes Q_8$ has order $24$, `NoCyclicSylowInCenter`, and
$\psi' = 125/301$. -/
theorem table2_row4_props :
    Nat.card (ZModSemidirectQuaternion 3 2) = 24 ∧
    NoCyclicSylowInCenter (ZModSemidirectQuaternion 3 2) ∧
    Group.normalizedElementOrderSum (ZModSemidirectQuaternion 3 2) = 125 / 301 ∧
    1 / 3 < Group.normalizedElementOrderSum (ZModSemidirectQuaternion 3 2) := by
  obtain ⟨hcard, hZ, hpsi⟩ := zmodSemidirectQuat_props (m := 3) (by decide) (by decide)
  rw [cyclic_val_three] at hpsi
  norm_num at hpsi
  exact ⟨hcard, hZ, hpsi, by linarith⟩

/-- **Table 2 Row 5**: $SD_{16}$ has order $16$, `NoCyclicSylowInCenter`, and $\psi' = 67/171$. -/
theorem table2_row5_props :
    Nat.card (SemidihedralGroup 0) = 16 ∧ NoCyclicSylowInCenter (SemidihedralGroup 0) ∧
    Group.normalizedElementOrderSum (SemidihedralGroup 0) = 67 / 171 ∧
    1 / 3 < Group.normalizedElementOrderSum (SemidihedralGroup 0) := by
  have : Finite (SemidihedralGroup 0) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hinfo := IsPGroup.exists_isCyclic_index_eq_two_semidihedral (n := 4) (by decide)
  have hcard : Nat.card (SemidihedralGroup 0) = 16 := SemidihedralGroup.nat_card 0
  have hpg : IsPGroup 2 (SemidihedralGroup 0) := SemidihedralGroup.isPGroup 0
  have hpsi : Group.normalizedElementOrderSum (SemidihedralGroup 0) = 67 / 171 := by
    have h := SemidihedralGroup.normalizedElementOrderSum_sub_four (n := 4) (by decide)
    norm_num at h; exact h
  exact ⟨hcard, noCyclicSylowInCenter_of_isPGroup Nat.prime_two hpg hinfo.2.1, hpsi, by linarith⟩

/-- **Table 2 Row 6**: $D_{20}$ has order $20$, `NoCyclicSylowInCenter`, and $\psi' = 83/231$. -/
theorem table2_row6_props :
    Nat.card (DihedralGroup 10) = 20 ∧ NoCyclicSylowInCenter (DihedralGroup 10) ∧
    Group.normalizedElementOrderSum (DihedralGroup 10) = 83 / 231 ∧
    1 / 3 < Group.normalizedElementOrderSum (DihedralGroup 10) := by
  have hcard : Nat.card (DihedralGroup 10) = 20 := by rw [DihedralGroup.nat_card]
  have hpsi : Group.normalizedElementOrderSum (DihedralGroup 10) = 83 / 231 :=
    dihedral_ten_psiPrime_eq
  exact ⟨hcard, dihedral_noCyclicSylowInCenter (by decide), hpsi, by linarith⟩

private lemma elem_abelian_eight_orderOf {g : Multiplicative (ZMod 2) ×
    Multiplicative (ZMod 2) × Multiplicative (ZMod 2)} (hg : g ≠ 1) : orderOf g = 2 := by
  have h2z : ∀ z : ZMod 2, (2 : ℕ) • z = 0 := by decide
  have hsq : g ^ 2 = 1 := Prod.ext (Multiplicative.toAdd.injective (h2z (toAdd g.1)))
    (Prod.ext (Multiplicative.toAdd.injective (h2z (toAdd g.2.1)))
      (Multiplicative.toAdd.injective (h2z (toAdd g.2.2))))
  exact orderOf_eq_prime hsq hg

/-- **Table 2 Row 7**: $C_2 \times C_2 \times C_2$ has order $8$, `NoCyclicSylowInCenter`, and
$\psi' = 15/43$. -/
theorem table2_row7_props :
    let G := Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
    Nat.card G = 8 ∧ NoCyclicSylowInCenter G ∧
    Group.normalizedElementOrderSum G = 15 / 43 ∧
    1 / 3 < Group.normalizedElementOrderSum G := by
  intro G
  have hcard : Nat.card G = 8 := by
    rw [Nat.card_prod, Nat.card_prod, zmod_card_eq'' 2]
  have hnc : ¬ IsCyclic G := fun hcyc ↦ by
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
    rw [hcard] at hg
    by_cases hg1 : g = 1
    · rw [hg1, orderOf_one] at hg; omega
    · rw [elem_abelian_eight_orderOf hg1] at hg; omega
  have hpg : IsPGroup 2 G := IsPGroup.iff_card.mpr ⟨3, hcard⟩
  have hsum : Monoid.elementOrderSum G = 15 := by
    rw [Monoid.elementOrderSum_eq_sum,
      ← Finset.add_sum_erase Finset.univ (fun g : G ↦ orderOf g) (Finset.mem_univ (1 : G)),
      orderOf_one]
    have hconst : ∑ g ∈ Finset.univ.erase (1 : G), orderOf g =
        ∑ _g ∈ Finset.univ.erase (1 : G), 2 :=
      Finset.sum_congr rfl fun g hg ↦ elem_abelian_eight_orderOf (Finset.mem_erase.mp hg).1
    rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
    norm_num
  have hpsi : Group.normalizedElementOrderSum G = 15 / 43 := by
    rw [Group.normalizedElementOrderSum_def, hcard, hsum, show (8 : ℕ) = 2 ^ 3 by decide,
      cyclic_val_two_pow_three]
    norm_num
  exact ⟨hcard, noCyclicSylowInCenter_of_isPGroup Nat.prime_two hpg hnc, hpsi, by linarith⟩

/-- **Table 2 Row 8**: $C_{15} \rtimes C_4$ has order $60$, `NoCyclicSylowInCenter`, and
$\psi' = 17/49$. -/
theorem table2_row8_props :
    let G := SplitMetacyclicGroup 15 4 (invUnit 15) (invUnit_pow_two_pow 15 (a := 2) (by omega))
    Nat.card G = 60 ∧ NoCyclicSylowInCenter G ∧
    Group.normalizedElementOrderSum G = 17 / 49 ∧
    1 / 3 < Group.normalizedElementOrderSum G := by
  intro G
  have hcard : Nat.card G = 60 := SplitMetacyclicGroup.nat_card 15 4 _ _
  have hpsi : Group.normalizedElementOrderSum G = 17 / 49 := by
    have h := split_psiPrime_eq (m := 15) (a := 2) (by decide) (by decide) (by omega)
    rw [show Group.normalizedElementOrderSum G =
      Group.normalizedElementOrderSum (SplitMetacyclicGroup 15 (2 ^ 2) (invUnit 15)
        (invUnit_pow_two_pow 15 (a := 2) (by omega))) from rfl, h, cyclic_val_fifteen]
    norm_num
  exact ⟨hcard, split_noCyclicSylowInCenter (by decide) (by decide) (a := 2) (by omega),
    hpsi, by linarith⟩

/-- **Table 2 Row 9**: $D_{16}$ has order $16$, `NoCyclicSylowInCenter`, and $\psi' = 59/171$. -/
theorem table2_row9_props :
    Nat.card (DihedralGroup 8) = 16 ∧ NoCyclicSylowInCenter (DihedralGroup 8) ∧
    Group.normalizedElementOrderSum (DihedralGroup 8) = 59 / 171 ∧
    1 / 3 < Group.normalizedElementOrderSum (DihedralGroup 8) := by
  have hcard : Nat.card (DihedralGroup 8) = 16 := by rw [DihedralGroup.nat_card]
  have hpsi : Group.normalizedElementOrderSum (DihedralGroup 8) = 59 / 171 := by
    have h := DihedralGroup.normalizedElementOrderSum_two_pow (n := 4) (by decide)
    norm_num at h; exact h
  exact ⟨hcard, dihedral_noCyclicSylowInCenter (by decide), hpsi, by linarith⟩

/-- **Table 2 Row 10**: $C_{11} \rtimes C_4$ has order $44$, `NoCyclicSylowInCenter`, and
$\psi' = 421/1221$. -/
theorem table2_row10_props :
    let G := SplitMetacyclicGroup 11 4 (invUnit 11) (invUnit_pow_two_pow 11 (a := 2) (by omega))
    Nat.card G = 44 ∧ NoCyclicSylowInCenter G ∧
    Group.normalizedElementOrderSum G = 421 / 1221 ∧
    1 / 3 < Group.normalizedElementOrderSum G := by
  intro G
  have hcard : Nat.card G = 44 := SplitMetacyclicGroup.nat_card 11 4 _ _
  have hpsi : Group.normalizedElementOrderSum G = 421 / 1221 := by
    have h := split_psiPrime_eq (m := 11) (a := 2) (by decide) (by decide) (by omega)
    rw [show Group.normalizedElementOrderSum G =
      Group.normalizedElementOrderSum (SplitMetacyclicGroup 11 (2 ^ 2) (invUnit 11)
        (invUnit_pow_two_pow 11 (a := 2) (by omega))) from rfl, h, cyclic_val_eleven]
    norm_num
  exact ⟨hcard, split_noCyclicSylowInCenter (by decide) (by decide) (a := 2) (by omega),
    hpsi, by linarith⟩

/-- **Table 2 Row 11**: $C_5 \rtimes Q_8$ has order $40$, `NoCyclicSylowInCenter`, and
$\psi' = 311/903$. -/
theorem table2_row11_props :
    Nat.card (ZModSemidirectQuaternion 5 2) = 40 ∧
    NoCyclicSylowInCenter (ZModSemidirectQuaternion 5 2) ∧
    Group.normalizedElementOrderSum (ZModSemidirectQuaternion 5 2) = 311 / 903 ∧
    1 / 3 < Group.normalizedElementOrderSum (ZModSemidirectQuaternion 5 2) := by
  obtain ⟨hcard, hZ, hpsi⟩ := zmodSemidirectQuat_props (m := 5) (by decide) (by decide)
  rw [cyclic_val_five] at hpsi
  norm_num at hpsi
  exact ⟨hcard, hZ, hpsi, by linarith⟩

/-- **Table 2 Row 12**: $Q_{32}$ has order $32$, `NoCyclicSylowInCenter`, and $\psi' = 235/683$. -/
theorem table2_row12_props :
    Nat.card (QuaternionGroup 8) = 32 ∧ NoCyclicSylowInCenter (QuaternionGroup 8) ∧
    Group.normalizedElementOrderSum (QuaternionGroup 8) = 235 / 683 ∧
    1 / 3 < Group.normalizedElementOrderSum (QuaternionGroup 8) := by
  have hinfo := IsPGroup.exists_isCyclic_index_eq_two_quaternion (n := 5) (by decide)
  have hcard : Nat.card (QuaternionGroup 8) = 32 := by simpa using hinfo.1
  have hpg : IsPGroup 2 (QuaternionGroup 8) := IsPGroup.iff_card.mpr ⟨5, hcard⟩
  have hpsi : Group.normalizedElementOrderSum (QuaternionGroup 8) = 235 / 683 := by
    have h := QuaternionGroup.normalizedElementOrderSum_two_pow (n := 5) (by decide)
    norm_num at h; exact h
  exact ⟨hcard, noCyclicSylowInCenter_of_isPGroup Nat.prime_two hpg hinfo.2.1, hpsi, by linarith⟩

/-- **Table 2 Row 13**: $D_{24}$ has order $24$, `NoCyclicSylowInCenter`, and $\psi' = 101/301$. -/
theorem table2_row13_props :
    Nat.card (DihedralGroup 12) = 24 ∧ NoCyclicSylowInCenter (DihedralGroup 12) ∧
    Group.normalizedElementOrderSum (DihedralGroup 12) = 101 / 301 ∧
    1 / 3 < Group.normalizedElementOrderSum (DihedralGroup 12) := by
  have hcard : Nat.card (DihedralGroup 12) = 24 := by rw [DihedralGroup.nat_card]
  have hpsi : Group.normalizedElementOrderSum (DihedralGroup 12) = 101 / 301 :=
    dihedral_twelve_psiPrime_eq
  exact ⟨hcard, dihedral_noCyclicSylowInCenter (by decide), hpsi, by linarith⟩

end Table2Rows

/-! ### Converse Classification and Table Disjointness -/

section ConverseAndDisjointness

/-- Every group belonging to Table 1 satisfies `NoCyclicSylowInCenter G` and $\psi'(G) > 1/3$
(`Largesum.tex:138-174`). -/
theorem table1_noCyclicSylowInCenter_and_gt_one_div_three {G : Type*} [Group G]
    (h : InTable1 G) : NoCyclicSylowInCenter G ∧ 1 / 3 < Group.normalizedElementOrderSum G := by
  rw [inTable1_iff] at h
  rcases h with ⟨a, b, ha, hb, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ |
    ⟨b, hb, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ |
    ⟨b, hb, ⟨e⟩⟩ | ⟨b, hb, ⟨e⟩⟩ | ⟨m, hm, hodd, ⟨e⟩⟩
  · have p := table1_row1_props ha hb
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2.1⟩
  · have p := table1_row2_props ha
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2.2.2⟩
  · have p := table1_row3_props ha
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2.2.2⟩
  · have p := table1_row4_props ha
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2.2.2⟩
  · have p := table1_row5_props hb
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2.2.2⟩
  · have p := table1_row6_props ha
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2.2.2⟩
  · have p := table1_row7_props ha
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2.2.2⟩
  · have p := table1_row8_props ha
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2.2.2⟩
  · have p := table1_row9_props ha
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2.2.2⟩
  · have p := table1_row10_props hb
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2.1⟩
  · have p := table1_row11_props hb
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2.1⟩
  · have p := table1_row12_props hm hodd
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2.1⟩

/-- Every group belonging to Table 2 satisfies `NoCyclicSylowInCenter G` and $\psi'(G) > 1/3$
(`Largesum.tex:138, 178-212`). -/
theorem table2_noCyclicSylowInCenter_and_gt_one_div_three {G : Type*} [Group G]
    (h : InTable2 G) : NoCyclicSylowInCenter G ∧ 1 / 3 < Group.normalizedElementOrderSum G := by
  rw [inTable2_iff] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨e⟩ := h; have p := table2_row1_props
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2⟩
  · obtain ⟨e⟩ := h; have p := table2_row2_props
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2⟩
  · obtain ⟨e⟩ := h; have p := table2_row3_props
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2⟩
  · obtain ⟨e⟩ := h; have p := table2_row4_props
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2⟩
  · obtain ⟨e⟩ := h; have p := table2_row5_props
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2⟩
  · obtain ⟨e⟩ := h; have p := table2_row6_props
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2⟩
  · obtain ⟨e⟩ := h; have p := table2_row7_props
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2⟩
  · obtain ⟨e⟩ := h; have p := table2_row8_props
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2⟩
  · obtain ⟨e⟩ := h; have p := table2_row9_props
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2⟩
  · obtain ⟨e⟩ := h; have p := table2_row10_props
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2⟩
  · obtain ⟨e⟩ := h; have p := table2_row11_props
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2⟩
  · obtain ⟨e⟩ := h; have p := table2_row12_props
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2⟩
  · obtain ⟨e⟩ := h; have p := table2_row13_props
    exact ⟨(NoCyclicSylowInCenter.congr e).mpr p.2.1,
      Group.normalizedElementOrderSum_congr e ▸ p.2.2.2⟩

private lemma two_pow_eq_cases {a k : ℕ} (h : k = 2 ^ a) :
    (k = 8 → a = 3) ∧ (k = 16 → a = 4) ∧ (k = 32 → a = 5) ∧ (k = 20 → False) ∧
    (k = 24 → False) ∧ (k = 40 → False) ∧ (k = 44 → False) ∧ (k = 60 → False) := by
  refine ⟨fun h8 ↦ ?_, fun h16 ↦ ?_, fun h32 ↦ ?_, fun h20 ↦ ?_, fun h24 ↦ ?_,
      fun h40 ↦ ?_, fun h44 ↦ ?_, fun h60 ↦ ?_⟩ <;>
    (have ha_lt : a < 6 := by
      by_contra hge
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 6 ≤ a)
      omega
     interval_cases a <;> omega)

private lemma two_pow_mul_three_eq_cases {a k : ℕ} (h : k = 2 ^ a * 3) :
    k ≠ 8 ∧ k ≠ 16 ∧ k ≠ 32 ∧ k ≠ 20 ∧ (k = 24 → a = 3) ∧ k ≠ 40 ∧ k ≠ 44 ∧ k ≠ 60 := by
  refine ⟨fun h8 ↦ ?_, fun h16 ↦ ?_, fun h32 ↦ ?_, fun h20 ↦ ?_, fun h24 ↦ ?_,
      fun h40 ↦ ?_, fun h44 ↦ ?_, fun h60 ↦ ?_⟩ <;>
    (have ha_lt : a < 5 := by
      by_contra hge
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 5 ≤ a)
      omega
     interval_cases a <;> omega)

private lemma two_pow_mul_three_pow_eq_cases {a b k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : k = 2 ^ a * 3 ^ b) :
    k ≠ 8 ∧ k ≠ 16 ∧ k ≠ 32 ∧ k ≠ 20 ∧ (k = 24 → a = 3 ∧ b = 1) ∧
    k ≠ 40 ∧ k ≠ 44 ∧ k ≠ 60 := by
  refine ⟨fun h8 ↦ ?_, fun h16 ↦ ?_, fun h32 ↦ ?_, fun h20 ↦ ?_, fun h24 ↦ ?_,
      fun h40 ↦ ?_, fun h44 ↦ ?_, fun h60 ↦ ?_⟩ <;>
    (have ha_lt : a < 6 := by
      by_contra hge
      have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 6 ≤ a)
      have h2 : 3 ≤ 3 ^ b := Nat.le_self_pow (by omega) 3
      have h12 := Nat.mul_le_mul h1 h2
      omega
     have hb_lt : b < 4 := by
      by_contra hge
      have h1 : 2 ≤ 2 ^ a := Nat.le_self_pow (by omega) 2
      have h2 := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 4 ≤ b)
      have h12 := Nat.mul_le_mul h1 h2
      omega
     interval_cases a <;> interval_cases b <;> omega)

private lemma two_pow_mul_five_eq_cases {a k : ℕ} (_ha : 1 ≤ a) (h : k = 2 ^ a * 5) :
    k ≠ 8 ∧ k ≠ 16 ∧ k ≠ 32 ∧ (k = 20 → a = 2) ∧ k ≠ 24 ∧
    (k = 40 → a = 3) ∧ k ≠ 44 ∧ k ≠ 60 := by
  refine ⟨fun h8 ↦ ?_, fun h16 ↦ ?_, fun h32 ↦ ?_, fun h20 ↦ ?_, fun h24 ↦ ?_,
      fun h40 ↦ ?_, fun h44 ↦ ?_, fun h60 ↦ ?_⟩ <;>
    (have ha_lt : a < 5 := by
      by_contra hge
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 5 ≤ a)
      omega
     interval_cases a <;> omega)

private lemma table1_card_psi_invariant {G : Type*} [Group G] (h : InTable1 G) :
    let n := Nat.card G; let q := Group.normalizedElementOrderSum G
    (n = 8 → q = 23 / 43) ∧ (n = 16 → q = 29 / 57) ∧ (n = 32 → q = 343 / 683) ∧
    (n = 20 → q = 103 / 231) ∧ (n = 24 → q = 173 / 301 ∨ q = 113 / 301) ∧
    (n = 40 → q = 391 / 903) ∧ n ≠ 44 ∧ n ≠ 60 := by
  intro n q
  rw [inTable1_iff] at h
  rcases h with ⟨a, b, ha, hb, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ |
    ⟨b, hb, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ |
    ⟨b, hb, ⟨e⟩⟩ | ⟨b, hb, ⟨e⟩⟩ | ⟨m, hm, hodd, ⟨e⟩⟩
  · have p := table1_row1_props ha hb
    have hn : n = 2 ^ a * 3 ^ b := (Nat.card_congr e.toEquiv).trans p.1
    have hq : q = 1 / 3 + (5 / 3 + 1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) *
        (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)) :=
      (Group.normalizedElementOrderSum_congr e).trans p.2.2.1
    have hc := two_pow_mul_three_pow_eq_cases ha hb hn
    refine ⟨fun h ↦ absurd h hc.1, fun h ↦ absurd h hc.2.1, fun h ↦ absurd h hc.2.2.1,
      fun h ↦ absurd h hc.2.2.2.1, fun h24 ↦ Or.inl ?_, fun h ↦ absurd h hc.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2⟩
    obtain ⟨rfl, rfl⟩ := hc.2.2.2.2.1 h24
    rw [hq, cyclic_val_two_pow_three, cyclic_val_three_pow_one]; norm_num
  · have p := table1_row2_props ha
    have hn : n = 2 ^ a := (Nat.card_congr e.toEquiv).trans p.1
    have hq : q = 1 / 2 + (3 / 2) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) :=
      (Group.normalizedElementOrderSum_congr e).trans p.2.2.1
    have hc := two_pow_eq_cases hn
    refine ⟨fun h8 ↦ ?_, fun h16 ↦ ?_, fun h32 ↦ ?_, fun h ↦ absurd h hc.2.2.2.1,
      fun h ↦ absurd h hc.2.2.2.2.1, fun h ↦ absurd h hc.2.2.2.2.2.1,
      fun h ↦ hc.2.2.2.2.2.2.1 h, fun h ↦ hc.2.2.2.2.2.2.2 h⟩
    · rw [hc.1 h8] at hq; rw [hq, cyclic_val_two_pow_three]; norm_num
    · rw [hc.2.1 h16] at hq; rw [hq, cyclic_val_two_pow_four]; norm_num
    · rw [hc.2.2.1 h32] at hq; rw [hq, cyclic_val_two_pow_five]; norm_num
  · have p := table1_row3_props ha
    have hn : n = 2 ^ a := (Nat.card_congr e.toEquiv).trans p.1
    have hq : q = 1 / 2 + (3 / 2) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) :=
      (Group.normalizedElementOrderSum_congr e).trans p.2.2.1
    have hc := two_pow_eq_cases hn
    refine ⟨fun h8 ↦ ?_, fun h16 ↦ ?_, fun h32 ↦ ?_, fun h ↦ absurd h hc.2.2.2.1,
      fun h ↦ absurd h hc.2.2.2.2.1, fun h ↦ absurd h hc.2.2.2.2.2.1,
      fun h ↦ hc.2.2.2.2.2.2.1 h, fun h ↦ hc.2.2.2.2.2.2.2 h⟩
    · have := hc.1 h8; omega
    · rw [hc.2.1 h16] at hq; rw [hq, cyclic_val_two_pow_four]; norm_num
    · rw [hc.2.2.1 h32] at hq; rw [hq, cyclic_val_two_pow_five]; norm_num
  · have p := table1_row4_props ha
    have hn : n = 2 ^ a * 5 := (Nat.card_congr e.toEquiv).trans p.1
    have hq : q = 3 / 7 + (4 / 21) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) :=
      (Group.normalizedElementOrderSum_congr e).trans p.2.2.1
    have hc := two_pow_mul_five_eq_cases ha hn
    refine ⟨fun h ↦ absurd h hc.1, fun h ↦ absurd h hc.2.1, fun h ↦ absurd h hc.2.2.1,
      fun h20 ↦ ?_, fun h ↦ absurd h hc.2.2.2.2.1, fun h40 ↦ ?_,
      hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2⟩
    · rw [hc.2.2.2.1 h20] at hq; rw [hq, cyclic_val_two_pow_two]; norm_num
    · rw [hc.2.2.2.2.2.1 h40] at hq; rw [hq, cyclic_val_two_pow_three]; norm_num
  · have p := table1_row5_props hb
    have hn : n = 2 ^ 2 * 3 ^ b := (Nat.card_congr e.toEquiv).trans p.1
    have hc := two_pow_mul_three_pow_eq_cases (a := 2) (by omega) hb hn
    refine ⟨fun h ↦ absurd h hc.1, fun h ↦ absurd h hc.2.1, fun h ↦ absurd h hc.2.2.1,
      fun h ↦ absurd h hc.2.2.2.1, fun h24 ↦ ?_, fun h ↦ absurd h hc.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2⟩
    exfalso; have := (hc.2.2.2.2.1 h24).1; omega
  · have p := table1_row6_props ha
    have hn : n = 2 ^ a * 7 := (Nat.card_congr e.toEquiv).trans p.1
    have hm56 : 7 ∣ n := hn ▸ dvd_mul_left 7 _
    refine ⟨fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
      fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  · have p := table1_row7_props ha
    have hn : n = 2 ^ a * 3 ^ 2 := (Nat.card_congr e.toEquiv).trans p.1
    have hc := two_pow_mul_three_pow_eq_cases ha (b := 2) (by decide) hn
    refine ⟨fun h ↦ absurd h hc.1, fun h ↦ absurd h hc.2.1, fun h ↦ absurd h hc.2.2.1,
      fun h ↦ absurd h hc.2.2.2.1, fun h24 ↦ ?_, fun h ↦ absurd h hc.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2⟩
    exfalso; have := (hc.2.2.2.2.1 h24).2; omega
  · have p := table1_row8_props ha
    have hn : n = 2 ^ a * 3 := (Nat.card_congr e.toEquiv).trans p.1
    have hq : q = 5 / 14 + (11 / 14) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) :=
      (Group.normalizedElementOrderSum_congr e).trans p.2.2.1
    have hc := two_pow_mul_three_eq_cases hn
    refine ⟨fun h ↦ absurd h hc.1, fun h ↦ absurd h hc.2.1, fun h ↦ absurd h hc.2.2.1,
      fun h ↦ absurd h hc.2.2.2.1, fun h24 ↦ Or.inr ?_, fun h ↦ absurd h hc.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2⟩
    rw [hc.2.2.2.2.1 h24] at hq; rw [hq, cyclic_val_two_pow_three]; norm_num
  · have p := table1_row9_props ha
    have hn : n = 2 ^ a * 3 := (Nat.card_congr e.toEquiv).trans p.1
    have hc := two_pow_mul_three_eq_cases hn
    refine ⟨fun h ↦ absurd h hc.1, fun h ↦ absurd h hc.2.1, fun h ↦ absurd h hc.2.2.1,
      fun h ↦ absurd h hc.2.2.2.1, fun h24 ↦ ?_, fun h ↦ absurd h hc.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2⟩
    exfalso; have := hc.2.2.2.2.1 h24; omega
  · have p := table1_row10_props hb
    have hn : n = 3 ^ b := (Nat.card_congr e.toEquiv).trans p.1
    have hodd : Odd n := hn ▸ Odd.pow (by decide)
    have h2 : ¬ 2 ∣ n := fun h ↦ (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
    refine ⟨fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
      fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  · have p := table1_row11_props hb
    have hn : n = 3 ^ b := (Nat.card_congr e.toEquiv).trans p.1
    have hodd : Odd n := hn ▸ Odd.pow (by decide)
    have h2 : ¬ 2 ∣ n := fun h ↦ (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
    refine ⟨fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
      fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  · have p := table1_row12_props hm hodd
    have hn : n = 2 * m := (Nat.card_congr e.toEquiv).trans p.1
    obtain ⟨k, rfl⟩ := hodd
    refine ⟨fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
      fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩

/-- Table 1 and Table 2 are mutually disjoint (`Largesum.tex:111-112`, `138-212`). -/
theorem inTable1_inTable2_disjoint {G : Type*} [Group G] : ¬ (InTable1 G ∧ InTable2 G) := by
  rintro ⟨h1, h2⟩
  have inv := table1_card_psi_invariant h1
  rw [inTable2_iff] at h2
  rcases h2 with h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨e⟩ := h; have p := table2_row1_props
    have hq := (Group.normalizedElementOrderSum_congr e).trans p.2.2.1
    have h8 := inv.1 ((Nat.card_congr e.toEquiv).trans p.1)
    linarith
  · obtain ⟨e⟩ := h; have p := table2_row2_props
    have hq := (Group.normalizedElementOrderSum_congr e).trans p.2.2.1
    have h8 := inv.1 ((Nat.card_congr e.toEquiv).trans p.1)
    linarith
  · obtain ⟨e⟩ := h; have p := table2_row3_props
    have hq := (Group.normalizedElementOrderSum_congr e).trans p.2.2.1
    have h16 := inv.2.1 ((Nat.card_congr e.toEquiv).trans p.1)
    linarith
  · obtain ⟨e⟩ := h; have p := table2_row4_props
    have hq := (Group.normalizedElementOrderSum_congr e).trans p.2.2.1
    rcases inv.2.2.2.2.1 ((Nat.card_congr e.toEquiv).trans p.1) with h' | h' <;> linarith
  · obtain ⟨e⟩ := h; have p := table2_row5_props
    have hq := (Group.normalizedElementOrderSum_congr e).trans p.2.2.1
    have h16 := inv.2.1 ((Nat.card_congr e.toEquiv).trans p.1)
    linarith
  · obtain ⟨e⟩ := h; have p := table2_row6_props
    have hq := (Group.normalizedElementOrderSum_congr e).trans p.2.2.1
    have h20 := inv.2.2.2.1 ((Nat.card_congr e.toEquiv).trans p.1)
    linarith
  · obtain ⟨e⟩ := h; have p := table2_row7_props
    have hq := (Group.normalizedElementOrderSum_congr e).trans p.2.2.1
    have h8 := inv.1 ((Nat.card_congr e.toEquiv).trans p.1)
    linarith
  · obtain ⟨e⟩ := h; have p := table2_row8_props
    exact inv.2.2.2.2.2.2.2 ((Nat.card_congr e.toEquiv).trans p.1)
  · obtain ⟨e⟩ := h; have p := table2_row9_props
    have hq := (Group.normalizedElementOrderSum_congr e).trans p.2.2.1
    have h16 := inv.2.1 ((Nat.card_congr e.toEquiv).trans p.1)
    linarith
  · obtain ⟨e⟩ := h; have p := table2_row10_props
    exact inv.2.2.2.2.2.2.1 ((Nat.card_congr e.toEquiv).trans p.1)
  · obtain ⟨e⟩ := h; have p := table2_row11_props
    have hq := (Group.normalizedElementOrderSum_congr e).trans p.2.2.1
    have h40 := inv.2.2.2.2.2.1 ((Nat.card_congr e.toEquiv).trans p.1)
    linarith
  · obtain ⟨e⟩ := h; have p := table2_row12_props
    have hq := (Group.normalizedElementOrderSum_congr e).trans p.2.2.1
    have h32 := inv.2.2.1 ((Nat.card_congr e.toEquiv).trans p.1)
    linarith
  · obtain ⟨e⟩ := h; have p := table2_row13_props
    have hq := (Group.normalizedElementOrderSum_congr e).trans p.2.2.1
    rcases inv.2.2.2.2.1 ((Nat.card_congr e.toEquiv).trans p.1) with h' | h' <;> linarith

end ConverseAndDisjointness

end Papers.arxiv_2610_27846
