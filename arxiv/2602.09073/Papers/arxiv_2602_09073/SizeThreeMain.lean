module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Mandal, Neetu, "Exact and Asymptotic
   Counts of MSTD, MDTS, and Balanced Sets in Dicyclic Groups", arXiv:2602.09073 (v1),
   https://arxiv.org/abs/2602.09073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09073.Defs
public import Papers.arxiv_2602_09073.PreliminariesMod2n
public import Papers.arxiv_2602_09073.SizeTwo
public import Papers.arxiv_2602_09073.SizeThreeMixed
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Exact and Asymptotic Counts of Size-Three MSTD, MDTS, and Balanced Subsets in $\mathrm{Dic}_{4n}$

This module formalizes Lemma 1.4 (`\label{Lemma1.4}`, `Main.tex:496-532`), Theorem 1.6
(`\label{Theorem1.1}`, `Main.tex:227-247, 673-684`), Remark 1.7 (`Main.tex:248-255`),
Corollary 1.1 (`\label{Corollary1.2}`, `Main.tex:257-259, 686-688`), and Section 6
(`Main.tex:779-800`) of Mandal and Neetu (`arXiv:2602.09073v1`).

## Main declarations

* `Papers.arxiv_2602_09073.mem_sizeThreeTypeA_iff`,
  `Papers.arxiv_2602_09073.isMulDivBalanced_triple_rot_iff`,
  `Papers.arxiv_2602_09073.isDivDominant_triple_rot_iff`,
  `Papers.arxiv_2602_09073.not_isMulDominant_triple_rot`,
  `Papers.arxiv_2602_09073.familyMulDominantCount_sizeThreeTypeA`,
  `Papers.arxiv_2602_09073.familyMulDivBalancedCount_sizeThreeTypeA_of_not_dvd`,
  `Papers.arxiv_2602_09073.familyDivDominantCount_sizeThreeTypeA_of_not_dvd`,
  `Papers.arxiv_2602_09073.familyMulDivBalancedCount_sizeThreeTypeA_of_dvd`,
  `Papers.arxiv_2602_09073.familyDivDominantCount_sizeThreeTypeA_of_dvd`: Lemma 1.4
  (`\label{Lemma1.4}`), classifying pure-rotation $3$-element subsets $\{a^i, a^j, a^k\}$ via
  `mod2nArithTriples` and determining $\mathrm{S}_{\mathrm{Dic}_{4n}}(3, A)$,
  $\mathrm{D}_{\mathrm{Dic}_{4n}}(3, A)$, and $\mathrm{B}_{\mathrm{Dic}_{4n}}(3, A)$ for odd
  $n \ge 3$ according to whether $3 \mid n$.
* `Papers.arxiv_2602_09073.mulDominantCardCount_three_of_odd`,
  `Papers.arxiv_2602_09073.three_mul_divDominantCardCount_three_of_odd_of_dvd`,
  `Papers.arxiv_2602_09073.divDominantCardCount_three_of_odd_of_dvd`,
  `Papers.arxiv_2602_09073.three_mul_mulDivBalancedCardCount_three_of_odd_of_dvd`,
  `Papers.arxiv_2602_09073.mulDivBalancedCardCount_three_of_odd_of_dvd`,
  `Papers.arxiv_2602_09073.three_mul_divDominantCardCount_three_of_odd_of_not_dvd`,
  `Papers.arxiv_2602_09073.divDominantCardCount_three_of_odd_of_not_dvd`,
  `Papers.arxiv_2602_09073.three_mul_mulDivBalancedCardCount_three_of_odd_of_not_dvd`,
  `Papers.arxiv_2602_09073.mulDivBalancedCardCount_three_of_odd_of_not_dvd`: Theorem 1.6
  (`\label{Theorem1.1}`), giving exact total counts $\mathrm{S}_{\mathrm{Dic}_{4n}}(3)$,
  $\mathrm{D}_{\mathrm{Dic}_{4n}}(3)$, and $\mathrm{B}_{\mathrm{Dic}_{4n}}(3)$ for odd $n \ge 3$.
* `Papers.arxiv_2602_09073.tendsto_mulDominantCardCount_three_div_divDominant`,
  `Papers.arxiv_2602_09073.tendsto_mulDominantCardCount_three_div_balanced`,
  `Papers.arxiv_2602_09073.tendsto_divDominantCardCount_three_div_balanced`: Remark 1.7,
  proving $\mathrm{S}_{\mathrm{Dic}_{4n}}(3) \sim 6\,\mathrm{D}_{\mathrm{Dic}_{4n}}(3)$,
  $\mathrm{S}_{\mathrm{Dic}_{4n}}(3) \sim 6\,\mathrm{B}_{\mathrm{Dic}_{4n}}(3)$, and
  $\mathrm{D}_{\mathrm{Dic}_{4n}}(3) \sim \mathrm{B}_{\mathrm{Dic}_{4n}}(3)$ along odd $n$.
* `Papers.arxiv_2602_09073.divDominantCardCount_three_lt_mulDominantCardCount_three`,
  `Papers.arxiv_2602_09073.mulDominantCardCount_quaternionGroup_three_three`,
  `Papers.arxiv_2602_09073.divDominantCardCount_quaternionGroup_three_three`,
  `Papers.arxiv_2602_09073.mulDominantCardCount_three_lt_divDominantCardCount_three_at_three`,
  `Papers.arxiv_2602_09073.divDominantCardCount_three_lt_mulDominantCardCount_three_iff`,
  `Papers.arxiv_2602_09073.mulDominantCardCount_quaternionGroup_five_three`,
  `Papers.arxiv_2602_09073.divDominantCardCount_quaternionGroup_five_three`,
  `Papers.arxiv_2602_09073.mulDivBalancedCardCount_quaternionGroup_five_three`:
  Corollary 1.1 (`\label{Corollary1.2}`) and Tables 1–2 at $n \in \{3, 5\}$, $m = 3$, showing
  that for odd $n \ge 3$, $\mathrm{Dic}_{4n}$ has more MSTD than MDTS subsets of size $3$ iff
  $n \neq 3$ ($24 < 48$ at $n = 3$, and counts $400, 200, 540$ at $n = 5$).
* `Papers.arxiv_2602_09073.four_dvd_mulDominantCardCount_two_three`,
  `Papers.arxiv_2602_09073.four_mul_dvd_mulDominantCardCount_two_three`,
  `Papers.arxiv_2602_09073.even_counts_three_of_odd`,
  `Papers.arxiv_2602_09073.even_counts_two_three_of_odd`,
  `Papers.arxiv_2602_09073.DivisibilityByFourQuestion`,
  `Papers.arxiv_2602_09073.divisibilityByFourQuestion_iff`,
  `Papers.arxiv_2602_09073.DivisibilityByFourMulQuestion`,
  `Papers.arxiv_2602_09073.divisibilityByFourMulQuestion_iff`,
  `Papers.arxiv_2602_09073.ParityOfCountsQuestion`,
  `Papers.arxiv_2602_09073.parityOfCountsQuestion_iff`,
  `Papers.arxiv_2602_09073.AsymptoticDicyclicMSTDConjecture`,
  `Papers.arxiv_2602_09073.asymptoticDicyclicMSTDConjecture_iff`,
  `Papers.arxiv_2602_09073.ExponentialMSTDLowerBoundConjecture`,
  `Papers.arxiv_2602_09073.exponentialMSTDLowerBoundConjecture_iff`: Section 6 divisibility
  and parity observations for $m \in \{2, 3\}$, Questions 6.1–6.3, and Conjectures 6.1–6.2
  with `@[simp]` unfolding equivalences.

## Source correspondence

Corresponds to `Main.tex` (v1):
* Lemma 1.4 (`\label{Lemma1.4}`, `Main.tex:496-532`).
* Theorem 1.6 (`\label{Theorem1.1}`, `Main.tex:227-247, 673-684`).
* Remark 1.7 (`Main.tex:248-255`).
* Corollary 1.1 (`\label{Corollary1.2}`, `Main.tex:257-259, 686-688`) and Tables 1–2 at
  $n \in \{3, 5\}$, $m = 3$ (`Main.tex:146, 167`).
* Section 6 (`\label{section-6}`, `Main.tex:779-800`): Questions 6.1–6.3 and Conjectures 6.1–6.2
  with `@[simp]` `_iff` equivalences.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_09073

open scoped Finset Pointwise

/-! ### 1. Lemma 1.4: Pure-Rotation $3$-Element Subsets (`sizeThreeTypeA`) -/

private theorem two_mul_neZero (n : ℕ) [NeZero n] : NeZero (2 * n) :=
  ⟨Nat.ne_of_gt (Nat.mul_pos Nat.two_pos (NeZero.pos n))⟩

private theorem halfOrder_ne_zero {n : ℕ} [NeZero n] : (n : ZMod (2 * n)) ≠ 0 := by
  have : NeZero (2 * n) := two_mul_neZero n
  have hn_pos : 0 < n := NeZero.pos n
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
  omega

private theorem two_mul_halfOrder (n : ℕ) : 2 * (n : ZMod (2 * n)) = 0 := by
  have h2 : (2 : ZMod (2 * n)) = ((2 : ℕ) : ZMod (2 * n)) := rfl
  rw [h2, ← Nat.cast_mul, ZMod.natCast_self]

private theorem two_mul_eq_zero_iff {n : ℕ} [NeZero n] (x : ZMod (2 * n)) :
    2 * x = 0 ↔ x = 0 ∨ x = (n : ZMod (2 * n)) := by
  have : NeZero (2 * n) := two_mul_neZero n
  have hn_pos : 0 < n := NeZero.pos n
  constructor
  · intro h
    conv_lhs at h => rw [← ZMod.natCast_zmod_val x]
    have h2 : (2 : ZMod (2 * n)) = ((2 : ℕ) : ZMod (2 * n)) := rfl
    rw [h2, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
    rcases (Nat.mul_dvd_mul_iff_left Nat.two_pos).mp h with ⟨k, hk⟩
    have hxlt : x.val < 2 * n := ZMod.val_lt x
    have hk01 : k = 0 ∨ k = 1 := by
      by_contra hne
      have hle : 2 * n ≤ x.val :=
        hk ▸ (by ring : 2 * n = n * 2) ▸ Nat.mul_le_mul_left n (by omega)
      omega
    rcases hk01 with rfl | rfl
    · exact Or.inl (ZMod.val_injective (2 * n) (by simpa using hk))
    · exact Or.inr (ZMod.val_injective (2 * n)
        (by rw [hk, mul_one, ZMod.val_natCast_of_lt (by omega)]))
  · rintro (rfl | rfl)
    · ring
    · exact two_mul_halfOrder n

private theorem two_mul_ne_halfOrder {n : ℕ} [NeZero n] (hodd : Odd n) (x : ZMod (2 * n)) :
    2 * x ≠ (n : ZMod (2 * n)) := by
  have : NeZero (2 * n) := two_mul_neZero n
  have hn_pos : 0 < n := NeZero.pos n
  intro h
  conv_lhs at h => rw [← ZMod.natCast_zmod_val x]
  have h2 : (2 : ZMod (2 * n)) = ((2 : ℕ) : ZMod (2 * n)) := rfl
  rw [h2, ← Nat.cast_mul] at h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hval
  rcases hodd with ⟨m, rfl⟩
  have hmod := congrArg (· % 2) hval
  rw [Nat.mod_mul_right_mod] at hmod
  omega

private theorem card_insert_three {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : #({a, b, c} : Finset α) = 3 := by
  have h : a ∉ ({b, c} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hab, hac⟩
  rw [Finset.card_insert_of_notMem h, Finset.card_pair hbc]

private theorem card_insert_le_five {α : Type*} [DecidableEq α] (a b c d e : α) :
    #({a, b, c, d, e} : Finset α) ≤ 5 := by
  have h1 := Finset.card_insert_le a {b, c, d, e}
  have h2 := Finset.card_insert_le b {c, d, e}
  have h3 := Finset.card_insert_le c {d, e}
  have h4 := Finset.card_insert_le d {e}
  simp only [Finset.card_singleton] at h4
  omega

private theorem card_insert_le_six {α : Type*} [DecidableEq α] (a b c d e f : α) :
    #({a, b, c, d, e, f} : Finset α) ≤ 6 := by
  have h1 := Finset.card_insert_le a {b, c, d, e, f}
  have h2 := card_insert_le_five b c d e f
  omega

private theorem card_triple_rot_mul_self (n : ℕ) (i j k : ZMod (2 * n)) :
    #(({rot n i, rot n j, rot n k} : Finset (QuaternionGroup n)) *
        {rot n i, rot n j, rot n k}) =
      #({0, j - i, k - i, 2 * (j - i), (j - i) + (k - i), 2 * (k - i)} :
        Finset (ZMod (2 * n))) := by
  classical
  let U : Finset (ZMod (2 * n)) :=
    {0, j - i, k - i, 2 * (j - i), (j - i) + (k - i), 2 * (k - i)}
  have hmul : ({rot n i, rot n j, rot n k} : Finset (QuaternionGroup n)) *
      {rot n i, rot n j, rot n k} = U.image fun x ↦ rot n (2 * i + x) := by
    ext g
    dsimp only [U]
    simp only [Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact ⟨0, by simp, by rw [rot_mul_rot]; congr 1; ring⟩
      · exact ⟨j - i, by simp, by rw [rot_mul_rot]; congr 1; ring⟩
      · exact ⟨k - i, by simp, by rw [rot_mul_rot]; congr 1; ring⟩
      · exact ⟨j - i, by simp, by rw [rot_mul_rot]; congr 1; ring⟩
      · exact ⟨2 * (j - i), by simp, by rw [rot_mul_rot]; congr 1; ring⟩
      · exact ⟨(j - i) + (k - i), by simp, by rw [rot_mul_rot]; congr 1; ring⟩
      · exact ⟨k - i, by simp, by rw [rot_mul_rot]; congr 1; ring⟩
      · exact ⟨(j - i) + (k - i), by simp, by rw [rot_mul_rot]; congr 1; ring⟩
      · exact ⟨2 * (k - i), by simp, by rw [rot_mul_rot]; congr 1; ring⟩
    · rintro ⟨x, hx, rfl⟩
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨rot n i, by simp, rot n i, by simp, by rw [rot_mul_rot]; congr 1; ring⟩
      · exact ⟨rot n i, by simp, rot n j, by simp, by rw [rot_mul_rot]; congr 1; ring⟩
      · exact ⟨rot n i, by simp, rot n k, by simp, by rw [rot_mul_rot]; congr 1; ring⟩
      · exact ⟨rot n j, by simp, rot n j, by simp, by rw [rot_mul_rot]; congr 1; ring⟩
      · exact ⟨rot n j, by simp, rot n k, by simp, by rw [rot_mul_rot]; congr 1; ring⟩
      · exact ⟨rot n k, by simp, rot n k, by simp, by rw [rot_mul_rot]; congr 1; ring⟩
  rw [hmul]
  exact Finset.card_image_of_injective U ((rot_injective n).comp (add_right_injective (2 * i)))

private theorem card_triple_rot_div_self (n : ℕ) (i j k : ZMod (2 * n)) :
    #(({rot n i, rot n j, rot n k} : Finset (QuaternionGroup n)) /
        {rot n i, rot n j, rot n k}) =
      #({0, j - i, k - i, -(j - i), -(k - i), (j - i) - (k - i), (k - i) - (j - i)} :
        Finset (ZMod (2 * n))) := by
  classical
  let U : Finset (ZMod (2 * n)) :=
    {0, j - i, k - i, -(j - i), -(k - i), (j - i) - (k - i), (k - i) - (j - i)}
  have hdiv : ({rot n i, rot n j, rot n k} : Finset (QuaternionGroup n)) /
      {rot n i, rot n j, rot n k} = U.image (rot n) := by
    ext g
    dsimp only [U]
    simp only [Finset.mem_div, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact ⟨0, by simp, by rw [rot_div_rot]; congr 1; ring⟩
      · exact ⟨-(j - i), by simp, by rw [rot_div_rot]; congr 1; ring⟩
      · exact ⟨-(k - i), by simp, by rw [rot_div_rot]; congr 1; ring⟩
      · simp
      · exact ⟨0, by simp, by rw [rot_div_rot]; congr 1; ring⟩
      · exact ⟨(j - i) - (k - i), by simp, by rw [rot_div_rot]; congr 1; ring⟩
      · simp
      · exact ⟨(k - i) - (j - i), by simp, by rw [rot_div_rot]; congr 1; ring⟩
      · exact ⟨0, by simp, by rw [rot_div_rot]; congr 1; ring⟩
    · rintro ⟨x, hx, rfl⟩
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨rot n i, by simp, rot n i, by simp, by rw [rot_div_rot]; congr 1; ring⟩
      · simp
      · simp
      · exact ⟨rot n i, by simp, rot n j, by simp, by rw [rot_div_rot]; congr 1; ring⟩
      · exact ⟨rot n i, by simp, rot n k, by simp, by rw [rot_div_rot]; congr 1; ring⟩
      · exact ⟨rot n j, by simp, rot n k, by simp, by rw [rot_div_rot]; congr 1; ring⟩
      · exact ⟨rot n k, by simp, rot n j, by simp, by rw [rot_div_rot]; congr 1; ring⟩
  rw [hdiv, Finset.card_image_of_injective _ (rot_injective n)]

private theorem triple_shift_arith_bal (n : ℕ) (u v : ZMod (2 * n))
    (harith : u + v = 0 ∨ 2 * u = v ∨ 2 * v = u) :
    #({0, u, v, 2 * u, u + v, 2 * v} : Finset (ZMod (2 * n))) =
      #({0, u, v, -u, -v, u - v, v - u} : Finset (ZMod (2 * n))) := by
  classical
  rcases harith with huv | h2u | h2v
  · have hv : v = -u := by linear_combination huv
    have heq : ({0, u, v, 2 * u, u + v, 2 * v} : Finset (ZMod (2 * n))) =
        {0, u, v, -u, -v, u - v, v - u} := by
      ext x
      rw [hv]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have h1 : u + -u = 0 := by ring
      have h2 : 2 * -u = -u - u := by ring
      have h3 : - -u = u := neg_neg u
      have h4 : u - -u = 2 * u := by ring
      rw [h1, h2, h3, h4]
      constructor
      · rintro (hx | hx | hx | hx | hx | hx) <;> simp [hx]
      · rintro (hx | hx | hx | hx | hx | hx | hx) <;> simp [hx]
    rw [heq]
  · rw [← h2u]
    have himg : ({0, u, 2 * u, 2 * u, u + 2 * u, 2 * (2 * u)} : Finset (ZMod (2 * n))) =
        ({0, u, 2 * u, -u, -(2 * u), u - 2 * u, 2 * u - u} : Finset (ZMod (2 * n))).image
          (· + 2 * u) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro (hx | hx | hx | hx | hx | hx) <;> rw [hx]
        · exact ⟨-(2 * u), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by ring⟩
        · exact ⟨-u, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by ring⟩
        · exact ⟨0, Or.inl rfl, by ring⟩
        · exact ⟨0, Or.inl rfl, by ring⟩
        · exact ⟨u, Or.inr (Or.inl rfl), by ring⟩
        · exact ⟨2 * u, Or.inr (Or.inr (Or.inl rfl)), by ring⟩
      · rintro ⟨y, hy, rfl⟩
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl (by ring)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ring)))))
        · exact Or.inr (Or.inl (by ring))
        · exact Or.inl (by ring)
        · exact Or.inr (Or.inl (by ring))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring)))))
    rw [himg, Finset.card_image_of_injective _ (add_left_injective (2 * u))]
  · rw [← h2v]
    have himg : ({0, 2 * v, v, 2 * (2 * v), 2 * v + v, 2 * v} : Finset (ZMod (2 * n))) =
        ({0, 2 * v, v, -(2 * v), -v, 2 * v - v, v - 2 * v} : Finset (ZMod (2 * n))).image
          (· + 2 * v) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro (hx | hx | hx | hx | hx | hx) <;> rw [hx]
        · exact ⟨-(2 * v), Or.inr (Or.inr (Or.inr (Or.inl rfl))), by ring⟩
        · exact ⟨0, Or.inl rfl, by ring⟩
        · exact ⟨-v, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by ring⟩
        · exact ⟨2 * v, Or.inr (Or.inl rfl), by ring⟩
        · exact ⟨v, Or.inr (Or.inr (Or.inl rfl)), by ring⟩
        · exact ⟨0, Or.inl rfl, by ring⟩
      · rintro ⟨y, hy, rfl⟩
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl (by ring))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring)))))
        · exact Or.inl (by ring)
        · exact Or.inr (Or.inr (Or.inl (by ring)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring)))))
        · exact Or.inr (Or.inr (Or.inl (by ring)))
    rw [himg, Finset.card_image_of_injective _ (add_left_injective (2 * v))]

private theorem triple_shift_not_arith_lt {n : ℕ} [NeZero n] (hodd : Odd n)
    {u v : ZMod (2 * n)} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v)
    (hnot : ¬ (u + v = 0 ∨ 2 * u = v ∨ 2 * v = u)) :
    #({0, u, v, 2 * u, u + v, 2 * v} : Finset (ZMod (2 * n))) <
      #({0, u, v, -u, -v, u - v, v - u} : Finset (ZMod (2 * n))) := by
  classical
  push Not at hnot
  rcases hnot with ⟨hsum0, h2uv, h2vu⟩
  set N : ZMod (2 * n) := (n : ZMod (2 * n))
  have hN0 : N ≠ 0 := halfOrder_ne_zero
  have h2N : 2 * N = 0 := two_mul_halfOrder n
  have h2_eq_0 : ∀ x : ZMod (2 * n), 2 * x = 0 ↔ x = 0 ∨ x = N := two_mul_eq_zero_iff
  have h2_ne_N : ∀ x : ZMod (2 * n), 2 * x ≠ N := two_mul_ne_halfOrder hodd
  clear_value N
  rcases eq_or_ne N u with rfl | huN
  · have hvN : v ≠ N := huv.symm
    have h2v0 : 2 * v ≠ 0 := fun h ↦ by
      rcases (h2_eq_0 v).mp h with rfl | rfl
      · exact hv0 rfl
      · exact hvN rfl
    have hmul5 : #({0, N, v, 2 * N, N + v, 2 * v} : Finset (ZMod (2 * n))) ≤ 5 := by
      have heq : ({0, N, v, 2 * N, N + v, 2 * v} : Finset (ZMod (2 * n))) =
          {0, N, v, N + v, 2 * v} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton, h2N]
        constructor
        · rintro (hx | hx | hx | hx | hx | hx) <;> simp [hx]
        · rintro (hx | hx | hx | hx | hx) <;> simp [hx]
      rw [heq]
      exact card_insert_le_five _ _ _ _ _
    have hdiv6 : #({0, N, v, -N, -v, N - v, v - N} : Finset (ZMod (2 * n))) = 6 := by
      have heq : ({0, N, v, -N, -v, N - v, v - N} : Finset (ZMod (2 * n))) =
          {0, N, v, N + v, -v, N - v} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have h1 : -N = N := by linear_combination -h2N
        have h2 : v - N = N + v := by linear_combination -h2N
        rw [h1, h2]
        constructor
        · rintro (hx | hx | hx | hx | hx | hx | hx) <;> simp [hx]
        · rintro (hx | hx | hx | hx | hx | hx) <;> simp [hx]
      rw [heq]
      have hm1 : (0 : ZMod (2 * n)) ∉ ({N, v, N + v, -v, N - v} : Finset (ZMod (2 * n))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hN0.symm, hv0.symm, fun h ↦ hvN (by linear_combination -h - h2N),
          fun h ↦ hv0 (by linear_combination h), fun h ↦ hvN (by linear_combination h)⟩
      have hm2 : N ∉ ({v, N + v, -v, N - v} : Finset (ZMod (2 * n))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hvN.symm, fun h ↦ hv0 (by linear_combination -h),
          fun h ↦ hvN (by linear_combination h - h2N), fun h ↦ hv0 (by linear_combination h)⟩
      have hm3 : v ∉ ({N + v, -v, N - v} : Finset (ZMod (2 * n))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hN0 (by linear_combination -h),
          fun h ↦ h2v0 (by linear_combination h),
          fun h ↦ h2_ne_N v (by linear_combination h)⟩
      have hm4 : N + v ∉ ({-v, N - v} : Finset (ZMod (2 * n))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ h2_ne_N v (by linear_combination h - h2N),
          fun h ↦ h2v0 (by linear_combination h)⟩
      have hm5 : (-v : ZMod (2 * n)) ≠ N - v := fun h ↦ hN0 (by linear_combination -h)
      rw [Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2,
        Finset.card_insert_of_notMem hm3, Finset.card_insert_of_notMem hm4,
        Finset.card_pair hm5]
    omega
  · rcases eq_or_ne N v with rfl | hvN
    · have h2u0 : 2 * u ≠ 0 := fun h ↦ by
        rcases (h2_eq_0 u).mp h with rfl | rfl
        · exact hu0 rfl
        · exact huN rfl
      have hmul5 : #({0, u, N, 2 * u, u + N, 2 * N} : Finset (ZMod (2 * n))) ≤ 5 := by
        have heq : ({0, u, N, 2 * u, u + N, 2 * N} : Finset (ZMod (2 * n))) =
            {0, u, N, 2 * u, u + N} := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton, h2N]
          constructor
          · rintro (hx | hx | hx | hx | hx | hx) <;> simp [hx]
          · rintro (hx | hx | hx | hx | hx) <;> simp [hx]
        rw [heq]
        exact card_insert_le_five _ _ _ _ _
      have hdiv6 : #({0, u, N, -u, -N, u - N, N - u} : Finset (ZMod (2 * n))) = 6 := by
        have heq : ({0, u, N, -u, -N, u - N, N - u} : Finset (ZMod (2 * n))) =
            {0, u, N, u + N, -u, N - u} := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have h1 : -N = N := by linear_combination -h2N
          have h2 : u - N = u + N := by linear_combination -h2N
          rw [h1, h2]
          constructor
          · rintro (hx | hx | hx | hx | hx | hx | hx) <;> simp [hx]
          · rintro (hx | hx | hx | hx | hx | hx) <;> simp [hx]
        rw [heq]
        have hm1 : (0 : ZMod (2 * n)) ∉ ({u, N, u + N, -u, N - u} : Finset (ZMod (2 * n))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hu0.symm, hN0.symm, fun h ↦ huN (by linear_combination h + h2N),
            fun h ↦ hu0 (by linear_combination h), fun h ↦ huN (by linear_combination -h)⟩
        have hm2 : u ∉ ({N, u + N, -u, N - u} : Finset (ZMod (2 * n))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨huN.symm, fun h ↦ hN0 (by linear_combination -h),
            fun h ↦ h2u0 (by linear_combination h),
            fun h ↦ h2_ne_N u (by linear_combination h)⟩
        have hm3 : N ∉ ({u + N, -u, N - u} : Finset (ZMod (2 * n))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ hu0 (by linear_combination -h),
            fun h ↦ huN (by linear_combination -h + h2N),
            fun h ↦ hu0 (by linear_combination h)⟩
        have hm4 : u + N ∉ ({-u, N - u} : Finset (ZMod (2 * n))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ h2_ne_N u (by linear_combination h - h2N),
            fun h ↦ h2u0 (by linear_combination h)⟩
        have hm5 : (-u : ZMod (2 * n)) ≠ N - u := fun h ↦ hN0 (by linear_combination -h)
        rw [Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2,
          Finset.card_insert_of_notMem hm3, Finset.card_insert_of_notMem hm4,
          Finset.card_pair hm5]
      omega
    · rcases eq_or_ne (u + N) v with rfl | hv_uN
      · have h2u0 : 2 * u ≠ 0 := fun h ↦ by
          rcases (h2_eq_0 u).mp h with rfl | rfl
          · exact hu0 rfl
          · exact huN rfl
        have hmul5 :
            #({0, u, u + N, 2 * u, u + (u + N), 2 * (u + N)} : Finset (ZMod (2 * n))) ≤ 5 := by
          have heq :
              ({0, u, u + N, 2 * u, u + (u + N), 2 * (u + N)} : Finset (ZMod (2 * n))) =
                {0, u, u + N, 2 * u, u + (u + N)} := by
            ext x
            simp only [Finset.mem_insert, Finset.mem_singleton]
            have h2 : 2 * (u + N) = 2 * u := by linear_combination h2N
            rw [h2]
            constructor
            · rintro (hx | hx | hx | hx | hx | hx) <;> simp [hx]
            · rintro (hx | hx | hx | hx | hx) <;> simp [hx]
          rw [heq]
          exact card_insert_le_five _ _ _ _ _
        have hdiv6 :
            #({0, u, u + N, -u, -(u + N), u - (u + N), (u + N) - u} :
              Finset (ZMod (2 * n))) = 6 := by
          have heq :
              ({0, u, u + N, -u, -(u + N), u - (u + N), (u + N) - u} :
                Finset (ZMod (2 * n))) = {0, N, u, u + N, -u, -(u + N)} := by
            ext x
            simp only [Finset.mem_insert, Finset.mem_singleton]
            have h1 : u - (u + N) = N := by linear_combination -h2N
            have h2 : (u + N) - u = N := by ring
            rw [h1, h2]
            constructor
            · rintro (hx | hx | hx | hx | hx | hx | hx) <;> simp [hx]
            · rintro (hx | hx | hx | hx | hx | hx) <;> simp [hx]
          rw [heq]
          have hm1 : (0 : ZMod (2 * n)) ∉
              ({N, u, u + N, -u, -(u + N)} : Finset (ZMod (2 * n))) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hN0.symm, hu0.symm, hv0.symm,
              fun h ↦ hu0 (by linear_combination h), fun h ↦ hv0 (by linear_combination h)⟩
          have hm2 : N ∉ ({u, u + N, -u, -(u + N)} : Finset (ZMod (2 * n))) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨huN, fun h ↦ hu0 (by linear_combination -h),
              fun h ↦ huN.symm (by linear_combination h - h2N),
              fun h ↦ hvN.symm (by linear_combination h - h2N)⟩
          have hm3 : u ∉ ({u + N, -u, -(u + N)} : Finset (ZMod (2 * n))) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ hN0 (by linear_combination -h),
              fun h ↦ h2u0 (by linear_combination h),
              fun h ↦ h2_ne_N u (by linear_combination h - h2N)⟩
          have hm4 : u + N ∉ ({-u, -(u + N)} : Finset (ZMod (2 * n))) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ h2_ne_N u (by linear_combination h - h2N),
              fun h ↦ h2u0 (by linear_combination h - h2N)⟩
          have hm5 : (-u : ZMod (2 * n)) ≠ -(u + N) :=
            fun h ↦ hN0 (by linear_combination h)
          rw [Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2,
            Finset.card_insert_of_notMem hm3, Finset.card_insert_of_notMem hm4,
            Finset.card_pair hm5]
        omega
      · have hmul6 : #({0, u, v, 2 * u, u + v, 2 * v} : Finset (ZMod (2 * n))) ≤ 6 :=
          card_insert_le_six _ _ _ _ _ _
        have h2u0 : 2 * u ≠ 0 := fun h ↦ by
          rcases (h2_eq_0 u).mp h with rfl | rfl
          · exact hu0 rfl
          · exact huN rfl
        have h2v0 : 2 * v ≠ 0 := fun h ↦ by
          rcases (h2_eq_0 v).mp h with rfl | rfl
          · exact hv0 rfl
          · exact hvN rfl
        have huv_opp : u - v ≠ v - u := fun h ↦ by
          rcases (h2_eq_0 (u - v)).mp (by linear_combination h) with h0 | hN
          · exact huv (by linear_combination h0)
          · exact hv_uN (by linear_combination hN + h2N)
        have hm1 : (0 : ZMod (2 * n)) ∉
            ({u, v, -u, -v, u - v, v - u} : Finset (ZMod (2 * n))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hu0.symm, hv0.symm, fun h ↦ hu0 (by linear_combination h),
            fun h ↦ hv0 (by linear_combination h),
            fun h ↦ huv (by linear_combination -h), fun h ↦ huv (by linear_combination h)⟩
        have hm2 : u ∉ ({v, -u, -v, u - v, v - u} : Finset (ZMod (2 * n))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨huv, fun h ↦ h2u0 (by linear_combination h),
            fun h ↦ hsum0 (by linear_combination h),
            fun h ↦ hv0 (by linear_combination h), fun h ↦ h2uv (by linear_combination h)⟩
        have hm3 : v ∉ ({-u, -v, u - v, v - u} : Finset (ZMod (2 * n))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ hsum0 (by linear_combination h), fun h ↦ h2v0 (by linear_combination h),
            fun h ↦ h2vu (by linear_combination h), fun h ↦ hu0 (by linear_combination h)⟩
        have hm4 : (-u : ZMod (2 * n)) ∉ ({-v, u - v, v - u} : Finset (ZMod (2 * n))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ huv (by linear_combination -h), fun h ↦ h2uv (by linear_combination -h),
            fun h ↦ hv0 (by linear_combination -h)⟩
        have hm5 : (-v : ZMod (2 * n)) ∉ ({u - v, v - u} : Finset (ZMod (2 * n))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ hu0 (by linear_combination -h), fun h ↦ h2vu (by linear_combination -h)⟩
        have hdiv7 : #({0, u, v, -u, -v, u - v, v - u} : Finset (ZMod (2 * n))) = 7 := by
          rw [Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2,
            Finset.card_insert_of_notMem hm3, Finset.card_insert_of_notMem hm4,
            Finset.card_insert_of_notMem hm5, Finset.card_pair huv_opp]
        omega

private theorem triple_arith_iff_shift {n i j k : ℕ} :
    ((2 * (i : ZMod (2 * n)) = (j : ZMod (2 * n)) + (k : ZMod (2 * n))) ∨
     (2 * (j : ZMod (2 * n)) = (i : ZMod (2 * n)) + (k : ZMod (2 * n))) ∨
     (2 * (k : ZMod (2 * n)) = (i : ZMod (2 * n)) + (j : ZMod (2 * n)))) ↔
      (((j : ZMod (2 * n)) - (i : ZMod (2 * n))) +
        ((k : ZMod (2 * n)) - (i : ZMod (2 * n))) = 0 ∨
       2 * ((j : ZMod (2 * n)) - (i : ZMod (2 * n))) = (k : ZMod (2 * n)) - (i : ZMod (2 * n)) ∨
       2 * ((k : ZMod (2 * n)) - (i : ZMod (2 * n))) =
         (j : ZMod (2 * n)) - (i : ZMod (2 * n))) := by
  constructor
  · rintro (h | h | h)
    · exact Or.inl (by linear_combination -h)
    · exact Or.inr (Or.inl (by linear_combination h))
    · exact Or.inr (Or.inr (by linear_combination h))
  · rintro (h | h | h)
    · exact Or.inl (by linear_combination -h)
    · exact Or.inr (Or.inl (by linear_combination h))
    · exact Or.inr (Or.inr (by linear_combination h))

private theorem natCast_ne_natCast_of_lt {n a b : ℕ} (hab : a ≠ b) (ha : a < 2 * n)
    (hb : b < 2 * n) :
    (a : ZMod (2 * n)) ≠ (b : ZMod (2 * n)) := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  exact hab hv

/-- Lemma 1.4 (`\label{Lemma1.4}`, `Main.tex:519`): for odd $n$, an ordered rotation triple
$\{a^i, a^j, a^k\}$ with $0 \le i < j < k \le 2n - 1$ is balanced if and only if
$(i, j, k) \in \mathcal{T}_n$ (`mod2nArithTriples n`). -/
theorem isMulDivBalanced_triple_rot_iff {n i j k : ℕ} [NeZero n] (hodd : Odd n)
    (ht : (i, j, k) ∈ mod2nOrderedTriples n) :
    ({rot n (i : ZMod (2 * n)), rot n (j : ZMod (2 * n)), rot n (k : ZMod (2 * n))} :
      Finset (QuaternionGroup n)).IsMulDivBalanced ↔ (i, j, k) ∈ mod2nArithTriples n := by
  obtain ⟨hij, hjk, hk⟩ := mem_mod2nOrderedTriples_iff.mp ht
  have hij' : (i : ZMod (2 * n)) ≠ (j : ZMod (2 * n)) :=
    natCast_ne_natCast_of_lt (by omega) (by omega) (by omega)
  have hik' : (i : ZMod (2 * n)) ≠ (k : ZMod (2 * n)) :=
    natCast_ne_natCast_of_lt (by omega) (by omega) (by omega)
  have hjk' : (j : ZMod (2 * n)) ≠ (k : ZMod (2 * n)) :=
    natCast_ne_natCast_of_lt (by omega) (by omega) (by omega)
  have hu0 : (j : ZMod (2 * n)) - (i : ZMod (2 * n)) ≠ 0 := sub_ne_zero.mpr hij'.symm
  have hv0 : (k : ZMod (2 * n)) - (i : ZMod (2 * n)) ≠ 0 := sub_ne_zero.mpr hik'.symm
  have huv : (j : ZMod (2 * n)) - (i : ZMod (2 * n)) ≠
      (k : ZMod (2 * n)) - (i : ZMod (2 * n)) :=
    fun h ↦ hjk' (sub_left_inj.mp h)
  rw [Finset.isMulDivBalanced_iff, card_triple_rot_mul_self, card_triple_rot_div_self,
    mem_mod2nArithTriples_iff, triple_arith_iff_shift]
  simp only [mem_mod2nOrderedTriples_iff.mp ht, true_and]
  constructor
  · intro hcard
    by_contra hnot
    exact Nat.ne_of_lt (triple_shift_not_arith_lt hodd hu0 hv0 huv hnot) hcard
  · exact triple_shift_arith_bal n _ _

/-- Lemma 1.4 (`\label{Lemma1.4}`, `Main.tex:524`): for odd $n$, an ordered rotation triple
$\{a^i, a^j, a^k\}$ with $0 \le i < j < k \le 2n - 1$ is MDTS if and only if
$(i, j, k) \notin \mathcal{T}_n$ (`mod2nArithTriples n`). -/
theorem isDivDominant_triple_rot_iff {n i j k : ℕ} [NeZero n] (hodd : Odd n)
    (ht : (i, j, k) ∈ mod2nOrderedTriples n) :
    ({rot n (i : ZMod (2 * n)), rot n (j : ZMod (2 * n)), rot n (k : ZMod (2 * n))} :
      Finset (QuaternionGroup n)).IsDivDominant ↔ (i, j, k) ∉ mod2nArithTriples n := by
  obtain ⟨hij, hjk, hk⟩ := mem_mod2nOrderedTriples_iff.mp ht
  have hij' : (i : ZMod (2 * n)) ≠ (j : ZMod (2 * n)) :=
    natCast_ne_natCast_of_lt (by omega) (by omega) (by omega)
  have hik' : (i : ZMod (2 * n)) ≠ (k : ZMod (2 * n)) :=
    natCast_ne_natCast_of_lt (by omega) (by omega) (by omega)
  have hjk' : (j : ZMod (2 * n)) ≠ (k : ZMod (2 * n)) :=
    natCast_ne_natCast_of_lt (by omega) (by omega) (by omega)
  have hu0 : (j : ZMod (2 * n)) - (i : ZMod (2 * n)) ≠ 0 := sub_ne_zero.mpr hij'.symm
  have hv0 : (k : ZMod (2 * n)) - (i : ZMod (2 * n)) ≠ 0 := sub_ne_zero.mpr hik'.symm
  have huv : (j : ZMod (2 * n)) - (i : ZMod (2 * n)) ≠
      (k : ZMod (2 * n)) - (i : ZMod (2 * n)) :=
    fun h ↦ hjk' (sub_left_inj.mp h)
  rw [Finset.isDivDominant_iff, card_triple_rot_mul_self, card_triple_rot_div_self,
    mem_mod2nArithTriples_iff, triple_arith_iff_shift]
  simp only [mem_mod2nOrderedTriples_iff.mp ht, true_and]
  constructor
  · intro hlt harith
    rw [triple_shift_arith_bal n _ _ harith] at hlt
    exact Nat.lt_irrefl _ hlt
  · exact triple_shift_not_arith_lt hodd hu0 hv0 huv

/-- Lemma 1.4 (`\label{Lemma1.4}`, `Main.tex:525`): for odd $n$, no pure-rotation triple
$\{a^i, a^j, a^k\}$ is MSTD. -/
theorem not_isMulDominant_triple_rot {n i j k : ℕ} [NeZero n] (hodd : Odd n)
    (ht : (i, j, k) ∈ mod2nOrderedTriples n) :
    ¬ ({rot n (i : ZMod (2 * n)), rot n (j : ZMod (2 * n)), rot n (k : ZMod (2 * n))} :
      Finset (QuaternionGroup n)).IsMulDominant := by
  intro hm
  by_cases harith : (i, j, k) ∈ mod2nArithTriples n
  · exact hm.not_isMulDivBalanced ((isMulDivBalanced_triple_rot_iff hodd ht).mpr harith)
  · exact hm.not_isDivDominant ((isDivDominant_triple_rot_iff hodd ht).mpr harith)

private def mkTypeA (n : ℕ) (t : ℕ × ℕ × ℕ) : Finset (QuaternionGroup n) :=
  {rot n (t.1 : ZMod (2 * n)), rot n (t.2.1 : ZMod (2 * n)), rot n (t.2.2 : ZMod (2 * n))}

private theorem card_mkTypeA_eq_three {n : ℕ} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ mod2nOrderedTriples n) : #(mkTypeA n t) = 3 := by
  rcases t with ⟨i, j, k⟩
  obtain ⟨hij, hjk, hk⟩ := mem_mod2nOrderedTriples_iff.mp ht
  have hij' : rot n (i : ZMod (2 * n)) ≠ rot n (j : ZMod (2 * n)) := by
    rw [ne_eq, rot_inj]; exact natCast_ne_natCast_of_lt (by omega) (by omega) (by omega)
  have hik' : rot n (i : ZMod (2 * n)) ≠ rot n (k : ZMod (2 * n)) := by
    rw [ne_eq, rot_inj]; exact natCast_ne_natCast_of_lt (by omega) (by omega) (by omega)
  have hjk' : rot n (j : ZMod (2 * n)) ≠ rot n (k : ZMod (2 * n)) := by
    rw [ne_eq, rot_inj]; exact natCast_ne_natCast_of_lt (by omega) (by omega) (by omega)
  exact card_insert_three hij' hik' hjk'

private theorem injOn_mkTypeA (n : ℕ) :
    Set.InjOn (mkTypeA n) ↑(mod2nOrderedTriples n) := by
  rintro ⟨i1, j1, k1⟩ ht1 ⟨i2, j2, k2⟩ ht2 heq
  rw [Finset.mem_coe, mem_mod2nOrderedTriples_iff] at ht1 ht2
  have hmem1 : ∀ x, x ∈ ({i1, j1, k1} : Finset ℕ) → x ∈ ({i2, j2, k2} : Finset ℕ) := by
    intro x hx
    have hrot : rot n (x : ZMod (2 * n)) ∈ mkTypeA n (i2, j2, k2) := by
      rw [← heq]
      simp only [mkTypeA, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp
    simp only [mkTypeA, Finset.mem_insert, Finset.mem_singleton, rot_inj] at hx hrot ⊢
    have hxlt : x < 2 * n := by rcases hx with rfl | rfl | rfl <;> omega
    rcases hrot with h | h | h <;> have hv := congrArg ZMod.val h <;>
      rw [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt (by omega)] at hv
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr hv)
  have h1a := hmem1 i1 (by simp)
  have h1b := hmem1 j1 (by simp)
  have h1c := hmem1 k1 (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1a h1b h1c
  have hi : i1 = i2 := by omega
  have hj : j1 = j2 := by omega
  have hk : k1 = k2 := by omega
  subst hi; subst hj; subst hk; rfl

private theorem image_mkTypeA_eq (n : ℕ) [NeZero n] :
    (mod2nOrderedTriples n).image (mkTypeA n) = sizeThreeTypeA n := by
  have : NeZero (2 * n) := two_mul_neZero n
  ext S
  rw [sizeThreeTypeA_def]
  simp only [Finset.mem_image, Finset.mem_powersetCard]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, card_mkTypeA_eq_three ht⟩
    intro g hg
    simp only [mkTypeA, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;> exact mem_rotCoset_iff.mpr ⟨_, rfl⟩
  · rintro ⟨hsub, hcard⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
    obtain ⟨a, rfl⟩ := mem_rotCoset_iff.mp (hsub (Finset.mem_insert_self x {y, z}))
    obtain ⟨b, rfl⟩ := mem_rotCoset_iff.mp
      (hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self y {z})))
    obtain ⟨c, rfl⟩ := mem_rotCoset_iff.mp
      (hsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))))
    have hab : a.val ≠ b.val := fun h ↦ hxy (congrArg (rot n) (ZMod.val_injective (2 * n) h))
    have hac : a.val ≠ c.val := fun h ↦ hxz (congrArg (rot n) (ZMod.val_injective (2 * n) h))
    have hbc : b.val ≠ c.val := fun h ↦ hyz (congrArg (rot n) (ZMod.val_injective (2 * n) h))
    have ha_lt := ZMod.val_lt a
    have hb_lt := ZMod.val_lt b
    have hc_lt := ZMod.val_lt c
    have hex : ∃ i j k, (i, j, k) ∈ mod2nOrderedTriples n ∧
        mkTypeA n (i, j, k) = {rot n a, rot n b, rot n c} := by
      rcases lt_or_gt_of_ne hab with h1 | h1 <;>
        rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
        rcases lt_or_gt_of_ne hac with h3 | h3
      · refine ⟨a.val, b.val, c.val, mem_mod2nOrderedTriples_iff.mpr ⟨h1, h2, hc_lt⟩, ?_⟩
        simp [mkTypeA]
      · omega
      · refine ⟨a.val, c.val, b.val, mem_mod2nOrderedTriples_iff.mpr ⟨h3, h2, hb_lt⟩, ?_⟩
        ext g; simp only [mkTypeA, ZMod.natCast_zmod_val, Finset.mem_insert, Finset.mem_singleton]
        tauto
      · refine ⟨c.val, a.val, b.val, mem_mod2nOrderedTriples_iff.mpr ⟨h3, h1, hb_lt⟩, ?_⟩
        ext g; simp only [mkTypeA, ZMod.natCast_zmod_val, Finset.mem_insert, Finset.mem_singleton]
        tauto
      · refine ⟨b.val, a.val, c.val, mem_mod2nOrderedTriples_iff.mpr ⟨h1, h3, hc_lt⟩, ?_⟩
        ext g; simp only [mkTypeA, ZMod.natCast_zmod_val, Finset.mem_insert, Finset.mem_singleton]
        tauto
      · refine ⟨b.val, c.val, a.val, mem_mod2nOrderedTriples_iff.mpr ⟨h2, h3, ha_lt⟩, ?_⟩
        ext g; simp only [mkTypeA, ZMod.natCast_zmod_val, Finset.mem_insert, Finset.mem_singleton]
        tauto
      · omega
      · refine ⟨c.val, b.val, a.val, mem_mod2nOrderedTriples_iff.mpr ⟨h2, h1, ha_lt⟩, ?_⟩
        ext g; simp only [mkTypeA, ZMod.natCast_zmod_val, Finset.mem_insert, Finset.mem_singleton]
        tauto
    obtain ⟨i, j, k, ht, heq⟩ := hex
    exact ⟨(i, j, k), ht, heq⟩

/-- Bijective characterization of `sizeThreeTypeA n` via `mod2nOrderedTriples n`
(`Main.tex:498`). -/
theorem mem_sizeThreeTypeA_iff (n : ℕ) [NeZero n] (S : Finset (QuaternionGroup n)) :
    S ∈ sizeThreeTypeA n ↔
      ∃ i j k, (i, j, k) ∈ mod2nOrderedTriples n ∧
        S = {rot n (i : ZMod (2 * n)), rot n (j : ZMod (2 * n)), rot n (k : ZMod (2 * n))} := by
  rw [← image_mkTypeA_eq]
  simp only [Finset.mem_image, mkTypeA]
  constructor
  · rintro ⟨⟨i, j, k⟩, ht, rfl⟩
    exact ⟨i, j, k, ht, rfl⟩
  · rintro ⟨i, j, k, ht, rfl⟩
    exact ⟨(i, j, k), ht, rfl⟩

private theorem three_mul_card_sizeThreeTypeA {n : ℕ} [NeZero n] :
    3 * #(sizeThreeTypeA n) = 2 * n * (n - 1) * (2 * n - 1) := by
  have hn0 : n ≠ 0 := NeZero.ne n
  have hcard : #(sizeThreeTypeA n) = (2 * n).choose 3 := by
    rw [sizeThreeTypeA_def, Finset.card_powersetCard, card_rotCoset]
  rw [hcard, Nat.choose_eq_descFactorial_div_factorial,
    Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Nat.sub_zero]
  rw [show 2 * n - 2 = 2 * (n - 1) by omega, show 2 * n - 1 = 2 * (n - 1) + 1 by omega]
  have hmul : 2 * (n - 1) * ((2 * (n - 1) + 1) * (2 * n * 1)) =
      (2 * n * (n - 1) * (2 * (n - 1) + 1)) * 2 := by ring
  rw [hmul, show Nat.factorial 3 = 3 * 2 by decide, Nat.mul_div_mul_right _ _ (by norm_num)]
  have hdvd3 : 3 ∣ 2 * n * (n - 1) * (2 * (n - 1) + 1) := by
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right ⟨n / 3, by omega⟩ _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨(n - 1) / 3, by omega⟩ _) _
    · exact dvd_mul_of_dvd_right ⟨(2 * (n - 1) + 1) / 3, by omega⟩ _
  rw [Nat.mul_div_cancel' hdvd3]

/-- Lemma 1.4 (`\label{Lemma1.4}`, `Main.tex:501, 503`): for odd $n \ge 3$, no subset of type $A$
is MSTD, i.e. $\mathrm{S}_{\mathrm{Dic}_{4n}}(3, A) = 0$. -/
theorem familyMulDominantCount_sizeThreeTypeA (n : ℕ) [NeZero n] (hodd : Odd n) :
    familyMulDominantCount n 3 (sizeThreeTypeA n) = 0 := by
  classical
  rw [familyMulDominantCount_def, ← image_mkTypeA_eq,
    Finset.filter_image,
    Finset.card_image_of_injOn
      ((injOn_mkTypeA n).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))),
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨i, j, k⟩ ht ⟨_, hm⟩
  exact not_isMulDominant_triple_rot hodd ht hm

/-- Lemma 1.4 (1) (`\label{Lemma1.4}`, `Main.tex:501`): for odd $n \ge 3$ with $3 \nmid n$,
$\mathrm{B}_{\mathrm{Dic}_{4n}}(3, A) = 2n(n - 1)$. -/
theorem familyMulDivBalancedCount_sizeThreeTypeA_of_not_dvd (n : ℕ) [NeZero n] (hodd : Odd n)
    (hn : 3 ≤ n) (h3 : ¬ 3 ∣ n) :
    familyMulDivBalancedCount n 3 (sizeThreeTypeA n) = 2 * n * (n - 1) := by
  classical
  rw [familyMulDivBalancedCount_def, ← image_mkTypeA_eq,
    Finset.filter_image,
    Finset.card_image_of_injOn
      ((injOn_mkTypeA n).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  have hfilt : (mod2nOrderedTriples n).filter
      (fun t ↦ #(mkTypeA n t) = 3 ∧ (mkTypeA n t).IsMulDivBalanced) =
      mod2nArithTriples n := by
    ext ⟨i, j, k⟩
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ht, _, hbal⟩
      exact (isMulDivBalanced_triple_rot_iff hodd ht).mp hbal
    · intro harith
      have ht : (i, j, k) ∈ mod2nOrderedTriples n :=
        mem_mod2nOrderedTriples_iff.mpr (mem_mod2nArithTriples_iff.mp harith).1
      exact ⟨ht, card_mkTypeA_eq_three ht, (isMulDivBalanced_triple_rot_iff hodd ht).mpr harith⟩
  rw [hfilt, card_mod2nArithTriples_of_not_dvd hn h3]

/-- Lemma 1.4 (1) (`\label{Lemma1.4}`, `Main.tex:501`): for odd $n \ge 3$ with $3 \nmid n$,
$\mathrm{D}_{\mathrm{Dic}_{4n}}(3, A) = \frac{4n(n - 1)(n - 2)}{3}$. -/
theorem familyDivDominantCount_sizeThreeTypeA_of_not_dvd (n : ℕ) [NeZero n] (hodd : Odd n)
    (hn : 3 ≤ n) (h3 : ¬ 3 ∣ n) :
    familyDivDominantCount n 3 (sizeThreeTypeA n) = 4 * n * (n - 1) * (n - 2) / 3 := by
  have hsum := familyCounts_sum_eq n 3 (sizeThreeTypeA n)
  have hfilt : (sizeThreeTypeA n).filter (fun A ↦ #A = 3) = sizeThreeTypeA n :=
    Finset.filter_true_of_mem fun _ hA ↦
      (Finset.mem_powersetCard.mp (sizeThreeTypeA_def n ▸ hA)).2
  rw [hfilt, familyMulDominantCount_sizeThreeTypeA n hodd,
    familyMulDivBalancedCount_sizeThreeTypeA_of_not_dvd n hodd hn h3, zero_add] at hsum
  have h3card := three_mul_card_sizeThreeTypeA (n := n)
  set m := n - 3
  have hn0 : n = m + 3 := by omega
  rw [hn0] at hsum h3card ⊢
  simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    show 2 * (m + 3) - 1 = 2 * m + 5 by omega] at hsum h3card ⊢
  have h3D : 3 * familyDivDominantCount (m + 3) 3 (sizeThreeTypeA (m + 3)) =
      4 * (m + 3) * (m + 2) * (m + 1) := by
    linarith [show 4 * (m + 3) * (m + 2) * (m + 1) + 3 * (2 * (m + 3) * (m + 2)) =
      2 * (m + 3) * (m + 2) * (2 * m + 5) by ring]
  omega

/-- Lemma 1.4 (2) (`\label{Lemma1.4}`, `Main.tex:503`): for odd $n \ge 3$ with $3 \mid n$,
$\mathrm{B}_{\mathrm{Dic}_{4n}}(3, A) = \frac{2n(3n - 5)}{3}$. -/
theorem familyMulDivBalancedCount_sizeThreeTypeA_of_dvd (n : ℕ) [NeZero n] (hodd : Odd n)
    (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    familyMulDivBalancedCount n 3 (sizeThreeTypeA n) = 2 * n * (3 * n - 5) / 3 := by
  classical
  rw [familyMulDivBalancedCount_def, ← image_mkTypeA_eq,
    Finset.filter_image,
    Finset.card_image_of_injOn
      ((injOn_mkTypeA n).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  have hfilt : (mod2nOrderedTriples n).filter
      (fun t ↦ #(mkTypeA n t) = 3 ∧ (mkTypeA n t).IsMulDivBalanced) =
      mod2nArithTriples n := by
    ext ⟨i, j, k⟩
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ht, _, hbal⟩
      exact (isMulDivBalanced_triple_rot_iff hodd ht).mp hbal
    · intro harith
      have ht : (i, j, k) ∈ mod2nOrderedTriples n :=
        mem_mod2nOrderedTriples_iff.mpr (mem_mod2nArithTriples_iff.mp harith).1
      exact ⟨ht, card_mkTypeA_eq_three ht, (isMulDivBalanced_triple_rot_iff hodd ht).mpr harith⟩
  rw [hfilt, card_mod2nArithTriples_of_dvd hn h3]

/-- Lemma 1.4 (2) (`\label{Lemma1.4}`, `Main.tex:503`): for odd $n \ge 3$ with $3 \mid n$,
$\mathrm{D}_{\mathrm{Dic}_{4n}}(3, A) = \frac{4n(n^2 - 3n + 3)}{3}$. -/
theorem familyDivDominantCount_sizeThreeTypeA_of_dvd (n : ℕ) [NeZero n] (hodd : Odd n)
    (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    familyDivDominantCount n 3 (sizeThreeTypeA n) = 4 * n * (n ^ 2 - 3 * n + 3) / 3 := by
  have hsum := familyCounts_sum_eq n 3 (sizeThreeTypeA n)
  have hfilt : (sizeThreeTypeA n).filter (fun A ↦ #A = 3) = sizeThreeTypeA n :=
    Finset.filter_true_of_mem fun _ hA ↦
      (Finset.mem_powersetCard.mp (sizeThreeTypeA_def n ▸ hA)).2
  rw [hfilt, familyMulDominantCount_sizeThreeTypeA n hodd, zero_add] at hsum
  have hbal3 : 3 * familyMulDivBalancedCount n 3 (sizeThreeTypeA n) = 2 * n * (3 * n - 5) := by
    rw [familyMulDivBalancedCount_sizeThreeTypeA_of_dvd n hodd hn h3]
    have h := three_mul_card_mod2nArithTriples_of_dvd hn h3
    omega
  have h3card := three_mul_card_sizeThreeTypeA (n := n)
  set m := n - 3
  have hn0 : n = m + 3 := by omega
  rw [hn0] at hsum hbal3 h3card ⊢
  simp only [show m + 3 - 1 = m + 2 by omega, show 2 * (m + 3) - 1 = 2 * m + 5 by omega,
    show 3 * (m + 3) - 5 = 3 * m + 4 by omega,
    show (m + 3) ^ 2 - 3 * (m + 3) + 3 = m ^ 2 + 3 * m + 3 by
      have : (m + 3) ^ 2 = m ^ 2 + 6 * m + 9 := by ring
      omega] at hsum hbal3 h3card ⊢
  have h3D : 3 * familyDivDominantCount (m + 3) 3 (sizeThreeTypeA (m + 3)) =
      4 * (m + 3) * (m ^ 2 + 3 * m + 3) := by
    linarith [show 4 * (m + 3) * (m ^ 2 + 3 * m + 3) + 2 * (m + 3) * (3 * m + 4) =
      2 * (m + 3) * (m + 2) * (2 * m + 5) by ring]
  omega

/-! ### 2. Theorem 1.6 (`\label{Theorem1.1}`): Exact Size-Three Counts for Odd $n \ge 3$ -/

private theorem disjoint_sizeThreeTypes (n : ℕ) [NeZero n] :
    Disjoint (sizeThreeTypeA n) (sizeThreeTypeB n) ∧
      Disjoint (sizeThreeTypeA n ∪ sizeThreeTypeB n) (sizeThreeTypeC n) ∧
      Disjoint ((sizeThreeTypeA n ∪ sizeThreeTypeB n) ∪ sizeThreeTypeC n) (sizeThreeTypeD n) :=
  ⟨disjoint_sizeThreeTypeA_sizeThreeTypeB n,
    Finset.disjoint_union_left.mpr
      ⟨disjoint_sizeThreeTypeA_sizeThreeTypeC n, disjoint_sizeThreeTypeB_sizeThreeTypeC n⟩,
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨disjoint_sizeThreeTypeA_sizeThreeTypeD n, disjoint_sizeThreeTypeB_sizeThreeTypeD n⟩,
       disjoint_sizeThreeTypeC_sizeThreeTypeD n⟩⟩

private theorem mulDominantCardCount_three_eq_sum (n : ℕ) [NeZero n] :
    Group.mulDominantCardCount (QuaternionGroup n) 3 =
      familyMulDominantCount n 3 (sizeThreeTypeA n) +
      familyMulDominantCount n 3 (sizeThreeTypeB n) +
      familyMulDominantCount n 3 (sizeThreeTypeC n) +
      familyMulDominantCount n 3 (sizeThreeTypeD n) := by
  obtain ⟨hdAB, hdABC, hdABCD⟩ := disjoint_sizeThreeTypes n
  rw [mulDominantCardCount_eq_familyMulDominantCount, powersetCard_three_eq_union,
    familyMulDominantCount_union_of_disjoint hdABCD,
    familyMulDominantCount_union_of_disjoint hdABC,
    familyMulDominantCount_union_of_disjoint hdAB]

private theorem divDominantCardCount_three_eq_sum (n : ℕ) [NeZero n] :
    Group.divDominantCardCount (QuaternionGroup n) 3 =
      familyDivDominantCount n 3 (sizeThreeTypeA n) +
      familyDivDominantCount n 3 (sizeThreeTypeB n) +
      familyDivDominantCount n 3 (sizeThreeTypeC n) +
      familyDivDominantCount n 3 (sizeThreeTypeD n) := by
  obtain ⟨hdAB, hdABC, hdABCD⟩ := disjoint_sizeThreeTypes n
  rw [divDominantCardCount_eq_familyDivDominantCount, powersetCard_three_eq_union,
    familyDivDominantCount_union_of_disjoint hdABCD,
    familyDivDominantCount_union_of_disjoint hdABC,
    familyDivDominantCount_union_of_disjoint hdAB]

private theorem mulDivBalancedCardCount_three_eq_sum (n : ℕ) [NeZero n] :
    Group.mulDivBalancedCardCount (QuaternionGroup n) 3 =
      familyMulDivBalancedCount n 3 (sizeThreeTypeA n) +
      familyMulDivBalancedCount n 3 (sizeThreeTypeB n) +
      familyMulDivBalancedCount n 3 (sizeThreeTypeC n) +
      familyMulDivBalancedCount n 3 (sizeThreeTypeD n) := by
  obtain ⟨hdAB, hdABC, hdABCD⟩ := disjoint_sizeThreeTypes n
  rw [mulDivBalancedCardCount_eq_familyMulDivBalancedCount, powersetCard_three_eq_union,
    familyMulDivBalancedCount_union_of_disjoint hdABCD,
    familyMulDivBalancedCount_union_of_disjoint hdABC,
    familyMulDivBalancedCount_union_of_disjoint hdAB]

/-- Theorem 1.6 (`\label{Theorem1.1}`, `Main.tex:233, 241`): for any odd integer $n \ge 3$,
$\mathrm{S}_{\mathrm{Dic}_{4n}}(3) = 4n(n - 1)(2n - 5)$. -/
theorem mulDominantCardCount_three_of_odd (n : ℕ) (hodd : Odd n) (hn : 3 ≤ n) :
    Group.mulDominantCardCount (QuaternionGroup n) 3 = 4 * n * (n - 1) * (2 * n - 5) := by
  have : NeZero n := ⟨by omega⟩
  rw [mulDominantCardCount_three_eq_sum,
    familyMulDominantCount_sizeThreeTypeA n hodd,
    familyMulDominantCount_sizeThreeTypeB n hodd hn,
    familyMulDominantCount_sizeThreeTypeC n hodd hn,
    familyMulDominantCount_sizeThreeTypeD n,
    zero_add, add_zero]
  ring

/-- Theorem 1.6 (1) (`\label{Theorem1.1}`, `Main.tex:234`): for odd $n \ge 3$ with $3 \mid n$,
$3\,\mathrm{D}_{\mathrm{Dic}_{4n}}(3) = 2n(2n^2 + 3n - 3)$. -/
theorem three_mul_divDominantCardCount_three_of_odd_of_dvd (n : ℕ)
    (hodd : Odd n) (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    3 * Group.divDominantCardCount (QuaternionGroup n) 3 = 2 * n * (2 * n ^ 2 + 3 * n - 3) := by
  have : NeZero n := ⟨by omega⟩
  rw [divDominantCardCount_three_eq_sum,
    familyDivDominantCount_sizeThreeTypeA_of_dvd n hodd hn h3,
    familyDivDominantCount_sizeThreeTypeB n hodd hn,
    familyDivDominantCount_sizeThreeTypeC n hodd,
    familyDivDominantCount_sizeThreeTypeD n, add_zero]
  obtain ⟨q, rfl⟩ := h3
  have hdiv3 : 4 * (3 * q) * ((3 * q) ^ 2 - 3 * (3 * q) + 3) =
      3 * (4 * q * ((3 * q) ^ 2 - 3 * (3 * q) + 3)) := by ring
  rw [hdiv3, Nat.mul_div_cancel_left _ (by norm_num)]
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have hsq : (3 * (m + 1)) ^ 2 = 9 * m ^ 2 + 18 * m + 9 := by ring
  rw [show (3 * (m + 1)) ^ 2 - 3 * (3 * (m + 1)) + 3 = 9 * m ^ 2 + 9 * m + 3 by omega,
    show 3 * (m + 1) - 1 = 3 * m + 2 by omega,
    show 2 * (3 * (m + 1)) ^ 2 + 3 * (3 * (m + 1)) - 3 = 18 * m ^ 2 + 45 * m + 24 by omega]
  ring

/-- Theorem 1.6 (1) (`\label{Theorem1.1}`, `Main.tex:234`): for odd $n \ge 3$ with $3 \mid n$,
$\mathrm{D}_{\mathrm{Dic}_{4n}}(3) = \frac{2n(2n^2 + 3n - 3)}{3}$. -/
theorem divDominantCardCount_three_of_odd_of_dvd (n : ℕ) (hodd : Odd n) (hn : 3 ≤ n)
    (h3 : 3 ∣ n) :
    Group.divDominantCardCount (QuaternionGroup n) 3 = 2 * n * (2 * n ^ 2 + 3 * n - 3) / 3 := by
  rw [← three_mul_divDominantCardCount_three_of_odd_of_dvd n hodd hn h3]
  omega

/-- Theorem 1.6 (1) (`\label{Theorem1.1}`, `Main.tex:235`): for odd $n \ge 3$ with $3 \mid n$,
$3\,\mathrm{B}_{\mathrm{Dic}_{4n}}(3) = 2n(2n^2 + 27n - 25)$. -/
theorem three_mul_mulDivBalancedCardCount_three_of_odd_of_dvd (n : ℕ)
    (hodd : Odd n) (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    3 * Group.mulDivBalancedCardCount (QuaternionGroup n) 3 =
      2 * n * (2 * n ^ 2 + 27 * n - 25) := by
  have : NeZero n := ⟨by omega⟩
  rw [mulDivBalancedCardCount_three_eq_sum,
    familyMulDivBalancedCount_sizeThreeTypeA_of_dvd n hodd hn h3,
    familyMulDivBalancedCount_sizeThreeTypeB n hodd hn,
    familyMulDivBalancedCount_sizeThreeTypeC n hodd hn,
    familyMulDivBalancedCount_sizeThreeTypeD_eq n]
  obtain ⟨q, rfl⟩ := h3
  have hdA : 2 * (3 * q) * (3 * (3 * q) - 5) = 3 * (2 * q * (3 * (3 * q) - 5)) := by ring
  have hdD : 2 * (3 * q) * (3 * q - 1) * (2 * (3 * q) - 1) =
      3 * (2 * q * (3 * q - 1) * (2 * (3 * q) - 1)) := by ring
  rw [hdA, hdD, Nat.mul_div_cancel_left _ (by norm_num),
    Nat.mul_div_cancel_left _ (by norm_num)]
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  simp only [show 3 * (3 * (m + 1)) - 5 = 9 * m + 4 by omega,
    show 5 * (3 * (m + 1)) - 4 = 15 * m + 11 by omega,
    show 4 * (3 * (m + 1)) - 3 = 12 * m + 9 by omega,
    show 3 * (m + 1) - 1 = 3 * m + 2 by omega,
    show 2 * (3 * (m + 1)) - 1 = 6 * m + 5 by omega,
    show 2 * (3 * (m + 1)) ^ 2 + 27 * (3 * (m + 1)) - 25 = 18 * m ^ 2 + 117 * m + 74 by
      have : (3 * (m + 1)) ^ 2 = 9 * m ^ 2 + 18 * m + 9 := by ring
      omega]
  ring

/-- Theorem 1.6 (1) (`\label{Theorem1.1}`, `Main.tex:235`): for odd $n \ge 3$ with $3 \mid n$,
$\mathrm{B}_{\mathrm{Dic}_{4n}}(3) = \frac{2n(2n^2 + 27n - 25)}{3}$. -/
theorem mulDivBalancedCardCount_three_of_odd_of_dvd (n : ℕ) (hodd : Odd n) (hn : 3 ≤ n)
    (h3 : 3 ∣ n) :
    Group.mulDivBalancedCardCount (QuaternionGroup n) 3 =
      2 * n * (2 * n ^ 2 + 27 * n - 25) / 3 := by
  rw [← three_mul_mulDivBalancedCardCount_three_of_odd_of_dvd n hodd hn h3]
  omega

/-- Theorem 1.6 (2) (`\label{Theorem1.1}`, `Main.tex:242`): for odd $n \ge 3$ with $3 \nmid n$,
$3\,\mathrm{D}_{\mathrm{Dic}_{4n}}(3) = 2n(n - 1)(2n + 5)$. -/
theorem three_mul_divDominantCardCount_three_of_odd_of_not_dvd (n : ℕ)
    (hodd : Odd n) (hn : 3 ≤ n) (h3 : ¬ 3 ∣ n) :
    3 * Group.divDominantCardCount (QuaternionGroup n) 3 = 2 * n * (n - 1) * (2 * n + 5) := by
  have : NeZero n := ⟨by omega⟩
  rw [divDominantCardCount_three_eq_sum,
    familyDivDominantCount_sizeThreeTypeA_of_not_dvd n hodd hn h3,
    familyDivDominantCount_sizeThreeTypeB n hodd hn,
    familyDivDominantCount_sizeThreeTypeC n hodd,
    familyDivDominantCount_sizeThreeTypeD n, add_zero]
  have hdvdA : 3 ∣ 4 * n * (n - 1) * (n - 2) := by
    have hmod : n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with h1 | h2
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨(n - 1) / 3, by omega⟩ _) _
    · exact dvd_mul_of_dvd_right ⟨(n - 2) / 3, by omega⟩ _
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_div_cancel' hdvdA]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
  ring

/-- Theorem 1.6 (2) (`\label{Theorem1.1}`, `Main.tex:242`): for odd $n \ge 3$ with $3 \nmid n$,
$\mathrm{D}_{\mathrm{Dic}_{4n}}(3) = \frac{2n(n - 1)(2n + 5)}{3}$. -/
theorem divDominantCardCount_three_of_odd_of_not_dvd (n : ℕ) (hodd : Odd n)
    (hn : 3 ≤ n) (h3 : ¬ 3 ∣ n) :
    Group.divDominantCardCount (QuaternionGroup n) 3 = 2 * n * (n - 1) * (2 * n + 5) / 3 := by
  rw [← three_mul_divDominantCardCount_three_of_odd_of_not_dvd n hodd hn h3]
  omega

/-- Theorem 1.6 (2) (`\label{Theorem1.1}`, `Main.tex:243`): for odd $n \ge 3$ with $3 \nmid n$,
$3\,\mathrm{B}_{\mathrm{Dic}_{4n}}(3) = 2n(2n^2 + 27n - 23)$. -/
theorem three_mul_mulDivBalancedCardCount_three_of_odd_of_not_dvd (n : ℕ)
    (hodd : Odd n) (hn : 3 ≤ n) (h3 : ¬ 3 ∣ n) :
    3 * Group.mulDivBalancedCardCount (QuaternionGroup n) 3 =
      2 * n * (2 * n ^ 2 + 27 * n - 23) := by
  have : NeZero n := ⟨by omega⟩
  rw [mulDivBalancedCardCount_three_eq_sum,
    familyMulDivBalancedCount_sizeThreeTypeA_of_not_dvd n hodd hn h3,
    familyMulDivBalancedCount_sizeThreeTypeB n hodd hn,
    familyMulDivBalancedCount_sizeThreeTypeC n hodd hn,
    familyMulDivBalancedCount_sizeThreeTypeD_eq n]
  have hdvdD : 3 ∣ 2 * n * (n - 1) * (2 * n - 1) := by
    have hmod : n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with h1 | h2
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨(n - 1) / 3, by omega⟩ _) _
    · exact dvd_mul_of_dvd_right ⟨(2 * n - 1) / 3, by omega⟩ _
  rw [Nat.mul_add, Nat.mul_div_cancel' hdvdD]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp only [show m + 3 - 1 = m + 2 by omega,
    show 5 * (m + 3) - 4 = 5 * m + 11 by omega,
    show 4 * (m + 3) - 3 = 4 * m + 9 by omega,
    show 2 * (m + 3) - 1 = 2 * m + 5 by omega,
    show 2 * (m + 3) ^ 2 + 27 * (m + 3) - 23 = 2 * m ^ 2 + 39 * m + 76 by
      have : (m + 3) ^ 2 = m ^ 2 + 6 * m + 9 := by ring
      omega]
  ring

/-- Theorem 1.6 (2) (`\label{Theorem1.1}`, `Main.tex:243`): for odd $n \ge 3$ with $3 \nmid n$,
$\mathrm{B}_{\mathrm{Dic}_{4n}}(3) = \frac{2n(2n^2 + 27n - 23)}{3}$. -/
theorem mulDivBalancedCardCount_three_of_odd_of_not_dvd (n : ℕ) (hodd : Odd n)
    (hn : 3 ≤ n) (h3 : ¬ 3 ∣ n) :
    Group.mulDivBalancedCardCount (QuaternionGroup n) 3 =
      2 * n * (2 * n ^ 2 + 27 * n - 23) / 3 := by
  rw [← three_mul_mulDivBalancedCardCount_three_of_odd_of_not_dvd n hodd hn h3]
  omega

/-! ### 3. Remark 1.7 and Corollary 1.1 (`\label{Corollary1.2}`) -/

private theorem cast_mulDominantCardCount_three_real {n : ℕ} (hodd : Odd n)
    (hn : 3 ≤ n) :
    (Group.mulDominantCardCount (QuaternionGroup n) 3 : ℝ) =
      4 * (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 5) := by
  rw [mulDominantCardCount_three_of_odd n hodd hn]
  push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 5 ≤ 2 * n)]
  ring

private theorem cast_divDominantCardCount_three_bounds {n : ℕ} (hodd : Odd n)
    (hn : 3 ≤ n) :
    (2 * (n : ℝ) * (2 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 5)) / 3 ≤
      (Group.divDominantCardCount (QuaternionGroup n) 3 : ℝ) ∧
    (Group.divDominantCardCount (QuaternionGroup n) 3 : ℝ) ≤
      (2 * (n : ℝ) * (2 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 3)) / 3 := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases h3 : 3 ∣ n
  · have h := three_mul_divDominantCardCount_three_of_odd_of_dvd n hodd hn h3
    have hR : (3 : ℝ) * (Group.divDominantCardCount (QuaternionGroup n) 3 : ℝ) =
        2 * (n : ℝ) * (2 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 3) := by
      have hcast : ((3 * Group.divDominantCardCount (QuaternionGroup n) 3 : ℕ) : ℝ) =
          ((2 * n * (2 * n ^ 2 + 3 * n - 3) : ℕ) : ℝ) := congrArg Nat.cast h
      push_cast [Nat.cast_sub (by nlinarith : 3 ≤ 2 * n ^ 2 + 3 * n)] at hcast
      linarith
    constructor <;> nlinarith
  · have h := three_mul_divDominantCardCount_three_of_odd_of_not_dvd n hodd hn h3
    have hR : (3 : ℝ) * (Group.divDominantCardCount (QuaternionGroup n) 3 : ℝ) =
        2 * (n : ℝ) * (2 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 5) := by
      have hcast : ((3 * Group.divDominantCardCount (QuaternionGroup n) 3 : ℕ) : ℝ) =
          ((2 * n * (n - 1) * (2 * n + 5) : ℕ) : ℝ) := congrArg Nat.cast h
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
      linarith [show 2 * (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) + 5) =
        2 * (n : ℝ) * (2 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 5) by ring]
    constructor <;> nlinarith

private theorem cast_mulDivBalancedCardCount_three_bounds {n : ℕ} (hodd : Odd n)
    (hn : 3 ≤ n) :
    (2 * (n : ℝ) * (2 * (n : ℝ) ^ 2 + 27 * (n : ℝ) - 25)) / 3 ≤
      (Group.mulDivBalancedCardCount (QuaternionGroup n) 3 : ℝ) ∧
    (Group.mulDivBalancedCardCount (QuaternionGroup n) 3 : ℝ) ≤
      (2 * (n : ℝ) * (2 * (n : ℝ) ^ 2 + 27 * (n : ℝ) - 23)) / 3 := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases h3 : 3 ∣ n
  · have h := three_mul_mulDivBalancedCardCount_three_of_odd_of_dvd n hodd hn h3
    have hR : (3 : ℝ) * (Group.mulDivBalancedCardCount (QuaternionGroup n) 3 : ℝ) =
        2 * (n : ℝ) * (2 * (n : ℝ) ^ 2 + 27 * (n : ℝ) - 25) := by
      have hcast : ((3 * Group.mulDivBalancedCardCount (QuaternionGroup n) 3 : ℕ) : ℝ) =
          ((2 * n * (2 * n ^ 2 + 27 * n - 25) : ℕ) : ℝ) := congrArg Nat.cast h
      push_cast [Nat.cast_sub (by nlinarith : 25 ≤ 2 * n ^ 2 + 27 * n)] at hcast
      linarith
    constructor <;> nlinarith
  · have h := three_mul_mulDivBalancedCardCount_three_of_odd_of_not_dvd n hodd hn h3
    have hR : (3 : ℝ) * (Group.mulDivBalancedCardCount (QuaternionGroup n) 3 : ℝ) =
        2 * (n : ℝ) * (2 * (n : ℝ) ^ 2 + 27 * (n : ℝ) - 23) := by
      have hcast : ((3 * Group.mulDivBalancedCardCount (QuaternionGroup n) 3 : ℕ) : ℝ) =
          ((2 * n * (2 * n ^ 2 + 27 * n - 23) : ℕ) : ℝ) := congrArg Nat.cast h
      push_cast [Nat.cast_sub (by nlinarith : 23 ≤ 2 * n ^ 2 + 27 * n)] at hcast
      linarith
    constructor <;> nlinarith

private theorem tendsto_scaled_ratio_six (a b : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (4 * (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 5)) /
        ((2 * (n : ℝ) * (2 * (n : ℝ) ^ 2 + a * (n : ℝ) - b)) / 3))
      Filter.atTop (nhds 6) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hinv2 : Filter.Tendsto (fun n : ℕ ↦ ((1 : ℝ) / (n : ℝ)) ^ 2) Filter.atTop (nhds 0) := by
    simpa using hinv.pow 2
  have hnum : Filter.Tendsto
      (fun n : ℕ ↦ 12 * (1 - (1 : ℝ) / (n : ℝ)) * (2 - 5 * ((1 : ℝ) / (n : ℝ))))
      Filter.atTop (nhds (12 * (1 - 0) * (2 - 5 * 0))) :=
    ((tendsto_const_nhds.sub hinv).const_mul 12).mul
      (tendsto_const_nhds.sub (hinv.const_mul 5))
  have hden : Filter.Tendsto
      (fun n : ℕ ↦ 2 * (2 + a * ((1 : ℝ) / (n : ℝ)) - b * ((1 : ℝ) / (n : ℝ)) ^ 2))
      Filter.atTop (nhds (2 * (2 + a * 0 - b * 0))) :=
    ((tendsto_const_nhds.add (hinv.const_mul a)).sub (hinv2.const_mul b)).const_mul 2
  have hlim := hnum.div hden (by norm_num)
  norm_num at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Pi.div_apply]
  field_simp
  ring

/-- Remark 1.7 (`Main.tex:248-255`): along odd integers $n \to \infty$,
$\mathrm{S}_{\mathrm{Dic}_{4n}}(3) / \mathrm{D}_{\mathrm{Dic}_{4n}}(3) \to 6$. -/
theorem tendsto_mulDominantCardCount_three_div_divDominant :
    Filter.Tendsto
      (fun n ↦ (Group.mulDominantCardCount (QuaternionGroup n) 3 : ℝ) /
        (Group.divDominantCardCount (QuaternionGroup n) 3 : ℝ))
      (Filter.atTop ⊓ Filter.principal {n : ℕ | Odd n}) (nhds 6) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_scaled_ratio_six 3 3).mono_left inf_le_left)
    ((tendsto_scaled_ratio_six 3 5).mono_left inf_le_left) ?_ ?_
  · rw [Filter.eventually_inf_principal]
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn hodd
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    obtain ⟨hD_lo, hD_hi⟩ := cast_divDominantCardCount_three_bounds hodd hn
    rw [cast_mulDominantCardCount_three_real hodd hn]
    exact div_le_div_of_nonneg_left (by nlinarith) (by nlinarith) hD_hi
  · rw [Filter.eventually_inf_principal]
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn hodd
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    obtain ⟨hD_lo, _⟩ := cast_divDominantCardCount_three_bounds hodd hn
    rw [cast_mulDominantCardCount_three_real hodd hn]
    exact div_le_div_of_nonneg_left (by nlinarith) (by nlinarith) hD_lo

/-- Remark 1.7 (`Main.tex:248-255`): along odd integers $n \to \infty$,
$\mathrm{S}_{\mathrm{Dic}_{4n}}(3) / \mathrm{B}_{\mathrm{Dic}_{4n}}(3) \to 6$. -/
theorem tendsto_mulDominantCardCount_three_div_balanced :
    Filter.Tendsto
      (fun n ↦ (Group.mulDominantCardCount (QuaternionGroup n) 3 : ℝ) /
        (Group.mulDivBalancedCardCount (QuaternionGroup n) 3 : ℝ))
      (Filter.atTop ⊓ Filter.principal {n : ℕ | Odd n}) (nhds 6) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_scaled_ratio_six 27 23).mono_left inf_le_left)
    ((tendsto_scaled_ratio_six 27 25).mono_left inf_le_left) ?_ ?_
  · rw [Filter.eventually_inf_principal]
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn hodd
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    obtain ⟨hB_lo, hB_hi⟩ := cast_mulDivBalancedCardCount_three_bounds hodd hn
    rw [cast_mulDominantCardCount_three_real hodd hn]
    exact div_le_div_of_nonneg_left (by nlinarith) (by nlinarith) hB_hi
  · rw [Filter.eventually_inf_principal]
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn hodd
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    obtain ⟨hB_lo, _⟩ := cast_mulDivBalancedCardCount_three_bounds hodd hn
    rw [cast_mulDominantCardCount_three_real hodd hn]
    exact div_le_div_of_nonneg_left (by nlinarith) (by nlinarith) hB_lo

/-- Remark 1.7 (`Main.tex:248-255`): along odd integers $n \to \infty$,
$\mathrm{D}_{\mathrm{Dic}_{4n}}(3) / \mathrm{B}_{\mathrm{Dic}_{4n}}(3) \to 1$. -/
theorem tendsto_divDominantCardCount_three_div_balanced :
    Filter.Tendsto
      (fun n ↦ (Group.divDominantCardCount (QuaternionGroup n) 3 : ℝ) /
        (Group.mulDivBalancedCardCount (QuaternionGroup n) 3 : ℝ))
      (Filter.atTop ⊓ Filter.principal {n : ℕ | Odd n}) (nhds 1) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hinv2 : Filter.Tendsto (fun n : ℕ ↦ ((1 : ℝ) / (n : ℝ)) ^ 2) Filter.atTop (nhds 0) := by
    simpa using hinv.pow 2
  have hlim (a b c d : ℝ) : Filter.Tendsto
      (fun n : ℕ ↦ ((2 * (n : ℝ) * (2 * (n : ℝ) ^ 2 + a * (n : ℝ) - b)) / 3) /
        ((2 * (n : ℝ) * (2 * (n : ℝ) ^ 2 + c * (n : ℝ) - d)) / 3))
      Filter.atTop (nhds 1) := by
    have hnum : Filter.Tendsto
        (fun n : ℕ ↦ 2 + a * ((1 : ℝ) / (n : ℝ)) - b * ((1 : ℝ) / (n : ℝ)) ^ 2)
        Filter.atTop (nhds (2 + a * 0 - b * 0)) :=
      (tendsto_const_nhds.add (hinv.const_mul a)).sub (hinv2.const_mul b)
    have hden : Filter.Tendsto
        (fun n : ℕ ↦ 2 + c * ((1 : ℝ) / (n : ℝ)) - d * ((1 : ℝ) / (n : ℝ)) ^ 2)
        Filter.atTop (nhds (2 + c * 0 - d * 0)) :=
      (tendsto_const_nhds.add (hinv.const_mul c)).sub (hinv2.const_mul d)
    have hq := hnum.div hden (by norm_num)
    norm_num at hq
    refine hq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Pi.div_apply]
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((hlim 3 5 27 23).mono_left inf_le_left) ((hlim 3 3 27 25).mono_left inf_le_left) ?_ ?_
  · rw [Filter.eventually_inf_principal]
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn hodd
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    obtain ⟨hD_lo, _⟩ := cast_divDominantCardCount_three_bounds hodd hn
    obtain ⟨_, hB_hi⟩ := cast_mulDivBalancedCardCount_three_bounds hodd hn
    exact div_le_div₀ (by nlinarith) hD_lo (by nlinarith) hB_hi
  · rw [Filter.eventually_inf_principal]
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn hodd
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    obtain ⟨hD_lo, hD_hi⟩ := cast_divDominantCardCount_three_bounds hodd hn
    obtain ⟨hB_lo, _⟩ := cast_mulDivBalancedCardCount_three_bounds hodd hn
    exact div_le_div₀ (by nlinarith) hD_hi (by nlinarith) hB_lo

/-- Corollary 1.1 (`\label{Corollary1.2}`, `Main.tex:257-259`): for every odd integer $n \ge 5$,
$\mathrm{Dic}_{4n}$ contains strictly more MSTD subsets of size $3$ than MDTS subsets of
size $3$. -/
theorem divDominantCardCount_three_lt_mulDominantCardCount_three {n : ℕ} (hodd : Odd n)
    (hn : 5 ≤ n) :
    Group.divDominantCardCount (QuaternionGroup n) 3 <
      Group.mulDominantCardCount (QuaternionGroup n) 3 := by
  have hS := mulDominantCardCount_three_of_odd n hodd (by omega)
  have hD_le : 3 * Group.divDominantCardCount (QuaternionGroup n) 3 ≤
      2 * n * (2 * n ^ 2 + 3 * n - 3) := by
    by_cases h3 : 3 ∣ n
    · rw [three_mul_divDominantCardCount_three_of_odd_of_dvd n hodd (by omega) h3]
    · rw [three_mul_divDominantCardCount_three_of_odd_of_not_dvd n hodd (by omega) h3]
      set m := n - 5
      have hn0 : n = m + 5 := by omega
      rw [hn0]
      simp only [show m + 5 - 1 = m + 4 by omega,
        show 2 * (m + 5) ^ 2 + 3 * (m + 5) - 3 = 2 * m ^ 2 + 23 * m + 62 by
          have : (m + 5) ^ 2 = m ^ 2 + 10 * m + 25 := by ring
          omega]
      nlinarith
  set m := n - 5
  have hn0 : n = m + 5 := by omega
  rw [hn0] at hS hD_le ⊢
  simp only [show m + 5 - 1 = m + 4 by omega, show 2 * (m + 5) - 5 = 2 * m + 5 by omega,
    show 2 * (m + 5) ^ 2 + 3 * (m + 5) - 3 = 2 * m ^ 2 + 23 * m + 62 by
      have : (m + 5) ^ 2 = m ^ 2 + 10 * m + 25 := by ring
      omega] at hS hD_le
  nlinarith

/-- Table 1 (`Main.tex:146`): $\mathrm{Dic}_{12}$ (`QuaternionGroup 3`) has $24$ MSTD subsets of
size $3$. -/
theorem mulDominantCardCount_quaternionGroup_three_three :
    Group.mulDominantCardCount (QuaternionGroup 3) 3 = 24 := by
  rw [mulDominantCardCount_three_of_odd 3 (by decide) (by omega)]

/-- Table 2 (`Main.tex:167`): $\mathrm{Dic}_{12}$ (`QuaternionGroup 3`) has $48$ MDTS subsets of
size $3$. -/
theorem divDominantCardCount_quaternionGroup_three_three :
    Group.divDominantCardCount (QuaternionGroup 3) 3 = 48 := by
  rw [divDominantCardCount_three_of_odd_of_dvd 3 (by decide) (by omega) (by decide)]
  norm_num

/-- Corollary 1.1 (`\label{Corollary1.2}`, `Main.tex:257-259`): at the exceptional value $n = 3$,
$\mathrm{Dic}_{12}$ has fewer MSTD subsets of size $3$ ($24$) than MDTS subsets of size $3$
($48$). -/
theorem mulDominantCardCount_three_lt_divDominantCardCount_three_at_three :
    Group.mulDominantCardCount (QuaternionGroup 3) 3 <
      Group.divDominantCardCount (QuaternionGroup 3) 3 := by
  rw [mulDominantCardCount_quaternionGroup_three_three,
    divDominantCardCount_quaternionGroup_three_three]
  norm_num

/-- Corollary 1.1 (`\label{Corollary1.2}`, `Main.tex:257-259`): for any odd integer $n \ge 3$,
$\mathrm{Dic}_{4n}$ has strictly more MSTD subsets of size $3$ than MDTS subsets of size $3$
if and only if $n \neq 3$. -/
theorem divDominantCardCount_three_lt_mulDominantCardCount_three_iff {n : ℕ} (hodd : Odd n)
    (hn : 3 ≤ n) :
    Group.divDominantCardCount (QuaternionGroup n) 3 <
      Group.mulDominantCardCount (QuaternionGroup n) 3 ↔ n ≠ 3 := by
  constructor
  · rintro hlt rfl
    exact Nat.lt_asymm hlt mulDominantCardCount_three_lt_divDominantCardCount_three_at_three
  · intro hne
    obtain ⟨k, rfl⟩ := hodd
    exact divDominantCardCount_three_lt_mulDominantCardCount_three ⟨k, rfl⟩ (by omega)

/-- Table 1 (`Main.tex:146`): $\mathrm{Dic}_{20}$ (`QuaternionGroup 5`) has $400$ MSTD subsets of
size $3$. -/
theorem mulDominantCardCount_quaternionGroup_five_three :
    Group.mulDominantCardCount (QuaternionGroup 5) 3 = 400 :=
  (mulDominantCardCount_three_of_odd 5 (by decide) (by omega)).trans (by norm_num)

/-- Table 2 (`Main.tex:167`): $\mathrm{Dic}_{20}$ (`QuaternionGroup 5`) has $200$ MDTS subsets of
size $3$. -/
theorem divDominantCardCount_quaternionGroup_five_three :
    Group.divDominantCardCount (QuaternionGroup 5) 3 = 200 :=
  (divDominantCardCount_three_of_odd_of_not_dvd 5 (by decide) (by omega) (by decide)).trans
    (by norm_num)

/-- Non-vacuity witness for $3 \nmid n$ at $n = 5$ ($\mathrm{Dic}_{20}$): $\mathrm{Dic}_{20}$ has
$540$ balanced subsets of size $3$. -/
theorem mulDivBalancedCardCount_quaternionGroup_five_three :
    Group.mulDivBalancedCardCount (QuaternionGroup 5) 3 = 540 :=
  (mulDivBalancedCardCount_three_of_odd_of_not_dvd 5 (by decide) (by omega) (by decide)).trans
    (by norm_num)

/-! ### 4. Section 6 Observations, Questions 6.1–6.3, and Conjectures 6.1–6.2 -/

/-- Section 6 observation (`Main.tex:782`): for $m \in \{2, 3\}$ and every odd integer $n \ge 3$,
$4$ divides $\mathrm{S}_{\mathrm{Dic}_{4n}}(m)$. -/
theorem four_dvd_mulDominantCardCount_two_three {n m : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    (hm : m = 2 ∨ m = 3) :
    4 ∣ Group.mulDominantCardCount (QuaternionGroup n) m := by
  rcases hm with rfl | rfl
  · rw [mulDominantCardCount_two_of_odd n hodd]
    exact ⟨n * (n - 1), by ring⟩
  · rw [mulDominantCardCount_three_of_odd n hodd hn]
    exact ⟨n * (n - 1) * (2 * n - 5), by ring⟩

/-- Section 6 observation (`Main.tex:786`): for any fixed odd integer $n \ge 3$ and
$m \in \{2, 3\}$, $4n$ divides $\mathrm{S}_{\mathrm{Dic}_{4n}}(m)$. -/
theorem four_mul_dvd_mulDominantCardCount_two_three {n m : ℕ} (hodd : Odd n)
    (hn : 3 ≤ n) (hm : m = 2 ∨ m = 3) :
    4 * n ∣ Group.mulDominantCardCount (QuaternionGroup n) m := by
  rcases hm with rfl | rfl
  · rw [mulDominantCardCount_two_of_odd n hodd]
    exact ⟨n - 1, by ring⟩
  · rw [mulDominantCardCount_three_of_odd n hodd hn]
    exact ⟨(n - 1) * (2 * n - 5), by ring⟩

private theorem even_of_three_mul_eq_two_mul {a b : ℕ} (h : 3 * a = 2 * b) : Even a :=
  ⟨b - a, by omega⟩

/-- Section 6 observation (`Main.tex:790`): for every odd integer $n \ge 3$, all three size-$3$
counts $\mathrm{S}_{\mathrm{Dic}_{4n}}(3)$, $\mathrm{D}_{\mathrm{Dic}_{4n}}(3)$, and
$\mathrm{B}_{\mathrm{Dic}_{4n}}(3)$ are even integers. -/
theorem even_counts_three_of_odd {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    Even (Group.mulDominantCardCount (QuaternionGroup n) 3) ∧
      Even (Group.divDominantCardCount (QuaternionGroup n) 3) ∧
      Even (Group.mulDivBalancedCardCount (QuaternionGroup n) 3) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mulDominantCardCount_three_of_odd n hodd hn]
    exact ⟨2 * n * (n - 1) * (2 * n - 5), by ring⟩
  · by_cases h3 : 3 ∣ n
    · exact even_of_three_mul_eq_two_mul
        (by rw [three_mul_divDominantCardCount_three_of_odd_of_dvd n hodd hn h3, mul_assoc])
    · exact even_of_three_mul_eq_two_mul
        (by rw [three_mul_divDominantCardCount_three_of_odd_of_not_dvd n hodd hn h3,
          mul_assoc, mul_assoc])
  · by_cases h3 : 3 ∣ n
    · exact even_of_three_mul_eq_two_mul
        (by rw [three_mul_mulDivBalancedCardCount_three_of_odd_of_dvd n hodd hn h3, mul_assoc])
    · exact even_of_three_mul_eq_two_mul
        (by rw [three_mul_mulDivBalancedCardCount_three_of_odd_of_not_dvd n hodd hn h3, mul_assoc])

/-- Section 6 observation (`Main.tex:790`): for every odd integer $n \ge 3$ and $m \in \{2, 3\}$,
all three counts $\mathrm{S}_{\mathrm{Dic}_{4n}}(m)$, $\mathrm{D}_{\mathrm{Dic}_{4n}}(m)$, and
$\mathrm{B}_{\mathrm{Dic}_{4n}}(m)$ are even integers. -/
theorem even_counts_two_three_of_odd {n m : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    (hm : m = 2 ∨ m = 3) :
    Even (Group.mulDominantCardCount (QuaternionGroup n) m) ∧
      Even (Group.divDominantCardCount (QuaternionGroup n) m) ∧
      Even (Group.mulDivBalancedCardCount (QuaternionGroup n) m) := by
  rcases hm with rfl | rfl
  · refine ⟨?_, ?_, ?_⟩
    · rw [mulDominantCardCount_two_of_odd n hodd]
      exact ⟨2 * n * (n - 1), by ring⟩
    · rw [divDominantCardCount_two_of_odd n hodd]
      exact ⟨0, rfl⟩
    · rw [mulDivBalancedCardCount_two_of_odd n hodd]
      exact ⟨n * (2 * n + 1), by ring⟩
  · exact even_counts_three_of_odd hodd hn

/-- Question 6.1 (`Main.tex:783-785`): for every fixed integer $m \ge 2$, does
$4$ divide $\gcd\{\mathrm{S}_{\mathrm{Dic}_{4n}}(m) : n \ge 3,\ 2 \le m \le 2n\}$ (equivalently,
$4 \mid \mathrm{S}_{\mathrm{Dic}_{4n}}(m)$ for all $n \ge 3$ and $2 \le m \le 2n$)? -/
@[expose] def DivisibilityByFourQuestion : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ n : ℕ, 3 ≤ n → m ≤ 2 * n →
    4 ∣ Group.mulDominantCardCount (QuaternionGroup n) m

/-- Question 6.2 (`Main.tex:787-789`): for every fixed integer $n \ge 3$, does
$4n$ divide $\gcd\{\mathrm{S}_{\mathrm{Dic}_{4n}}(m) : m \ge 2\}$ (equivalently,
$4n \mid \mathrm{S}_{\mathrm{Dic}_{4n}}(m)$ for all $n \ge 3$ and $m \ge 2$)? -/
@[expose] def DivisibilityByFourMulQuestion : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ m : ℕ, 2 ≤ m →
    4 * n ∣ Group.mulDominantCardCount (QuaternionGroup n) m

/-- Question 6.3 (`Main.tex:791-793`): are
$\mathrm{S}_{\mathrm{Dic}_{4n}}(m)$, $\mathrm{D}_{\mathrm{Dic}_{4n}}(m)$, and
$\mathrm{B}_{\mathrm{Dic}_{4n}}(m)$ all even integers for every $n \ge 3$ and $2 \le m \le 2n$? -/
@[expose] def ParityOfCountsQuestion : Prop :=
  ∀ n m : ℕ, 3 ≤ n → 2 ≤ m → m ≤ 2 * n →
    Even (Group.mulDominantCardCount (QuaternionGroup n) m) ∧
      Even (Group.divDominantCardCount (QuaternionGroup n) m) ∧
      Even (Group.mulDivBalancedCardCount (QuaternionGroup n) m)

/-- **Open conjecture** (Conjecture 6.1, `Main.tex:794-796`): for every integer $m \ge 2$, there
exists a positive integer $K_m$ such that for all $n \ge K_m$, $\mathrm{Dic}_{4n}$ has strictly
more MSTD subsets of size $m$ than MDTS subsets of size $m$. -/
@[expose] def AsymptoticDicyclicMSTDConjecture : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, K ≤ n →
    Group.divDominantCardCount (QuaternionGroup n) m <
      Group.mulDominantCardCount (QuaternionGroup n) m

/-- **Open conjecture** (Conjecture 6.2, `Main.tex:797-799`): for every integer $m \ge 2$, there
exists a positive integer $K_m$ such that for all $n \ge K_m$,
$\mathrm{S}_{\mathrm{Dic}_{4n}}(m) > 2^{m/2}$. -/
@[expose] def ExponentialMSTDLowerBoundConjecture : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, K ≤ n →
    (2 : ℝ) ^ ((m : ℝ) / 2) < (Group.mulDominantCardCount (QuaternionGroup n) m : ℝ)

/-- Definitional unfolding of `DivisibilityByFourQuestion`. -/
@[simp] theorem divisibilityByFourQuestion_iff :
    DivisibilityByFourQuestion ↔
      ∀ m : ℕ, 2 ≤ m → ∀ n : ℕ, 3 ≤ n → m ≤ 2 * n →
        4 ∣ Group.mulDominantCardCount (QuaternionGroup n) m := Iff.rfl

/-- Definitional unfolding of `DivisibilityByFourMulQuestion`. -/
@[simp] theorem divisibilityByFourMulQuestion_iff :
    DivisibilityByFourMulQuestion ↔
      ∀ n : ℕ, 3 ≤ n → ∀ m : ℕ, 2 ≤ m →
        4 * n ∣ Group.mulDominantCardCount (QuaternionGroup n) m := Iff.rfl

/-- Definitional unfolding of `ParityOfCountsQuestion`. -/
@[simp] theorem parityOfCountsQuestion_iff :
    ParityOfCountsQuestion ↔
      ∀ n m : ℕ, 3 ≤ n → 2 ≤ m → m ≤ 2 * n →
        Even (Group.mulDominantCardCount (QuaternionGroup n) m) ∧
          Even (Group.divDominantCardCount (QuaternionGroup n) m) ∧
          Even (Group.mulDivBalancedCardCount (QuaternionGroup n) m) := Iff.rfl

/-- Definitional unfolding of `AsymptoticDicyclicMSTDConjecture`. -/
@[simp] theorem asymptoticDicyclicMSTDConjecture_iff :
    AsymptoticDicyclicMSTDConjecture ↔
      ∀ m : ℕ, 2 ≤ m → ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, K ≤ n →
        Group.divDominantCardCount (QuaternionGroup n) m <
          Group.mulDominantCardCount (QuaternionGroup n) m := Iff.rfl

/-- Definitional unfolding of `ExponentialMSTDLowerBoundConjecture`. -/
@[simp] theorem exponentialMSTDLowerBoundConjecture_iff :
    ExponentialMSTDLowerBoundConjecture ↔
      ∀ m : ℕ, 2 ≤ m → ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, K ≤ n →
        (2 : ℝ) ^ ((m : ℝ) / 2) < (Group.mulDominantCardCount (QuaternionGroup n) m : ℝ) := Iff.rfl

end Papers.arxiv_2602_09073
