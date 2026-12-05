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
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Exact MSTD, MDTS, and Balanced Counts for Mixed and Reflection $3$-Element Subsets

This module proves Lemmas 1.5, 1.6, and 1.7 of Section 4 of
`Main.tex` (v1), determining the exact counts of MSTD
(`IsMulDominant`), MDTS (`IsDivDominant`), and balanced (`IsMulDivBalanced`) subsets of size $3$
in $\mathrm{Dic}_{4n} = \mathrm{QuaternionGroup}\; n$ for odd $n \ge 3$ across the mixed and
pure-reflection subset families `sizeThreeTypeB`, `sizeThreeTypeC`, and `sizeThreeTypeD`.

## Main declarations

* `Papers.arxiv_2602_09073.familyMulDominantCount_sizeThreeTypeB`,
  `Papers.arxiv_2602_09073.familyDivDominantCount_sizeThreeTypeB`,
  `Papers.arxiv_2602_09073.familyMulDivBalancedCount_sizeThreeTypeB`: Lemma 1.5
  (`\label{Lemma1.5}`), giving $\mathrm{S}_{\mathrm{Dic}_{4n}}(3, B) = 2n(n-1)(2n-5)$,
  $\mathrm{D}_{\mathrm{Dic}_{4n}}(3, B) = 2n(n-1)$, and
  $\mathrm{B}_{\mathrm{Dic}_{4n}}(3, B) = 2n(5n-4)$ for odd $n \ge 3$.
* `Papers.arxiv_2602_09073.familyMulDominantCount_sizeThreeTypeC`,
  `Papers.arxiv_2602_09073.familyDivDominantCount_sizeThreeTypeC`,
  `Papers.arxiv_2602_09073.familyMulDivBalancedCount_sizeThreeTypeC`: Lemma 1.6
  (`\label{Lemma1.6}`), giving $\mathrm{S}_{\mathrm{Dic}_{4n}}(3, C) = 2n(n-1)(2n-5)$,
  $\mathrm{D}_{\mathrm{Dic}_{4n}}(3, C) = 4n(n-1)$, and
  $\mathrm{B}_{\mathrm{Dic}_{4n}}(3, C) = 2n(4n-3)$ for odd $n \ge 3$.
* `Papers.arxiv_2602_09073.isMulDivBalanced_of_mem_sizeThreeTypeD`,
  `Papers.arxiv_2602_09073.familyMulDominantCount_sizeThreeTypeD`,
  `Papers.arxiv_2602_09073.familyDivDominantCount_sizeThreeTypeD`,
  `Papers.arxiv_2602_09073.familyMulDivBalancedCount_sizeThreeTypeD`,
  `Papers.arxiv_2602_09073.three_mul_familyMulDivBalancedCount_sizeThreeTypeD`,
  `Papers.arxiv_2602_09073.familyMulDivBalancedCount_sizeThreeTypeD_eq`: Lemma 1.7
  (`\label{Lemma1.7}`), proving that every subset in `sizeThreeTypeD` is balanced and hence
  $\mathrm{S}_{\mathrm{Dic}_{4n}}(3, D) = \mathrm{D}_{\mathrm{Dic}_{4n}}(3, D) = 0$ and
  $\mathrm{B}_{\mathrm{Dic}_{4n}}(3, D) = \binom{2n}{3} = \frac{2n(n-1)(2n-1)}{3}$.

## Source correspondence

Corresponds to `Main.tex` (v1, Section 4, lines 533–672).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_09073

open scoped Finset Pointwise

/-! ### 1. Modular Arithmetic in $\mathbb{Z}/2n\mathbb{Z}$ and Involution Pair Counting -/

private theorem two_mul_neZero (n : ℕ) [NeZero n] : NeZero (2 * n) :=
  ⟨Nat.ne_of_gt (Nat.mul_pos Nat.two_pos (NeZero.pos n))⟩

private theorem halfOrder_ne_zero {n : ℕ} [NeZero n] : (n : ZMod (2 * n)) ≠ 0 := by
  have : NeZero (2 * n) := two_mul_neZero n
  have hn_pos : 0 < n := NeZero.pos n
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
  omega

private theorem halfOrder_add_halfOrder (n : ℕ) :
    (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = 0 := by
  rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]

private theorem two_mul_halfOrder (n : ℕ) : 2 * (n : ZMod (2 * n)) = 0 := by
  have h2 : (2 : ZMod (2 * n)) = ((2 : ℕ) : ZMod (2 * n)) := rfl
  rw [h2, ← Nat.cast_mul, ZMod.natCast_self]

private theorem halfOrder_add_cancel {n : ℕ} (x : ZMod (2 * n)) :
    x + (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = x := by
  rw [add_assoc, halfOrder_add_halfOrder, add_zero]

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
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · by_cases hk1 : k = 1
        · exact Or.inr hk1
        · exfalso
          have hk2 : 2 ≤ k := by clear hk; omega
          have hle : 2 * n ≤ n * k :=
            (by ring : 2 * n = n * 2) ▸ Nat.mul_le_mul_left n hk2
          rw [← hk] at hle
          omega
    rcases hk01 with rfl | rfl
    · left
      exact ZMod.val_injective (2 * n) (by simpa using hk)
    · right
      exact ZMod.val_injective (2 * n)
        (by rw [hk, mul_one, ZMod.val_natCast_of_lt (by omega)])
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

private theorem card_two_mul_eq {n : ℕ} [NeZero n] (c : ZMod (2 * n)) :
    #((Finset.univ : Finset (ZMod (2 * n))).filter fun i ↦ 2 * i = c) =
      if ∃ i₀ : ZMod (2 * n), 2 * i₀ = c then 2 else 0 := by
  classical
  split_ifs with hex
  · obtain ⟨i₀, rfl⟩ := hex
    have hset : ((Finset.univ : Finset (ZMod (2 * n))).filter fun i ↦ 2 * i = 2 * i₀) =
        {i₀, i₀ + (n : ZMod (2 * n))} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      have hdiff : 2 * i = 2 * i₀ ↔ 2 * (i - i₀) = 0 :=
        ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
      rw [hdiff, two_mul_eq_zero_iff]
      constructor
      · rintro (h | h)
        · left; linear_combination h
        · right; linear_combination h
      · rintro (rfl | rfl)
        · left; ring
        · right; ring
    rw [hset]
    exact Finset.card_pair (fun h ↦ halfOrder_ne_zero (by linear_combination -h))
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    exact hex ⟨i, hi⟩

private theorem exists_two_mul_eq_or_add_halfOrder {n : ℕ} [NeZero n] (hodd : Odd n)
    (d : ZMod (2 * n)) :
    (∃ i₀ : ZMod (2 * n), 2 * i₀ = d) ∨
      (∃ i₁ : ZMod (2 * n), 2 * i₁ = d + (n : ZMod (2 * n))) := by
  have : NeZero (2 * n) := two_mul_neZero n
  rcases Nat.even_or_odd d.val with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    refine ⟨(k : ZMod (2 * n)), ?_⟩
    have hnat : 2 * k = d.val := by omega
    have hcast : ((2 * k : ℕ) : ZMod (2 * n)) = d := by
      rw [hnat, ZMod.natCast_zmod_val]
    simpa [Nat.cast_mul] using hcast
  · right
    rcases hodd with ⟨m, hm⟩
    refine ⟨((k + m + 1 : ℕ) : ZMod (2 * n)), ?_⟩
    have hnat : 2 * (k + m + 1) = d.val + n := by omega
    have hcast : ((2 * (k + m + 1) : ℕ) : ZMod (2 * n)) =
        d + (n : ZMod (2 * n)) := by
      rw [hnat, Nat.cast_add, ZMod.natCast_zmod_val]
    simpa [Nat.cast_mul] using hcast

private theorem card_two_mul_eq_add_halfOrder {n : ℕ} [NeZero n] (hodd : Odd n)
    (d : ZMod (2 * n)) :
    #((Finset.univ : Finset (ZMod (2 * n))).filter fun i ↦
        2 * i = d ∨ 2 * i = d + (n : ZMod (2 * n))) = 2 := by
  classical
  let F1 := (Finset.univ : Finset (ZMod (2 * n))).filter fun i ↦ 2 * i = d
  let F2 := (Finset.univ : Finset (ZMod (2 * n))).filter fun i ↦ 2 * i = d + (n : ZMod (2 * n))
  have hunion : ((Finset.univ : Finset (ZMod (2 * n))).filter fun i ↦
      2 * i = d ∨ 2 * i = d + (n : ZMod (2 * n))) = F1 ∪ F2 := by
    ext i
    simp [F1, F2]
  have hdisj : Disjoint F1 F2 := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact halfOrder_ne_zero (by linear_combination h1 - h2)
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  dsimp only [F1, F2]
  rw [card_two_mul_eq d, card_two_mul_eq (d + (n : ZMod (2 * n)))]
  rcases exists_two_mul_eq_or_add_halfOrder hodd d with ⟨i₀, hi₀⟩ | ⟨i₁, hi₁⟩
  · have hnot : ¬ ∃ i₁ : ZMod (2 * n), 2 * i₁ = d + (n : ZMod (2 * n)) := by
      rintro ⟨i₁, hi₁⟩
      exact two_mul_ne_halfOrder hodd (i₁ - i₀) (by linear_combination hi₁ - hi₀)
    simp only [hnot, ↓reduceIte, add_zero, ite_eq_left_iff, OfNat.zero_ne_ofNat, imp_false,
      not_not]
    exact ⟨i₀, hi₀⟩
  · have hnot : ¬ ∃ i₀ : ZMod (2 * n), 2 * i₀ = d := by
      rintro ⟨i₀, hi₀⟩
      exact two_mul_ne_halfOrder hodd (i₁ - i₀) (by linear_combination hi₁ - hi₀)
    simp only [hnot, ↓reduceIte, zero_add, ite_eq_left_iff, OfNat.zero_ne_ofNat, imp_false,
      not_not]
    exact ⟨i₁, hi₁⟩

private theorem card_image_pair_invol {α : Type*} [DecidableEq α] (U : Finset α) (f : α → α)
    (hf_mem : ∀ x ∈ U, f x ∈ U) (hf_inv : ∀ x ∈ U, f (f x) = x)
    (hf_ne : ∀ x ∈ U, f x ≠ x) :
    #(U.image fun x ↦ ({x, f x} : Finset α)) = #U / 2 := by
  let P := U.image fun x ↦ ({x, f x} : Finset α)
  have hfib : #U = ∑ E ∈ P, #(U.filter fun y ↦ ({y, f y} : Finset α) = E) :=
    Finset.card_eq_sum_card_fiberwise (f := fun x ↦ ({x, f x} : Finset α))
      (fun x hx ↦ Finset.mem_image_of_mem _ hx)
  have htwo : ∀ E ∈ P, #(U.filter fun y ↦ ({y, f y} : Finset α) = E) = 2 := by
    intro E hE
    rcases Finset.mem_image.mp hE with ⟨x, hx, rfl⟩
    have hset : (U.filter fun y ↦ ({y, f y} : Finset α) = {x, f x}) = {x, f x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hy⟩
        have hmem : y ∈ ({x, f x} : Finset α) := hy ▸ Finset.mem_insert_self y {f y}
        simpa using hmem
      · rintro (rfl | rfl)
        · exact ⟨hx, rfl⟩
        · exact ⟨hf_mem x hx, by rw [hf_inv x hx, Finset.pair_comm]⟩
    rw [hset]
    exact Finset.card_pair (hf_ne x hx).symm
  have hsum : #U = #P * 2 := by
    rw [hfib, Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul]
  rw [hsum, Nat.mul_div_cancel _ Nat.two_pos]

private theorem card_insert_three {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : #({a, b, c} : Finset α) = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

private theorem card_insert_four {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : #({a, b, c, d} : Finset α) = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]), card_insert_three hbc hbd hcd]

private theorem card_two_eq_pair {α : Type*} [DecidableEq α] {E : Finset α} {x y : α}
    (hcard : #E = 2) (hx : x ∈ E) (hy : y ∈ E) (hxy : x ≠ y) : E = {x, y} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact Finset.pair_comm y x
  · exact absurd rfl hxy

private theorem disjoint_rot_refl_image {n : ℕ} (A B : Finset (ZMod (2 * n))) :
    Disjoint (A.image (rot n)) (B.image (refl n)) := by
  rw [Finset.disjoint_left]
  rintro _ hgR hgF
  rcases Finset.mem_image.mp hgR with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp hgF with ⟨y, _, h⟩
  exact refl_ne_rot n y x h

/-! ### 2. Lemma 1.7: Pure-Reflection $3$-Element Subsets (`sizeThreeTypeD`) -/

/-- Every subset $D \in \mathcal{D}$ of three reflection elements $\{a^i b, a^j b, a^k b\}$ is
balanced (`Main.tex:661-672`, Lemma 1.7). -/
theorem isMulDivBalanced_of_mem_sizeThreeTypeD {n : ℕ} {S : Finset (QuaternionGroup n)}
    (hS : S ∈ sizeThreeTypeD n) : S.IsMulDivBalanced := by
  rw [sizeThreeTypeD_def, reflCoset_def] at hS
  have hsub : S ⊆ (Finset.range (2 * n)).image fun t ↦ refl n ((2 * 0 + t : ℕ) : ZMod (2 * n)) :=
    (Finset.mem_powersetCard.mp hS).1
  have hmul_eq : S * S = (S / S).image (rot n (n : ZMod (2 * n)) * ·) := by
    ext g
    simp only [Finset.mem_mul, Finset.mem_image, Finset.mem_div]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      rcases Finset.mem_image.mp (hsub hx) with ⟨ti, _, rfl⟩
      rcases Finset.mem_image.mp (hsub hy) with ⟨tj, _, rfl⟩
      refine ⟨refl n _ / refl n _, ⟨_, hx, _, hy, rfl⟩, ?_⟩
      rw [refl_mul_refl, refl_div_refl, rot_mul_rot]
      congr 1
      ring
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      rcases Finset.mem_image.mp (hsub hx) with ⟨ti, _, rfl⟩
      rcases Finset.mem_image.mp (hsub hy) with ⟨tj, _, rfl⟩
      refine ⟨_, hx, _, hy, ?_⟩
      rw [refl_mul_refl, refl_div_refl, rot_mul_rot]
      congr 1
      ring
  rw [Finset.isMulDivBalanced_iff, hmul_eq,
    Finset.card_image_of_injective _ (mul_right_injective (rot n (n : ZMod (2 * n))))]

/-- No subset in `sizeThreeTypeD n` is MSTD (`Main.tex:664`, Lemma 1.7). -/
theorem familyMulDominantCount_sizeThreeTypeD (n : ℕ) :
    familyMulDominantCount n 3 (sizeThreeTypeD n) = 0 := by
  rw [familyMulDominantCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro S hS ⟨_, hm⟩
  exact hm.not_isMulDivBalanced (isMulDivBalanced_of_mem_sizeThreeTypeD hS)

/-- No subset in `sizeThreeTypeD n` is MDTS (`Main.tex:664`, Lemma 1.7). -/
theorem familyDivDominantCount_sizeThreeTypeD (n : ℕ) :
    familyDivDominantCount n 3 (sizeThreeTypeD n) = 0 := by
  rw [familyDivDominantCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro S hS ⟨_, hd⟩
  exact hd.not_isMulDivBalanced (isMulDivBalanced_of_mem_sizeThreeTypeD hS)

/-- Every subset in `sizeThreeTypeD n` is balanced, giving $\binom{2n}{3}$ balanced sets
(`Main.tex:664`, Lemma 1.7). -/
theorem familyMulDivBalancedCount_sizeThreeTypeD (n : ℕ) [NeZero n] :
    familyMulDivBalancedCount n 3 (sizeThreeTypeD n) = (2 * n).choose 3 := by
  have hsum := familyCounts_sum_eq n 3 (sizeThreeTypeD n)
  rw [familyMulDominantCount_sizeThreeTypeD, familyDivDominantCount_sizeThreeTypeD,
    zero_add, zero_add] at hsum
  have hfilt : (sizeThreeTypeD n).filter (fun A ↦ #A = 3) = sizeThreeTypeD n := by
    rw [Finset.filter_eq_self]
    intro A hA
    rw [sizeThreeTypeD_def] at hA
    exact (Finset.mem_powersetCard.mp hA).2
  rw [hsum, hfilt, sizeThreeTypeD_def, Finset.card_powersetCard, card_reflCoset]

/-- Exact-divisibility companion for Lemma 1.7 (`\label{Lemma1.7}`):
$3\,\mathrm{B}_{\mathrm{Dic}_{4n}}(3, D) = 2n(n-1)(2n-1)$ (`Main.tex:664`). -/
theorem three_mul_familyMulDivBalancedCount_sizeThreeTypeD (n : ℕ) [NeZero n] :
    3 * familyMulDivBalancedCount n 3 (sizeThreeTypeD n) = 2 * n * (n - 1) * (2 * n - 1) := by
  have hn0 : n ≠ 0 := NeZero.ne n
  rw [familyMulDivBalancedCount_sizeThreeTypeD]
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose (2 * n) 3
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Nat.sub_zero, show Nat.factorial 3 = 2 * 3 by decide] at hdesc
  have h2 : 2 * (3 * (2 * n).choose 3) = 2 * (2 * n * (n - 1) * (2 * n - 1)) := by
    rw [← mul_assoc, ← hdesc]
    set m := n - 1
    have hn1 : n = m + 1 := by omega
    rw [hn1]
    simp only [show 2 * (m + 1) - 2 = 2 * m by omega,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    ring
  exact Nat.eq_of_mul_eq_mul_left Nat.two_pos h2

/-- Expanded binomial form $\frac{2n(n-1)(2n-1)}{3}$ of `familyMulDivBalancedCount_sizeThreeTypeD`
(`Main.tex:664`, Lemma 1.7). -/
theorem familyMulDivBalancedCount_sizeThreeTypeD_eq (n : ℕ) [NeZero n] :
    familyMulDivBalancedCount n 3 (sizeThreeTypeD n) = 2 * n * (n - 1) * (2 * n - 1) / 3 := by
  rw [← three_mul_familyMulDivBalancedCount_sizeThreeTypeD, Nat.mul_div_cancel_left _ (by norm_num)]

/-! ### 3. Lemma 1.5: Mixed $3$-Element Subsets $\{a^i, a^j, a^k b\}$ (`sizeThreeTypeB`) -/

private def mkTypeB (n : ℕ) (p : Finset (ZMod (2 * n)) × ZMod (2 * n)) :
    Finset (QuaternionGroup n) :=
  insert (refl n p.2) (p.1.image (rot n))

private theorem injective_mkTypeB (n : ℕ) : Function.Injective (mkTypeB n) := by
  rintro ⟨E1, k1⟩ ⟨E2, k2⟩ heq
  have hk : k1 = k2 := by
    have hmem : refl n k1 ∈ mkTypeB n (E2, k2) := heq ▸ Finset.mem_insert_self _ _
    simp only [mkTypeB, Finset.mem_insert, Finset.mem_image, refl_inj] at hmem
    rcases hmem with rfl | ⟨i, _, hi⟩
    · rfl
    · exact False.elim (rot_ne_refl n i k1 hi)
  subst hk
  have hE : E1 = E2 := by
    ext i
    have hmem : rot n i ∈ mkTypeB n (E1, k1) ↔ rot n i ∈ mkTypeB n (E2, k1) := by rw [heq]
    simp only [mkTypeB, Finset.mem_insert, Finset.mem_image, rot_inj, exists_eq_right,
      rot_ne_refl, false_or] at hmem
    exact hmem
  exact Prod.ext hE rfl

private theorem image_mkTypeB_eq (n : ℕ) [NeZero n] :
    (((Finset.univ : Finset (ZMod (2 * n))).powersetCard 2) ×ˢ
        (Finset.univ : Finset (ZMod (2 * n)))).image (mkTypeB n) = sizeThreeTypeB n := by
  ext S
  rw [sizeThreeTypeB_def]
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨⟨E, k⟩, hE, rfl⟩
    refine ⟨(E.image (rot n), refl n k), ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
    · intro g hg
      rcases Finset.mem_image.mp hg with ⟨i, _, rfl⟩
      exact mem_rotCoset_iff.mpr ⟨i, rfl⟩
    · rw [Finset.card_image_of_injective _ (rot_injective n), hE]
    · exact mem_reflCoset_iff.mpr ⟨k, rfl⟩
  · rintro ⟨⟨R, f⟩, ⟨⟨hRsub, hRcard⟩, hf⟩, rfl⟩
    obtain ⟨k, rfl⟩ := mem_reflCoset_iff.mp hf
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hRcard
    obtain ⟨i, rfl⟩ := mem_rotCoset_iff.mp (hRsub (Finset.mem_insert_self _ _))
    obtain ⟨j, rfl⟩ :=
      mem_rotCoset_iff.mp (hRsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hij : i ≠ j := fun h ↦ hxy (congrArg (rot n) h)
    refine ⟨({i, j}, k), Finset.card_pair hij, ?_⟩
    simp [mkTypeB, Finset.image_insert]

private theorem card_sizeThreeTypeB (n : ℕ) [NeZero n] :
    #(sizeThreeTypeB n) = (2 * n).choose 2 * (2 * n) := by
  have : NeZero (2 * n) := two_mul_neZero n
  rw [← image_mkTypeB_eq, Finset.card_image_of_injective _ (injective_mkTypeB n),
    Finset.card_product, Finset.card_powersetCard, Finset.card_univ, ZMod.card]

private theorem card_mkTypeB_mul_self (n : ℕ) (i j k : ZMod (2 * n)) :
    #(mkTypeB n ({i, j}, k) * mkTypeB n ({i, j}, k)) =
      #({2 * i, i + j, 2 * j, (n : ZMod (2 * n))} : Finset (ZMod (2 * n))) +
        #({i, j, -i, -j} : Finset (ZMod (2 * n))) := by
  let R := ({2 * i, i + j, 2 * j, (n : ZMod (2 * n))} : Finset (ZMod (2 * n))).image (rot n)
  let F := ({i + k, j + k, k - i, k - j} : Finset (ZMod (2 * n))).image (refl n)
  have hmul : mkTypeB n ({i, j}, k) * mkTypeB n ({i, j}, k) = R ∪ F := by
    ext g
    dsimp only [R, F]
    simp only [mkTypeB, Finset.image_insert, Finset.image_singleton, Finset.mem_mul,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
      exists_eq_or_imp, exists_eq_left, refl_mul_refl, refl_mul_rot, rot_mul_refl, rot_mul_rot,
      sub_self, zero_add, eq_comm]
    have h1 : i + j = j + i := add_comm i j
    have h2 : 2 * i = i + i := two_mul i
    have h3 : 2 * j = j + j := two_mul j
    rw [h1, h2, h3]
    tauto
  have hdisj : Disjoint R F := disjoint_rot_refl_image _ _
  have hshift : ({i + k, j + k, k - i, k - j} : Finset (ZMod (2 * n))) =
      ({i, j, -i, -j} : Finset (ZMod (2 * n))).image (· + k) := by
    simp only [Finset.image_insert, Finset.image_singleton, sub_eq_neg_add]
  rw [hmul, Finset.card_union_of_disjoint hdisj]
  dsimp only [R, F]
  rw [Finset.card_image_of_injective _ (rot_injective n),
    Finset.card_image_of_injective _ (refl_injective n), hshift,
    Finset.card_image_of_injective _ (add_left_injective k)]

private theorem card_mkTypeB_div_self (n : ℕ) (i j k : ZMod (2 * n)) :
    #(mkTypeB n ({i, j}, k) / mkTypeB n ({i, j}, k)) =
      #({0, i - j, j - i} : Finset (ZMod (2 * n))) +
        #({i + (n : ZMod (2 * n)), j + (n : ZMod (2 * n)), i, j} : Finset (ZMod (2 * n))) := by
  let R := ({0, i - j, j - i} : Finset (ZMod (2 * n))).image (rot n)
  let F := ({i + k + (n : ZMod (2 * n)), j + k + (n : ZMod (2 * n)), i + k, j + k} :
    Finset (ZMod (2 * n))).image (refl n)
  have hdiv : mkTypeB n ({i, j}, k) / mkTypeB n ({i, j}, k) = R ∪ F := by
    ext g
    dsimp only [R, F]
    simp only [mkTypeB, Finset.image_insert, Finset.image_singleton, Finset.mem_div,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
      exists_eq_or_imp, exists_eq_left, refl_div_refl, refl_div_rot, rot_div_refl, rot_div_rot,
      sub_self]
    have h1 : k + i = i + k := add_comm k i
    have h2 : k + j = j + k := add_comm k j
    rw [h1, h2]
    tauto
  have hdisj : Disjoint R F := disjoint_rot_refl_image _ _
  have hshift : ({i + k + (n : ZMod (2 * n)), j + k + (n : ZMod (2 * n)), i + k, j + k} :
      Finset (ZMod (2 * n))) =
      ({i + (n : ZMod (2 * n)), j + (n : ZMod (2 * n)), i, j} : Finset (ZMod (2 * n))).image
        (· + k) := by
    simp only [Finset.image_insert, Finset.image_singleton, add_right_comm]
  rw [hdiv, Finset.card_union_of_disjoint hdisj]
  dsimp only [R, F]
  rw [Finset.card_image_of_injective _ (rot_injective n),
    Finset.card_image_of_injective _ (refl_injective n), hshift,
    Finset.card_image_of_injective _ (add_left_injective k)]

private def isTypeBDivPair (n : ℕ) (E : Finset (ZMod (2 * n))) : Prop :=
  ∃ i j, i ≠ j ∧ E = {i, j} ∧ i + j = 0

private def isTypeBBalPair (n : ℕ) (E : Finset (ZMod (2 * n))) : Prop :=
  (0 : ZMod (2 * n)) ∈ E ∨ (n : ZMod (2 * n)) ∈ E ∨
    ∃ i j, i ≠ j ∧ E = {i, j} ∧ i + j = (n : ZMod (2 * n))

private noncomputable instance instDecidablePredIsTypeBDivPair (n : ℕ) :
    DecidablePred (isTypeBDivPair n) :=
  Classical.decPred _

private noncomputable instance instDecidablePredIsTypeBBalPair (n : ℕ) :
    DecidablePred (isTypeBBalPair n) :=
  Classical.decPred _

private theorem typeB_classification {n : ℕ} [NeZero n] (hodd : Odd n)
    {i j : ZMod (2 * n)} (hij : i ≠ j) (k : ZMod (2 * n)) :
    ((mkTypeB n ({i, j}, k)).IsDivDominant ↔ i + j = 0) ∧
      ((mkTypeB n ({i, j}, k)).IsMulDivBalanced ↔
        (0 : ZMod (2 * n)) ∈ ({i, j} : Finset (ZMod (2 * n))) ∨
          (n : ZMod (2 * n)) ∈ ({i, j} : Finset (ZMod (2 * n))) ∨
          i + j = (n : ZMod (2 * n))) := by
  rw [Finset.isDivDominant_iff, Finset.isMulDivBalanced_iff,
    card_mkTypeB_mul_self, card_mkTypeB_div_self]
  set N : ZMod (2 * n) := (n : ZMod (2 * n))
  have hNdef : N = (n : ZMod (2 * n)) := rfl
  have hN0 : N ≠ 0 := halfOrder_ne_zero
  have h2N : 2 * N = 0 := two_mul_halfOrder n
  have hN_add : ∀ x : ZMod (2 * n), x + N + N = x := halfOrder_add_cancel
  have h2_ne_N : ∀ x : ZMod (2 * n), 2 * x ≠ N := two_mul_ne_halfOrder hodd
  clear_value N
  by_cases hopp : j = i + N
  · subst hopp
    have hD1 : #({0, i - (i + N), i + N - i} : Finset (ZMod (2 * n))) = 2 := by
      have h1 : i - (i + N) = N := by linear_combination -h2N
      have h2 : i + N - i = N := by ring
      rw [h1, h2, Finset.insert_eq_of_mem (by simp : N ∈ ({N} : Finset (ZMod (2 * n))))]
      exact Finset.card_pair hN0.symm
    have hD2 : #({i + N, i + N + N, i, i + N} : Finset (ZMod (2 * n))) = 2 := by
      rw [hN_add, Finset.insert_eq_of_mem (by simp : i ∈ ({i, i + N} : Finset (ZMod (2 * n)))),
        Finset.insert_eq_of_mem (by simp : i + N ∈ ({i, i + N} : Finset (ZMod (2 * n))))]
      exact Finset.card_pair hij
    have hsum0 : i + (i + N) ≠ 0 := fun h ↦ h2_ne_N i (by linear_combination h - h2N)
    by_cases hi2 : 2 * i = 0
    · have hM1 : #({2 * i, i + (i + N), 2 * (i + N), N} : Finset (ZMod (2 * n))) = 2 := by
        have ha : i + (i + N) = N := by linear_combination hi2
        have hb : 2 * (i + N) = 0 := by linear_combination hi2 + h2N
        rw [hi2, ha, hb,
          Finset.insert_eq_of_mem (by simp : (0 : ZMod (2 * n)) ∈ ({N, 0, N} : Finset _)),
          Finset.insert_eq_of_mem (by simp : N ∈ ({0, N} : Finset _))]
        exact Finset.card_pair hN0.symm
      have hM2 : #({i, i + N, -i, -(i + N)} : Finset (ZMod (2 * n))) = 2 := by
        have ha : -i = i := by linear_combination -hi2
        have hb : -(i + N) = i + N := by linear_combination -hi2 - h2N
        rw [ha, hb,
          Finset.insert_eq_of_mem (by simp : i ∈ ({i + N, i, i + N} : Finset _)),
          Finset.insert_eq_of_mem (by simp : i + N ∈ ({i, i + N} : Finset _))]
        exact Finset.card_pair hij
      have hmem : (0 : ZMod (2 * n)) ∈ ({i, i + N} : Finset (ZMod (2 * n))) ∨
          N ∈ ({i, i + N} : Finset (ZMod (2 * n))) := by
        rcases (two_mul_eq_zero_iff i).mp hi2 with hi0 | hiN
        · left; simp [hi0]
        · right; simp [hiN, ← hNdef]
      rw [hM1, hM2, hD1, hD2]
      refine ⟨⟨by omega, fun h ↦ absurd h hsum0⟩, ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩⟩
      rcases hmem with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have hsumN : i + (i + N) ≠ N := fun h ↦ hi2 (by linear_combination h)
      have hM1 : #({2 * i, i + (i + N), 2 * (i + N), N} : Finset (ZMod (2 * n))) = 3 := by
        have ha : i + (i + N) = 2 * i + N := by ring
        have hb : 2 * (i + N) = 2 * i := by linear_combination h2N
        rw [ha, hb, Finset.insert_eq_of_mem (by simp : 2 * i ∈ ({2 * i + N, 2 * i, N} : Finset _))]
        exact card_insert_three (fun h ↦ hN0 (by linear_combination h))
          (fun h ↦ hi2 (by linear_combination h)) (h2_ne_N i)
      have hM2 : #({i, i + N, -i, -(i + N)} : Finset (ZMod (2 * n))) = 4 :=
        card_insert_four hij (fun h ↦ hi2 (by linear_combination h))
          (fun h ↦ h2_ne_N i (by linear_combination h - h2N))
          (fun h ↦ h2_ne_N i (by linear_combination h - h2N))
          (fun h ↦ hi2 (by linear_combination h - h2N))
          (fun h ↦ hij (by linear_combination -h))
      have hnotmem : ¬ ((0 : ZMod (2 * n)) ∈ ({i, i + N} : Finset (ZMod (2 * n))) ∨
          N ∈ ({i, i + N} : Finset (ZMod (2 * n))) ∨ i + (i + N) = N) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨⟨fun h ↦ hi2 (by linear_combination -2 * h),
          fun h ↦ hi2 (by linear_combination -2 * h - h2N)⟩,
          ⟨fun h ↦ hi2 (by linear_combination -2 * h + h2N),
          fun h ↦ hi2 (by linear_combination -2 * h)⟩, hsumN⟩
      rw [hM1, hM2, hD1, hD2]
      exact ⟨⟨by omega, fun h ↦ absurd h hsum0⟩, ⟨by omega, fun h ↦ absurd h hnotmem⟩⟩
  · have hD1 : #({0, i - j, j - i} : Finset (ZMod (2 * n))) = 3 := by
      refine card_insert_three (fun h ↦ hij (by linear_combination -h))
        (fun h ↦ hij (by linear_combination h)) (fun h ↦ ?_)
      rcases (two_mul_eq_zero_iff (i - j)).mp (by linear_combination h) with h0 | hN
      · exact hij (by linear_combination h0)
      · exact hopp (by linear_combination -hN - h2N + hNdef)
    have hD2 : #({i + N, j + N, i, j} : Finset (ZMod (2 * n))) = 4 :=
      card_insert_four (fun h ↦ hij (by linear_combination h))
        (fun h ↦ hN0 (by linear_combination h))
        (fun h ↦ hopp (by linear_combination -h))
        (fun h ↦ hopp (by linear_combination h - h2N))
        (fun h ↦ hN0 (by linear_combination h)) hij
    have h12 : 2 * i ≠ i + j := fun h ↦ hij (by linear_combination h)
    have h13 : 2 * i ≠ 2 * j := by
      intro h
      rcases (two_mul_eq_zero_iff (i - j)).mp (by linear_combination h) with h0 | hN
      · exact hij (by linear_combination h0)
      · exact hopp (by linear_combination -hN - h2N + hNdef)
    have h14 : 2 * i ≠ N := h2_ne_N i
    have h23 : i + j ≠ 2 * j := fun h ↦ hij (by linear_combination h)
    have h34 : 2 * j ≠ N := h2_ne_N j
    by_cases hsum0 : i + j = 0
    · have hM1 : #({2 * i, i + j, 2 * j, N} : Finset (ZMod (2 * n))) = 4 :=
        card_insert_four h12 h13 h14 h23 (fun h ↦ hN0 (by linear_combination -h + hsum0)) h34
      have hM2 : #({i, j, -i, -j} : Finset (ZMod (2 * n))) = 2 := by
        have ha : -i = j := by linear_combination -hsum0
        have hb : -j = i := by linear_combination -hsum0
        rw [ha, hb, Finset.insert_eq_of_mem (by simp : i ∈ ({j, j, i} : Finset _)),
          Finset.insert_eq_of_mem (by simp : j ∈ ({j, i} : Finset _))]
        exact Finset.card_pair hij.symm
      have hnotmem : ¬ ((0 : ZMod (2 * n)) ∈ ({i, j} : Finset (ZMod (2 * n))) ∨
          N ∈ ({i, j} : Finset (ZMod (2 * n))) ∨ i + j = N) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨⟨fun h ↦ hij (by linear_combination -2 * h - hsum0),
          fun h ↦ hij (by linear_combination 2 * h + hsum0)⟩,
          ⟨fun h ↦ hij (by linear_combination -hsum0 - 2 * h + h2N),
          fun h ↦ hij (by linear_combination hsum0 + 2 * h - h2N)⟩,
          fun h ↦ hN0 (by linear_combination -h + hsum0)⟩
      rw [hM1, hM2, hD1, hD2]
      exact ⟨⟨fun _ ↦ hsum0, fun _ ↦ by omega⟩, ⟨by omega, fun h ↦ absurd h hnotmem⟩⟩
    · have h_in_nj : i ≠ -j := fun h ↦ hsum0 (by linear_combination h)
      have h_jn_ni : j ≠ -i := fun h ↦ hsum0 (by linear_combination h)
      have h_ni_nj : -i ≠ -j := fun h ↦ hij (by linear_combination -h)
      by_cases hi0 : 2 * i = 0
      · have hj0 : 2 * j ≠ 0 := by
          intro hj0
          rcases (two_mul_eq_zero_iff i).mp hi0 with hi | hiN <;>
            rcases (two_mul_eq_zero_iff j).mp hj0 with hj | hjN
          · exact hij (hi.trans hj.symm)
          · exact hopp (by rw [hi, hjN, zero_add, hNdef])
          · exact hopp (by rw [hiN, hj, ← hNdef]; linear_combination -h2N)
          · exact hij (hiN.trans hjN.symm)
        have hM1 : #({2 * i, i + j, 2 * j, N} : Finset (ZMod (2 * n))) = 4 :=
          card_insert_four h12 h13 h14 h23
            (fun h ↦ hj0 (by linear_combination 2 * h - hi0 + h2N)) h34
        have hM2 : #({i, j, -i, -j} : Finset (ZMod (2 * n))) = 3 := by
          have ha : -i = i := by linear_combination -hi0
          rw [ha, Finset.insert_eq_of_mem (by simp : i ∈ ({j, i, -j} : Finset _))]
          exact card_insert_three hij.symm (fun h ↦ hj0 (by linear_combination h)) h_in_nj
        have hmem : (0 : ZMod (2 * n)) ∈ ({i, j} : Finset (ZMod (2 * n))) ∨
            N ∈ ({i, j} : Finset (ZMod (2 * n))) := by
          rcases (two_mul_eq_zero_iff i).mp hi0 with hi | hiN
          · left; simp [hi]
          · right; simp [hiN, ← hNdef]
        rw [hM1, hM2, hD1, hD2]
        refine ⟨⟨by omega, fun h ↦ absurd h hsum0⟩, ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩⟩
        rcases hmem with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · by_cases hj0 : 2 * j = 0
        · have hM1 : #({2 * i, i + j, 2 * j, N} : Finset (ZMod (2 * n))) = 4 :=
            card_insert_four h12 h13 h14 h23
              (fun h ↦ hi0 (by linear_combination 2 * h - hj0 + h2N)) h34
          have hM2 : #({i, j, -i, -j} : Finset (ZMod (2 * n))) = 3 := by
            have ha : -j = j := by linear_combination -hj0
            rw [ha, Finset.insert_eq_of_mem (by simp : j ∈ ({-i, j} : Finset _))]
            exact card_insert_three (fun h ↦ hi0 (by linear_combination h)) hij h_jn_ni.symm
          have hmem : (0 : ZMod (2 * n)) ∈ ({i, j} : Finset (ZMod (2 * n))) ∨
              N ∈ ({i, j} : Finset (ZMod (2 * n))) := by
            rcases (two_mul_eq_zero_iff j).mp hj0 with hj | hjN
            · left; simp [hj]
            · right; simp [hjN, ← hNdef]
          rw [hM1, hM2, hD1, hD2]
          refine ⟨⟨by omega, fun h ↦ absurd h hsum0⟩, ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩⟩
          rcases hmem with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · have hM2 : #({i, j, -i, -j} : Finset (ZMod (2 * n))) = 4 :=
            card_insert_four hij (fun h ↦ hi0 (by linear_combination h)) h_in_nj
              h_jn_ni (fun h ↦ hj0 (by linear_combination h)) h_ni_nj
          have hnot0N : (0 : ZMod (2 * n)) ∉ ({i, j} : Finset (ZMod (2 * n))) ∧
              N ∉ ({i, j} : Finset (ZMod (2 * n))) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨⟨fun h ↦ hi0 (by linear_combination -2 * h),
              fun h ↦ hj0 (by linear_combination -2 * h)⟩,
              ⟨fun h ↦ hi0 (by linear_combination -2 * h + h2N),
                fun h ↦ hj0 (by linear_combination -2 * h + h2N)⟩⟩
          by_cases hsumN : i + j = N
          · have hM1 : #({2 * i, i + j, 2 * j, N} : Finset (ZMod (2 * n))) = 3 := by
              rw [hsumN, Finset.insert_eq_of_mem (by simp : N ∈ ({2 * j, N} : Finset _))]
              exact card_insert_three h13 h14 h34
            rw [hM1, hM2, hD1, hD2]
            exact ⟨⟨by omega, fun h ↦ absurd h hsum0⟩,
              ⟨fun _ ↦ Or.inr (Or.inr hsumN), fun _ ↦ rfl⟩⟩
          · have hM1 : #({2 * i, i + j, 2 * j, N} : Finset (ZMod (2 * n))) = 4 :=
              card_insert_four h12 h13 h14 h23 hsumN h34
            rw [hM1, hM2, hD1, hD2]
            exact ⟨⟨by omega, fun h ↦ absurd h hsum0⟩,
              ⟨by omega, fun h ↦ absurd h
                (not_or.mpr ⟨hnot0N.1, not_or.mpr ⟨hnot0N.2, hsumN⟩⟩)⟩⟩

private theorem card_filter_isTypeBDivPair {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    #(((Finset.univ : Finset (ZMod (2 * n))).powersetCard 2).filter
        (isTypeBDivPair n)) = n - 1 := by
  classical
  have : NeZero (2 * n) := two_mul_neZero n
  set N : ZMod (2 * n) := (n : ZMod (2 * n))
  have hN0 : N ≠ 0 := halfOrder_ne_zero
  have h2N : 2 * N = 0 := two_mul_halfOrder n
  have h2_eq_0 : ∀ x : ZMod (2 * n), 2 * x = 0 ↔ x = 0 ∨ x = N := two_mul_eq_zero_iff
  clear_value N
  let U := (Finset.univ : Finset (ZMod (2 * n))) \ {0, N}
  have hU_card : #U = 2 * n - 2 := by
    have hsub : ({0, N} : Finset (ZMod (2 * n))) ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, ZMod.card,
      Finset.card_pair hN0.symm]
  have hf_mem : ∀ x ∈ U, -x ∈ U := by
    intro x hx
    simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hx ⊢
    exact ⟨fun h ↦ hx.1 (by linear_combination -h),
      fun h ↦ hx.2 (by linear_combination -h - h2N)⟩
  have hf_ne : ∀ x ∈ U, -x ≠ x := by
    intro x hx h
    simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hx
    rcases (h2_eq_0 x).mp (by linear_combination -h) with h0 | hN
    · exact hx.1 h0
    · exact hx.2 hN
  have heq : ((Finset.univ : Finset (ZMod (2 * n))).powersetCard 2).filter (isTypeBDivPair n) =
      U.image fun x ↦ ({x, -x} : Finset (ZMod (2 * n))) := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_image, isTypeBDivPair]
    constructor
    · rintro ⟨_, i, j, hij, rfl, hsum⟩
      have hj : j = -i := by linear_combination hsum
      subst hj
      refine ⟨i, ?_, rfl⟩
      simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hij (by simp [h]),
        fun h ↦ hij (by linear_combination 2 * h + h2N)⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Finset.card_pair (hf_ne x hx).symm, x, -x, (hf_ne x hx).symm, rfl, add_neg_cancel x⟩
  rw [heq, card_image_pair_invol U (fun x ↦ -x) hf_mem (fun x _ ↦ neg_neg x) hf_ne, hU_card]
  omega

private theorem card_filter_isTypeBBalPair {n : ℕ} [NeZero n] (hodd : Odd n) (hn : 3 ≤ n) :
    #(((Finset.univ : Finset (ZMod (2 * n))).powersetCard 2).filter (isTypeBBalPair n)) =
      5 * n - 4 := by
  classical
  have : NeZero (2 * n) := two_mul_neZero n
  set N : ZMod (2 * n) := (n : ZMod (2 * n))
  have hN0 : N ≠ 0 := halfOrder_ne_zero
  have h2N : 2 * N = 0 := two_mul_halfOrder n
  have h2_ne_N : ∀ x : ZMod (2 * n), 2 * x ≠ N := two_mul_ne_halfOrder hodd
  have hbal_iff : ∀ E : Finset (ZMod (2 * n)), isTypeBBalPair n E ↔
      (0 : ZMod (2 * n)) ∈ E ∨ N ∈ E ∨ ∃ i j, i ≠ j ∧ E = {i, j} ∧ i + j = N := fun _ ↦ Iff.rfl
  clear_value N
  let U := (Finset.univ : Finset (ZMod (2 * n))) \ {0, N}
  have hU_card : #U = 2 * n - 2 := by
    have hsub : ({0, N} : Finset (ZMod (2 * n))) ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, ZMod.card,
      Finset.card_pair hN0.symm]
  let P0N : Finset (Finset (ZMod (2 * n))) := {{0, N}}
  let P0 : Finset (Finset (ZMod (2 * n))) := U.image fun x ↦ ({0, x} : Finset (ZMod (2 * n)))
  let PN : Finset (Finset (ZMod (2 * n))) := U.image fun x ↦ ({N, x} : Finset (ZMod (2 * n)))
  let PS : Finset (Finset (ZMod (2 * n))) := U.image fun x ↦ ({x, N - x} : Finset (ZMod (2 * n)))
  have hU_ne0 : ∀ x ∈ U, x ≠ 0 := by
    intro x hx
    simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hx
    exact hx.1
  have hU_neN : ∀ x ∈ U, x ≠ N := by
    intro x hx
    simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hx
    exact hx.2
  have hf_mem : ∀ x ∈ U, N - x ∈ U := by
    intro x hx
    simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hx ⊢
    refine ⟨fun h ↦ hx.2 (by linear_combination -h), fun h ↦ hx.1 (by linear_combination -h)⟩
  have hf_ne : ∀ x ∈ U, N - x ≠ x := fun x _ h ↦ h2_ne_N x (by linear_combination -h)
  have hunion : ((Finset.univ : Finset (ZMod (2 * n))).powersetCard 2).filter (isTypeBBalPair n) =
      ((P0N ∪ P0) ∪ PN) ∪ PS := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, hbal_iff,
      Finset.mem_union, P0N, P0, PN, PS, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨hcard, h0 | hN | ⟨i, j, hij, rfl, hsum⟩⟩
      · by_cases hN : N ∈ E
        · exact Or.inl (Or.inl (Or.inl (card_two_eq_pair hcard h0 hN hN0.symm)))
        · left; left; right
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
          simp only [Finset.mem_insert, Finset.mem_singleton] at h0 hN ⊢
          rcases h0 with rfl | rfl
          · refine ⟨b, ?_, rfl⟩
            simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, not_or]
            exact ⟨hab.symm, fun h ↦ hN (Or.inr h.symm)⟩
          · refine ⟨a, ?_, (Finset.pair_comm a 0).symm⟩
            simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, not_or]
            exact ⟨hab, fun h ↦ hN (Or.inl h.symm)⟩
      · by_cases h0 : (0 : ZMod (2 * n)) ∈ E
        · exact Or.inl (Or.inl (Or.inl (card_two_eq_pair hcard h0 hN hN0.symm)))
        · left; right
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
          simp only [Finset.mem_insert, Finset.mem_singleton] at h0 hN ⊢
          rcases hN with rfl | rfl
          · refine ⟨b, ?_, rfl⟩
            simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ h0 (Or.inr h.symm), hab.symm⟩
          · refine ⟨a, ?_, (Finset.pair_comm a N).symm⟩
            simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ h0 (Or.inl h.symm), hab⟩
      · by_cases hi0 : i = 0
        · subst hi0
          have hjN : j = N := by linear_combination hsum
          subst hjN
          exact Or.inl (Or.inl (Or.inl rfl))
        · by_cases hiN : i = N
          · rw [hiN] at hsum ⊢
            have hj0 : j = 0 := by linear_combination hsum
            subst hj0
            exact Or.inl (Or.inl (Or.inl (Finset.pair_comm N 0)))
          · right
            have hj : j = N - i := by linear_combination hsum
            subst hj
            refine ⟨i, ?_, rfl⟩
            simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, not_or]
            exact ⟨hi0, hiN⟩
    · rintro (((rfl | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
      · exact ⟨Finset.card_pair hN0.symm, Or.inl (by simp)⟩
      · exact ⟨Finset.card_pair (hU_ne0 x hx).symm, Or.inl (by simp)⟩
      · exact ⟨Finset.card_pair (hU_neN x hx).symm, Or.inr (Or.inl (by simp))⟩
      · exact ⟨Finset.card_pair (hf_ne x hx).symm,
          Or.inr (Or.inr ⟨x, N - x, (hf_ne x hx).symm, rfl, add_sub_cancel x N⟩)⟩
  have hd1 : Disjoint P0N P0 := Finset.disjoint_left.mpr fun E h1 h2 ↦ by
    rcases Finset.mem_image.mp h2 with ⟨x, hx, rfl⟩
    have hmem : N ∈ ({0, x} : Finset (ZMod (2 * n))) := (Finset.mem_singleton.mp h1) ▸ by simp
    rcases Finset.mem_insert.mp hmem with h | h
    · exact hN0 h
    · exact hU_neN x hx (Finset.mem_singleton.mp h).symm
  have hd2 : Disjoint (P0N ∪ P0) PN := Finset.disjoint_left.mpr fun E h1 h2 ↦ by
    rcases Finset.mem_image.mp h2 with ⟨x, hx, rfl⟩
    have h0mem : (0 : ZMod (2 * n)) ∈ ({N, x} : Finset (ZMod (2 * n))) := by
      rcases Finset.mem_union.mp h1 with h1a | h1b
      · exact (Finset.mem_singleton.mp h1a) ▸ by simp
      · rcases Finset.mem_image.mp h1b with ⟨y, _, hy⟩; exact hy ▸ by simp
    rcases Finset.mem_insert.mp h0mem with h | h
    · exact hN0 h.symm
    · exact hU_ne0 x hx (Finset.mem_singleton.mp h).symm
  have hd3 : Disjoint ((P0N ∪ P0) ∪ PN) PS := Finset.disjoint_left.mpr fun E h1 h2 ↦ by
    rcases Finset.mem_image.mp h2 with ⟨x, hx, rfl⟩
    have hsub : ({x, N - x} : Finset (ZMod (2 * n))) ⊆ U := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hx
      · rw [Finset.mem_singleton.mp hz']; exact hf_mem x hx
    simp only [Finset.mem_union] at h1
    rcases h1 with (h1a | h1b) | h1c
    · exact hU_ne0 0 (hsub ((Finset.mem_singleton.mp h1a) ▸ by simp)) rfl
    · rcases Finset.mem_image.mp h1b with ⟨y, _, hy⟩
      exact hU_ne0 0 (hsub (hy ▸ by simp)) rfl
    · rcases Finset.mem_image.mp h1c with ⟨y, _, hy⟩
      exact hU_neN N (hsub (hy ▸ by simp)) rfl
  have hP0_card : #P0 = #U := Finset.card_image_of_injOn fun x hx y hy h ↦ by
    rcases Finset.mem_insert.mp (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x)) with
      hx0 | hxy
    · exact False.elim (hU_ne0 x hx hx0)
    · exact Finset.mem_singleton.mp hxy
  have hPN_card : #PN = #U := Finset.card_image_of_injOn fun x hx y hy h ↦ by
    rcases Finset.mem_insert.mp (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x)) with
      hxN | hxy
    · exact False.elim (hU_neN x hx hxN)
    · exact Finset.mem_singleton.mp hxy
  rw [hunion, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1, Finset.card_singleton, hP0_card, hPN_card,
    card_image_pair_invol U (fun x ↦ N - x) hf_mem (fun x _ ↦ sub_sub_cancel N x) hf_ne, hU_card]
  omega

private theorem card_mkTypeB_pair {n : ℕ} {i j : ZMod (2 * n)} (hij : i ≠ j) (k : ZMod (2 * n)) :
    #(mkTypeB n ({i, j}, k)) = 3 := by
  rw [mkTypeB, Finset.card_insert_of_notMem (by simp [refl_ne_rot]),
    Finset.card_image_of_injective _ (rot_injective n), Finset.card_pair hij]

/-- Lemma 1.5 (`\label{Lemma1.5}`, MDTS count): for odd $n \ge 3$,
$\mathrm{D}_{\mathrm{Dic}_{4n}}(3, B) = 2n(n-1)$ (`Main.tex:536`). -/
theorem familyDivDominantCount_sizeThreeTypeB (n : ℕ) [NeZero n] (hodd : Odd n) (hn : 3 ≤ n) :
    familyDivDominantCount n 3 (sizeThreeTypeB n) = 2 * n * (n - 1) := by
  classical
  have : NeZero (2 * n) := two_mul_neZero n
  let P2 := (Finset.univ : Finset (ZMod (2 * n))).powersetCard 2
  let U := (Finset.univ : Finset (ZMod (2 * n)))
  rw [familyDivDominantCount_def, ← image_mkTypeB_eq,
    Finset.filter_image, Finset.card_image_of_injOn (injective_mkTypeB n).injOn]
  have hfilt : (P2 ×ˢ U).filter (fun p ↦ #(mkTypeB n p) = 3 ∧ (mkTypeB n p).IsDivDominant) =
      (P2.filter (isTypeBDivPair n)) ×ˢ U := by
    ext ⟨E, k⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Finset.mem_univ, and_true, P2, U]
    constructor
    · rintro ⟨hE, _, hdiv⟩
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hE
      exact ⟨Finset.card_pair hij, i, j, hij, rfl, (typeB_classification hodd hij k).1.mp hdiv⟩
    · rintro ⟨_, i, j, hij, rfl, hsum⟩
      exact ⟨Finset.card_pair hij, card_mkTypeB_pair hij k,
        (typeB_classification hodd hij k).1.mpr hsum⟩
  rw [hfilt, Finset.card_product, card_filter_isTypeBDivPair hn, Finset.card_univ, ZMod.card]
  ring

/-- Lemma 1.5 (`\label{Lemma1.5}`, balanced count): for odd $n \ge 3$,
$\mathrm{B}_{\mathrm{Dic}_{4n}}(3, B) = 2n(5n-4)$ (`Main.tex:536`). -/
theorem familyMulDivBalancedCount_sizeThreeTypeB (n : ℕ) [NeZero n] (hodd : Odd n) (hn : 3 ≤ n) :
    familyMulDivBalancedCount n 3 (sizeThreeTypeB n) = 2 * n * (5 * n - 4) := by
  classical
  have : NeZero (2 * n) := two_mul_neZero n
  let P2 := (Finset.univ : Finset (ZMod (2 * n))).powersetCard 2
  let U := (Finset.univ : Finset (ZMod (2 * n)))
  rw [familyMulDivBalancedCount_def, ← image_mkTypeB_eq,
    Finset.filter_image, Finset.card_image_of_injOn (injective_mkTypeB n).injOn]
  have hfilt : (P2 ×ˢ U).filter (fun p ↦ #(mkTypeB n p) = 3 ∧ (mkTypeB n p).IsMulDivBalanced) =
      (P2.filter (isTypeBBalPair n)) ×ˢ U := by
    ext ⟨E, k⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Finset.mem_univ, and_true, P2, U]
    constructor
    · rintro ⟨hE, _, hbal⟩
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hE
      refine ⟨Finset.card_pair hij, ?_⟩
      rcases (typeB_classification hodd hij k).2.mp hbal with h0 | hN | hsum
      · exact Or.inl h0
      · exact Or.inr (Or.inl hN)
      · exact Or.inr (Or.inr ⟨i, j, hij, rfl, hsum⟩)
    · rintro ⟨hE, hbal⟩
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hE
      refine ⟨Finset.card_pair hij, card_mkTypeB_pair hij k,
        (typeB_classification hodd hij k).2.mpr ?_⟩
      rcases hbal with h0 | hN | ⟨a, b, hab, heq, hsum⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl hN)
      · right; right
        have ha : a ∈ ({i, j} : Finset (ZMod (2 * n))) := heq ▸ by simp
        have hb : b ∈ ({i, j} : Finset (ZMod (2 * n))) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact hsum
        · linear_combination hsum
        · exact absurd rfl hab
  rw [hfilt, Finset.card_product, card_filter_isTypeBBalPair hodd hn, Finset.card_univ, ZMod.card]
  ring

private theorem two_mul_choose_two (n : ℕ) : 2 * n * (2 * n - 1) / 2 = n * (2 * n - 1) := by
  have : 2 * n * (2 * n - 1) = (n * (2 * n - 1)) * 2 := by ring
  rw [this, Nat.mul_div_cancel _ Nat.two_pos]

/-- Lemma 1.5 (`\label{Lemma1.5}`, MSTD count): for odd $n \ge 3$,
$\mathrm{S}_{\mathrm{Dic}_{4n}}(3, B) = 2n(n-1)(2n-5)$ (`Main.tex:536`). -/
theorem familyMulDominantCount_sizeThreeTypeB (n : ℕ) [NeZero n] (hodd : Odd n) (hn : 3 ≤ n) :
    familyMulDominantCount n 3 (sizeThreeTypeB n) = 2 * n * (n - 1) * (2 * n - 5) := by
  have hsum := familyCounts_sum_eq n 3 (sizeThreeTypeB n)
  rw [familyDivDominantCount_sizeThreeTypeB n hodd hn,
    familyMulDivBalancedCount_sizeThreeTypeB n hodd hn] at hsum
  have hfilt : (sizeThreeTypeB n).filter (fun A ↦ #A = 3) = sizeThreeTypeB n := by
    rw [Finset.filter_eq_self]
    intro A hA
    rw [sizeThreeTypeB_def] at hA
    rcases Finset.mem_image.mp hA with ⟨⟨R, f⟩, hp, rfl⟩
    rw [Finset.mem_product, Finset.mem_powersetCard] at hp
    rw [Finset.card_insert_of_notMem (fun h ↦
      Finset.disjoint_left.mp (disjoint_rotCoset_reflCoset n 0) (hp.1.1 h) hp.2), hp.1.2]
  rw [hfilt, card_sizeThreeTypeB, Nat.choose_two_right, two_mul_choose_two] at hsum
  set m := n - 3
  have hn0 : n = m + 3 := by omega
  rw [hn0] at hsum ⊢
  simp only [show m + 3 - 1 = m + 2 by omega, show 2 * (m + 3) - 1 = 2 * m + 5 by omega,
    show 2 * (m + 3) - 5 = 2 * m + 1 by omega, show 5 * (m + 3) - 4 = 5 * m + 11 by omega]
    at hsum ⊢
  linarith [show 2 * (m + 3) * (m + 2) * (2 * m + 1) + 2 * (m + 3) * (m + 2) +
    2 * (m + 3) * (5 * m + 11) = (m + 3) * (2 * m + 5) * (2 * (m + 3)) by ring]

/-! ### 4. Lemma 1.6: Mixed $3$-Element Subsets $\{a^i, a^j b, a^k b\}$ (`sizeThreeTypeC`) -/

private def mkTypeC (n : ℕ) (p : ZMod (2 * n) × Finset (ZMod (2 * n))) :
    Finset (QuaternionGroup n) :=
  insert (rot n p.1) (p.2.image (refl n))

private theorem card_mkTypeC_pair {n : ℕ} (i : ZMod (2 * n)) {j k : ZMod (2 * n)} (hjk : j ≠ k) :
    #(mkTypeC n (i, {j, k})) = 3 := by
  rw [mkTypeC, Finset.card_insert_of_notMem (by simp [rot_ne_refl]),
    Finset.card_image_of_injective _ (refl_injective n), Finset.card_pair hjk]

private theorem injective_mkTypeC (n : ℕ) : Function.Injective (mkTypeC n) := by
  rintro ⟨i1, E1⟩ ⟨i2, E2⟩ heq
  have hi : i1 = i2 := by
    have hmem : rot n i1 ∈ mkTypeC n (i2, E2) := heq ▸ Finset.mem_insert_self _ _
    simp only [mkTypeC, Finset.mem_insert, Finset.mem_image, rot_inj] at hmem
    rcases hmem with rfl | ⟨j, _, hj⟩
    · rfl
    · exact False.elim (refl_ne_rot n j i1 hj)
  subst hi
  have hE : E1 = E2 := by
    ext j
    have hmem : refl n j ∈ mkTypeC n (i1, E1) ↔ refl n j ∈ mkTypeC n (i1, E2) := by rw [heq]
    simp only [mkTypeC, Finset.mem_insert, Finset.mem_image, refl_inj, exists_eq_right,
      refl_ne_rot, false_or] at hmem
    exact hmem
  exact Prod.ext rfl hE

private theorem image_mkTypeC_eq (n : ℕ) [NeZero n] :
    ((Finset.univ : Finset (ZMod (2 * n))) ×ˢ
        ((Finset.univ : Finset (ZMod (2 * n))).powersetCard 2)).image (mkTypeC n) =
      sizeThreeTypeC n := by
  ext S
  rw [sizeThreeTypeC_def]
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, Finset.mem_univ]
  constructor
  · rintro ⟨⟨i, E⟩, hE, rfl⟩
    refine ⟨(rot n i, E.image (refl n)), ⟨?_, ?_, ?_⟩, rfl⟩
    · exact mem_rotCoset_iff.mpr ⟨i, rfl⟩
    · intro g hg
      rcases Finset.mem_image.mp hg with ⟨j, _, rfl⟩
      exact mem_reflCoset_iff.mpr ⟨j, rfl⟩
    · rw [Finset.card_image_of_injective _ (refl_injective n), hE]
  · rintro ⟨⟨r, F⟩, ⟨hr, hFsub, hFcard⟩, rfl⟩
    obtain ⟨i, rfl⟩ := mem_rotCoset_iff.mp hr
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hFcard
    obtain ⟨j, rfl⟩ := mem_reflCoset_iff.mp (hFsub (Finset.mem_insert_self _ _))
    obtain ⟨k, rfl⟩ :=
      mem_reflCoset_iff.mp (hFsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hjk : j ≠ k := fun h ↦ hxy (congrArg (refl n) h)
    refine ⟨(i, {j, k}), Finset.card_pair hjk, ?_⟩
    simp [mkTypeC, Finset.image_insert]

private theorem card_sizeThreeTypeC (n : ℕ) [NeZero n] :
    #(sizeThreeTypeC n) = (2 * n) * (2 * n).choose 2 := by
  have : NeZero (2 * n) := two_mul_neZero n
  rw [← image_mkTypeC_eq, Finset.card_image_of_injective _ (injective_mkTypeC n),
    Finset.card_product, Finset.card_powersetCard, Finset.card_univ, ZMod.card]

private theorem card_mkTypeC_mul_self (n : ℕ) (i j k : ZMod (2 * n)) :
    #(mkTypeC n (i, {j, k}) * mkTypeC n (i, {j, k})) =
      #({2 * i, (n : ZMod (2 * n)), j - k + (n : ZMod (2 * n)), k - j + (n : ZMod (2 * n))} :
        Finset (ZMod (2 * n))) +
        #({i + j, i + k, j - i, k - i} : Finset (ZMod (2 * n))) := by
  let R := ({2 * i, (n : ZMod (2 * n)), j - k + (n : ZMod (2 * n)), k - j + (n : ZMod (2 * n))} :
    Finset (ZMod (2 * n))).image (rot n)
  let F := ({i + j, i + k, j - i, k - i} : Finset (ZMod (2 * n))).image (refl n)
  have hmul : mkTypeC n (i, {j, k}) * mkTypeC n (i, {j, k}) = R ∪ F := by
    ext g
    dsimp only [R, F]
    simp only [mkTypeC, Finset.image_insert, Finset.image_singleton, Finset.mem_mul,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
      exists_eq_or_imp, exists_eq_left, refl_mul_refl, refl_mul_rot, rot_mul_refl, rot_mul_rot,
      sub_self, zero_add]
    have h1 : 2 * i = i + i := two_mul i
    rw [h1]
    tauto
  have hdisj : Disjoint R F := disjoint_rot_refl_image _ _
  rw [hmul, Finset.card_union_of_disjoint hdisj]
  dsimp only [R, F]
  rw [Finset.card_image_of_injective _ (rot_injective n),
    Finset.card_image_of_injective _ (refl_injective n)]

private theorem card_mkTypeC_div_self (n : ℕ) (i j k : ZMod (2 * n)) :
    #(mkTypeC n (i, {j, k}) / mkTypeC n (i, {j, k})) =
      #({0, j - k, k - j} : Finset (ZMod (2 * n))) +
        #({j + (n : ZMod (2 * n)), k + (n : ZMod (2 * n)), j, k} : Finset (ZMod (2 * n))) := by
  let R := ({0, j - k, k - j} : Finset (ZMod (2 * n))).image (rot n)
  let F := ({i + j + (n : ZMod (2 * n)), i + k + (n : ZMod (2 * n)), j + i, k + i} :
    Finset (ZMod (2 * n))).image (refl n)
  have hdiv : mkTypeC n (i, {j, k}) / mkTypeC n (i, {j, k}) = R ∪ F := by
    ext g
    dsimp only [R, F]
    simp only [mkTypeC, Finset.image_insert, Finset.image_singleton, Finset.mem_div,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
      exists_eq_or_imp, exists_eq_left, refl_div_refl, refl_div_rot, rot_div_refl, rot_div_rot,
      sub_self]
    tauto
  have hdisj : Disjoint R F := disjoint_rot_refl_image _ _
  have hshift : ({i + j + (n : ZMod (2 * n)), i + k + (n : ZMod (2 * n)), j + i, k + i} :
      Finset (ZMod (2 * n))) =
      ({j + (n : ZMod (2 * n)), k + (n : ZMod (2 * n)), j, k} : Finset (ZMod (2 * n))).image
        (· + i) := by
    simp only [Finset.image_insert, Finset.image_singleton, add_right_comm, add_comm i]
  rw [hdiv, Finset.card_union_of_disjoint hdisj]
  dsimp only [R, F]
  rw [Finset.card_image_of_injective _ (rot_injective n),
    Finset.card_image_of_injective _ (refl_injective n), hshift,
    Finset.card_image_of_injective _ (add_left_injective i)]

private theorem typeC_opp_classification {n : ℕ} [NeZero n] (hodd : Odd n)
    (i j : ZMod (2 * n)) :
    ¬ (mkTypeC n (i, {j, j + (n : ZMod (2 * n))})).IsDivDominant ∧
      ((mkTypeC n (i, {j, j + (n : ZMod (2 * n))})).IsMulDivBalanced ↔ 2 * i = 0) := by
  rw [Finset.isDivDominant_iff, Finset.isMulDivBalanced_iff,
    card_mkTypeC_mul_self, card_mkTypeC_div_self]
  set N : ZMod (2 * n) := (n : ZMod (2 * n))
  have hN0 : N ≠ 0 := halfOrder_ne_zero
  have h2N : 2 * N = 0 := two_mul_halfOrder n
  have hN_add : ∀ x : ZMod (2 * n), x + N + N = x := halfOrder_add_cancel
  have h2_ne_N : ∀ x : ZMod (2 * n), 2 * x ≠ N := two_mul_ne_halfOrder hodd
  clear_value N
  have hD1 : #({0, j - (j + N), j + N - j} : Finset (ZMod (2 * n))) = 2 := by
    have ha : j - (j + N) = N := by linear_combination -h2N
    have hb : j + N - j = N := by ring
    rw [ha, hb, Finset.insert_eq_of_mem (by simp : N ∈ ({N} : Finset (ZMod (2 * n))))]
    exact Finset.card_pair hN0.symm
  have hD2 : #({j + N, j + N + N, j, j + N} : Finset (ZMod (2 * n))) = 2 := by
    rw [hN_add, Finset.insert_eq_of_mem (by simp : j ∈ ({j, j + N} : Finset (ZMod (2 * n)))),
      Finset.insert_eq_of_mem (by simp : j + N ∈ ({j, j + N} : Finset (ZMod (2 * n))))]
    exact Finset.card_pair (fun h ↦ hN0 (by linear_combination -h))
  have hR_eq : ({2 * i, N, j - (j + N) + N, j + N - j + N} : Finset (ZMod (2 * n))) =
      {2 * i, 0, N} := by
    have ha : j - (j + N) + N = 0 := by ring
    have hb : j + N - j + N = 0 := by linear_combination h2N
    rw [ha, hb, Finset.insert_eq_of_mem (by simp : (0 : ZMod (2 * n)) ∈ ({0} : Finset _))]
    ext z
    simp [or_comm]
  rw [hR_eq, hD1, hD2]
  by_cases hi2 : 2 * i = 0
  · have hR2 : #({2 * i, 0, N} : Finset (ZMod (2 * n))) = 2 := by
      rw [hi2, Finset.insert_eq_of_mem (by simp : (0 : ZMod (2 * n)) ∈ ({0, N} : Finset _))]
      exact Finset.card_pair hN0.symm
    have hF2 : #({i + j, i + (j + N), j - i, j + N - i} : Finset (ZMod (2 * n))) = 2 := by
      have ha : i + (j + N) = i + j + N := by ring
      have hb : j - i = i + j := by linear_combination -hi2
      have hc : j + N - i = i + j + N := by linear_combination -hi2
      rw [ha, hb, hc,
        Finset.insert_eq_of_mem (by simp : i + j ∈ ({i + j + N, i + j, i + j + N} : Finset _)),
        Finset.insert_eq_of_mem (by simp : i + j + N ∈ ({i + j, i + j + N} : Finset _))]
      exact Finset.card_pair (fun h ↦ hN0 (by linear_combination -h))
    rw [hR2, hF2]
    exact ⟨by omega, iff_of_true rfl hi2⟩
  · have hR3 : #({2 * i, 0, N} : Finset (ZMod (2 * n))) = 3 :=
      card_insert_three hi2 (h2_ne_N i) hN0.symm
    have hF4 : #({i + j, i + (j + N), j - i, j + N - i} : Finset (ZMod (2 * n))) = 4 :=
      card_insert_four (fun h ↦ hN0 (by linear_combination -h))
        (fun h ↦ hi2 (by linear_combination h))
        (fun h ↦ h2_ne_N i (by linear_combination h))
        (fun h ↦ h2_ne_N i (by linear_combination h - h2N))
        (fun h ↦ hi2 (by linear_combination h))
        (fun h ↦ hN0 (by linear_combination -h))
    rw [hR3, hF4]
    exact ⟨by omega, iff_of_false (by omega) hi2⟩

private theorem typeC_nonopp_classification {n : ℕ} [NeZero n] (hodd : Odd n)
    {i j k : ZMod (2 * n)} (hjk : j ≠ k) (hnopp : k ≠ j + (n : ZMod (2 * n))) :
    ((mkTypeC n (i, {j, k})).IsDivDominant ↔ 2 * i = 0) ∧
      ((mkTypeC n (i, {j, k})).IsMulDivBalanced ↔
        (2 * i = j - k ∨ 2 * i = j - k + (n : ZMod (2 * n))) ∨
          (2 * i = k - j ∨ 2 * i = k - j + (n : ZMod (2 * n)))) := by
  rw [Finset.isDivDominant_iff, Finset.isMulDivBalanced_iff,
    card_mkTypeC_mul_self, card_mkTypeC_div_self]
  set N : ZMod (2 * n) := (n : ZMod (2 * n))
  have hN0 : N ≠ 0 := halfOrder_ne_zero
  have h2N : 2 * N = 0 := two_mul_halfOrder n
  have h2_ne_N : ∀ x : ZMod (2 * n), 2 * x ≠ N := two_mul_ne_halfOrder hodd
  have h2_eq_0 : ∀ x : ZMod (2 * n), 2 * x = 0 ↔ x = 0 ∨ x = N := two_mul_eq_zero_iff
  clear_value N
  have h2jk_ne : 2 * (j - k) ≠ 0 := by
    intro h
    rcases (h2_eq_0 (j - k)).mp h with h0 | hN
    · exact hjk (by linear_combination h0)
    · exact hnopp (by linear_combination -hN - h2N)
  have hD1 : #({0, j - k, k - j} : Finset (ZMod (2 * n))) = 3 :=
    card_insert_three (fun h ↦ hjk (by linear_combination -h))
      (fun h ↦ hjk (by linear_combination h))
      (fun h ↦ h2jk_ne (by linear_combination h))
  have hD2 : #({j + N, k + N, j, k} : Finset (ZMod (2 * n))) = 4 :=
    card_insert_four (fun h ↦ hjk (by linear_combination h))
      (fun h ↦ hN0 (by linear_combination h))
      (fun h ↦ hnopp (by linear_combination -h))
      (fun h ↦ hnopp (by linear_combination h - h2N))
      (fun h ↦ hN0 (by linear_combination h)) hjk
  have hR23 : N ≠ j - k + N := fun h ↦ hjk (by linear_combination -h)
  have hR24 : N ≠ k - j + N := fun h ↦ hjk (by linear_combination h)
  have hR34 : j - k + N ≠ k - j + N := fun h ↦ h2jk_ne (by linear_combination h)
  by_cases hi2 : 2 * i = 0
  · have hR4 : #({2 * i, N, j - k + N, k - j + N} : Finset (ZMod (2 * n))) = 4 :=
      card_insert_four (fun h ↦ hN0 (by linear_combination -h + hi2))
        (fun h ↦ hnopp (by linear_combination h - hi2))
        (fun h ↦ hnopp (by linear_combination -h + hi2 - h2N)) hR23 hR24 hR34
    have hF2 : #({i + j, i + k, j - i, k - i} : Finset (ZMod (2 * n))) = 2 := by
      have ha : j - i = i + j := by linear_combination -hi2
      have hb : k - i = i + k := by linear_combination -hi2
      rw [ha, hb,
        Finset.insert_eq_of_mem (by simp : i + j ∈ ({i + k, i + j, i + k} : Finset _)),
        Finset.insert_eq_of_mem (by simp : i + k ∈ ({i + j, i + k} : Finset _))]
      exact Finset.card_pair (fun h ↦ hjk (by linear_combination h))
    have hnot_bal : ¬ ((2 * i = j - k ∨ 2 * i = j - k + N) ∨
        (2 * i = k - j ∨ 2 * i = k - j + N)) := by
      simp only [not_or]
      exact ⟨⟨fun h ↦ hjk (by linear_combination -h + hi2),
        fun h ↦ hnopp (by linear_combination h - hi2)⟩,
        ⟨fun h ↦ hjk (by linear_combination h - hi2),
        fun h ↦ hnopp (by linear_combination -h + hi2 - h2N)⟩⟩
    rw [hR4, hF2, hD1, hD2]
    exact ⟨⟨fun _ ↦ hi2, fun _ ↦ by omega⟩, ⟨by omega, fun h ↦ absurd h hnot_bal⟩⟩
  · have hF12 : i + j ≠ i + k := fun h ↦ hjk (by linear_combination h)
    have hF13 : i + j ≠ j - i := fun h ↦ hi2 (by linear_combination h)
    have hF24 : i + k ≠ k - i := fun h ↦ hi2 (by linear_combination h)
    have hF34 : j - i ≠ k - i := fun h ↦ hjk (by linear_combination h)
    by_cases hFcoll : 2 * i = j - k ∨ 2 * i = k - j
    · have hR4 : #({2 * i, N, j - k + N, k - j + N} : Finset (ZMod (2 * n))) = 4 := by
        refine card_insert_four (h2_ne_N i) (fun h ↦ ?_) (fun h ↦ ?_) hR23 hR24 hR34
        · rcases hFcoll with hc | hc
          · exact hN0 (by linear_combination -h + hc)
          · exact h2_ne_N (j - k) (by linear_combination -h + hc - h2N)
        · rcases hFcoll with hc | hc
          · exact h2_ne_N (j - k) (by linear_combination h - hc)
          · exact hN0 (by linear_combination -h + hc)
      have hF3 : #({i + j, i + k, j - i, k - i} : Finset (ZMod (2 * n))) = 3 := by
        rcases hFcoll with hc | hc
        · have ha : i + k = j - i := by linear_combination hc
          rw [ha, Finset.insert_eq_of_mem (by simp : j - i ∈ ({j - i, k - i} : Finset _))]
          refine card_insert_three hF13 (fun h ↦ ?_) hF34
          have h2i' : 2 * i = k - j := by linear_combination h
          exact h2jk_ne (by linear_combination -hc + h2i')
        · have ha : i + j = k - i := by linear_combination hc
          rw [ha, Finset.insert_eq_of_mem (by simp : k - i ∈ ({i + k, j - i, k - i} : Finset _))]
          refine card_insert_three (fun h ↦ ?_) hF24 hF34
          have h2i' : 2 * i = j - k := by linear_combination h
          exact h2jk_ne (by linear_combination -h2i' + hc)
      have hbal : (2 * i = j - k ∨ 2 * i = j - k + N) ∨
          (2 * i = k - j ∨ 2 * i = k - j + N) := by
        rcases hFcoll with hc | hc
        · exact Or.inl (Or.inl hc)
        · exact Or.inr (Or.inl hc)
      rw [hR4, hF3, hD1, hD2]
      exact ⟨⟨by omega, fun h ↦ absurd h hi2⟩, ⟨fun _ ↦ hbal, fun _ ↦ rfl⟩⟩
    · have hF4 : #({i + j, i + k, j - i, k - i} : Finset (ZMod (2 * n))) = 4 :=
        card_insert_four hF12 hF13
          (fun h ↦ hFcoll (Or.inr (by linear_combination h)))
          (fun h ↦ hFcoll (Or.inl (by linear_combination h))) hF24 hF34
      by_cases hRcoll : 2 * i = j - k + N ∨ 2 * i = k - j + N
      · have hR3 : #({2 * i, N, j - k + N, k - j + N} : Finset (ZMod (2 * n))) = 3 := by
          rcases hRcoll with hc | hc
          · rw [hc, Finset.insert_eq_of_mem (by simp : j - k + N ∈ {N, j - k + N, k - j + N})]
            exact card_insert_three hR23 hR24 hR34
          · rw [hc, Finset.insert_eq_of_mem (by simp : k - j + N ∈ {N, j - k + N, k - j + N})]
            exact card_insert_three hR23 hR24 hR34
        have hbal : (2 * i = j - k ∨ 2 * i = j - k + N) ∨
            (2 * i = k - j ∨ 2 * i = k - j + N) := by
          rcases hRcoll with hc | hc
          · exact Or.inl (Or.inr hc)
          · exact Or.inr (Or.inr hc)
        rw [hR3, hF4, hD1, hD2]
        exact ⟨⟨by omega, fun h ↦ absurd h hi2⟩, ⟨fun _ ↦ hbal, fun _ ↦ rfl⟩⟩
      · have hR4 : #({2 * i, N, j - k + N, k - j + N} : Finset (ZMod (2 * n))) = 4 :=
          card_insert_four (h2_ne_N i)
            (fun h ↦ hRcoll (Or.inl h)) (fun h ↦ hRcoll (Or.inr h)) hR23 hR24 hR34
        have hnot_bal : ¬ ((2 * i = j - k ∨ 2 * i = j - k + N) ∨
            (2 * i = k - j ∨ 2 * i = k - j + N)) := by
          simp only [not_or]
          exact ⟨⟨fun h ↦ hFcoll (Or.inl h), fun h ↦ hRcoll (Or.inl h)⟩,
            ⟨fun h ↦ hFcoll (Or.inr h), fun h ↦ hRcoll (Or.inr h)⟩⟩
        rw [hR4, hF4, hD1, hD2]
        exact ⟨⟨by omega, fun h ↦ absurd h hi2⟩, ⟨by omega, fun h ↦ absurd h hnot_bal⟩⟩

private def isTypeCOppPair (n : ℕ) (E : Finset (ZMod (2 * n))) : Prop :=
  ∃ j, E = {j, j + (n : ZMod (2 * n))}

private noncomputable instance instDecidablePredIsTypeCOppPair (n : ℕ) :
    DecidablePred (isTypeCOppPair n) :=
  Classical.decPred _

private theorem card_filter_isTypeCOppPair (n : ℕ) [NeZero n] :
    #(((Finset.univ : Finset (ZMod (2 * n))).powersetCard 2).filter (isTypeCOppPair n)) = n := by
  classical
  have : NeZero (2 * n) := two_mul_neZero n
  let U := (Finset.univ : Finset (ZMod (2 * n)))
  let N : ZMod (2 * n) := (n : ZMod (2 * n))
  have hf_ne : ∀ x ∈ U, x + N ≠ x := fun x _ h ↦
    halfOrder_ne_zero (by linear_combination h)
  have heq : ((Finset.univ : Finset (ZMod (2 * n))).powersetCard 2).filter (isTypeCOppPair n) =
      U.image fun x ↦ ({x, x + N} : Finset (ZMod (2 * n))) := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_image, isTypeCOppPair]
    constructor
    · rintro ⟨_, j, rfl⟩
      exact ⟨j, Finset.mem_univ j, rfl⟩
    · rintro ⟨x, _, rfl⟩
      exact ⟨Finset.card_pair (hf_ne x (Finset.mem_univ x)).symm, x, rfl⟩
  rw [heq, card_image_pair_invol U (fun x ↦ x + N) (fun x _ ↦ Finset.mem_univ _)
    (fun x _ ↦ halfOrder_add_cancel x) hf_ne, Finset.card_univ, ZMod.card]
  exact Nat.mul_div_cancel_left n Nat.two_pos

private theorem card_filter_not_isTypeCOppPair (n : ℕ) [NeZero n] :
    #(((Finset.univ : Finset (ZMod (2 * n))).powersetCard 2).filter
        (fun E ↦ ¬ isTypeCOppPair n E)) = 2 * n * (n - 1) := by
  classical
  have : NeZero (2 * n) := two_mul_neZero n
  have hn0 : n ≠ 0 := NeZero.ne n
  let P2 := (Finset.univ : Finset (ZMod (2 * n))).powersetCard 2
  have hsum := Finset.sum_filter_add_sum_filter_not P2 (isTypeCOppPair n) (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hP2 : #P2 = (2 * n).choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, ZMod.card]
  rw [card_filter_isTypeCOppPair, hP2, Nat.choose_two_right, two_mul_choose_two] at hsum
  have h2n : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
  rw [h2n] at hsum
  linarith [show n + 2 * n * (n - 1) = n * (2 * (n - 1) + 1) by ring]

/-- Lemma 1.6 (`\label{Lemma1.6}`, MDTS count): for odd $n \ge 3$,
$\mathrm{D}_{\mathrm{Dic}_{4n}}(3, C) = 4n(n-1)$ (`Main.tex:656`). -/
theorem familyDivDominantCount_sizeThreeTypeC (n : ℕ) [NeZero n] (hodd : Odd n) :
    familyDivDominantCount n 3 (sizeThreeTypeC n) = 4 * n * (n - 1) := by
  classical
  have : NeZero (2 * n) := two_mul_neZero n
  let U := (Finset.univ : Finset (ZMod (2 * n)))
  let P2 := (Finset.univ : Finset (ZMod (2 * n))).powersetCard 2
  rw [familyDivDominantCount_def, ← image_mkTypeC_eq,
    Finset.filter_image, Finset.card_image_of_injOn (injective_mkTypeC n).injOn,
    Finset.card_filter, Finset.sum_product_right]
  have hfib : ∀ E ∈ P2,
      (∑ i ∈ U, if #(mkTypeC n (i, E)) = 3 ∧ (mkTypeC n (i, E)).IsDivDominant then 1 else 0) =
        if isTypeCOppPair n E then 0 else 2 := by
    intro E hE
    obtain ⟨j, k, hjk, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hE).2
    split_ifs with hopp
    · rcases hopp with ⟨j0, heq⟩
      have h1 : j0 ∈ ({j, k} : Finset (ZMod (2 * n))) := heq ▸ by simp
      have h2 : j0 + (n : ZMod (2 * n)) ∈ ({j, k} : Finset (ZMod (2 * n))) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      apply Finset.sum_eq_zero
      intro i _
      rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · exact False.elim (halfOrder_ne_zero (by linear_combination h))
      · subst h; simp [(typeC_opp_classification hodd i j0).1]
      · subst h; rw [Finset.pair_comm]; simp [(typeC_opp_classification hodd i j0).1]
      · exact False.elim (halfOrder_ne_zero (by linear_combination h))
    · have hnopp : k ≠ j + (n : ZMod (2 * n)) := fun h ↦ hopp ⟨j, by rw [h]⟩
      have hsum_eq :
          (∑ i ∈ U, if #(mkTypeC n (i, {j, k})) = 3 ∧
              (mkTypeC n (i, {j, k})).IsDivDominant then 1 else 0) =
            #(U.filter fun i ↦ 2 * i = 0) := by
        rw [Finset.card_filter]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp [card_mkTypeC_pair i hjk, (typeC_nonopp_classification hodd hjk hnopp (i := i)).1]
      rw [hsum_eq, card_two_mul_eq 0]
      simp [show ∃ i₀ : ZMod (2 * n), 2 * i₀ = 0 from ⟨0, by ring⟩]
  rw [Finset.sum_congr rfl hfib, ← Finset.sum_filter_add_sum_filter_not P2 (isTypeCOppPair n)]
  have h1 : (∑ E ∈ P2.filter (isTypeCOppPair n), if isTypeCOppPair n E then 0 else 2) = 0 :=
    Finset.sum_eq_zero fun E hE ↦ by simp [(Finset.mem_filter.mp hE).2]
  have h2 : (∑ E ∈ P2.filter (fun E ↦ ¬ isTypeCOppPair n E),
      if isTypeCOppPair n E then 0 else 2) =
      #(P2.filter (fun E ↦ ¬ isTypeCOppPair n E)) * 2 := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ 2) fun E hE ↦ by simp [(Finset.mem_filter.mp hE).2],
      Finset.sum_const, smul_eq_mul]
  rw [h1, h2, zero_add, card_filter_not_isTypeCOppPair]
  ring

/-- Lemma 1.6 (`\label{Lemma1.6}`, balanced count): for odd $n \ge 3$,
$\mathrm{B}_{\mathrm{Dic}_{4n}}(3, C) = 2n(4n-3)$ (`Main.tex:656`). -/
theorem familyMulDivBalancedCount_sizeThreeTypeC (n : ℕ) [NeZero n] (hodd : Odd n) (hn : 3 ≤ n) :
    familyMulDivBalancedCount n 3 (sizeThreeTypeC n) = 2 * n * (4 * n - 3) := by
  classical
  have : NeZero (2 * n) := two_mul_neZero n
  let U := (Finset.univ : Finset (ZMod (2 * n)))
  let P2 := (Finset.univ : Finset (ZMod (2 * n))).powersetCard 2
  rw [familyMulDivBalancedCount_def, ← image_mkTypeC_eq,
    Finset.filter_image, Finset.card_image_of_injOn (injective_mkTypeC n).injOn,
    Finset.card_filter, Finset.sum_product_right]
  have hfib : ∀ E ∈ P2,
      (∑ i ∈ U, if #(mkTypeC n (i, E)) = 3 ∧
          (mkTypeC n (i, E)).IsMulDivBalanced then 1 else 0) =
        if isTypeCOppPair n E then 2 else 4 := by
    intro E hE
    obtain ⟨j, k, hjk, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hE).2
    split_ifs with hopp
    · rcases hopp with ⟨j0, heq⟩
      have h1 : j0 ∈ ({j, k} : Finset (ZMod (2 * n))) := heq ▸ by simp
      have h2 : j0 + (n : ZMod (2 * n)) ∈ ({j, k} : Finset (ZMod (2 * n))) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have hsum_eq :
          (∑ i ∈ U, if #(mkTypeC n (i, {j, k})) = 3 ∧
              (mkTypeC n (i, {j, k})).IsMulDivBalanced then 1 else 0) =
            #(U.filter fun i ↦ 2 * i = 0) := by
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl
        intro i _
        rcases h1 with rfl | rfl <;> rcases h2 with h | h
        · exact False.elim (halfOrder_ne_zero (by linear_combination h))
        · subst h; simp [card_mkTypeC_pair i hjk, (typeC_opp_classification hodd i j0).2]
        · subst h
          rw [Finset.pair_comm]
          simp [card_mkTypeC_pair i hjk.symm, (typeC_opp_classification hodd i j0).2]
        · exact False.elim (halfOrder_ne_zero (by linear_combination h))
      rw [hsum_eq, card_two_mul_eq 0]
      simp [show ∃ i₀ : ZMod (2 * n), 2 * i₀ = 0 from ⟨0, by ring⟩]
    · have hnopp : k ≠ j + (n : ZMod (2 * n)) := fun h ↦ hopp ⟨j, by rw [h]⟩
      let S1 := U.filter fun i ↦ 2 * i = j - k ∨ 2 * i = j - k + (n : ZMod (2 * n))
      let S2 := U.filter fun i ↦ 2 * i = k - j ∨ 2 * i = k - j + (n : ZMod (2 * n))
      have hsum_eq :
          (∑ i ∈ U, if #(mkTypeC n (i, {j, k})) = 3 ∧
              (mkTypeC n (i, {j, k})).IsMulDivBalanced then 1 else 0) =
            #(S1 ∪ S2) := by
        have hS : S1 ∪ S2 = U.filter fun i ↦
            (2 * i = j - k ∨ 2 * i = j - k + (n : ZMod (2 * n))) ∨
              (2 * i = k - j ∨ 2 * i = k - j + (n : ZMod (2 * n))) := by
          ext i
          simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
          tauto
        rw [hS, Finset.card_filter]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp [card_mkTypeC_pair i hjk, (typeC_nonopp_classification hodd hjk hnopp (i := i)).2]
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_filter]
        intro i _ h1 h2
        rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
        · have h2jk : 2 * (j - k) = 0 := by linear_combination -h1a + h2a
          rcases (two_mul_eq_zero_iff (j - k)).mp h2jk with h0 | hN
          · exact hjk (by linear_combination h0)
          · exact hnopp (by linear_combination -hN - two_mul_halfOrder n)
        · exact two_mul_ne_halfOrder hodd (j - k) (by linear_combination -h1a + h2b)
        · exact two_mul_ne_halfOrder hodd (j - k)
            (by linear_combination -h1b + h2a - two_mul_halfOrder n)
        · have h2jk : 2 * (j - k) = 0 := by linear_combination -h1b + h2b
          rcases (two_mul_eq_zero_iff (j - k)).mp h2jk with h0 | hN
          · exact hjk (by linear_combination h0)
          · exact hnopp (by linear_combination -hN - two_mul_halfOrder n)
      rw [hsum_eq, Finset.card_union_of_disjoint hdisj,
        card_two_mul_eq_add_halfOrder hodd (j - k),
        card_two_mul_eq_add_halfOrder hodd (k - j)]
  rw [Finset.sum_congr rfl hfib, ← Finset.sum_filter_add_sum_filter_not P2 (isTypeCOppPair n)]
  have h1 : (∑ E ∈ P2.filter (isTypeCOppPair n), if isTypeCOppPair n E then 2 else 4) =
      #(P2.filter (isTypeCOppPair n)) * 2 := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ 2) fun E hE ↦ by simp [(Finset.mem_filter.mp hE).2],
      Finset.sum_const, smul_eq_mul]
  have h2 : (∑ E ∈ P2.filter (fun E ↦ ¬ isTypeCOppPair n E),
      if isTypeCOppPair n E then 2 else 4) =
      #(P2.filter (fun E ↦ ¬ isTypeCOppPair n E)) * 4 := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ 4) fun E hE ↦ by simp [(Finset.mem_filter.mp hE).2],
      Finset.sum_const, smul_eq_mul]
  rw [h1, h2, card_filter_isTypeCOppPair, card_filter_not_isTypeCOppPair]
  have h4n : 4 * n - 3 = 4 * (n - 3) + 9 := by omega
  have hn1 : n - 1 = (n - 3) + 2 := by omega
  rw [h4n, hn1]
  ring

/-- Lemma 1.6 (`\label{Lemma1.6}`, MSTD count): for odd $n \ge 3$,
$\mathrm{S}_{\mathrm{Dic}_{4n}}(3, C) = 2n(n-1)(2n-5)$ (`Main.tex:656`). -/
theorem familyMulDominantCount_sizeThreeTypeC (n : ℕ) [NeZero n] (hodd : Odd n) (hn : 3 ≤ n) :
    familyMulDominantCount n 3 (sizeThreeTypeC n) = 2 * n * (n - 1) * (2 * n - 5) := by
  have hsum := familyCounts_sum_eq n 3 (sizeThreeTypeC n)
  rw [familyDivDominantCount_sizeThreeTypeC n hodd,
    familyMulDivBalancedCount_sizeThreeTypeC n hodd hn] at hsum
  have hfilt : (sizeThreeTypeC n).filter (fun A ↦ #A = 3) = sizeThreeTypeC n := by
    rw [Finset.filter_eq_self]
    intro A hA
    rw [sizeThreeTypeC_def] at hA
    rcases Finset.mem_image.mp hA with ⟨⟨r, F⟩, hp, rfl⟩
    rw [Finset.mem_product, Finset.mem_powersetCard] at hp
    rw [Finset.card_insert_of_notMem (fun h ↦
      Finset.disjoint_left.mp (disjoint_rotCoset_reflCoset n 0) hp.1 (hp.2.1 h)), hp.2.2]
  rw [hfilt, card_sizeThreeTypeC, Nat.choose_two_right, two_mul_choose_two] at hsum
  set m := n - 3
  have hn0 : n = m + 3 := by omega
  rw [hn0] at hsum ⊢
  simp only [show m + 3 - 1 = m + 2 by omega, show 2 * (m + 3) - 1 = 2 * m + 5 by omega,
    show 2 * (m + 3) - 5 = 2 * m + 1 by omega, show 4 * (m + 3) - 3 = 4 * m + 9 by omega]
    at hsum ⊢
  linarith [show 2 * (m + 3) * (m + 2) * (2 * m + 1) + 4 * (m + 3) * (m + 2) +
    2 * (m + 3) * (4 * m + 9) = 2 * (m + 3) * ((m + 3) * (2 * m + 5)) by ring]

end Papers.arxiv_2602_09073
