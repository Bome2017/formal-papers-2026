module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey D. Dietz, Timothy B. Flowers, and
   Shannon R. Lockard, "A study of m-ary partitions whose conjugates are q-ary",
   J. Algebra Comb. Discrete Appl. 13(3) (2026), 385-407 (DOI: 10.13069/jacodesmath.v13i3.393),
   arXiv:2609.08799, https://arxiv.org/abs/2609.08799. Original paper copyright © 2026
   The Author(s) (published by iPeak Academy Ltd.), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2609_08799.Congruences

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Base Pairs and `(4, 3)` Partition Counts for Conjugate `(m, q)`-ary Partitions

This file formalizes the worked base-pair examples and `(4, 3)` modular classification from
Section 4 of Dietz, Flowers, and Lockard (2026), *A study of m-ary partitions whose conjugates are
q-ary* (`arXiv:2609.08799`), covering modular restrictions for `(5, 3)`, `(6, 3)`, `(7, 3)`,
`(8, 3)`, `(13, 7)`, and `(15, 7)`, power-uniqueness and non-uniqueness (including the conjugate
`(3, 5)`-ary partition `(1, 24)_3 = M R^2 (1)_3` of `27`), and the exact classification and
partition counts for `(4, 3)` modulo `24` and `72`.

## Main declarations

- `Papers.arxiv_2609_08799.ConjAryPartition.example_5_3_odd_size`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_6_3_congr`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_7_3_congr`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_8_3_congr`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_13_7_congr`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_15_7_congr`: modular congruence
  restrictions on six concrete `(m, q)` base pairs.
- `Papers.arxiv_2609_08799.ConjAryPartition.example_5_3_and_13_7_modEq`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_5_3_pow_three_not_unique`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_5_3_pow_three_conjugate`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_6_3_odd_iff`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_6_3_pow_three_unique`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_7_3_pow_seven_unique`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_8_3_odd_iff`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_8_3_pow_three_unique`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_15_7_pow_unique`: power uniqueness,
  non-uniqueness, and odd-size characterizations for the six concrete base pairs.
- `Papers.arxiv_2609_08799.ConjAryPartition.example_4_3_cases`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_4_3_pow_four_unique`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_4_3_pow_three_unique`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_4_3_mod_24_iff`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_4_3_not_mod_72`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_4_3_mod_24_count_two`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_4_3_mod_24_count_one`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_4_3_mod_24_count_zero`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_4_3_mod_24_card`: modular classification and
  exact partition counts for `(4, 3)`.

## Source correspondence

- Example 4.4: `example_5_3_odd_size`, `example_6_3_congr`, `example_7_3_congr`,
  `example_8_3_congr`, `example_13_7_congr`, `example_15_7_congr`.
- Example 4.7: `example_5_3_and_13_7_modEq`, `example_5_3_pow_three_not_unique`,
  `example_5_3_pow_three_conjugate`, `example_6_3_odd_iff`, `example_6_3_pow_three_unique`,
  `example_7_3_pow_seven_unique`, `example_8_3_odd_iff`, `example_8_3_pow_three_unique`,
  `example_15_7_pow_unique`.
- Example 4.8: `example_4_3_cases`, `example_4_3_pow_four_unique`,
  `example_4_3_pow_three_unique`, `example_4_3_mod_24_iff`, `example_4_3_not_mod_72`,
  `example_4_3_mod_24_count_two`, `example_4_3_mod_24_count_one`, `example_4_3_mod_24_count_zero`,
  `example_4_3_mod_24_card`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_08799.ConjAryPartition

section Helpers

private lemma raise_iterate_size {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (t : ℕ)
    (μ : ConjAryPartition m q) : ((raise hm hq)^[t] μ).size = q ^ t * μ.size := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', raise_size, ih, pow_succ']; ring

private lemma not_modEq_zero_of_coprime_R {m q : ℕ} (hm : 3 ≤ m) (hq : 2 ≤ q)
    (hcop : Nat.Coprime q (m - 1)) (μ : ConjAryPartition m q) : ¬ (μ.size ≡ 0 [MOD m - 1]) := by
  intro h0
  have hdvd : m - 1 ∣ q ^ (genSeq (by omega : 2 ≤ m) hq μ).count .R :=
    Nat.modEq_zero_iff_dvd.mp ((size_modEq_pow_count_R (by omega) hq μ).symm.trans h0)
  have h1 : m - 1 ∣ Nat.gcd (q ^ (genSeq (by omega : 2 ≤ m) hq μ).count .R) (m - 1) :=
    Nat.dvd_gcd hdvd dvd_rfl
  rw [(hcop.pow_left _).gcd_eq_one] at h1
  have hle := Nat.le_of_dvd Nat.one_pos h1
  omega

end Helpers

section BasePairCongruences

/-- Every conjugate `(5, 3)`-ary partition has odd size. -/
theorem example_5_3_odd_size (μ : ConjAryPartition 5 3) : Odd μ.size :=
  odd_size_of_odd_of_odd (by omega) (by omega) (by decide) (by decide) μ

/-- Every conjugate `(6, 3)`-ary partition satisfies
`(∃ s t, μ.size = 6 ^ s + 3 ^ t - 1) ∨ μ.size ≡ 0 [MOD 6]`, `¬ (μ.size ≡ 0 [MOD 5])`, and
`¬ (μ.size ≡ 0 [MOD 30])`. -/
theorem example_6_3_congr (μ : ConjAryPartition 6 3) :
    ((∃ s t : ℕ, μ.size = 6 ^ s + 3 ^ t - 1) ∨ μ.size ≡ 0 [MOD 6]) ∧
      ¬ (μ.size ≡ 0 [MOD 5]) ∧ ¬ (μ.size ≡ 0 [MOD 30]) := by
  have h1 : (∃ s t : ℕ, μ.size = 6 ^ s + 3 ^ t - 1) ∨ μ.size ≡ 0 [MOD 6] := by
    rcases size_modEq_mul_or_eq_pow_add_pow_sub_one (m := 6) (q := 3) (by omega) (by omega) μ
        with h | h
    · exact Or.inr (h.trans (by decide))
    · exact Or.inl h
  have h5 := not_modEq_zero_of_coprime_R (m := 6) (q := 3) (by omega) (by omega) (by decide) μ
  exact ⟨h1, h5, fun h0 ↦ h5 (h0.of_dvd (by decide : 5 ∣ 30))⟩

/-- Every conjugate `(7, 3)`-ary partition satisfies
`(∃ s t, μ.size = 7 ^ s + 3 ^ t - 1) ∨ μ.size ≡ 3 [MOD 6]`, and hence either `μ.size` is a power
of `7` or `μ.size ≡ 3 [MOD 6]`. -/
theorem example_7_3_congr (μ : ConjAryPartition 7 3) :
    ((∃ s t : ℕ, μ.size = 7 ^ s + 3 ^ t - 1) ∨ μ.size ≡ 3 [MOD 6]) ∧
      ((∃ k : ℕ, μ.size = 7 ^ k) ∨ μ.size ≡ 3 [MOD 6]) := by
  have h1 : (∃ s t : ℕ, μ.size = 7 ^ s + 3 ^ t - 1) ∨ μ.size ≡ 3 [MOD 6] := by
    rcases size_modEq_mul_or_eq_pow_add_pow_sub_one (m := 7) (q := 3) (by omega) (by omega) μ
        with h | h
    · exact Or.inr (h.trans (by decide))
    · exact Or.inl h
  refine ⟨h1, ?_⟩
  rcases h1 with ⟨s, t, hsz⟩ | hmod
  · cases t with
    | zero =>
      have h7s : 1 ≤ 7 ^ s := Nat.one_le_pow _ _ (by omega); rw [pow_zero] at hsz
      exact Or.inl ⟨s, by omega⟩
    | succ t =>
      have h7 : 7 ^ s ≡ 1 [MOD 6] := by simpa using (show 7 ≡ 1 [MOD 6] by decide).pow s
      have h3 : 3 ^ (t + 1) ≡ 3 [MOD 6] := by
        clear hsz
        induction t with
        | zero => simp [Nat.ModEq.rfl]
        | succ t ih => rw [pow_succ]; exact (ih.mul_right 3).trans (by decide)
      have h7pos : 1 ≤ 7 ^ s := Nat.one_le_pow _ _ (by omega)
      have h3pos : 1 ≤ 3 ^ (t + 1) := Nat.one_le_pow _ _ (by omega)
      exact Or.inr (((show μ.size + 1 = 7 ^ s + 3 ^ (t + 1) by omega) ▸
        (h7.add h3).trans (by decide : 1 + 3 ≡ 3 + 1 [MOD 6])).add_right_cancel' 1)
  · exact Or.inr hmod

/-- Every conjugate `(8, 3)`-ary partition satisfies
`(∃ s t, μ.size = 8 ^ s + 3 ^ t - 1) ∨ (Even μ.size ∧ ¬ (μ.size ≡ 0 [MOD 7]))`, and always
`¬ (μ.size ≡ 0 [MOD 7])`. -/
theorem example_8_3_congr (μ : ConjAryPartition 8 3) :
    ((∃ s t : ℕ, μ.size = 8 ^ s + 3 ^ t - 1) ∨
        (Even μ.size ∧ ¬ (μ.size ≡ 0 [MOD 7]))) ∧
      ¬ (μ.size ≡ 0 [MOD 7]) := by
  have h7 := not_modEq_zero_of_coprime_R (m := 8) (q := 3) (by omega) (by omega) (by decide) μ
  rcases size_modEq_mul_or_eq_pow_add_pow_sub_one (m := 8) (q := 3) (by omega) (by omega) μ
      with h | h
  · exact ⟨Or.inr ⟨even_iff_two_dvd.mpr (Nat.modEq_zero_iff_dvd.mp (h.trans (by decide))), h7⟩, h7⟩
  · exact ⟨Or.inl h, h7⟩

/-- Every conjugate `(13, 7)`-ary partition satisfies `μ.size ≡ 1 [MOD 6]`. -/
theorem example_13_7_congr (μ : ConjAryPartition 13 7) : μ.size ≡ 1 [MOD 6] := by
  simpa using size_modEq_one_gcd_pred (m := 13) (q := 7) (by omega) (by omega) μ

/-- Every conjugate `(15, 7)`-ary partition has size equal to a power of `15`, a power of `7`, or
congruent to `21` modulo `42`. -/
theorem example_15_7_congr (μ : ConjAryPartition 15 7) :
    (∃ k : ℕ, μ.size = 15 ^ k) ∨ (∃ k : ℕ, μ.size = 7 ^ k) ∨ μ.size ≡ 21 [MOD 42] := by
  rcases size_modEq_mul_or_eq_pow_add_pow_sub_one (m := 15) (q := 7) (by omega) (by omega) μ
      with h | ⟨s, t, hsz⟩
  · exact Or.inr (Or.inr (h.trans (by decide)))
  · cases s with
    | zero =>
      have h7t : 1 ≤ 7 ^ t := Nat.one_le_pow _ _ (by omega); rw [pow_zero] at hsz
      exact Or.inr (Or.inl ⟨t, by omega⟩)
    | succ s => cases t with
      | zero =>
        have h15s : 1 ≤ 15 ^ (s + 1) := Nat.one_le_pow _ _ (by omega); rw [pow_zero] at hsz
        exact Or.inl ⟨s + 1, by omega⟩
      | succ t =>
        exact Or.inr (Or.inr (hsz ▸ (pow_add_pow_sub_one_modEq (by omega) (by omega)
          (by decide : 42 ∣ 15 * 14) (by decide : 42 ∣ 7 * 6)
          (Nat.succ_pos s) (Nat.succ_pos t)).trans (by decide)))

end BasePairCongruences

section BasePairPowerUniqueness

/-- For `(5, 3)` and `(13, 7)`, `m ≡ m * q [MOD d]` and `q ≡ m * q [MOD d]`. -/
theorem example_5_3_and_13_7_modEq :
    (5 ≡ 5 * 3 [MOD Nat.gcd (5 * 4) (3 * 2)]) ∧ (3 ≡ 5 * 3 [MOD Nat.gcd (5 * 4) (3 * 2)]) ∧
      (13 ≡ 13 * 7 [MOD Nat.gcd (13 * 12) (7 * 6)]) ∧
      (7 ≡ 13 * 7 [MOD Nat.gcd (13 * 12) (7 * 6)]) := by
  decide

/-- For `(m, q) = (5, 3)` and every `k ≥ 3`, `R^k (1)_5` and `R^(k - 3) M^2 R (1)_5` are
distinct conjugate `(5, 3)`-ary partitions of `3 ^ k`. -/
theorem example_5_3_pow_three_not_unique {k : ℕ} (hk : 3 ≤ k) :
    let μ₁ := applyRM (m := 5) (q := 3) (by omega) (by omega) (List.replicate k .R) (trivial 5 3)
    let μ₂ := applyRM (m := 5) (q := 3) (by omega) (by omega)
      (List.replicate (k - 3) .R ++ [.M, .M, .R]) (trivial 5 3)
    μ₁.size = 3 ^ k ∧ μ₂.size = 3 ^ k ∧ μ₁ ≠ μ₂ := by
  dsimp only
  refine ⟨applyRM_replicate_R_trivial_size (m := 5) (q := 3) (by omega) (by omega) k, ?_, ?_⟩
  · rw [applyRM_append, applyRM_replicate_R, raise_iterate_size, example_5_3_tree_27.1,
      show (27 : ℕ) = 3 ^ 3 by decide, ← pow_add, Nat.sub_add_cancel hk]
  · intro heq
    have hcnt := congrArg (List.count RMOp.M)
      (applyRM_trivial_inj (m := 5) (q := 3) (by omega) (by omega) heq)
    simp [List.count_append, List.count_replicate] at hcnt

/-- Applying `M R^2` to `(1)_3` produces the conjugate `(3, 5)`-ary partition `(1, 24)_3` of `27`,
which is the conjugate of `M^2 R (1)_5 = (1, 0, 2)_5`. -/
theorem example_5_3_pow_three_conjugate :
    let μ := applyRM (m := 5) (q := 3) (by omega) (by omega) [.M, .M, .R] (trivial 5 3)
    let ν := applyRM (m := 3) (q := 5) (by omega) (by omega) [.M, .R, .R] (trivial 3 5)
    μ.conjugate = ν ∧ ν.size = 27 ∧
      ∀ i, ν.mult i = match i with | 0 => 24 | 1 => 1 | _ => 0 := by
  dsimp only
  set μ := applyRM (m := 5) (q := 3) (by omega) (by omega) [.M, .M, .R] (trivial 5 3)
  set ν₀ := applyRM (m := 3) (q := 5) (by omega) (by omega) [.R, .R] (trivial 3 5)
  set ν := applyRM (m := 3) (q := 5) (by omega) (by omega) [.M, .R, .R] (trivial 3 5)
  have hconj : μ.conjugate = ν := by
    rw [conjugate_applyRM_trivial]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_append,
      List.map_cons, List.map_nil, RMOp.swap_M, RMOp.swap_R, List.singleton_append]
    rfl
  have hsz : ν.size = 27 := by
    rw [← hconj, conjugate_size]
    exact example_5_3_tree_27.1
  have hmax0 : ν₀.maxExp = 0 := by
    dsimp only [ν₀]
    rw [applyRM_maxExp, maxExp_trivial (by omega)]
    decide
  have hmult0 : ∀ i, ν₀.mult i = if i = 0 then 25 else 0 := by
    intro i
    dsimp only [ν₀]
    rw [applyRM_cons_R, applyRM_cons_R, applyRM_nil, raise_mult, raise_mult,
      mult_trivial (m := 3) (q := 5) (by omega) i]
    split_ifs <;> decide
  have hmult : ∀ i, ν.mult i = match i with | 0 => 24 | 1 => 1 | _ => 0 := by
    intro i
    dsimp only [ν]
    rw [applyRM_cons_M]
    change (migrate (m := 3) (q := 5) (by omega) ν₀).mult i = _
    rw [migrate_mult, hmax0]
    rcases i with _ | _ | i
    · simp [hmult0]
    · simp
    · have hi0 : ν₀.mult (i + 2) = 0 := by rw [hmult0]; simp
      simp only [show i + 2 ≠ 0 + 1 by omega, show i + 2 ≠ 0 by omega, ↓reduceIte]
      exact hi0
  exact ⟨hconj, hsz, hmult⟩

/-- An odd number `n` has a conjugate `(6, 3)`-ary partition iff `n = 3 ^ k`. -/
theorem example_6_3_odd_iff {n : ℕ} (hn : Odd n) :
    (∃ μ : ConjAryPartition 6 3, μ.size = n) ↔ ∃ k : ℕ, n = 3 ^ k :=
  exists_size_eq_iff_exists_pow_of_even_of_odd (by omega) (by omega) (by decide) (by decide) hn

/-- For every `k`, `3 ^ k` is uniquely partitioned in `(6, 3)` by `R^k (1)_6`. -/
theorem example_6_3_pow_three_unique (k : ℕ) :
    (∃! μ : ConjAryPartition 6 3, μ.size = 3 ^ k) ∧
      ∀ μ : ConjAryPartition 6 3, μ.size = 3 ^ k →
        μ = applyRM (m := 6) (q := 3) (by omega) (by omega) (List.replicate k .R) (trivial 6 3) :=
  ⟨existsUnique_size_eq_pow_of_even_of_odd (by omega) (by omega) (by decide) (by decide) k,
    fun _ h ↦ eq_applyRM_replicate_R_of_even_of_odd (by omega) (by omega) (by decide) (by decide) h⟩

/-- For every `k`, `7 ^ k` is uniquely partitioned in `(7, 3)` by `M^k (1)_7`. -/
theorem example_7_3_pow_seven_unique (k : ℕ) :
    (∃! μ : ConjAryPartition 7 3, μ.size = 7 ^ k) ∧
      ∀ μ : ConjAryPartition 7 3, μ.size = 7 ^ k →
        μ = applyRM (m := 7) (q := 3) (by omega) (by omega)
          (List.replicate k .M) (trivial 7 3) := by
  have hmod : ¬ (7 ≡ 7 * 3 [MOD Nat.gcd (7 * 6) (3 * 2)]) := by decide
  exact ⟨existsUnique_size_eq_pow_left (by omega) (by omega) hmod k,
    fun _ h ↦ eq_applyRM_replicate_M_of_size_eq_pow (by omega) (by omega) hmod h⟩

/-- An odd number `n` has a conjugate `(8, 3)`-ary partition iff `n = 3 ^ k`. -/
theorem example_8_3_odd_iff {n : ℕ} (hn : Odd n) :
    (∃ μ : ConjAryPartition 8 3, μ.size = n) ↔ ∃ k : ℕ, n = 3 ^ k :=
  exists_size_eq_iff_exists_pow_of_even_of_odd (by omega) (by omega) (by decide) (by decide) hn

/-- For every `k`, `3 ^ k` is uniquely partitioned in `(8, 3)` by `R^k (1)_8`. -/
theorem example_8_3_pow_three_unique (k : ℕ) :
    (∃! μ : ConjAryPartition 8 3, μ.size = 3 ^ k) ∧
      ∀ μ : ConjAryPartition 8 3, μ.size = 3 ^ k →
        μ = applyRM (m := 8) (q := 3) (by omega) (by omega) (List.replicate k .R) (trivial 8 3) :=
  ⟨existsUnique_size_eq_pow_of_even_of_odd (by omega) (by omega) (by decide) (by decide) k,
    fun _ h ↦ eq_applyRM_replicate_R_of_even_of_odd (by omega) (by omega) (by decide) (by decide) h⟩

/-- Both `7 ^ k` and `15 ^ k` have unique conjugate `(15, 7)`-ary partitions, generated by `R^k`
and `M^k`, respectively. -/
theorem example_15_7_pow_unique (k : ℕ) :
    (∃! μ : ConjAryPartition 15 7, μ.size = 7 ^ k) ∧
      (∀ μ : ConjAryPartition 15 7, μ.size = 7 ^ k →
        μ = applyRM (m := 15) (q := 7) (by omega) (by omega)
          (List.replicate k .R) (trivial 15 7)) ∧
      (∃! μ : ConjAryPartition 15 7, μ.size = 15 ^ k) ∧
      (∀ μ : ConjAryPartition 15 7, μ.size = 15 ^ k →
        μ = applyRM (m := 15) (q := 7) (by omega) (by omega)
          (List.replicate k .M) (trivial 15 7)) := by
  have hq : ¬ (7 ≡ 15 * 7 [MOD Nat.gcd (15 * 14) (7 * 6)]) := by decide
  have hm : ¬ (15 ≡ 15 * 7 [MOD Nat.gcd (15 * 14) (7 * 6)]) := by decide
  exact ⟨existsUnique_size_eq_pow_right (by omega) (by omega) hq k,
    fun _ h ↦ eq_applyRM_replicate_R_of_size_eq_pow (by omega) (by omega) hq h,
    existsUnique_size_eq_pow_left (by omega) (by omega) hm k,
    fun _ h ↦ eq_applyRM_replicate_M_of_size_eq_pow (by omega) (by omega) hm h⟩

end BasePairPowerUniqueness

section ExampleFourThree

/-- Every conjugate `(4, 3)`-ary partition has size `4 ^ k`, `3 ^ k`, or a multiple of `6`. -/
theorem example_4_3_cases (μ : ConjAryPartition 4 3) :
    (∃ k : ℕ, μ.size = 4 ^ k) ∨ (∃ k : ℕ, μ.size = 3 ^ k) ∨ 6 ∣ μ.size := by
  rcases size_modEq_mul_or_eq_pow_add_pow_sub_one (m := 4) (q := 3) (by omega) (by omega) μ
      with hmod | ⟨s, t, hsz⟩
  · exact Or.inr (Or.inr (Nat.modEq_zero_iff_dvd.mp (hmod.trans (by decide))))
  · cases s with
    | zero =>
      have h3t : 1 ≤ 3 ^ t := Nat.one_le_pow _ _ (by omega); rw [pow_zero] at hsz
      exact Or.inr (Or.inl ⟨t, by omega⟩)
    | succ s => cases t with
      | zero =>
        have h4s : 1 ≤ 4 ^ (s + 1) := Nat.one_le_pow _ _ (by omega); rw [pow_zero] at hsz
        exact Or.inl ⟨s + 1, by omega⟩
      | succ t =>
        exact Or.inr (Or.inr (Nat.modEq_zero_iff_dvd.mp (hsz ▸ (pow_add_pow_sub_one_modEq
          (by omega) (by omega) (by decide : 6 ∣ 4 * 3) (by decide : 6 ∣ 3 * 2)
          (Nat.succ_pos s) (Nat.succ_pos t)).trans (by decide))))

/-- For every `k`, `4 ^ k` is uniquely partitioned in `(4, 3)` by `M^k`. -/
theorem example_4_3_pow_four_unique (k : ℕ) :
    (∃! μ : ConjAryPartition 4 3, μ.size = 4 ^ k) ∧
      ∀ μ : ConjAryPartition 4 3, μ.size = 4 ^ k →
        μ = applyRM (m := 4) (q := 3) (by omega) (by omega)
          (List.replicate k .M) (trivial 4 3) := by
  have hm : ¬ (4 ≡ 4 * 3 [MOD Nat.gcd (4 * 3) (3 * 2)]) := by decide
  exact ⟨existsUnique_size_eq_pow_left (by omega) (by omega) hm k,
    fun _ h ↦ eq_applyRM_replicate_M_of_size_eq_pow (by omega) (by omega) hm h⟩

/-- For every `k`, `3 ^ k` is uniquely partitioned in `(4, 3)` by `R^k`. -/
theorem example_4_3_pow_three_unique (k : ℕ) :
    (∃! μ : ConjAryPartition 4 3, μ.size = 3 ^ k) ∧
      ∀ μ : ConjAryPartition 4 3, μ.size = 3 ^ k →
        μ = applyRM (m := 4) (q := 3) (by omega) (by omega) (List.replicate k .R) (trivial 4 3) :=
  ⟨existsUnique_size_eq_pow_of_even_of_odd (by omega) (by omega) (by decide) (by decide) k,
    fun _ h ↦ eq_applyRM_replicate_R_of_even_of_odd (by omega) (by omega) (by decide) (by decide) h⟩

private lemma eq_replicate_R_of_count_M_eq_zero {ops : List RMOp} (h : ops.count .M = 0) :
    ops = List.replicate ops.length .R := by
  induction ops with
  | nil => simp
  | cons op ops ih => cases op with
    | M => simp at h
    | R =>
      have h' : ops.count .M = 0 := by simpa using h
      rw [List.length_cons, List.replicate_succ]; exact congrArg (.R :: ·) (ih h')

private lemma eq_replicate_R_cons_M_replicate_R_of_count_M_eq_one {ops : List RMOp}
    (h : ops.count .M = 1) :
    ∃ b k : ℕ, ops = List.replicate b .R ++ [.M] ++ List.replicate k .R := by
  induction ops with
  | nil => simp at h
  | cons op ops ih => cases op with
    | M =>
      simp only [List.count_cons_self] at h
      exact ⟨0, ops.length, by simpa using eq_replicate_R_of_count_M_eq_zero (by omega)⟩
    | R =>
      have h' : ops.count .M = 1 := by simpa using h
      obtain ⟨b, k, rfl⟩ := ih h'
      exact ⟨b + 1, k, by simp [List.replicate_succ, List.append_assoc]⟩

private lemma applyRM_4_3_RMR_size (b k : ℕ) :
    (applyRM (m := 4) (q := 3) (by omega) (by omega)
      (List.replicate b .R ++ [.M] ++ List.replicate k .R) (trivial 4 3)).size =
      3 ^ b * (3 ^ k + 3) := by
  rw [applyRM_append, applyRM_append, applyRM_cons_M, applyRM_nil, applyRM_replicate_R]
  set ν := applyRM (m := 4) (q := 3) (by omega) (by omega) (List.replicate k .R) (trivial 4 3)
  have hadd := migrate_size_add (by omega : 2 ≤ 4) ν
  have hmax : ν.maxExp = 0 := by simp [ν, applyRM_replicate_R, raise_iterate_trivial_maxExp]
  rw [hmax, applyRM_replicate_R_trivial_size (by omega) (by omega) k] at hadd
  rw [raise_iterate_size, show (migrate (by omega : 2 ≤ 4) ν).size = 3 ^ k + 3 by omega]

private lemma three_pow_mod_8 (j : ℕ) : 3 ^ j % 8 = if Even j then 1 else 3 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    rcases Nat.even_or_odd j with hj | hj
    · simp [hj, Nat.not_even_iff_odd.mpr hj.add_one]
    · simp [Nat.not_even_iff_odd.mpr hj, hj.add_one]

private lemma three_pow_mul_add_three_mod_24 {a b : ℕ} (hab : 0 < a ∨ 0 < b) :
    3 ^ b * (3 ^ (2 * a) + 3) ≡ 12 [MOD 24] := by
  have hmod3 : 3 ^ b * (3 ^ (2 * a) + 3) ≡ 12 [MOD 3] := by
    refine (Nat.modEq_zero_iff_dvd.mpr ?_).trans (by decide : 0 ≡ 12 [MOD 3])
    rcases hab with ha | hb
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
      exact dvd_mul_of_dvd_right (dvd_add ⟨3 ^ (2 * a' + 1),
        by rw [← pow_succ', show 2 * (a' + 1) = (2 * a' + 1) + 1 by omega]⟩ dvd_rfl) _
    · obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
      exact dvd_mul_of_dvd_left ⟨3 ^ b', by rw [pow_succ']⟩ _
  have hmod8 : 3 ^ b * (3 ^ (2 * a) + 3) ≡ 12 [MOD 8] := by
    change (3 ^ b * (3 ^ (2 * a) + 3)) % 8 = 12 % 8
    rw [Nat.mul_mod, three_pow_mod_8 b, Nat.add_mod, three_pow_mod_8 (2 * a)]
    have hev : Even (2 * a) := ⟨a, by ring⟩
    rcases Nat.even_or_odd b with hb | hb
    · simp [hev, hb]
    · simp [hev, Nat.not_even_iff_odd.mpr hb]
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 8)).mp ⟨hmod3, hmod8⟩

private lemma applyRM_4_3_size_mod_8_of_two_le_count_M {ops : List RMOp} (h : 2 ≤ ops.count .M) :
    (applyRM (m := 4) (q := 3) (by omega) (by omega) ops (trivial 4 3)).size % 8 = 0 ∨
      (applyRM (m := 4) (q := 3) (by omega) (by omega) ops (trivial 4 3)).size % 8 = 2 ∨
      (applyRM (m := 4) (q := 3) (by omega) (by omega) ops (trivial 4 3)).size % 8 = 6 := by
  induction ops with
  | nil => simp at h
  | cons op ops ih => cases op with
    | R =>
      rcases ih (by simpa using h) with h0 | h2 | h6
      · rw [applyRM_cons_R, raise_size, Nat.mul_mod, h0]; exact Or.inl rfl
      · rw [applyRM_cons_R, raise_size, Nat.mul_mod, h2]; exact Or.inr (Or.inr rfl)
      · rw [applyRM_cons_R, raise_size, Nat.mul_mod, h6]; exact Or.inr (Or.inl rfl)
    | M =>
      simp only [List.count_cons_self] at h
      by_cases h2 : 2 ≤ ops.count .M
      · set μ := applyRM (m := 4) (q := 3) (by omega) (by omega) ops (trivial 4 3)
        have hadd := migrate_size_add (by omega : 2 ≤ 4) μ
        rw [show μ.maxExp = ops.count .M by
          simp [μ, applyRM_maxExp, maxExp_trivial (by omega : 2 ≤ 4)]] at hadd
        have hd1 : 8 ∣ 4 ^ ops.count .M := by
          rw [show ops.count .M = ops.count .M - 2 + 2 by omega, pow_add]
          exact dvd_mul_of_dvd_right (by decide : 8 ∣ 4 ^ 2) _
        have hd2 : 8 ∣ 4 ^ (ops.count .M + 1) := hd1.trans ⟨4, by rw [pow_succ]⟩
        have hc := congrArg (· % 8) hadd
        simp only [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd1, Nat.mod_eq_zero_of_dvd hd2,
          add_zero, Nat.mod_mod] at hc
        rw [applyRM_cons_M, hc]; exact ih h2
      · have h1 : ops.count .M = 1 := by omega
        obtain ⟨b, k, hseq⟩ := eq_replicate_R_cons_M_replicate_R_of_count_M_eq_one h1
        set μ := applyRM (m := 4) (q := 3) (by omega) (by omega) ops (trivial 4 3)
        have hadd := migrate_size_add (by omega : 2 ≤ 4) μ
        have hmax : μ.maxExp = 1 := by
          simp [μ, applyRM_maxExp, maxExp_trivial (by omega : 2 ≤ 4), h1]
        have h41 : (4 : ℕ) ^ 1 = 4 := by decide
        have h42 : (4 : ℕ) ^ (1 + 1) = 16 := by decide
        rw [hmax, h41, h42] at hadd
        have hμ_sz : μ.size = 3 ^ b * (3 ^ k + 3) := by
          dsimp only [μ]; rw [hseq]; exact applyRM_4_3_RMR_size b k
        rw [applyRM_cons_M, show (migrate (by omega : 2 ≤ 4) μ).size = μ.size + 12 by omega, hμ_sz,
          Nat.add_mod, Nat.mul_mod, three_pow_mod_8 b, Nat.add_mod (3 ^ k), three_pow_mod_8 k]
        rcases Nat.even_or_odd b with hb | hb <;> rcases Nat.even_or_odd k with hk | hk
        · simp [hb, hk]
        · simp [hb, Nat.not_even_iff_odd.mpr hk]
        · simp [Nat.not_even_iff_odd.mpr hb, hk]
        · simp [Nat.not_even_iff_odd.mpr hb, Nat.not_even_iff_odd.mpr hk]

/-- For a conjugate `(4, 3)`-ary partition `μ`, `μ.size ≡ 12 [MOD 24]` iff
`genSeq _ _ μ = R^b M R^(2 * a)` for some `a, b : ℕ` with `0 < a ∨ 0 < b`. -/
theorem example_4_3_mod_24_iff (μ : ConjAryPartition 4 3) :
    μ.size ≡ 12 [MOD 24] ↔
      ∃ a b : ℕ, (0 < a ∨ 0 < b) ∧
        genSeq (by omega) (by omega) μ =
          List.replicate b .R ++ [.M] ++ List.replicate (2 * a) .R := by
  constructor
  · intro hmod
    set ops := genSeq (by omega : 2 ≤ 4) (by omega : 2 ≤ 3) μ
    have hμ : applyRM (m := 4) (q := 3) (by omega) (by omega) ops (trivial 4 3) = μ :=
      applyRM_genSeq _ _ μ
    have hmod8 : μ.size % 8 = 4 := by
      have hm8 := hmod.of_dvd (by decide : 8 ∣ 24); change μ.size % 8 = 12 % 8 at hm8; omega
    have hcnt_lt : ops.count .M < 2 := by
      by_contra hge
      have h8 := applyRM_4_3_size_mod_8_of_two_le_count_M (Nat.le_of_not_lt hge)
      rw [hμ] at h8; omega
    have hcnt_ne0 : ops.count .M ≠ 0 := fun h0 ↦ by
      have hseq := eq_replicate_R_of_count_M_eq_zero h0
      have hsz : μ.size = 3 ^ ops.length := by
        have hr := applyRM_replicate_R_trivial_size (m := 4) (q := 3) (by omega) (by omega)
          ops.length
        rwa [← hseq, hμ] at hr
      exact (Nat.not_odd_iff_even.mpr (Nat.even_iff.mpr (by omega)))
        (hsz ▸ (by decide : Odd 3).pow)
    have h1 : ops.count .M = 1 := by omega
    obtain ⟨b, k, hseq⟩ := eq_replicate_R_cons_M_replicate_R_of_count_M_eq_one h1
    have hsz : μ.size = 3 ^ b * (3 ^ k + 3) := by
      rw [← hμ, hseq]; exact applyRM_4_3_RMR_size b k
    have hk_even : Even k := by
      by_contra hodd
      have hmod_bad : μ.size % 8 = 2 ∨ μ.size % 8 = 6 := by
        rw [hsz, Nat.mul_mod, three_pow_mod_8 b, Nat.add_mod, three_pow_mod_8 k]
        rcases Nat.even_or_odd b with hb | hb
        · simp [hb, hodd]
        · simp [Nat.not_even_iff_odd.mpr hb, hodd]
      omega
    obtain ⟨a, ha⟩ := hk_even
    have hk2a : k = 2 * a := by omega
    have hab : 0 < a ∨ 0 < b := by
      by_contra h0; have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0; rw [hk2a] at hsz
      have h4 : μ.size = 4 := by simpa using hsz
      rw [h4] at hmod; revert hmod; decide
    exact ⟨a, b, hab, by rw [← hk2a]; exact hseq⟩
  · rintro ⟨a, b, hab, hseq⟩
    have hsz : μ.size = 3 ^ b * (3 ^ (2 * a) + 3) := by
      rw [← applyRM_genSeq (by omega : 2 ≤ 4) (by omega : 2 ≤ 3) μ, hseq]
      exact applyRM_4_3_RMR_size b (2 * a)
    rw [hsz]; exact three_pow_mul_add_three_mod_24 hab

private lemma example_4_3_mod_24_decompose {n : ℕ} (hn : n ≡ 12 [MOD 24])
    {ν : ConjAryPartition 4 3} (hν : ν.size = n) :
    ∃ a b : ℕ, (0 < a ∨ 0 < b) ∧
      ν = applyRM (m := 4) (q := 3) (by omega) (by omega)
        (List.replicate b .R ++ [.M] ++ List.replicate (2 * a) .R) (trivial 4 3) ∧
      n = 3 ^ b * (3 ^ (2 * a) + 3) := by
  obtain ⟨a, b, hab, hseq⟩ := (example_4_3_mod_24_iff ν).mp (hν.symm ▸ hn)
  have hν_eq : ν = applyRM (m := 4) (q := 3) (by omega) (by omega)
      (List.replicate b .R ++ [.M] ++ List.replicate (2 * a) .R) (trivial 4 3) := by
    rw [← applyRM_genSeq (by omega : 2 ≤ 4) (by omega : 2 ≤ 3) ν, hseq]
  exact ⟨a, b, hab, hν_eq, by rw [← hν, hν_eq, applyRM_4_3_RMR_size]⟩

/-- No conjugate `(4, 3)`-ary partition has size `≡ 60 [MOD 72]`. -/
theorem example_4_3_not_mod_72 (μ : ConjAryPartition 4 3) : ¬ (μ.size ≡ 60 [MOD 72]) := by
  intro h72
  have h24 : μ.size ≡ 12 [MOD 24] :=
    (h72.of_dvd (by decide : 24 ∣ 72)).trans (by decide : 60 ≡ 12 [MOD 24])
  have h9 : μ.size % 9 = 6 := (h72.of_dvd (by decide : 9 ∣ 72)).trans (by decide : 60 ≡ 6 [MOD 9])
  obtain ⟨a, b, hab, _, hsz⟩ := example_4_3_mod_24_decompose h24 rfl
  have hmod9 : μ.size % 9 = 0 ∨ μ.size % 9 = 3 := by
    rw [hsz]; cases b with
    | zero =>
      have ha : 0 < a := hab.resolve_right (by omega)
      have h9a : 9 ∣ 3 ^ (2 * a) := by
        rw [show 2 * a = (2 * a - 2) + 2 by omega, pow_add]
        exact dvd_mul_of_dvd_right (by decide : 9 ∣ 3 ^ 2) _
      exact Or.inr (by simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd h9a])
    | succ b => cases b with
      | zero => cases a with
        | zero => exact Or.inr rfl
        | succ a =>
          have h3a : 3 ∣ 3 ^ (2 * (a + 1)) + 3 := dvd_add ⟨3 ^ (2 * a + 1),
            by rw [← pow_succ', show 2 * (a + 1) = 2 * a + 2 by omega]⟩ dvd_rfl
          exact Or.inl (Nat.mod_eq_zero_of_dvd (Nat.mul_dvd_mul (by decide : 3 ∣ 3 ^ 1) h3a))
      | succ b =>
        have h9b : 9 ∣ 3 ^ (b + 2) := by
          rw [pow_add]; exact dvd_mul_of_dvd_right (by decide : 9 ∣ 3 ^ 2) _
        exact Or.inl (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h9b _))
  omega

private lemma three_pow_mul_eq_iff {u v x y : ℕ} (hx : ¬ 3 ∣ x) (hy : ¬ 3 ∣ y)
    (h : 3 ^ u * x = 3 ^ v * y) : u = v ∧ x = y := by
  induction u generalizing v with
  | zero => cases v with
    | zero => simpa using h
    | succ v => exact False.elim (hx ⟨3 ^ v * y, by simpa [pow_succ', mul_assoc] using h⟩)
  | succ u ih => cases v with
    | zero => exact False.elim (hy ⟨3 ^ u * x, by simpa [pow_succ', mul_assoc] using h.symm⟩)
    | succ v =>
      have h' : 3 ^ u * x = 3 ^ v * y := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3) (calc
        3 * (3 ^ u * x) = 3 ^ (u + 1) * x := by rw [pow_succ]; ring
        _ = 3 ^ (v + 1) * y := h
        _ = 3 * (3 ^ v * y) := by rw [pow_succ]; ring)
      exact ⟨congrArg Nat.succ (ih h').1, (ih h').2⟩

private lemma not_three_dvd_pow_add_one {k : ℕ} (hk : 0 < k) : ¬ (3 ∣ 3 ^ k + 1) := by
  intro hdvd; obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h1 : 3 ∣ 1 := (Nat.dvd_add_right ⟨3 ^ k', by rw [pow_succ']⟩).mp hdvd; omega

private lemma three_pow_mul_add_three_succ (b a : ℕ) :
    3 ^ b * (3 ^ (2 * (a + 1)) + 3) = 3 ^ (b + 1) * (3 ^ (2 * a + 1) + 1) := by
  rw [pow_succ', show 2 * (a + 1) = (2 * a + 1) + 1 by omega, pow_succ']; ring

/-- When `n = 3 ^ b * 4` (`1 ≤ b`), there are exactly two conjugate `(4, 3)`-ary partitions of `n`,
generated by `R^b M` and `R^(b - 1) M R^2`. -/
theorem example_4_3_mod_24_count_two {n b : ℕ} (hb : 1 ≤ b) (hn : n = 3 ^ b * 4) :
    let μ₁ := applyRM (m := 4) (q := 3) (by omega) (by omega)
      (List.replicate b .R ++ [.M]) (trivial 4 3)
    let μ₂ := applyRM (m := 4) (q := 3) (by omega) (by omega)
      (List.replicate (b - 1) .R ++ [.M, .R, .R]) (trivial 4 3)
    μ₁ ≠ μ₂ ∧ μ₁.size = n ∧ μ₂.size = n ∧
      (∀ ν : ConjAryPartition 4 3, ν.size = n → ν = μ₁ ∨ ν = μ₂) ∧
      Nat.card { μ : ConjAryPartition 4 3 // μ.size = n } = 2 := by
  dsimp only
  set μ₁ := applyRM (m := 4) (q := 3) (by omega) (by omega)
    (List.replicate b .R ++ [.M]) (trivial 4 3)
  set μ₂ := applyRM (m := 4) (q := 3) (by omega) (by omega)
    (List.replicate (b - 1) .R ++ [.M, .R, .R]) (trivial 4 3)
  have hne : μ₁ ≠ μ₂ := fun heq ↦ by
    have hlen := congrArg List.length
      (applyRM_trivial_inj (m := 4) (q := 3) (by omega) (by omega) heq)
    simp at hlen; omega
  have hsz1 : μ₁.size = n := by rw [hn]; simpa [μ₁] using applyRM_4_3_RMR_size b 0
  have hsz2 : μ₂.size = n := by
    have hpow : 3 ^ (b - 1) * (3 ^ 2 + 3) = 3 ^ b * 4 := by
      rw [show 3 ^ 2 + 3 = 3 * 4 by decide, ← mul_assoc, ← pow_succ,
        show b - 1 + 1 = b by omega]
    rw [hn, ← hpow]; simpa [μ₂] using applyRM_4_3_RMR_size (b - 1) 2
  have hn24 : n ≡ 12 [MOD 24] := by
    rw [hn]; simpa using three_pow_mul_add_three_mod_24 (a := 0) (b := b) (Or.inr hb)
  have hall : ∀ ν : ConjAryPartition 4 3, ν.size = n → ν = μ₁ ∨ ν = μ₂ := by
    intro ν hν
    obtain ⟨a', b', _, hν_eq, hszν⟩ := example_4_3_mod_24_decompose hn24 hν
    rw [hn] at hszν
    cases a' with
    | zero =>
      have hb' := pow_inj_of_two_le (a := 3) (by omega)
        (Nat.eq_of_mul_eq_mul_right (by omega : 0 < 4) (by simpa using hszν.symm))
      exact Or.inl (by rw [hν_eq, hb']; simp [μ₁])
    | succ a' =>
      rw [three_pow_mul_add_three_succ] at hszν
      obtain ⟨hb_eq, hpow_eq⟩ := three_pow_mul_eq_iff
        (not_three_dvd_pow_add_one (Nat.succ_pos (2 * a'))) (by decide : ¬ 3 ∣ 4) hszν.symm
      have hp3 := pow_inj_of_two_le (a := 3) (by omega) (show 3 ^ (2 * a' + 1) = 3 ^ 1 by omega)
      exact Or.inr (by rw [hν_eq, show a' = 0 by omega, show b' = b - 1 by omega]; simp [μ₂])
  refine ⟨hne, hsz1, hsz2, hall, ?_⟩
  rw [Nat.card_eq_two_iff]
  refine ⟨⟨μ₁, hsz1⟩, ⟨μ₂, hsz2⟩, fun heq ↦ hne (congrArg Subtype.val heq), ?_⟩
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact (hall x.1 x.2).imp Subtype.ext Subtype.ext

/-- When `n = 3 ^ b * (3 ^ (2 * a) + 3)` (`2 ≤ a`), there is a unique conjugate `(4, 3)`-ary
partition of `n`, namely `R^b M R^(2 * a) (1)_4`. -/
theorem example_4_3_mod_24_count_one {n a b : ℕ} (ha : 2 ≤ a)
    (hn : n = 3 ^ b * (3 ^ (2 * a) + 3)) :
    (∃! μ : ConjAryPartition 4 3, μ.size = n) ∧
      (∀ μ : ConjAryPartition 4 3, μ.size = n →
        μ = applyRM (m := 4) (q := 3) (by omega) (by omega)
          (List.replicate b .R ++ [.M] ++ List.replicate (2 * a) .R) (trivial 4 3)) ∧
      Nat.card { μ : ConjAryPartition 4 3 // μ.size = n } = 1 := by
  set μ₀ := applyRM (m := 4) (q := 3) (by omega) (by omega)
    (List.replicate b .R ++ [.M] ++ List.replicate (2 * a) .R) (trivial 4 3)
  have hsz0 : μ₀.size = n := by rw [hn]; exact applyRM_4_3_RMR_size b (2 * a)
  have hn24 : n ≡ 12 [MOD 24] := by
    rw [hn]; exact three_pow_mul_add_three_mod_24 (Or.inl (by omega))
  have huniq : ∀ μ : ConjAryPartition 4 3, μ.size = n → μ = μ₀ := by
    intro μ hμ
    obtain ⟨a', b', _, hμ_eq, hszμ⟩ := example_4_3_mod_24_decompose hn24 hμ
    have hrhs : 3 ^ b * (3 ^ (2 * a) + 3) = 3 ^ (b + 1) * (3 ^ (2 * a - 1) + 1) := by
      have h := three_pow_mul_add_three_succ b (a - 1)
      rwa [show a - 1 + 1 = a by omega, show 2 * (a - 1) + 1 = 2 * a - 1 by omega] at h
    rw [hn, hrhs] at hszμ
    cases a' with
    | zero =>
      exfalso
      obtain ⟨_, h4⟩ := three_pow_mul_eq_iff (by decide : ¬ 3 ∣ 4)
        (not_three_dvd_pow_add_one (by omega : 0 < 2 * a - 1)) (by simpa using hszμ.symm)
      have hp3 := pow_inj_of_two_le (a := 3) (by omega) (show 3 ^ (2 * a - 1) = 3 ^ 1 by omega)
      omega
    | succ a' =>
      rw [three_pow_mul_add_three_succ] at hszμ
      obtain ⟨hb_eq, hpow_eq⟩ := three_pow_mul_eq_iff
        (not_three_dvd_pow_add_one (Nat.succ_pos (2 * a')))
        (not_three_dvd_pow_add_one (by omega : 0 < 2 * a - 1)) hszμ.symm
      have hp3 := pow_inj_of_two_le (a := 3) (by omega)
        (show 3 ^ (2 * a' + 1) = 3 ^ (2 * a - 1) by omega)
      rw [hμ_eq, show a' + 1 = a by omega, show b' = b by omega]
  refine ⟨⟨μ₀, hsz0, huniq⟩, huniq, ?_⟩
  rw [Nat.card_eq_one_iff_exists]
  exact ⟨⟨μ₀, hsz0⟩, fun y ↦ Subtype.ext (huniq y.1 y.2)⟩

/-- If `n ≡ 12 [MOD 24]` is not of the form `3 ^ b * 4` (`1 ≤ b`) or
`3 ^ b * (3 ^ (2 * a) + 3)` (`2 ≤ a`), then `n` has no conjugate `(4, 3)`-ary partition. -/
theorem example_4_3_mod_24_count_zero {n : ℕ} (hn : n ≡ 12 [MOD 24])
    (h1 : ¬ ∃ b : ℕ, 1 ≤ b ∧ n = 3 ^ b * 4)
    (h2 : ¬ ∃ a b : ℕ, 2 ≤ a ∧ n = 3 ^ b * (3 ^ (2 * a) + 3)) :
    (¬ ∃ μ : ConjAryPartition 4 3, μ.size = n) ∧
      Nat.card { μ : ConjAryPartition 4 3 // μ.size = n } = 0 := by
  have hno : ¬ ∃ μ : ConjAryPartition 4 3, μ.size = n := by
    rintro ⟨μ, hμ⟩
    obtain ⟨a, b, hab, _, hsz⟩ := example_4_3_mod_24_decompose hn hμ
    rcases a with _ | _ | a
    · exact h1 ⟨b, hab.resolve_left (by omega), by simpa using hsz⟩
    · exact h1 ⟨b + 1, by omega, by rw [hsz, pow_succ']; ring⟩
    · exact h2 ⟨a + 2, b, by omega, hsz⟩
  exact ⟨hno, @Nat.card_of_isEmpty _ ⟨fun x ↦ hno ⟨x.1, x.2⟩⟩⟩

/-- Partition count classification for conjugate `(4, 3)`-ary partitions when `n ≡ 12 [MOD 24]`. -/
theorem example_4_3_mod_24_card {n : ℕ} (hn : n ≡ 12 [MOD 24]) :
    ((∃ b : ℕ, 1 ≤ b ∧ n = 3 ^ b * 4) →
        Nat.card { μ : ConjAryPartition 4 3 // μ.size = n } = 2) ∧
      ((∃ a b : ℕ, 2 ≤ a ∧ n = 3 ^ b * (3 ^ (2 * a) + 3)) →
        Nat.card { μ : ConjAryPartition 4 3 // μ.size = n } = 1) ∧
      (¬ (∃ b : ℕ, 1 ≤ b ∧ n = 3 ^ b * 4) →
        ¬ (∃ a b : ℕ, 2 ≤ a ∧ n = 3 ^ b * (3 ^ (2 * a) + 3)) →
        Nat.card { μ : ConjAryPartition 4 3 // μ.size = n } = 0) :=
  ⟨fun ⟨_, hb, h⟩ ↦ (example_4_3_mod_24_count_two hb h).2.2.2.2,
    fun ⟨_, _, ha, h⟩ ↦ (example_4_3_mod_24_count_one ha h).2.2,
    fun h1 h2 ↦ (example_4_3_mod_24_count_zero hn h1 h2).2⟩

end ExampleFourThree

end Papers.arxiv_2609_08799.ConjAryPartition
