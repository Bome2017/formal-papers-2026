module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Diversity, equity,
   and inclusion for problems in additive number theory", arXiv:2603.15556,
   https://arxiv.org/abs/2603.15556, DOI: https://doi.org/10.1007/s11139-026-01469-4. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumProduct
public import PaperLib.Combinatorics.Additive.SumsetSizes
public import PaperLib.Computability.Complexity.PolynomialTime.Defs
public import Mathlib.Computability.Encoding

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Num.Lemmas
import Mathlib.Tactic.FinCases

import all PaperLib.Computability.Complexity.PolynomialTime.Defs
import all PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Sum-Product Estimates and 2-Fold Sumset Sizes (`arXiv:2603.15556`)

Formalizes Section 2 (sum-product estimates and the Erdős–Szemerédi conjecture) and Section 4
(2-fold sumsets, AP characterization, Sidon witnesses, Theorems 1–3, and an explicit
exponential-time multi-stack TM2 witness construction) of Melvyn B. Nathanson, *Diversity, equity,
and inclusion for problems in additive number theory* (`arXiv:2603.15556`, compiled lines 212–432).

## Main declarations

* Section 2 (lines 212–274): `erdos_sum_product_conjecture_iff`, `erdos_szemeredi_1983_limit`,
  `erdos_szemeredi_1983_power`, `nathanson_1997_explicit`, `nathanson_1997_exponent`,
  `ford_1998_exponent`, `elekes_1997_exponent`, `solymosi_2009_exponent`,
  `bloom_2025_strict_exponent` (conditional on `Finset.BloomSumProductHypothesis`, citing
  T. F. Bloom, `arXiv:2501.0947`).
* Section 4 (lines 314–402): `two_mul_sub_one_iff_isArithProg`, `pow_three_sumset_card`,
  `theorem1_sumsetSizeSet_two`, `twoFoldWitnessList`, `twoFoldWitnessList_spec`,
  `encodeNatPair`, `encodeNatList`, `encodeNatList_injective`,
  `twoFoldWitnessList_computableInExpTime`, `theorem2_exp_time_witness`,
  `theorem3_restrictedSumsetSizeSet_two`.

## Source correspondence

Compiled LaTeX (`arXiv:2603.15556`, lines 212–432): Section 2 (lines 212–274, with Bloom's
preprint `arXiv:2501.0947` parameterized by `Finset.BloomSumProductHypothesis`), Section 4 AP/Sidon
characterizations (lines 314–335), Theorem 1 (lines 347–352), Theorem 2 (lines 370–373), and
Theorem 3 (lines 394–402).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise Finset

namespace Papers.arxiv_2603_15556

open PaperLib

/-! ### Section 1: Sum-Product Estimates (Source Section 2, lines 212–276) -/

section SumProduct

/-- Explicit characterization of Erdős (1977) sum-product conjecture on `Finset.sumProdMinCard`. -/
theorem erdos_sum_product_conjecture_iff :
    Finset.ErdosSzemerediSumProductConjecture ↔
      ∀ r : ℕ, 1 ≤ r → ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
        (n : ℝ) ^ ((r : ℝ) - ε) < (Finset.sumProdMinCard r n : ℝ) :=
  Finset.erdosSzemerediSumProductConjecture_iff

/-- Conditional consequence of the Erdős (1977) conjecture: `f_2(n) / n → ∞` as `n → ∞`. -/
theorem erdos_sum_product_conjecture_tendsto_div_atTop
    (h : Finset.ErdosSzemerediSumProductConjecture) :
    Filter.Tendsto (fun n : ℕ ↦ (Finset.sumProdMinCard 2 n : ℝ) / n)
      Filter.atTop Filter.atTop := by
  obtain ⟨N, hN⟩ := (Finset.erdosSzemerediSumProductConjecture_iff.mp h) 2 (by norm_num)
    (1 / 2) (by norm_num)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := le_max_right N 1; omega)
  dsimp only [Function.comp_apply]
  rw [le_div_iff₀ hpos, ← Real.rpow_add_one hpos.ne',
    show (1 / 2 : ℝ) + 1 = ((2 : ℕ) : ℝ) - 1 / 2 by norm_num]
  exact (hN n ((le_max_left N 1).trans hn)).le

/-- Conditional consequence of the Erdős–Szemerédi sum-product conjecture: exponent bound `1`. -/
theorem erdos_sum_product_conjecture_exponent_one
    (h : Finset.ErdosSzemerediSumProductConjecture) : Finset.SumProductExponentBound 1 :=
  h.sumProductExponentBound_one

/-- Erdős and Szemerédi (1983): `f_2(n) / n → ∞` as `n → ∞` unconditionally. -/
theorem erdos_szemeredi_1983_limit :
    Filter.Tendsto (fun n : ℕ ↦ (Finset.sumProdMinCard 2 n : ℝ) / n) Filter.atTop Filter.atTop :=
  Finset.tendsto_sumProdMinCard_two_div_atTop

/-- Erdős and Szemerédi (1983): there exists `ε > 0` such that `f_2(n) > n ^ (1 + ε)` for all
sufficiently large `n`. -/
theorem erdos_szemeredi_1983_power :
    ∃ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, (n : ℝ) ^ (1 + ε) < (Finset.sumProdMinCard 2 n : ℝ) :=
  Finset.exists_erdos_szemeredi_sum_product

/-- Nathanson (1997): explicit lower bound `0.00028 * n ^ (32 / 31) < f_2(n)` for all `n ≥ 1`. -/
theorem nathanson_1997_explicit (n : ℕ) (hn : 1 ≤ n) :
    (0.00028 : ℝ) * (n : ℝ) ^ ((32 : ℝ) / 31) < (Finset.sumProdMinCard 2 n : ℝ) :=
  Finset.nathanson_sum_product_explicit n hn

/-- Nathanson (1997): asymptotic sum-product exponent bound `ε = 1 / 31`. -/
theorem nathanson_1997_exponent : Finset.SumProductExponentBound (1 / 31) :=
  Finset.sumProdMinCard_two_ge_nathanson
/-- Ford (1998): asymptotic sum-product exponent bound `ε = 1 / 15`. -/
theorem ford_1998_exponent : Finset.SumProductExponentBound (1 / 15) :=
  Finset.sumProdMinCard_two_ge_ford
/-- Elekes (1997): asymptotic sum-product exponent bound `ε = 1 / 4`. -/
theorem elekes_1997_exponent : Finset.SumProductExponentBound (1 / 4) :=
  Finset.sumProdMinCard_two_ge_elekes
/-- Solymosi (2009): asymptotic sum-product exponent bound `ε = 1 / 3`. -/
theorem solymosi_2009_exponent : Finset.SumProductExponentBound (1 / 3) :=
  Finset.sumProdMinCard_two_ge_solymosi

/-- Bloom's (2025) sum-product exponent hypothesis (`arXiv:2501.0947`). -/
abbrev _root_.PaperLib.Finset.BloomSumProductHypothesis : Prop :=
  Finset.SumProductExponentBound (1 / 3 + 5 / 9813)

/-- Conditional corollary of `Finset.BloomSumProductHypothesis` (T. F. Bloom, `arXiv:2501.0947`):
for every `δ < 1 / 3 + 5 / 9813`, `n ^ (1 + δ) < f_2(n)` for all sufficiently large `n`. -/
theorem bloom_2025_strict_exponent (hBloom : Finset.BloomSumProductHypothesis) {δ : ℝ}
    (hδ : δ < 1 / 3 + 5 / 9813) :
    ∃ N : ℕ, ∀ n ≥ N, (n : ℝ) ^ (1 + δ) < (Finset.sumProdMinCard 2 n : ℝ) := by
  obtain ⟨N, hN⟩ := (Finset.sumProductExponentBound_iff _).mp
    hBloom ((1 / 3 + 5 / 9813 - δ) / 2) (by linarith)
  exact ⟨max N 2, fun n hn ↦ (Real.rpow_lt_rpow_of_exponent_lt
    (by exact_mod_cast (show 1 < n by have := le_max_right N 2; omega)) (by linarith)).trans_le
    (hN n ((le_max_left N 2).trans hn))⟩
end SumProduct

/-! ### Section 2: 2-Fold Sumsets, Arithmetic Progressions, Sidon Witness, and Theorem 1 -/

section TwoFoldSumsets
private lemma tri_succ (n : ℕ) : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  rw [show (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) by ring,
    Nat.add_mul_div_left _ _ (by norm_num)]

/-- Inverse theorem for 2-fold sumsets of integers: a `k`-element set `A ⊆ ℤ` (`k ≥ 1`) satisfies
`#(2 • A) = 2 * k - 1` if and only if `A` is a `k`-term arithmetic progression with nonzero common
difference. -/
theorem two_mul_sub_one_iff_isArithProg {A : Finset ℤ} {k : ℕ} (hcard : #A = k) (hk : 1 ≤ k) :
    #(2 • A) = 2 * k - 1 ↔
      ∃ a d : ℤ, d ≠ 0 ∧ A = (Finset.range k).image (fun i : ℕ ↦ a + (i : ℤ) * d) := by
  refine ⟨fun hsum ↦ by
    by_contra hnap
    have := Finset.card_nsmul_ge_mul_of_not_arithProg 2 (by rwa [hcard] : ¬ _); omega, ?_⟩
  rintro ⟨a, d, hd, rfl⟩
  have himg : 2 • ((Finset.range k).image fun i : ℕ ↦ a + (i : ℤ) * d) =
      (Finset.range (2 * k - 1)).image (fun m : ℕ ↦ 2 * a + (m : ℤ) * d) := by
    rw [two_nsmul]; ext z; simp only [Finset.mem_add, Finset.mem_image, Finset.mem_range]
    refine ⟨by rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨i + j, by omega, by
        push_cast; ring⟩, by
      rintro ⟨m, hm, rfl⟩
      by_cases hmk : m < k
      · exact ⟨a + (0 : ℕ) * d, ⟨0, by omega, rfl⟩, a + (m : ℤ) * d, ⟨m, hmk, rfl⟩, by ring⟩
      · refine ⟨a + ((k - 1 : ℕ) : ℤ) * d, ⟨k - 1, by omega, rfl⟩,
          a + ((m - (k - 1) : ℕ) : ℤ) * d, ⟨m - (k - 1), by omega, rfl⟩, ?_⟩
        have h2 : (((k - 1 : ℕ) : ℤ) + ((m - (k - 1) : ℕ) : ℤ)) = m := by omega
        linear_combination d * h2⟩
  rw [himg, Finset.card_image_of_injective _ (fun i j hij ↦ by
    rcases mul_eq_zero.mp (by linarith : ((i : ℤ) - j) * d = 0) with _ | _ <;> omega),
    Finset.card_range]

/-- Positive-difference formulation of `two_mul_sub_one_iff_isArithProg`. -/
theorem two_mul_sub_one_iff_isArithProg_pos {A : Finset ℤ} {k : ℕ} (hcard : #A = k) (hk : 1 ≤ k) :
    #(2 • A) = 2 * k - 1 ↔
      ∃ a d : ℤ, 0 < d ∧ A = (Finset.range k).image (fun i : ℕ ↦ a + (i : ℤ) * d) := by
  rw [two_mul_sub_one_iff_isArithProg hcard hk]
  refine ⟨fun ⟨a, d, hd, hEq⟩ ↦ (lt_or_gt_of_ne hd).elim (fun hdneg ↦ ?_) (⟨a, d, ·, hEq⟩),
    fun ⟨a, d, hd, hEq⟩ ↦ ⟨a, d, hd.ne', hEq⟩⟩
  refine ⟨a + ((k - 1 : ℕ) : ℤ) * d, -d, by omega, ?_⟩
  have hrev : ∀ i < k, a + ((k - 1 : ℕ) : ℤ) * d + ((k - 1 - i : ℕ) : ℤ) * -d = a + i * d :=
    fun i hi ↦ by rw [show ((k - 1 - i : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - i by omega]; ring
  rw [hEq]; ext x; simp only [Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨k - 1 - i, by omega, h ▸ hrev i hi⟩,
    fun ⟨j, hj, h⟩ ↦ ⟨k - 1 - j, by omega, h ▸ by
      simpa [show k - 1 - (k - 1 - j) = j by omega] using (hrev (k - 1 - j) (by omega)).symm⟩⟩

private lemma pow_three_add_inj {i₁ j₁ i₂ j₂ : ℕ} (h₁ : i₁ ≤ j₁) (h₂ : i₂ ≤ j₂)
    (heq : (3 : ℤ) ^ i₁ + (3 : ℤ) ^ j₁ = (3 : ℤ) ^ i₂ + (3 : ℤ) ^ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have heqN : 3 ^ i₁ + 3 ^ j₁ = 3 ^ i₂ + 3 ^ j₂ := by exact_mod_cast heq
  have hne : ∀ {a b c d : ℕ}, a ≤ b → b < d → 3 ^ a + 3 ^ b ≠ 3 ^ c + 3 ^ d :=
    fun {a b c d} hab hbd ↦ by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 3) hbd
      have := Nat.pow_le_pow_right (by norm_num : 0 < 3) hab; have : 0 < 3 ^ c := by positivity
      rw [pow_succ'] at *; omega
  obtain rfl : j₁ = j₂ :=
    le_antisymm (not_lt.mp fun h ↦ hne h₂ h heqN.symm) (not_lt.mp fun h ↦ hne h₁ h heqN)
  exact ⟨Nat.pow_right_injective (by norm_num : 2 ≤ 3) (show 3 ^ i₁ = 3 ^ i₂ by omega), rfl⟩
private lemma card_pairs_le (k : ℕ) :
    #((Finset.range k ×ˢ Finset.range k).filter fun p : ℕ × ℕ ↦ p.1 ≤ p.2) = k * (k + 1) / 2 := by
  have h : (Finset.range k ×ˢ Finset.range k).filter (fun p : ℕ × ℕ ↦ p.1 ≤ p.2) =
      (Finset.range k).biUnion fun j ↦ (Finset.range (j + 1)).image (·, j) := by
    ext ⟨i, j⟩; simp [Finset.mem_biUnion]; omega
  rw [h, Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h2
    exact hab (Prod.mk.inj h').2.symm)]
  simp only [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_range]
  clear h; induction k with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih, tri_succ]

/-- Sidon set witness `{1, 3, 3^2, ..., 3^(k-1)}`: all `k * (k + 1) / 2` pairwise 2-fold sums are
distinct. -/
theorem pow_three_sumset_card (k : ℕ) :
    #((Finset.range k).image fun i : ℕ ↦ (3 : ℤ) ^ i) = k ∧
    #(2 • ((Finset.range k).image fun i : ℕ ↦ (3 : ℤ) ^ i)) = k * (k + 1) / 2 := by
  have hinj : Function.Injective (fun i : ℕ ↦ (3 : ℤ) ^ i) := fun i j h ↦
    Nat.pow_right_injective (by norm_num : 2 ≤ 3) (by dsimp only at h; exact_mod_cast h)
  refine ⟨by rw [Finset.card_image_of_injective _ hinj, Finset.card_range], ?_⟩
  let S := (Finset.range k ×ˢ Finset.range k).filter fun p : ℕ × ℕ ↦ p.1 ≤ p.2
  have himg : 2 • ((Finset.range k).image fun i : ℕ ↦ (3 : ℤ) ^ i) =
      S.image (fun p : ℕ × ℕ ↦ (3 : ℤ) ^ p.1 + (3 : ℤ) ^ p.2) := by
    rw [two_nsmul]; ext z; simp only [Finset.mem_add, Finset.mem_image, Finset.mem_range, S,
      Finset.mem_filter, Finset.mem_product]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
      exact (le_total i j).elim (fun h ↦ ⟨(i, j), ⟨⟨hi, hj⟩, h⟩, rfl⟩)
        (fun h ↦ ⟨(j, i), ⟨⟨hj, hi⟩, h⟩, add_comm _ _⟩)
    · rintro ⟨⟨i, j⟩, ⟨⟨hi, hj⟩, _⟩, rfl⟩; exact ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
  rw [himg, Finset.card_image_of_injOn (fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ heq ↦ by
    simp only [Finset.mem_coe, S, Finset.mem_filter] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := pow_three_add_inj h₁.2 h₂.2 heq; rfl), card_pairs_le]

/-- Exact characterization of the 2-fold integer sumset size set: for every positive integer `k`,
`sumsetSizeSet ℤ 2 k = Set.Icc (2 * k - 1) ((k ^ 2 + k) / 2)`. -/
theorem theorem1_sumsetSizeSet_two (k : ℕ) (hk : 1 ≤ k) :
    Finset.sumsetSizeSet ℤ 2 k = Set.Icc (2 * k - 1) ((k ^ 2 + k) / 2) := by
  rw [Finset.two_sumsetSizeSet_int_eq hk, show k * (k + 1) = k ^ 2 + k by ring]
end TwoFoldSumsets

/-! ### Section 3: Theorem 2 — Explicit Algorithm and Exponential-Time TM2 Witness -/

section Theorem2ExpTime
/-- Number of doubling steps `j₀` taken by the 2-fold sumset witness algorithm on input `(k, t)`. -/
def twoFoldStepCount (k t : ℕ) : ℕ :=
  ((List.range (k - 2)).filter fun j ↦
    decide (3 * (k - j - 1) + (j * k - j * (j - 1) / 2) < t)).length
/-- Definitional unfolding of `twoFoldStepCount`. -/
theorem twoFoldStepCount_def (k t : ℕ) : twoFoldStepCount k t =
    ((List.range (k - 2)).filter fun j ↦
      decide (3 * (k - j - 1) + (j * k - j * (j - 1) / 2) < t)).length := rfl

/-- Explicit witness algorithm producing a `k`-element list of integers in `[0, 2 ^ k - 1]` with
2-fold sumset size `t` whenever `1 ≤ k` and `2 * k - 1 ≤ t ≤ k * (k + 1) / 2` (and `[]` outside
the valid range). -/
def twoFoldWitnessList (k t : ℕ) : List ℕ :=
  if 1 ≤ k ∧ 2 * k - 1 ≤ t ∧ t ≤ k * (k + 1) / 2 then
    let j₀ := twoFoldStepCount k t; let k' := k - j₀
    let t' := t - (j₀ * k - j₀ * (j₀ - 1) / 2)
    List.range (k' - 1) ++ [k' - 1 + (t' - (2 * k' - 1))] ++
      (List.range j₀).map (fun i ↦ 2 ^ (k' + 1 + i) - 1)
  else []
/-- Definitional unfolding of `twoFoldWitnessList`. -/
theorem twoFoldWitnessList_def (k t : ℕ) : twoFoldWitnessList k t =
    if 1 ≤ k ∧ 2 * k - 1 ≤ t ∧ t ≤ k * (k + 1) / 2 then
      let j₀ := twoFoldStepCount k t; let k' := k - j₀
      let t' := t - (j₀ * k - j₀ * (j₀ - 1) / 2)
      List.range (k' - 1) ++ [k' - 1 + (t' - (2 * k' - 1))] ++
        (List.range j₀).map (fun i ↦ 2 ^ (k' + 1 + i) - 1)
    else [] := rfl

private lemma tri_succ_sub (j : ℕ) : (j + 1) * j / 2 = j * (j - 1) / 2 + j := by
  cases j with | zero => simp | succ m => simpa [mul_comm] using tri_succ m
private lemma sub_tri_le (k j : ℕ) (hjk : j ≤ k) : j * (j - 1) / 2 ≤ j * k := by
  have : j * (j - 1) ≤ 2 * (j * k) := (by nlinarith [Nat.sub_le j 1]); omega
private lemma thresh_succ (n j : ℕ) (hj : j ≤ n) :
    3 * (n + 1 - (j + 1) - 1) + ((j + 1) * (n + 1) - (j + 1) * (j + 1 - 1) / 2) =
      3 * (n - j - 1) + (j * n - j * (j - 1) / 2) + (n + 1) := by
  rw [Nat.add_sub_cancel, tri_succ_sub j]; have := sub_tri_le n j hj
  have : (j + 1) * (n + 1) = j * n + j + (n + 1) := (by ring); omega
private lemma twoFoldStepCount_eq_zero {n t : ℕ} (ht : t ≤ 3 * n) :
    twoFoldStepCount (n + 1) t = 0 := by
  have hge : ∀ j, j + 2 ≤ n + 1 →
      3 * n ≤ 3 * (n + 1 - j - 1) + (j * (n + 1) - j * (j - 1) / 2) := fun j hj ↦ by
    induction j with | zero => simp | succ m ih =>
      have := ih (by omega); rw [Nat.add_sub_cancel, tri_succ_sub m]
      have := sub_tri_le (n + 1) m (by omega)
      have : (m + 1) * (n + 1) = m * (n + 1) + (n + 1) := (by ring); omega
  rw [twoFoldStepCount_def, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro j hj; have := hge j (by rw [List.mem_range] at hj; omega)
  simp only [decide_eq_true_eq]; omega
private lemma twoFoldStepCount_succ {n t : ℕ} (hn : 2 ≤ n) (ht : 3 * n < t) :
    twoFoldStepCount (n + 1) t = twoFoldStepCount n (t - (n + 1)) + 1 := by
  rw [twoFoldStepCount_def, twoFoldStepCount_def, show n + 1 - 2 = (n - 2) + 1 by omega,
    List.range_succ_eq_map, List.filter_cons,
    show decide (3 * (n + 1 - 0 - 1) + (0 * (n + 1) - 0 * (0 - 1) / 2) < t) = true by
      simp only [Nat.sub_zero, Nat.add_sub_cancel, zero_mul, Nat.zero_div, Nat.add_zero,
        decide_eq_true_eq]; omega]
  simp only [↓reduceIte, List.length_cons, List.filter_map, List.length_map]
  congr 2; refine List.filter_congr fun j hj ↦ ?_; rw [List.mem_range] at hj
  simp only [Function.comp_apply, Nat.succ_eq_add_one, thresh_succ n j (by omega), decide_eq_decide]
  omega

/-- Correctness specification of `twoFoldWitnessList`: for every `k ≥ 1` and
`t ∈ [2k - 1, k(k + 1)/2]`, `(twoFoldWitnessList k t).toFinset` is a `k`-element subset of
`[0, 2 ^ k - 1]` with 2-fold sumset size `t`. -/
theorem twoFoldWitnessList_spec {k t : ℕ} (hk : 1 ≤ k)
    (ht : t ∈ Set.Icc (2 * k - 1) (k * (k + 1) / 2)) :
    (twoFoldWitnessList k t).toFinset ⊆ Finset.Icc 0 (2 ^ k - 1) ∧
    #(twoFoldWitnessList k t).toFinset = k ∧
    #(2 • (twoFoldWitnessList k t).toFinset) = t := by
  induction k, hk using Nat.le_induction generalizing t with
  | base =>
    simp only [Set.mem_Icc] at ht; obtain rfl : t = 1 := by omega
    rw [show twoFoldWitnessList 1 1 = [0] by simp [twoFoldWitnessList_def, twoFoldStepCount_def]]
    exact ⟨by decide, by decide, by decide⟩
  | succ n hn ih =>
    simp only [Set.mem_Icc] at ht
    have hcond : 1 ≤ n + 1 ∧ 2 * (n + 1) - 1 ≤ t ∧ t ≤ (n + 1) * (n + 1 + 1) / 2 :=
      ⟨by omega, ht.1, ht.2⟩
    by_cases hsmall : t ≤ 3 * n
    · set r : ℕ := t - (2 * n + 1); set m : ℕ := n + r
      rw [show (twoFoldWitnessList (n + 1) t).toFinset = insert m (Finset.range n) by
        rw [twoFoldWitnessList_def]; simp only [hcond, and_self, ↓reduceIte,
          twoFoldStepCount_eq_zero hsmall, Nat.sub_zero, zero_mul, Nat.zero_div, Nat.add_sub_cancel,
          List.range_zero, List.map_nil, List.append_nil]
        ext x; simp [m, r, show 2 * (n + 1) - 1 = 2 * n + 1 by omega, or_comm]]
      have h2pow : 2 * n < 2 ^ (n + 1) := by
        have := Nat.lt_two_pow_self (n := n); rw [pow_succ']; omega
      have hsum : 2 • insert m (Finset.range n) =
          insert (2 * m) (Finset.Icc 0 (2 * n - 1 + r)) := by
        rw [two_nsmul]; ext z
        simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_range, Finset.mem_Icc]
        refine ⟨fun ⟨_, hx, _, hy, _⟩ ↦ by rcases hx with rfl | _ <;> rcases hy with rfl | _ <;>
          omega, ?_⟩
        rintro (rfl | ⟨_, hz1⟩)
        · exact ⟨m, Or.inl rfl, m, Or.inl rfl, by ring⟩
        · exact if h1 : z < n then ⟨0, Or.inr (by omega), z, Or.inr h1, zero_add z⟩
            else if h2 : z ≤ 2 * n - 2 then
              ⟨n - 1, Or.inr (by omega), z - (n - 1), Or.inr (by omega), by omega⟩
            else ⟨m, Or.inl rfl, z - m, Or.inr (by omega), by omega⟩
      refine ⟨fun x hx ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, by
          simp only [Finset.mem_insert, Finset.mem_range] at hx; omega⟩,
        by rw [Finset.card_insert_of_notMem (by simp [m]), Finset.card_range], ?_⟩
      rw [hsum, Finset.card_insert_of_notMem (by simp only [Finset.mem_Icc]; omega), Nat.card_Icc]
      omega
    · have htri : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := tri_succ n
      have hn2 : 2 ≤ n := by
        by_contra; obtain rfl : n = 1 := Nat.le_antisymm (by omega) hn; norm_num at ht; omega
      have hcond' : 1 ≤ n ∧ 2 * n - 1 ≤ t - (n + 1) ∧ t - (n + 1) ≤ n * (n + 1) / 2 :=
        ⟨hn, by omega, by omega⟩
      set j₁ := twoFoldStepCount n (t - (n + 1)) with hj1
      have hj1_le : j₁ ≤ n - 2 := (List.length_filter_le _ _).trans (by simp)
      have hlist : twoFoldWitnessList (n + 1) t =
          twoFoldWitnessList n (t - (n + 1)) ++ [2 ^ (n + 1) - 1] := by
        rw [twoFoldWitnessList_def, twoFoldWitnessList_def]
        simp only [hcond, hcond', and_self, ↓reduceIte,
          twoFoldStepCount_succ (t := t) hn2 (by omega), ← hj1, Nat.add_sub_cancel]
        rw [show t - ((j₁ + 1) * (n + 1) - (j₁ + 1) * j₁ / 2) =
            t - (n + 1) - (j₁ * n - j₁ * (j₁ - 1) / 2) by
              rw [tri_succ_sub j₁]; have := sub_tri_le n j₁ (by omega)
              have : (j₁ + 1) * (n + 1) = j₁ * n + j₁ + (n + 1) := (by ring); omega,
          show n + 1 - (j₁ + 1) = n - j₁ by omega, List.range_succ, List.map_append,
          List.map_cons, List.map_nil, show n - j₁ + 1 + j₁ = n + 1 by omega]
        simp only [List.append_assoc]
      obtain ⟨hA'_sub, hA'_card, hA'_sum⟩ := ih (t := t - (n + 1)) ⟨by omega, by omega⟩
      set A' := (twoFoldWitnessList n (t - (n + 1))).toFinset; set b : ℕ := 2 ^ (n + 1) - 1
      rw [show (twoFoldWitnessList (n + 1) t).toFinset = insert b A' by
        rw [hlist]; ext x; simp [A', b]]
      have hpow : 1 ≤ 2 ^ n ∧ b = 2 * 2 ^ n - 1 :=
        ⟨Nat.one_le_pow n 2 (by norm_num), by dsimp [b]; rw [pow_succ']⟩
      have hlt : ∀ x ∈ A', x < 2 ^ n := fun _ hx ↦ by
        have := (Finset.mem_Icc.mp (hA'_sub hx)).2; omega
      have h2lt : ∀ z ∈ 2 • A', z < b := fun _ hz ↦ by
        rw [two_nsmul, Finset.mem_add] at hz; obtain ⟨_, hx, _, hy, rfl⟩ := hz
        have := hlt _ hx; have := hlt _ hy; omega
      have hsplit : 2 • insert b A' = (2 • A') ∪ (A'.image (· + b)) ∪ {b + b} := by
        rw [two_nsmul, two_nsmul]; ext z; simp only [Finset.mem_add, Finset.mem_insert,
          Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
        refine ⟨by rintro ⟨x, rfl | hx, y, rfl | hy, h⟩ <;> [exact Or.inr h.symm;
          exact Or.inl (Or.inr ⟨y, hy, by omega⟩); exact Or.inl (Or.inr ⟨x, hx, h⟩);
          exact Or.inl (Or.inl ⟨x, hx, y, hy, h⟩)],
          by rintro ((⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, rfl⟩) | rfl) <;>
            [exact ⟨x, Or.inr hx, y, Or.inr hy, rfl⟩; exact ⟨x, Or.inr hx, b, Or.inl rfl, rfl⟩;
             exact ⟨b, Or.inl rfl, b, Or.inl rfl, rfl⟩]⟩
      refine ⟨fun x hx ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_insert.mp hx).elim
          (fun h ↦ h.le) (fun hx' ↦ by have := hlt _ hx'; omega)⟩,
        by rw [Finset.card_insert_of_notMem (fun hb ↦ by have := hlt _ hb; omega), hA'_card], ?_⟩
      rw [hsplit, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr fun hm ↦
          (Finset.mem_union.mp hm).elim (fun h1 ↦ by have := h2lt (b + b) h1; omega)
            (fun h2 ↦ by obtain ⟨_, hx, _⟩ := Finset.mem_image.mp h2; have := hlt _ hx; omega)),
        Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2; have := h2lt _ h1; omega),
        Finset.card_image_of_injective _ (add_left_injective b), Finset.card_singleton,
        hA'_sum, hA'_card]; omega

/-- Binary disjoint-sum encoding of pairs `(k, t) : ℕ × ℕ` via `Computability.encodingNatBool`. -/
def encodeNatPair : ℕ × ℕ → List (Bool ⊕ Bool) :=
  Computability.encodeProdList Computability.encodingNatBool.encode
    Computability.encodingNatBool.encode
/-- Definitional unfolding of `encodeNatPair`. -/
theorem encodeNatPair_def (p : ℕ × ℕ) :
    encodeNatPair p = Computability.encodeProdList Computability.encodingNatBool.encode
      Computability.encodingNatBool.encode p := rfl

/-- Self-delimiting binary encoding of a natural number via doubled bits `[true, b]` and
terminator `[false, false]`. -/
def encodeNatDelim (n : ℕ) : List Bool :=
  (Computability.encodeNat n).flatMap (fun b ↦ [true, b]) ++ [false, false]
/-- Definitional unfolding of `encodeNatDelim`. -/
theorem encodeNatDelim_def (n : ℕ) : encodeNatDelim n =
    (Computability.encodeNat n).flatMap (fun b ↦ [true, b]) ++ [false, false] := rfl

/-- Self-delimiting binary encoding of `List ℕ` as a flat `List Bool`. -/
def encodeNatList (L : List ℕ) : List Bool := L.flatMap encodeNatDelim
/-- Definitional unfolding of `encodeNatList`. -/
theorem encodeNatList_def (L : List ℕ) : encodeNatList L = L.flatMap encodeNatDelim := rfl

private def decodeBitsDelim : List Bool → Option (List Bool × List Bool)
  | false :: false :: rest => some ([], rest)
  | true :: b :: rest => (decodeBitsDelim rest).map (fun p ↦ (b :: p.1, p.2))
  | _ => none
private lemma decodeBitsDelim_append (bs rest : List Bool) :
    decodeBitsDelim (bs.flatMap (fun b ↦ [true, b]) ++ [false, false] ++ rest) =
      some (bs, rest) := by
  induction bs with | nil => rfl | cons b bs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, decodeBitsDelim, ih]; rfl

/-- Injectivity of `encodeNatList`: distinct `List ℕ` values have distinct binary encodings. -/
theorem encodeNatList_injective : Function.Injective encodeNatList := by
  have hdec : ∀ a as, decodeBitsDelim (encodeNatList (a :: as)) =
      some (Computability.encodeNat a, encodeNatList as) := fun a as ↦ by
    simpa [encodeNatList_def, encodeNatDelim_def, List.append_assoc] using
      decodeBitsDelim_append (Computability.encodeNat a) (encodeNatList as)
  intro L₁ L₂ h; induction L₁ generalizing L₂ with
  | nil => cases L₂ with | nil => rfl | cons a as =>
      have h1 := hdec a as; rw [← h] at h1; simp [encodeNatList_def, decodeBitsDelim] at h1
  | cons a₁ as₁ ih => cases L₂ with
    | nil => have h1 := hdec a₁ as₁; rw [h] at h1; simp [encodeNatList_def, decodeBitsDelim] at h1
    | cons a₂ as₂ =>
      have hp := Option.some.inj ((h ▸ hdec a₁ as₁).symm.trans (hdec a₂ as₂))
      exact congrArg₂ List.cons (by simpa using congrArg Computability.decodeNat (Prod.mk.inj hp).1)
        (ih (Prod.mk.inj hp).2)

/-! #### Polynomial-time unary machine for `encodeNatList (twoFoldWitnessList k t)` -/

section UnaryPolyTime
open Computability
private def incBinRec : List Bool → List Bool
  | [] => [true] | false :: bs => true :: bs | true :: bs => false :: incBinRec bs
private lemma incBinRec_encodeNat (n : ℕ) : incBinRec (encodeNat n) = encodeNat (n + 1) := by
  have hpos : ∀ p : PosNum, incBinRec (encodePosNum p) = encodePosNum p.succ := fun p ↦ by
    induction p with | one => rfl | bit0 _ => rfl | bit1 _ ih =>
      simp [encodePosNum, PosNum.succ, incBinRec, ih]
  change incBinRec (encodeNum (n : Num)) = encodeNum ((n + 1 : ℕ) : Num)
  rw [Nat.cast_add, Nat.cast_one, Num.add_one]
  cases (n : Num) with | zero => rfl | pos p => exact hpos p
private lemma length_encodeNat_le (n : ℕ) : (encodeNat n).length ≤ n := by
  have hpos : ∀ p : PosNum, (encodePosNum p).length ≤ (p : ℕ) := fun p ↦ by
    induction p with
    | one => simp [encodePosNum]
    | bit0 m ih =>
      simp only [encodePosNum, List.length_cons, PosNum.cast_bit0]
      have : 0 < (m : ℕ) := PosNum.cast_pos m; omega
    | bit1 m ih => simp only [encodePosNum, List.length_cons, PosNum.cast_bit1]; omega
  change (encodeNum (n : Num)).length ≤ n; rw [← Num.to_of_nat n]
  cases (n : Num) with | zero => simp [encodeNum] | pos p => simpa [encodeNum] using hpos p
private lemma encodeNatDelim_pow_two_sub_one (e : ℕ) :
    encodeNatDelim (2 ^ e - 1) = List.replicate (e + e) true ++ [false, false] := by
  have hpos : ∀ m : ℕ, (decodePosNum (List.replicate (m + 1) true) : ℕ) = 2 ^ (m + 1) - 1 ∧
      encodePosNum (decodePosNum (List.replicate (m + 1) true)) = List.replicate (m + 1) true := by
    intro m; induction m with | zero => simp [decodePosNum, encodePosNum] | succ m ih =>
      rw [show decodePosNum (List.replicate (m + 2) true) =
        PosNum.bit1 (decodePosNum (List.replicate (m + 1) true)) by
          simp [List.replicate_succ, decodePosNum],
        PosNum.cast_bit1, encodePosNum, ih.1, ih.2, List.replicate_succ]
      have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ 2 (by norm_num)
      exact ⟨by rw [pow_succ']; omega, rfl⟩
  have henc : encodeNat (2 ^ e - 1) = List.replicate e true := by
    cases e with | zero => simp [encodeNat, encodeNum] | succ m =>
      obtain ⟨hval, he⟩ := hpos m; let p := decodePosNum (List.replicate (m + 1) true)
      rw [← hval]; change encodeNum ((p : ℕ) : Num) = _; rw [PosNum.of_to_nat p]; exact he
  rw [encodeNatDelim_def, henc]; clear henc hpos; congr 1
  induction e with | zero => rfl | succ m ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih,
      show m + 1 + (m + 1) = m + m + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]; rfl
private lemma all_range_cons (b : Bool) (bs : List Bool) (i : ℕ) :
    (List.range (i + 1)).all (fun j ↦ (b :: bs).getD j false) =
      (b && (List.range i).all (fun j ↦ bs.getD j false)) := by
  rw [List.range_succ_eq_map, List.all_cons, List.all_map]; simp [Function.comp_def]
private lemma incBin_formula_eq (L : List Bool) :
    ((List.range L.length).map fun i ↦ if (List.range i).all (fun j ↦ L.getD j false) then
        !(L.getD i false) else L.getD i false) ++
      (if (List.range L.length).all (fun j ↦ L.getD j false) then [true] else []) =
      incBinRec L := by
  induction L with | nil => rfl | cons b bs ih =>
    rw [List.length_cons, all_range_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    cases b
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.range_zero, List.all_nil,
        List.getD_cons_zero, Bool.not_false, List.append_nil, incBinRec]
      congr 1; refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply, Nat.succ_eq_add_one,
        all_range_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.getD_cons_succ]
      simp [List.getElem?_eq_getElem hi]
    · simp only [Bool.true_and, List.range_zero, List.all_nil, ↓reduceIte, List.getD_cons_zero,
        Bool.not_true, List.cons_append, incBinRec]
      congr 1; rw [← ih]; congr 1; refine List.map_congr_left fun i _ ↦ ?_
      simp only [Function.comp_apply, Nat.succ_eq_add_one, all_range_cons, Bool.true_and,
        List.getD_cons_succ]
private lemma computableInPolyTime_encodeNatDelim_unary :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) encodeNatDelim := by
  let LB := (id : List Bool → List Bool); let enc := encodeProdList LB unaryUnit
  let getD := computableInPolyTime_list_getD; let app := computableInPolyTime_list_append
  let hLen := computableInPolyTime_length LB
  have hAll := (computableInPolyTime_snd LB unaryUnit).forall_lt
    ((((computableInPolyTime_fst enc unaryUnit).comp (computableInPolyTime_fst LB unaryUnit)).prodMk
      (computableInPolyTime_snd enc unaryUnit)).comp getD)
  have hInc : ComputableInPolyTime LB LB incBinRec :=
    ((hLen.build_bool_list (ComputableInPolyTime.ite hAll getD.not getD)).prodMk
      (ComputableInPolyTime.ite (((computableInPolyTime_id LB).prodMk hLen).comp hAll)
        (computableInPolyTime_const LB LB [true])
        (computableInPolyTime_const LB LB []))).comp app |>.of_eq incBin_formula_eq
  have hinv : ∀ (x j : ℕ),
      iterUnary (incBinRec ∘ Prod.snd : (ℕ × ℕ) × List Bool → List Bool) (fun _ ↦ []) x j =
        encodeNat j := fun x j ↦ by
    induction j with | zero => simp [encodeNat, encodeNum] | succ k ih =>
      rw [iterUnary_succ, Function.comp_apply, ih]; exact incBinRec_encodeNat k
  have hEncNat : ComputableInPolyTime unaryUnit LB encodeNat :=
    ((computableInPolyTime_id unaryUnit).iterate_unary (computableInPolyTime_const unaryUnit LB [])
      ((computableInPolyTime_snd _ LB).comp hInc) Polynomial.X fun x j hj ↦ by
        rw [hinv x j, Polynomial.eval_X, length_unaryUnit]; exact (length_encodeNat_le j).trans hj
      ).of_eq fun x ↦ hinv x x
  have hdbl : ComputableInPolyTime LB LB (fun L ↦ L.flatMap fun b ↦ [true, b]) :=
    (hLen.build_flatMap_bool (((computableInPolyTime_const enc encodeBool true).prodMk
      (getD.comp computableInPolyTime_list_encodeBool_to_list)).comp
        computableInPolyTime_list_cons)).of_eq fun L ↦ by
      dsimp only [LB, id_eq]; induction L with | nil => rfl | cons b bs ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
          List.flatMap_cons]; simp [← ih]
  exact (((hEncNat.comp hdbl).prodMk
    (computableInPolyTime_const unaryUnit LB [false, false])).comp app).of_eq fun _ ↦ rfl
private lemma compBin {α αΓ β βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f g : α → ℕ} {op : ℕ × ℕ → β}
    (hop : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) eb op)
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea eb (fun x ↦ op (f x, g x)) := (hf.prodMk hg).comp hop
private lemma computableInPolyTime_twoFoldWitnessList_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
      (fun p : ℕ × ℕ ↦ encodeNatList (twoFoldWitnessList p.1 p.2)) := by
  let U := unaryUnit; let UU := encodeProdList U U; let LB := (id : List Bool → List Bool)
  let UUU := encodeProdList UU U; let hk := computableInPolyTime_fst U U
  let ht := computableInPolyTime_snd U U; let cU (n : ℕ) := computableInPolyTime_const UU U n
  let cQ (n : ℕ) := computableInPolyTime_const UUU U n; let app := computableInPolyTime_list_append
  let encD := computableInPolyTime_encodeNatDelim_unary; let fstQ := computableInPolyTime_fst UU U
  let oA := computableInPolyTime_add_unary; let oS := computableInPolyTime_sub_unary
  let oM := computableInPolyTime_mul_unary; let oD := computableInPolyTime_div_unary
  let oLe := computableInPolyTime_le_unary; let oLt := computableInPolyTime_lt_unary
  let qk := fstQ.comp hk; let qt := fstQ.comp ht; let qj := computableInPolyTime_snd UU U
  have hValid := ((compBin oLe (cU 1) hk).and
      (compBin oLe (compBin oS (compBin oM (cU 2) hk) (cU 1)) ht)).and
    (compBin oLe ht (compBin oD (compBin oM hk (compBin oA hk (cU 1))) (cU 2)))
  have hThresh := compBin oA (compBin oM (cQ 3) (compBin oS (compBin oS qk qj) (cQ 1)))
    (compBin oS (compBin oM qj qk) (compBin oD (compBin oM qj (compBin oS qj (cQ 1))) (cQ 2)))
  have hJ0 : ComputableInPolyTime UU U (fun p : ℕ × ℕ ↦ twoFoldStepCount p.1 p.2) :=
    (compBin oS hk (cU 2)).count_lt (compBin oLt hThresh qt)
  have hK' := compBin oS hk hJ0
  have hT' := compBin oS ht
    (compBin oS (compBin oM hJ0 hk) (compBin oD (compBin oM hJ0 (compBin oS hJ0 (cU 1))) (cU 2)))
  have hM := compBin oA (compBin oS hK' (cU 1))
    (compBin oS hT' (compBin oS (compBin oM (cU 2) hK') (cU 1)))
  have hPowEnc : ComputableInPolyTime U LB (fun e ↦ encodeNatDelim (2 ^ e - 1)) :=
    ((((compBin oA (computableInPolyTime_id U) (computableInPolyTime_id U)).prodMk
      (computableInPolyTime_const U encodeBool true)).comp
        computableInPolyTime_list_replicate).prodMk
      (computableInPolyTime_const U LB [false, false])).comp
      app |>.of_eq fun e ↦ (encodeNatDelim_pow_two_sub_one e).symm
  have hAll := (((((compBin oS hK' (cU 1)).build_flatMap_bool (qj.comp encD)).prodMk
      (hM.comp encD)).comp app).prodMk (hJ0.build_flatMap_bool
      ((compBin oA (compBin oA (fstQ.comp hK') (cQ 1)) qj).comp hPowEnc))).comp app
  refine (ComputableInPolyTime.ite hValid hAll (computableInPolyTime_const UU LB [])).of_eq ?_
  rintro ⟨k, t⟩; dsimp only [Function.comp_apply]; rw [twoFoldWitnessList_def]
  by_cases hc : 1 ≤ k ∧ 2 * k - 1 ≤ t ∧ t ≤ k * (k + 1) / 2
  · simp only [hc, and_self, decide_true, Bool.and_self, ↓reduceIte, encodeNatList_def,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map]
  · have hfl : ((decide (1 ≤ k) && decide (2 * k - 1 ≤ t)) && decide (t ≤ k * (k + 1) / 2)) =
        false := by simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hc, hfl, Bool.false_eq_true, ↓reduceIte]; rfl
end UnaryPolyTime

/-! #### Exponential-time binary-to-unary `FinTM2` and sequential composition -/

section ExpTimeTM2
open Computability Turing StateTransition
private def evalMSB : List Bool → ℕ → ℕ
  | [], v => v | b :: bs, v => evalMSB bs (2 * v + if b then 1 else 0)
private lemma evalMSB_append (bs cs : List Bool) (v : ℕ) :
    evalMSB (bs ++ cs) v = evalMSB cs (evalMSB bs v) := by
  induction bs generalizing v with | nil => rfl | cons _ _ ih => exact ih _
private lemma evalMSB_encodeNat_rev (n : ℕ) : evalMSB (encodeNat n).reverse 0 = n := by
  have hpos : ∀ p : PosNum, evalMSB (encodePosNum p).reverse 0 = (p : ℕ) := fun p ↦ by
    induction p with
    | one => rfl
    | bit0 _ ih => simp [encodePosNum, evalMSB_append, ih, evalMSB, PosNum.cast_bit0]; omega
    | bit1 _ ih => simp [encodePosNum, evalMSB_append, ih, evalMSB, PosNum.cast_bit1]; omega
  change evalMSB (encodeNum (n : Num)).reverse 0 = n; conv_rhs => rw [← Num.to_of_nat n]
  cases (n : Num) with | zero => rfl | pos p => simpa [encodeNum] using hpos p
private lemma evalMSB_lt (bs : List Bool) (v : ℕ) : evalMSB bs v < (v + 1) * 2 ^ bs.length := by
  induction bs generalizing v with | nil => simp [evalMSB] | cons b bs ih =>
    simp only [evalMSB, List.length_cons, pow_succ']; have h := ih (2 * v + if b then 1 else 0)
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> nlinarith
private abbrev B2UΓ : Fin 6 → Type
  | 0 => Bool ⊕ Bool | 1 | 2 => Bool | 3 | 4 => Unit | 5 => Unit ⊕ Unit
private abbrev B2Uσ := Bool × Bool × Option (Bool ⊕ Bool)
private abbrev b2uL (f : B2Uσ → B2Uσ) (l : Fin 5) : TM2.Stmt B2UΓ (Fin 5) B2Uσ :=
  .load f (.goto fun _ ↦ l)
private abbrev b2uG (a b : Bool) (l : Fin 5) := b2uL (fun _ ↦ (a, b, none)) l
private abbrev b2uBitL (s : B2Uσ) : Bool := match s.2.2 with | some (.inl b) => b | _ => false
private abbrev b2uBitR (s : B2Uσ) : Bool := match s.2.2 with | some (.inr b) => b | _ => false
private def b2uProg : Fin 5 → TM2.Stmt B2UΓ (Fin 5) B2Uσ
  | 0 => .pop 0 (fun _ o ↦ (false, false, o)) (.branch (·.2.2.isSome)
      (.branch (fun s ↦ match s.2.2 with | some (.inl _) => true | _ => false)
        (.push 1 b2uBitL (b2uG false false 0)) (.push 2 b2uBitR (b2uG false false 0)))
      (b2uG false false 1))
  | 1 => .branch (·.1)
      (.pop 1 (fun _ o ↦ (true, false, o.map .inl)) (.branch (·.2.2.isSome)
        (b2uL (fun s ↦ (true, b2uBitL s, none)) 2) (b2uG true false 4)))
      (.pop 2 (fun _ o ↦ (false, false, o.map .inl)) (.branch (·.2.2.isSome)
        (b2uL (fun s ↦ (false, b2uBitL s, none)) 2) (b2uG false false 4)))
  | 2 => .pop 3 (fun s o ↦ (s.1, s.2.1, o.map fun _ ↦ .inl false)) (.branch (·.2.2.isSome)
      (.push 4 (fun _ ↦ ()) (.push 4 (fun _ ↦ ()) (b2uL (fun s ↦ (s.1, s.2.1, none)) 2)))
      (b2uL (fun s ↦ (s.1, s.2.1, none)) 3))
  | 3 => .pop 4 (fun s o ↦ (s.1, s.2.1, o.map fun _ ↦ .inl false)) (.branch (·.2.2.isSome)
      (.push 3 (fun _ ↦ ()) (b2uL (fun s ↦ (s.1, s.2.1, none)) 3))
      (.branch (·.2.1) (.push 3 (fun _ ↦ ()) (b2uL (fun s ↦ (s.1, false, none)) 1))
        (b2uL (fun s ↦ (s.1, false, none)) 1)))
  | 4 => .pop 3 (fun s o ↦ (s.1, false, o.map fun _ ↦ .inl false)) (.branch (·.2.2.isSome)
      (.branch (·.1) (.push 5 (fun _ ↦ .inl ()) (b2uG true false 4))
        (.push 5 (fun _ ↦ .inr ()) (b2uG false false 4)))
      (.branch (·.1) (.load (fun _ ↦ (false, false, none)) .halt) (b2uG true false 1)))
private def b2uStk (u0 : List (Bool ⊕ Bool)) (u1 u2 : List Bool) (v3 v4 : ℕ)
    (u5 : List (Unit ⊕ Unit)) : ∀ k : Fin 6, List (B2UΓ k)
  | 0 => u0 | 1 => u1 | 2 => u2 | 3 => List.replicate v3 () | 4 => List.replicate v4 () | 5 => u5
private def b2uCfg (l : Option (Fin 5)) (isK bit : Bool) (u0 : List (Bool ⊕ Bool))
    (u1 u2 : List Bool) (v3 v4 : ℕ) (u5 : List (Unit ⊕ Unit)) : TM2.Cfg B2UΓ (Fin 5) B2Uσ :=
  ⟨l, (isK, bit, none), b2uStk u0 u1 u2 v3 v4 u5⟩
private abbrev b2uRun (s : ℕ) := (flip bind (TM2.step b2uProg))^[s]
private lemma b2u_split (u0 : List (Bool ⊕ Bool)) (u1 u2 : List Bool) :
    ∃ s ≤ u0.length + 1, b2uRun s (some (b2uCfg (some 0) false false u0 u1 u2 0 0 [])) =
      some (b2uCfg (some 1) false false [] ((u0.filterMap Sum.getLeft?).reverse ++ u1)
        ((u0.filterMap Sum.getRight?).reverse ++ u2) 0 0 []) := by
  induction u0 generalizing u1 u2 with
  | nil => exact ⟨1, le_rfl, congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)⟩
  | cons ch cs ih =>
    rw [List.length_cons, Nat.add_right_comm]; cases ch with
    | inl b =>
      simp only [List.filterMap_cons, Sum.getLeft?_inl, Sum.getRight?_inl, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      refine exists_iterate_step ?_ (ih (b :: u1) u2)
      exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
    | inr b =>
      simp only [List.filterMap_cons, Sum.getLeft?_inr, Sum.getRight?_inr, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      refine exists_iterate_step ?_ (ih u1 (b :: u2))
      exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
private lemma b2u_double (isK bit : Bool) (u1 u2 : List Bool) (v3 v4 : ℕ)
    (u5 : List (Unit ⊕ Unit)) :
    ∃ s ≤ v3 + 1, b2uRun s (some (b2uCfg (some 2) isK bit [] u1 u2 v3 v4 u5)) =
      some (b2uCfg (some 3) isK bit [] u1 u2 0 (v4 + 2 * v3) u5) := by
  induction v3 generalizing v4 with
  | zero => exact ⟨1, le_rfl, congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)⟩
  | succ v ih =>
    rw [Nat.add_right_comm, show v4 + 2 * (v + 1) = (v4 + 2) + 2 * v by omega]
    refine exists_iterate_step ?_ (ih (v4 + 2))
    exact congrArg some (cfg_ext rfl rfl fun i ↦ by
      fin_cases i <;> simp [b2uProg, b2uCfg, b2uStk, TM2.stepAux, List.replicate_succ])
private lemma b2u_restore (isK bit : Bool) (u1 u2 : List Bool) (v3 v4 : ℕ)
    (u5 : List (Unit ⊕ Unit)) :
    ∃ s ≤ v4 + 1, b2uRun s (some (b2uCfg (some 3) isK bit [] u1 u2 v3 v4 u5)) =
      some (b2uCfg (some 1) isK false [] u1 u2 (v3 + v4 + if bit then 1 else 0) 0 u5) := by
  induction v4 generalizing v3 with
  | zero => refine ⟨1, le_rfl, by cases bit <;> exact congrArg some (cfg_ext rfl rfl fun i ↦ by
      fin_cases i <;> simp [b2uProg, b2uCfg, b2uStk, TM2.stepAux, List.replicate_succ])⟩
  | succ w ih =>
    rw [Nat.add_right_comm, show v3 + (w + 1) + (if bit then 1 else 0) =
      (v3 + 1) + w + (if bit then 1 else 0) by omega]
    refine exists_iterate_step ?_ (ih (v3 + 1))
    exact congrArg some (cfg_ext rfl rfl fun i ↦ by
      fin_cases i <;> simp [b2uProg, b2uCfg, b2uStk, TM2.stepAux, List.replicate_succ])
private lemma b2u_horner (isK : Bool) (bs other : List Bool) (v : ℕ) (u5 : List (Unit ⊕ Unit)) :
    ∃ s, s + 4 * v + 4 ≤ 8 * (v + 1) * 2 ^ bs.length ∧
      b2uRun s (some (b2uCfg (some 1) isK false [] (if isK then bs else other)
          (if isK then other else bs) v 0 u5)) =
        some (b2uCfg (some 4) isK false [] (if isK then [] else other)
          (if isK then other else []) (evalMSB bs v) 0 u5) := by
  induction bs generalizing v with
  | nil =>
    refine ⟨1, by simp; omega, ?_⟩
    cases isK <;> exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
  | cons b bs ih =>
    have h1 : TM2.step b2uProg (b2uCfg (some 1) isK false [] (if isK then b :: bs else other)
        (if isK then other else b :: bs) v 0 u5) = some (b2uCfg (some 2) isK b []
        (if isK then bs else other) (if isK then other else bs) v 0 u5) := by
      cases isK <;> exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
    have h2 := b2u_double isK b (if isK then bs else other) (if isK then other else bs) v 0 u5
    have h3 := b2u_restore isK b (if isK then bs else other) (if isK then other else bs) 0 (2*v) u5
    rw [Nat.zero_add] at h2 h3; obtain ⟨sr, hsr, hr⟩ := ih (2 * v + if b then 1 else 0)
    rcases exists_iterate_step h1 (exists_iterate_trans (exists_iterate_trans h2 h3)
      ⟨sr, le_rfl, hr⟩) with ⟨s, hs, hev⟩
    refine ⟨s, ?_, hev⟩; rw [List.length_cons, pow_succ']
    have : 1 ≤ 2 ^ bs.length := Nat.one_le_pow _ 2 (by norm_num)
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsr <;> nlinarith
private lemma b2u_dump (isK : Bool) (u1 : List Bool) (v : ℕ) (u5 : List (Unit ⊕ Unit)) :
    ∃ s ≤ v + 1, b2uRun s (some (b2uCfg (some 4) isK false [] u1 [] v 0 u5)) =
      some (b2uCfg (if isK then none else some 1) (!isK) false [] u1 [] 0 0
        (List.replicate v (if isK then .inl () else .inr ()) ++ u5)) := by
  induction v generalizing u5 with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    cases isK <;> exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
  | succ v ih =>
    rw [Nat.add_right_comm, List.replicate_succ', List.append_assoc, List.singleton_append]
    refine exists_iterate_step ?_ (ih ((if isK then .inl () else .inr ()) :: u5))
    cases isK <;> exact congrArg some (cfg_ext rfl rfl fun i ↦ by
      fin_cases i <;> simp [b2uProg, b2uCfg, b2uStk, TM2.stepAux, List.replicate_succ])
private noncomputable def pairBinToUnaryTime :
    TM2ComputableInTime encodeNatPair (encodeProdList unaryUnit unaryUnit) id where
  tm :=
    { K := Fin 6, k₀ := 0, k₁ := 5, Γ := B2UΓ, Λ := Fin 5, main := 0, σ := B2Uσ,
      initialState := (false, false, none),
      Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool)), m := b2uProg }
  inputAlphabet := Equiv.refl (Bool ⊕ Bool); outputAlphabet := Equiv.refl (Unit ⊕ Unit)
  time n := 20 * 2 ^ n
  outputsFun := fun ⟨k, t⟩ ↦ by
    let L := encodeNatPair (k, t); let out := encodeProdList unaryUnit unaryUnit (k, t)
    have hev : ∃ s ≤ 20 * 2 ^ L.length,
        b2uRun s (some (b2uCfg (some 0) false false L [] [] 0 0 [])) =
          some (b2uCfg none false false [] [] [] 0 0 out) := by
      have hp0 := b2u_split L [] []
      have hLR : L.filterMap Sum.getLeft? = encodeNat k ∧ L.filterMap Sum.getRight? = encodeNat t :=
        by simp [L, encodeNatPair_def, encodeProdList_apply, encodingNatBool, Function.comp_def]
      rw [hLR.1, hLR.2, List.append_nil, List.append_nil] at hp0
      let ek := (encodeNat k).reverse; let et := (encodeNat t).reverse
      obtain ⟨st, hst, hpt⟩ := b2u_horner false et ek 0 []
      have hdt := b2u_dump false ek t []
      obtain ⟨sk, hsk, hpk⟩ := b2u_horner true ek [] 0 (List.replicate t (.inr ()))
      have hdk := b2u_dump true [] k (List.replicate t (.inr ()))
      simp only [ek, et, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
        evalMSB_encodeNat_rev, List.length_reverse, List.append_nil] at hst hpt hdt hsk hpk hdk
      rw [show List.replicate k (.inl ()) ++ List.replicate t (.inr ()) = out by
        simp [out, encodeProdList_apply, unaryUnit_def, List.map_replicate]] at hdk
      rcases exists_iterate_trans (exists_iterate_trans (exists_iterate_trans
        (exists_iterate_trans hp0 ⟨st, le_rfl, hpt⟩) hdt) ⟨sk, le_rfl, hpk⟩) hdk with ⟨s, hs, h⟩
      have hlen : L.length = (encodeNat k).length + (encodeNat t).length := by
        simp [L, encodeNatPair_def, encodingNatBool]
      have hlt : ∀ n, n < 2 ^ (encodeNat n).length := fun n ↦ by
        simpa [evalMSB_encodeNat_rev] using evalMSB_lt (encodeNat n).reverse 0
      have hpw : ∀ m ≤ L.length, 2 ^ m ≤ 2 ^ L.length := fun _ ↦ Nat.pow_le_pow_right (by norm_num)
      have := hlt k; have := hlt t; have : L.length < 2 ^ L.length := Nat.lt_two_pow_self
      have := hpw (encodeNat k).length (by omega); have := hpw (encodeNat t).length (by omega)
      exact ⟨s, by omega, h⟩
    dsimp only [id_eq]; change TM2OutputsInTime _ (List.map _ L) (some (List.map _ out)) _
    rw [show List.map (Equiv.refl (Bool ⊕ Bool)).invFun L = L from List.map_id L,
      show List.map (Equiv.refl (Unit ⊕ Unit)).invFun out = out from List.map_id out]
    exact @outputsInTimeOfExists (Fin 6) _ _ 0 5 B2UΓ (inferInstanceAs (Fintype (Bool ⊕ Bool)))
      (Fin 5) _ 0 B2Uσ _ (false, false, none) b2uProg L out (20 * 2 ^ L.length)
      (b2uCfg (some 0) false false L [] [] 0 0 []) (b2uCfg none false false [] [] [] 0 0 out)
      ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> first | exact (hi rfl).elim | rfl⟩
      ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> first | exact (hi rfl).elim | rfl⟩ hev
private noncomputable def compTimePoly {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (h₁ : TM2ComputableInTime ea eb f) (h₂ : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInTime ea ec (g ∘ f) :=
  let hFixed (n : ℕ) : TM2ComputableInPolyTime (fun x : {a : α // (ea a).length = n} ↦ ea x.1) eb
      (fun x ↦ f x.1) :=
    { tm := h₁.tm, inputAlphabet := h₁.inputAlphabet, outputAlphabet := h₁.outputAlphabet
      time := Polynomial.C (h₁.time n)
      outputsFun := fun x ↦ by have hx := h₁.outputsFun x.1; rw [x.2] at hx; simpa using hx }
  let c₀ := (hFixed 0).comp h₂; let B₁ (n : ℕ) : ℕ := n + h₁.time n * h₁.tm.stepPushBound
  { tm := c₀.tm, inputAlphabet := c₀.inputAlphabet, outputAlphabet := c₀.outputAlphabet
    time := fun n ↦ h₁.time n + 2 * B₁ n + 2 + h₂.time.eval (B₁ n)
    outputsFun := fun a ↦ by
      let n := (ea a).length; have ha := ((hFixed n).comp h₂).outputsFun ⟨a, rfl⟩
      have hT : ((hFixed n).comp h₂).time.eval n =
          h₁.time n + 2 * B₁ n + 2 + h₂.time.eval (B₁ n) := by
        change (Polynomial.C (h₁.time n) + Polynomial.C 2 * (Polynomial.X +
          Polynomial.C h₁.tm.stepPushBound * Polynomial.C (h₁.time n)) + Polynomial.C 2 +
          h₂.time.comp (Polynomial.X + Polynomial.C h₁.tm.stepPushBound *
            Polynomial.C (h₁.time n))).eval n = _; simp [B₁, mul_comm]
      have hm : ((hFixed n).comp h₂).tm.m = c₀.tm.m :=
        funext fun | .inl (.inl _) | .inl (.inr _) | .inr false | .inr true => rfl
      rw [hT] at ha; refine ⟨⟨ha.steps, ?_⟩, ha.steps_le_m⟩
      have hev := ha.evals_in_steps; simp only [Option.map_some] at hev ⊢
      dsimp only [FinTM2.step, initList, haltList] at hev ⊢; rw [← hm]; exact hev }
private lemma exists_exp_bound_eval_poly (p : Polynomial ℕ) (A : ℕ) :
    ∃ c : ℕ, ∀ n : ℕ, p.eval (A * 2 ^ n) ≤ 2 ^ (c * n + c) := by
  induction p using Polynomial.induction_on' with
  | add r s hr hs =>
    obtain ⟨c₁, hc₁⟩ := hr; obtain ⟨c₂, hc₂⟩ := hs; refine ⟨max c₁ c₂ + 1, fun n ↦ ?_⟩
    have h1 := (hc₁ n).trans (Nat.pow_le_pow_right (by norm_num)
      (show c₁ * n + c₁ ≤ max c₁ c₂ * n + max c₁ c₂ by have := le_max_left c₁ c₂; nlinarith))
    have h2 := (hc₂ n).trans (Nat.pow_le_pow_right (by norm_num)
      (show c₂ * n + c₂ ≤ max c₁ c₂ * n + max c₁ c₂ by have := le_max_right c₁ c₂; nlinarith))
    have h3 := Nat.pow_le_pow_right (by norm_num : 0 < 2)
      (show max c₁ c₂ * n + max c₁ c₂ + 1 ≤ (max c₁ c₂ + 1) * n + (max c₁ c₂ + 1) by nlinarith)
    rw [Polynomial.eval_add]; rw [pow_succ] at h3; omega
  | monomial d a =>
    refine ⟨max d (a * A ^ d), fun n ↦ ?_⟩; simp only [Polynomial.eval_monomial]
    rw [show a * (A * 2 ^ n) ^ d = (a * A ^ d) * 2 ^ (d * n) by rw [mul_pow, ← pow_mul]; ring]
    exact (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le).trans (by
      rw [← pow_add, add_comm]; refine Nat.pow_le_pow_right (by norm_num) ?_
      have := le_max_left d (a * A ^ d); have := le_max_right d (a * A ^ d); nlinarith)

/-- Exponential-time multi-stack Turing machine computability of `twoFoldWitnessList`: there exists
`c : ℕ` such that `(k, t) ↦ encodeNatList (twoFoldWitnessList k t)` is computable in time
`2 ^ (c * n + c)` from binary input `encodeNatPair (k, t)` of length `n`. -/
theorem twoFoldWitnessList_computableInExpTime :
    ∃ c : ℕ, Computability.ComputableInTime encodeNatPair id (fun n ↦ 2 ^ (c * n + c))
      (fun p ↦ encodeNatList (twoFoldWitnessList p.1 p.2)) := by
  rcases computableInPolyTime_iff.mp computableInPolyTime_twoFoldWitnessList_unary with ⟨M₂⟩
  let sp := pairBinToUnaryTime.tm.stepPushBound; let M := compTimePoly pairBinToUnaryTime M₂
  let A : ℕ := max 20 (1 + 20 * sp)
  let Q : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 2 + M₂.time
  obtain ⟨c, hc⟩ := exists_exp_bound_eval_poly Q A
  refine ⟨c, computableInTime_iff.mpr ⟨M, fun n ↦ ?_⟩⟩
  have hB : n + 20 * 2 ^ n * sp ≤ A * 2 ^ n := by
    have : 1 + 20 * sp ≤ A := le_max_right _ _; have : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
    nlinarith
  have h20 : 20 * 2 ^ n ≤ A * 2 ^ n := Nat.mul_le_mul_right _ (le_max_left _ _)
  have hmono : M₂.time.eval (n + 20 * 2 ^ n * sp) ≤ M₂.time.eval (A * 2 ^ n) :=
    M₂.time.monotone_eval_nat hB
  refine (show M.time n ≤ Q.eval (A * 2 ^ n) by
    change 20 * 2 ^ n + 2 * (n + 20 * 2 ^ n * sp) + 2 + M₂.time.eval (n + 20 * 2 ^ n * sp) ≤ _
    simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega).trans (hc n)
end ExpTimeTM2

/-- Bounded exponential-time witness construction for 2-fold integer sumsets: for every `k ≥ 1` and
`t ∈ sumsetSizeSet ℤ 2 k`, the explicit algorithm `twoFoldWitnessList k t` constructs a `k`-element
set `A ⊆ [0, 2 ^ k - 1]` in `ℤ` with `#(2 • A) = t`, and its self-delimiting binary encoding is
computable in exponential time `2 ^ (c * n + c)` on a multi-stack Turing machine. -/
theorem theorem2_exp_time_witness :
    (∀ k ≥ 1, ∀ t ∈ Finset.sumsetSizeSet ℤ 2 k,
      let A : Finset ℤ := (twoFoldWitnessList k t).toFinset.image Nat.cast
      A ⊆ Finset.Icc 0 (2 ^ k - 1 : ℤ) ∧ #A = k ∧ #(2 • A) = t) ∧
    ∃ c : ℕ, Computability.ComputableInTime encodeNatPair id (fun n ↦ 2 ^ (c * n + c))
      (fun p ↦ encodeNatList (twoFoldWitnessList p.1 p.2)) := by
  refine ⟨fun k hk t ht ↦ ?_, twoFoldWitnessList_computableInExpTime⟩
  rw [Finset.two_sumsetSizeSet_int_eq hk] at ht
  obtain ⟨hsub, hcard, hsum⟩ := twoFoldWitnessList_spec hk ht
  set B : Finset ℕ := (twoFoldWitnessList k t).toFinset
  have h2Z : 2 • B.image (Nat.cast : ℕ → ℤ) = (2 • B).image (Nat.cast : ℕ → ℤ) := by
    rw [two_nsmul, two_nsmul]; ext z; simp only [Finset.mem_add, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, Nat.cast_add a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, (Nat.cast_add a b).symm⟩
  refine ⟨fun z hz ↦ ?_, by rw [Finset.card_image_of_injective _ Nat.cast_injective, hcard],
    by rw [h2Z, Finset.card_image_of_injective _ Nat.cast_injective, hsum]⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hle : (a : ℤ) ≤ ((2 ^ k - 1 : ℕ) : ℤ) := Int.ofNat_le.mpr (Finset.mem_Icc.mp (hsub ha)).2
  have : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; rfl
  exact Finset.mem_Icc.mpr ⟨Int.natCast_nonneg a, by omega⟩
end Theorem2ExpTime

/-! ### Section 4: Theorem 3 — 2-Fold Restricted Sumsets (Source Section 4, lines 386–403) -/

section RestrictedSumsets
/-- Exact characterization and bounded realization for 2-fold restricted integer sumsets: for every
integer `k ≥ 2`, `restrictedSumsetSizeSet ℤ 2 k = Set.Icc (2 * k - 3) ((k ^ 2 - k) / 2)`, and every
`t` in this set is realized by a `k`-element set `A ⊆ [0, 2 ^ (k - 2)]`. -/
theorem theorem3_restrictedSumsetSizeSet_two (k : ℕ) (hk : 2 ≤ k) :
    Finset.restrictedSumsetSizeSet ℤ 2 k = Set.Icc (2 * k - 3) ((k ^ 2 - k) / 2) ∧
    ∀ t ∈ Finset.restrictedSumsetSizeSet ℤ 2 k,
      ∃ A : Finset ℤ, A ⊆ Finset.Icc 0 (2 ^ (k - 2) : ℤ) ∧
        #A = k ∧ #(Finset.restrictedSumset 2 A) = t := by
  have heq := Finset.two_restrictedSumsetSizeSet_int_eq hk
  exact ⟨by rwa [show k * (k - 1) = k ^ 2 - k by rw [Nat.mul_sub_left_distrib, mul_one, sq]] at heq,
    fun t ht ↦ Finset.exists_two_restrictedSumset_card_eq_subset_Icc hk (heq ▸ ht)⟩
end RestrictedSumsets

end Papers.arxiv_2603_15556
