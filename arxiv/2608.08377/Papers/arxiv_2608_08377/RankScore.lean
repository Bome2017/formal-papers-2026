module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brieuc Le roux Tardif, "Price Information
   Is Not Enough: Ordering and Decision Rules in Storage Bidding", arXiv:2608.08377 (v1),
   https://arxiv.org/abs/2608.08377. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.HasLaw

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Spread-Weighted Rank Score

This module formalizes the spread-weighted rank score $\mathrm{SR}(\hat p, \pi)$ of
Section VII.C of Brieuc Le Roux-Tardif, *Price Information Is Not Enough: Ordering and Decision
Rules in Storage Bidding* (`arXiv:2608.08377v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_08377.spreadRankScore`: spread-weighted rank score
  $\mathrm{SR}(\hat p, p)$ (Equation 8, ), guarded to `0` when all settlement
  prices coincide.
* `Papers.arxiv_2608_08377.abs_spreadRankScore_le_one`,
  `Papers.arxiv_2608_08377.spreadRankScore_ge_neg_one`,
  `Papers.arxiv_2608_08377.spreadRankScore_le_one`: bounds
  $-1 \le \mathrm{SR}(\hat p, p) \le 1$.
* `Papers.arxiv_2608_08377.spreadRankScore_eq_one_of_strictMono`,
  `Papers.arxiv_2608_08377.spreadRankScore_eq_one_of_concordant`,
  `Papers.arxiv_2608_08377.spreadRankScore_eq_neg_one_of_strictAnti`,
  `Papers.arxiv_2608_08377.spreadRankScore_eq_neg_one_of_discordant`: exact attainment of `+1`
  and `-1` by concordant and discordant forecasts on non-constant settlement prices.
* `Papers.arxiv_2608_08377.spreadRankScore_congr_sign`,
  `Papers.arxiv_2608_08377.spreadRankScore_comp_strictMono`: sign congruence and invariance
  under strictly increasing transformations of the forecast.
* `Papers.arxiv_2608_08377.measurable_spreadRankScore`: joint Borel measurability.
* `Papers.arxiv_2608_08377.sum_perm_spreadRankScore_eq_zero`,
  `Papers.arxiv_2608_08377.pmf_uniformFintype_spreadRankScore_eq_zero`,
  `Papers.arxiv_2608_08377.integral_spreadRankScore_perm_eq_zero`: zero expectation under an
  independent uniformly random ordering of intervals.

## Source correspondence

* Section VII.C, Equation (8) (, lines 730–736): `spreadRankScore`,
  `spreadRankScore_def`, `spreadRankScore_eq_div`, `spreadRankScore_comp_perm`.
* Section VII.C, concordant/discordant extrema (lines 737–738):
  `abs_spreadRankScore_le_one`, `spreadRankScore_eq_one_iff`,
  `spreadRankScore_eq_one_of_concordant`, `spreadRankScore_eq_one_of_strictMono`,
  `spreadRankScore_eq_neg_one_iff`, `spreadRankScore_eq_neg_one_of_discordant`,
  `spreadRankScore_eq_neg_one_of_strictAnti`.
* Section VII.C, zero expectation under an independent random ordering (line 739):
  `sum_perm_spreadRankScore_eq_zero`, `pmf_uniformFintype_spreadRankScore_eq_zero`,
  `integral_spreadRankScore_perm_eq_zero`.
* Section VII.C, invariance under strictly increasing transformations (lines 744–746):
  `spreadRankScore_congr_sign`, `spreadRankScore_comp_strictMono`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators

namespace Papers.arxiv_2608_08377

section SpreadRankScore

private noncomputable def spreadRankNum {n : ℕ} (phat p : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i < j then
      |p j - p i| * Real.sign (phat j - phat i) * Real.sign (p j - p i)
    else 0

private def spreadRankDenom {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then |p j - p i| else 0

/-- Spread-weighted rank score $\mathrm{SR}(\hat p, p)$ between a forecast vector $\hat p$
and a settlement price vector $p$, summing over unordered pairs $i < j$ with ties contributing
zero and returning $0$ when all settlement prices coincide. -/
noncomputable def spreadRankScore {n : ℕ} (phat p : Fin n → ℝ) : ℝ :=
  let denom : ℝ := ∑ i : Fin n, ∑ j : Fin n, if i < j then |p j - p i| else 0
  if denom = 0 then 0
  else
    (∑ i : Fin n, ∑ j : Fin n,
      if i < j then
        |p j - p i| * Real.sign (phat j - phat i) * Real.sign (p j - p i)
      else 0) / denom

/-- Definitional unfolding of `spreadRankScore`. -/
theorem spreadRankScore_def {n : ℕ} (phat p : Fin n → ℝ) :
    spreadRankScore phat p =
      let denom : ℝ := ∑ i : Fin n, ∑ j : Fin n, if i < j then |p j - p i| else 0
      if denom = 0 then 0
      else
        (∑ i : Fin n, ∑ j : Fin n,
          if i < j then
            |p j - p i| * Real.sign (phat j - phat i) * Real.sign (p j - p i)
          else 0) / denom := by rfl

/-- Equivalent quotient representation of `spreadRankScore` using Lean's real division
(`0 / 0 = 0`). -/
theorem spreadRankScore_eq_div {n : ℕ} (phat p : Fin n → ℝ) :
    spreadRankScore phat p =
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j then
          |p j - p i| * Real.sign (phat j - phat i) * Real.sign (p j - p i)
        else 0) /
      (∑ i : Fin n, ∑ j : Fin n, if i < j then |p j - p i| else 0) := by
  rw [spreadRankScore_def]
  dsimp only
  split_ifs with h
  · rw [h, div_zero]
  · rfl

private theorem spreadRankDenom_nonneg {n : ℕ} (p : Fin n → ℝ) :
    0 ≤ spreadRankDenom p := by
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

private theorem spreadRankDenom_eq_zero_iff {n : ℕ} (p : Fin n → ℝ) :
    spreadRankDenom p = 0 ↔ ∀ i j : Fin n, p i = p j := by
  unfold spreadRankDenom
  have hnonneg : ∀ i j : Fin n, 0 ≤ if i < j then |p j - p i| else 0 := fun i j ↦ by
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnonneg i j]
  simp only [Finset.mem_univ, forall_true_left]
  constructor
  · intro h i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnonneg i k).mp (h i) j
        (Finset.mem_univ j)
      simp only [hij, ↓reduceIte, abs_eq_zero, sub_eq_zero] at hi
      exact hi.symm
    · rfl
    · have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnonneg j k).mp (h j) i
        (Finset.mem_univ i)
      simp only [hji, ↓reduceIte, abs_eq_zero, sub_eq_zero] at hj
      exact hj
  · intro h i
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs <;> simp [h j i]

private theorem spreadRankDenom_pos_of_exists_ne {n : ℕ} {p : Fin n → ℝ}
    (h_ne : ∃ i j : Fin n, p i ≠ p j) :
    0 < spreadRankDenom p := by
  refine lt_of_le_of_ne (spreadRankDenom_nonneg p) ?_
  intro h0
  rw [eq_comm, spreadRankDenom_eq_zero_iff] at h0
  obtain ⟨i, j, hij⟩ := h_ne
  exact hij (h0 i j)

private theorem abs_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]

private theorem spreadRankScore_eq_helpers {n : ℕ} (phat p : Fin n → ℝ) :
    spreadRankScore phat p = spreadRankNum phat p / spreadRankDenom p :=
  spreadRankScore_eq_div phat p

/-- When all settlement prices coincide, `spreadRankScore phat p = 0`. -/
theorem spreadRankScore_eq_zero_of_const {n : ℕ} (phat : Fin n → ℝ) {p : Fin n → ℝ}
    (hp : ∀ i j : Fin n, p i = p j) :
    spreadRankScore phat p = 0 := by
  rw [spreadRankScore_def]
  have h0 : (∑ i : Fin n, ∑ j : Fin n, if i < j then |p j - p i| else 0) = 0 :=
    (spreadRankDenom_eq_zero_iff p).mpr hp
  simp [h0]

/-- When `n ≤ 1`, there are no distinct interval pairs and `spreadRankScore phat p = 0`. -/
theorem spreadRankScore_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) (phat p : Fin n → ℝ) :
    spreadRankScore phat p = 0 :=
  spreadRankScore_eq_zero_of_const phat fun i j ↦
    congrArg p (Fin.ext (by omega))

/-- For `n = 0`, `spreadRankScore phat p = 0`. -/
@[simp, grind =]
theorem spreadRankScore_fin_zero (phat p : Fin 0 → ℝ) :
    spreadRankScore phat p = 0 :=
  spreadRankScore_eq_zero_of_le_one (by decide) phat p

/-- For `n = 1`, `spreadRankScore phat p = 0`. -/
@[simp, grind =]
theorem spreadRankScore_fin_one (phat p : Fin 1 → ℝ) :
    spreadRankScore phat p = 0 :=
  spreadRankScore_eq_zero_of_le_one (by decide) phat p

/-- Absolute value of `spreadRankScore` is bounded by `1`: $|\mathrm{SR}(\hat p, p)| \le 1$. -/
theorem abs_spreadRankScore_le_one {n : ℕ} (phat p : Fin n → ℝ) :
    |spreadRankScore phat p| ≤ 1 := by
  rw [spreadRankScore_eq_helpers]
  rcases eq_or_lt_of_le (spreadRankDenom_nonneg p) with hD0 | hDpos
  · simp [← hD0]
  · have hN_le : |spreadRankNum phat p| ≤ spreadRankDenom p := by
      unfold spreadRankNum spreadRankDenom
      calc |∑ i : Fin n, ∑ j : Fin n,
            if i < j then
              |p j - p i| * Real.sign (phat j - phat i) * Real.sign (p j - p i)
            else 0|
          ≤ ∑ i : Fin n, |∑ j : Fin n,
              if i < j then
                |p j - p i| * Real.sign (phat j - phat i) * Real.sign (p j - p i)
              else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n,
              |if i < j then
                |p j - p i| * Real.sign (phat j - phat i) * Real.sign (p j - p i)
              else 0| := Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, if i < j then |p j - p i| else 0 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            split_ifs
            · rw [abs_mul, abs_mul, abs_abs]
              have hs1 : |Real.sign (phat j - phat i)| ≤ 1 := abs_sign_le_one _
              have hs2 : |Real.sign (p j - p i)| ≤ 1 := abs_sign_le_one _
              have hprod : |Real.sign (phat j - phat i)| * |Real.sign (p j - p i)| ≤ 1 := by
                nlinarith [abs_nonneg (Real.sign (phat j - phat i)),
                  abs_nonneg (Real.sign (p j - p i))]
              calc |p j - p i| * |Real.sign (phat j - phat i)| * |Real.sign (p j - p i)|
                  = |p j - p i| *
                      (|Real.sign (phat j - phat i)| * |Real.sign (p j - p i)|) := by ring
                _ ≤ |p j - p i| * 1 := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
                _ = |p j - p i| := mul_one _
            · simp
    rw [abs_div, abs_of_pos hDpos]
    exact (div_le_one hDpos).mpr hN_le

/-- Lower bound $-1 \le \mathrm{SR}(\hat p, p)$. -/
theorem spreadRankScore_ge_neg_one {n : ℕ} (phat p : Fin n → ℝ) :
    -1 ≤ spreadRankScore phat p :=
  (abs_le.mp (abs_spreadRankScore_le_one phat p)).1

/-- Upper bound $\mathrm{SR}(\hat p, p) \le 1$. -/
theorem spreadRankScore_le_one {n : ℕ} (phat p : Fin n → ℝ) :
    spreadRankScore phat p ≤ 1 :=
  (abs_le.mp (abs_spreadRankScore_le_one phat p)).2

/-- Negating the forecast negates `spreadRankScore`:
$\mathrm{SR}(-\hat p, p) = -\mathrm{SR}(\hat p, p)$. -/
theorem spreadRankScore_neg_left {n : ℕ} (phat p : Fin n → ℝ) :
    spreadRankScore (-phat) p = -spreadRankScore phat p := by
  rw [spreadRankScore_eq_div, spreadRankScore_eq_div, ← neg_div]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · have hneg : (-phat) j - (-phat) i = -(phat j - phat i) := by simp; ring
    rw [hneg, Real.sign_neg]
    ring
  · simp

/-- Negating the settlement price negates `spreadRankScore`:
$\mathrm{SR}(\hat p, -p) = -\mathrm{SR}(\hat p, p)$. -/
theorem spreadRankScore_neg_right {n : ℕ} (phat p : Fin n → ℝ) :
    spreadRankScore phat (-p) = -spreadRankScore phat p := by
  rw [spreadRankScore_eq_div, spreadRankScore_eq_div, ← neg_div]
  have hnum : (∑ i : Fin n, ∑ j : Fin n,
      if i < j then
        |(-p) j - (-p) i| * Real.sign (phat j - phat i) * Real.sign ((-p) j - (-p) i)
      else 0) =
      -∑ i : Fin n, ∑ j : Fin n,
        if i < j then
          |p j - p i| * Real.sign (phat j - phat i) * Real.sign (p j - p i)
        else 0 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · have hsub : (-p) j - (-p) i = -(p j - p i) := by simp; ring
      rw [hsub, abs_neg, Real.sign_neg]
      ring
    · simp
  have hdenom : (∑ i : Fin n, ∑ j : Fin n, if i < j then |(-p) j - (-p) i| else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then |p j - p i| else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · have hsub : (-p) j - (-p) i = -(p j - p i) := by simp; ring
      rw [hsub, abs_neg]
    · rfl
  rw [hnum, hdenom]

/-- Exact characterization of $\mathrm{SR}(\hat p, p) = 1$: the settlement price is non-constant
and $\hat p$ strictly orders every pair where $p$ differs in the same direction. -/
theorem spreadRankScore_eq_one_iff {n : ℕ} (phat p : Fin n → ℝ) :
    spreadRankScore phat p = 1 ↔
      (∃ i j : Fin n, p i ≠ p j) ∧ (∀ i j : Fin n, p i < p j → phat i < phat j) := by
  constructor
  · intro h1
    have hD_ne : spreadRankDenom p ≠ 0 := by
      intro h0
      rw [spreadRankScore_eq_helpers, h0, div_zero] at h1
      exact zero_ne_one h1
    have h_nonconst : ∃ i j : Fin n, p i ≠ p j := by
      by_contra hc
      push Not at hc
      exact hD_ne ((spreadRankDenom_eq_zero_iff p).mpr hc)
    have hD_pos := spreadRankDenom_pos_of_exists_ne h_nonconst
    rw [spreadRankScore_eq_helpers, div_eq_one_iff_eq hD_pos.ne'] at h1
    have hdiff_zero :
        (∑ i : Fin n, ∑ j : Fin n,
          if i < j then
            |p j - p i| * (1 - Real.sign (phat j - phat i) * Real.sign (p j - p i))
          else 0) = 0 := by
      calc (∑ i : Fin n, ∑ j : Fin n,
            if i < j then
              |p j - p i| * (1 - Real.sign (phat j - phat i) * Real.sign (p j - p i))
            else 0)
          = spreadRankDenom p - spreadRankNum phat p := by
              unfold spreadRankDenom spreadRankNum
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              split_ifs <;> ring
        _ = 0 := sub_eq_zero.mpr h1.symm
    have hnonneg : ∀ i j : Fin n,
        0 ≤ if i < j then
          |p j - p i| * (1 - Real.sign (phat j - phat i) * Real.sign (p j - p i))
        else 0 := fun i j ↦ by
      split_ifs
      · refine mul_nonneg (abs_nonneg _) (sub_nonneg.mpr ?_)
        have hs1 := abs_sign_le_one (phat j - phat i)
        have hs2 := abs_sign_le_one (p j - p i)
        have hmul : Real.sign (phat j - phat i) * Real.sign (p j - p i) ≤
            |Real.sign (phat j - phat i)| * |Real.sign (p j - p i)| := by
          rw [← abs_mul]; exact le_abs_self _
        nlinarith [abs_nonneg (Real.sign (phat j - phat i)), abs_nonneg (Real.sign (p j - p i))]
      · exact le_rfl
    have hterm_zero : ∀ i j : Fin n, i < j →
        |p j - p i| * (1 - Real.sign (phat j - phat i) * Real.sign (p j - p i)) = 0 := by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnonneg i j).mp hdiff_zero
      intro i j hij
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnonneg i k).mp
        (hi i (Finset.mem_univ i)) j (Finset.mem_univ j)
      simpa [hij] using hj
    refine ⟨h_nonconst, fun a b hab ↦ ?_⟩
    rcases lt_trichotomy a b with hab_lt | rfl | hba_lt
    · have hz := hterm_zero a b hab_lt
      have hpos : |p b - p a| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hab.ne')
      have hs : Real.sign (phat b - phat a) * Real.sign (p b - p a) = 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hpos) |>.symm
      rw [Real.sign_of_pos (sub_pos.mpr hab), mul_one] at hs
      rcases lt_trichotomy (phat a) (phat b) with hlt | heq | hgt
      · exact hlt
      · simp [heq] at hs
      · rw [Real.sign_of_neg (sub_neg.mpr hgt)] at hs; norm_num at hs
    · exact absurd hab (lt_irrefl _)
    · have hz := hterm_zero b a hba_lt
      have hpos : |p a - p b| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hab.ne)
      have hs : Real.sign (phat a - phat b) * Real.sign (p a - p b) = 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hpos) |>.symm
      rw [Real.sign_of_neg (sub_neg.mpr hab), mul_neg_one] at hs
      have hs' : Real.sign (phat a - phat b) = -1 := by linarith
      rcases lt_trichotomy (phat a) (phat b) with hlt | heq | hgt
      · exact hlt
      · simp [heq] at hs'
      · rw [Real.sign_of_pos (sub_pos.mpr hgt)] at hs'; norm_num at hs'
  · rintro ⟨h_nonconst, h_conc⟩
    have hD_pos := spreadRankDenom_pos_of_exists_ne h_nonconst
    have hN_eq : spreadRankNum phat p = spreadRankDenom p := by
      unfold spreadRankNum spreadRankDenom
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · rcases lt_trichotomy (p i) (p j) with hlt | heq | hgt
        · rw [Real.sign_of_pos (sub_pos.mpr (h_conc i j hlt)),
            Real.sign_of_pos (sub_pos.mpr hlt)]
          ring
        · simp [heq]
        · rw [Real.sign_of_neg (sub_neg.mpr (h_conc j i hgt)),
            Real.sign_of_neg (sub_neg.mpr hgt)]
          ring
      · rfl
    rw [spreadRankScore_eq_helpers, hN_eq, div_self hD_pos.ne']

/-- Exact characterization of $\mathrm{SR}(\hat p, p) = -1$: the settlement price is non-constant
and $\hat p$ strictly reverses every pair where $p$ differs. -/
theorem spreadRankScore_eq_neg_one_iff {n : ℕ} (phat p : Fin n → ℝ) :
    spreadRankScore phat p = -1 ↔
      (∃ i j : Fin n, p i ≠ p j) ∧ (∀ i j : Fin n, p i < p j → phat j < phat i) := by
  have hneg := spreadRankScore_eq_one_iff (-phat) p
  rw [spreadRankScore_neg_left, neg_eq_iff_eq_neg] at hneg
  refine hneg.trans (and_congr Iff.rfl ?_)
  constructor
  · intro h i j hij
    exact neg_lt_neg_iff.mp (h i j hij)
  · intro h i j hij
    exact neg_lt_neg (h i j hij)

/-- A concordant forecast over a non-constant settlement price vector attains
$\mathrm{SR}(\hat p, p) = 1$. -/
theorem spreadRankScore_eq_one_of_concordant {n : ℕ} {phat p : Fin n → ℝ}
    (h_nonconst : ∃ i j : Fin n, p i ≠ p j)
    (h_conc : ∀ i j : Fin n, p i < p j → phat i < phat j) :
    spreadRankScore phat p = 1 :=
  (spreadRankScore_eq_one_iff phat p).mpr ⟨h_nonconst, h_conc⟩

/-- For $n \ge 2$, any two strictly increasing vectors satisfy $\mathrm{SR}(\hat p, p) = 1$. -/
theorem spreadRankScore_eq_one_of_strictMono {n : ℕ} {phat p : Fin n → ℝ}
    (hn : 2 ≤ n) (hphat : StrictMono phat) (hp : StrictMono p) :
    spreadRankScore phat p = 1 := by
  refine spreadRankScore_eq_one_of_concordant ?_ ?_
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
    exact (hp (by simp [Fin.lt_def])).ne
  · intro i j hij
    exact hphat (hp.lt_iff_lt.mp hij)

/-- Any non-constant settlement price vector achieves $\mathrm{SR}(p, p) = 1$. -/
theorem spreadRankScore_self {n : ℕ} {p : Fin n → ℝ}
    (h_nonconst : ∃ i j : Fin n, p i ≠ p j) :
    spreadRankScore p p = 1 :=
  spreadRankScore_eq_one_of_concordant h_nonconst fun _ _ h ↦ h

/-- A discordant forecast over a non-constant settlement price vector attains
$\mathrm{SR}(\hat p, p) = -1$. -/
theorem spreadRankScore_eq_neg_one_of_discordant {n : ℕ} {phat p : Fin n → ℝ}
    (h_nonconst : ∃ i j : Fin n, p i ≠ p j)
    (h_disc : ∀ i j : Fin n, p i < p j → phat j < phat i) :
    spreadRankScore phat p = -1 :=
  (spreadRankScore_eq_neg_one_iff phat p).mpr ⟨h_nonconst, h_disc⟩

/-- For $n \ge 2$, a strictly decreasing forecast against a strictly increasing settlement price
attains $\mathrm{SR}(\hat p, p) = -1$. -/
theorem spreadRankScore_eq_neg_one_of_strictAnti {n : ℕ} {phat p : Fin n → ℝ}
    (hn : 2 ≤ n) (hphat : StrictAnti phat) (hp : StrictMono p) :
    spreadRankScore phat p = -1 := by
  refine spreadRankScore_eq_neg_one_of_discordant ?_ ?_
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
    exact (hp (by simp [Fin.lt_def])).ne
  · intro i j hij
    exact hphat (hp.lt_iff_lt.mp hij)

/-- Congruence of `spreadRankScore` under identical pairwise forecast difference signs. -/
theorem spreadRankScore_congr_sign {n : ℕ} {phat₁ phat₂ p : Fin n → ℝ}
    (hsign : ∀ i j : Fin n, Real.sign (phat₁ i - phat₁ j) = Real.sign (phat₂ i - phat₂ j)) :
    spreadRankScore phat₁ p = spreadRankScore phat₂ p := by
  rw [spreadRankScore_eq_div, spreadRankScore_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [hsign j i]
  · rfl

/-- Invariance of `spreadRankScore` under any strictly increasing transformation of the forecast.
-/
theorem spreadRankScore_comp_strictMono {n : ℕ} {f : ℝ → ℝ} (hf : StrictMono f)
    (phat p : Fin n → ℝ) :
    spreadRankScore (f ∘ phat) p = spreadRankScore phat p := by
  refine spreadRankScore_congr_sign fun i j ↦ ?_
  rcases lt_trichotomy (phat i) (phat j) with hlt | heq | hgt
  · simp [Function.comp_apply, Real.sign_of_neg (sub_neg.mpr (hf hlt)),
      Real.sign_of_neg (sub_neg.mpr hlt)]
  · simp [Function.comp_apply, heq]
  · simp [Function.comp_apply, Real.sign_of_pos (sub_pos.mpr (hf hgt)),
      Real.sign_of_pos (sub_pos.mpr hgt)]

/-- Strictly increasing transformations of a non-constant settlement price vector achieve
$\mathrm{SR}(f \circ p, p) = 1$. -/
theorem spreadRankScore_comp_strictMono_self {n : ℕ} {f : ℝ → ℝ} (hf : StrictMono f)
    {p : Fin n → ℝ} (h_nonconst : ∃ i j : Fin n, p i ≠ p j) :
    spreadRankScore (f ∘ p) p = 1 :=
  (spreadRankScore_comp_strictMono hf p p).trans (spreadRankScore_self h_nonconst)

/-- Strictly decreasing transformations of the forecast negate `spreadRankScore`. -/
theorem spreadRankScore_comp_strictAnti {n : ℕ} {f : ℝ → ℝ} (hf : StrictAnti f)
    (phat p : Fin n → ℝ) :
    spreadRankScore (f ∘ phat) p = -spreadRankScore phat p := by
  have hf' : StrictMono (-f) := fun _ _ h ↦ neg_lt_neg (hf h)
  have h := spreadRankScore_comp_strictMono hf' phat p
  have hneg : (-f) ∘ phat = -(f ∘ phat) := rfl
  rw [hneg, spreadRankScore_neg_left] at h
  linarith

/-- Positive affine invariance of `spreadRankScore` in the forecast argument. -/
theorem spreadRankScore_smul_add_left {n : ℕ} {c : ℝ} (hc : 0 < c) (b : ℝ)
    (phat p : Fin n → ℝ) :
    spreadRankScore (fun t ↦ c * phat t + b) p = spreadRankScore phat p :=
  spreadRankScore_comp_strictMono (f := fun x ↦ c * x + b)
    (fun _ _ h ↦ by linarith [mul_lt_mul_of_pos_left h hc]) phat p

/-- Positive affine invariance of `spreadRankScore` in the settlement price argument. -/
theorem spreadRankScore_smul_add_right {n : ℕ} {c : ℝ} (hc : 0 < c) (b : ℝ)
    (phat p : Fin n → ℝ) :
    spreadRankScore phat (fun t ↦ c * p t + b) = spreadRankScore phat p := by
  rw [spreadRankScore_eq_div, spreadRankScore_eq_div]
  have hnum : (∑ i : Fin n, ∑ j : Fin n,
      if i < j then
        |(c * p j + b) - (c * p i + b)| * Real.sign (phat j - phat i) *
          Real.sign ((c * p j + b) - (c * p i + b))
      else 0) =
      c * ∑ i : Fin n, ∑ j : Fin n,
        if i < j then
          |p j - p i| * Real.sign (phat j - phat i) * Real.sign (p j - p i)
        else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · have hsub : (c * p j + b) - (c * p i + b) = c * (p j - p i) := by ring
      have hsgn : Real.sign (c * (p j - p i)) = Real.sign (p j - p i) := by
        rcases lt_trichotomy (p j - p i) 0 with hlt | heq | hgt
        · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc hlt), Real.sign_of_neg hlt]
        · simp [heq]
        · rw [Real.sign_of_pos (mul_pos hc hgt), Real.sign_of_pos hgt]
      rw [hsub, abs_mul, abs_of_pos hc, hsgn]
      ring
    · simp
  have hdenom : (∑ i : Fin n, ∑ j : Fin n,
      if i < j then |(c * p j + b) - (c * p i + b)| else 0) =
      c * ∑ i : Fin n, ∑ j : Fin n, if i < j then |p j - p i| else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · have hsub : (c * p j + b) - (c * p i + b) = c * (p j - p i) := by ring
      rw [hsub, abs_mul, abs_of_pos hc]
    · simp
  rw [hnum, hdenom, mul_div_mul_left _ _ hc.ne']

private theorem two_mul_sum_lt_eq_sum_univ {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    2 * (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, f i j := by
  have hflip : (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [hsymm]
  calc 2 * (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0)
      = (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) := by
          rw [two_mul]; nth_rw 2 [hflip]
    _ = ∑ i : Fin n, ∑ j : Fin n, ((if i < j then f i j else 0) +
          (if j < i then f i j else 0)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm
    _ = ∑ i : Fin n, ∑ j : Fin n, f i j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rcases lt_trichotomy i j with hij | rfl | hji
          · simp [hij, hij.not_gt]
          · simp [hdiag]
          · simp [hji, hji.not_gt]

private theorem sum_lt_perm_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j then f (σ i) (σ j) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 := by
  have h1 := two_mul_sum_lt_eq_sum_univ (fun i j ↦ f (σ i) (σ j))
    (fun i j ↦ hsymm (σ i) (σ j)) (fun i ↦ hdiag (σ i))
  have h2 := two_mul_sum_lt_eq_sum_univ f hsymm hdiag
  have hperm : (∑ i : Fin n, ∑ j : Fin n, f (σ i) (σ j)) = ∑ i : Fin n, ∑ j : Fin n, f i j := by
    have hinner (i : Fin n) : (∑ j : Fin n, f (σ i) (σ j)) = ∑ j : Fin n, f (σ i) j :=
      Equiv.sum_comp σ (f (σ i))
    simp_rw [hinner]
    exact Equiv.sum_comp σ fun i ↦ ∑ j : Fin n, f i j
  linarith

/-- Joint permutation invariance: relabeling both forecast and settlement intervals by the same
permutation $\sigma \in \mathfrak{S}_n$ preserves `spreadRankScore`. -/
theorem spreadRankScore_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (phat p : Fin n → ℝ) :
    spreadRankScore (phat ∘ σ) (p ∘ σ) = spreadRankScore phat p := by
  let numF : Fin n → Fin n → ℝ := fun i j ↦
    |p j - p i| * Real.sign (phat j - phat i) * Real.sign (p j - p i)
  let denF : Fin n → Fin n → ℝ := fun i j ↦ |p j - p i|
  have hnumF_symm : ∀ i j, numF i j = numF j i := fun i j ↦ by
    simp only [numF]
    have h1 : p i - p j = -(p j - p i) := by ring
    have h2 : phat i - phat j = -(phat j - phat i) := by ring
    rw [h1, h2, abs_neg, Real.sign_neg, Real.sign_neg]
    ring
  have hnum_eq := sum_lt_perm_eq σ numF hnumF_symm fun i ↦ by simp [numF]
  have hden_eq := sum_lt_perm_eq σ denF (fun i j ↦ abs_sub_comm (p j) (p i)) fun i ↦ by
    simp [denF]
  rw [spreadRankScore_eq_div, spreadRankScore_eq_div]
  change (∑ i : Fin n, ∑ j : Fin n, if i < j then numF (σ i) (σ j) else 0) /
      (∑ i : Fin n, ∑ j : Fin n, if i < j then denF (σ i) (σ j) else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if i < j then numF i j else 0) /
      (∑ i : Fin n, ∑ j : Fin n, if i < j then denF i j else 0)
  rw [hnum_eq, hden_eq]

private theorem measurable_real_sign : Measurable Real.sign := by
  change Measurable fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    measurable_const

/-- Joint Borel measurability of `spreadRankScore` on `(Fin n → ℝ) × (Fin n → ℝ)`. -/
theorem measurable_spreadRankScore {n : ℕ} :
    Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ spreadRankScore z.1 z.2) := by
  have heq : (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ spreadRankScore z.1 z.2) =
      fun z ↦ (∑ i : Fin n, ∑ j : Fin n,
        if i < j then
          |z.2 j - z.2 i| * Real.sign (z.1 j - z.1 i) * Real.sign (z.2 j - z.2 i)
        else 0) /
      (∑ i : Fin n, ∑ j : Fin n, if i < j then |z.2 j - z.2 i| else 0) :=
    funext fun z ↦ spreadRankScore_eq_div z.1 z.2
  rw [heq]
  have hcoord1 : ∀ k : Fin n, Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ z.1 k) :=
    fun k ↦ (measurable_pi_apply k).comp measurable_fst
  have hcoord2 : ∀ k : Fin n, Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ z.2 k) :=
    fun k ↦ (measurable_pi_apply k).comp measurable_snd
  refine Measurable.div ?_ ?_
  · refine Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      have hd2 : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ z.2 j - z.2 i :=
        (hcoord2 j).sub (hcoord2 i)
      have hd1 : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ z.1 j - z.1 i :=
        (hcoord1 j).sub (hcoord1 i)
      exact ((continuous_abs.measurable.comp hd2).mul (measurable_real_sign.comp hd1)).mul
        (measurable_real_sign.comp hd2)
    · simp only [hij, ↓reduceIte]
      exact measurable_const
  · refine Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      exact continuous_abs.measurable.comp ((hcoord2 j).sub (hcoord2 i))
    · simp only [hij, ↓reduceIte]
      exact measurable_const

/-- Summing `spreadRankScore (phat ∘ σ) p` over all permutations $\sigma \in \mathfrak{S}_n$
yields `0`. -/
theorem sum_perm_spreadRankScore_eq_zero {n : ℕ} (phat p : Fin n → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), spreadRankScore (phat ∘ σ) p = 0 := by
  classical
  simp_rw [spreadRankScore_eq_div, ← Finset.sum_div]
  refine div_eq_zero_iff.mpr (Or.inl ?_)
  simp only [Function.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with hij
  · have hsum_sign : ∑ σ : Equiv.Perm (Fin n), Real.sign (phat (σ j) - phat (σ i)) = 0 := by
      let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.mulRight (Equiv.swap i j)
      have he : ∑ σ : Equiv.Perm (Fin n), Real.sign (phat (σ j) - phat (σ i)) =
          -∑ σ : Equiv.Perm (Fin n), Real.sign (phat (σ j) - phat (σ i)) := by
        conv_lhs => rw [← Equiv.sum_comp e]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have h1 : (e σ) j = σ i := by simp [e, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        have h2 : (e σ) i = σ j := by simp [e, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        rw [h1, h2]
        have hsub : phat (σ i) - phat (σ j) = -(phat (σ j) - phat (σ i)) := by ring
        rw [hsub, Real.sign_neg]
      linarith
    have hpull : (∑ σ : Equiv.Perm (Fin n),
          |p j - p i| * Real.sign (phat (σ j) - phat (σ i)) * Real.sign (p j - p i)) =
        (|p j - p i| * Real.sign (p j - p i)) *
          ∑ σ : Equiv.Perm (Fin n), Real.sign (phat (σ j) - phat (σ i)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ ↦ by ring
    rw [hpull, hsum_sign, mul_zero]
  · simp

/-- Explicit weighted-sum zero expectation under `PMF.uniformFintype (Equiv.Perm (Fin n))`. -/
theorem sum_pmf_uniformFintype_mul_spreadRankScore_eq_zero {n : ℕ} (phat p : Fin n → ℝ) :
    ∑ σ : Equiv.Perm (Fin n),
        ((PMF.uniformFintype (Equiv.Perm (Fin n))) σ).toReal * spreadRankScore (phat ∘ σ) p =
      0 := by
  simp only [PMF.uniformFintype_apply, ← Finset.mul_sum, sum_perm_spreadRankScore_eq_zero,
    mul_zero]

/-- Expectation of `spreadRankScore (phat ∘ σ) p` under the uniform probability measure
`PMF.uniformFintype (Equiv.Perm (Fin n))` equals `0`. -/
theorem pmf_uniformFintype_spreadRankScore_eq_zero {n : ℕ}
    (phat p : Fin n → ℝ) :
    @integral (Equiv.Perm (Fin n)) ℝ _ _ (⊤ : MeasurableSpace (Equiv.Perm (Fin n)))
        (@PMF.toMeasure (Equiv.Perm (Fin n)) (⊤ : MeasurableSpace (Equiv.Perm (Fin n)))
          (PMF.uniformFintype (Equiv.Perm (Fin n))))
        (fun σ ↦ spreadRankScore (phat ∘ σ) p) = 0 := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) :=
    DiscreteMeasurableSpace.toMeasurableSingletonClass
  rw [PMF.integral_eq_sum]
  simp only [PMF.uniformFintype_apply, smul_eq_mul, ← Finset.mul_sum,
    sum_perm_spreadRankScore_eq_zero, mul_zero]

/-- Probability-space zero expectation for a random permutation `σRV` that is uniformly
distributed on `Equiv.Perm (Fin n)` and independent of the a.e.-measurable pair `(phatRV, pRV)`.
-/
theorem integral_spreadRankScore_perm_eq_zero_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ}
    {phatRV pRV : Ω → Fin n → ℝ} {σRV : Ω → Equiv.Perm (Fin n)}
    (hphat : AEMeasurable phatRV P) (hp : AEMeasurable pRV P)
    (hσ : @HasLaw Ω (Equiv.Perm (Fin n)) _ (⊤ : MeasurableSpace (Equiv.Perm (Fin n))) σRV
      (@PMF.toMeasure (Equiv.Perm (Fin n)) (⊤ : MeasurableSpace (Equiv.Perm (Fin n)))
        (PMF.uniformFintype (Equiv.Perm (Fin n)))) P)
    (hIndep : @IndepFun Ω (Equiv.Perm (Fin n)) ((Fin n → ℝ) × (Fin n → ℝ)) _
      (⊤ : MeasurableSpace (Equiv.Perm (Fin n))) _ σRV (fun ω ↦ (phatRV ω, pRV ω)) P) :
    ∫ ω, spreadRankScore (fun t ↦ phatRV ω (σRV ω t)) (pRV ω) ∂P = 0 := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) :=
    DiscreteMeasurableSpace.toMeasurableSingletonClass
  let _ : IsProbabilityMeasure P := hσ.isProbabilityMeasure
  let μσ : Measure (Equiv.Perm (Fin n)) :=
    (PMF.uniformFintype (Equiv.Perm (Fin n))).toMeasure
  let ν : Measure ((Fin n → ℝ) × (Fin n → ℝ)) := P.map (fun ω ↦ (phatRV ω, pRV ω))
  let Φ : Equiv.Perm (Fin n) × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ :=
    fun q ↦ spreadRankScore (q.2.1 ∘ q.1) q.2.2
  have hΦ_meas : Measurable Φ := by
    refine measurable_from_prod_countable_right fun σ ↦ ?_
    have hcomp : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ (z.1 ∘ σ, z.2) :=
      (measurable_pi_iff.mpr fun t ↦
        (measurable_pi_apply (σ t)).comp measurable_fst).prodMk measurable_snd
    exact measurable_spreadRankScore.comp hcomp
  have h_joint : AEMeasurable (fun ω ↦ (phatRV ω, pRV ω)) P := hphat.prodMk hp
  have h_pair : AEMeasurable (fun ω ↦ (σRV ω, (phatRV ω, pRV ω))) P :=
    hσ.aemeasurable.prodMk h_joint
  have h_map : P.map (fun ω ↦ (σRV ω, (phatRV ω, pRV ω))) = μσ.prod ν := by
    rw [hIndep.map_prod_eq_prod_map_map hσ.aemeasurable h_joint, hσ.map_eq]
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff h_joint).mpr inferInstance
  have hΦ_int : Integrable Φ (μσ.prod ν) :=
    Integrable.of_bound hΦ_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q ↦ by
      rw [Real.norm_eq_abs]
      exact abs_spreadRankScore_le_one (q.2.1 ∘ q.1) q.2.2)
  calc ∫ ω, spreadRankScore (fun t ↦ phatRV ω (σRV ω t)) (pRV ω) ∂P
      = ∫ ω, Φ (σRV ω, (phatRV ω, pRV ω)) ∂P := rfl
    _ = ∫ q, Φ q ∂(P.map (fun ω ↦ (σRV ω, (phatRV ω, pRV ω)))) :=
          (integral_map h_pair hΦ_meas.aestronglyMeasurable).symm
    _ = ∫ q, Φ q ∂(μσ.prod ν) := by rw [h_map]
    _ = ∫ z, (∫ σ, Φ (σ, z) ∂μσ) ∂ν := integral_prod_symm Φ hΦ_int
    _ = ∫ z, (0 : ℝ) ∂ν := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
          exact pmf_uniformFintype_spreadRankScore_eq_zero z.1 z.2
    _ = 0 := by simp

/-- Probability-space zero expectation for an independent uniformly random ordering: if
$\sigma \sim \mathrm{Unif}(\mathfrak{S}_n)$ is independent of $(\hat p, p)$, then
$\mathbb{E}[\mathrm{SR}(\hat p \circ \sigma, p)] = 0$. -/
theorem integral_spreadRankScore_perm_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ}
    {phatRV pRV : Ω → Fin n → ℝ} {σRV : Ω → Equiv.Perm (Fin n)}
    (hphat : Measurable phatRV) (hp : Measurable pRV)
    (hσ : @HasLaw Ω (Equiv.Perm (Fin n)) _ (⊤ : MeasurableSpace (Equiv.Perm (Fin n))) σRV
      (@PMF.toMeasure (Equiv.Perm (Fin n)) (⊤ : MeasurableSpace (Equiv.Perm (Fin n)))
        (PMF.uniformFintype (Equiv.Perm (Fin n)))) P)
    (hIndep : @IndepFun Ω (Equiv.Perm (Fin n)) ((Fin n → ℝ) × (Fin n → ℝ)) _
      (⊤ : MeasurableSpace (Equiv.Perm (Fin n))) _ σRV (fun ω ↦ (phatRV ω, pRV ω)) P) :
    ∫ ω, spreadRankScore (fun t ↦ phatRV ω (σRV ω t)) (pRV ω) ∂P = 0 :=
  integral_spreadRankScore_perm_eq_zero_of_aemeasurable hphat.aemeasurable hp.aemeasurable hσ
    hIndep

/-- Specialization of `integral_spreadRankScore_perm_eq_zero` to a deterministic forecast template
`phat` permuted by an independent uniform random permutation `σRV` relative to `pRV`. -/
theorem integral_spreadRankScore_perm_const_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ}
    (phat : Fin n → ℝ) {pRV : Ω → Fin n → ℝ} {σRV : Ω → Equiv.Perm (Fin n)}
    (hp : Measurable pRV)
    (hσ : @HasLaw Ω (Equiv.Perm (Fin n)) _ (⊤ : MeasurableSpace (Equiv.Perm (Fin n))) σRV
      (@PMF.toMeasure (Equiv.Perm (Fin n)) (⊤ : MeasurableSpace (Equiv.Perm (Fin n)))
        (PMF.uniformFintype (Equiv.Perm (Fin n)))) P)
    (hIndep : @IndepFun Ω (Equiv.Perm (Fin n)) (Fin n → ℝ) _
      (⊤ : MeasurableSpace (Equiv.Perm (Fin n))) _ σRV pRV P) :
    ∫ ω, spreadRankScore (fun t ↦ phat (σRV ω t)) (pRV ω) ∂P = 0 := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  exact integral_spreadRankScore_perm_eq_zero measurable_const hp hσ
    (hIndep.comp measurable_id (measurable_const.prodMk measurable_id))

end SpreadRankScore

end Papers.arxiv_2608_08377
