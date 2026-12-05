module

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import Papers.arxiv_2609_37508.Defs

import Mathlib.Algebra.Order.Chebyshev
import Papers.arxiv_2609_37508.SecondMoment

/-!
# Main Theorem: Positive Lower Asymptotic Density of $a^2 + b^2 + 2^{c^2}$

This module combines the first-moment lower bound and second-moment upper bound for
`Papers.arxiv_2609_37508.panZhangRepCount` via the Cauchy--Schwarz inequality to prove that
`Papers.arxiv_2609_37508.panZhangCount x` grows at least linearly in `x`, and deduces that the set
of positive integers of the form `a ^ 2 + b ^ 2 + 2 ^ (c ^ 2)` (`a, b, c ∈ ℕ`) has strictly
positive lower asymptotic density (`main.tex`, `arXiv:2609.37508`).

## Main declarations

* `Papers.arxiv_2609_37508.panZhangCount_ge`: linear lower bound
  `c * x ≤ (Papers.arxiv_2609_37508.panZhangCount x : ℝ)` for large `x`.
* `Papers.arxiv_2609_37508.pos_lowerAsymptoticDensity_panZhangImageSet`: positivity of
  `ProbabilityTheory.lowerAsymptoticDensity Papers.arxiv_2609_37508.panZhangImageSet`.
* `Papers.arxiv_2609_37508.pos_lowerAsymptoticDensity_sq_add_sq_add_two_pow_sq`: explicit
  set-comprehension form of positive lower asymptotic density.
* `Papers.arxiv_2609_37508.pos_lowerAsymptoticDensity_pos_sq_add_sq_add_two_pow_sq`:
  positive-integer set form of positive lower asymptotic density.
* `Papers.arxiv_2609_37508.one_mem_panZhangImageSet`,
  `Papers.arxiv_2609_37508.three_mem_panZhangImageSet`,
  `Papers.arxiv_2609_37508.panZhangRepCount_three`,
  `Papers.arxiv_2609_37508.not_mem_panZhangImageSet_eight`: concrete positive and negative
  representation witnesses.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.37508`):

* Section 1 (Theorem 1.1): main positive-proportion theorem for `a ^ 2 + b ^ 2 + 2 ^ (c ^ 2)`
  (`Papers.arxiv_2609_37508.pos_lowerAsymptoticDensity_panZhangImageSet`,
  `Papers.arxiv_2609_37508.pos_lowerAsymptoticDensity_sq_add_sq_add_two_pow_sq`,
  `Papers.arxiv_2609_37508.pos_lowerAsymptoticDensity_pos_sq_add_sq_add_two_pow_sq`).
* Section 3: Cauchy--Schwarz deduction of `B(x) ≫ x` from the first and second moments
  (`Papers.arxiv_2609_37508.panZhangCount_ge`) and positive-density conclusion.
-/

@[expose] public section

namespace Papers.arxiv_2609_37508

/-! ### Cauchy--Schwarz Linear Lower Bound -/

/-- Cauchy--Schwarz linear lower bound for `Papers.arxiv_2609_37508.panZhangCount`: there exist
`c > 0` and `x₀ ≥ 2` such that `c * x ≤ (Papers.arxiv_2609_37508.panZhangCount x : ℝ)` for all
`x ≥ x₀`. -/
theorem panZhangCount_ge :
    ∃ c > (0 : ℝ), ∃ x₀ : ℝ, 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → c * x ≤ (panZhangCount x : ℝ) := by
  obtain ⟨c₁, hc₁, x₀, hx₀, hfirst⟩ := firstMoment_panZhangRepCount_ge
  obtain ⟨C, hC, hsecond⟩ := secondMoment_panZhangRepCount_le
  refine ⟨c₁ ^ 2 / C, by positivity, x₀, by linarith, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  let s : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 0 < panZhangRepCount n)
  have hsum1_eq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (panZhangRepCount n : ℝ) =
      ∑ n ∈ s, (panZhangRepCount n : ℝ) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun n hn hns ↦ ?_).symm
    rw [Finset.mem_filter, not_and, not_lt] at hns
    have hn0 : panZhangRepCount n = 0 := Nat.eq_zero_of_le_zero (hns hn)
    simp [hn0]
  have hsum2_le : ∑ n ∈ s, (panZhangRepCount n : ℝ) ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (panZhangRepCount n : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have hcs : (∑ n ∈ s, (panZhangRepCount n : ℝ)) ^ 2 ≤
      (s.card : ℝ) * ∑ n ∈ s, (panZhangRepCount n : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h1 : (c₁ * x) ^ 2 ≤ (∑ n ∈ s, (panZhangRepCount n : ℝ)) ^ 2 := by
    have hle := (hfirst x hx).trans_eq hsum1_eq
    exact pow_le_pow_left₀ (by positivity) hle 2
  have h2 : (s.card : ℝ) * ∑ n ∈ s, (panZhangRepCount n : ℝ) ^ 2 ≤
      (panZhangCount x : ℝ) * (C * x) := by
    rw [← panZhangCount_def x]
    exact mul_le_mul_of_nonneg_left (hsum2_le.trans (hsecond x hx2)) (Nat.cast_nonneg _)
  have hmul : (c₁ * x) ^ 2 ≤ (panZhangCount x : ℝ) * (C * x) := h1.trans (hcs.trans h2)
  have hCx_pos : 0 < C * x := mul_pos hC hx_pos
  have hdiv : (c₁ * x) ^ 2 / (C * x) ≤ (panZhangCount x : ℝ) := (div_le_iff₀ hCx_pos).mpr hmul
  have hcalc : (c₁ ^ 2 / C) * x = (c₁ * x) ^ 2 / (C * x) := by
    field_simp [hC.ne', hx_pos.ne']
  exact hcalc.symm ▸ hdiv

/-! ### Positive Lower Asymptotic Density -/

/-- The set `Papers.arxiv_2609_37508.panZhangImageSet = {a ^ 2 + b ^ 2 + 2 ^ (c ^ 2) : a, b, c ∈ ℕ}`
has strictly positive lower asymptotic natural density. -/
theorem pos_lowerAsymptoticDensity_panZhangImageSet :
    0 < ProbabilityTheory.lowerAsymptoticDensity panZhangImageSet := by
  obtain ⟨c, hc, x₀, hx₀, hcount⟩ := panZhangCount_ge
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun l : ℕ ↦ ((Set.Iic l ∩ panZhangImageSet).ncard : ℝ) / (l : ℝ)) := by
    refine Filter.isCoboundedUnder_ge_of_le (x := (1 : ℝ)) Filter.atTop fun l ↦ ?_
    rcases eq_or_ne l 0 with rfl | hl
    · simp
    · have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl)
      rw [div_le_one hl_pos]
      have hsub : Set.Iic l ∩ panZhangImageSet ⊆ (Finset.Icc 1 l : Set ℕ) := by
        intro n hn
        rcases hn with ⟨hnl, hnimg⟩
        have hne : n ≠ 0 := fun h0 ↦ zero_notMem_panZhangImageSet (h0 ▸ hnimg)
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne, Set.mem_Iic.mp hnl⟩)
      have hle : (Set.Iic l ∩ panZhangImageSet).ncard ≤ l := by
        calc (Set.Iic l ∩ panZhangImageSet).ncard
            ≤ (Finset.Icc 1 l : Set ℕ).ncard :=
              Set.ncard_le_ncard hsub (Finset.finite_toSet _)
          _ = (Finset.Icc 1 l).card := Set.ncard_coe_finset _
          _ = l := by simp
      exact_mod_cast hle
  have hev : ∀ᶠ l : ℕ in Filter.atTop,
      c ≤ ((Set.Iic l ∩ panZhangImageSet).ncard : ℝ) / (l : ℝ) := by
    rw [Filter.eventually_atTop]
    refine ⟨⌈x₀⌉₊, fun l hl ↦ ?_⟩
    have hxl : x₀ ≤ (l : ℝ) := (Nat.le_ceil x₀).trans (Nat.cast_le.mpr hl)
    have hl_pos : (0 : ℝ) < (l : ℝ) := by linarith
    have hset : Set.Iic l ∩ panZhangImageSet =
        {n : ℕ | (n : ℝ) ≤ (l : ℝ) ∧ n ∈ panZhangImageSet} := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_ofPred_eq, Nat.cast_le]
    have hncard : (Set.Iic l ∩ panZhangImageSet).ncard = panZhangCount (l : ℝ) := by
      rw [hset, panZhangCount_eq_ncard_le]
    rw [hncard, le_div_iff₀ hl_pos]
    exact hcount (l : ℝ) hxl
  rw [ProbabilityTheory.lowerAsymptoticDensity_eq_liminf_Iic_div]
  exact hc.trans_le (Filter.le_liminf_of_le hcob hev)

/-- A positive proportion of natural numbers can be represented in the form
`a ^ 2 + b ^ 2 + 2 ^ (c ^ 2)` with `a, b, c ∈ ℕ`. -/
theorem pos_lowerAsymptoticDensity_sq_add_sq_add_two_pow_sq :
    0 < ProbabilityTheory.lowerAsymptoticDensity
      {n : ℕ | ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + 2 ^ (c ^ 2)} := by
  have hset : panZhangImageSet = {n : ℕ | ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + 2 ^ (c ^ 2)} := by
    ext n
    simp only [mem_panZhangImageSet_iff, Set.mem_ofPred_eq]
  simpa only [← hset] using pos_lowerAsymptoticDensity_panZhangImageSet

/-- A positive proportion of positive integers can be represented in the form
`a ^ 2 + b ^ 2 + 2 ^ (c ^ 2)` with `a, b, c ∈ ℕ`. -/
theorem pos_lowerAsymptoticDensity_pos_sq_add_sq_add_two_pow_sq :
    0 < ProbabilityTheory.lowerAsymptoticDensity
      {n : ℕ | 0 < n ∧ ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + 2 ^ (c ^ 2)} := by
  have hset :
      panZhangImageSet = {n : ℕ | 0 < n ∧ ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + 2 ^ (c ^ 2)} := by
    ext n
    simp only [Set.mem_ofPred_eq, mem_panZhangImageSet_iff]
    refine ⟨fun h ↦ ⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, h⟩, fun h ↦ h.2⟩
    exact zero_notMem_panZhangImageSet (h0 ▸ mem_panZhangImageSet_iff.mpr h)
  simpa only [← hset] using pos_lowerAsymptoticDensity_panZhangImageSet

/-! ### Concrete Sanity Witnesses -/

/-- `1 = 0 ^ 2 + 0 ^ 2 + 2 ^ (0 ^ 2)` belongs to `Papers.arxiv_2609_37508.panZhangImageSet`. -/
theorem one_mem_panZhangImageSet : 1 ∈ panZhangImageSet :=
  mem_panZhangImageSet_iff.mpr ⟨0, 0, 0, rfl⟩

/-- `3 = 1 ^ 2 + 1 ^ 2 + 2 ^ (0 ^ 2)` belongs to `Papers.arxiv_2609_37508.panZhangImageSet`. -/
theorem three_mem_panZhangImageSet : 3 ∈ panZhangImageSet :=
  mem_panZhangImageSet_iff.mpr ⟨1, 1, 0, rfl⟩

private lemma lt_two_of_two_pow_sq_lt_sixteen {c : ℕ} (h : 2 ^ (c ^ 2) < 16) : c < 2 := by
  by_contra hc_ge
  have hle2 : 2 ≤ c := Nat.le_of_not_lt hc_ge
  have hsq : 4 ≤ c ^ 2 := by nlinarith
  have hpow : 16 ≤ 2 ^ (c ^ 2) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hsq
  omega

/-- `3` has exactly `2` representations `(2, 0)` and `(1, 1)` of the form `m + 2 ^ (c ^ 2)`
with `m ∈ 𝒮` and `c ∈ ℕ`. -/
theorem panZhangRepCount_three : panZhangRepCount 3 = 2 := by
  have hset : panZhangRepFinset 3 = {(2, 0), (1, 1)} := by
    ext ⟨m, c⟩
    simp only [mem_panZhangRepFinset_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨_, hsum⟩
      have hc2 : c < 2 := lt_two_of_two_pow_sq_lt_sixteen (by omega)
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · left
        exact ⟨by omega, rfl⟩
      · right
        exact ⟨by omega, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨isSumTwoSquares_two, by norm_num⟩
      · exact ⟨isSumTwoSquares_one, by norm_num⟩
  rw [panZhangRepCount_def, hset, Finset.card_pair (by decide)]

/-- `8` does not belong to `Papers.arxiv_2609_37508.panZhangImageSet`, showing non-triviality of
the representation set. -/
theorem not_mem_panZhangImageSet_eight : 8 ∉ panZhangImageSet := by
  rw [mem_panZhangImageSet_iff]
  rintro ⟨a, b, c, h⟩
  have hc2 : c < 2 := lt_two_of_two_pow_sq_lt_sixteen (by omega)
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
  · exact not_isSumTwoSquares_seven (isSumTwoSquares_iff_eq_sq_add_sq.mpr ⟨a, b, by omega⟩)
  · exact not_isSumTwoSquares_six (isSumTwoSquares_iff_eq_sq_add_sq.mpr ⟨a, b, by omega⟩)

end Papers.arxiv_2609_37508
