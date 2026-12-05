module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naihong Hu, Hong Ji, "Quantum MDS codes from complements of unions of finite-field subsets",
arXiv:2609.09943 (v1), https://arxiv.org/abs/2609.09943. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2609_09943.LinearComparisons

import Mathlib.FieldTheory.Finite.Basic

/-!
# Infinite Subfamilies Outperforming Linear-Transformation Constructions

This module formalizes the remaining results of Section 4.3 (Corollary 4.7, Corollary 4.8, and
Table 2) of Naihong Hu and Hong Ji, *"Quantum MDS codes from complements of unions of finite-field
subsets"* (`arXiv:2609.09943v1`), verified under standard Lean axioms, together with a concrete
`GaloisField 11 2` joint benchmark.

* **Second-family comparison (Corollary 4.7)**: `second_family_llj_comparison` and
  `second_family_llj_comparison_large_q` establish pure `[[(q - R)(q - b), n + 2 - 2d, d]]_q`
  quantum MDS codes for `2 ≤ d ≤ d_* = q - (R + b) + 1 > q / 2 + 1` strictly beating
  `d_{\mathrm{LLJ}}` (using `nat_add_one_div_two_eq_ceil` for `⌈T / 2⌉` and `⌈S / 2⌉`).
* **Five infinite subfamilies (Corollary 4.8 and Table 2)**: `infinite_subfamily_row1` through
  `infinite_subfamily_row5` realize explicit subsets in each of the five complement constructions
  over `K` (`|K| = q^2`, `q` odd) satisfying the stated minimum-distance improvements and gains.

## Main declarations

* `Papers.arxiv_2609_09943.second_family_llj_comparison`,
  `Papers.arxiv_2609_09943.second_family_llj_comparison_large_q`: Corollary 4.7.
* `Papers.arxiv_2609_09943.infinite_subfamily_row1`,
  `Papers.arxiv_2609_09943.infinite_subfamily_row2`,
  `Papers.arxiv_2609_09943.infinite_subfamily_row3`,
  `Papers.arxiv_2609_09943.infinite_subfamily_row4`,
  `Papers.arxiv_2609_09943.infinite_subfamily_row5`: Corollary 4.8 and Table 2.
* `Papers.arxiv_2609_09943.galoisField_11_sq_row2_llj_benchmark`: concrete `GaloisField 11 2`
  joint verification of Corollary 4.7 and Table 2 Row 2.

## Source correspondence

* `hu-ji-2026.tex`, Section 4.3 (lines 937–1024):
  Corollary 4.7 (`\label{cor:second-comparison}`, lines 939–984) ↔
  `second_family_llj_comparison`, `second_family_llj_comparison_large_q`;
  Corollary 4.8 and Table 2 (`\label{tab:infinite-comparison}`,
  lines 987–1023) ↔ `infinite_subfamily_row1`–`infinite_subfamily_row5`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_09943

section InfiniteSubfamilies

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}

/-! ### 1. Second-Family Linear-Transformation Comparison (Corollary 4.7) -/

/-- Two-parameter comparison against Li–Liu–Jiang linear-transformation codes at length
`n = (q - R)(q - b)`: for `1 ≤ R`, `1 ≤ b`, `S = R + b ≥ 4`, and `q > 2S` (`q` odd, `|K| = q^2`),
put `h = (R * b) / q`, `T = S - h`, and `t = R * b - h * q`. If `⌈T / 2⌉ + 1 ≤ t < q - S + ⌈T / 2⌉`,
pure `[[n, n + 2 - 2d, d]]_q` quantum MDS codes exist for all `2 ≤ d ≤ d_* = q - S + 1` with
`d_* > q / 2 + 1`, `d_{\mathrm{LLJ}} = t + 1 - ⌈T / 2⌉`, and positive gain
`d_* - d_{\mathrm{LLJ}} = q - S + ⌈T / 2⌉ - t > 0`. -/
theorem second_family_llj_comparison (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {R b : ℕ} (hR : 1 ≤ R) (hb : 1 ≤ b) (hS4 : 4 ≤ R + b) (hqS : 2 * (R + b) < q)
    (ht_low : (R + b - R * b / q + 1) / 2 + 1 ≤ R * b - R * b / q * q)
    (ht_high : R * b - R * b / q * q < q - (R + b) + (R + b - R * b / q + 1) / 2) :
    (∀ d : ℕ, 2 ≤ d → d ≤ q - (R + b) + 1 →
      ExistsPureQuantumMDS K hK ((q - R) * (q - b)) ((q - R) * (q - b) + 2 - 2 * d) d) ∧
    (q : ℝ) / 2 + 1 < ((q - (R + b) + 1 : ℕ) : ℝ) ∧
    ((q ^ 2 - 1) / 2 < (q - R) * (q - b) ∧ (q - R) * (q - b) < q ^ 2) ∧
    lljMaxDist q (R + b - R * b / q) ((R * b - R * b / q * q : ℕ) : ℤ) =
      ((R * b - R * b / q * q : ℕ) : ℤ) + 1 - (((R + b - R * b / q + 1) / 2 : ℕ) : ℤ) ∧
    ((∀ d : ℕ, IsLLJParams q ((q - R) * (q - b)) d →
        (d : ℤ) ≤ ((R * b - R * b / q * q : ℕ) : ℤ) + 1 -
          (((R + b - R * b / q + 1) / 2 : ℕ) : ℤ) ∧ d < q - (R + b) + 1) ∧
      (∃ d : ℕ, (IsLLJFamily1Params q ((q - R) * (q - b)) d ∨
          IsLLJFamily2Params q ((q - R) * (q - b)) d) ∧
        (d : ℤ) = ((R * b - R * b / q * q : ℕ) : ℤ) + 1 -
          (((R + b - R * b / q + 1) / 2 : ℕ) : ℤ))) ∧
    (((q - (R + b) + 1 : ℕ) : ℤ) -
        (((R * b - R * b / q * q : ℕ) : ℤ) + 1 - (((R + b - R * b / q + 1) / 2 : ℕ) : ℤ)) =
      (q : ℤ) - ((R + b : ℕ) : ℤ) + (((R + b - R * b / q + 1) / 2 : ℕ) : ℤ) -
        ((R * b - R * b / q * q : ℕ) : ℤ) ∧
      0 < (q : ℤ) - ((R + b : ℕ) : ℤ) + (((R + b - R * b / q + 1) / 2 : ℕ) : ℤ) -
        ((R * b - R * b / q * q : ℕ) : ℤ)) := by
  have hex : ∀ d : ℕ, 2 ≤ d → d ≤ q - (R + b) + 1 →
      ExistsPureQuantumMDS K hK ((q - R) * (q - b)) ((q - R) * (q - b) + 2 - 2 * d) d := by
    have hfq := card_fqUnitSet hK
    have hU : (unitNormSet K q \ {-1}).card = q := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
        (neg_one_mem_unitNormSet hq)), card_unitNormSet hK, Finset.card_singleton]; omega
    obtain ⟨C₁, hC₁, hc₁⟩ := Finset.exists_subset_card_eq (s := fqUnitSet K q)
      (n := R - 1) (by omega)
    obtain ⟨D, hD, hd_c⟩ := Finset.exists_subset_card_eq (s := unitNormSet K q \ {-1})
      (n := b) (by omega)
    have hn_eq : secondLengthN2 q C₁.card D.card = (q - R) * (q - b) := by
      rw [secondLengthN2_def, hc₁, hd_c, show q - (R - 1) - 1 = q - R by omega]
    intro d hd2 hd_ub; rw [← hn_eq]
    exact exists_second_quantum_mds_family hq hK hC₁ hD (by omega) (by omega) hd2 (by omega)
  have hhalf_d : (q : ℝ) / 2 + 1 < ((q - (R + b) + 1 : ℕ) : ℝ) :=
    half_add_one_lt_max_dist_of_le_half hq (by omega)
  have hn_cast : (((q - R) * (q - b) : ℕ) : ℤ) =
      (q : ℤ) ^ 2 - ((R + b : ℕ) : ℤ) * (q : ℤ) + (R : ℤ) * (b : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add]; ring
  have hn_bounds : (q ^ 2 - 1) / 2 < (q - R) * (q - b) ∧ (q - R) * (q - b) < q ^ 2 := by
    have h2S : 2 * ((R + b : ℕ) : ℤ) ≤ (q : ℤ) - 1 := by omega
    have hRb_pos : 1 ≤ (R : ℤ) * (b : ℤ) := by nlinarith
    have hlow_z : ((q ^ 2 - 1 : ℕ) : ℤ) < ((2 * ((q - R) * (q - b)) : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by nlinarith : 1 ≤ q ^ 2), Nat.cast_pow, Nat.cast_one, Nat.cast_mul,
        show ((2 : ℕ) : ℤ) = 2 by rfl, hn_cast]
      nlinarith [mul_nonneg (Nat.cast_nonneg q)
        (by linarith : (0 : ℤ) ≤ (q : ℤ) - 1 - 2 * ((R + b : ℕ) : ℤ))]
    have hlow_n := Nat.cast_lt.mp hlow_z
    refine ⟨by omega, ?_⟩
    simpa [sq] using Nat.mul_lt_mul_of_lt_of_lt (by omega : q - R < q) (by omega : q - b < q)
  have hdiv := Nat.div_add_mod (R * b) q
  rw [mul_comm q (R * b / q)] at hdiv
  have hmod := Nat.mod_lt (R * b) (by omega : 0 < q)
  have hh_lt_b : R * b / q < b :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (by omega : R < q) hb)
  have hT_bounds : 2 ≤ R + b - R * b / q ∧ R + b - R * b / q ≤ q - 2 := by
    have hle_sum : R + b - R * b / q ≤ R + b := Nat.sub_le _ _
    have hlow : 2 ≤ R + b - R * b / q := by
      rcases eq_or_lt_of_le hR with rfl | hR2
      · rw [one_mul, Nat.div_eq_of_lt (by omega : b < q)]; omega
      · have : 1 ≤ b - R * b / q := by omega
        omega
    exact ⟨hlow, by omega⟩
  have hn_T : (((q - R) * (q - b) : ℕ) : ℤ) =
      (q : ℤ) ^ 2 - ((R + b - R * b / q : ℕ) : ℤ) * (q : ℤ) +
        ((R * b - R * b / q * q : ℕ) : ℤ) := by
    rw [hn_cast, Nat.cast_sub (by omega : R * b / q ≤ R + b),
      Nat.cast_sub (Nat.div_mul_le_self (R * b) q)]; push_cast; ring
  have hmax_eq : lljMaxDist q (R + b - R * b / q) ((R * b - R * b / q * q : ℕ) : ℤ) =
      ((R * b - R * b / q * q : ℕ) : ℤ) + 1 - (((R + b - R * b / q + 1) / 2 : ℕ) : ℤ) := by
    have hβ : betaParity (R + b - R * b / q) ≤ 1 := by rw [betaParity_def]; split_ifs <;> omega
    rw [lljMaxDist_def]; split_ifs <;> omega
  obtain ⟨-, hub_llj, hatt_llj, -⟩ := llj_comparison_band hq hT_bounds.1 hT_bounds.2
    (by omega) (by omega) hn_T hn_bounds.1
  obtain ⟨d, hd, hdeq⟩ := hatt_llj (by rw [hmax_eq]; omega)
  have hcast_d : ((q - (R + b) + 1 : ℕ) : ℤ) = (q : ℤ) - ((R + b : ℕ) : ℤ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
  have hpos : 0 < (q : ℤ) - ((R + b : ℕ) : ℤ) + (((R + b - R * b / q + 1) / 2 : ℕ) : ℤ) -
      ((R * b - R * b / q * q : ℕ) : ℤ) := by
    have hlt_z := (Nat.cast_lt (α := ℤ)).mpr ht_high
    rw [Nat.cast_add, Nat.cast_sub (by omega : R + b ≤ q)] at hlt_z
    rw [Nat.cast_sub (Nat.div_mul_le_self (R * b) q)] at hlt_z
    omega
  refine ⟨hex, hhalf_d, hn_bounds, hmax_eq, ⟨fun d' hd' ↦ ?_, ⟨d, hd, hdeq.trans hmax_eq⟩⟩,
    ⟨by rw [hcast_d]; ring, hpos⟩⟩
  have hle := (hub_llj d' hd').trans_eq hmax_eq
  exact ⟨hle, (Nat.cast_lt (α := ℤ)).mp (by rw [hcast_d]; linarith)⟩

/-- Large-`q` specialization of the two-parameter linear-transformation comparison: when
`q > max (2S) (Rb + ⌊S / 2⌋)`, we have `d_{\mathrm{LLJ}} = Rb + 1 - ⌈S / 2⌉` and positive gain
`d_* - d_{\mathrm{LLJ}} = q - ⌊S / 2⌋ - Rb > 0`. -/
theorem second_family_llj_comparison_large_q (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {R b : ℕ} (hR : 1 ≤ R) (hb : 1 ≤ b) (hS4 : 4 ≤ R + b)
    (hq_large : max (2 * (R + b)) (R * b + (R + b) / 2) < q) :
    (∀ d : ℕ, 2 ≤ d → d ≤ q - (R + b) + 1 →
      ExistsPureQuantumMDS K hK ((q - R) * (q - b)) ((q - R) * (q - b) + 2 - 2 * d) d) ∧
    (q : ℝ) / 2 + 1 < ((q - (R + b) + 1 : ℕ) : ℝ) ∧
    ((q ^ 2 - 1) / 2 < (q - R) * (q - b) ∧ (q - R) * (q - b) < q ^ 2) ∧
    lljMaxDist q (R + b) ((R * b : ℕ) : ℤ) =
      ((R * b : ℕ) : ℤ) + 1 - (((R + b + 1) / 2 : ℕ) : ℤ) ∧
    ((∀ d : ℕ, IsLLJParams q ((q - R) * (q - b)) d →
        (d : ℤ) ≤ ((R * b : ℕ) : ℤ) + 1 - (((R + b + 1) / 2 : ℕ) : ℤ) ∧ d < q - (R + b) + 1) ∧
      (∃ d : ℕ, (IsLLJFamily1Params q ((q - R) * (q - b)) d ∨
          IsLLJFamily2Params q ((q - R) * (q - b)) d) ∧
        (d : ℤ) = ((R * b : ℕ) : ℤ) + 1 - (((R + b + 1) / 2 : ℕ) : ℤ))) ∧
    (((q - (R + b) + 1 : ℕ) : ℤ) -
        (((R * b : ℕ) : ℤ) + 1 - (((R + b + 1) / 2 : ℕ) : ℤ)) =
      (q : ℤ) - (((R + b) / 2 : ℕ) : ℤ) - ((R * b : ℕ) : ℤ) ∧
      0 < (q : ℤ) - (((R + b) / 2 : ℕ) : ℤ) - ((R * b : ℕ) : ℤ)) := by
  obtain ⟨hqS, hqRb⟩ := max_lt_iff.mp hq_large
  have hh0 : R * b / q = 0 := Nat.div_eq_of_lt (by omega)
  have hRb_ge : R + b - 1 ≤ R * b := by
    have hprod : 0 ≤ ((R : ℤ) - 1) * ((b : ℤ) - 1) := mul_nonneg (by omega) (by omega)
    exact (Nat.cast_le (α := ℤ)).mp (by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_one]; linarith)
  have hmain := second_family_llj_comparison hq hK hR hb hS4 hqS
    (by rw [hh0]; omega) (by rw [hh0]; omega)
  simp only [hh0, Nat.sub_zero, Nat.zero_mul] at hmain
  obtain ⟨hex, hhalf_d, hn_bounds, hmax_eq, hllj, hgain, -⟩ := hmain
  have hh : ((R + b : ℕ) : ℤ) - (((R + b + 1) / 2 : ℕ) : ℤ) = (((R + b) / 2 : ℕ) : ℤ) := by omega
  have hlt_z := (Nat.cast_lt (α := ℤ)).mpr hqRb
  rw [Nat.cast_add] at hlt_z
  exact ⟨hex, hhalf_d, hn_bounds, hmax_eq, hllj, ⟨by linarith, by linarith⟩⟩

/-! ### 2. Five Explicit Infinite Subfamilies (Corollary 4.8 and Table 2) -/

private lemma exists_unitNormSet_generator (hK : Fintype.card K = q ^ 2) :
    ∃ ρ : K, ρ ∈ unitNormSet K q ∧ orderOf ρ = q + 1 := by
  obtain ⟨g, hg⟩ := exists_primitive_generator hK
  refine ⟨(g : K) ^ (q - 1), mem_unitNormSet.mpr ?_, orderOf_pow_q_sub_one hK hg⟩
  rw [← pow_mul]; exact pow_q_sub_one_mul_q_add_one_eq_one hK (Units.ne_zero g)

private lemma pair_one_neg_one_props (hq : Odd q) (hK : Fintype.card K = q ^ 2) :
    ({1, -1} : Finset K) ⊆ fqUnitSet K q ∧ ({1, -1} : Finset K) ⊆ fqSet K q ∧
      ({1, -1} : Finset K).card = 2 := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, Finset.card_pair (neg_one_ne_one_of_odd hq hK).symm⟩
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · exact mem_fqUnitSet.mpr ⟨one_ne_zero, one_pow q⟩
    · rw [Finset.mem_singleton.mp hx]
      exact mem_fqUnitSet.mpr ⟨neg_ne_zero.mpr one_ne_zero, mem_fqSet.mp (neg_one_mem_fqSet hK)⟩
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · exact one_mem_fqSet
    · exact Finset.mem_singleton.mp hx ▸ neg_one_mem_fqSet hK

private lemma sub_div_four_mem_fqUnitSet (hq : Odd q) (hK : Fintype.card K = q ^ 2) {a : K}
    (ha : a ∈ fqUnitSet K q) (ha1 : a ≠ 1) :
    (1 - a) / 4 ∈ fqUnitSet K q ∧ (1 : K) ^ 2 - 4 * ((1 - a) / 4) = a := by
  have h2 := two_ne_zero_of_odd hq hK
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have h4_fq : (4 : K) ∈ fqSet K q := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_mem_fqSet (two_mem_fqSet hK) (two_mem_fqSet hK)
  refine ⟨mem_fqUnitSet.mpr ⟨div_ne_zero (sub_ne_zero.mpr ha1.symm) h4,
    mem_fqSet.mp (div_mem_fqSet (sub_mem_fqSet hK one_mem_fqSet (mem_fqSet.mpr (mem_fqUnitSet.mp
      ha).2)) h4_fq)⟩, by field_simp [h4]; ring⟩

private lemma infinite_subfamily_package (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {S n dStar : ℕ} {θ dLLJ gain : ℤ}
    (hadm : IsAdmissibleTable1Params K q S θ n)
    (hdStar : dStar = q - S + 1) (hS1 : 2 ≤ S) (hS_half : S ≤ (q - 1) / 2)
    (hS2 : S ≤ q - 2) (hθ1 : -(q : ℤ) + 2 ≤ θ) (hθ2 : θ ≤ (q : ℤ))
    (hn_half : (q ^ 2 - 1) / 2 < n)
    (hdLLJ : lljMaxDist q S θ = dLLJ) (hdLLJ_ge2 : 2 ≤ dLLJ)
    (hgain : (dStar : ℤ) - dLLJ = gain) (hgain_pos : 0 < gain) :
    IsAdmissibleTable1Params K q S θ n ∧
    (∀ d : ℕ, 2 ≤ d → d ≤ dStar → ExistsPureQuantumMDS K hK n (n + 2 - 2 * d) d) ∧
    (q : ℝ) / 2 + 1 < (dStar : ℝ) ∧
    lljMaxDist q S θ = dLLJ ∧
    ((∀ d : ℕ, IsLLJParams q n d → (d : ℤ) ≤ dLLJ ∧ d < dStar) ∧
      (∃ d : ℕ, (IsLLJFamily1Params q n d ∨ IsLLJFamily2Params q n d) ∧ (d : ℤ) = dLLJ)) ∧
    ((dStar : ℤ) - dLLJ = gain ∧ 0 < gain) := by
  obtain ⟨hex, hub, hatt, -, -⟩ := hadm.llj_comparison hq hK hS1 hS2 hθ1 hθ2 hn_half
  subst hdStar
  obtain ⟨d, hd, hdeq⟩ := hatt (hdLLJ.symm ▸ hdLLJ_ge2)
  refine ⟨hadm, hex, half_add_one_lt_max_dist_of_le_half hq hS_half, hdLLJ,
    ⟨fun d' hd' ↦ ⟨(hub d' hd').trans_eq hdLLJ,
      (Nat.cast_lt (α := ℤ)).mp (by linarith [(hub d' hd').trans_eq hdLLJ])⟩,
      ⟨d, hd, hdeq.trans hdLLJ⟩⟩, ⟨hgain, hgain_pos⟩⟩

/-- Infinite subfamily from the first complement construction: for odd `q ≥ 9` (`|K| = q ^ 2`),
`S = 4`, `θ = -3`, and `n = q^2 - 4q - 3` gives `d_* = q - 3 > q / 2 + 1`,
`d_{\mathrm{LLJ}} = q - 5`, and gain `2`. -/
theorem infinite_subfamily_row1 (hq : Odd q) (hK : Fintype.card K = q ^ 2) (hq9 : 9 ≤ q) :
    IsAdmissibleTable1Params K q 4 (-3) (q ^ 2 - 4 * q - 3) ∧
    (∀ d : ℕ, 2 ≤ d → d ≤ q - 3 →
      ExistsPureQuantumMDS K hK (q ^ 2 - 4 * q - 3) (q ^ 2 - 4 * q - 3 + 2 - 2 * d) d) ∧
    (q : ℝ) / 2 + 1 < ((q - 3 : ℕ) : ℝ) ∧
    lljMaxDist q 4 (-3) = (q : ℤ) - 5 ∧
    ((∀ d : ℕ, IsLLJParams q (q ^ 2 - 4 * q - 3) d → (d : ℤ) ≤ (q : ℤ) - 5 ∧ d < q - 3) ∧
      (∃ d : ℕ, (IsLLJFamily1Params q (q ^ 2 - 4 * q - 3) d ∨
        IsLLJFamily2Params q (q ^ 2 - 4 * q - 3) d) ∧ (d : ℤ) = (q : ℤ) - 5)) ∧
    (((q - 3 : ℕ) : ℤ) - ((q : ℤ) - 5) = 2 ∧ (0 : ℤ) < 2) := by
  have hq2 : 9 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq9
  have hadm : IsAdmissibleTable1Params K q 4 (-3) (q ^ 2 - 4 * q - 3) := by
    have hnsq := card_fqNonsquareUnits hq hK
    obtain ⟨N₁, hN₁, hc⟩ := Finset.exists_subset_card_eq (s := fqNonsquareUnits K q) (n := 3)
      (by omega)
    obtain ⟨ρ, hρU, -⟩ := exists_unitNormSet_generator hK
    rw [isAdmissibleTable1Params_def]
    refine Or.inl ⟨∅, N₁, {ρ ^ 2}, ∅, Finset.empty_subset _, hN₁,
      Finset.singleton_subset_iff.mpr
        (mem_unitNormEven.mpr ⟨sq ρ ▸ mul_mem_unitNormSet hρU hρU, ρ, hρU, rfl⟩),
      Finset.empty_subset _, by simp, by simp [hc]; omega, by simp [hc], by simp [hc], ?_⟩
    simp only [firstLengthN1_def, Finset.card_empty, hc, Finset.card_singleton]; omega
  refine infinite_subfamily_package hq hK hadm ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by clear hK hadm; rw [lljMaxDist_def, betaParity_def]; norm_num; omega) ?_ ?_ ?_
  all_goals clear hK hadm; omega

/-- Infinite subfamily from the second complement construction: for odd `q ≥ 11` (`|K| = q ^ 2`),
`S = 5`, `θ = 6`, and `n = q^2 - 5q + 6` gives `d_* = q - 4 > q / 2 + 1`, `d_{\mathrm{LLJ}} = 4`,
and gain `q - 8 > 0`. -/
theorem infinite_subfamily_row2 (hq : Odd q) (hK : Fintype.card K = q ^ 2) (hq11 : 11 ≤ q) :
    IsAdmissibleTable1Params K q 5 6 (q ^ 2 - 5 * q + 6) ∧
    (∀ d : ℕ, 2 ≤ d → d ≤ q - 4 →
      ExistsPureQuantumMDS K hK (q ^ 2 - 5 * q + 6) (q ^ 2 - 5 * q + 6 + 2 - 2 * d) d) ∧
    (q : ℝ) / 2 + 1 < ((q - 4 : ℕ) : ℝ) ∧
    lljMaxDist q 5 6 = 4 ∧
    ((∀ d : ℕ, IsLLJParams q (q ^ 2 - 5 * q + 6) d → (d : ℤ) ≤ 4 ∧ d < q - 4) ∧
      (∃ d : ℕ, (IsLLJFamily1Params q (q ^ 2 - 5 * q + 6) d ∨
        IsLLJFamily2Params q (q ^ 2 - 5 * q + 6) d) ∧ (d : ℤ) = 4)) ∧
    (((q - 4 : ℕ) : ℤ) - 4 = (q : ℤ) - 8 ∧ 0 < (q : ℤ) - 8) := by
  have hq2 : 11 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq11
  have hadm : IsAdmissibleTable1Params K q 5 6 (q ^ 2 - 5 * q + 6) := by
    have hC₁_sub : ({1, 2} : Finset K) ⊆ fqUnitSet K q := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact mem_fqUnitSet.mpr ⟨one_ne_zero, one_pow q⟩
      · rw [Finset.mem_singleton.mp hx]
        exact mem_fqUnitSet.mpr ⟨two_ne_zero_of_odd hq hK, mem_fqSet.mp (two_mem_fqSet hK)⟩
    obtain ⟨ρ, hρU, hρ_ord⟩ := exists_unitNormSet_generator hK
    have hρ1 : ρ ≠ -1 := by
      rintro rfl; have hle := Nat.le_of_dvd (by decide)
        (hρ_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr (by norm_num : (-1 : K) ^ 2 = 1)); omega
    have hρ2 : ρ ^ 2 ≠ -1 := fun h ↦ by
      have hdvd : orderOf ρ ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr
        (by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, h]; norm_num)
      have hle := Nat.le_of_dvd (by decide) (hρ_ord ▸ hdvd); omega
    have hρ_ne : ρ ≠ ρ ^ 2 := fun h ↦ by
      have he1 : ρ = 1 := mul_right_cancel₀ (ne_zero_of_mem_unitNormSet hρU)
        (by rw [one_mul, ← sq, ← h])
      rw [he1, orderOf_one] at hρ_ord; omega
    have hD_sub : ({ρ, ρ ^ 2} : Finset K) ⊆ unitNormSet K q \ {-1} := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_sdiff.mpr ⟨hρU, Finset.notMem_singleton.mpr hρ1⟩
      · rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_sdiff.mpr ⟨sq ρ ▸ mul_mem_unitNormSet hρU hρU,
          Finset.notMem_singleton.mpr hρ2⟩
    have hcC : ({1, 2} : Finset K).card = 2 :=
      Finset.card_pair (fun h ↦ one_ne_zero (by linear_combination -h))
    have hcD : ({ρ, ρ ^ 2} : Finset K).card = 2 := Finset.card_pair hρ_ne
    rw [isAdmissibleTable1Params_def]
    refine Or.inr (Or.inl ⟨{1, 2}, {ρ, ρ ^ 2}, hC₁_sub, hD_sub, by omega, by omega, by omega,
      by rw [hcC, hcD]; norm_num, ?_⟩)
    rw [secondLengthN2_def, hcC, hcD, show q - 2 - 1 = q - 3 by omega]
    have hmul : (q - 3) * (q - 2) + 5 * q = q ^ 2 + 6 := by
      zify [show 3 ≤ q by omega, show 2 ≤ q by omega]; ring
    omega
  refine infinite_subfamily_package hq hK hadm ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by rw [lljMaxDist_def, betaParity_def]; norm_num) ?_ ?_ ?_
  all_goals clear hK hadm; omega

/-- Infinite subfamily from the third complement construction: for odd `q ≥ 7` (`|K| = q ^ 2`),
`S = 3`, `θ = -2`, and `n = q^2 - 3q - 2` gives `d_* = q - 2 > q / 2 + 1`,
`d_{\mathrm{LLJ}} = q - 3`, and gain `1`. -/
theorem infinite_subfamily_row3 (hq : Odd q) (hK : Fintype.card K = q ^ 2) (hq7 : 7 ≤ q) :
    IsAdmissibleTable1Params K q 3 (-2) (q ^ 2 - 3 * q - 2) ∧
    (∀ d : ℕ, 2 ≤ d → d ≤ q - 2 →
      ExistsPureQuantumMDS K hK (q ^ 2 - 3 * q - 2) (q ^ 2 - 3 * q - 2 + 2 - 2 * d) d) ∧
    (q : ℝ) / 2 + 1 < ((q - 2 : ℕ) : ℝ) ∧
    lljMaxDist q 3 (-2) = (q : ℤ) - 3 ∧
    ((∀ d : ℕ, IsLLJParams q (q ^ 2 - 3 * q - 2) d → (d : ℤ) ≤ (q : ℤ) - 3 ∧ d < q - 2) ∧
      (∃ d : ℕ, (IsLLJFamily1Params q (q ^ 2 - 3 * q - 2) d ∨
        IsLLJFamily2Params q (q ^ 2 - 3 * q - 2) d) ∧ (d : ℤ) = (q : ℤ) - 3)) ∧
    (((q - 2 : ℕ) : ℤ) - ((q : ℤ) - 3) = 1 ∧ (0 : ℤ) < 1) := by
  have hq2 : 7 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq7
  have hadm : IsAdmissibleTable1Params K q 3 (-2) (q ^ 2 - 3 * q - 2) := by
    have h1_sq : (1 : K) ∈ fqSquareUnits K q :=
      mem_fqSquareUnits.mpr ⟨mem_fqUnitSet.mpr ⟨one_ne_zero, one_pow q⟩,
        1, mem_fqUnitSet.mpr ⟨one_ne_zero, one_pow q⟩, one_pow 2⟩
    have hsq_card : (fqSquareUnits K q \ {1}).card = (q - 1) / 2 - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h1_sq),
        card_fqSquareUnits hq hK, Finset.card_singleton]
    obtain ⟨S_sq, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq (s := fqSquareUnits K q \ {1})
      (n := 2) (by omega)
    obtain ⟨Δ₁, Δ₂, hΔ_ne, rfl⟩ := Finset.card_eq_two.mp hS_card
    obtain ⟨hΔ₁_sq, hΔ₁_ne1⟩ := Finset.mem_sdiff.mp (hS_sub (Finset.mem_insert_self _ _))
    obtain ⟨hΔ₂_sq, hΔ₂_ne1⟩ := Finset.mem_sdiff.mp
      (hS_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    rw [Finset.mem_singleton] at hΔ₁_ne1 hΔ₂_ne1
    obtain ⟨hν₁_u, hd₁⟩ := sub_div_four_mem_fqUnitSet hq hK
      (fqSquareUnits_subset_fqUnitSet hΔ₁_sq) hΔ₁_ne1
    obtain ⟨hν₂_u, hd₂⟩ := sub_div_four_mem_fqUnitSet hq hK
      (fqSquareUnits_subset_fqUnitSet hΔ₂_sq) hΔ₂_ne1
    have h4 : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 * 2 by norm_num]
      exact mul_ne_zero (two_ne_zero_of_odd hq hK) (two_ne_zero_of_odd hq hK)
    have hν_ne : (1 - Δ₁) / 4 ≠ (1 - Δ₂) / 4 := fun h ↦ hΔ_ne
      (by linear_combination -(div_left_inj₀ h4).mp h)
    let N : Finset K := {(1 - Δ₁) / 4, (1 - Δ₂) / 4}
    have hC_sub : ({1} : Finset K) ⊆ fqSet K q := Finset.singleton_subset_iff.mpr one_mem_fqSet
    have hN_sub : N ⊆ fqUnitSet K q := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hν₁_u
      · exact Finset.mem_singleton.mp hx ▸ hν₂_u
    have hN_card : N.card = 2 := Finset.card_pair hν_ne
    have hσ0 : thirdIntersectionSigma K q {1} N = 0 := by
      have hsum := thirdIntersectionSigma_eq_sum hq hK hC_sub hN_sub
      rw [Finset.sum_singleton, Finset.sum_pair hν_ne, hd₁, hd₂,
        quadCharQ_of_mem_fqSquareUnits hΔ₁_sq, quadCharQ_of_mem_fqSquareUnits hΔ₂_sq] at hsum
      omega
    rw [isAdmissibleTable1Params_def]
    refine Or.inr (Or.inr (Or.inl ⟨{1}, N, hC_sub, hN_sub, by simp, by omega,
      by simp [hN_card]; omega, by simp [hN_card], by rw [hσ0, hN_card]; norm_num, ?_⟩))
    rw [thirdLengthN3_def, hσ0, hN_card, Finset.card_singleton]; omega
  refine infinite_subfamily_package hq hK hadm ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by clear hK hadm; rw [lljMaxDist_def, betaParity_def]; norm_num; omega) ?_ ?_ ?_
  all_goals clear hK hadm; omega

/-- Infinite subfamily from the fourth complement construction: for odd `q ≥ 11` (`|K| = q ^ 2`),
`S = 5`, `θ = 7`, and `n = q^2 - 5q + 7` gives `d_* = q - 4 > q / 2 + 1`, `d_{\mathrm{LLJ}} = 5`,
and gain `q - 9`. -/
theorem infinite_subfamily_row4 (hq : Odd q) (hK : Fintype.card K = q ^ 2) (hq11 : 11 ≤ q) :
    IsAdmissibleTable1Params K q 5 7 (q ^ 2 - 5 * q + 7) ∧
    (∀ d : ℕ, 2 ≤ d → d ≤ q - 4 →
      ExistsPureQuantumMDS K hK (q ^ 2 - 5 * q + 7) (q ^ 2 - 5 * q + 7 + 2 - 2 * d) d) ∧
    (q : ℝ) / 2 + 1 < ((q - 4 : ℕ) : ℝ) ∧
    lljMaxDist q 5 7 = 5 ∧
    ((∀ d : ℕ, IsLLJParams q (q ^ 2 - 5 * q + 7) d → (d : ℤ) ≤ 5 ∧ d < q - 4) ∧
      (∃ d : ℕ, (IsLLJFamily1Params q (q ^ 2 - 5 * q + 7) d ∨
        IsLLJFamily2Params q (q ^ 2 - 5 * q + 7) d) ∧ (d : ℤ) = 5)) ∧
    (((q - 4 : ℕ) : ℤ) - 5 = (q : ℤ) - 9 ∧ 0 < (q : ℤ) - 9) := by
  have hq2 : 11 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq11
  have hadm : IsAdmissibleTable1Params K q 5 7 (q ^ 2 - 5 * q + 7) := by
    obtain ⟨ω, hω⟩ := exists_isAntiFrobenius hq hK
    have h2 : (2 : K) ≠ 0 := two_ne_zero_of_odd hq hK
    have hω0 : ω ≠ 0 := hω.ne_zero
    have hω_sub : ω - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hω.notMem_fqSet hq hK (h ▸ one_mem_fqSet)
    have hω_add : ω + 1 ≠ 0 :=
      fun h ↦ hω.notMem_fqSet hq hK (eq_neg_of_add_eq_zero_left h ▸ neg_one_mem_fqSet hK)
    let δ : K := (ω + 1) / (ω - 1)
    have hδ_q : δ ^ q = (ω - 1) / (ω + 1) := by
      dsimp [δ]; rw [div_pow, add_pow_q hK, sub_pow_q hK, hω.pow_q, one_pow]
      have hneg_sub : -ω - 1 ≠ 0 := fun h ↦ hω_add (by linear_combination -h)
      field_simp [hneg_sub, hω_add]; ring
    have hδU : δ ∈ unitNormSet K q := by
      rw [mem_unitNormSet, pow_succ', hδ_q]; dsimp [δ]; field_simp [hω_sub, hω_add]
    have hδ_ne1 : δ ≠ 1 := fun h ↦ h2 (by linear_combination (div_eq_one_iff_eq hω_sub).mp h)
    have hδ_ne_neg1 : δ ≠ -1 := fun h ↦
      mul_ne_zero h2 hω0 (by linear_combination (div_eq_iff hω_sub).mp h)
    obtain ⟨hE_sub, -, hE_card⟩ := pair_one_neg_one_props hq hK
    have hq_eq : q - 1 + 1 = q := by omega
    have h2q : (2 : K) ^ q = 2 := mem_fqSet.mp (two_mem_fqSet hK)
    have h2nω : 2 * -ω ≠ 0 := mul_ne_zero h2 (neg_ne_zero.mpr hω0)
    have hx1_pow : (traceIntersectionPoint ω 1 1) ^ (q - 1) = δ := by
      have hx1 : traceIntersectionPoint ω 1 1 = (ω - 1) / (2 * ω) := by
        rw [traceIntersectionPoint_def]; field_simp [h2, hω0]
      rw [hx1]; apply mul_right_cancel₀ (div_ne_zero hω_sub (mul_ne_zero h2 hω0))
      rw [← pow_succ, hq_eq, div_pow, sub_pow_q hK, mul_pow, hω.pow_q, one_pow, h2q]
      dsimp [δ]; field_simp [h2, hω0, h2nω, hω_sub]; ring
    have hx2_pow : (traceIntersectionPoint ω 1 (-1)) ^ (q - 1) = (ω - 1) / (ω + 1) := by
      have hx2 : traceIntersectionPoint ω 1 (-1) = (ω + 1) / (2 * ω) := by
        rw [traceIntersectionPoint_def]; field_simp [h2, hω0]; ring
      rw [hx2]; apply mul_right_cancel₀ (div_ne_zero hω_add (mul_ne_zero h2 hω0))
      rw [← pow_succ, hq_eq, div_pow, add_pow_q hK, mul_pow, hω.pow_q, one_pow, h2q]
      field_simp [h2, hω0, h2nω, hω_add]; ring
    have hδ_inv_ne : (ω - 1) / (ω + 1) ≠ δ := fun h ↦ by
      have hmul : δ * ((ω - 1) / (ω + 1)) = 1 := by dsimp [δ]; field_simp [hω_sub, hω_add]
      rw [h, ← sq] at hmul; exact (sq_eq_one_iff.mp hmul).elim hδ_ne1 hδ_ne_neg1
    have hτ1 : fourthTripleIntersectionTauD q ω {1} {1, -1} {δ} = 1 := by
      rw [fourthTripleIntersectionTauD_def, Finset.card_filter, Finset.sum_product,
        Finset.sum_singleton, Finset.sum_pair (neg_one_ne_one_of_odd hq hK).symm, hx1_pow, hx2_pow]
      simp [hδ_inv_ne]
    rw [isAdmissibleTable1Params_def]
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨ω, {1}, {1, -1}, {δ}, hω,
      Finset.singleton_subset_iff.mpr (mem_fqUnitSet.mpr ⟨one_ne_zero, one_pow q⟩), hE_sub,
      Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hδU, by simp [hδ_ne1, hδ_ne_neg1]⟩),
      by simp, by omega, by simp, by simp [hE_card]; omega, by simp [hE_card],
      by rw [hτ1, hE_card]; simp, ?_⟩)))
    rw [fourthLengthN4_def, hτ1, hE_card]; simp only [Finset.card_singleton]; omega
  refine infinite_subfamily_package hq hK hadm ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by rw [lljMaxDist_def, betaParity_def]; norm_num) ?_ ?_ ?_
  all_goals clear hK hadm; omega

/-- Infinite subfamily from the fifth complement construction: for odd `q ≥ 9` (`|K| = q ^ 2`),
`S = 4`, `θ = 5`, and `n = q^2 - 4q + 5` gives `d_* = q - 3 > q / 2 + 1`, `d_{\mathrm{LLJ}} = 4`,
and gain `q - 7 > 0`. -/
theorem infinite_subfamily_row5 (hq : Odd q) (hK : Fintype.card K = q ^ 2) (hq9 : 9 ≤ q) :
    IsAdmissibleTable1Params K q 4 5 (q ^ 2 - 4 * q + 5) ∧
    (∀ d : ℕ, 2 ≤ d → d ≤ q - 3 →
      ExistsPureQuantumMDS K hK (q ^ 2 - 4 * q + 5) (q ^ 2 - 4 * q + 5 + 2 - 2 * d) d) ∧
    (q : ℝ) / 2 + 1 < ((q - 3 : ℕ) : ℝ) ∧
    lljMaxDist q 4 5 = 4 ∧
    ((∀ d : ℕ, IsLLJParams q (q ^ 2 - 4 * q + 5) d → (d : ℤ) ≤ 4 ∧ d < q - 3) ∧
      (∃ d : ℕ, (IsLLJFamily1Params q (q ^ 2 - 4 * q + 5) d ∨
        IsLLJFamily2Params q (q ^ 2 - 4 * q + 5) d) ∧ (d : ℤ) = 4)) ∧
    (((q - 3 : ℕ) : ℤ) - 4 = (q : ℤ) - 7 ∧ 0 < (q : ℤ) - 7) := by
  have hq2 : 9 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq9
  have hadm : IsAdmissibleTable1Params K q 4 5 (q ^ 2 - 4 * q + 5) := by
    obtain ⟨ω, hω⟩ := exists_isAntiFrobenius hq hK
    have h2 : (2 : K) ≠ 0 := two_ne_zero_of_odd hq hK
    have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    have hω0 : ω ≠ 0 := hω.ne_zero
    have hΔ_inv_nsq : (ω ^ 2)⁻¹ ∈ fqNonsquareUnits K q := by
      rw [mem_fqNonsquareUnits_iff_pow hq hK, inv_pow,
        (mem_fqNonsquareUnits_iff_pow hq hK).mp (hω.sq_mem_fqNonsquareUnits hq hK)]; norm_num
    have hΔ_inv_ne1 : (ω ^ 2)⁻¹ ≠ 1 := fun h ↦ neg_one_ne_one_of_odd hq hK <| by
      have hp := (mem_fqNonsquareUnits_iff_pow hq hK).mp hΔ_inv_nsq; rw [h, one_pow] at hp
      exact hp.symm
    obtain ⟨hν_unit, hdisc⟩ := sub_div_four_mem_fqUnitSet hq hK
      (fqNonsquareUnits_subset_fqUnitSet hΔ_inv_nsq) hΔ_inv_ne1
    let ν : K := (1 - (ω ^ 2)⁻¹) / 4
    obtain ⟨-, hE_sub, hE_card⟩ := pair_one_neg_one_props hq hK
    have hC_sub : ({1} : Finset K) ⊆ fqSet K q := Finset.singleton_subset_iff.mpr one_mem_fqSet
    have hN_sub : ({ν} : Finset K) ⊆ fqUnitSet K q := Finset.singleton_subset_iff.mpr hν_unit
    have hσ_plus : fifthIntersectionSigmaPlus K q {1} {ν} = 2 := by
      have hsum := fifthIntersectionSigmaPlus_eq_sum hq hK hC_sub hN_sub
      rw [Finset.sum_singleton, Finset.sum_singleton, hdisc,
        quadCharQ_of_mem_fqNonsquareUnits hΔ_inv_nsq] at hsum; omega
    have hquarter_sq : (2⁻¹ : K) ^ 2 ∈ fqSquareUnits K q :=
      mem_fqSquareUnits.mpr ⟨mem_fqUnitSet.mpr ⟨pow_ne_zero 2 (inv_ne_zero h2),
        mem_fqSet.mp (sq (2⁻¹ : K) ▸ mul_mem_fqSet (inv_mem_fqSet (two_mem_fqSet hK))
          (inv_mem_fqSet (two_mem_fqSet hK)))⟩, 2⁻¹,
        mem_fqUnitSet.mpr ⟨inv_ne_zero h2, mem_fqSet.mp (inv_mem_fqSet (two_mem_fqSet hK))⟩, rfl⟩
    have h1_ne_neg1 : (1 : K) ≠ -1 := (neg_one_ne_one_of_odd hq hK).symm
    have hσ_minus : fifthIntersectionSigmaMinus K q ω {1, -1} {ν} = 4 := by
      have hsum := fifthIntersectionSigmaMinus_eq_sum hq hK hω hE_sub hN_sub
      rw [Finset.sum_pair h1_ne_neg1, Finset.sum_singleton, Finset.sum_singleton,
        show ν + (1 : K) ^ 2 / (4 * ω ^ 2) = (2⁻¹ : K) ^ 2 by
          dsimp [ν]; field_simp [h2, h4, hω0]; ring,
        show ν + (-1 : K) ^ 2 / (4 * ω ^ 2) = (2⁻¹ : K) ^ 2 by
          dsimp [ν]; field_simp [h2, h4, hω0]; ring,
        quadCharQ_of_mem_fqSquareUnits hquarter_sq] at hsum; omega
    have hτ_N : fifthTripleIntersectionTauN ω {1} {1, -1} {ν} = 2 := by
      rw [fifthTripleIntersectionTauN_def, Finset.card_filter, Finset.sum_product,
        Finset.sum_singleton, Finset.sum_pair h1_ne_neg1,
        show ((1 : K) ^ 2 - (1 : K) ^ 2 / ω ^ 2) / 4 = ν by dsimp [ν]; field_simp [h4, hω0],
        show ((1 : K) ^ 2 - (-1 : K) ^ 2 / ω ^ 2) / 4 = ν by dsimp [ν]; field_simp [h4, hω0]]
      simp
    rw [isAdmissibleTable1Params_def]
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨ω, {1}, {1, -1}, {ν}, hω, hC_sub, hE_sub, hN_sub,
      by simp, by omega, by simp, by simp [hE_card]; omega, by simp [hE_card],
      by rw [hσ_plus, hσ_minus, hτ_N, hE_card]; simp, ?_⟩)))
    rw [fifthLengthN5_def, hσ_plus, hσ_minus, hτ_N, hE_card]; simp only [Finset.card_singleton]
    omega
  refine infinite_subfamily_package hq hK hadm ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by rw [lljMaxDist_def, betaParity_def]; norm_num) ?_ ?_ ?_
  all_goals clear hK hadm; omega

end InfiniteSubfamilies

/-- Unconditional `GaloisField 11 2` (`q = 11`) benchmark for the second complement construction
at `(R, b) = (2, 3)` (`n = 72`): `d_* = 7 > 11 / 2 + 1` strictly beats `d_{\mathrm{LLJ}} = 4` by
`3`. -/
theorem galoisField_11_sq_row2_llj_benchmark :
    ∃ (hp : Fact (Nat.Prime 11)) (instF : Fintype (@GaloisField 11 hp 2))
      (instD : DecidableEq (@GaloisField 11 hp 2)),
      let hK : @Fintype.card (@GaloisField 11 hp 2) instF = 11 ^ 2 :=
        (@Nat.card_eq_fintype_card (@GaloisField 11 hp 2) instF).symm.trans
          (@GaloisField.card 11 hp 2 (by decide))
      (∀ d : ℕ, 2 ≤ d → d ≤ 7 →
        @ExistsPureQuantumMDS (@GaloisField 11 hp 2) _ instF instD 11 hK 72
          (72 + 2 - 2 * d) d) ∧
      (∀ d : ℕ, IsLLJParams 11 72 d → d ≤ 4) ∧
      (∃ d : ℕ, (IsLLJFamily1Params 11 72 d ∨ IsLLJFamily2Params 11 72 d) ∧ d = 4) := by
  classical
  have hp : Fact (Nat.Prime 11) := ⟨by decide⟩
  let instF : Fintype (GaloisField 11 2) := Fintype.ofFinite (GaloisField 11 2)
  have hK : Fintype.card (GaloisField 11 2) = 11 ^ 2 :=
    (Nat.card_eq_fintype_card (α := GaloisField 11 2)).symm.trans
      (GaloisField.card 11 2 (by decide))
  obtain ⟨-, hex, -, -, ⟨hub, d, hd, hdeq⟩, -⟩ :=
    infinite_subfamily_row2 (K := GaloisField 11 2) (q := 11) ⟨5, rfl⟩ hK (by decide)
  exact ⟨hp, instF, inferInstance, hex, fun d' hd' ↦ by have := (hub d' hd').1; omega,
    ⟨d, hd, by omega⟩⟩

end Papers.arxiv_2609_09943
