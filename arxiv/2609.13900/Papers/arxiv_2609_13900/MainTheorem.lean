module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan-Hui Yang and Lilu Zhao,
   "On additive complements in natural numbers", arXiv:2609.13900 (v1, 2026-09-12),
   https://arxiv.org/abs/2609.13900. Original paper copyright (c) 2026 Quan-Hui Yang and
   Lilu Zhao, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2609_13900.AsymptoticFormula
public import Papers.arxiv_2609_13900.DyadicGaps

import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Main Theorem: Counting-Excess Divergence Below Ratio `4 / 3`

This module completes Section 4 and proves the main result of Quan-Hui Yang and Lilu Zhao,
*On additive complements in natural numbers* (`arXiv:2609.13900v1`), together with sharpness and
non-vacuity benchmarks:

1. **Bounded-ratio `< 4 / 3` divergence (`Set.tendsto_realCount_mul_sub_atTop_of_eventually_le`)**:
   for infinite additive complements `A, B ⊆ ℕ`, if `A(n) B(n) ≤ κ n` holds eventually for some
   `κ < 4 / 3`, then `A(x) B(x) - x → +∞` as `x → +∞`. Combining the Sárközy–Szemerédi eventual
   uniqueness reduction, the dyadic empty-half-interval alternative, the doubling-gap witness
   sequence `a_j`, the representation-sum identity across `(a_j, 2 a_j]`, and the convolution
   first-moment estimate yields `2 ≤ (3 / 2) max(κ, 1)`, contradicting `κ < 4 / 3`.
2. **Main theorem formulations (`Set.tendsto_realCount_mul_sub_atTop_of_limsup_lt_four_thirds`,
   `Set.tendsto_natCount_mul_sub_atTop_of_limsup_lt_four_thirds`,
   `Set.tendsto_realCount_mul_sub_atTop_of_limsup_lt_four_thirds_real`)**: the `EReal`-valued
   real-variable `limsup` formulation, the equivalent discrete `ℕ`-variable `EReal` `limsup`
   formulation, and the boundedness-guarded `ℝ`-valued `Filter.limsup` formulation.
3. **Sharpness and non-vacuity benchmarks (`Set.singleton_zero_univ_limsup_eq_one_and_not_tendsto`,
   `Set.evenBaseFourPart`, `Set.oddBaseFourPart`, `Set.evenBaseFourSet`, `Set.oddBaseFourSet`,
   `Set.evenBaseFourSet_asymptotic_witness`)**: finite-factor counterexample `({0}, Set.univ)`
   demonstrating that infiniteness of both complements is essential even when `limsup = 1 < 4 / 3`,
   and the base-`4` digit-splitting infinite additive complements witnessing joint satisfiability
   and exact tightness of the first-moment asymptotic bound at `x = 5`.

## Main declarations

- `Set.tendsto_realCount_mul_sub_atTop_of_eventually_le`: counting-excess divergence
  `A(x) B(x) - x → +∞` for infinite additive complements satisfying `A(n) B(n) ≤ κ n` eventually
  with `κ < 4 / 3`.
- `Set.tendsto_realCount_mul_sub_atTop_of_limsup_lt_four_thirds`: primary `EReal` real-variable
  `limsup < 4 / 3` main theorem.
- `Set.tendsto_natCount_mul_sub_atTop_of_limsup_lt_four_thirds`: discrete `ℕ`-variable `EReal`
  `limsup < 4 / 3` main theorem.
- `Set.tendsto_realCount_mul_sub_atTop_of_limsup_lt_four_thirds_real`: `ℝ`-valued `Filter.limsup`
  main theorem guarded by `Filter.IsBoundedUnder`.
- `Set.singleton_zero_univ_limsup_eq_one_and_not_tendsto`: sharpness witness showing that
  `({0}, Set.univ)` has `limsup = 1 < 4 / 3` yet bounded counting excess.
- `Set.evenBaseFourPart`, `Set.evenBaseFourPart_def`, `Set.evenBaseFourPart_zero`,
  `Set.oddBaseFourPart`, `Set.oddBaseFourPart_def`, `Set.oddBaseFourPart_zero`,
  `Set.evenBaseFourSet`, `Set.evenBaseFourSet_def`, `Set.mem_evenBaseFourSet_iff`,
  `Set.oddBaseFourSet`, `Set.oddBaseFourSet_def`, `Set.mem_oddBaseFourSet_iff`,
  `Set.evenBaseFourSet_asymptotic_witness`: base-`4` digit-splitting infinite exact additive
  complements and tightness benchmark for the Section 3 first-moment estimate.

## Source correspondence

Corresponds to Section 1 (lines 123–132) and Section 4 (lines 303–363) of
`YangZhao20260912.tex`:

- Section 1, `\label{thm:main}`, `\label{condition}`, and `\label{toinfty}` (lines 123–132):
  `Set.tendsto_realCount_mul_sub_atTop_of_limsup_lt_four_thirds`,
  `Set.tendsto_natCount_mul_sub_atTop_of_limsup_lt_four_thirds`,
  `Set.tendsto_realCount_mul_sub_atTop_of_limsup_lt_four_thirds_real`
- Section 4, `\label{boundbykappa}` through conclusion `2 ≤ (3 / 2) κ` (lines 303–362; note minor
  clerical slip `M_0` for `m_0` in intermediate proof prose on line 318):
  `Set.tendsto_realCount_mul_sub_atTop_of_eventually_le`
- Section 1 & Section 3 sharpness and non-vacuity benchmarks (`\label{thm:main}`,
  `\label{lemmaasymp}`): `Set.singleton_zero_univ_limsup_eq_one_and_not_tendsto`,
  `Set.evenBaseFourSet_asymptotic_witness`

-/

@[expose] public section

namespace Papers.arxiv_2609_13900

open Set

/-! ### 1. Counting-excess divergence under an eventual `< 4 / 3` product bound -/

section BoundedRatio

private lemma two_add_div_le_of_doubling_gap {A B : Set ℕ} {κ' : ℝ} (hκ'0 : 0 ≤ κ')
    {Nb n₀ y : ℕ} (hNb : ∀ n ≥ Nb, (A.natCount n * B.natCount n : ℝ) ≤ κ' * n)
    (huniq : ∀ n ≥ n₀, A.sumRepCount B n = 1)
    (hyA : y ∈ A) (hyn₀ : n₀ < y) (hyNb : Nb ≤ y) (hdisj : A ∩ Set.Ioc y (2 * y) = ∅) :
    2 + ((1 + A.repDefectSum B n₀ : ℤ) : ℝ) / (y : ℝ) ≤
      (3 / 2) * κ' +
        (κ' * (signedDiffExcessSum A B : ℝ) / 2) * ((A.natCount y : ℝ) / (y : ℝ)) +
        (κ' * ((n₀ + signedDiffExcessSum A B + A.repDefectError B n₀ : ℕ) : ℝ) / 2) / (y : ℝ) := by
  classical
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le n₀) hyn₀
  have hAy_pos : (0 : ℝ) < (A.natCount y : ℝ) :=
    Nat.cast_pos.mpr (natCount_pos_of_mem_le hyA le_rfl)
  let FA : Finset ℕ := (Finset.Iic y).filter (· ∈ A)
  have hFA_coe : (FA : Set ℕ) = A ∩ Set.Iic y := by ext u; simp [FA, and_comm]
  have hFA_card : (FA.card : ℝ) = (A.natCount y : ℝ) := by
    exact_mod_cast (natCount_eq_card_filter A y).symm
  have hsum_eq :
      2 * (y : ℝ) + ((1 + A.repDefectSum B n₀ : ℤ) : ℝ) =
        ∑ u ∈ FA, (B.natCount (2 * y - u) : ℝ) := by
    have h1 := sum_sumRepCount_eq_add_const huniq (x := 2 * y) (by omega)
    have h2 := sum_sumRepCount_two_mul_eq_finsum_natCount (B := B) hdisj
    rw [← hFA_coe, finsum_mem_coe_finset] at h2
    have h1_r : (∑ n ∈ Finset.range (2 * y + 1), (A.sumRepCount B n : ℝ)) =
        2 * (y : ℝ) + ((1 + A.repDefectSum B n₀ : ℤ) : ℝ) := by
      have hcast := congrArg (Int.cast (R := ℝ)) h1
      push_cast at hcast ⊢
      linarith
    have h2_r : (∑ n ∈ Finset.range (2 * y + 1), (A.sumRepCount B n : ℝ)) =
        ∑ u ∈ FA, (B.natCount (2 * y - u) : ℝ) := by
      exact_mod_cast h2
    linarith
  have hpt : ∀ u ∈ FA,
      (A.natCount y : ℝ) * (B.natCount (2 * y - u) : ℝ) ≤ κ' * (2 * (y : ℝ) - (u : ℝ)) := by
    intro u hu
    have huy : u ≤ y := Finset.mem_Iic.mp (Finset.mem_filter.mp hu).1
    have hdisj_u : Disjoint A (Set.Ioc y (2 * y - u)) :=
      (Set.disjoint_iff_inter_eq_empty.mpr hdisj).mono_right
        (Set.Ioc_subset_Ioc_right (by omega))
    have hA_eq : A.natCount (2 * y - u) = A.natCount y :=
      natCount_eq_of_disjoint_Ioc (by omega) hdisj_u
    have hB_le := hNb (2 * y - u) (by omega)
    rw [hA_eq] at hB_le
    have hsub_cast : ((2 * y - u : ℕ) : ℝ) = 2 * (y : ℝ) - (u : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    rwa [hsub_cast] at hB_le
  have hmul_sum :
      (A.natCount y : ℝ) * (2 * (y : ℝ) + ((1 + A.repDefectSum B n₀ : ℤ) : ℝ)) ≤
        κ' * (2 * (A.natCount y : ℝ) * (y : ℝ) - ∑ᶠ u ∈ A ∩ Set.Iic y, (u : ℝ)) := by
    have hfinsum_u : (∑ᶠ u ∈ A ∩ Set.Iic y, (u : ℝ)) = ∑ u ∈ FA, (u : ℝ) := by
      rw [← hFA_coe, finsum_mem_coe_finset]
    rw [hsum_eq, Finset.mul_sum, hfinsum_u]
    calc (∑ u ∈ FA, (A.natCount y : ℝ) * (B.natCount (2 * y - u) : ℝ))
        ≤ ∑ u ∈ FA, κ' * (2 * (y : ℝ) - (u : ℝ)) := Finset.sum_le_sum hpt
      _ = κ' * ((∑ _u ∈ FA, 2 * (y : ℝ)) - ∑ u ∈ FA, (u : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      _ = κ' * (2 * (A.natCount y : ℝ) * (y : ℝ) - ∑ u ∈ FA, (u : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hFA_card]; ring
  have hdiv_Ay :
      2 * (y : ℝ) + ((1 + A.repDefectSum B n₀ : ℤ) : ℝ) ≤
        κ' * (2 * (y : ℝ) - (1 / (A.natCount y : ℝ)) * (∑ᶠ u ∈ A ∩ Set.Iic y, (u : ℝ))) := by
    have hdiv := div_le_div_of_nonneg_right hmul_sum hAy_pos.le
    have hL : (A.natCount y : ℝ) * (2 * (y : ℝ) + ((1 + A.repDefectSum B n₀ : ℤ) : ℝ)) /
        (A.natCount y : ℝ) = 2 * (y : ℝ) + ((1 + A.repDefectSum B n₀ : ℤ) : ℝ) :=
      mul_div_cancel_left₀ _ hAy_pos.ne'
    have hR : κ' * (2 * (A.natCount y : ℝ) * (y : ℝ) - ∑ᶠ u ∈ A ∩ Set.Iic y, (u : ℝ)) /
        (A.natCount y : ℝ) =
        κ' * (2 * (y : ℝ) - (1 / (A.natCount y : ℝ)) * (∑ᶠ u ∈ A ∩ Set.Iic y, (u : ℝ))) := by
      have hne : (A.natCount y : ℝ) ≠ 0 := hAy_pos.ne'
      field_simp
    rwa [hL, hR] at hdiv
  have hasymp := abs_finsum_div_natCount_sub_half_le huniq hyA hyn₀ hdisj
  have hmom_low :
      (y : ℝ) / 2 -
          ((A.natCount y * signedDiffExcessSum A B + n₀ + signedDiffExcessSum A B +
              A.repDefectError B n₀ : ℕ) : ℝ) / 2 ≤
        (1 / (A.natCount y : ℝ)) * (∑ᶠ u ∈ A ∩ Set.Iic y, (u : ℝ)) := by
    linarith [(abs_le.mp hasymp).1]
  have hstep :
      2 * (y : ℝ) + ((1 + A.repDefectSum B n₀ : ℤ) : ℝ) ≤
        κ' * ((3 / 2) * (y : ℝ) +
          ((A.natCount y * signedDiffExcessSum A B + n₀ + signedDiffExcessSum A B +
              A.repDefectError B n₀ : ℕ) : ℝ) / 2) := by
    have hmul_κ :
        κ' * (2 * (y : ℝ) - (1 / (A.natCount y : ℝ)) * (∑ᶠ u ∈ A ∩ Set.Iic y, (u : ℝ))) ≤
          κ' * ((3 / 2) * (y : ℝ) +
            ((A.natCount y * signedDiffExcessSum A B + n₀ + signedDiffExcessSum A B +
                A.repDefectError B n₀ : ℕ) : ℝ) / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hκ'0
      linarith
    exact hdiv_Ay.trans hmul_κ
  have hdiv_y := div_le_div_of_nonneg_right hstep hy_pos.le
  have hL_y : (2 * (y : ℝ) + ((1 + A.repDefectSum B n₀ : ℤ) : ℝ)) / (y : ℝ) =
      2 + ((1 + A.repDefectSum B n₀ : ℤ) : ℝ) / (y : ℝ) := by
    field_simp [hy_pos.ne']
  have hR_y :
      κ' * ((3 / 2) * (y : ℝ) +
          ((A.natCount y * signedDiffExcessSum A B + n₀ + signedDiffExcessSum A B +
              A.repDefectError B n₀ : ℕ) : ℝ) / 2) / (y : ℝ) =
        (3 / 2) * κ' +
          (κ' * (signedDiffExcessSum A B : ℝ) / 2) * ((A.natCount y : ℝ) / (y : ℝ)) +
          (κ' * ((n₀ + signedDiffExcessSum A B + A.repDefectError B n₀ : ℕ) : ℝ) / 2) /
            (y : ℝ) := by
    push_cast
    field_simp [hy_pos.ne']
    ring
  rwa [hL_y, hR_y] at hdiv_y

private lemma false_of_frequently_inter_Ioc_div_two_eq_empty {A B : Set ℕ}
    (hA : A.Infinite) (hB : B.Infinite) {κ' : ℝ} (hκ'0 : 0 ≤ κ') (hκ' : κ' < 4 / 3)
    (hbound : ∀ᶠ n : ℕ in Filter.atTop, (A.natCount n * B.natCount n : ℝ) ≤ κ' * n)
    {n₀ : ℕ} (huniq : ∀ n ≥ n₀, A.sumRepCount B n = 1)
    {x : ℕ → ℕ} (hx : StrictMono x)
    (hfreq : ∃ᶠ j in Filter.atTop, A ∩ Set.Ioc (x j / 2) (x j) = ∅) : False := by
  obtain ⟨a, ha_top, ha⟩ :=
    exists_doubling_gap_seq_of_frequently_inter_Ioc_div_two_eq_empty hA hx hfreq
  obtain ⟨Nb, hNb⟩ := Filter.eventually_atTop.mp hbound
  have ha_real_top : Filter.Tendsto (fun j ↦ (a j : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp ha_top
  have hAo : Filter.Tendsto (fun j ↦ (A.natCount (a j) : ℝ) / (a j : ℝ))
      Filter.atTop (nhds 0) :=
    (tendsto_natCount_div_atTop_zero_of_eventually_mul_le hB hbound).comp ha_top
  let m₀ : ℝ := ((1 + A.repDefectSum B n₀ : ℤ) : ℝ)
  let c₁ : ℝ := κ' * (signedDiffExcessSum A B : ℝ) / 2
  let c₂ : ℝ := κ' * ((n₀ + signedDiffExcessSum A B + A.repDefectError B n₀ : ℕ) : ℝ) / 2
  have hlhs : Filter.Tendsto (fun j ↦ 2 + m₀ / (a j : ℝ)) Filter.atTop (nhds 2) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ha_real_top)
  have hrhs : Filter.Tendsto
      (fun j ↦ (3 / 2) * κ' + c₁ * ((A.natCount (a j) : ℝ) / (a j : ℝ)) + c₂ / (a j : ℝ))
      Filter.atTop (nhds ((3 / 2) * κ')) := by
    have ht1 : Filter.Tendsto (fun j ↦ c₁ * ((A.natCount (a j) : ℝ) / (a j : ℝ)))
        Filter.atTop (nhds (c₁ * 0)) := tendsto_const_nhds.mul hAo
    have ht2 : Filter.Tendsto (fun j ↦ c₂ / (a j : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ha_real_top
    simpa using (tendsto_const_nhds.add ht1).add ht2
  have hev : ∀ᶠ j in Filter.atTop,
      2 + m₀ / (a j : ℝ) ≤
        (3 / 2) * κ' + c₁ * ((A.natCount (a j) : ℝ) / (a j : ℝ)) + c₂ / (a j : ℝ) := by
    filter_upwards [ha_top.eventually_gt_atTop n₀, ha_top.eventually_ge_atTop Nb] with j hjn₀ hjNb
    exact two_add_div_le_of_doubling_gap hκ'0 hNb huniq (ha j).1 hjn₀ hjNb (ha j).2
  have h2_le : (2 : ℝ) ≤ (3 / 2) * κ' := le_of_tendsto_of_tendsto hlhs hrhs hev
  linarith

/-- If `A, B ⊆ ℕ` are infinite additive complements satisfying
`(A.natCount n * B.natCount n : ℝ) ≤ κ * n` eventually for some `κ < 4 / 3`, then the real counting
excess `(A.realCount x * B.realCount x : ℝ) - x` tends to `+∞` as `x → +∞`. -/
theorem tendsto_realCount_mul_sub_atTop_of_eventually_le {A B : Set ℕ}
    (hA : A.Infinite) (hB : B.Infinite) (hAB : A.IsAdditiveComplement B)
    {κ : ℝ} (hκ : κ < 4 / 3)
    (hbound : ∀ᶠ n : ℕ in Filter.atTop, (A.natCount n * B.natCount n : ℝ) ≤ κ * n) :
    Filter.Tendsto (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) - x)
      Filter.atTop Filter.atTop := by
  by_contra hnot
  let κ' : ℝ := max κ 1
  have hκ'0 : 0 ≤ κ' := zero_le_one.trans (le_max_right κ 1)
  have hκ'_lt : κ' < 4 / 3 := max_lt hκ (by norm_num)
  have hbound' : ∀ᶠ n : ℕ in Filter.atTop, (A.natCount n * B.natCount n : ℝ) ≤ κ' * n := by
    filter_upwards [hbound] with n hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left κ 1) (Nat.cast_nonneg n))
  obtain ⟨n₀, _, huniq, x, M, hx, hexcess, htail⟩ :=
    exists_eventually_sumRepCount_eq_one_and_tight_seq hAB hnot
  rcases frequently_inter_Ioc_div_two_eq_empty hA hB (by linarith : κ' < 2) hbound' hx hexcess
      htail with hfreqA | hfreqB
  · exact false_of_frequently_inter_Ioc_div_two_eq_empty hA hB hκ'0 hκ'_lt hbound' huniq hx hfreqA
  · have hbound'_symm : ∀ᶠ n : ℕ in Filter.atTop, (B.natCount n * A.natCount n : ℝ) ≤ κ' * n := by
      filter_upwards [hbound'] with n hn using by linarith
    have huniq_symm : ∀ n ≥ n₀, B.sumRepCount A n = 1 :=
      fun n hn ↦ (sumRepCount_comm B A n).trans (huniq n hn)
    exact false_of_frequently_inter_Ioc_div_two_eq_empty hB hA hκ'0 hκ'_lt hbound'_symm
      huniq_symm hx hfreqB

end BoundedRatio

/-! ### 2. Main theorem formulations (`< 4 / 3`) -/

section MainTheorems

/-- For infinite additive complements `A, B ⊆ ℕ`, if the `EReal`-valued upper limit of
`(A.realCount x * B.realCount x : ℝ) / x` as `x → +∞` is strictly less than `4 / 3`, then
`(A.realCount x * B.realCount x : ℝ) - x` diverges to `+∞` as `x → +∞`. -/
theorem tendsto_realCount_mul_sub_atTop_of_limsup_lt_four_thirds {A B : Set ℕ}
    (hA : A.Infinite) (hB : B.Infinite) (hAB : A.IsAdditiveComplement B)
    (hlim : Filter.limsup
      (fun x : ℝ ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal))
      Filter.atTop < ((4 / 3 : ℝ) : EReal)) :
    Filter.Tendsto (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) - x)
      Filter.atTop Filter.atTop := by
  rw [limsup_realCount_mul_div_eq_limsup_natCount] at hlim
  let fN : ℕ → EReal := fun n ↦ (((A.natCount n * B.natCount n : ℝ) / n : ℝ) : EReal)
  change Filter.limsup fN Filter.atTop < ((4 / 3 : ℝ) : EReal) at hlim
  have hex_κ : ∃ κ : ℝ, κ < 4 / 3 ∧ Filter.limsup fN Filter.atTop < ((κ : ℝ) : EReal) := by
    generalize hL : Filter.limsup fN Filter.atTop = L at hlim ⊢
    induction L using EReal.rec with
    | bot => exact ⟨1, by norm_num, EReal.bot_lt_coe 1⟩
    | coe r =>
      have hr : r < 4 / 3 := EReal.coe_lt_coe_iff.mp hlim
      refine ⟨(r + 4 / 3) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact (not_top_lt hlim).elim
  obtain ⟨κ, hκ, hlim_κ⟩ := hex_κ
  rw [Filter.limsup_eq, sInf_lt_iff] at hlim_κ
  obtain ⟨a, ha_ev, ha_lt⟩ := hlim_κ
  have hbound : ∀ᶠ n : ℕ in Filter.atTop, (A.natCount n * B.natCount n : ℝ) ≤ κ * n := by
    filter_upwards [Filter.eventually_ge_atTop 1, ha_ev] with n hn hna
    have hle_coe : fN n ≤ ((κ : ℝ) : EReal) := hna.trans ha_lt.le
    have hdiv : (A.natCount n * B.natCount n : ℝ) / (n : ℝ) ≤ κ :=
      EReal.coe_le_coe_iff.mp hle_coe
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact (div_le_iff₀ hn_pos).mp hdiv
  exact tendsto_realCount_mul_sub_atTop_of_eventually_le hA hB hAB hκ hbound

/-- Discrete `ℕ`-variable formulation: for infinite additive complements `A, B ⊆ ℕ`, if the
`EReal`-valued upper limit of `(A.natCount n * B.natCount n : ℝ) / n` as `n → +∞` is strictly less
than `4 / 3`, then the integer counting excess `(A.natCount n * B.natCount n : ℤ) - n` diverges to
`+∞` as `n → +∞`. -/
theorem tendsto_natCount_mul_sub_atTop_of_limsup_lt_four_thirds {A B : Set ℕ}
    (hA : A.Infinite) (hB : B.Infinite) (hAB : A.IsAdditiveComplement B)
    (hlim : Filter.limsup
      (fun n : ℕ ↦ (((A.natCount n * B.natCount n : ℝ) / n : ℝ) : EReal))
      Filter.atTop < ((4 / 3 : ℝ) : EReal)) :
    Filter.Tendsto (fun n : ℕ ↦ (A.natCount n * B.natCount n : ℤ) - n)
      Filter.atTop Filter.atTop := by
  rw [← tendsto_realCount_mul_sub_atTop_iff_natCount]
  refine tendsto_realCount_mul_sub_atTop_of_limsup_lt_four_thirds hA hB hAB ?_
  rwa [limsup_realCount_mul_div_eq_limsup_natCount]

/-- Real-valued `Filter.limsup` formulation: for infinite additive complements `A, B ⊆ ℕ`, if
`(A.realCount x * B.realCount x : ℝ) / x` is eventually bounded above along `Filter.atTop` and its
real `Filter.limsup` is strictly less than `4 / 3`, then `(A.realCount x * B.realCount x : ℝ) - x`
diverges to `+∞` as `x → +∞`. -/
theorem tendsto_realCount_mul_sub_atTop_of_limsup_lt_four_thirds_real {A B : Set ℕ}
    (hA : A.Infinite) (hB : B.Infinite) (hAB : A.IsAdditiveComplement B)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) / x))
    (hlim : Filter.limsup
      (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) / x) Filter.atTop < 4 / 3) :
    Filter.Tendsto (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) - x)
      Filter.atTop Filter.atTop := by
  let g : ℝ → ℝ := fun x ↦ (A.realCount x * B.realCount x : ℝ) / x
  let S : Set ℝ := {a : ℝ | ∀ᶠ x in Filter.atTop, g x ≤ a}
  obtain ⟨B₀, hB₀⟩ := hbdd
  have hS_ne : S.Nonempty := ⟨B₀, hB₀⟩
  have hS_bdd : BddBelow S := by
    refine ⟨0, fun a ha ↦ ?_⟩
    obtain ⟨x, hx1, hxa⟩ := ((Filter.eventually_ge_atTop (1 : ℝ)).and ha).exists
    have hg_nonneg : 0 ≤ g x := by
      dsimp only [g]
      have hx0 : (0 : ℝ) ≤ x := zero_le_one.trans hx1
      positivity
    exact hg_nonneg.trans hxa
  change Filter.limsup g Filter.atTop < 4 / 3 at hlim
  rw [Filter.limsup_eq] at hlim
  let κ : ℝ := (sInf S + 4 / 3) / 2
  have hκ : κ < 4 / 3 := by dsimp only [κ]; linarith
  have hsInf_lt : sInf S < κ := by dsimp only [κ]; linarith
  obtain ⟨a, haS, haκ⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hsInf_lt
  have hnat_ev : ∀ᶠ n : ℕ in Filter.atTop, g (n : ℝ) ≤ a :=
    tendsto_natCast_atTop_atTop.eventually haS
  have hbound : ∀ᶠ n : ℕ in Filter.atTop, (A.natCount n * B.natCount n : ℝ) ≤ κ * n := by
    filter_upwards [Filter.eventually_ge_atTop 1, hnat_ev] with n hn hna
    have hgn : (A.natCount n * B.natCount n : ℝ) / (n : ℝ) ≤ κ := by
      have : g (n : ℝ) ≤ κ := hna.trans haκ.le
      simpa [g, realCount_natCast] using this
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact (div_le_iff₀ hn_pos).mp hgn
  exact tendsto_realCount_mul_sub_atTop_of_eventually_le hA hB hAB hκ hbound

end MainTheorems

/-! ### 3. Sharpness and non-vacuity benchmarks -/

section Benchmarks

/-- Sharpness witness for the infiniteness hypotheses: `{0}` and `Set.univ` form an additive
complement pair with `EReal` upper limit `limsup (({0}.realCount x * univ.realCount x) / x) = 1 <
4 / 3`, yet their counting excess `({0}.realCount x * univ.realCount x : ℝ) - x` fails to diverge to
`+∞`. -/
theorem singleton_zero_univ_limsup_eq_one_and_not_tendsto :
    ({0} : Set ℕ).IsAdditiveComplement Set.univ ∧
      Filter.limsup
        (fun x : ℝ ↦
          ((((({0} : Set ℕ).realCount x * (Set.univ : Set ℕ).realCount x : ℝ) / x : ℝ) : EReal)))
        Filter.atTop = (1 : EReal) ∧
      ¬ Filter.Tendsto
        (fun x : ℝ ↦ (({0} : Set ℕ).realCount x * (Set.univ : Set ℕ).realCount x : ℝ) - x)
        Filter.atTop Filter.atTop := by
  refine ⟨isAdditiveComplement_singleton_zero_univ, ?_, not_tendsto_excess_singleton_zero_univ⟩
  rw [limsup_realCount_mul_div_eq_limsup_natCount]
  let fN : ℕ → EReal :=
    fun n ↦ (((({0} : Set ℕ).natCount n * (Set.univ : Set ℕ).natCount n : ℝ) / n : ℝ) : EReal)
  have hc0 : ∀ n : ℕ, ({0} : Set ℕ).natCount n = 1 := fun n ↦ by
    rw [natCount_def, show ({0} : Set ℕ) ∩ Set.Iic n = {0} by ext k; simp]
    simp
  have hfN_eq : ∀ n ≥ 1, fN n = ((((n : ℝ) + 1) / (n : ℝ) : ℝ) : EReal) := fun n _ ↦ by
    simp [fN, hc0 n, natCount_univ]
  change Filter.limsup fN Filter.atTop = (1 : EReal)
  rw [Filter.limsup_eq]
  refine le_antisymm ?_ ?_
  · by_contra hnot
    have hgt : (1 : EReal) < sInf {a : EReal | ∀ᶠ n in Filter.atTop, fN n ≤ a} :=
      lt_of_not_ge hnot
    generalize hs : sInf {a : EReal | ∀ᶠ n in Filter.atTop, fN n ≤ a} = L at hgt
    induction L using EReal.rec with
    | bot => exact not_lt_bot hgt
    | coe r =>
      have hr1 : (1 : ℝ) < r := by exact_mod_cast hgt
      let ε : ℝ := (r - 1) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hmem : ((1 + ε : ℝ) : EReal) ∈ {a : EReal | ∀ᶠ n in Filter.atTop, fN n ≤ a} := by
        rw [Set.mem_ofPred_eq]
        filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
        have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
        have hnN : N ≤ n := (le_max_left N 1).trans hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have h1_lt : 1 / ε < (n : ℝ) := hN.trans_le (by exact_mod_cast hnN)
        have hmul : 1 < ε * (n : ℝ) := (div_lt_iff₀' hε).mp h1_lt
        rw [hfN_eq n hn1, EReal.coe_le_coe_iff, div_le_iff₀ hn_pos]
        linarith
      have hle : ((r : ℝ) : EReal) ≤ ((1 + ε : ℝ) : EReal) := hs ▸ sInf_le hmem
      have hle_r : r ≤ 1 + ε := EReal.coe_le_coe_iff.mp hle
      dsimp only [ε] at hle_r
      linarith
    | top =>
      have hmem2 : ((2 : ℝ) : EReal) ∈ {a : EReal | ∀ᶠ n in Filter.atTop, fN n ≤ a} := by
        rw [Set.mem_ofPred_eq]
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [hfN_eq n hn, EReal.coe_le_coe_iff, div_le_iff₀ hn_pos]
        linarith
      have hle2 : (⊤ : EReal) ≤ ((2 : ℝ) : EReal) := hs ▸ sInf_le hmem2
      exact not_top_lt (lt_of_le_of_lt hle2 (EReal.coe_lt_top 2))
  · refine le_sInf fun a ha ↦ ?_
    obtain ⟨n, hn1, hna⟩ := ((Filter.eventually_ge_atTop 1).and ha).exists
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have h1_le : (1 : ℝ) ≤ ((n : ℝ) + 1) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]; linarith
    have h1_ereal : (1 : EReal) ≤ fN n := by
      rw [hfN_eq n hn1]
      exact_mod_cast h1_le
    exact h1_ereal.trans hna

/-- Component of `n : ℕ` retaining the low bit (`∈ {0, 1}`) of each base-`4` digit of `n`. -/
def evenBaseFourPart (n : ℕ) : ℕ :=
  if n = 0 then 0 else (n % 2) + 4 * evenBaseFourPart (n / 4)

/-- Definitional unfolding of `Set.evenBaseFourPart`. -/
theorem evenBaseFourPart_def (n : ℕ) :
    evenBaseFourPart n = if n = 0 then 0 else (n % 2) + 4 * evenBaseFourPart (n / 4) := by
  rw [evenBaseFourPart]

/-- Evaluation of `Set.evenBaseFourPart` at `0`. -/
@[simp, grind =]
theorem evenBaseFourPart_zero : evenBaseFourPart 0 = 0 := by
  simp [evenBaseFourPart_def]

/-- Component of `n : ℕ` retaining the high bit (`∈ {0, 2}`) of each base-`4` digit of `n`. -/
def oddBaseFourPart (n : ℕ) : ℕ :=
  if n = 0 then 0 else 2 * ((n / 2) % 2) + 4 * oddBaseFourPart (n / 4)

/-- Definitional unfolding of `Set.oddBaseFourPart`. -/
theorem oddBaseFourPart_def (n : ℕ) :
    oddBaseFourPart n = if n = 0 then 0 else 2 * ((n / 2) % 2) + 4 * oddBaseFourPart (n / 4) := by
  rw [oddBaseFourPart]

/-- Evaluation of `Set.oddBaseFourPart` at `0`. -/
@[simp, grind =]
theorem oddBaseFourPart_zero : oddBaseFourPart 0 = 0 := by
  simp [oddBaseFourPart_def]

/-- Subset of natural numbers whose base-`4` digits all lie in `{0, 1}` (Moser–de Bruijn
sequence). -/
def evenBaseFourSet : Set ℕ :=
  {a : ℕ | oddBaseFourPart a = 0}

/-- Definitional unfolding of `Set.evenBaseFourSet`. -/
theorem evenBaseFourSet_def : evenBaseFourSet = {a : ℕ | oddBaseFourPart a = 0} := rfl

/-- Membership characterization for `Set.evenBaseFourSet`. -/
@[simp, grind =]
theorem mem_evenBaseFourSet_iff {a : ℕ} : a ∈ evenBaseFourSet ↔ oddBaseFourPart a = 0 := Iff.rfl

/-- Subset of natural numbers whose base-`4` digits all lie in `{0, 2}` (twice the Moser–de Bruijn
sequence). -/
def oddBaseFourSet : Set ℕ :=
  {b : ℕ | evenBaseFourPart b = 0}

/-- Definitional unfolding of `Set.oddBaseFourSet`. -/
theorem oddBaseFourSet_def : oddBaseFourSet = {b : ℕ | evenBaseFourPart b = 0} := rfl

/-- Membership characterization for `Set.oddBaseFourSet`. -/
@[simp, grind =]
theorem mem_oddBaseFourSet_iff {b : ℕ} : b ∈ oddBaseFourSet ↔ evenBaseFourPart b = 0 := Iff.rfl

private lemma evenBaseFourPart_add_oddBaseFourPart (n : ℕ) :
    evenBaseFourPart n + oddBaseFourPart n = n := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    rw [evenBaseFourPart_def, oddBaseFourPart_def]
    split_ifs with hm
    · omega
    · have hlt : m / 4 < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by omega)
      have hrec := ih (m / 4) hlt
      omega

private lemma oddBaseFourPart_evenBaseFourPart (n : ℕ) :
    oddBaseFourPart (evenBaseFourPart n) = 0 := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    rw [evenBaseFourPart_def]
    split_ifs with hm
    · simp
    · set q := evenBaseFourPart (m / 4)
      rw [oddBaseFourPart_def]
      split_ifs with he
      · rfl
      · have hlt : m / 4 < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by omega)
        have hdiv2 : ((m % 2 + 4 * q) / 2) % 2 = 0 := by omega
        have hdiv4 : (m % 2 + 4 * q) / 4 = q := by omega
        rw [hdiv2, hdiv4, ih (m / 4) hlt]

private lemma evenBaseFourPart_oddBaseFourPart (n : ℕ) :
    evenBaseFourPart (oddBaseFourPart n) = 0 := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    rw [oddBaseFourPart_def]
    split_ifs with hm
    · simp
    · set q := oddBaseFourPart (m / 4)
      rw [evenBaseFourPart_def]
      split_ifs with ho
      · rfl
      · have hlt : m / 4 < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by omega)
        have hmod2 : (2 * ((m / 2) % 2) + 4 * q) % 2 = 0 := by omega
        have hdiv4 : (2 * ((m / 2) % 2) + 4 * q) / 4 = q := by omega
        rw [hmod2, hdiv4, ih (m / 4) hlt]

private lemma eq_parts_of_mem_add_eq {n a b : ℕ} (ha : a ∈ evenBaseFourSet)
    (hb : b ∈ oddBaseFourSet) (hab : a + b = n) :
    a = evenBaseFourPart n ∧ b = oddBaseFourPart n := by
  induction n using Nat.strong_induction_on generalizing a b with
  | ind m ih =>
    rw [mem_evenBaseFourSet_iff, oddBaseFourPart_def] at ha
    rw [mem_oddBaseFourSet_iff, evenBaseFourPart_def] at hb
    have ha_bit : (a / 2) % 2 = 0 ∧ oddBaseFourPart (a / 4) = 0 := by
      split_ifs at ha with ha0
      · subst ha0; simp
      · exact ⟨by omega, by omega⟩
    have hb_bit : b % 2 = 0 ∧ evenBaseFourPart (b / 4) = 0 := by
      split_ifs at hb with hb0
      · subst hb0; simp
      · exact ⟨by omega, by omega⟩
    rw [evenBaseFourPart_def, oddBaseFourPart_def]
    split_ifs with hm
    · omega
    · have hlt : m / 4 < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by omega)
      have hdiv_sum : a / 4 + b / 4 = m / 4 := by omega
      obtain ⟨ha4, hb4⟩ := ih (m / 4) hlt ha_bit.2 hb_bit.2 hdiv_sum
      rw [← ha4, ← hb4]
      exact ⟨by omega, by omega⟩

private lemma four_pow_mem_evenBaseFourSet (k : ℕ) : 4 ^ k ∈ evenBaseFourSet := by
  induction k with
  | zero => simp [mem_evenBaseFourSet_iff, oddBaseFourPart_def]
  | succ k ih =>
    rw [mem_evenBaseFourSet_iff] at ih ⊢
    rw [oddBaseFourPart_def]
    have h1 : (4 ^ (k + 1) / 2) % 2 = 0 := by rw [pow_succ]; omega
    have h2 : 4 ^ (k + 1) / 4 = 4 ^ k := by rw [pow_succ]; omega
    simp [h1, h2, ih]

private lemma two_mul_four_pow_mem_oddBaseFourSet (k : ℕ) : 2 * 4 ^ k ∈ oddBaseFourSet := by
  induction k with
  | zero => simp [mem_oddBaseFourSet_iff, evenBaseFourPart_def]
  | succ k ih =>
    rw [mem_oddBaseFourSet_iff] at ih ⊢
    rw [evenBaseFourPart_def]
    have h1 : (2 * 4 ^ (k + 1)) % 2 = 0 := by omega
    have h2 : (2 * 4 ^ (k + 1)) / 4 = 2 * 4 ^ k := by rw [pow_succ]; omega
    simp [h1, h2, ih]

/-- Non-vacuity and exactness benchmark for the first-moment asymptotic bound: the base-`4`
digit-splitting sets `evenBaseFourSet` and `oddBaseFourSet` are both infinite, form an exact
additive complement pair (`sumRepCount = 1` everywhere, with vanishing difference-excess `K = 0`
and representation-defect error `E = 0`), satisfy the doubling-gap hypotheses `5 ∈ evenBaseFourSet`
and `evenBaseFourSet ∩ (5, 10] = ∅`, and attain exact equality (`0 = 0`) in the first-moment bound
around `5 / 2`. -/
theorem evenBaseFourSet_asymptotic_witness :
    (evenBaseFourSet.Infinite ∧ oddBaseFourSet.Infinite) ∧
      evenBaseFourSet.IsAdditiveComplement oddBaseFourSet ∧
      (∀ n ≥ 0, evenBaseFourSet.sumRepCount oddBaseFourSet n = 1) ∧
      signedDiffExcessSum evenBaseFourSet oddBaseFourSet = 0 ∧
      evenBaseFourSet.repDefectError oddBaseFourSet 0 = 0 ∧
      (5 ∈ evenBaseFourSet ∧ evenBaseFourSet ∩ Set.Ioc 5 (2 * 5) = ∅) ∧
      |(1 / (evenBaseFourSet.natCount 5 : ℝ)) *
          (∑ᶠ a ∈ evenBaseFourSet ∩ Set.Iic 5, (a : ℝ)) - (5 : ℝ) / 2| = 0 := by
  have hinfA : evenBaseFourSet.Infinite :=
    Set.infinite_iff_exists_gt.mpr fun n ↦
      ⟨4 ^ n, four_pow_mem_evenBaseFourSet n, Nat.lt_pow_self (by omega)⟩
  have hinfB : oddBaseFourSet.Infinite :=
    Set.infinite_iff_exists_gt.mpr fun n ↦
      ⟨2 * 4 ^ n, two_mul_four_pow_mem_oddBaseFourSet n, by
        have := Nat.lt_pow_self (a := 4) (n := n) (by omega); omega⟩
  have huniq : ∀ n ≥ 0, evenBaseFourSet.sumRepCount oddBaseFourSet n = 1 := fun n _ ↦ by
    rw [sumRepCount_eq_one_iff]
    refine ⟨(evenBaseFourPart n, oddBaseFourPart n),
      ⟨oddBaseFourPart_evenBaseFourPart n, evenBaseFourPart_oddBaseFourPart n,
        evenBaseFourPart_add_oddBaseFourPart n⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
    obtain ⟨rfl, rfl⟩ := eq_parts_of_mem_add_eq ha hb hab
    rfl
  have hcomp : evenBaseFourSet.IsAdditiveComplement oddBaseFourSet := by
    rw [isAdditiveComplement_iff_eventually_sumRepCount_pos]
    exact Filter.Eventually.of_forall fun n ↦ by rw [huniq n (Nat.zero_le n)]; omega
  have hK : signedDiffExcessSum evenBaseFourSet oddBaseFourSet = 0 := by
    rw [signedDiffExcessSum_eq_sum_Ioo huniq]
    simp
  have hE : evenBaseFourSet.repDefectError oddBaseFourSet 0 = 0 := by
    rw [repDefectError_def]
    simp
  have h5 : 5 ∈ evenBaseFourSet := by
    simp [mem_evenBaseFourSet_iff, oddBaseFourPart_def]
  have hgap5 : evenBaseFourSet ∩ Set.Ioc 5 (2 * 5) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro y ⟨hyA, hy1, hy2⟩
    rw [mem_evenBaseFourSet_iff] at hyA
    rcases (show y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> simp [oddBaseFourPart_def] at hyA
  have htight :
      |(1 / (evenBaseFourSet.natCount 5 : ℝ)) *
          (∑ᶠ a ∈ evenBaseFourSet ∩ Set.Iic 5, (a : ℝ)) - (5 : ℝ) / 2| = 0 := by
    have hle := abs_finsum_div_natCount_sub_half_le huniq h5 (by omega : 0 < 5) hgap5
    rw [hK, hE] at hle
    simp only [mul_zero, add_zero, Nat.cast_zero, zero_div] at hle
    exact le_antisymm hle (abs_nonneg _)
  exact ⟨⟨hinfA, hinfB⟩, hcomp, huniq, hK, hE, ⟨h5, hgap5⟩, htight⟩

end Benchmarks

end Papers.arxiv_2609_13900
