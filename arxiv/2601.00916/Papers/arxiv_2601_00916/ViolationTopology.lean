module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chanatip Sujsuntinukul, Christophe
   Chesneau, "Variants of the Damascus inequality", arXiv:2601.00916 (v4),
   https://arxiv.org/abs/2601.00916, DOI: https://doi.org/10.1007/s11139-026-01345-1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00916.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2601_00916.SmallCases

/-!
# Coordinate Separation of the Violation Set `I_n^m`

This module formalizes the dimension-2 emptiness and coordinate separation results in Section 5
(`Non-solutions discussion`) of `arXiv:2601.00916v4`:
- Emptiness of `I_n^2` for all `n ≥ 1` (Section 5, line 499).
- Theorem 5.1 (`\label{3farfrom1}`): for every `n ≥ 4`, there exists `δ ∈ (0, 1)` such that `I_n^3`
  is disjoint from `{x : ∃ j, x j ∈ [1 - δ, 1 + δ]}` (every coordinate of every element of `I_n^3`
  lies at distance `> δ` from `1`).

## Main declarations

- `Papers.«arxiv-2601.00916».violationSet_two_eq_empty`
- `Papers.«arxiv-2601.00916».exists_delta_disjoint_violationSet_three`
-/

public section

namespace Papers.arxiv_2601_00916

/-! ### Emptiness of `I_n^2` -/

/-- For every `n ≥ 1`, `I_n^2 = ∅` (Section 5, line 499). -/
theorem violationSet_two_eq_empty {n : ℕ} (hn : 1 ≤ n) : violationSet 2 n = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false, mem_violationSet_iff, not_and, not_lt]
  exact fun hx ↦ damascusSum_two_le_zero hn hx

/-! ### Separation of `I_n^3` from the planes `x_j = 1` (Theorem 5.1, `\label{3farfrom1}`) -/

private lemma vec3_mem_violationSet_iff {n : ℕ} {x y z : ℝ} :
    vec3 x y z ∈ violationSet 3 n ↔
      0 < x ∧ 0 < y ∧ 0 < z ∧ x * y * z = 1 ∧
      0 < damascusTerm n x + damascusTerm n y + damascusTerm n z := by
  rw [mem_violationSet_iff, vec3_mem_constraintHypersurface_iff, damascusSum_vec3, and_assoc,
    and_assoc, and_assoc]

private lemma linear_fraction_mono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    (a - 1) / (a ^ 2 + 1) ≤ (b - 1) / (b ^ 2 + 1) := by
  have hb0 : 0 ≤ b := ha0.trans hab
  have hd1 : 0 < a ^ 2 + 1 := by positivity
  have hd2 : 0 < b ^ 2 + 1 := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hid : (b - 1) * (a ^ 2 + 1) - (a - 1) * (b ^ 2 + 1) =
      (b - a) * (1 - a * b + a + b) := by ring
  have hab_le : a * b ≤ b := mul_le_of_le_one_left hb0 (hab.trans hb1)
  nlinarith

private lemma exists_eps_far_box_three {n : ℕ} (hn : 4 ≤ n) :
    ∃ εf : ℝ, 0 < εf ∧ εf ≤ 1 / 32 ∧
      ∀ x ∈ violationSet 3 n, |x 2 - 1| ≤ εf →
        x 0 ∈ Set.Icc (1 / 10 : ℝ) 10 ∧ x 1 ∈ Set.Icc (1 / 10 : ℝ) 10 := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hval1 : damascusTerm n (1 / 10) + damascusTerm n 8 + damascusTerm n 1 < 0 := by
    have h1 : damascusTerm n (1 / 10) ≤ (1 / 10 - 1) / ((1 / 10 : ℝ) ^ 2 + 1) :=
      damascusTerm_le_linear_of_le_one hn1 (by norm_num) (by norm_num)
    have h2 : damascusTerm n 8 ≤ (8 : ℝ)⁻¹ := damascusTerm_le_inv_of_one_le (by norm_num)
    rw [damascusTerm_one]
    linarith
  have hval2 : damascusTerm n (1 / 8) + damascusTerm n 8 + damascusTerm n 1 < 0 := by
    have h1 : damascusTerm n (1 / 8) ≤ (1 / 8 - 1) / ((1 / 8 : ℝ) ^ 2 + 1) :=
      damascusTerm_le_linear_of_le_one hn1 (by norm_num) (by norm_num)
    have h2 : damascusTerm n 8 ≤ (8 : ℝ)⁻¹ := damascusTerm_le_inv_of_one_le (by norm_num)
    rw [damascusTerm_one]
    linarith
  have hcont : ContinuousAt (damascusTerm n) 1 :=
    (continuousOn_damascusTerm n).continuousAt (Ici_mem_nhds zero_lt_one)
  have hcont1 :
      ContinuousAt (fun z ↦ damascusTerm n (1 / 10) + damascusTerm n 8 + damascusTerm n z) 1 :=
    (continuousAt_const.add continuousAt_const).add hcont
  have hcont2 :
      ContinuousAt (fun z ↦ damascusTerm n (1 / 8) + damascusTerm n 8 + damascusTerm n z) 1 :=
    (continuousAt_const.add continuousAt_const).add hcont
  obtain ⟨ε₁, hε₁, hball1⟩ := Metric.eventually_nhds_iff.mp
    (hcont1.eventually (gt_mem_nhds hval1))
  obtain ⟨ε₂, hε₂, hball2⟩ := Metric.eventually_nhds_iff.mp
    (hcont2.eventually (gt_mem_nhds hval2))
  refine ⟨min (1 / 32 : ℝ) (min (ε₁ / 2) (ε₂ / 2)), by positivity, min_le_left _ _, ?_⟩
  intro x hx hz
  have hz_le1 : |x 2 - 1| ≤ 1 / 32 := hz.trans (min_le_left _ _)
  have hz_lt1 : dist (x 2) 1 < ε₁ := by
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hz.trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith)
  have hz_lt2 : dist (x 2) 1 < ε₂ := by
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hz.trans ((min_le_right _ _).trans (min_le_right _ _))) (by linarith)
  have hb1 : damascusTerm n (1 / 10) + damascusTerm n 8 + damascusTerm n (x 2) < 0 := hball1 hz_lt1
  have hb2 : damascusTerm n (1 / 8) + damascusTerm n 8 + damascusTerm n (x 2) < 0 := hball2 hz_lt2
  obtain ⟨⟨hpos, hprod⟩, hsum⟩ := hx
  have hx0_pos : 0 < x 0 := hpos 0
  have hx1_pos : 0 < x 1 := hpos 1
  have hx2_pos : 0 < x 2 := hpos 2
  rw [Fin.prod_univ_three] at hprod
  rw [damascusSum_def, Fin.sum_univ_three] at hsum
  obtain ⟨hz_low, hz_high⟩ := abs_le.mp hz_le1
  have hfar_pair : ∀ a b : ℝ, 0 < a → 0 < b → a * b * x 2 = 1 →
      damascusTerm n a + damascusTerm n b + damascusTerm n (x 2) ≤ 0 ∨
        (1 / 10 ≤ a ∧ a ≤ 10) := by
    intro a b ha hb habz
    by_cases ha_lo : a < 1 / 10
    · left
      have hta : damascusTerm n a < damascusTerm n (1 / 10) :=
        strictMonoOn_damascusTerm_Ioc hn1 ⟨ha, ha_lo.le.trans (by norm_num)⟩
          ⟨by norm_num, by norm_num⟩ ha_lo
      have hb_gt8 : 8 < b := by
        have hax2 : a * x 2 < (1 / 10) * (33 / 32) := by nlinarith
        have h1 : 1 < b * ((1 / 10) * (33 / 32)) := by nlinarith
        linarith
      have htb : damascusTerm n b < damascusTerm n 8 :=
        strictAntiOn_damascusTerm_Ici_two hn2
          (by norm_num : (2 : ℝ) ≤ 8) (by linarith : (2 : ℝ) ≤ b) hb_gt8
      linarith
    · by_cases ha_hi : 10 < a
      · left
        have hta : damascusTerm n a < damascusTerm n 8 :=
          strictAntiOn_damascusTerm_Ici_two hn2
            (by norm_num : (2 : ℝ) ≤ 8) (by linarith : (2 : ℝ) ≤ a) (by linarith : (8 : ℝ) < a)
        have hb_lt : b < 1 / 8 := by
          have hax2 : 10 * (31 / 32) < a * x 2 := by nlinarith
          have h1 : b * (10 * (31 / 32)) < 1 := by nlinarith
          linarith
        have htb : damascusTerm n b < damascusTerm n (1 / 8) :=
          strictMonoOn_damascusTerm_Ioc hn1 ⟨hb, hb_lt.le.trans (by norm_num)⟩
            ⟨by norm_num, by norm_num⟩ hb_lt
        linarith
      · right
        push Not at ha_lo ha_hi
        exact ⟨ha_lo, ha_hi⟩
  rcases hfar_pair (x 0) (x 1) hx0_pos hx1_pos hprod with hbad0 | hok0
  · linarith
  · have hprod' : x 1 * x 0 * x 2 = 1 := by
      linarith [show x 0 * x 1 * x 2 = x 1 * x 0 * x 2 by ring]
    rcases hfar_pair (x 1) (x 0) hx1_pos hx0_pos hprod' with hbad1 | hok1
    · linarith
    · exact ⟨hok0, hok1⟩

private lemma exists_delta_last_disjoint_violationSet_three {n : ℕ} (hn : 4 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ x ∈ violationSet 3 n, δ < |x 2 - 1| := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨εf, hεf_pos, hεf_le, hfar⟩ := exists_eps_far_box_three hn
  obtain ⟨ε', hε'_pos, hstrict⟩ := exists_nhds_strict_max_damascusSum_three_ones hn1
  let box : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (1 / 10 : ℝ) 10 ×ˢ (Set.Icc (1 / 10 : ℝ) 10 ×ˢ Set.Icc (1 - εf) (1 + εf))
  have hbox_compact : IsCompact box :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let C : Set (ℝ × ℝ × ℝ) :=
    {p ∈ box | p.1 * p.2.1 * p.2.2 = 1 ∧ 0 ≤ damascusSum 3 n (vec3 p.1 p.2.1 p.2.2)}
  have hcont_sum3 :
      Continuous (fun p : ℝ × ℝ × ℝ ↦
        damascusTerm n (max p.1 0) + damascusTerm n (max p.2.1 0) +
          damascusTerm n (max p.2.2 0)) := by
    have hc1 : Continuous (fun p : ℝ × ℝ × ℝ ↦ damascusTerm n (max p.1 0)) :=
      (continuousOn_damascusTerm n).comp_continuous (continuous_fst.max continuous_const)
        fun p ↦ le_max_right p.1 0
    have hc2 : Continuous (fun p : ℝ × ℝ × ℝ ↦ damascusTerm n (max p.2.1 0)) :=
      (continuousOn_damascusTerm n).comp_continuous
        ((continuous_fst.comp continuous_snd).max continuous_const)
        fun p ↦ le_max_right p.2.1 0
    have hc3 : Continuous (fun p : ℝ × ℝ × ℝ ↦ damascusTerm n (max p.2.2 0)) :=
      (continuousOn_damascusTerm n).comp_continuous
        ((continuous_snd.comp continuous_snd).max continuous_const)
        fun p ↦ le_max_right p.2.2 0
    convert hc1.add (hc2.add hc3) using 1
    ext p
    simp only [Pi.add_apply, add_assoc]
  have hC_eq : C = box ∩ ({p : ℝ × ℝ × ℝ | p.1 * p.2.1 * p.2.2 = 1} ∩
      {p : ℝ × ℝ × ℝ | 0 ≤ damascusTerm n (max p.1 0) +
        damascusTerm n (max p.2.1 0) + damascusTerm n (max p.2.2 0)}) := by
    ext p
    simp only [C, Set.mem_ofPred_eq, Set.mem_inter_iff, damascusSum_vec3]
    refine ⟨fun ⟨hpbox, hprod, hsum⟩ ↦ ?_, fun ⟨hpbox, hprod, hsum⟩ ↦ ?_⟩
    · have h1 : 0 ≤ p.1 := by linarith [hpbox.1.1]
      have h2 : 0 ≤ p.2.1 := by linarith [hpbox.2.1.1]
      have h3 : 0 ≤ p.2.2 := by linarith [hpbox.2.2.1]
      rw [max_eq_left h1, max_eq_left h2, max_eq_left h3]
      exact ⟨hpbox, hprod, hsum⟩
    · have h1 : 0 ≤ p.1 := by linarith [hpbox.1.1]
      have h2 : 0 ≤ p.2.1 := by linarith [hpbox.2.1.1]
      have h3 : 0 ≤ p.2.2 := by linarith [hpbox.2.2.1]
      rw [max_eq_left h1, max_eq_left h2, max_eq_left h3] at hsum
      exact ⟨hpbox, hprod, hsum⟩
  have hC_closed : IsClosed C := by
    rw [hC_eq]
    have h1 : IsClosed {p : ℝ × ℝ × ℝ | p.1 * p.2.1 * p.2.2 = 1} :=
      isClosed_eq (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦ p.1 * p.2.1 * p.2.2)
        continuous_const
    have h2 : IsClosed {p : ℝ × ℝ × ℝ | 0 ≤ damascusTerm n (max p.1 0) +
        damascusTerm n (max p.2.1 0) + damascusTerm n (max p.2.2 0)} :=
      isClosed_le continuous_const hcont_sum3
    exact hbox_compact.isClosed.inter (h1.inter h2)
  have hC_compact : IsCompact C :=
    IsCompact.of_isClosed_subset hbox_compact hC_closed (fun _ hp ↦ hp.1)
  let B : Set (ℝ × ℝ × ℝ) :=
    {p | |p.1 - 1| < ε' ∧ |p.2.1 - 1| < ε' ∧ |p.2.2 - 1| < ε'}
  have hB_open : IsOpen B := by
    have o1 : IsOpen {p : ℝ × ℝ × ℝ | |p.1 - 1| < ε'} :=
      isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦ |p.1 - 1|) continuous_const
    have o2 : IsOpen {p : ℝ × ℝ × ℝ | |p.2.1 - 1| < ε'} :=
      isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦ |p.2.1 - 1|) continuous_const
    have o3 : IsOpen {p : ℝ × ℝ × ℝ | |p.2.2 - 1| < ε'} :=
      isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦ |p.2.2 - 1|) continuous_const
    exact o1.inter (o2.inter o3)
  have hCB_compact : IsCompact (C \ B) := hC_compact.diff hB_open
  have hCB_ne_one : ∀ p ∈ C \ B, p.2.2 ≠ 1 := by
    intro p ⟨hpC, hpB⟩ hpz
    have hprod_p : p.1 * p.2.1 = 1 := by
      have h := hpC.2.1
      rw [hpz, mul_one] at h
      exact h
    have hp_mem : vec3 p.1 p.2.1 1 ∈ constraintHypersurface 3 := by
      rw [vec3_mem_constraintHypersurface_iff]
      refine ⟨by linarith [hpC.1.1.1], by linarith [hpC.1.2.1.1], zero_lt_one, ?_⟩
      linarith
    have hp2_mem : vec2 p.1 p.2.1 ∈ constraintHypersurface 2 := by
      rw [vec2_mem_constraintHypersurface_iff]
      exact ⟨by linarith [hpC.1.1.1], by linarith [hpC.1.2.1.1], hprod_p⟩
    have hsum2_nonneg : 0 ≤ damascusSum 2 n (vec2 p.1 p.2.1) := by
      have h3 := hpC.2.2
      rw [hpz, damascusSum_vec3, damascusTerm_one, add_zero] at h3
      simpa [damascusSum_vec2] using h3
    have hsum2_eq : damascusSum 2 n (vec2 p.1 p.2.1) = 0 :=
      le_antisymm (damascusSum_two_le_zero hn1 hp2_mem) hsum2_nonneg
    have hones := eq_ones_of_damascusSum_two_eq_zero hn1 hp2_mem hsum2_eq
    have hp1_eq : p.1 = 1 := by simpa using congr_fun hones 0
    have hp2_eq : p.2.1 = 1 := by simpa using congr_fun hones 1
    apply hpB
    simp [B, hp1_eq, hp2_eq, hpz, hε'_pos]
  by_cases hCB_empty : (C \ B).Nonempty
  · obtain ⟨pStar, hpStar_mem, hpStar_min⟩ :=
      hCB_compact.exists_isMinOn hCB_empty
        (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦ |p.2.2 - 1|).continuousOn
    have hpStar_pos : 0 < |pStar.2.2 - 1| :=
      abs_pos.mpr (sub_ne_zero.mpr (hCB_ne_one pStar hpStar_mem))
    refine ⟨min εf (|pStar.2.2 - 1| / 2), by positivity,
      lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
    intro x hx
    by_contra hle
    push Not at hle
    have hz_ef : |x 2 - 1| ≤ εf := hle.trans (min_le_left _ _)
    obtain ⟨hx0_box, hx1_box⟩ := hfar x hx hz_ef
    have hz_box : x 2 ∈ Set.Icc (1 - εf) (1 + εf) := by
      obtain ⟨h1, h2⟩ := abs_le.mp hz_ef
      exact ⟨by linarith, by linarith⟩
    have hpC : (x 0, x 1, x 2) ∈ C := by
      refine ⟨⟨hx0_box, hx1_box, hz_box⟩, ?_, ?_⟩
      · have hprod := hx.1.2
        rw [Fin.prod_univ_three] at hprod
        exact hprod
      · have hsum := hx.2
        have hv : vec3 (x 0) (x 1) (x 2) = x := by
          ext j; fin_cases j <;> rfl
        rw [hv]
        exact hsum.le
    have hp_in_B : (x 0, x 1, x 2) ∈ B := by
      by_contra hp_not_B
      have hmin : |pStar.2.2 - 1| ≤ |x 2 - 1| := hpStar_min ⟨hpC, hp_not_B⟩
      have hle_half : |x 2 - 1| ≤ |pStar.2.2 - 1| / 2 := hle.trans (min_le_right _ _)
      linarith
    have hx_ne_ones : x ≠ fun _ ↦ 1 := by
      intro heq
      have hsum := hx.2
      rw [heq, damascusSum_ones] at hsum
      linarith
    have hlt := hstrict x hx.1 hx_ne_ones (fun j ↦ by
      fin_cases j
      · exact hp_in_B.1
      · exact hp_in_B.2.1
      · exact hp_in_B.2.2)
    linarith [hx.2]
  · rw [Set.not_nonempty_iff_eq_empty] at hCB_empty
    refine ⟨εf, hεf_pos, by linarith, ?_⟩
    intro x hx
    by_contra hle
    push Not at hle
    obtain ⟨hx0_box, hx1_box⟩ := hfar x hx hle
    have hz_box : x 2 ∈ Set.Icc (1 - εf) (1 + εf) := by
      obtain ⟨h1, h2⟩ := abs_le.mp hle
      exact ⟨by linarith, by linarith⟩
    have hpC : (x 0, x 1, x 2) ∈ C := by
      refine ⟨⟨hx0_box, hx1_box, hz_box⟩, ?_, ?_⟩
      · have hprod := hx.1.2
        rw [Fin.prod_univ_three] at hprod
        exact hprod
      · have hsum := hx.2
        have hv : vec3 (x 0) (x 1) (x 2) = x := by
          ext j; fin_cases j <;> rfl
        rw [hv]
        exact hsum.le
    have hp_in_B : (x 0, x 1, x 2) ∈ B := by
      by_contra hp_not_B
      have hmem : (x 0, x 1, x 2) ∈ C \ B := ⟨hpC, hp_not_B⟩
      rw [hCB_empty] at hmem
      exact hmem
    have hx_ne_ones : x ≠ fun _ ↦ 1 := by
      intro heq
      have hsum := hx.2
      rw [heq, damascusSum_ones] at hsum
      linarith
    have hlt := hstrict x hx.1 hx_ne_ones (fun j ↦ by
      fin_cases j
      · exact hp_in_B.1
      · exact hp_in_B.2.1
      · exact hp_in_B.2.2)
    linarith [hx.2]

private lemma perm_vec3_mem_violationSet {n : ℕ} {x : Fin 3 → ℝ} (hx : x ∈ violationSet 3 n) :
    vec3 (x 1) (x 2) (x 0) ∈ violationSet 3 n ∧
    vec3 (x 0) (x 2) (x 1) ∈ violationSet 3 n := by
  obtain ⟨⟨hpos, hprod⟩, hsum⟩ := hx
  rw [Fin.prod_univ_three] at hprod
  rw [damascusSum_def, Fin.sum_univ_three] at hsum
  refine ⟨?_, ?_⟩
  · rw [vec3_mem_violationSet_iff]
    refine ⟨hpos 1, hpos 2, hpos 0,
      by linarith [show x 1 * x 2 * x 0 = x 0 * x 1 * x 2 by ring], ?_⟩
    linarith
  · rw [vec3_mem_violationSet_iff]
    refine ⟨hpos 0, hpos 2, hpos 1,
      by linarith [show x 0 * x 2 * x 1 = x 0 * x 1 * x 2 by ring], ?_⟩
    linarith

/-- Theorem 5.1 (`\label{3farfrom1}`): for each `n ≥ 4`, there exists `δ ∈ (0, 1)` such that
`I_n^3` is disjoint from
`([1 - δ, 1 + δ] × ℝ^2) ∪ (ℝ × [1 - δ, 1 + δ] × ℝ) ∪ (ℝ^2 × [1 - δ, 1 + δ])`,
i.e., `δ < |x j - 1|` for every `x ∈ I_n^3` and every `j : Fin 3`. -/
theorem exists_delta_disjoint_violationSet_three {n : ℕ} (hn : 4 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ x ∈ violationSet 3 n, ∀ j : Fin 3, δ < |x j - 1| := by
  obtain ⟨δ, hδ_pos, hδ_lt1, hlast⟩ := exists_delta_last_disjoint_violationSet_three hn
  refine ⟨δ, hδ_pos, hδ_lt1, fun x hx j ↦ ?_⟩
  obtain ⟨hperm0, hperm1⟩ := perm_vec3_mem_violationSet hx
  fin_cases j
  · simpa using hlast (vec3 (x 1) (x 2) (x 0)) hperm0
  · simpa using hlast (vec3 (x 0) (x 2) (x 1)) hperm1
  · exact hlast x hx

end Papers.arxiv_2601_00916
