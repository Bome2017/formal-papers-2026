module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Beck-Tiefenbach, Robin Kaiser, Julia
   Überbacher, "Limit shape of single-source stochastic sandpiles with $p$-topplings on
   $\mathbb{Z}$", arXiv:2605.10361v1, https://arxiv.org/abs/2605.10361v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2605_10361.Martingales

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Limit Shape of the Single-Source Stochastic Sandpile Model

This module establishes the weak law of large numbers for the boundary vertices
`leftBoundary (finalConfig n ω)` and `rightBoundary (finalConfig n ω)` (`\label{prop:lln}`) and
the macroscopic symmetric interval limit shape theorem (`\label{thm:main1}`) for single-source
stochastic sandpiles with $p$-topplings on $\mathbb{Z}$.

## Main declarations

* `Papers.arxiv_2605_10361.tendstoInMeasure_centerOfMass_finalConfig_div_sq`:
  `centerOfMass (finalConfig n ·) / n ^ 2 →^P 0` under `sandpileMeasure p hp0.le hp1`.
* `Papers.arxiv_2605_10361.tendstoInMeasure_leftBoundary_div`,
  `Papers.arxiv_2605_10361.tendstoInMeasure_rightBoundary_div`:
  weak law of large numbers (`\label{prop:lln}`): `leftBoundary (finalConfig n ·) / n →^P -1 / 2`
  and `rightBoundary (finalConfig n ·) / n →^P 1 / 2`.
* `Papers.arxiv_2605_10361.tendsto_measureReal_limitShape`,
  `Papers.arxiv_2605_10361.tendsto_measure_limitShape`:
  symmetric interval limit shape theorem (`\label{thm:main1}`): for every `ε > 0`,
  `P { [-(n/2)*(1-ε), (n/2)*(1-ε)] ∩ ℤ ⊆ S_n ⊆ [-(n/2)*(1+ε), (n/2)*(1+ε)] ∩ ℤ } → 1`.

## Source correspondence

Corresponds to Sections 1 (`\label{thm:main1}`) and 3 (`\label{prop:lln}`) of
`single-source-paper.tex`:
* Lines 192–208 (`\label{prop:lln}`): `tendstoInMeasure_leftBoundary_div`,
  `tendstoInMeasure_rightBoundary_div`.
* Lines 74–78, 209–215 (`\label{thm:main1}`): `tendsto_measureReal_limitShape`,
  `tendsto_measure_limitShape`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_10361

/-! ### Chebyshev Tail Bound and Center-of-Mass Law of Large Numbers -/

private lemma measureReal_abs_ge_le_integral_sq {μ : Measure StackSpace} [IsProbabilityMeasure μ]
    {f : StackSpace → ℝ} (hint : Integrable (fun ω ↦ f ω ^ 2) μ) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | δ ≤ |f ω|} ≤ (∫ ω, f ω ^ 2 ∂μ) / δ ^ 2 := by
  have hsub : {ω | δ ≤ |f ω|} ⊆ {ω | δ ^ 2 ≤ f ω ^ 2} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq] at hω ⊢
    rw [← sq_abs (f ω)]
    exact pow_le_pow_left₀ hδ.le hω 2
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ sq_nonneg (f ω)) hint (δ ^ 2)
  have hle : δ ^ 2 * μ.real {ω | δ ≤ |f ω|} ≤ ∫ ω, f ω ^ 2 ∂μ :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg δ)).trans hmk
  exact (le_div_iff₀' (sq_pos_of_pos hδ)).mpr hle

/-- Normalized final center of mass `M_{K_n}^{(n)} / n^2` converges in probability to `0` for
`0 < p ≤ 1`. -/
theorem tendstoInMeasure_centerOfMass_finalConfig_div_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    TendstoInMeasure (sandpileMeasure p hp0.le hp1)
      (fun n ω ↦ centerOfMass (finalConfig n ω) / (n : ℝ) ^ 2) atTop (fun _ ↦ (0 : ℝ)) := by
  let μ := sandpileMeasure p hp0.le hp1
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have hbound (n : ℕ) (hn : 1 ≤ n) :
      μ.real {ω | ε ≤ dist (centerOfMass (finalConfig n ω) / (n : ℝ) ^ 2) 0} ≤
        (1 - p) / (ε ^ 2 * (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hset : {ω | ε ≤ dist (centerOfMass (finalConfig n ω) / (n : ℝ) ^ 2) 0} =
        {ω | ε * (n : ℝ) ^ 2 ≤ |centerOfMass (finalConfig n ω)|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_div, abs_pow,
        abs_of_pos hn_pos, le_div_iff₀ (pow_pos hn_pos 2)]
    rw [hset]
    have hint := (memLp_two_centerOfMass_finalConfig hp0.le hp1 n).integrable_sq
    refine (measureReal_abs_ge_le_integral_sq hint (by positivity)).trans ?_
    have hsq := integral_centerOfMass_finalConfig_sq_le hp0 hp1 n
    calc (∫ ω, centerOfMass (finalConfig n ω) ^ 2 ∂μ) / (ε * (n : ℝ) ^ 2) ^ 2
        ≤ ((1 - p) * (n : ℝ) ^ 3) / (ε * (n : ℝ) ^ 2) ^ 2 :=
          div_le_div_of_nonneg_right hsq (sq_nonneg _)
      _ = (1 - p) / (ε ^ 2 * (n : ℝ)) := by field_simp [hn_pos.ne', hε.ne']
  have hlim : Tendsto (fun n : ℕ ↦ (1 - p) / (ε ^ 2 * (n : ℝ))) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ (1 - p) / (ε ^ 2 * (n : ℝ))) =
        fun n : ℕ ↦ ((1 - p) / ε ^ 2) * ((n : ℝ)⁻¹) := by
      ext n; ring
    rw [heq, ← mul_zero ((1 - p) / ε ^ 2)]
    exact tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    ((eventually_ge_atTop 1).mono hbound) hlim

/-! ### Weak Law for Left and Right Boundaries (`\label{prop:lln}`) -/

private lemma abs_boundary_sum_div_le {n : ℕ} (hn : 1 ≤ n) {ω : StackSpace}
    (hfin : stabTime n ω < ⊤) :
    |(leftBoundary (finalConfig n ω) + rightBoundary (finalConfig n ω) : ℝ) / (n : ℝ)| ≤
      2 * |centerOfMass (finalConfig n ω) / (n : ℝ) ^ 2| + 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let W : ℝ := (rightBoundary (finalConfig n ω) - leftBoundary (finalConfig n ω) + 1 : ℝ)
  have hW_ge : (n : ℝ) ≤ W := by
    dsimp only [W]; exact_mod_cast sub_leftBoundary_finalConfig_ge hn hfin
  have hW_pos : 0 < W := lt_of_lt_of_le hn_pos hW_ge
  have hcm := centerOfMass_finalConfig_eq hn hfin
  have hsum_id :
      (leftBoundary (finalConfig n ω) + rightBoundary (finalConfig n ω) : ℝ) / (n : ℝ) =
        (2 * (centerOfMass (finalConfig n ω) / (n : ℝ) ^ 2)) * ((n : ℝ) / W) +
          (2 * (holeVertex (finalConfig n ω) : ℝ) / (n : ℝ)) / W := by
    have : W = (rightBoundary (finalConfig n ω) : ℝ) - (leftBoundary (finalConfig n ω) : ℝ) + 1 :=
      rfl
    rw [hcm]
    field_simp [hn_pos.ne', hW_pos.ne']
    ring
  have hnw : |(n : ℝ) / W| ≤ 1 := by
    rw [abs_div, abs_of_pos hn_pos, abs_of_pos hW_pos]
    exact (div_le_one hW_pos).mpr hW_ge
  have hh_le : |(holeVertex (finalConfig n ω) : ℝ)| ≤ (n : ℝ) := by
    exact_mod_cast abs_holeVertex_finalConfig_le n ω
  have hh_term : |(2 * (holeVertex (finalConfig n ω) : ℝ) / (n : ℝ)) / W| ≤ 2 / (n : ℝ) := by
    rw [abs_div, abs_div, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
      abs_of_pos hn_pos, abs_of_pos hW_pos]
    calc 2 * |(holeVertex (finalConfig n ω) : ℝ)| / (n : ℝ) / W
        ≤ (2 * (n : ℝ) / (n : ℝ)) / (n : ℝ) := by gcongr
      _ = 2 / (n : ℝ) := by field_simp [hn_pos.ne']
  rw [hsum_id]
  refine (abs_add_le _ _).trans (add_le_add ?_ hh_term)
  rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (abs_nonneg _) hnw)) (by norm_num)

private lemma abs_boundary_diff_sub_one_le {n : ℕ} (hn : 1 ≤ n) {ω : StackSpace}
    (hfin : stabTime n ω < ⊤) :
    |((rightBoundary (finalConfig n ω) - leftBoundary (finalConfig n ω) : ℝ) / (n : ℝ)) - 1| ≤
      1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hge : (n : ℝ) ≤
      (rightBoundary (finalConfig n ω) : ℝ) - (leftBoundary (finalConfig n ω) : ℝ) + 1 := by
    exact_mod_cast sub_leftBoundary_finalConfig_ge hn hfin
  have hle : (rightBoundary (finalConfig n ω) : ℝ) - (leftBoundary (finalConfig n ω) : ℝ) + 1 ≤
      (n : ℝ) + 1 := by
    exact_mod_cast sub_leftBoundary_finalConfig_le hn hfin
  have hnum : |((rightBoundary (finalConfig n ω) : ℝ) - (leftBoundary (finalConfig n ω) : ℝ)) -
      (n : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have heq :
      ((rightBoundary (finalConfig n ω) - leftBoundary (finalConfig n ω) : ℝ) / (n : ℝ)) - 1 =
        (((rightBoundary (finalConfig n ω) : ℝ) - (leftBoundary (finalConfig n ω) : ℝ)) -
          (n : ℝ)) / (n : ℝ) := by
    field_simp [hn_pos.ne']
  rw [heq, abs_div, abs_of_pos hn_pos]
  exact div_le_div_of_nonneg_right hnum hn_pos.le

private lemma tendstoInMeasure_boundary_aux {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    TendstoInMeasure (sandpileMeasure p hp0.le hp1)
      (fun n ω ↦ (if sgn = 1 then (rightBoundary (finalConfig n ω) : ℝ)
        else (leftBoundary (finalConfig n ω) : ℝ)) / (n : ℝ))
      atTop (fun _ ↦ sgn / 2) := by
  let μ := sandpileMeasure p hp0.le hp1
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  let N₀ : ℕ := Nat.ceil (4 / ε) + 1
  have hcm := (tendstoInMeasure_iff_measureReal_dist.mp
    (tendstoInMeasure_centerOfMass_finalConfig_div_sq hp0 hp1)) (ε / 2) (half_pos hε)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hcm
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h4n : 3 / (2 * (n : ℝ)) < ε / 2 := by
    have h4ε : 4 / ε ≤ (n : ℝ) :=
      (Nat.le_ceil (4 / ε)).trans (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hnN))
    have hlt : 3 / (2 * (n : ℝ)) ≤ 3 * ε / 8 := by
      calc 3 / (2 * (n : ℝ))
          ≤ 3 / (2 * (4 / ε)) := by gcongr
        _ = 3 * ε / 8 := by field_simp; ring
    linarith
  have hae := ae_lt_top_stabTime hp0 hp1 n
  have hsub : {ω | ε ≤ dist ((if sgn = 1 then (rightBoundary (finalConfig n ω) : ℝ)
        else (leftBoundary (finalConfig n ω) : ℝ)) / (n : ℝ)) (sgn / 2)} ∩
      {ω | stabTime n ω < ⊤} ⊆
      {ω | ε / 2 ≤ dist (centerOfMass (finalConfig n ω) / (n : ℝ) ^ 2) 0} := by
    intro ω ⟨hω, hfin⟩
    rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero]
    rw [Set.mem_ofPred_eq, Real.dist_eq] at hω
    have h1 := abs_boundary_sum_div_le hn1 hfin
    have h2 := abs_boundary_diff_sub_one_le hn1 hfin
    have hsplit : (if sgn = 1 then (rightBoundary (finalConfig n ω) : ℝ)
        else (leftBoundary (finalConfig n ω) : ℝ)) / (n : ℝ) - sgn / 2 =
        ((leftBoundary (finalConfig n ω) + rightBoundary (finalConfig n ω) : ℝ) / (n : ℝ)) / 2 +
          sgn * (((rightBoundary (finalConfig n ω) - leftBoundary (finalConfig n ω) : ℝ) /
            (n : ℝ)) - 1) / 2 := by
      rcases hsgn with rfl | rfl <;> norm_num <;> ring
    have htri :
        |(if sgn = 1 then (rightBoundary (finalConfig n ω) : ℝ)
            else (leftBoundary (finalConfig n ω) : ℝ)) / (n : ℝ) - sgn / 2| ≤
          |centerOfMass (finalConfig n ω) / (n : ℝ) ^ 2| + 3 / (2 * (n : ℝ)) := by
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      have hb1 : |((leftBoundary (finalConfig n ω) + rightBoundary (finalConfig n ω) : ℝ) /
          (n : ℝ)) / 2| ≤ |centerOfMass (finalConfig n ω) / (n : ℝ) ^ 2| + 1 / (n : ℝ) := by
        rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
        calc _ ≤ (2 * |centerOfMass (finalConfig n ω) / (n : ℝ) ^ 2| + 2 / (n : ℝ)) / 2 :=
                div_le_div_of_nonneg_right h1 (by norm_num)
          _ = _ := by ring
      have hb2 : |sgn * (((rightBoundary (finalConfig n ω) -
          leftBoundary (finalConfig n ω) : ℝ) / (n : ℝ)) - 1) / 2| ≤ 1 / (2 * (n : ℝ)) := by
        rw [abs_div, abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num,
          one_mul, show |(2 : ℝ)| = 2 by norm_num]
        calc _ ≤ (1 / (n : ℝ)) / 2 := div_le_div_of_nonneg_right h2 (by norm_num)
          _ = _ := by ring
      calc _ ≤ (|centerOfMass (finalConfig n ω) / (n : ℝ) ^ 2| + 1 / (n : ℝ)) +
              1 / (2 * (n : ℝ)) := add_le_add hb1 hb2
        _ = |centerOfMass (finalConfig n ω) / (n : ℝ) ^ 2| + 3 / (2 * (n : ℝ)) := by ring
    linarith
  have hcongr : μ.real {ω | ε ≤ dist ((if sgn = 1 then (rightBoundary (finalConfig n ω) : ℝ)
        else (leftBoundary (finalConfig n ω) : ℝ)) / (n : ℝ)) (sgn / 2)} =
      μ.real ({ω | ε ≤ dist ((if sgn = 1 then (rightBoundary (finalConfig n ω) : ℝ)
        else (leftBoundary (finalConfig n ω) : ℝ)) / (n : ℝ)) (sgn / 2)} ∩
          {ω | stabTime n ω < ⊤}) := by
    refine measureReal_congr ?_
    filter_upwards [hae] with ω hfin
    exact ⟨fun h ↦ ⟨h, hfin⟩, fun h ↦ h.1⟩
  rw [hcongr]
  exact measureReal_mono hsub

/-- Weak law of large numbers for the left boundary (`\label{prop:lln}`):
`leftBoundary (finalConfig n ·) / n` converges in probability to `-1 / 2`. -/
theorem tendstoInMeasure_leftBoundary_div {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    TendstoInMeasure (sandpileMeasure p hp0.le hp1)
      (fun n ω ↦ (leftBoundary (finalConfig n ω) : ℝ) / (n : ℝ)) atTop (fun _ ↦ (-1 / 2 : ℝ)) := by
  have h := tendstoInMeasure_boundary_aux hp0 hp1 (-1) (Or.inr rfl)
  simpa only [show ((-1 : ℝ) = 1) = False by norm_num, ↓reduceIte, neg_div] using h

/-- Weak law of large numbers for the right boundary (`\label{prop:lln}`):
`rightBoundary (finalConfig n ·) / n` converges in probability to `1 / 2`. -/
theorem tendstoInMeasure_rightBoundary_div {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    TendstoInMeasure (sandpileMeasure p hp0.le hp1)
      (fun n ω ↦ (rightBoundary (finalConfig n ω) : ℝ) / (n : ℝ)) atTop (fun _ ↦ (1 / 2 : ℝ)) := by
  simpa only [↓reduceIte] using tendstoInMeasure_boundary_aux hp0 hp1 1 (Or.inl rfl)

/-! ### Limit Shape of the Single-Source Model -/

private lemma measurableSet_limitShape_event (n : ℕ) (ε : ℝ) :
    MeasurableSet {ω : StackSpace |
      {x : ℤ | -(n : ℝ) / 2 * (1 - ε) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) / 2 * (1 - ε)} ⊆
        limitShape n ω ∧
      limitShape n ω ⊆
        {x : ℤ | -(n : ℝ) / 2 * (1 + ε) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) / 2 * (1 + ε)}} := by
  have heq : {ω : StackSpace |
      {x : ℤ | -(n : ℝ) / 2 * (1 - ε) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) / 2 * (1 - ε)} ⊆
        limitShape n ω ∧
      limitShape n ω ⊆
        {x : ℤ | -(n : ℝ) / 2 * (1 + ε) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) / 2 * (1 + ε)}} =
      (⋂ x : ℤ, if -(n : ℝ) / 2 * (1 - ε) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) / 2 * (1 - ε)
        then {ω | leftBoundary (finalConfig n ω) ≤ x ∧ x ≤ rightBoundary (finalConfig n ω)}
        else Set.univ) ∩
      (⋂ x : ℤ, {ω | (leftBoundary (finalConfig n ω) ≤ x ∧
          x ≤ rightBoundary (finalConfig n ω)) →
          (-(n : ℝ) / 2 * (1 + ε) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) / 2 * (1 + ε))}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, limitShape_def, Set.subset_def,
      Set.mem_Icc]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x ↦ ?_, fun x hx ↦ h2 x hx⟩, fun ⟨h1, h2⟩ ↦ ⟨fun x hx ↦ ?_, h2⟩⟩
    · split_ifs with hx
      · exact h1 x hx
      · exact trivial
    · have hmem := h1 x
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h] at hmem
      exact hmem
  rw [heq]
  refine (MeasurableSet.iInter fun x ↦ ?_).inter (MeasurableSet.iInter fun x ↦ ?_)
  · split_ifs
    · exact (measurable_leftBoundary_finalConfig n measurableSet_Iic).inter
        (measurable_rightBoundary_finalConfig n measurableSet_Ici)
    · exact MeasurableSet.univ
  · have hcompl : {ω : StackSpace | (leftBoundary (finalConfig n ω) ≤ x ∧
        x ≤ rightBoundary (finalConfig n ω)) →
        (-(n : ℝ) / 2 * (1 + ε) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) / 2 * (1 + ε))} =
        {ω : StackSpace | ¬ (leftBoundary (finalConfig n ω) ≤ x ∧
          x ≤ rightBoundary (finalConfig n ω))} ∪
        {ω : StackSpace | -(n : ℝ) / 2 * (1 + ε) ≤ (x : ℝ) ∧
          (x : ℝ) ≤ (n : ℝ) / 2 * (1 + ε)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, imp_iff_not_or]
    rw [hcompl]
    exact (((measurable_leftBoundary_finalConfig n measurableSet_Iic).inter
      (measurable_rightBoundary_finalConfig n measurableSet_Ici)).compl).union
      (MeasurableSet.const _)

private lemma limitShape_event_of_boundaries {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} {ω : StackSpace}
    (hl : |(leftBoundary (finalConfig n ω) : ℝ) / (n : ℝ) - (-1 / 2)| < ε / 2)
    (hr : |(rightBoundary (finalConfig n ω) : ℝ) / (n : ℝ) - 1 / 2| < ε / 2) :
    {x : ℤ | -(n : ℝ) / 2 * (1 - ε) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) / 2 * (1 - ε)} ⊆
      limitShape n ω ∧
    limitShape n ω ⊆
      {x : ℤ | -(n : ℝ) / 2 * (1 + ε) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) / 2 * (1 + ε)} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlb := abs_lt.mp hl
  have hrb := abs_lt.mp hr
  have hl1 : -(n : ℝ) / 2 * (1 + ε) ≤ (leftBoundary (finalConfig n ω) : ℝ) := by
    have : -(n : ℝ) / 2 * (1 + ε) = (n : ℝ) * (-1 / 2 - ε / 2) := by ring
    rw [this]; exact (lt_div_iff₀' hn_pos).mp (by linarith [hlb.1]) |>.le
  have hl2 : (leftBoundary (finalConfig n ω) : ℝ) ≤ -(n : ℝ) / 2 * (1 - ε) := by
    have : -(n : ℝ) / 2 * (1 - ε) = (n : ℝ) * (-1 / 2 + ε / 2) := by ring
    rw [this]; exact (div_lt_iff₀' hn_pos).mp (by linarith [hlb.2]) |>.le
  have hr1 : (n : ℝ) / 2 * (1 - ε) ≤ (rightBoundary (finalConfig n ω) : ℝ) := by
    have : (n : ℝ) / 2 * (1 - ε) = (n : ℝ) * (1 / 2 - ε / 2) := by ring
    rw [this]; exact (lt_div_iff₀' hn_pos).mp (by linarith [hrb.1]) |>.le
  have hr2 : (rightBoundary (finalConfig n ω) : ℝ) ≤ (n : ℝ) / 2 * (1 + ε) := by
    have : (n : ℝ) / 2 * (1 + ε) = (n : ℝ) * (1 / 2 + ε / 2) := by ring
    rw [this]; exact (div_lt_iff₀' hn_pos).mp (by linarith [hrb.2]) |>.le
  refine ⟨fun x ⟨hx1, hx2⟩ ↦ ?_, fun x hx ↦ ?_⟩
  · rw [limitShape_def, Set.mem_Icc]
    exact ⟨Int.cast_le.mp (hl2.trans hx1), Int.cast_le.mp (hx2.trans hr1)⟩
  · rw [limitShape_def, Set.mem_Icc] at hx
    exact ⟨hl1.trans (Int.cast_le.mpr hx.1), (Int.cast_le.mpr hx.2).trans hr2⟩

/-- Limit shape of the single-source stochastic sandpile model (`\label{thm:main1}`, `Measure.real`
form): for `0 < p ≤ 1` and every `ε > 0`, the probability that `limitShape n ·` sandwiches
`[-(n/2)*(1-ε), (n/2)*(1-ε)] ∩ ℤ` and `[-(n/2)*(1+ε), (n/2)*(1+ε)] ∩ ℤ` converges to `1`. -/
theorem tendsto_measureReal_limitShape {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (sandpileMeasure p hp0.le hp1).real {ω |
        {x : ℤ | -(n : ℝ) / 2 * (1 - ε) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) / 2 * (1 - ε)} ⊆
          limitShape n ω ∧
        limitShape n ω ⊆
          {x : ℤ | -(n : ℝ) / 2 * (1 + ε) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) / 2 * (1 + ε)}})
      atTop (𝓝 1) := by
  let μ := sandpileMeasure p hp0.le hp1
  let E (n : ℕ) : Set StackSpace := {ω |
    {x : ℤ | -(n : ℝ) / 2 * (1 - ε) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) / 2 * (1 - ε)} ⊆
      limitShape n ω ∧
    limitShape n ω ⊆
      {x : ℤ | -(n : ℝ) / 2 * (1 + ε) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) / 2 * (1 + ε)}}
  let L (n : ℕ) : Set StackSpace :=
    {ω | ε / 2 ≤ dist ((leftBoundary (finalConfig n ω) : ℝ) / (n : ℝ)) (-1 / 2)}
  let R (n : ℕ) : Set StackSpace :=
    {ω | ε / 2 ≤ dist ((rightBoundary (finalConfig n ω) : ℝ) / (n : ℝ)) (1 / 2)}
  have hL : Tendsto (fun n ↦ μ.real (L n)) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_measureReal_dist.mp (tendstoInMeasure_leftBoundary_div hp0 hp1))
      (ε / 2) (half_pos hε)
  have hR : Tendsto (fun n ↦ μ.real (R n)) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_measureReal_dist.mp (tendstoInMeasure_rightBoundary_div hp0 hp1))
      (ε / 2) (half_pos hε)
  have hc_lim : Tendsto (fun n ↦ μ.real (E n)ᶜ) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa using hL.add hR)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsub : (E n)ᶜ ⊆ L n ∪ R n := fun ω hω ↦ by
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have hl : |(leftBoundary (finalConfig n ω) : ℝ) / (n : ℝ) - (-1 / 2)| < ε / 2 :=
        Real.dist_eq _ _ ▸ not_le.mp hnot.1
      have hr : |(rightBoundary (finalConfig n ω) : ℝ) / (n : ℝ) - 1 / 2| < ε / 2 :=
        Real.dist_eq _ _ ▸ not_le.mp hnot.2
      exact hω (limitShape_event_of_boundaries hn hl hr)
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have h1sub : (fun n ↦ μ.real (E n)) = fun n ↦ 1 - μ.real (E n)ᶜ := by
    ext n
    rw [measureReal_compl (measurableSet_limitShape_event n ε), probReal_univ]
    ring
  rw [h1sub]
  simpa using tendsto_const_nhds.sub hc_lim

/-- Limit shape of the single-source stochastic sandpile model (`\label{thm:main1}`,
`ℝ≥0∞`-measure form): for `0 < p ≤ 1` and every `ε > 0`, the `ℝ≥0∞`-probability of the symmetric
interval sandwich event converges to `1`. -/
theorem tendsto_measure_limitShape {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ sandpileMeasure p hp0.le hp1 {ω |
        {x : ℤ | -(n : ℝ) / 2 * (1 - ε) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) / 2 * (1 - ε)} ⊆
          limitShape n ω ∧
        limitShape n ω ⊆
          {x : ℤ | -(n : ℝ) / 2 * (1 + ε) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) / 2 * (1 + ε)}})
      atTop (𝓝 1) := by
  have hreal := tendsto_measureReal_limitShape hp0 hp1 hε
  have heq : (fun n : ℕ ↦ sandpileMeasure p hp0.le hp1 {ω |
        {x : ℤ | -(n : ℝ) / 2 * (1 - ε) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) / 2 * (1 - ε)} ⊆
          limitShape n ω ∧
        limitShape n ω ⊆
          {x : ℤ | -(n : ℝ) / 2 * (1 + ε) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) / 2 * (1 + ε)}}) =
      fun n : ℕ ↦ ENNReal.ofReal ((sandpileMeasure p hp0.le hp1).real {ω |
        {x : ℤ | -(n : ℝ) / 2 * (1 - ε) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) / 2 * (1 - ε)} ⊆
          limitShape n ω ∧
        limitShape n ω ⊆
          {x : ℤ | -(n : ℝ) / 2 * (1 + ε) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) / 2 * (1 + ε)}}) := by
    ext n; rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [heq]
  simpa using ENNReal.tendsto_ofReal hreal

end Papers.arxiv_2605_10361

end
