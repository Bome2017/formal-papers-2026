module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Laura Battagliola and Oscar Peralta,
   "Optimization-Free Concentrated Matrix-Exponentials", arXiv:2604.26304 (v1),
   https://arxiv.org/abs/2604.26304. Original paper copyright (c) 2026 Maria Laura Battagliola
   and Oscar Peralta, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2604_26304.KernelBounds
public import Papers.arxiv_2604_26304.Params

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Shifted Base-Cell Integrals and Concentration Asymptotics

This module defines the shifted base-cell mass, first-moment, and second-moment integrals over
`(-ω_m, 2π - ω_m)` and proves the peak, transition, and periodic tail bounds establishing the
base-cell mean deviation rate `O(log m / m²)` and variance rate `Θ(log m / m²)`.

## Main declarations

* `baseCellMassInt`, `baseCellMom1Int`, `baseCellMom2Int`: unnormalized shifted base-cell mass,
  first-moment, and second-moment integrals on `(-ω_m, 2π - ω_m)`.
* `baseCellPeakSet`, `baseCellTransitionSet`, `baseCellTailSet`: three-regime partition of
  `(-ω_m, 2π - ω_m)` into central peak `|x| ≤ 5 / m`, transition `5 / m < |x| ≤ 20 / m`, and
  periodic tail `20 / m < |x|`.
* `baseCell_peak_mass_bounds`, `baseCell_peak_mom1_abs_le`, `baseCell_peak_mom2_bounds`: two-sided
  Gaussian peak estimates and antisymmetric first-moment cancellation on `baseCellPeakSet m`.
* `baseCell_transition_bounds`, `baseCell_tail_bounds`: upper bounds on the transition and
  periodic tail contributions.
* `exists_baseCell_moment_ratio_bounds`: eventual base-cell positivity, `O(log m / m²)` mean
  deviation bound, and `Θ(log m / m²)` variance ratio bounds.

## Source correspondence

`arXiv:2604.26304v1` (`CME_arxiv_FINAL.tex`):

* `\label{thm:base_var}` — `baseCellMassInt`, `baseCellMom1Int`, `baseCellMom2Int`,
  `baseCellPeakSet`, `baseCellTransitionSet`, `baseCellTailSet`, `baseCell_peak_mass_bounds`,
  `baseCell_peak_mom1_abs_le`, `baseCell_peak_mom2_bounds`, `baseCell_transition_bounds`,
  `baseCell_tail_bounds`, `exists_baseCell_moment_ratio_bounds`.
-/

@[expose] public section

open Filter MeasureTheory Set

namespace Papers.arxiv_2604_26304

/-! ### 1. Shifted Base-Cell Integrals and Three-Regime Partition -/

/-- Unnormalized shifted base-cell mass integral
`∫_{-ω_m}^{2π - ω_m} exp(-x / ω_m) W_m(x) dx`. -/
noncomputable def baseCellMassInt (m : ℕ) : ℝ :=
  ∫ x in Set.Ioo (-pfFreq m) (2 * Real.pi - pfFreq m),
    Real.exp (-x / pfFreq m) * poweredFejerKernel m x

/-- Definitional formula for `baseCellMassInt`. -/
theorem baseCellMassInt_def (m : ℕ) :
    baseCellMassInt m =
      ∫ x in Set.Ioo (-pfFreq m) (2 * Real.pi - pfFreq m),
        Real.exp (-x / pfFreq m) * poweredFejerKernel m x := rfl

/-- Unnormalized shifted base-cell first-moment integral
`∫_{-ω_m}^{2π - ω_m} x exp(-x / ω_m) W_m(x) dx`. -/
noncomputable def baseCellMom1Int (m : ℕ) : ℝ :=
  ∫ x in Set.Ioo (-pfFreq m) (2 * Real.pi - pfFreq m),
    x * Real.exp (-x / pfFreq m) * poweredFejerKernel m x

/-- Definitional formula for `baseCellMom1Int`. -/
theorem baseCellMom1Int_def (m : ℕ) :
    baseCellMom1Int m =
      ∫ x in Set.Ioo (-pfFreq m) (2 * Real.pi - pfFreq m),
        x * Real.exp (-x / pfFreq m) * poweredFejerKernel m x := rfl

/-- Unnormalized shifted base-cell second-moment integral
`∫_{-ω_m}^{2π - ω_m} x² exp(-x / ω_m) W_m(x) dx`. -/
noncomputable def baseCellMom2Int (m : ℕ) : ℝ :=
  ∫ x in Set.Ioo (-pfFreq m) (2 * Real.pi - pfFreq m),
    x ^ 2 * Real.exp (-x / pfFreq m) * poweredFejerKernel m x

/-- Definitional formula for `baseCellMom2Int`. -/
theorem baseCellMom2Int_def (m : ℕ) :
    baseCellMom2Int m =
      ∫ x in Set.Ioo (-pfFreq m) (2 * Real.pi - pfFreq m),
        x ^ 2 * Real.exp (-x / pfFreq m) * poweredFejerKernel m x := rfl

/-- Central Gaussian peak interval `I₀ := [-5 / m, 5 / m]`. -/
noncomputable def baseCellPeakSet (m : ℕ) : Set ℝ :=
  Set.Icc (-5 / (m : ℝ)) (5 / (m : ℝ))

/-- Definitional formula for `baseCellPeakSet`. -/
theorem baseCellPeakSet_def (m : ℕ) :
    baseCellPeakSet m = Set.Icc (-5 / (m : ℝ)) (5 / (m : ℝ)) := rfl

/-- Transition regime `I₁ := {x ∈ (-ω_m, 2π - ω_m) | 5 / m < |x| ≤ 20 / m}`. -/
noncomputable def baseCellTransitionSet (m : ℕ) : Set ℝ :=
  {x ∈ Set.Ioo (-pfFreq m) (2 * Real.pi - pfFreq m) | 5 / (m : ℝ) < |x| ∧ |x| ≤ 20 / (m : ℝ)}

/-- Definitional formula for `baseCellTransitionSet`. -/
theorem baseCellTransitionSet_def (m : ℕ) :
    baseCellTransitionSet m =
      {x ∈ Set.Ioo (-pfFreq m) (2 * Real.pi - pfFreq m) |
        5 / (m : ℝ) < |x| ∧ |x| ≤ 20 / (m : ℝ)} := rfl

/-- Periodic tail regime `I₂ := {x ∈ (-ω_m, 2π - ω_m) | 20 / m < |x|}`. -/
noncomputable def baseCellTailSet (m : ℕ) : Set ℝ :=
  {x ∈ Set.Ioo (-pfFreq m) (2 * Real.pi - pfFreq m) | 20 / (m : ℝ) < |x|}

/-- Definitional formula for `baseCellTailSet`. -/
theorem baseCellTailSet_def (m : ℕ) :
    baseCellTailSet m =
      {x ∈ Set.Ioo (-pfFreq m) (2 * Real.pi - pfFreq m) | 20 / (m : ℝ) < |x|} := rfl

private lemma integrableOn_const_Icc (a b c : ℝ) :
    IntegrableOn (fun _ : ℝ ↦ c) (Set.Icc a b) :=
  continuous_const.integrableOn_Icc

private lemma integrableOn_baseCell_Ioo (m : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn g (Set.Ioo (-pfFreq m) (2 * Real.pi - pfFreq m)) :=
  hg.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

private lemma baseCell_partition_measurable (m : ℕ) :
    MeasurableSet (baseCellPeakSet m) ∧
      MeasurableSet (baseCellTransitionSet m) ∧
      MeasurableSet (baseCellTailSet m) :=
  ⟨measurableSet_Icc,
    measurableSet_Ioo.inter ((measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)),
    measurableSet_Ioo.inter (measurableSet_lt measurable_const measurable_norm)⟩

private lemma baseCell_partition_disjoint (m : ℕ) :
    Disjoint (baseCellPeakSet m) (baseCellTransitionSet m ∪ baseCellTailSet m) ∧
      Disjoint (baseCellTransitionSet m) (baseCellTailSet m) := by
  refine ⟨Set.disjoint_left.mpr fun x hx₀ hx₁₂ ↦ ?_, Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
  · rw [baseCellPeakSet_def, Set.mem_Icc] at hx₀
    have habs : |x| ≤ 5 / (m : ℝ) := abs_le.mpr ⟨by rw [← neg_div]; exact hx₀.1, hx₀.2⟩
    rcases hx₁₂ with hx₁ | hx₂
    · rw [baseCellTransitionSet_def, Set.mem_ofPred_eq] at hx₁; linarith [hx₁.2.1]
    · rw [baseCellTailSet_def, Set.mem_ofPred_eq] at hx₂
      have h5 : 5 / (m : ℝ) ≤ 20 / (m : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg m)
      linarith [hx₂.2]
  · rw [baseCellTransitionSet_def, Set.mem_ofPred_eq] at hx₁
    rw [baseCellTailSet_def, Set.mem_ofPred_eq] at hx₂
    linarith [hx₁.2.2, hx₂.2]

private lemma baseCell_partition_union {m : ℕ} (hm : 1 ≤ m)
    (hω : 20 / (m : ℝ) < pfFreq m) (hω_pi : pfFreq m < Real.pi) :
    Set.Ioo (-pfFreq m) (2 * Real.pi - pfFreq m) =
      baseCellPeakSet m ∪ (baseCellTransitionSet m ∪ baseCellTailSet m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h5 : 5 / (m : ℝ) ≤ 20 / (m : ℝ) := div_le_div_of_nonneg_right (by norm_num) hm_pos.le
  have hneg5 : -(5 / (m : ℝ)) = -5 / (m : ℝ) := by ring
  ext x
  simp only [Set.mem_union, baseCellPeakSet_def, baseCellTransitionSet_def, baseCellTailSet_def,
    Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_Ioo]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · by_cases h1 : |x| ≤ 5 / (m : ℝ)
    · obtain ⟨hlo, hhi⟩ := abs_le.mp h1; exact Or.inl ⟨by linarith, hhi⟩
    · push Not at h1
      by_cases h2 : |x| ≤ 20 / (m : ℝ)
      · exact Or.inr (Or.inl ⟨hx, h1, h2⟩)
      · push Not at h2; exact Or.inr (Or.inr ⟨hx, h2⟩)
  · rintro (⟨hlo, hhi⟩ | ⟨hx, _⟩ | ⟨hx, _⟩)
    · exact ⟨by linarith, by linarith⟩
    · exact hx
    · exact hx

private lemma baseCell_setIntegral_split {m : ℕ} (hm : 1 ≤ m)
    (hω : 20 / (m : ℝ) < pfFreq m) (hω_pi : pfFreq m < Real.pi)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x in Set.Ioo (-pfFreq m) (2 * Real.pi - pfFreq m), g x =
      (∫ x in baseCellPeakSet m, g x) +
        ((∫ x in baseCellTransitionSet m, g x) + (∫ x in baseCellTailSet m, g x)) := by
  have hpart := baseCell_partition_union hm hω hω_pi
  obtain ⟨hd₀, hd₁₂⟩ := baseCell_partition_disjoint m
  obtain ⟨_, hm₁, hm₂⟩ := baseCell_partition_measurable m
  have hint := integrableOn_baseCell_Ioo m hg
  rw [hpart] at hint ⊢
  rw [setIntegral_union hd₀ (hm₁.union hm₂)
    (hint.mono_set Set.subset_union_left) (hint.mono_set Set.subset_union_right)]
  congr 1
  have hint₁₂ := hint.mono_set (s := baseCellTransitionSet m ∪ baseCellTailSet m)
    Set.subset_union_right
  exact setIntegral_union hd₁₂ hm₂
    (hint₁₂.mono_set Set.subset_union_left) (hint₁₂.mono_set Set.subset_union_right)

/-! ### 2. Asymptotic Parameter Bounds -/

private lemma one_lt_log_nat {m : ℕ} (hm : 3 ≤ m) : 1 < Real.log (m : ℝ) := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  linarith

private lemma pfFreq_bounds_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    2 / Real.log (m : ℝ) ≤ pfFreq m ∧ pfFreq m ≤ Real.pi / Real.log (m : ℝ) := by
  have hlog1 : 1 < Real.log (m : ℝ) := one_lt_log_nat hm
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (m : ℝ)) := Real.log_pos hlog1
  have hll_le : Real.log (Real.log (m : ℝ)) ≤ Real.log (m : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hlog_pos]
  have hper_lo : 2 * Real.log (m : ℝ) ≤ pfPeriod m := by rw [pfPeriod_def]; linarith
  have hper_hi : pfPeriod m ≤ 3 * Real.log (m : ℝ) := by rw [pfPeriod_def]; linarith
  have hper_pos : 0 < pfPeriod m := by linarith
  refine ⟨?_, ?_⟩
  · rw [pfFreq_def]
    calc
      2 / Real.log (m : ℝ) = 6 / (3 * Real.log (m : ℝ)) := by
        field_simp [hlog_pos.ne']; norm_num
      _ ≤ (2 * Real.pi) / (3 * Real.log (m : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) (by positivity)
      _ ≤ (2 * Real.pi) / pfPeriod m :=
          div_le_div_of_nonneg_left (by positivity) hper_pos hper_hi
  · rw [pfFreq_def]
    calc
      (2 * Real.pi) / pfPeriod m ≤ (2 * Real.pi) / (2 * Real.log (m : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hper_lo
      _ = Real.pi / Real.log (m : ℝ) := by field_simp [hlog_pos.ne']

private lemma pfPower_bounds_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    Real.log (m : ℝ) ≤ (pfPower m : ℝ) ∧ (pfPower m : ℝ) ≤ 2 * Real.log (m : ℝ) := by
  have hlog1 : 1 < Real.log (m : ℝ) := one_lt_log_nat hm
  rw [pfPower_def]
  exact ⟨Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (a := Real.log (m : ℝ)) (by linarith)]⟩

private lemma eventually_twenty_div_lt_pfFreq :
    ∀ᶠ m : ℕ in Filter.atTop, 20 / (m : ℝ) < pfFreq m := by
  have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have hev := ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))
  filter_upwards [hev, eventually_ge_atTop 3] with m hm_lt hm3
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith [one_lt_log_nat hm3]
  have hdiv : Real.log (m : ℝ) / (m : ℝ) < 1 / 10 := by simpa using hm_lt
  rw [div_lt_div_iff₀ hm_pos (by norm_num)] at hdiv
  have h20 : 20 / (m : ℝ) < 2 / Real.log (m : ℝ) := by
    rw [div_lt_div_iff₀ hm_pos hlog_pos]; linarith
  exact lt_of_lt_of_le h20 (pfFreq_bounds_of_three_le hm3).1

private lemma baseCell_scale_ratio_bounds {m : ℕ} (hm : 3 ≤ m) :
    (1 / (2 * Real.pi ^ 2)) * (Real.log (m : ℝ) / (m : ℝ) ^ 2) ≤
      1 / ((pfFreq m) ^ 2 * (m : ℝ) ^ 2 * (pfPower m : ℝ)) ∧
    1 / ((pfFreq m) ^ 2 * (m : ℝ) ^ 2 * (pfPower m : ℝ)) ≤
      (1 / 4) * (Real.log (m : ℝ) / (m : ℝ) ^ 2) := by
  obtain ⟨hω_lo, hω_hi⟩ := pfFreq_bounds_of_three_le hm
  obtain ⟨hr_lo, hr_hi⟩ := pfPower_bounds_of_three_le hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith [one_lt_log_nat hm]
  have hω_pos : 0 < pfFreq m := lt_of_lt_of_le (by positivity) hω_lo
  have hr_pos : 0 < (pfPower m : ℝ) := by linarith
  refine ⟨?_, ?_⟩
  · have hdenom_hi :
        (pfFreq m) ^ 2 * (m : ℝ) ^ 2 * (pfPower m : ℝ) ≤
          (Real.pi / Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 2 * (2 * Real.log (m : ℝ)) := by gcongr
    have hinv := one_div_le_one_div_of_le (by positivity) hdenom_hi
    have heq :
        1 / ((Real.pi / Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 2 * (2 * Real.log (m : ℝ))) =
          (1 / (2 * Real.pi ^ 2)) * (Real.log (m : ℝ) / (m : ℝ) ^ 2) := by
      field_simp [hlog_pos.ne', hm_pos.ne', Real.pi_pos.ne']
    linarith
  · have hdenom_lo :
        (2 / Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 2 * Real.log (m : ℝ) ≤
          (pfFreq m) ^ 2 * (m : ℝ) ^ 2 * (pfPower m : ℝ) := by gcongr
    have hinv := one_div_le_one_div_of_le (by positivity) hdenom_lo
    have heq :
        1 / ((2 / Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 2 * Real.log (m : ℝ)) =
          (1 / 4) * (Real.log (m : ℝ) / (m : ℝ) ^ 2) := by
      field_simp [hlog_pos.ne', hm_pos.ne']; norm_num
    linarith

/-! ### 3. Gaussian Integral Estimates and Peak-Region Bounds -/

private lemma gaussian_Icc_lower {κ R : ℝ} (hκ : 0 < κ) (hR : 5 ≤ R) :
    Real.exp (-4 * κ) ≤ ∫ y in Set.Icc (-R) R, Real.exp (-κ * y ^ 2) := by
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Icc (-R) R :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hint_R : IntegrableOn (fun y : ℝ ↦ Real.exp (-κ * y ^ 2)) (Set.Icc (-R) R) :=
    (by fun_prop : Continuous _).integrableOn_Icc
  have hmono :
      ∫ y in Set.Icc (1 : ℝ) 2, Real.exp (-κ * y ^ 2) ≤
        ∫ y in Set.Icc (-R) R, Real.exp (-κ * y ^ 2) :=
    setIntegral_mono_set hint_R (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hy ↦ hsub hy)
  have hconst :
      ∫ _ in Set.Icc (1 : ℝ) 2, Real.exp (-4 * κ) ≤
        ∫ y in Set.Icc (1 : ℝ) 2, Real.exp (-κ * y ^ 2) := by
    refine setIntegral_mono_on (f := fun _ : ℝ ↦ Real.exp (-4 * κ))
      (g := fun y : ℝ ↦ Real.exp (-κ * y ^ 2))
      (integrableOn_const_Icc 1 2 _) (hint_R.mono_set hsub)
      measurableSet_Icc fun y hy ↦ ?_
    have hysq : y ^ 2 ≤ 4 := by nlinarith [hy.1, hy.2]
    exact Real.exp_le_exp.mpr (by nlinarith)
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num),
    show (2 : ℝ) - 1 = 1 by norm_num, one_smul] at hconst
  exact hconst.trans hmono

private lemma gaussian_sq_Icc_lower {κ R : ℝ} (hκ : 0 < κ) (hR : 5 ≤ R) :
    Real.exp (-4 * κ) ≤ ∫ y in Set.Icc (-R) R, y ^ 2 * Real.exp (-κ * y ^ 2) := by
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Icc (-R) R :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hint_R : IntegrableOn (fun y : ℝ ↦ y ^ 2 * Real.exp (-κ * y ^ 2)) (Set.Icc (-R) R) :=
    (by fun_prop : Continuous _).integrableOn_Icc
  have hmono :
      ∫ y in Set.Icc (1 : ℝ) 2, y ^ 2 * Real.exp (-κ * y ^ 2) ≤
        ∫ y in Set.Icc (-R) R, y ^ 2 * Real.exp (-κ * y ^ 2) :=
    setIntegral_mono_set hint_R (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun _ hy ↦ hsub hy)
  have hconst :
      ∫ _ in Set.Icc (1 : ℝ) 2, Real.exp (-4 * κ) ≤
        ∫ y in Set.Icc (1 : ℝ) 2, y ^ 2 * Real.exp (-κ * y ^ 2) := by
    refine setIntegral_mono_on (f := fun _ : ℝ ↦ Real.exp (-4 * κ))
      (g := fun y : ℝ ↦ y ^ 2 * Real.exp (-κ * y ^ 2))
      (integrableOn_const_Icc 1 2 _) (hint_R.mono_set hsub)
      measurableSet_Icc fun y hy ↦ ?_
    have hysq1 : 1 ≤ y ^ 2 := by nlinarith [hy.1]
    have hysq4 : y ^ 2 ≤ 4 := by nlinarith [hy.1, hy.2]
    have hexp : Real.exp (-4 * κ) ≤ Real.exp (-κ * y ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    nlinarith [Real.exp_pos (-4 * κ)]
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num),
    show (2 : ℝ) - 1 = 1 by norm_num, one_smul] at hconst
  exact hconst.trans hmono

private lemma gaussian_Ioi_one_le {κ : ℝ} (hκ : 0 < κ) :
    ∫ y in Set.Ioi (1 : ℝ), Real.exp (-κ * y ^ 2) ≤ 1 / κ := by
  have hdom : IntegrableOn (fun y : ℝ ↦ Real.exp (-κ * y)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_exp_mul_Ioi (by linarith) 1
  have hle :
      ∫ y in Set.Ioi (1 : ℝ), Real.exp (-κ * y ^ 2) ≤
        ∫ y in Set.Ioi (1 : ℝ), Real.exp (-κ * y) := by
    refine setIntegral_mono_on ?_ hdom measurableSet_Ioi fun y hy ↦ ?_
    · refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      have htsq : t ≤ t ^ 2 := by have : (1 : ℝ) < t := ht; nlinarith
      exact Real.exp_le_exp.mpr (by nlinarith)
    · have hysq : y ≤ y ^ 2 := by have : (1 : ℝ) < y := hy; nlinarith
      exact Real.exp_le_exp.mpr (by nlinarith)
  rw [integral_exp_mul_Ioi (by linarith) 1] at hle
  have hexp_le : Real.exp (-κ * 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [neg_div_neg_eq] at hle
  exact hle.trans (div_le_div_of_nonneg_right hexp_le hκ.le)

private lemma gaussian_Icc_upper {κ R : ℝ} (hκ : 0 < κ) :
    ∫ y in Set.Icc (-R) R, Real.exp (-κ * y ^ 2) ≤ 2 + 2 / κ := by
  have hIic : Set.Iic (1 : ℝ) = Set.Iio (-1 : ℝ) ∪ Set.Icc (-1 : ℝ) 1 := by
    ext x
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
    exact ⟨fun h ↦ if hx : x < -1 then Or.inl hx else Or.inr ⟨by linarith, h⟩,
      fun h ↦ h.elim (fun hx ↦ by linarith) (fun hx ↦ hx.2)⟩
  have hint_Ioi : IntegrableOn (fun y : ℝ ↦ Real.exp (-κ * y ^ 2)) (Set.Ioi (1 : ℝ)) := by
    refine (integrableOn_exp_mul_Ioi (by linarith : -κ < 0) 1).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have htsq : t ≤ t ^ 2 := by have : (1 : ℝ) < t := ht; nlinarith
    exact Real.exp_le_exp.mpr (by nlinarith)
  have huniv : Integrable (fun y : ℝ ↦ Real.exp (-κ * y ^ 2)) volume := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (1 : ℝ)), integrableOn_union]
    refine ⟨?_, hint_Ioi⟩
    rw [hIic, integrableOn_union]
    refine ⟨?_, Continuous.integrableOn_Icc (μ := volume) (by fun_prop)⟩
    simpa [Function.comp_def, Measure.restrict_congr_set Iio_ae_eq_Iic.symm] using
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding |>.mpr hint_Ioi
  have hle_univ := setIntegral_le_integral (s := Set.Icc (-R) R) huniv
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hsplit1 :
      ∫ y : ℝ, Real.exp (-κ * y ^ 2) =
        (∫ y in Set.Iic (1 : ℝ), Real.exp (-κ * y ^ 2)) +
          ∫ y in Set.Ioi (1 : ℝ), Real.exp (-κ * y ^ 2) := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (1 : ℝ))]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1 h2)
      measurableSet_Ioi huniv.integrableOn hint_Ioi
  have hsplit2 :
      ∫ y in Set.Iic (1 : ℝ), Real.exp (-κ * y ^ 2) =
        (∫ y in Set.Iio (-1 : ℝ), Real.exp (-κ * y ^ 2)) +
          ∫ y in Set.Icc (-1 : ℝ) 1, Real.exp (-κ * y ^ 2) := by
    rw [hIic]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1 h2.1)
      measurableSet_Icc huniv.integrableOn
      (Continuous.integrableOn_Icc (μ := volume) (by fun_prop))
  have hmid : ∫ y in Set.Icc (-1 : ℝ) 1, Real.exp (-κ * y ^ 2) ≤ 2 := by
    have h1 := setIntegral_mono_on (f := fun y : ℝ ↦ Real.exp (-κ * y ^ 2)) (g := fun _ : ℝ ↦ 1)
      (Continuous.integrableOn_Icc (μ := volume) (by fun_prop)) (integrableOn_const_Icc (-1) 1 1)
      measurableSet_Icc fun y _ ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul] at h1
    linarith
  have hleft : ∫ y in Set.Iio (-1 : ℝ), Real.exp (-κ * y ^ 2) ≤ 1 / κ := by
    have h := integral_comp_neg_Ioi (f := fun y : ℝ ↦ Real.exp (-κ * y ^ 2)) (c := 1)
    have heq : ∫ y in Set.Iio (-1 : ℝ), Real.exp (-κ * y ^ 2) =
        ∫ y in Set.Ioi (1 : ℝ), Real.exp (-κ * y ^ 2) := by
      rw [Measure.restrict_congr_set Iio_ae_eq_Iic]
      simpa using h.symm
    rw [heq]; exact gaussian_Ioi_one_le hκ
  have hright := gaussian_Ioi_one_le hκ
  rw [hsplit1, hsplit2] at hle_univ
  exact hle_univ.trans (by linarith [show 1 / κ + 1 / κ = 2 / κ by ring])

private lemma gaussian_sq_Icc_upper {κ R : ℝ} (hκ : 0 < κ) :
    ∫ y in Set.Icc (-R) R, y ^ 2 * Real.exp (-κ * y ^ 2) ≤ (2 / κ) * (2 + 4 / κ) := by
  have hpt :
      ∀ y : ℝ, y ^ 2 * Real.exp (-κ * y ^ 2) ≤ (2 / κ) * Real.exp (-(κ / 2) * y ^ 2) := by
    intro y
    have h1 : (κ / 2) * y ^ 2 ≤ Real.exp ((κ / 2) * y ^ 2) := by
      linarith [Real.add_one_le_exp ((κ / 2) * y ^ 2)]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-κ * y ^ 2)).le
    rw [← Real.exp_add, show (κ / 2) * y ^ 2 + -κ * y ^ 2 = -(κ / 2) * y ^ 2 by ring] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / κ by positivity)
    have hlhs : (2 / κ) * ((κ / 2) * y ^ 2 * Real.exp (-κ * y ^ 2)) =
        y ^ 2 * Real.exp (-κ * y ^ 2) := by field_simp [hκ.ne']
    linarith
  have hmono := setIntegral_mono_on (s := Set.Icc (-R) R)
    (f := fun y : ℝ ↦ y ^ 2 * Real.exp (-κ * y ^ 2))
    (g := fun y : ℝ ↦ (2 / κ) * Real.exp (-(κ / 2) * y ^ 2))
    (Continuous.integrableOn_Icc (μ := volume) (by fun_prop))
    (Continuous.integrableOn_Icc (μ := volume) (by fun_prop))
    measurableSet_Icc fun y _ ↦ hpt y
  rw [integral_const_mul] at hmono
  have hup := gaussian_Icc_upper (R := R) (half_pos hκ)
  rw [show 2 / (κ / 2) = 4 / κ by field_simp [hκ.ne']; norm_num] at hup
  exact hmono.trans (mul_le_mul_of_nonneg_left hup (by positivity))

private lemma rescaled_gaussian_peak_bounds {κ : ℝ} (hκ : 0 < κ) {m : ℕ} (hm : 2 ≤ m) :
    Real.exp (-4 * κ) / ((m : ℝ) * Real.sqrt (pfPower m : ℝ)) ≤
      ∫ x in baseCellPeakSet m, Real.exp (-κ * (pfPower m : ℝ) * (m : ℝ) ^ 2 * x ^ 2) ∧
    ∫ x in baseCellPeakSet m, Real.exp (-κ * (pfPower m : ℝ) * (m : ℝ) ^ 2 * x ^ 2) ≤
      (2 + 2 / κ) / ((m : ℝ) * Real.sqrt (pfPower m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have ha : -5 / (m : ℝ) ≤ 5 / (m : ℝ) := by
    rw [neg_div]; linarith [show 0 ≤ 5 / (m : ℝ) by positivity]
  have hr1 : (1 : ℝ) ≤ (pfPower m : ℝ) := by exact_mod_cast one_le_pfPower hm
  have hsr_ge1 : 1 ≤ Real.sqrt (pfPower m : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr1
  set B : ℝ := (m : ℝ) * Real.sqrt (pfPower m : ℝ)
  have hB_pos : 0 < B := by positivity
  have hB_sq : (pfPower m : ℝ) * (m : ℝ) ^ 2 = B ^ 2 := by
    simp only [B, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ (pfPower m : ℝ))]; ring
  set R : ℝ := 5 * Real.sqrt (pfPower m : ℝ)
  have hBa : B * (5 / (m : ℝ)) = R := by simp only [B, R]; field_simp [hm_pos.ne']
  have hch :
      ∫ x in baseCellPeakSet m, Real.exp (-κ * (pfPower m : ℝ) * (m : ℝ) ^ 2 * x ^ 2) =
        B⁻¹ * ∫ y in Set.Icc (-R) R, Real.exp (-κ * y ^ 2) := by
    rw [baseCellPeakSet_def, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha]
    have hfun :
        (fun x : ℝ ↦ Real.exp (-κ * (pfPower m : ℝ) * (m : ℝ) ^ 2 * x ^ 2)) =
          (fun x : ℝ ↦ Real.exp (-κ * (B * x) ^ 2)) := by
      ext x
      congr 1
      calc
        -κ * (pfPower m : ℝ) * (m : ℝ) ^ 2 * x ^ 2 =
            -κ * (((pfPower m : ℝ) * (m : ℝ) ^ 2) * x ^ 2) := by ring
        _ = -κ * (B * x) ^ 2 := by rw [hB_sq]; ring
    rw [hfun, intervalIntegral.integral_comp_mul_left (f := fun y : ℝ ↦ Real.exp (-κ * y ^ 2))
      hB_pos.ne', show B * (-5 / (m : ℝ)) = -R by linear_combination -hBa, hBa,
      intervalIntegral.integral_of_le (by linarith [show 0 ≤ R by positivity]),
      ← integral_Icc_eq_integral_Ioc, smul_eq_mul]
  simp only [hch, inv_mul_eq_div, B]
  exact ⟨div_le_div_of_nonneg_right (gaussian_Icc_lower hκ (by simp only [R]; linarith)) hB_pos.le,
    div_le_div_of_nonneg_right (gaussian_Icc_upper hκ) hB_pos.le⟩

private lemma rescaled_gaussian_sq_peak_bounds {κ : ℝ} (hκ : 0 < κ) {m : ℕ} (hm : 2 ≤ m) :
    Real.exp (-4 * κ) / ((m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3) ≤
      ∫ x in baseCellPeakSet m, x ^ 2 * Real.exp (-κ * (pfPower m : ℝ) * (m : ℝ) ^ 2 * x ^ 2) ∧
    ∫ x in baseCellPeakSet m, x ^ 2 * Real.exp (-κ * (pfPower m : ℝ) * (m : ℝ) ^ 2 * x ^ 2) ≤
      ((2 / κ) * (2 + 4 / κ)) / ((m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have ha : -5 / (m : ℝ) ≤ 5 / (m : ℝ) := by
    rw [neg_div]; linarith [show 0 ≤ 5 / (m : ℝ) by positivity]
  have hr1 : (1 : ℝ) ≤ (pfPower m : ℝ) := by exact_mod_cast one_le_pfPower hm
  have hsr_ge1 : 1 ≤ Real.sqrt (pfPower m : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr1
  set B : ℝ := (m : ℝ) * Real.sqrt (pfPower m : ℝ)
  have hB_pos : 0 < B := by positivity
  have hB_sq : (pfPower m : ℝ) * (m : ℝ) ^ 2 = B ^ 2 := by
    simp only [B, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ (pfPower m : ℝ))]; ring
  set R : ℝ := 5 * Real.sqrt (pfPower m : ℝ)
  have hBa : B * (5 / (m : ℝ)) = R := by simp only [B, R]; field_simp [hm_pos.ne']
  have hch :
      ∫ x in baseCellPeakSet m, x ^ 2 * Real.exp (-κ * (pfPower m : ℝ) * (m : ℝ) ^ 2 * x ^ 2) =
        (B ^ 3)⁻¹ * ∫ y in Set.Icc (-R) R, y ^ 2 * Real.exp (-κ * y ^ 2) := by
    rw [baseCellPeakSet_def, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha]
    have hfun :
        (fun x : ℝ ↦ x ^ 2 * Real.exp (-κ * (pfPower m : ℝ) * (m : ℝ) ^ 2 * x ^ 2)) =
          (fun x : ℝ ↦ B⁻¹ ^ 2 * ((B * x) ^ 2 * Real.exp (-κ * (B * x) ^ 2))) := by
      ext x
      have harg : -κ * (pfPower m : ℝ) * (m : ℝ) ^ 2 * x ^ 2 = -κ * (B * x) ^ 2 := by
        calc
          -κ * (pfPower m : ℝ) * (m : ℝ) ^ 2 * x ^ 2 =
              -κ * (((pfPower m : ℝ) * (m : ℝ) ^ 2) * x ^ 2) := by ring
          _ = -κ * (B * x) ^ 2 := by rw [hB_sq]; ring
      rw [harg]
      field_simp [hB_pos.ne']
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left
        (f := fun y : ℝ ↦ y ^ 2 * Real.exp (-κ * y ^ 2)) hB_pos.ne',
      show B * (-5 / (m : ℝ)) = -R by linear_combination -hBa, hBa,
      intervalIntegral.integral_of_le (by linarith [show 0 ≤ R by positivity]),
      ← integral_Icc_eq_integral_Ioc, smul_eq_mul]
    ring
  simp only [hch, show B ^ 3 = (m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3 by simp [B, mul_pow],
    inv_mul_eq_div]
  exact ⟨div_le_div_of_nonneg_right
      (gaussian_sq_Icc_lower hκ (by simp only [R]; linarith)) (by positivity),
    div_le_div_of_nonneg_right (gaussian_sq_Icc_upper hκ) (by positivity)⟩

private lemma poweredFejerKernel_peak_bounds {m : ℕ} (hm : 20 ≤ m)
    {x : ℝ} (hx : x ∈ baseCellPeakSet m) :
    (m : ℝ) ^ pfPower m * Real.exp (-(1 / 2 : ℝ) * (pfPower m : ℝ) * (m : ℝ) ^ 2 * x ^ 2) ≤
      poweredFejerKernel m x ∧
    poweredFejerKernel m x ≤
      (m : ℝ) ^ pfPower m * Real.exp (-(1 / 20 : ℝ) * (pfPower m : ℝ) * (m : ℝ) ^ 2 * x ^ 2) := by
  rw [baseCellPeakSet_def, Set.mem_Icc] at hx
  have habs : |x| ≤ 5 / (m : ℝ) := abs_le.mpr ⟨by rw [← neg_div]; exact hx.1, hx.2⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [poweredFejerKernel_def]
  refine ⟨?_, ?_⟩
  · have hpow := pow_le_pow_left₀ (by positivity) (fejerKernel_peak_lower hm habs) (pfPower m)
    rw [mul_pow, ← Real.exp_nat_mul] at hpow
    convert hpow using 3; ring
  · have hpow := pow_le_pow_left₀ (fejerKernel_nonneg (by omega) x)
      (fejerKernel_peak_upper hm habs) (pfPower m)
    rw [mul_pow, ← Real.exp_nat_mul] at hpow
    convert hpow using 3; ring

private lemma integral_peak_mul_poweredFejerKernel_eq_zero (m : ℕ) :
    ∫ x in baseCellPeakSet m, x * poweredFejerKernel m x = 0 := by
  have ha : -5 / (m : ℝ) ≤ 5 / (m : ℝ) := by
    rw [neg_div]; linarith [show 0 ≤ 5 / (m : ℝ) by positivity]
  rw [baseCellPeakSet_def, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha]
  have hneg := intervalIntegral.integral_comp_neg
    (f := fun x : ℝ ↦ x * poweredFejerKernel m x) (a := -5 / (m : ℝ)) (b := 5 / (m : ℝ))
  have hodd :
      (fun x : ℝ ↦ -x * poweredFejerKernel m (-x)) =
        (fun x : ℝ ↦ -(x * poweredFejerKernel m x)) := by
    ext x; rw [poweredFejerKernel_neg]; ring
  rw [hodd, intervalIntegral.integral_neg,
    show -(5 / (m : ℝ)) = -5 / (m : ℝ) by ring,
    show -(-5 / (m : ℝ)) = 5 / (m : ℝ) by ring] at hneg
  linarith

private lemma exp_neg_div_bounds_on_peak {m : ℕ} (hm : 1 ≤ m) (hω : 20 / (m : ℝ) < pfFreq m)
    {x : ℝ} (hx : x ∈ baseCellPeakSet m) :
    Real.exp (-1) ≤ Real.exp (-x / pfFreq m) ∧ Real.exp (-x / pfFreq m) ≤ Real.exp 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hω_pos : 0 < pfFreq m := lt_trans (by positivity) hω
  rw [baseCellPeakSet_def, Set.mem_Icc, neg_div] at hx
  have h5 : 5 / (m : ℝ) ≤ 20 / (m : ℝ) := div_le_div_of_nonneg_right (by norm_num) hm_pos.le
  have hlo : -1 ≤ -x / pfFreq m := by rw [le_div_iff₀ hω_pos, neg_one_mul]; linarith
  have hhi : -x / pfFreq m ≤ 1 := by rw [div_le_iff₀ hω_pos, one_mul]; linarith
  exact ⟨Real.exp_le_exp.mpr hlo, Real.exp_le_exp.mpr hhi⟩

/-- Two-sided Gaussian peak bounds for the shifted base-cell mass integral on `[-5 / m, 5 / m]`. -/
theorem baseCell_peak_mass_bounds {m : ℕ} (hm : 20 ≤ m) (hω : 20 / (m : ℝ) < pfFreq m) :
    Real.exp (-3) * ((m : ℝ) ^ pfPower m / ((m : ℝ) * Real.sqrt (pfPower m : ℝ))) ≤
      ∫ x in baseCellPeakSet m, Real.exp (-x / pfFreq m) * poweredFejerKernel m x ∧
    ∫ x in baseCellPeakSet m, Real.exp (-x / pfFreq m) * poweredFejerKernel m x ≤
      42 * Real.exp 1 * ((m : ℝ) ^ pfPower m / ((m : ℝ) * Real.sqrt (pfPower m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hint_lo := setIntegral_mono_on
    (f := fun x : ℝ ↦ Real.exp (-1) * (m : ℝ) ^ pfPower m *
      Real.exp (-(1 / 2 : ℝ) * (pfPower m : ℝ) * (m : ℝ) ^ 2 * x ^ 2))
    (g := fun x : ℝ ↦ Real.exp (-x / pfFreq m) * poweredFejerKernel m x)
    (Continuous.integrableOn_Icc (μ := volume) (by fun_prop))
    (Continuous.integrableOn_Icc (μ := volume) (by fun_prop))
    measurableSet_Icc fun x hx ↦ by
      have h1 := (exp_neg_div_bounds_on_peak (by omega) hω hx).1
      have h2 := (poweredFejerKernel_peak_bounds hm hx).1
      nlinarith [mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le]
  have hint_hi := setIntegral_mono_on
    (f := fun x : ℝ ↦ Real.exp (-x / pfFreq m) * poweredFejerKernel m x)
    (g := fun x : ℝ ↦ Real.exp 1 * (m : ℝ) ^ pfPower m *
      Real.exp (-(1 / 20 : ℝ) * (pfPower m : ℝ) * (m : ℝ) ^ 2 * x ^ 2))
    (Continuous.integrableOn_Icc (μ := volume) (by fun_prop))
    (Continuous.integrableOn_Icc (μ := volume) (by fun_prop))
    measurableSet_Icc fun x hx ↦ by
      have h1 := (exp_neg_div_bounds_on_peak (by omega) hω hx).2
      have h2 := (poweredFejerKernel_peak_bounds hm hx).2
      nlinarith [mul_le_mul h1 h2 (poweredFejerKernel_nonneg (by omega) x) (Real.exp_pos _).le]
  rw [integral_const_mul] at hint_lo hint_hi
  have hg_lo :=
    (rescaled_gaussian_peak_bounds (m := m) (by norm_num : (0 : ℝ) < 1 / 2) (by omega)).1
  have hg_hi :=
    (rescaled_gaussian_peak_bounds (m := m) (by norm_num : (0 : ℝ) < 1 / 20) (by omega)).2
  rw [baseCellPeakSet_def] at hg_lo hg_hi ⊢
  norm_num at hint_lo hint_hi hg_lo hg_hi
  refine ⟨?_, ?_⟩
  · have h3 : Real.exp (-3) = Real.exp (-1) * Real.exp (-2) := by
      rw [← Real.exp_add]; norm_num
    calc
      Real.exp (-3) * ((m : ℝ) ^ pfPower m / ((m : ℝ) * Real.sqrt (pfPower m : ℝ)))
          = (Real.exp (-1) * (m : ℝ) ^ pfPower m) *
              (Real.exp (-2) / ((m : ℝ) * Real.sqrt (pfPower m : ℝ))) := by rw [h3]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hg_lo (by positivity)).trans hint_lo
  · calc
      _ ≤ (Real.exp 1 * (m : ℝ) ^ pfPower m) * (42 / ((m : ℝ) * Real.sqrt (pfPower m : ℝ))) :=
            hint_hi.trans (mul_le_mul_of_nonneg_left hg_hi (by positivity))
      _ = 42 * Real.exp 1 * ((m : ℝ) ^ pfPower m / ((m : ℝ) * Real.sqrt (pfPower m : ℝ))) := by
            ring

/-- Antisymmetric first-moment peak upper bound `O(m^{r_m} / (ω_m m³ r_m^{3/2}))` on
`[-5 / m, 5 / m]`. -/
theorem baseCell_peak_mom1_abs_le {m : ℕ} (hm : 20 ≤ m) (hω : 20 / (m : ℝ) < pfFreq m) :
    |(∫ x in baseCellPeakSet m, x * Real.exp (-x / pfFreq m) * poweredFejerKernel m x)| ≤
      6560 * ((m : ℝ) ^ pfPower m /
        (pfFreq m * (m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hω_pos : 0 < pfFreq m := lt_trans (by positivity) hω
  have hsub :
      ∫ x in baseCellPeakSet m, x * Real.exp (-x / pfFreq m) * poweredFejerKernel m x =
        ∫ x in baseCellPeakSet m,
          x * (Real.exp (-x / pfFreq m) - 1) * poweredFejerKernel m x := by
    have heq :
        (fun x : ℝ ↦ x * Real.exp (-x / pfFreq m) * poweredFejerKernel m x) =
          (fun x : ℝ ↦
            x * (Real.exp (-x / pfFreq m) - 1) * poweredFejerKernel m x +
              x * poweredFejerKernel m x) := by ext x; ring
    have h0 := integral_peak_mul_poweredFejerKernel_eq_zero m
    rw [baseCellPeakSet_def] at h0 ⊢
    rw [heq, integral_add (Continuous.integrableOn_Icc (μ := volume) (by fun_prop))
      (Continuous.integrableOn_Icc (μ := volume) (by fun_prop)), h0, add_zero]
  rw [hsub]
  have hnorm :
      |(∫ x in baseCellPeakSet m,
        x * (Real.exp (-x / pfFreq m) - 1) * poweredFejerKernel m x)| ≤
        ∫ x in baseCellPeakSet m,
          ‖x * (Real.exp (-x / pfFreq m) - 1) * poweredFejerKernel m x‖ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun x : ℝ ↦ x * (Real.exp (-x / pfFreq m) - 1) * poweredFejerKernel m x)
      (μ := volume.restrict (baseCellPeakSet m))
  have hmono := setIntegral_mono_on
    (f := fun x : ℝ ↦ ‖x * (Real.exp (-x / pfFreq m) - 1) * poweredFejerKernel m x‖)
    (g := fun x : ℝ ↦ (2 * (m : ℝ) ^ pfPower m / pfFreq m) *
      (x ^ 2 * Real.exp (-(1 / 20 : ℝ) * (pfPower m : ℝ) * (m : ℝ) ^ 2 * x ^ 2)))
    (Continuous.integrableOn_Icc (μ := volume) (by fun_prop))
    (Continuous.integrableOn_Icc (μ := volume) (by fun_prop))
    measurableSet_Icc fun x hx ↦ by
      have hx' : x ∈ baseCellPeakSet m := hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (poweredFejerKernel_nonneg (by omega) x)]
      rw [Set.mem_Icc, neg_div] at hx
      have hx_abs : |x| ≤ 5 / (m : ℝ) := abs_le.mpr ⟨hx.1, hx.2⟩
      have h5 : 5 / (m : ℝ) ≤ 20 / (m : ℝ) := div_le_div_of_nonneg_right (by norm_num) hm_pos.le
      have hu_abs : |-x / pfFreq m| ≤ 1 := by
        rw [abs_div, abs_neg, abs_of_pos hω_pos, div_le_one hω_pos]; linarith
      have hexp_diff : |Real.exp (-x / pfFreq m) - 1| ≤ 2 * |x| / pfFreq m := by
        have h := Real.abs_exp_sub_one_le hu_abs
        rw [abs_div, abs_neg, abs_of_pos hω_pos] at h
        linarith [show 2 * (|x| / pfFreq m) = 2 * |x| / pfFreq m by ring]
      have hker := (poweredFejerKernel_peak_bounds hm hx').2
      calc
        |x| * |Real.exp (-x / pfFreq m) - 1| * poweredFejerKernel m x
            ≤ |x| * (2 * |x| / pfFreq m) *
                ((m : ℝ) ^ pfPower m *
                  Real.exp (-(1 / 20 : ℝ) * (pfPower m : ℝ) * (m : ℝ) ^ 2 * x ^ 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_diff (abs_nonneg x)) hker
                (poweredFejerKernel_nonneg (by omega) x) (by positivity)
        _ = (2 * (m : ℝ) ^ pfPower m / pfFreq m) *
              (x ^ 2 * Real.exp (-(1 / 20 : ℝ) * (pfPower m : ℝ) * (m : ℝ) ^ 2 * x ^ 2)) := by
              rw [← sq_abs x]; ring
  rw [integral_const_mul] at hmono
  have hg_hi :=
    (rescaled_gaussian_sq_peak_bounds (m := m) (by norm_num : (0 : ℝ) < 1 / 20) (by omega)).2
  rw [baseCellPeakSet_def] at hnorm hg_hi ⊢
  norm_num at hnorm hmono hg_hi
  calc
    _ ≤ (2 * (m : ℝ) ^ pfPower m / pfFreq m) *
          (3280 / ((m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3)) :=
          (hnorm.trans hmono).trans (mul_le_mul_of_nonneg_left hg_hi (by positivity))
    _ = 6560 * ((m : ℝ) ^ pfPower m /
          (pfFreq m * (m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3)) := by ring

/-- Two-sided Gaussian peak bounds for the shifted base-cell second-moment integral on
`[-5 / m, 5 / m]`. -/
theorem baseCell_peak_mom2_bounds {m : ℕ} (hm : 20 ≤ m) (hω : 20 / (m : ℝ) < pfFreq m) :
    Real.exp (-3) * ((m : ℝ) ^ pfPower m / ((m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3)) ≤
      ∫ x in baseCellPeakSet m, x ^ 2 * Real.exp (-x / pfFreq m) * poweredFejerKernel m x ∧
    ∫ x in baseCellPeakSet m, x ^ 2 * Real.exp (-x / pfFreq m) * poweredFejerKernel m x ≤
      3280 * Real.exp 1 *
        ((m : ℝ) ^ pfPower m / ((m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hint_lo := setIntegral_mono_on
    (f := fun x : ℝ ↦ Real.exp (-1) * (m : ℝ) ^ pfPower m *
      (x ^ 2 * Real.exp (-(1 / 2 : ℝ) * (pfPower m : ℝ) * (m : ℝ) ^ 2 * x ^ 2)))
    (g := fun x : ℝ ↦ x ^ 2 * Real.exp (-x / pfFreq m) * poweredFejerKernel m x)
    (Continuous.integrableOn_Icc (μ := volume) (by fun_prop))
    (Continuous.integrableOn_Icc (μ := volume) (by fun_prop))
    measurableSet_Icc fun x hx ↦ by
      have h1 := (exp_neg_div_bounds_on_peak (by omega) hω hx).1
      have h2 := (poweredFejerKernel_peak_bounds hm hx).1
      have hprod := mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
      have hmul := mul_le_mul_of_nonneg_left hprod (sq_nonneg x)
      nlinarith
  have hint_hi := setIntegral_mono_on
    (f := fun x : ℝ ↦ x ^ 2 * Real.exp (-x / pfFreq m) * poweredFejerKernel m x)
    (g := fun x : ℝ ↦ Real.exp 1 * (m : ℝ) ^ pfPower m *
      (x ^ 2 * Real.exp (-(1 / 20 : ℝ) * (pfPower m : ℝ) * (m : ℝ) ^ 2 * x ^ 2)))
    (Continuous.integrableOn_Icc (μ := volume) (by fun_prop))
    (Continuous.integrableOn_Icc (μ := volume) (by fun_prop))
    measurableSet_Icc fun x hx ↦ by
      have h1 := (exp_neg_div_bounds_on_peak (by omega) hω hx).2
      have h2 := (poweredFejerKernel_peak_bounds hm hx).2
      have hprod := mul_le_mul h1 h2 (poweredFejerKernel_nonneg (by omega) x) (Real.exp_pos _).le
      have hmul := mul_le_mul_of_nonneg_left hprod (sq_nonneg x)
      nlinarith
  rw [integral_const_mul] at hint_lo hint_hi
  have hg_lo :=
    (rescaled_gaussian_sq_peak_bounds (m := m) (by norm_num : (0 : ℝ) < 1 / 2) (by omega)).1
  have hg_hi :=
    (rescaled_gaussian_sq_peak_bounds (m := m) (by norm_num : (0 : ℝ) < 1 / 20) (by omega)).2
  rw [baseCellPeakSet_def] at hg_lo hg_hi ⊢
  norm_num at hint_lo hint_hi hg_lo hg_hi
  refine ⟨?_, ?_⟩
  · have h3 : Real.exp (-3) = Real.exp (-1) * Real.exp (-2) := by
      rw [← Real.exp_add]; norm_num
    calc
      Real.exp (-3) * ((m : ℝ) ^ pfPower m / ((m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3))
          = (Real.exp (-1) * (m : ℝ) ^ pfPower m) *
              (Real.exp (-2) / ((m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3)) := by rw [h3]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hg_lo (by positivity)).trans hint_lo
  · calc
      _ ≤ (Real.exp 1 * (m : ℝ) ^ pfPower m) *
            (3280 / ((m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3)) :=
            hint_hi.trans (mul_le_mul_of_nonneg_left hg_hi (by positivity))
      _ = 3280 * Real.exp 1 *
            ((m : ℝ) ^ pfPower m / ((m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3)) := by ring

/-! ### 4. Transition and Periodic Tail Bounds -/

private lemma baseCell_region_moment_bounds {m : ℕ} (hm : 1 ≤ m)
    {S : Set ℝ} (hS_meas : MeasurableSet S)
    (hS_sub_Ioo : S ⊆ Set.Ioo (-pfFreq m) (2 * Real.pi - pfFreq m))
    {a b : ℝ} (hab : a ≤ b) (hS_sub_Icc : S ⊆ Set.Icc a b)
    {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hx_abs : ∀ x ∈ S, |x| ≤ R)
    (hpt : ∀ x ∈ S, Real.exp (-x / pfFreq m) * poweredFejerKernel m x ≤ K) :
    0 ≤ ∫ x in S, Real.exp (-x / pfFreq m) * poweredFejerKernel m x ∧
    ∫ x in S, Real.exp (-x / pfFreq m) * poweredFejerKernel m x ≤ (b - a) * K ∧
    |(∫ x in S, x * Real.exp (-x / pfFreq m) * poweredFejerKernel m x)| ≤ (b - a) * (R * K) ∧
    0 ≤ ∫ x in S, x ^ 2 * Real.exp (-x / pfFreq m) * poweredFejerKernel m x ∧
    ∫ x in S, x ^ 2 * Real.exp (-x / pfFreq m) * poweredFejerKernel m x ≤
      (b - a) * (R ^ 2 * K) := by
  have hvol : volume.real S ≤ b - a := by
    have h1 := measureReal_mono (μ := volume) hS_sub_Icc (by simp [Real.volume_Icc])
    rwa [Real.volume_real_Icc_of_le hab] at h1
  have hint0 := (integrableOn_baseCell_Ioo m
    (g := fun x : ℝ ↦ Real.exp (-x / pfFreq m) * poweredFejerKernel m x) (by fun_prop)).mono_set
    hS_sub_Ioo
  have hint1 := (integrableOn_baseCell_Ioo m
    (g := fun x : ℝ ↦ x * Real.exp (-x / pfFreq m) * poweredFejerKernel m x) (by fun_prop)).mono_set
    hS_sub_Ioo
  have hint2 := (integrableOn_baseCell_Ioo m
    (g := fun x : ℝ ↦ x ^ 2 * Real.exp (-x / pfFreq m) * poweredFejerKernel m x)
    (by fun_prop)).mono_set hS_sub_Ioo
  have hconst : IntegrableOn (fun _ : ℝ ↦ K) S := (integrableOn_const_Icc a b K).mono_set hS_sub_Icc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact setIntegral_nonneg hS_meas fun _ _ ↦
      mul_nonneg (Real.exp_pos _).le (poweredFejerKernel_nonneg hm _)
  · have h1 := setIntegral_mono_on hint0 hconst hS_meas hpt
    rw [setIntegral_const, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hvol hK)
  · have hnorm :
        |(∫ x in S, x * Real.exp (-x / pfFreq m) * poweredFejerKernel m x)| ≤
          ∫ x in S, ‖x * Real.exp (-x / pfFreq m) * poweredFejerKernel m x‖ := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun x : ℝ ↦ x * Real.exp (-x / pfFreq m) * poweredFejerKernel m x)
        (μ := volume.restrict S)
    have h1 := setIntegral_mono_on hint1.norm (hconst.const_mul R) hS_meas fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (poweredFejerKernel_nonneg hm x)]
      calc
        |x| * Real.exp (-x / pfFreq m) * poweredFejerKernel m x
            = |x| * (Real.exp (-x / pfFreq m) * poweredFejerKernel m x) := by ring
        _ ≤ R * K := mul_le_mul (hx_abs x hx) (hpt x hx)
            (mul_nonneg (Real.exp_pos _).le (poweredFejerKernel_nonneg hm x)) hR
    rw [setIntegral_const, smul_eq_mul] at h1
    exact (hnorm.trans h1).trans (mul_le_mul_of_nonneg_right hvol (by positivity))
  · exact setIntegral_nonneg hS_meas fun _ _ ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (poweredFejerKernel_nonneg hm _)
  · have h1 := setIntegral_mono_on hint2 (hconst.const_mul (R ^ 2)) hS_meas fun x hx ↦ by
      have hxsq : x ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) (hx_abs x hx) 2
      calc
        x ^ 2 * Real.exp (-x / pfFreq m) * poweredFejerKernel m x
            = x ^ 2 * (Real.exp (-x / pfFreq m) * poweredFejerKernel m x) := by ring
        _ ≤ R ^ 2 * K := mul_le_mul hxsq (hpt x hx)
            (mul_nonneg (Real.exp_pos _).le (poweredFejerKernel_nonneg hm x)) (sq_nonneg R)
    rw [setIntegral_const, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hvol (by positivity))

/-- Upper bounds on the transition-region (`5 / m < |x| ≤ 20 / m`) mass, first-moment, and
second-moment integrals. -/
theorem baseCell_transition_bounds {m : ℕ} (hm : 20 ≤ m) (hω : 20 / (m : ℝ) < pfFreq m) :
    0 ≤ ∫ x in baseCellTransitionSet m, Real.exp (-x / pfFreq m) * poweredFejerKernel m x ∧
    ∫ x in baseCellTransitionSet m, Real.exp (-x / pfFreq m) * poweredFejerKernel m x ≤
      (40 / (m : ℝ)) * Real.exp 1 * ((m : ℝ) ^ pfPower m * (6 / 25 : ℝ) ^ pfPower m) ∧
    |(∫ x in baseCellTransitionSet m, x * Real.exp (-x / pfFreq m) * poweredFejerKernel m x)| ≤
      (800 / (m : ℝ) ^ 2) * Real.exp 1 * ((m : ℝ) ^ pfPower m * (6 / 25 : ℝ) ^ pfPower m) ∧
    0 ≤ ∫ x in baseCellTransitionSet m, x ^ 2 * Real.exp (-x / pfFreq m) * poweredFejerKernel m x ∧
    ∫ x in baseCellTransitionSet m, x ^ 2 * Real.exp (-x / pfFreq m) * poweredFejerKernel m x ≤
      (16000 / (m : ℝ) ^ 3) * Real.exp 1 * ((m : ℝ) ^ pfPower m * (6 / 25 : ℝ) ^ pfPower m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hω_pos : 0 < pfFreq m := lt_trans (by positivity) hω
  obtain ⟨_, hm₁, _⟩ := baseCell_partition_measurable m
  have hab : -20 / (m : ℝ) ≤ 20 / (m : ℝ) := by
    rw [neg_div]; linarith [show 0 ≤ 20 / (m : ℝ) by positivity]
  have hcore := baseCell_region_moment_bounds (by omega) hm₁ (fun _ hx ↦ hx.1)
    (a := -20 / (m : ℝ)) (b := 20 / (m : ℝ)) hab
    (fun x hx ↦ by
      obtain ⟨hlo, hhi⟩ := abs_le.mp hx.2.2
      rw [Set.mem_Icc, neg_div]
      exact ⟨hlo, hhi⟩)
    (R := 20 / (m : ℝ))
    (K := Real.exp 1 * ((m : ℝ) ^ pfPower m * (6 / 25 : ℝ) ^ pfPower m))
    (by positivity) (by positivity) (fun _ hx ↦ hx.2.2) fun x hx ↦ by
      rw [baseCellTransitionSet_def, Set.mem_ofPred_eq] at hx
      have hker : poweredFejerKernel m x ≤ (m : ℝ) ^ pfPower m * (6 / 25 : ℝ) ^ pfPower m := by
        rw [poweredFejerKernel_def]
        have h := pow_le_pow_left₀ (fejerKernel_nonneg (by omega) x)
          (fejerKernel_transition_le hm hx.2.1.le hx.2.2) (pfPower m)
        rwa [mul_pow, mul_comm] at h
      have hexp : Real.exp (-x / pfFreq m) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr ((div_le_iff₀ hω_pos).mpr (by linarith [hx.1.1]))
      exact mul_le_mul hexp hker (poweredFejerKernel_nonneg (by omega) x) (Real.exp_pos _).le
  convert hcore using 2 <;> ring_nf

private lemma distTwoPiZ_mem_baseCellTailSet {m : ℕ} (hm : 3 ≤ m)
    (hω : 20 / (m : ℝ) < pfFreq m) {x : ℝ} (hx : x ∈ baseCellTailSet m) :
    20 / (m : ℝ) ≤ distTwoPiZ x ∧ distTwoPiZ x ≤ Real.pi := by
  rw [baseCellTailSet_def, Set.mem_ofPred_eq, Set.mem_Ioo] at hx
  obtain ⟨⟨hx_lo, hx_hi⟩, hx_abs⟩ := hx
  have hω_pi : pfFreq m ≤ Real.pi :=
    (pfFreq_bounds_of_three_le hm).2.trans (div_le_self Real.pi_pos.le (one_lt_log_nat hm).le)
  by_cases hle : x ≤ Real.pi
  · have habs_pi : |x| ≤ Real.pi := abs_le.mpr ⟨by linarith, hle⟩
    rw [distTwoPiZ_eq_abs_of_abs_le_pi habs_pi]; exact ⟨hx_abs.le, habs_pi⟩
  · push Not at hle
    rw [distTwoPiZ_eq_two_pi_sub_of_mem_Icc
      ⟨hle.le, by linarith [pfFreq_pos (by omega : 2 ≤ m)]⟩]
    exact ⟨by linarith, by linarith⟩

/-- Upper bounds on the periodic tail (`20 / m < |x|`) mass, first-moment, and second-moment
integrals on `(-ω_m, 2π - ω_m)`. -/
theorem baseCell_tail_bounds {m : ℕ} (hm : 20 ≤ m) (hω : 20 / (m : ℝ) < pfFreq m) :
    0 ≤ ∫ x in baseCellTailSet m, Real.exp (-x / pfFreq m) * poweredFejerKernel m x ∧
    ∫ x in baseCellTailSet m, Real.exp (-x / pfFreq m) * poweredFejerKernel m x ≤
      (3 * Real.pi) * Real.exp 1 *
        ((m : ℝ) ^ pfPower m * (Real.pi ^ 2 / 400) ^ pfPower m) ∧
    |(∫ x in baseCellTailSet m, x * Real.exp (-x / pfFreq m) * poweredFejerKernel m x)| ≤
      (6 * Real.pi ^ 2) * Real.exp 1 *
        ((m : ℝ) ^ pfPower m * (Real.pi ^ 2 / 400) ^ pfPower m) ∧
    0 ≤ ∫ x in baseCellTailSet m, x ^ 2 * Real.exp (-x / pfFreq m) * poweredFejerKernel m x ∧
    ∫ x in baseCellTailSet m, x ^ 2 * Real.exp (-x / pfFreq m) * poweredFejerKernel m x ≤
      (12 * Real.pi ^ 3) * Real.exp 1 *
        ((m : ℝ) ^ pfPower m * (Real.pi ^ 2 / 400) ^ pfPower m) := by
  have hm3 : 3 ≤ m := by omega
  have hω_pos : 0 < pfFreq m := pfFreq_pos (by omega)
  have hω_pi : pfFreq m ≤ Real.pi :=
    (pfFreq_bounds_of_three_le hm3).2.trans (div_le_self Real.pi_pos.le (one_lt_log_nat hm3).le)
  obtain ⟨_, _, hm₂⟩ := baseCell_partition_measurable m
  have hsub : baseCellTailSet m ⊆ Set.Icc (-Real.pi) (2 * Real.pi) := fun x hx ↦ by
    rw [baseCellTailSet_def, Set.mem_ofPred_eq, Set.mem_Ioo] at hx
    exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  have hcore := baseCell_region_moment_bounds (by omega) hm₂ (fun _ hx ↦ hx.1)
    (a := -Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos]) hsub
    (R := 2 * Real.pi)
    (K := Real.exp 1 * ((m : ℝ) ^ pfPower m * (Real.pi ^ 2 / 400) ^ pfPower m))
    (by positivity) (by positivity)
    (fun x hx ↦ by
      have hm := hsub hx; rw [Set.mem_Icc] at hm; exact abs_le.mpr ⟨by linarith, hm.2⟩)
    fun x hx ↦ by
      obtain ⟨hd1, hd2⟩ := distTwoPiZ_mem_baseCellTailSet hm3 hω hx
      rw [baseCellTailSet_def, Set.mem_ofPred_eq] at hx
      have hker :
          poweredFejerKernel m x ≤ (m : ℝ) ^ pfPower m * (Real.pi ^ 2 / 400) ^ pfPower m := by
        rw [poweredFejerKernel_def]
        have h := pow_le_pow_left₀ (fejerKernel_nonneg (by omega) x)
          (fejerKernel_tail_le hm hd1 hd2) (pfPower m)
        rwa [mul_pow, mul_comm] at h
      have hexp : Real.exp (-x / pfFreq m) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr ((div_le_iff₀ hω_pos).mpr (by linarith [hx.1.1]))
      exact mul_le_mul hexp hker (poweredFejerKernel_nonneg (by omega) x) (Real.exp_pos _).le
  convert hcore using 2 <;> ring_nf

private lemma tendsto_transition_factor :
    Filter.Tendsto
      (fun m : ℕ ↦ (6 / 25 : ℝ) ^ pfPower m * (m : ℝ) * (pfPower m : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
  have hexp_bound : (6 / 25 : ℝ) ≤ Real.exp (-(4 / 3 : ℝ)) := by
    have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 := by gcongr
    rw [← Real.exp_nat_mul] at hpow
    have hcube : Real.exp (4 / 3 : ℝ) ^ 3 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h4_cube : Real.exp (4 / 3 : ℝ) ^ 3 < (25 / 6 : ℝ) ^ 3 := by
      have : (2.72 : ℝ) ^ 4 < (25 / 6 : ℝ) ^ 3 := by norm_num
      linarith
    have h4 : Real.exp (4 / 3 : ℝ) < 25 / 6 := by
      nlinarith [sq_nonneg (Real.exp (4 / 3 : ℝ)), Real.exp_pos (4 / 3 : ℝ)]
    have hmul : (6 / 25 : ℝ) * Real.exp (4 / 3 : ℝ) < (6 / 25 : ℝ) * (25 / 6) :=
      mul_lt_mul_of_pos_left h4 (by norm_num)
    norm_num at hmul
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
    linarith
  have hlim :
      Filter.Tendsto
        (fun m : ℕ ↦ 36 * (((1 / 3 : ℝ) * Real.log (m : ℝ)) ^ 2 *
          Real.exp (-((1 / 3 : ℝ) * Real.log (m : ℝ)))))
        Filter.atTop (nhds 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 3)
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    simpa [Function.comp_def] using h1.const_mul 36
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun m ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 3] with m hm3
  obtain ⟨hr_lo, hr_hi⟩ := pfPower_bounds_of_three_le hm3
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hpow1 : (6 / 25 : ℝ) ^ pfPower m ≤ Real.exp (-(4 / 3 : ℝ) * (pfPower m : ℝ)) := by
    calc
      (6 / 25 : ℝ) ^ pfPower m ≤ (Real.exp (-(4 / 3 : ℝ))) ^ pfPower m :=
        pow_le_pow_left₀ (by norm_num) hexp_bound _
      _ = Real.exp (-(4 / 3 : ℝ) * (pfPower m : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hpow2 := Real.exp_le_exp.mpr (show -(4 / 3 : ℝ) * (pfPower m : ℝ) ≤
    -(4 / 3 : ℝ) * Real.log (m : ℝ) by nlinarith)
  have hm_eq : (m : ℝ) = Real.exp (Real.log (m : ℝ)) := (Real.exp_log hm_pos).symm
  have hprod :
      (6 / 25 : ℝ) ^ pfPower m * (m : ℝ) ≤ Real.exp (-((1 / 3 : ℝ) * Real.log (m : ℝ))) := by
    calc
      (6 / 25 : ℝ) ^ pfPower m * (m : ℝ)
          ≤ Real.exp (-(4 / 3 : ℝ) * Real.log (m : ℝ)) * Real.exp (Real.log (m : ℝ)) := by
            rw [← hm_eq]; exact mul_le_mul_of_nonneg_right (hpow1.trans hpow2) hm_pos.le
      _ = Real.exp (-((1 / 3 : ℝ) * Real.log (m : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
  have hr_sq : (pfPower m : ℝ) ^ 2 ≤ 36 * ((1 / 3 : ℝ) * Real.log (m : ℝ)) ^ 2 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hr_hi 2
    linarith [show (2 * Real.log (m : ℝ)) ^ 2 = 36 * ((1 / 3 : ℝ) * Real.log (m : ℝ)) ^ 2 by ring]
  calc
    (6 / 25 : ℝ) ^ pfPower m * (m : ℝ) * (pfPower m : ℝ) ^ 2
        ≤ Real.exp (-((1 / 3 : ℝ) * Real.log (m : ℝ))) *
            (36 * ((1 / 3 : ℝ) * Real.log (m : ℝ)) ^ 2) :=
          mul_le_mul hprod hr_sq (sq_nonneg _) (Real.exp_pos _).le
    _ = 36 * (((1 / 3 : ℝ) * Real.log (m : ℝ)) ^ 2 *
          Real.exp (-((1 / 3 : ℝ) * Real.log (m : ℝ)))) := by ring

private lemma tendsto_tail_factor :
    Filter.Tendsto
      (fun m : ℕ ↦ (Real.pi ^ 2 / 400) ^ pfPower m * (m : ℝ) ^ 3 * (pfPower m : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
  have hexp_bound : Real.pi ^ 2 / 400 ≤ Real.exp (-(7 / 2 : ℝ)) := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : (Real.exp 1) ^ 7 < (2.72 : ℝ) ^ 7 := by gcongr
    rw [← Real.exp_nat_mul] at hpow
    have hsq : Real.exp (7 / 2 : ℝ) ^ 2 = Real.exp 7 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h4_sq : Real.exp (7 / 2 : ℝ) ^ 2 < (400 / (3.15 : ℝ) ^ 2) ^ 2 := by
      have : (2.72 : ℝ) ^ 7 < (400 / (3.15 : ℝ) ^ 2) ^ 2 := by norm_num
      linarith
    have h4 : Real.exp (7 / 2 : ℝ) < 400 / (3.15 : ℝ) ^ 2 := by
      nlinarith [Real.exp_pos (7 / 2 : ℝ)]
    have hpi_sq : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
    have h1 : Real.pi ^ 2 / 400 ≤ (3.15 : ℝ) ^ 2 / 400 :=
      div_le_div_of_nonneg_right hpi_sq.le (by norm_num)
    have h2 : (3.15 : ℝ) ^ 2 / 400 ≤ 1 / Real.exp (7 / 2 : ℝ) := by
      rw [le_div_iff₀ (Real.exp_pos _)]
      have hmul : ((3.15 : ℝ) ^ 2 / 400) * Real.exp (7 / 2 : ℝ) <
          ((3.15 : ℝ) ^ 2 / 400) * (400 / (3.15 : ℝ) ^ 2) :=
        mul_lt_mul_of_pos_left h4 (by norm_num)
      norm_num at hmul
      linarith
    rw [Real.exp_neg, inv_eq_one_div]
    exact h1.trans h2
  have hlim :
      Filter.Tendsto
        (fun m : ℕ ↦ 16 * (((1 / 2 : ℝ) * Real.log (m : ℝ)) ^ 2 *
          Real.exp (-((1 / 2 : ℝ) * Real.log (m : ℝ)))))
        Filter.atTop (nhds 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    simpa [Function.comp_def] using h1.const_mul 16
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun m ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 3] with m hm3
  obtain ⟨hr_lo, hr_hi⟩ := pfPower_bounds_of_three_le hm3
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hpow1 : (Real.pi ^ 2 / 400) ^ pfPower m ≤ Real.exp (-(7 / 2 : ℝ) * (pfPower m : ℝ)) := by
    calc
      (Real.pi ^ 2 / 400) ^ pfPower m ≤ (Real.exp (-(7 / 2 : ℝ))) ^ pfPower m :=
        pow_le_pow_left₀ (by positivity) hexp_bound _
      _ = Real.exp (-(7 / 2 : ℝ) * (pfPower m : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hpow2 := Real.exp_le_exp.mpr
    (show -(7 / 2 : ℝ) * (pfPower m : ℝ) ≤ -(7 / 2 : ℝ) * Real.log (m : ℝ) by nlinarith)
  have hm3_eq : (m : ℝ) ^ 3 = Real.exp (3 * Real.log (m : ℝ)) := by
    rw [show (3 : ℝ) * Real.log (m : ℝ) = ((3 : ℕ) : ℝ) * Real.log (m : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hm_pos]
  have hprod : (Real.pi ^ 2 / 400) ^ pfPower m * (m : ℝ) ^ 3 ≤
      Real.exp (-((1 / 2 : ℝ) * Real.log (m : ℝ))) := by
    calc
      (Real.pi ^ 2 / 400) ^ pfPower m * (m : ℝ) ^ 3
          ≤ Real.exp (-(7 / 2 : ℝ) * Real.log (m : ℝ)) * Real.exp (3 * Real.log (m : ℝ)) := by
            rw [← hm3_eq]; exact mul_le_mul_of_nonneg_right (hpow1.trans hpow2) (by positivity)
      _ = Real.exp (-((1 / 2 : ℝ) * Real.log (m : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
  have hr_sq : (pfPower m : ℝ) ^ 2 ≤ 16 * ((1 / 2 : ℝ) * Real.log (m : ℝ)) ^ 2 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hr_hi 2
    linarith [show (2 * Real.log (m : ℝ)) ^ 2 = 16 * ((1 / 2 : ℝ) * Real.log (m : ℝ)) ^ 2 by ring]
  calc
    (Real.pi ^ 2 / 400) ^ pfPower m * (m : ℝ) ^ 3 * (pfPower m : ℝ) ^ 2
        ≤ Real.exp (-((1 / 2 : ℝ) * Real.log (m : ℝ))) *
            (16 * ((1 / 2 : ℝ) * Real.log (m : ℝ)) ^ 2) :=
          mul_le_mul hprod hr_sq (sq_nonneg _) (Real.exp_pos _).le
    _ = 16 * (((1 / 2 : ℝ) * Real.log (m : ℝ)) ^ 2 *
          Real.exp (-((1 / 2 : ℝ) * Real.log (m : ℝ)))) := by ring

/-! ### 5. Combined Base-Cell Moment Ratio Asymptotics -/

private lemma sqrt_pfPower_le_sq {m : ℕ} (hm : 2 ≤ m) :
    Real.sqrt (pfPower m : ℝ) ≤ (pfPower m : ℝ) ^ 2 ∧
      Real.sqrt (pfPower m : ℝ) ^ 3 ≤ (pfPower m : ℝ) ^ 2 := by
  have hr1 : (1 : ℝ) ≤ (pfPower m : ℝ) := by exact_mod_cast one_le_pfPower hm
  have hsr_ge1 : 1 ≤ Real.sqrt (pfPower m : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr1
  have hr3_le_r4 : (pfPower m : ℝ) ^ 3 ≤ (pfPower m : ℝ) ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_left hr1 (pow_nonneg (by positivity : (0 : ℝ) ≤ pfPower m) 3)
    linarith [show (pfPower m : ℝ) ^ 3 * 1 = (pfPower m : ℝ) ^ 3 by ring,
      show (pfPower m : ℝ) ^ 3 * (pfPower m : ℝ) = (pfPower m : ℝ) ^ 4 by ring]
  have hsr3 : Real.sqrt (pfPower m : ℝ) ^ 3 ≤ (pfPower m : ℝ) ^ 2 := by
    have hsq : (Real.sqrt (pfPower m : ℝ) ^ 3) ^ 2 ≤ ((pfPower m : ℝ) ^ 2) ^ 2 := by
      calc
        (Real.sqrt (pfPower m : ℝ) ^ 3) ^ 2 = (Real.sqrt (pfPower m : ℝ) ^ 2) ^ 3 := by ring
        _ = (pfPower m : ℝ) ^ 3 := by rw [Real.sq_sqrt (by positivity)]
        _ ≤ (pfPower m : ℝ) ^ 4 := hr3_le_r4
        _ = ((pfPower m : ℝ) ^ 2) ^ 2 := by ring
    nlinarith [pow_nonneg (Real.sqrt_nonneg (pfPower m : ℝ)) 3, sq_nonneg (pfPower m : ℝ)]
  refine ⟨?_, hsr3⟩
  nlinarith [pow_nonneg (Real.sqrt_nonneg (pfPower m : ℝ)) 2]

private lemma error_terms_le_peak_scales {m : ℕ} (hm : 3 ≤ m)
    (htr : (6 / 25 : ℝ) ^ pfPower m * (m : ℝ) * (pfPower m : ℝ) ^ 2 ≤ 1 / 16000)
    (htl : (Real.pi ^ 2 / 400) ^ pfPower m * (m : ℝ) ^ 3 * (pfPower m : ℝ) ^ 2 ≤ 1 / 1000) :
    (40 / (m : ℝ)) * Real.exp 1 * ((m : ℝ) ^ pfPower m * (6 / 25 : ℝ) ^ pfPower m) ≤
      Real.exp 1 * ((m : ℝ) ^ pfPower m / ((m : ℝ) * Real.sqrt (pfPower m : ℝ))) ∧
    (3 * Real.pi) * Real.exp 1 * ((m : ℝ) ^ pfPower m * (Real.pi ^ 2 / 400) ^ pfPower m) ≤
      Real.exp 1 * ((m : ℝ) ^ pfPower m / ((m : ℝ) * Real.sqrt (pfPower m : ℝ))) ∧
    (800 / (m : ℝ) ^ 2) * Real.exp 1 * ((m : ℝ) ^ pfPower m * (6 / 25 : ℝ) ^ pfPower m) ≤
      ((m : ℝ) ^ pfPower m / ((m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3)) / pfFreq m ∧
    (6 * Real.pi ^ 2) * Real.exp 1 * ((m : ℝ) ^ pfPower m * (Real.pi ^ 2 / 400) ^ pfPower m) ≤
      ((m : ℝ) ^ pfPower m / ((m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3)) / pfFreq m ∧
    (16000 / (m : ℝ) ^ 3) * Real.exp 1 * ((m : ℝ) ^ pfPower m * (6 / 25 : ℝ) ^ pfPower m) ≤
      Real.exp 1 * ((m : ℝ) ^ pfPower m / ((m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3)) ∧
    (12 * Real.pi ^ 3) * Real.exp 1 * ((m : ℝ) ^ pfPower m * (Real.pi ^ 2 / 400) ^ pfPower m) ≤
      Real.exp 1 * ((m : ℝ) ^ pfPower m / ((m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hω_pos : 0 < pfFreq m := pfFreq_pos (by omega)
  have hω_pi : pfFreq m ≤ Real.pi :=
    (pfFreq_bounds_of_three_le hm).2.trans (div_le_self Real.pi_pos.le (one_lt_log_nat hm).le)
  have hsr_pos : 0 < Real.sqrt (pfPower m : ℝ) := by
    have : (1 : ℝ) ≤ (pfPower m : ℝ) := by exact_mod_cast one_le_pfPower (m := m) (by omega)
    positivity
  obtain ⟨hsr1, hsr3⟩ := sqrt_pfPower_le_sq (m := m) (by omega)
  have hexp3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hpi4 : Real.pi ≤ 4 := le_of_lt (lt_trans Real.pi_lt_d2 (by norm_num))
  have htr_3 : (6 / 25 : ℝ) ^ pfPower m * Real.sqrt (pfPower m : ℝ) ^ 3 ≤ 1 / 16000 := by
    have h1 := mul_le_mul_of_nonneg_left hsr3 (show 0 ≤ (6 / 25 : ℝ) ^ pfPower m by positivity)
    have h2 : (6 / 25 : ℝ) ^ pfPower m * (pfPower m : ℝ) ^ 2 ≤
        (6 / 25 : ℝ) ^ pfPower m * (m : ℝ) * (pfPower m : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hm1
        (show 0 ≤ (6 / 25 : ℝ) ^ pfPower m * (pfPower m : ℝ) ^ 2 by positivity)
      linarith
    exact (h1.trans h2).trans htr
  have htr_1 : (6 / 25 : ℝ) ^ pfPower m * Real.sqrt (pfPower m : ℝ) ≤ 1 / 16000 := by
    have h1 := mul_le_mul_of_nonneg_left hsr1 (show 0 ≤ (6 / 25 : ℝ) ^ pfPower m by positivity)
    have h2 : (6 / 25 : ℝ) ^ pfPower m * (pfPower m : ℝ) ^ 2 ≤
        (6 / 25 : ℝ) ^ pfPower m * (m : ℝ) * (pfPower m : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hm1
        (show 0 ≤ (6 / 25 : ℝ) ^ pfPower m * (pfPower m : ℝ) ^ 2 by positivity)
      linarith
    exact (h1.trans h2).trans htr
  have htl_3 :
      (Real.pi ^ 2 / 400) ^ pfPower m * (m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3 ≤ 1 / 1000 :=
    (mul_le_mul_of_nonneg_left hsr3 (by positivity)).trans htl
  have htl_1 :
      (Real.pi ^ 2 / 400) ^ pfPower m * (m : ℝ) * Real.sqrt (pfPower m : ℝ) ≤ 1 / 1000 := by
    have hm_le_m3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by nlinarith [sq_nonneg (m : ℝ)]
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm_le_m3
        (show 0 ≤ (Real.pi ^ 2 / 400) ^ pfPower m by positivity))
      (Real.sqrt_nonneg (pfPower m : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hsr1
      (show 0 ≤ (Real.pi ^ 2 / 400) ^ pfPower m * (m : ℝ) ^ 3 by positivity)
    exact (h1.trans h2).trans htl
  set S₀ : ℝ := (m : ℝ) ^ pfPower m / ((m : ℝ) * Real.sqrt (pfPower m : ℝ))
  set S₂ : ℝ := (m : ℝ) ^ pfPower m / ((m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3)
  have hS₀_pos : 0 < S₀ := by positivity
  have hS₂_pos : 0 < S₂ := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hid : (40 / (m : ℝ)) * Real.exp 1 * ((m : ℝ) ^ pfPower m * (6 / 25 : ℝ) ^ pfPower m) =
        (Real.exp 1 * S₀) * (40 * ((6 / 25 : ℝ) ^ pfPower m * Real.sqrt (pfPower m : ℝ))) := by
      simp only [S₀]; field_simp [hm_pos.ne', hsr_pos.ne']
    rw [hid]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  · have hid :
        (3 * Real.pi) * Real.exp 1 * ((m : ℝ) ^ pfPower m * (Real.pi ^ 2 / 400) ^ pfPower m) =
          (Real.exp 1 * S₀) * (3 * Real.pi *
            ((Real.pi ^ 2 / 400) ^ pfPower m * (m : ℝ) * Real.sqrt (pfPower m : ℝ))) := by
      simp only [S₀]; field_simp [hm_pos.ne', hsr_pos.ne']
    rw [hid]
    have hfac : 3 * Real.pi *
        ((Real.pi ^ 2 / 400) ^ pfPower m * (m : ℝ) * Real.sqrt (pfPower m : ℝ)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left htl_1 (show 0 ≤ 3 * Real.pi by positivity)
      linarith
    exact mul_le_of_le_one_right (by positivity) hfac
  · have hid : (800 / (m : ℝ) ^ 2) * Real.exp 1 * ((m : ℝ) ^ pfPower m * (6 / 25 : ℝ) ^ pfPower m) =
        (S₂ / pfFreq m) * ((800 * Real.exp 1 * pfFreq m) *
          ((6 / 25 : ℝ) ^ pfPower m * (m : ℝ) * Real.sqrt (pfPower m : ℝ) ^ 3)) := by
      simp only [S₂]; field_simp [hm_pos.ne', hω_pos.ne', hsr_pos.ne']
    rw [hid]
    have hcoef : 800 * Real.exp 1 * pfFreq m ≤ 16000 := by nlinarith [Real.exp_pos 1]
    have htr_m3 :
        (6 / 25 : ℝ) ^ pfPower m * (m : ℝ) * Real.sqrt (pfPower m : ℝ) ^ 3 ≤ 1 / 16000 :=
      (mul_le_mul_of_nonneg_left hsr3 (by positivity)).trans htr
    have hfac : (800 * Real.exp 1 * pfFreq m) *
        ((6 / 25 : ℝ) ^ pfPower m * (m : ℝ) * Real.sqrt (pfPower m : ℝ) ^ 3) ≤ 1 := by
      have := mul_le_mul hcoef htr_m3 (by positivity) (by norm_num)
      linarith
    exact mul_le_of_le_one_right (by positivity) hfac
  · have hid :
        (6 * Real.pi ^ 2) * Real.exp 1 *
            ((m : ℝ) ^ pfPower m * (Real.pi ^ 2 / 400) ^ pfPower m) =
          (S₂ / pfFreq m) * ((6 * Real.pi ^ 2 * Real.exp 1 * pfFreq m) *
            ((Real.pi ^ 2 / 400) ^ pfPower m * (m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3)) := by
      simp only [S₂]; field_simp [hm_pos.ne', hω_pos.ne', hsr_pos.ne']
    rw [hid]
    have hpi2_exp : 6 * Real.pi ^ 2 * Real.exp 1 ≤ 180 := by
      have hpi2 : Real.pi ^ 2 ≤ 10 := by have := Real.pi_lt_d2; nlinarith [Real.pi_pos]
      nlinarith [Real.exp_pos 1]
    have hcoef : 6 * Real.pi ^ 2 * Real.exp 1 * pfFreq m ≤ 1000 := by nlinarith [hω_pos]
    have hfac : (6 * Real.pi ^ 2 * Real.exp 1 * pfFreq m) *
        ((Real.pi ^ 2 / 400) ^ pfPower m * (m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3) ≤ 1 := by
      have := mul_le_mul hcoef htl_3 (by positivity) (by norm_num)
      linarith
    exact mul_le_of_le_one_right (by positivity) hfac
  · have hid :
        (16000 / (m : ℝ) ^ 3) * Real.exp 1 * ((m : ℝ) ^ pfPower m * (6 / 25 : ℝ) ^ pfPower m) =
          (Real.exp 1 * S₂) *
            (16000 * ((6 / 25 : ℝ) ^ pfPower m * Real.sqrt (pfPower m : ℝ) ^ 3)) := by
      simp only [S₂]; field_simp [hm_pos.ne', hsr_pos.ne']
    rw [hid]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  · have hid :
        (12 * Real.pi ^ 3) * Real.exp 1 *
            ((m : ℝ) ^ pfPower m * (Real.pi ^ 2 / 400) ^ pfPower m) =
          (Real.exp 1 * S₂) * ((12 * Real.pi ^ 3) *
            ((Real.pi ^ 2 / 400) ^ pfPower m * (m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3)) := by
      simp only [S₂]; field_simp [hm_pos.ne', hsr_pos.ne']
    rw [hid]
    have h12pi3 : 12 * Real.pi ^ 3 ≤ 1000 := by nlinarith [Real.pi_pos, sq_nonneg Real.pi]
    have hfac : (12 * Real.pi ^ 3) *
        ((Real.pi ^ 2 / 400) ^ pfPower m * (m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3) ≤ 1 := by
      have := mul_le_mul h12pi3 htl_3 (by positivity) (by norm_num)
      linarith
    exact mul_le_of_le_one_right (by positivity) hfac

private lemma eventually_baseCell_unnorm_bounds :
    ∀ᶠ m : ℕ in Filter.atTop,
      Real.exp (-3) * ((m : ℝ) ^ pfPower m / ((m : ℝ) * Real.sqrt (pfPower m : ℝ))) ≤
        baseCellMassInt m ∧
      baseCellMassInt m ≤
        44 * Real.exp 1 * ((m : ℝ) ^ pfPower m / ((m : ℝ) * Real.sqrt (pfPower m : ℝ))) ∧
      |baseCellMom1Int m| ≤
        6562 * ((m : ℝ) ^ pfPower m /
          (pfFreq m * (m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3)) ∧
      Real.exp (-3) * ((m : ℝ) ^ pfPower m / ((m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3)) ≤
        baseCellMom2Int m ∧
      baseCellMom2Int m ≤
        3282 * Real.exp 1 *
          ((m : ℝ) ^ pfPower m / ((m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3)) := by
  filter_upwards [eventually_ge_atTop 20, eventually_twenty_div_lt_pfFreq,
    tendsto_transition_factor.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16000)),
    tendsto_tail_factor.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000))]
    with m hm20 hω htr_small htail_small
  have hm3 : 3 ≤ m := by omega
  have hω_pi : pfFreq m < Real.pi :=
    lt_of_le_of_lt (pfFreq_bounds_of_three_le hm3).2
      (div_lt_self Real.pi_pos (one_lt_log_nat hm3))
  obtain ⟨htr0_S₀, htl0_S₀, htr1_S₂, htl1_S₂, htr2_S₂, htl2_S₂⟩ :=
    error_terms_le_peak_scales hm3 htr_small.le htail_small.le
  obtain ⟨hp0_lo, hp0_hi⟩ := baseCell_peak_mass_bounds hm20 hω
  have hp1_abs := baseCell_peak_mom1_abs_le hm20 hω
  obtain ⟨hp2_lo, hp2_hi⟩ := baseCell_peak_mom2_bounds hm20 hω
  obtain ⟨htr0_nonneg, htr0_hi, htr1_abs, htr2_nonneg, htr2_hi⟩ :=
    baseCell_transition_bounds hm20 hω
  obtain ⟨htl0_nonneg, htl0_hi, htl1_abs, htl2_nonneg, htl2_hi⟩ :=
    baseCell_tail_bounds hm20 hω
  rw [baseCellMassInt_def, baseCellMom1Int_def, baseCellMom2Int_def,
    baseCell_setIntegral_split (m := m) (by omega) hω hω_pi (by fun_prop),
    baseCell_setIntegral_split (m := m) (by omega) hω hω_pi (by fun_prop),
    baseCell_setIntegral_split (m := m) (by omega) hω hω_pi (by fun_prop)]
  refine ⟨by linarith, by linarith [htr0_hi.trans htr0_S₀, htl0_hi.trans htl0_S₀], ?_,
    by linarith, by linarith [htr2_hi.trans htr2_S₂, htl2_hi.trans htl2_S₂]⟩
  have htri :
      |(∫ x in baseCellPeakSet m, x * Real.exp (-x / pfFreq m) * poweredFejerKernel m x) +
        ((∫ x in baseCellTransitionSet m, x * Real.exp (-x / pfFreq m) * poweredFejerKernel m x) +
          (∫ x in baseCellTailSet m, x * Real.exp (-x / pfFreq m) * poweredFejerKernel m x))| ≤
        |(∫ x in baseCellPeakSet m, x * Real.exp (-x / pfFreq m) * poweredFejerKernel m x)| +
          (|(∫ x in baseCellTransitionSet m,
              x * Real.exp (-x / pfFreq m) * poweredFejerKernel m x)| +
            |(∫ x in baseCellTailSet m,
              x * Real.exp (-x / pfFreq m) * poweredFejerKernel m x)|) :=
    (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
  have hdiv_eq :
      ((m : ℝ) ^ pfPower m / ((m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3)) / pfFreq m =
        (m : ℝ) ^ pfPower m / (pfFreq m * (m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3) := by
    ring
  rw [hdiv_eq] at htr1_S₂ htl1_S₂
  linarith [htr1_abs.trans htr1_S₂, htl1_abs.trans htl1_S₂]

/-- Eventual positivity of the shifted base-cell mass integral, `O(log m / m²)` mean deviation
bound, and `Θ(log m / m²)` variance ratio bounds (`\label{thm:base_var}`). -/
theorem exists_baseCell_moment_ratio_bounds :
    ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ 0 < C ∧ ∀ᶠ m : ℕ in Filter.atTop,
      0 < baseCellMassInt m ∧
      |(baseCellMom1Int m / (pfFreq m * baseCellMassInt m))| ≤
        C * (Real.log (m : ℝ) / (m : ℝ) ^ 2) ∧
      c₁ * (Real.log (m : ℝ) / (m : ℝ) ^ 2) ≤
        baseCellMom2Int m / ((pfFreq m) ^ 2 * baseCellMassInt m) -
          (baseCellMom1Int m / (pfFreq m * baseCellMassInt m)) ^ 2 ∧
      baseCellMom2Int m / ((pfFreq m) ^ 2 * baseCellMassInt m) -
          (baseCellMom1Int m / (pfFreq m * baseCellMassInt m)) ^ 2 ≤
        c₂ * (Real.log (m : ℝ) / (m : ℝ) ^ 2) := by
  let aLo : ℝ := Real.exp (-3)
  let aHi : ℝ := 44 * Real.exp 1
  let bHi : ℝ := 6562
  let dLo : ℝ := Real.exp (-3)
  let dHi : ℝ := 3282 * Real.exp 1
  let C : ℝ := bHi / (4 * aLo)
  let c₁ : ℝ := dLo / (4 * Real.pi ^ 2 * aHi)
  let c₂ : ℝ := dHi / (4 * aLo) + 1
  have haLo_pos : 0 < aLo := Real.exp_pos _
  have haHi_pos : 0 < aHi := by dsimp only [aHi]; positivity
  have hdLo_pos : 0 < dLo := Real.exp_pos _
  have hC_pos : 0 < C := by dsimp only [C, bHi]; positivity
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc₁_lt_c₂ : c₁ < c₂ := by
    have haLo_lt_aHi : aLo < aHi := by
      have : Real.exp (-3) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      dsimp only [aLo, aHi]; linarith
    have hdLo_lt_dHi : dLo < dHi := by
      have : Real.exp (-3) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      dsimp only [dLo, dHi]; linarith
    have hpi : 1 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hstep1 : dLo / (4 * Real.pi ^ 2 * aHi) ≤ dLo / (4 * aLo) :=
      div_le_div_of_nonneg_left hdLo_pos.le (by positivity) (by nlinarith)
    have hstep2 : dLo / (4 * aLo) < dHi / (4 * aLo) :=
      div_lt_div_of_pos_right hdLo_lt_dHi (by positivity)
    dsimp only [c₁, c₂]; linarith
  refine ⟨c₁, c₂, C, hc₁_pos, hc₁_lt_c₂, hC_pos, ?_⟩
  have h_log_sq :
      Filter.Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ) ^ 2) Filter.atTop (nhds 0) := by
    have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simp only [Function.comp_def, one_mul, add_zero, pow_one] at h1
    have h2 : Filter.Tendsto (fun m : ℕ ↦ (Real.log (m : ℝ) / (m : ℝ)) * (1 / (m : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using h1.mul tendsto_one_div_atTop_nhds_zero_nat
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m _
    ring
  filter_upwards [eventually_ge_atTop 3, eventually_baseCell_unnorm_bounds,
    h_log_sq.eventually (gt_mem_nhds (div_pos hc₁_pos (sq_pos_of_pos hC_pos)))]
    with m hm3 hunn hlog_small
  obtain ⟨hmass_lo, hmass_hi, hmom1_abs, hmom2_lo, hmom2_hi⟩ := hunn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hω_pos : 0 < pfFreq m := pfFreq_pos (by omega)
  have hsr_pos : 0 < Real.sqrt (pfPower m : ℝ) := by
    have : (1 : ℝ) ≤ (pfPower m : ℝ) := by exact_mod_cast one_le_pfPower (m := m) (by omega)
    positivity
  set S₀ : ℝ := (m : ℝ) ^ pfPower m / ((m : ℝ) * Real.sqrt (pfPower m : ℝ))
  set S₂ : ℝ := (m : ℝ) ^ pfPower m / ((m : ℝ) ^ 3 * Real.sqrt (pfPower m : ℝ) ^ 3)
  have hS₀_pos : 0 < S₀ := by positivity
  have hS₂_pos : 0 < S₂ := by positivity
  have hmass_pos : 0 < baseCellMassInt m := lt_of_lt_of_le (by positivity) hmass_lo
  have hsr_cube :
      Real.sqrt (pfPower m : ℝ) ^ 3 = (pfPower m : ℝ) * Real.sqrt (pfPower m : ℝ) := by
    calc
      Real.sqrt (pfPower m : ℝ) ^ 3 =
          Real.sqrt (pfPower m : ℝ) ^ 2 * Real.sqrt (pfPower m : ℝ) := by ring
      _ = (pfPower m : ℝ) * Real.sqrt (pfPower m : ℝ) := by rw [Real.sq_sqrt (by positivity)]
  have hS₂_div_S₀ : S₂ / S₀ = 1 / ((m : ℝ) ^ 2 * (pfPower m : ℝ)) := by
    have hpow_ne : (m : ℝ) ^ pfPower m ≠ 0 := by positivity
    simp only [S₂, S₀, hsr_cube]
    field_simp [hm_pos.ne', hsr_pos.ne', hpow_ne]
  have hS_ratio :
      (S₂ / S₀) / (pfFreq m) ^ 2 = 1 / ((pfFreq m) ^ 2 * (m : ℝ) ^ 2 * (pfPower m : ℝ)) := by
    rw [hS₂_div_S₀]; ring
  obtain ⟨hscale_lo, hscale_hi⟩ := baseCell_scale_ratio_bounds hm3
  have hlog_nonneg : 0 ≤ Real.log (m : ℝ) / (m : ℝ) ^ 2 := by
    have : 1 < Real.log (m : ℝ) := one_lt_log_nat hm3
    positivity
  have hmom1_S₂ : |baseCellMom1Int m| ≤ bHi * (S₂ / pfFreq m) := by
    dsimp only [bHi, S₂]
    convert hmom1_abs using 2
    ring
  have hratio1 :
      |(baseCellMom1Int m / (pfFreq m * baseCellMassInt m))| ≤
        C * (Real.log (m : ℝ) / (m : ℝ) ^ 2) := by
    rw [abs_div, abs_of_pos (mul_pos hω_pos hmass_pos)]
    calc
      |baseCellMom1Int m| / (pfFreq m * baseCellMassInt m)
          ≤ (bHi * (S₂ / pfFreq m)) / (pfFreq m * (aLo * S₀)) :=
            div_le_div₀ (by positivity) hmom1_S₂ (by positivity)
              (mul_le_mul_of_nonneg_left hmass_lo hω_pos.le)
      _ = (bHi / aLo) * ((S₂ / S₀) / (pfFreq m) ^ 2) := by ring
      _ ≤ (bHi / aLo) * ((1 / 4) * (Real.log (m : ℝ) / (m : ℝ) ^ 2)) := by
            rw [hS_ratio]; exact mul_le_mul_of_nonneg_left hscale_hi (by positivity)
      _ = C * (Real.log (m : ℝ) / (m : ℝ) ^ 2) := by dsimp only [C]; ring
  have hratio2_lo :
      2 * c₁ * (Real.log (m : ℝ) / (m : ℝ) ^ 2) ≤
        baseCellMom2Int m / ((pfFreq m) ^ 2 * baseCellMassInt m) := by
    calc
      2 * c₁ * (Real.log (m : ℝ) / (m : ℝ) ^ 2)
          = (dLo / aHi) * ((1 / (2 * Real.pi ^ 2)) * (Real.log (m : ℝ) / (m : ℝ) ^ 2)) := by
            dsimp only [c₁]; ring
      _ ≤ (dLo / aHi) * ((S₂ / S₀) / (pfFreq m) ^ 2) := by
            rw [hS_ratio]; exact mul_le_mul_of_nonneg_left hscale_lo (by positivity)
      _ = (dLo * S₂) / ((pfFreq m) ^ 2 * (aHi * S₀)) := by ring
      _ ≤ baseCellMom2Int m / ((pfFreq m) ^ 2 * baseCellMassInt m) :=
            div_le_div₀ ((mul_nonneg hdLo_pos.le hS₂_pos.le).trans hmom2_lo) hmom2_lo
              (mul_pos (sq_pos_of_pos hω_pos) hmass_pos)
              (mul_le_mul_of_nonneg_left hmass_hi (sq_nonneg _))
  have hratio2_hi :
      baseCellMom2Int m / ((pfFreq m) ^ 2 * baseCellMassInt m) ≤
        c₂ * (Real.log (m : ℝ) / (m : ℝ) ^ 2) := by
    calc
      baseCellMom2Int m / ((pfFreq m) ^ 2 * baseCellMassInt m)
          ≤ (dHi * S₂) / ((pfFreq m) ^ 2 * (aLo * S₀)) :=
            div_le_div₀ (by positivity) hmom2_hi (by positivity)
              (mul_le_mul_of_nonneg_left hmass_lo (sq_nonneg _))
      _ = (dHi / (4 * aLo)) * (4 * ((S₂ / S₀) / (pfFreq m) ^ 2)) := by ring
      _ ≤ (dHi / (4 * aLo)) * (Real.log (m : ℝ) / (m : ℝ) ^ 2) := by
            rw [hS_ratio]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ c₂ * (Real.log (m : ℝ) / (m : ℝ) ^ 2) := by
            dsimp only [c₂]
            linarith [show (dHi / (4 * aLo) + 1) * (Real.log (m : ℝ) / (m : ℝ) ^ 2) =
              (dHi / (4 * aLo)) * (Real.log (m : ℝ) / (m : ℝ) ^ 2) +
                (Real.log (m : ℝ) / (m : ℝ) ^ 2) by ring]
  have hsq1 :
      (baseCellMom1Int m / (pfFreq m * baseCellMassInt m)) ^ 2 ≤
        c₁ * (Real.log (m : ℝ) / (m : ℝ) ^ 2) := by
    have hmul := mul_lt_mul_of_pos_left hlog_small (sq_pos_of_pos hC_pos)
    have hcancel : C ^ 2 * (c₁ / C ^ 2) = c₁ := by field_simp [hC_pos.ne']
    calc
      (baseCellMom1Int m / (pfFreq m * baseCellMassInt m)) ^ 2
          = |(baseCellMom1Int m / (pfFreq m * baseCellMassInt m))| ^ 2 := (sq_abs _).symm
      _ ≤ (C * (Real.log (m : ℝ) / (m : ℝ) ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hratio1 2
      _ = (C ^ 2 * (Real.log (m : ℝ) / (m : ℝ) ^ 2)) * (Real.log (m : ℝ) / (m : ℝ) ^ 2) := by ring
      _ ≤ c₁ * (Real.log (m : ℝ) / (m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) hlog_nonneg
  exact ⟨hmass_pos, hratio1, by linarith,
    by linarith [sq_nonneg (baseCellMom1Int m / (pfFreq m * baseCellMassInt m))]⟩

end Papers.arxiv_2604_26304
