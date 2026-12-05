/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Paula Cambeses-Franco,
   "Second order periodic boundary value problems with reflection and piecewise constant
   arguments", arXiv:2601.13291 (v1), https://arxiv.org/abs/2601.13291. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13291.EigenvalueSign

import Papers.arxiv_2601_13291.GreensGmKernel
import Papers.arxiv_2601_13291.GreensGmProps
import Papers.arxiv_2601_13291.SignRegion
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Shifted Dirichlet Eigenvalues, Corollary `\ref{coltmenor}`, and Theorem `\ref{teoautovalor}`

Formalizes the shifted Dirichlet eigenvalue analysis (`(znoentero)` / `(zentero)` for
`s₀ ∈ [0, T]`) and `H_{m, M}` positivity characterizations from Section 6 (`L921–1048`,
`L1264–1313`) of Cabada–Cambeses-Franco (`arXiv:2601.13291v1`) under standard Lean axioms:

* **Small-period eigenvalue & Corollary `\ref{coltmenor}`**:
  `greensHmm_pos_iff_lt_firstDirichletEigenFullSmall` and `coltmenor_repaired` for `0 < T ≤ 1`
  and `0 ≤ m < (π / (2 T))²`.
* **Remark Conjecture**: `ConjecturePosRegionDirichletEigen`.
* **Unguarded counterexample**: `teoautovalor_unguarded_counterexample` at `T = 1`,
  `m = (7 π / 4)²`, `M = 0` showing that `m < (π / (2 T))²` is necessary in Theorem
  `\ref{teoautovalor}`.
* **Sharp repaired theorem**: `teoautovalor_repaired` for `0 < T ≤ 1` and `0 ≤ m < (π / (2 T))²`,
  showing that `firstDirichletEigenFullSmall T m` is the minimal positive eigenvalue across all
  shifts `s₀ ∈ [0, T]` and `H_{m, M} > 0` on `I × I` iff `-m < M ∧ M < lam1`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Papers.arxiv_2601_13291

private lemma sqrt_mul_lt_pi_div_two {T m : ℝ} (hT : 0 < T)
    (hm : m < (Real.pi / (2 * T)) ^ 2) : Real.sqrt m * T < Real.pi / 2 := by
  have h1 := (Real.sqrt_lt' (by positivity)).mpr hm
  calc
    Real.sqrt m * T < Real.pi / (2 * T) * T := mul_lt_mul_of_pos_right h1 hT
    _ = Real.pi / 2 := by field_simp [hT.ne']

private lemma cos_lt_one_of_mem_Ioo_pi_div_two {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2) :
    Real.cos x < 1 := by
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (lt_trans hxpi (half_lt_self Real.pi_pos))
  have hcos_nn : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hxpi.le⟩
  have hsq : Real.cos x ^ 2 < 1 := by nlinarith [Real.cos_sq_add_sin_sq x]
  nlinarith

private lemma greensHmm_pos_iff_zero_m {T M : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) (hM_pos : 0 < M) :
    (∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmm T 0 M t s) ↔ M < 2 / T ^ 2 := by
  rw [greensHmm_of_zero_small rfl hM_pos.ne' hT0 hT1]
  constructor
  · intro hpos
    have hTT := hpos T (mem_symInterval_iff.mpr ⟨by linarith, le_rfl⟩)
      T (mem_symInterval_iff.mpr ⟨by linarith, le_rfl⟩)
    rw [greensHmmZeroSmall_def] at hTT
    split_ifs at hTT <;> try linarith
    have h1 : 1 / (2 * M * T) + 0 - 0 - (T ^ 2 + 2 * T * T) / (4 * T) + T * T / (2 * T) =
        (2 - M * T ^ 2) / (4 * M * T) := by
      field_simp [hM_pos.ne', hT0.ne']; ring
    have h2 : 0 < (2 - M * T ^ 2) / (4 * M * T) := by linarith
    have hnum : 0 < 2 - M * T ^ 2 := (div_pos_iff_of_pos_right (by positivity)).mp h2
    exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
  · intro hM_lt t ht s hs
    rw [mem_symInterval_iff] at ht hs
    have hMT2 : M * T ^ 2 < 2 := (lt_div_iff₀ (by positivity)).mp hM_lt
    have hbase : T / 4 < 1 / (2 * M * T) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [hT0]
    have hquad_ge : ∀ a b : ℝ, -T ≤ a → a ≤ T → -T ≤ b → b ≤ a →
        0 ≤ T ^ 2 - a ^ 2 + 2 * a * b + 2 * a * T := by
      intro a b ha1 ha2 hb1 hba
      rcases le_total 0 a with ha0 | ha0
      · have : a * (-T) ≤ a * b := mul_le_mul_of_nonneg_left hb1 ha0
        nlinarith [mul_le_mul_of_nonneg_left ha2 ha0]
      · have : a * a ≤ a * b := mul_le_mul_of_nonpos_left hba ha0
        nlinarith [mul_nonpos_of_nonpos_of_nonneg ha0 (by linarith : 0 ≤ T - a)]
    rw [greensHmmZeroSmall_def]
    have hg_ge : -(T / 4) ≤
        (if s < t then t - s else 0) - (if s < 0 then -s else 0) -
          (t ^ 2 + 2 * t * T) / (4 * T) + t * s / (2 * T) := by
      split_ifs with hst hs0
      · have h1 : (t - s) - (-s) - (t ^ 2 + 2 * t * T) / (4 * T) + t * s / (2 * T) + T / 4 =
            (T ^ 2 - t ^ 2 + 2 * t * s + 2 * t * T) / (4 * T) := by
          field_simp [hT0.ne']
          ring
        have hq := hquad_ge t s ht.1 ht.2 hs.1 hst.le
        linarith [div_nonneg hq (by positivity : (0 : ℝ) ≤ 4 * T)]
      · have h1 : (t - s) - 0 - (t ^ 2 + 2 * t * T) / (4 * T) + t * s / (2 * T) + T / 4 =
            ((T - t) * (t + T - 2 * s) + 2 * T * (t - s)) / (4 * T) := by
          field_simp [hT0.ne']
          ring
        have hs_nn : 0 ≤ s := not_lt.mp hs0
        have ha : 0 ≤ (T - t) * (t + T - 2 * s) :=
          mul_nonneg (by linarith [ht.2]) (by linarith [hst, hs.2])
        have hb : 0 ≤ 2 * T * (t - s) := mul_nonneg (by positivity) (by linarith)
        have hnum : 0 ≤ (T - t) * (t + T - 2 * s) + 2 * T * (t - s) := add_nonneg ha hb
        linarith [div_nonneg hnum (by positivity : (0 : ℝ) ≤ 4 * T)]
      · have h1 : 0 - (-s) - (t ^ 2 + 2 * t * T) / (4 * T) + t * s / (2 * T) + T / 4 =
            ((t + T) * (T - t + 2 * s) + 2 * T * (s - t)) / (4 * T) := by
          field_simp [hT0.ne']
          ring
        have hts : t ≤ s := not_lt.mp hst
        have hnum : 0 ≤ (t + T) * (T - t + 2 * s) + 2 * T * (s - t) := by
          have ha : 0 ≤ (t + T) * (T - t + 2 * s) :=
            mul_nonneg (by linarith [ht.1]) (by linarith [ht.2, hs.1])
          have hb : 0 ≤ 2 * T * (s - t) := mul_nonneg (by positivity) (by linarith)
          linarith
        linarith [div_nonneg hnum (by positivity : (0 : ℝ) ≤ 4 * T)]
      · have h1 : 0 - 0 - (t ^ 2 + 2 * t * T) / (4 * T) + t * s / (2 * T) + T / 4 =
            (T ^ 2 - (-t) ^ 2 + 2 * (-t) * (-s) + 2 * (-t) * T) / (4 * T) := by
          field_simp [hT0.ne']
          ring
        have hts : t ≤ s := not_lt.mp hst
        have hq := hquad_ge (-t) (-s) (by linarith [ht.2]) (by linarith [ht.1])
          (by linarith [hs.2]) (by linarith)
        linarith [div_nonneg hq (by positivity : (0 : ℝ) ≤ 4 * T)]
    linarith

/-- Positivity characterization for `greensHmm` when `0 < T ≤ 1`, `0 ≤ m < (π / (2 T))²`,
`0 ≤ M`, and `0 < m + M`. -/
lemma greensHmm_pos_iff_lt_firstDirichletEigenFullSmall {T m M : ℝ}
    (hT0 : 0 < T) (hT1 : T ≤ 1) (hm0 : 0 ≤ m) (hm : m < (Real.pi / (2 * T)) ^ 2)
    (_hM0 : 0 ≤ M) (hmM : 0 < m + M) :
    (∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmm T m M t s) ↔
      M < firstDirichletEigenFullSmall T m := by
  rcases hm0.eq_or_lt with rfl | hm_pos
  · rw [firstDirichletEigenFullSmall_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]
    exact greensHmm_pos_iff_zero_m hT0 hT1 (by linarith)
  · have hnr : IsNonResonantSimp T m := isNonResonantSimp_of_pos_lt_pi_div_two_sq hT0 hm_pos hm
    rw [firstDirichletEigenFullSmall_def, ite_eq_left_iff.mpr fun h ↦ absurd hm_pos h]
    set β := Real.sqrt m
    have hβ : 0 < β := Real.sqrt_pos.mpr hm_pos
    have hβT_pos : 0 < β * T := mul_pos hβ hT0
    have hβT_lt : β * T < Real.pi / 2 := sqrt_mul_lt_pi_div_two hT0 hm
    have hcos_pos : 0 < Real.cos (β * T) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hβT_pos], hβT_lt⟩
    have hcos_lt : Real.cos (β * T) < 1 := cos_lt_one_of_mem_Ioo_pi_div_two hβT_pos hβT_lt
    have hsin_w : 0 < Real.sin (β * T) :=
      Real.sin_pos_of_pos_of_lt_pi hβT_pos (lt_trans hβT_lt (half_lt_self Real.pi_pos))
    have hden_pos : 0 < -1 + 1 / Real.cos (β * T) := by
      have : 1 < 1 / Real.cos (β * T) := (one_lt_div hcos_pos).mpr hcos_lt
      linarith
    have hratio_iff : M / (m + M) < Real.cos (β * T) ↔
        M < m / (-1 + 1 / Real.cos (β * T)) := by
      rw [div_lt_iff₀ hmM, lt_div_iff₀ hden_pos]
      constructor
      · intro h
        have h1 : M * (1 - Real.cos (β * T)) < m * Real.cos (β * T) := by linarith
        rw [show M * (-1 + 1 / Real.cos (β * T)) =
          M * (1 - Real.cos (β * T)) / Real.cos (β * T) by field_simp [hcos_pos.ne']; ring]
        exact (div_lt_iff₀ hcos_pos).mpr h1
      · intro h
        rw [show M * (-1 + 1 / Real.cos (β * T)) =
          M * (1 - Real.cos (β * T)) / Real.cos (β * T) by field_simp [hcos_pos.ne']; ring,
          div_lt_iff₀ hcos_pos] at h
        linarith
    constructor
    · intro hpos
      have hT_mem : T ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, le_rfl⟩
      have hTT := hpos T hT_mem T hT_mem
      rw [greensHmm_eq_of_le_one hT0 hT1 hnr hmM.ne' hT_mem T] at hTT
      have hfTT : foldTriangle T T = (T, T) := by
        rw [foldTriangle_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith, le_rfl⟩ h]
      have hf0T : foldTriangle 0 T = (T, 0) := by
        rw [foldTriangle_def,
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr hT0),
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith, hT0.le⟩ h]
      have hGTT : greensGm T m T T = Real.cos (β * T) / (2 * β * Real.sin (β * T)) := by
        rw [greensGm_def, ite_eq_left_iff.mpr fun h ↦ absurd hm_pos h, hfTT, greensGmTriPos_def]
        simp [β]; ring
      have hG0T : greensGm T m 0 T = 1 / (2 * β * Real.sin (β * T)) := by
        rw [greensGm_def, ite_eq_left_iff.mpr fun h ↦ absurd hm_pos h, hf0T, greensGmTriPos_def]
        simp [β]; ring
      rw [hGTT, hG0T] at hTT
      have hdiff : Real.cos (β * T) / (2 * β * Real.sin (β * T)) -
          M / (m + M) * (1 / (2 * β * Real.sin (β * T))) =
          (Real.cos (β * T) - M / (m + M)) / (2 * β * Real.sin (β * T)) := by ring
      rw [hdiff] at hTT
      exact hratio_iff.mp (sub_pos.mp ((div_pos_iff_of_pos_right (by positivity)).mp hTT))
    · intro hM_lt t ht s hs
      rw [greensHmm_eq_of_le_one hT0 hT1 hnr hmM.ne' ht s]
      have hG0s_pos : 0 < greensGm T m 0 s :=
        greensGm_pos_of_pos_lt_pi_div_two_sq hT0 hm_pos hm 0
          (mem_symInterval_iff.mpr ⟨by linarith, hT0.le⟩) s hs
      have h1 : M / (m + M) * greensGm T m 0 s < Real.cos (β * T) * greensGm T m 0 s :=
        mul_lt_mul_of_pos_right (hratio_iff.mpr hM_lt) hG0s_pos
      have h2 := greensGm_sub_cos_mul_zero_nonneg hT0 hm_pos hm t ht s hs
      linarith

/-! ### Section 3: Corollary `\ref{coltmenor}` (`L1266–1273`) & Remark Conjecture (`L1305–1313`) -/

/-- Corollary `\ref{coltmenor}` (`L1266–1273`, repaired for `0 ≤ m < (π / (2 T))²`): for
`T ∈ (0, 1]`, `0 ≤ m < (π / (2 T))²`, `0 ≤ M`, and `0 < m + M`,
`lam1 = firstDirichletEigenFullSmall T m` is the smallest positive Dirichlet eigenvalue of
`(ausim)` (`z''(t) = -m z(-t) - M z([t])`, `z(-T) = z(T) = 0`), and `H_{m, M} > 0` on `I × I` if
and only if `M < lam1`. -/
theorem coltmenor_repaired {T m M : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) (hm0 : 0 ≤ m)
    (hm : m < (Real.pi / (2 * T)) ^ 2) (hM0 : 0 ≤ M) (hmM : 0 < m + M) :
    let lam1 := firstDirichletEigenFullSmall T m
    (0 < lam1 ∧ IsDirichletEigenFull T m lam1 ∧
      ∀ μ : ℝ, 0 < μ → IsDirichletEigenFull T m μ → lam1 ≤ μ) ∧
    ((∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmm T m M t s) ↔ M < lam1) := by
  dsimp only
  exact ⟨⟨firstDirichletEigenFullSmall_pos hT0 hm0 hm,
      (isDirichletEigenFull_small_iff hT0 hT1 hm0 hm
        (firstDirichletEigenFullSmall_pos hT0 hm0 hm)).mpr rfl,
      fun μ hμ0 hμ_eig ↦
        ((isDirichletEigenFull_small_iff hT0 hT1 hm0 hm hμ0).mp hμ_eig).ge⟩,
    greensHmm_pos_iff_lt_firstDirichletEigenFullSmall hT0 hT1 hm0 hm hM0 hmM⟩

/-- Remark conjecture (`L1307–1312`): for all `T > 0`, `0 ≤ m < (π / (2 T))²`, `0 ≤ M`, and
`0 < m + M`, the Green's function `H_{m, M}` is strictly positive on `I × I` if and only if
`M < μ` for every positive Dirichlet eigenvalue `μ` of `(ausim)`
(`z''(t) = -m z(-t) - M z([t])`, `z(-T) = z(T) = 0`). -/
def ConjecturePosRegionDirichletEigen : Prop :=
  ∀ T m M : ℝ, 0 < T → 0 ≤ m → m < (Real.pi / (2 * T)) ^ 2 → 0 ≤ M → 0 < m + M →
    ((∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmm T m M t s) ↔
      ∀ μ : ℝ, 0 < μ → IsDirichletEigenFull T m μ → M < μ)

/-- Definitional unfolding of `ConjecturePosRegionDirichletEigen`. -/
lemma conjecturePosRegionDirichletEigen_def :
    ConjecturePosRegionDirichletEigen =
      (∀ T m M : ℝ, 0 < T → 0 ≤ m → m < (Real.pi / (2 * T)) ^ 2 → 0 ≤ M → 0 < m + M →
        ((∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmm T m M t s) ↔
          ∀ μ : ℝ, 0 < μ → IsDirichletEigenFull T m μ → M < μ)) := by
  rw [ConjecturePosRegionDirichletEigen]


/-! ### Shifted eigenvalue boundary cases `s₀ = T` and `s₀ = 0` -/

private lemma isDirichletEigenShift_at_T_iff {T m μ : ℝ} (_hT0 : 0 < T) (_hT1 : T ≤ 1) :
    IsDirichletEigenShift T m T μ ↔ IsDirichletEigenFull T m μ := by
  rw [isDirichletEigenShift_def, isDirichletEigenFull_def]
  have hRHS : ∀ z : ℝ → ℝ, ∀ t ∈ Ioo (-T) T,
      dirichletShiftRHS T m μ T z t = -m * z (-t) - μ * z (piecewiseArg t) := by
    intro z t ht
    by_cases hnat : ∃ n : ℕ, T = (n : ℝ)
    · rw [dirichletShiftRHS_of_nat hnat]
      split_ifs <;> try (exfalso; linarith [ht.1])
      ring_nf
    · rw [dirichletShiftRHS_of_not_nat hnat]
      dsimp only
      have hcut : min (piecewiseArg T + 1 - T - T) (-T) ≤ -T := min_le_right _ _
      split_ifs <;> try (exfalso; linarith [ht.1, hcut])
      ring_nf
  have hne : ∀ᵐ t ∂volume.restrict (symInterval T), t ∈ Ioo (-T) T := by
    filter_upwards [ae_restrict_of_ae (ae_ne_point (-T)),
      ae_restrict_of_ae (ae_ne_point T),
      ae_restrict_mem (symInterval_def T ▸ measurableSet_Icc)] with t h1 h2 ht
    rw [mem_symInterval_iff] at ht
    exact ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩
  constructor <;> rintro ⟨z, hz1, hz2, hz3, hz4, hae⟩ <;> refine ⟨z, hz1, hz2, hz3, hz4, ?_⟩
  · filter_upwards [hae, hne] with t hdt ht; rwa [hRHS z t ht] at hdt
  · filter_upwards [hae, hne] with t hdt ht; rwa [hRHS z t ht]

private lemma not_isDirichletEigenShift_at_zero {T m μ : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hm0 : 0 ≤ m) (hm : m < (Real.pi / (2 * T)) ^ 2) :
    ¬ IsDirichletEigenShift T m 0 μ := by
  rw [isDirichletEigenShift_def]
  rintro ⟨z, hz_w21, ⟨t₀, ht₀, hzt₀⟩, hzNeg, hzPos, hae⟩
  have hae_simp : ∀ᵐ t ∂volume.restrict (symInterval T), HasDerivAt (deriv z) (-m * z (-t)) t := by
    have h0 : ∃ n : ℕ, (0 : ℝ) = (n : ℝ) := ⟨0, by simp⟩
    filter_upwards [hae,
      ae_restrict_of_ae (ae_ne_point (-T)),
      ae_restrict_of_ae (ae_ne_point 0),
      ae_restrict_of_ae (ae_ne_point T),
      ae_restrict_mem (symInterval_def T ▸ measurableSet_Icc)] with t hdt h1 h0ne h2 ht
    rw [dirichletShiftRHS_of_nat h0] at hdt
    rw [mem_symInterval_iff] at ht
    have ht1 : -T < t := lt_of_le_of_ne ht.1 (Ne.symm h1)
    have ht2 : t < T := lt_of_le_of_ne ht.2 h2
    split_ifs at hdt with hlt1 hlt2
    · have hp : piecewiseArg (T + t + 0) = 0 :=
        piecewiseArg_Ioo_neg_one_one ⟨by linarith, by linarith [hT1]⟩
      rw [hp] at hdt
      exact hdt.congr_deriv (by simp [hzNeg])
    · have ht_pos : 0 < t :=
        lt_of_le_of_ne (not_lt.mp (by simpa only [neg_zero] using hlt1)) (Ne.symm h0ne)
      have hp : piecewiseArg (-T + t + 0) = 0 :=
        piecewiseArg_Ioo_neg_one_one ⟨by linarith [hT1, ht_pos], by linarith [hT1, ht2]⟩
      rw [hp] at hdt
      exact hdt.congr_deriv (by simp [hzPos])
    · exact absurd ht2 (not_lt.mpr (by linarith [hlt2]))
  rcases hm0.eq_or_lt with rfl | hm_pos
  · obtain ⟨hz_cd, hdz_ac⟩ := isW21On_iff.mp hz_w21
    have hdz0 : ∀ t ∈ Icc (-T) T, deriv z t = deriv z (-T) :=
      ac_eq_of_hasDerivAt_ae_zero (by linarith) hdz_ac (by
        rw [← symInterval_def]; filter_upwards [hae_simp] with t hdt; simpa using hdt)
    have hz_ac : AbsolutelyContinuousOnInterval z (-T) T := by
      have hc := hz_cd; rw [symInterval_def, ← uIcc_of_le (by linarith : -T ≤ T)] at hc
      exact hc.absolutelyContinuousOnInterval
    let g : ℝ → ℝ := fun t ↦ z t - deriv z (-T) * (t + T)
    have hg_ac : AbsolutelyContinuousOnInterval g (-T) T :=
      hz_ac.sub ((contDiffOn_const.mul
        (contDiffOn_id.add contDiffOn_const)).absolutelyContinuousOnInterval)
    have hg_const := ac_eq_of_hasDerivAt_ae_zero (by linarith : -T ≤ T) hg_ac (by
      rw [← symInterval_def]
      filter_upwards [ae_restrict_of_ae (ae_ne_point (-T)),
        ae_restrict_of_ae (ae_ne_point T),
        ae_restrict_mem (symInterval_def T ▸ measurableSet_Icc)] with t h1 h2 ht
      have ht_Icc : t ∈ Icc (-T) T := by rwa [← symInterval_def]
      rw [mem_symInterval_iff] at ht
      have hnhds : symInterval T ∈ 𝓝 t := by
        rw [symInterval_def]
        exact mem_of_superset (Ioo_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm h1))
          (lt_of_le_of_ne ht.2 h2)) Ioo_subset_Icc_self
      have hzd : HasDerivAt z (deriv z t) t :=
        ((hz_cd.differentiableOn one_ne_zero).differentiableAt hnhds).hasDerivAt
      rw [hdz0 t ht_Icc] at hzd
      exact (hzd.sub (((hasDerivAt_id t).add_const T).const_mul (deriv z (-T)))).congr_deriv
        (by ring))
    have hgT := hg_const T ⟨by linarith, le_rfl⟩
    dsimp only [g] at hgT; rw [hzNeg, hzPos] at hgT
    have hdz_zero : deriv z (-T) = 0 :=
      (mul_eq_zero.mp (by linarith : deriv z (-T) * (2 * T) = 0)).resolve_right (by positivity)
    have hzt := hg_const t₀ (by rwa [← symInterval_def])
    dsimp only [g] at hzt; rw [hzNeg, hdz_zero] at hzt
    exact hzt₀ (by linarith)
  · refine not_isDirichletEigenSimp_of_lt hT0 hm_pos hm ?_
    rw [isDirichletEigenSimp_iff, isDirichletEigenFull_def]
    refine ⟨z, hz_w21, ⟨t₀, ht₀, hzt₀⟩, hzNeg, hzPos, ?_⟩
    filter_upwards [hae_simp] with t hdt; simpa using hdt

/-! ### Shifted eigenvalue lower bound on `s₀ ∈ (0, T)` -/

private lemma shift_v_continuousOn {T s₀ : ℝ} (hs0 : s₀ ∈ Ioo 0 T) {z : ℝ → ℝ}
    (hz_cd : ContDiffOn ℝ 1 z (symInterval T)) (hzNeg : z (-T) = 0) (hzPos : z T = 0) :
    ContinuousOn (fun y ↦ if y ≤ s₀ then z (y + T - s₀) else z (y - T - s₀)) (Icc (-T) T) := by
  have hz_c : ContinuousOn z (Icc (-T) T) := by rw [← symInterval_def]; exact hz_cd.continuousOn
  have hle_eq : {r : ℝ | r ≤ s₀} = Iic s₀ := rfl
  refine ContinuousOn.if (fun y hy ↦ ?_) ?_ ?_
  · have hfr : frontier {r : ℝ | r ≤ s₀} = {s₀} := frontier_Iic
    have hy_eq : y = s₀ := by rw [hfr] at hy; exact hy.2
    rw [hy_eq]
    have he1 : s₀ + T - s₀ = T := by ring
    have he2 : s₀ - T - s₀ = -T := by ring
    rw [he1, he2, hzPos, hzNeg]
  · rw [hle_eq, closure_Iic]
    exact hz_c.comp (continuous_id.add continuous_const |>.sub continuous_const).continuousOn
      fun y hy ↦ ⟨by linarith [hy.1.1, hs0.2], by linarith [mem_Iic.mp hy.2]⟩
  · have hnot_le : {r : ℝ | ¬r ≤ s₀} = Ioi s₀ := by ext r; exact not_le
    rw [hnot_le, closure_Ioi]
    exact hz_c.comp (continuous_id.sub continuous_const |>.sub continuous_const).continuousOn
      fun y hy ↦ ⟨by linarith [mem_Ici.mp hy.2], by linarith [hy.1.2, hs0.1, hs0.2]⟩

private def shiftGDeriv (T m x : ℝ) (isLeft : Bool) (y : ℝ) : ℝ :=
  if isLeft then
    greensGmSmoothDerivT T m y x -
      (Real.cos (Real.sqrt |m| * (y - x)) + Real.cosh (Real.sqrt |m| * (y - x))) / 2
  else greensGmSmoothDerivT T m y x

private lemma shiftGDeriv_continuous (T m x : ℝ) (isLeft : Bool) :
    Continuous (shiftGDeriv T m x isLeft) := by
  unfold shiftGDeriv
  cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact (continuous_greensGmSmoothDerivT T m).comp (continuous_id.prodMk continuous_const)
  · exact ((continuous_greensGmSmoothDerivT T m).comp (continuous_id.prodMk continuous_const)).sub
      (by fun_prop)

private lemma shiftGDeriv_jump_at_x (T m x : ℝ) :
    shiftGDeriv T m x false x - shiftGDeriv T m x true x = 1 := by
  simp [shiftGDeriv]

private lemma shiftGDeriv_hasDerivAt_G {T m x r : ℝ} (hT0 : 0 < T)
    (hnr : IsNonResonantSimp T m) (isLeft : Bool) (hside : if isLeft then r < x else x < r) :
    HasDerivAt (fun u ↦ greensGm T m x u) (shiftGDeriv T m x isLeft r) r := by
  have hne : r ≠ x := by
    cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hside
    · exact hside.ne'
    · exact hside.ne
  have hd := greensGm_hasDerivAt_s hT0 hnr (t := x) (s := r) hne.symm
  rw [greensGm_deriv_s_eq_deriv_t] at hd
  cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hside ⊢
  · rw [greensGm_deriv_t_eq_smooth_of_gt hT0 hnr hside] at hd
    simpa [shiftGDeriv] using hd
  · rw [greensGm_deriv_t_eq_smooth_sub_of_lt hT0 hnr hside] at hd
    simpa [shiftGDeriv] using hd

private lemma shiftGDeriv_hasDerivAt {T m x r : ℝ} (hT0 : 0 < T)
    (hnr : IsNonResonantSimp T m) (isLeft : Bool) (hside : if isLeft then r < x else x < r) :
    HasDerivAt (shiftGDeriv T m x isLeft) (-m * greensGm T m x (-r)) r := by
  have hne : r ≠ x := by
    cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hside
    · exact hside.ne'
    · exact hside.ne
  have hd := greensGm_secondDeriv_s_add_mul_neg hT0 hnr (t := x) (s := r) hne
  have heq_ev : (fun σ ↦ deriv (fun u ↦ greensGm T m x u) σ) =ᶠ[𝓝 r]
      shiftGDeriv T m x isLeft := by
    cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hside ⊢
    · filter_upwards [Ioi_mem_nhds hside] with σ hσ
      rw [greensGm_deriv_s_eq_deriv_t, greensGm_deriv_t_eq_smooth_of_gt hT0 hnr hσ]
      simp [shiftGDeriv]
    · filter_upwards [Iio_mem_nhds hside] with σ hσ
      rw [greensGm_deriv_s_eq_deriv_t, greensGm_deriv_t_eq_smooth_sub_of_lt hT0 hnr hσ]
      simp [shiftGDeriv]
  exact hd.congr_of_eventuallyEq heq_ev.symm

private lemma shift_ibp_piece {T m s₀ μ : ℝ} (hT0 : 0 < T) (hnr : IsNonResonantSimp T m)
    (hs0 : s₀ ∈ Ioo 0 T) {z : ℝ → ℝ} (hz_cd : ContDiffOn ℝ 1 z (symInterval T))
    (hdz_ac : AbsolutelyContinuousOnInterval (deriv z) (-T) T)
    (hae_clean : ∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv z)
        ((if t < T - 2 * s₀ then -m * z (-t - 2 * s₀) else -m * z (-t - 2 * s₀ + 2 * T)) -
          μ * z (T - s₀)) t)
    {x p q : ℝ} (hp : -T ≤ p) (hpq : p ≤ q) (hq : q ≤ T)
    (isLeftS isLeftX : Bool)
    (hsideS : if isLeftS then q ≤ s₀ else s₀ ≤ p)
    (hsideX : if isLeftX then q ≤ x else x ≤ p) :
    let v : ℝ → ℝ := fun y ↦ if y ≤ s₀ then z (y + T - s₀) else z (y - T - s₀)
    let cShift : ℝ := if isLeftS then T - s₀ else -T - s₀
    let F : ℝ → ℝ := fun y ↦
      greensGm T m x y * deriv z (y + cShift) - shiftGDeriv T m x isLeftX y * z (y + cShift)
    (∫ y in p..q, (greensGm T m x y * (-m * v (-y) - μ * v 0) +
        m * greensGm T m x (-y) * v y)) = F q - F p := by
  intro v cShift F
  have hz_ac : AbsolutelyContinuousOnInterval z (-T) T := by
    have hc := hz_cd; rw [symInterval_def, ← uIcc_of_le (by linarith : -T ≤ T)] at hc
    exact hc.absolutelyContinuousOnInterval
  have hv_eq_Ioo : ∀ y ∈ Ioo p q, v y = z (y + cShift) := fun y hy ↦ by
    dsimp only [v, cShift]
    cases isLeftS <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsideS ⊢
    · split_ifs with hle
      · exfalso; linarith [hsideS, hy.1]
      · ring_nf
    · split_ifs with hle
      · ring_nf
      · exfalso; exact hle (hy.2.le.trans hsideS)
  have hG_ac : AbsolutelyContinuousOnInterval (fun y ↦ greensGm T m x y) p q := by
    have hgd_cont : ContinuousOn (shiftGDeriv T m x isLeftX) (uIcc p q) :=
      (shiftGDeriv_continuous T m x isLeftX).continuousOn
    have hint : IntervalIntegrable (shiftGDeriv T m x isLeftX) volume p q :=
      hgd_cont.intervalIntegrable
    have hac := (contDiffOn_const (c := greensGm T m x p)).absolutelyContinuousOnInterval.add
      (hint.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
    refine hac.congr fun y hy ↦ ?_
    rw [uIcc_of_le hpq] at hy
    have hftc : ∫ r in p..y, shiftGDeriv T m x isLeftX r =
        greensGm T m x y - greensGm T m x p := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
        ((greensGm_continuous T m).comp (continuous_const.prodMk continuous_id)
          |>.continuousOn)
        (fun r hr ↦ ?_)
        (hgd_cont.mono (by rw [uIcc_of_le hpq, uIcc_of_le hy.1]; exact Icc_subset_Icc_right hy.2)
          |>.intervalIntegrable)
      refine shiftGDeriv_hasDerivAt_G hT0 hnr isLeftX ?_
      cases isLeftX <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsideX ⊢
      · exact lt_of_le_of_lt hsideX hr.1
      · exact lt_of_lt_of_le (lt_of_lt_of_le hr.2 hy.2) hsideX
    dsimp only [Pi.add_apply]; rw [hftc]; ring
  have hgd_ac : AbsolutelyContinuousOnInterval (shiftGDeriv T m x isLeftX) p q := by
    have h2_cont : ContinuousOn (fun y ↦ -m * greensGm T m x (-y)) (uIcc p q) :=
      (continuous_const.mul ((greensGm_continuous T m).comp
        (continuous_const.prodMk continuous_neg))).continuousOn
    have hint : IntervalIntegrable (fun y ↦ -m * greensGm T m x (-y)) volume p q :=
      h2_cont.intervalIntegrable
    have hac := (contDiffOn_const (c := shiftGDeriv T m x isLeftX p))
      |>.absolutelyContinuousOnInterval.add
      (hint.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
    refine hac.congr fun y hy ↦ ?_
    rw [uIcc_of_le hpq] at hy
    have hftc : ∫ r in p..y, (-m * greensGm T m x (-r)) =
        shiftGDeriv T m x isLeftX y - shiftGDeriv T m x isLeftX p := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
        (shiftGDeriv_continuous T m x isLeftX).continuousOn
        (fun r hr ↦ ?_)
        (h2_cont.mono (by rw [uIcc_of_le hpq, uIcc_of_le hy.1]; exact Icc_subset_Icc_right hy.2)
          |>.intervalIntegrable)
      refine shiftGDeriv_hasDerivAt hT0 hnr isLeftX ?_
      cases isLeftX <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsideX ⊢
      · exact lt_of_le_of_lt hsideX hr.1
      · exact lt_of_lt_of_le (lt_of_lt_of_le hr.2 hy.2) hsideX
    dsimp only [Pi.add_apply]; rw [hftc]; ring
  have hshift_sub : uIcc (p + cShift) (q + cShift) ⊆ uIcc (-T) T := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith : -T ≤ T)]
    dsimp only [cShift]
    cases isLeftS <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsideS ⊢
    · exact Icc_subset_Icc (by linarith) (by linarith [hs0.1])
    · exact Icc_subset_Icc (by linarith [hs0.2]) (by linarith)
  have hzs_ac : AbsolutelyContinuousOnInterval (fun y ↦ z (y + cShift)) p q :=
    ac_comp_add_const hpq (hz_ac.mono hshift_sub)
  have hdzs_ac : AbsolutelyContinuousOnInterval (fun y ↦ deriv z (y + cShift)) p q :=
    ac_comp_add_const hpq (hdz_ac.mono hshift_sub)
  have hF_ac : AbsolutelyContinuousOnInterval F p q :=
    (hG_ac.mul hdzs_ac).sub (hgd_ac.mul hzs_ac)
  rw [← hF_ac.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  have h1 := (ae_restrict_iff' (by rw [symInterval_def]; exact measurableSet_Icc)).mp hae_clean
  have hadd := (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) cShift)
    |>.quasiMeasurePreserving
  filter_upwards [hadd.ae h1, ae_ne_point q] with y hdy hyq hy_mem
  rw [uIoc_of_le hpq] at hy_mem
  have hy_Ioo : y ∈ Ioo p q := ⟨hy_mem.1, lt_of_le_of_ne hy_mem.2 hyq⟩
  have hys_mem : y + cShift ∈ symInterval T := by
    have hy_u : y + cShift ∈ uIcc (p + cShift) (q + cShift) := by
      rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [hy_Ioo.1], by linarith [hy_Ioo.2]⟩
    have := hshift_sub hy_u
    rwa [uIcc_of_le (by linarith : -T ≤ T), ← symInterval_def] at this
  have hys_Ioo : y + cShift ∈ Ioo (-T) T := by
    dsimp only [cShift]
    cases isLeftS <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsideS ⊢
    · exact ⟨by linarith [hy_Ioo.1], by linarith [hq, hy_Ioo.2, hs0.1]⟩
    · exact ⟨by linarith [hp, hy_Ioo.1, hs0.2], by linarith [hy_Ioo.2]⟩
  have hnhds_z : symInterval T ∈ 𝓝 (y + cShift) := by
    rw [symInterval_def]
    exact mem_of_superset (Ioo_mem_nhds hys_Ioo.1 hys_Ioo.2) Ioo_subset_Icc_self
  have hzd : HasDerivAt (fun r ↦ z (r + cShift)) (deriv z (y + cShift)) y := by
    have hc := (((hz_cd.differentiableOn one_ne_zero).differentiableAt hnhds_z).hasDerivAt).comp
      y ((hasDerivAt_id y).add_const cShift)
    change HasDerivAt (fun r ↦ z (r + cShift)) (deriv z (y + cShift) * 1) y at hc
    exact hc.congr_deriv (by ring)
  have hdd : HasDerivAt (fun r ↦ deriv z (r + cShift)) (-m * v (-y) - μ * v 0) y := by
    have hbase := (hdy hys_mem).comp y ((hasDerivAt_id y).add_const cShift)
    change HasDerivAt (fun r ↦ deriv z (r + cShift)) _ y at hbase
    refine hbase.congr_deriv ?_
    have hv0_eq : v 0 = z (T - s₀) := by
      dsimp only [v]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs0.1.le h]; ring_nf
    rw [hv0_eq, mul_one]
    have hny_eq : (if y + cShift < T - 2 * s₀ then -m * z (-(y + cShift) - 2 * s₀)
        else -m * z (-(y + cShift) - 2 * s₀ + 2 * T)) = -m * v (-y) := by
      dsimp only [v, cShift]
      cases isLeftS <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsideS ⊢
      · have hlt' : y + (-T - s₀) < T - 2 * s₀ := by linarith [hq, hy_Ioo.2, hs0.2]
        have hny_le : -y ≤ s₀ := by linarith [hsideS, hy_Ioo.1, hs0.1]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt' h,
          ite_eq_left_iff.mpr fun h ↦ absurd hny_le h]
        ring_nf
      · split_ifs with h1' h2' h2'
        · exfalso; linarith
        · ring_nf
        · ring_nf
        · exfalso; linarith
    rw [hny_eq]
  have hG_d : HasDerivAt (fun r ↦ greensGm T m x r) (shiftGDeriv T m x isLeftX y) y := by
    refine shiftGDeriv_hasDerivAt_G hT0 hnr isLeftX ?_
    cases isLeftX <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsideX ⊢
    · exact lt_of_le_of_lt hsideX hy_Ioo.1
    · exact lt_of_lt_of_le hy_Ioo.2 hsideX
  have hgd_d : HasDerivAt (shiftGDeriv T m x isLeftX) (-m * greensGm T m x (-y)) y := by
    refine shiftGDeriv_hasDerivAt hT0 hnr isLeftX ?_
    cases isLeftX <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsideX ⊢
    · exact lt_of_le_of_lt hsideX hy_Ioo.1
    · exact lt_of_lt_of_le hy_Ioo.2 hsideX
  have hF_d := (hG_d.mul hdd).sub (hgd_d.mul hzd)
  change HasDerivAt F _ y at hF_d
  rw [hF_d.deriv, hv_eq_Ioo y hy_Ioo]; ring

private lemma shift_v_rep_Ioo {T m s₀ μ : ℝ} (hT0 : 0 < T) (hnr : IsNonResonantSimp T m)
    (_hm_pos : 0 < m) (hs0 : s₀ ∈ Ioo 0 T) {z : ℝ → ℝ}
    (hz_cd : ContDiffOn ℝ 1 z (symInterval T))
    (hdz_ac : AbsolutelyContinuousOnInterval (deriv z) (-T) T)
    (hzNeg : z (-T) = 0) (hzPos : z T = 0)
    (hae_clean : ∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv z)
        ((if t < T - 2 * s₀ then -m * z (-t - 2 * s₀) else -m * z (-t - 2 * s₀ + 2 * T)) -
          μ * z (T - s₀)) t)
    (hv_cont : ContinuousOn (fun y ↦ if y ≤ s₀ then z (y + T - s₀) else z (y - T - s₀))
      (Icc (-T) T)) :
    let v : ℝ → ℝ := fun y ↦ if y ≤ s₀ then z (y + T - s₀) else z (y - T - s₀)
    ∀ x ∈ Ioo (-T) T, x ≠ s₀ →
      v x = (deriv z (-T) - deriv z T) * greensGm T m x s₀ - (μ / m) * v 0 := by
  intro v x hx hxs
  let integrand : ℝ → ℝ := fun y ↦
    greensGm T m x y * (-m * v (-y) - μ * v 0) + m * greensGm T m x (-y) * v y
  have hcont_vneg : ContinuousOn (fun y ↦ v (-y)) (Icc (-T) T) :=
    hv_cont.comp continuous_neg.continuousOn fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hcont_G : ContinuousOn (fun y ↦ greensGm T m x y) (Icc (-T) T) :=
    ((greensGm_continuous T m).comp (continuous_const.prodMk continuous_id)).continuousOn
  have hcont_Gneg : ContinuousOn (fun y ↦ greensGm T m x (-y)) (Icc (-T) T) :=
    ((greensGm_continuous T m).comp (continuous_const.prodMk continuous_neg)).continuousOn
  have hint_all : ContinuousOn integrand (Icc (-T) T) :=
    (hcont_G.mul ((continuousOn_const.mul hcont_vneg).sub continuousOn_const)).add
      ((continuousOn_const.mul hcont_Gneg).mul hv_cont)
  have hint_val : ∫ y in (-T)..T, integrand y = -(μ / m) * v 0 := by
    have h1 : IntervalIntegrable (fun y ↦ greensGm T m x y * (-m * v (-y))) volume (-T) T :=
      (hcont_G.mul (continuousOn_const.mul hcont_vneg)).intervalIntegrable_of_Icc (by linarith)
    have h2 : IntervalIntegrable (fun y ↦ greensGm T m x y * (μ * v 0)) volume (-T) T :=
      (hcont_G.mul continuousOn_const).intervalIntegrable_of_Icc (by linarith)
    have h3 : IntervalIntegrable (fun y ↦ m * greensGm T m x (-y) * v y) volume (-T) T :=
      ((continuousOn_const.mul hcont_Gneg).mul hv_cont).intervalIntegrable_of_Icc (by linarith)
    have hsplit : (∫ y in (-T)..T, integrand y) =
        (∫ y in (-T)..T, greensGm T m x y * (-m * v (-y))) -
        (∫ y in (-T)..T, greensGm T m x y * (μ * v 0)) +
        (∫ y in (-T)..T, m * greensGm T m x (-y) * v y) := by
      have heq : integrand = fun y ↦ (greensGm T m x y * (-m * v (-y)) -
          greensGm T m x y * (μ * v 0)) + m * greensGm T m x (-y) * v y := by
        ext y; dsimp only [integrand]; ring
      rw [heq, intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2]
    have hcancel : (∫ y in (-T)..T, m * greensGm T m x (-y) * v y) =
        -(∫ y in (-T)..T, greensGm T m x y * (-m * v (-y))) := by
      have hneg := intervalIntegral.integral_comp_neg
        (f := fun y ↦ m * greensGm T m x (-y) * v y) (a := -T) (b := T)
      simp only [neg_neg] at hneg
      rw [← hneg, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ ↦ by ring
    have hmu_term : (∫ y in (-T)..T, greensGm T m x y * (μ * v 0)) = (μ / m) * v 0 := by
      rw [intervalIntegral.integral_mul_const,
        integral_greensGm_eq_inv hT0 hnr x (mem_symInterval_iff.mpr ⟨hx.1.le, hx.2.le⟩)]
      ring
    rw [hsplit, hcancel, hmu_term]; ring
  have hG_per : greensGm T m x T = greensGm T m x (-T) :=
    greensGm_periodic_s hT0 x (mem_symInterval_iff.mpr ⟨hx.1.le, hx.2.le⟩)
  have hgd_per : shiftGDeriv T m x false T = shiftGDeriv T m x true (-T) := by
    have hp := greensGm_deriv_s_periodic hT0 hnr x hx
    rw [greensGm_deriv_s_eq_deriv_t T m x T, greensGm_deriv_s_eq_deriv_t T m x (-T),
      greensGm_deriv_t_eq_smooth_of_gt hT0 hnr hx.2,
      greensGm_deriv_t_eq_smooth_sub_of_lt hT0 hnr hx.1] at hp
    simpa [shiftGDeriv] using hp
  have hadd_int : ∀ a b : ℝ, -T ≤ a → a ≤ b → b ≤ T →
      (∫ y in (-T)..T, integrand y) =
        (∫ y in (-T)..a, integrand y) + (∫ y in a..b, integrand y) +
          (∫ y in b..T, integrand y) := fun a b ha hab hb ↦ by
    have i1 : IntervalIntegrable integrand volume (-T) a :=
      (hint_all.mono (Icc_subset_Icc le_rfl (hab.trans hb))).intervalIntegrable_of_Icc ha
    have i2 : IntervalIntegrable integrand volume a b :=
      (hint_all.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
    have i3 : IntervalIntegrable integrand volume b T :=
      (hint_all.mono (Icc_subset_Icc (ha.trans hab) le_rfl)).intervalIntegrable_of_Icc hb
    rw [intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3]
  have he1 : s₀ + (T - s₀) = T := by ring
  have he2 : s₀ + (-T - s₀) = -T := by ring
  have he3 : T + (-T - s₀) = -s₀ := by ring
  have he4 : -T + (T - s₀) = -s₀ := by ring
  rcases lt_or_gt_of_ne hxs with hlt' | hgt'
  · rw [hadd_int x s₀ hx.1.le hlt'.le hs0.2.le,
      shift_ibp_piece hT0 hnr hs0 hz_cd hdz_ac hae_clean (x := x) (p := -T) (q := x)
        le_rfl hx.1.le hx.2.le true true hlt'.le le_rfl,
      shift_ibp_piece hT0 hnr hs0 hz_cd hdz_ac hae_clean (x := x) (p := x) (q := s₀)
        hx.1.le hlt'.le hs0.2.le true false le_rfl le_rfl,
      shift_ibp_piece hT0 hnr hs0 hz_cd hdz_ac hae_clean (x := x) (p := s₀) (q := T)
        (by linarith [hs0.1]) hs0.2.le le_rfl false false le_rfl hlt'.le] at hint_val
    simp only [Bool.false_eq_true, ↓reduceIte] at hint_val
    rw [he1, he2, he3, he4, hzPos, hzNeg, hG_per, hgd_per] at hint_val
    have hvx : v x = z (x + (T - s₀)) := by
      dsimp only [v]; split_ifs with hle
      · ring_nf
      · exfalso; exact hle hlt'.le
    have hj_mul : (shiftGDeriv T m x false x - shiftGDeriv T m x true x) * z (x + (T - s₀)) =
        z (x + (T - s₀)) := by rw [shiftGDeriv_jump_at_x, one_mul]
    rw [hvx]; linarith [hj_mul]
  · rw [hadd_int s₀ x (by linarith [hs0.1]) hgt'.le hx.2.le,
      shift_ibp_piece hT0 hnr hs0 hz_cd hdz_ac hae_clean (x := x) (p := -T) (q := s₀)
        le_rfl (by linarith [hs0.1]) hs0.2.le true true le_rfl hgt'.le,
      shift_ibp_piece hT0 hnr hs0 hz_cd hdz_ac hae_clean (x := x) (p := s₀) (q := x)
        (by linarith [hs0.1]) hgt'.le hx.2.le false true le_rfl le_rfl,
      shift_ibp_piece hT0 hnr hs0 hz_cd hdz_ac hae_clean (x := x) (p := x) (q := T)
        hx.1.le hx.2.le le_rfl false false hgt'.le le_rfl] at hint_val
    simp only [Bool.false_eq_true, ↓reduceIte] at hint_val
    rw [he1, he2, he3, he4, hzPos, hzNeg, hG_per, hgd_per] at hint_val
    have hvx : v x = z (x + (-T - s₀)) := by
      dsimp only [v]; split_ifs with hle
      · exfalso; linarith
      · ring_nf
    have hj_mul : (shiftGDeriv T m x false x - shiftGDeriv T m x true x) * z (x + (-T - s₀)) =
        z (x + (-T - s₀)) := by rw [shiftGDeriv_jump_at_x, one_mul]
    rw [hvx]; linarith [hj_mul]

private lemma firstDirichletEigenFullSmall_le_of_shift_Ioo_zero {T s₀ μ : ℝ}
    (hT0 : 0 < T) (hs0 : s₀ ∈ Ioo 0 T) (hμ0 : 0 < μ)
    {z : ℝ → ℝ} (hz_cd : ContDiffOn ℝ 1 z (symInterval T))
    (hdz_ac : AbsolutelyContinuousOnInterval (deriv z) (-T) T)
    (t₀ : ℝ) (ht₀ : t₀ ∈ symInterval T) (hzt₀ : z t₀ ≠ 0)
    (hzNeg : z (-T) = 0) (hzPos : z T = 0)
    (hae_clean : ∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv z)
        ((if t < T - 2 * s₀ then -0 * z (-t - 2 * s₀) else -0 * z (-t - 2 * s₀ + 2 * T)) -
          μ * z (T - s₀)) t) :
    firstDirichletEigenFullSmall T 0 ≤ μ := by
  rw [firstDirichletEigenFullSmall_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]
  have hz_ac : AbsolutelyContinuousOnInterval z (-T) T := by
    have hc := hz_cd; rw [symInterval_def, ← uIcc_of_le (by linarith : -T ≤ T)] at hc
    exact hc.absolutelyContinuousOnInterval
  let c := μ * z (T - s₀)
  let w : ℝ → ℝ := fun t ↦ z t + (c / 2) * (t ^ 2 - T ^ 2)
  let dw0 : ℝ → ℝ := fun t ↦ deriv z t + c * t
  have hdw0_ac : AbsolutelyContinuousOnInterval dw0 (-T) T :=
    hdz_ac.add ((contDiffOn_const.mul contDiffOn_id).absolutelyContinuousOnInterval)
  have hae_dw0 : ∀ᵐ t ∂volume.restrict (Icc (-T) T), HasDerivAt dw0 0 t := by
    rw [← symInterval_def]
    filter_upwards [hae_clean] with t hdt
    have hdt' : HasDerivAt (deriv z) (-c) t :=
      hdt.congr_deriv (by dsimp only [c]; split_ifs <;> ring)
    exact (hdt'.add ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)
  have hdw0_const := ac_eq_of_hasDerivAt_ae_zero (by linarith : -T ≤ T) hdw0_ac hae_dw0
  have hw_ac : AbsolutelyContinuousOnInterval w (-T) T :=
    hz_ac.add ((contDiffOn_const.mul
      (contDiffOn_id.pow 2 |>.sub contDiffOn_const)).absolutelyContinuousOnInterval)
  let g : ℝ → ℝ := fun t ↦ w t - dw0 (-T) * (t + T)
  have hg_ac : AbsolutelyContinuousOnInterval g (-T) T :=
    hw_ac.sub ((contDiffOn_const.mul
      (contDiffOn_id.add contDiffOn_const)).absolutelyContinuousOnInterval)
  have hg_const := ac_eq_of_hasDerivAt_ae_zero (by linarith : -T ≤ T) hg_ac (by
    rw [← symInterval_def]
    filter_upwards [ae_restrict_of_ae (ae_ne_point (-T)),
      ae_restrict_of_ae (ae_ne_point T),
      ae_restrict_mem (symInterval_def T ▸ measurableSet_Icc)] with t h1 h2 ht
    have ht_Icc : t ∈ Icc (-T) T := by rwa [← symInterval_def]
    rw [mem_symInterval_iff] at ht
    have hnhds : symInterval T ∈ 𝓝 t := by
      rw [symInterval_def]
      exact mem_of_superset (Ioo_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm h1))
        (lt_of_le_of_ne ht.2 h2)) Ioo_subset_Icc_self
    have hzd : HasDerivAt z (deriv z t) t :=
      ((hz_cd.differentiableOn one_ne_zero).differentiableAt hnhds).hasDerivAt
    have hpd : HasDerivAt (fun x ↦ (c / 2) * (x ^ 2 - T ^ 2)) (c * t) t :=
      (((hasDerivAt_pow 2 t).sub_const (T ^ 2)).const_mul (c / 2)).congr_deriv (by ring)
    have hwd : HasDerivAt w (dw0 (-T)) t := by
      rw [← hdw0_const t ht_Icc]; exact hzd.add hpd
    exact (hwd.sub (((hasDerivAt_id t).add_const T).const_mul (dw0 (-T)))).congr_deriv (by ring))
  have hwNeg : w (-T) = 0 := by simp [w, hzNeg]
  have hwPos : w T = 0 := by simp [w, hzPos]
  have hgT := hg_const T ⟨by linarith, le_rfl⟩
  dsimp only [g] at hgT; rw [hwNeg, hwPos] at hgT
  have hdw0_zero : dw0 (-T) = 0 :=
    (mul_eq_zero.mp (by linarith : dw0 (-T) * (2 * T) = 0)).resolve_right (by positivity)
  have hw_zero : ∀ t ∈ symInterval T, w t = 0 := fun t ht ↦ by
    rw [symInterval_def] at ht
    have hgt := hg_const t ht; dsimp only [g] at hgt
    rw [hwNeg, hdw0_zero] at hgt; linarith
  have hz_s0_ne : z (T - s₀) ≠ 0 := fun h0 ↦ hzt₀ (by
    have := hw_zero t₀ ht₀
    dsimp only [w, c] at this
    rw [h0] at this
    simp only [mul_zero, zero_div, zero_mul, add_zero] at this
    exact this)
  have hTs0_eq :=
    hw_zero (T - s₀) (mem_symInterval_iff.mpr ⟨by linarith [hs0.2], by linarith [hs0.1]⟩)
  dsimp only [w, c] at hTs0_eq
  have hprod_eq : 1 = (μ / 2) * (T ^ 2 - (T - s₀) ^ 2) :=
    mul_left_cancel₀ hz_s0_ne (by linarith)
  have hden_pos : 0 < T ^ 2 - (T - s₀) ^ 2 := by nlinarith [hs0.1, hs0.2]
  have hden_le : T ^ 2 - (T - s₀) ^ 2 ≤ T ^ 2 := by nlinarith [sq_nonneg (T - s₀)]
  rw [div_le_iff₀ (by positivity)]
  have h2_le : 2 ≤ μ * (T ^ 2 - (T - s₀) ^ 2) := by linarith
  have hmul_le : μ * (T ^ 2 - (T - s₀) ^ 2) ≤ μ * T ^ 2 := mul_le_mul_of_nonneg_left hden_le hμ0.le
  linarith

private lemma firstDirichletEigenFullSmall_le_of_shift_Ioo {T m s₀ μ : ℝ}
    (hT0 : 0 < T) (hT1 : T ≤ 1) (hm0 : 0 ≤ m) (hm : m < (Real.pi / (2 * T)) ^ 2)
    (hs0 : s₀ ∈ Ioo 0 T) (hμ0 : 0 < μ) (heig : IsDirichletEigenShift T m s₀ μ) :
    firstDirichletEigenFullSmall T m ≤ μ := by
  rw [isDirichletEigenShift_def] at heig
  obtain ⟨z, hz_w21, ⟨t₀, ht₀, hzt₀⟩, hzNeg, hzPos, hae⟩ := heig
  obtain ⟨hz_cd, hdz_ac⟩ := isW21On_iff.mp hz_w21
  have hnot_nat : ¬ ∃ n : ℕ, s₀ = (n : ℝ) := by
    rintro ⟨n, hn⟩
    have hn0 : 0 < n := by exact_mod_cast (hn ▸ hs0.1 : (0 : ℝ) < (n : ℝ))
    have hn1 : n < 1 := by exact_mod_cast (hn ▸ lt_of_lt_of_le hs0.2 hT1 : (n : ℝ) < (1 : ℝ))
    omega
  have hp_s0 : piecewiseArg s₀ = 0 :=
    piecewiseArg_Ioo_neg_one_one ⟨by linarith [hs0.1], lt_of_lt_of_le hs0.2 hT1⟩
  have hcut : min (piecewiseArg s₀ + 1 - s₀ - T) (-s₀) = -s₀ := by
    rw [hp_s0]; exact min_eq_right (by linarith [hT1])
  have hae_clean : ∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv z)
        ((if t < T - 2 * s₀ then -m * z (-t - 2 * s₀) else -m * z (-t - 2 * s₀ + 2 * T)) -
          μ * z (T - s₀)) t := by
    filter_upwards [hae,
      ae_restrict_of_ae (ae_ne_point (-T)),
      ae_restrict_of_ae (ae_ne_point (-s₀)),
      ae_restrict_of_ae (ae_ne_point T),
      ae_restrict_mem (symInterval_def T ▸ measurableSet_Icc)] with t hdt h1 h2 _h3 ht
    rw [dirichletShiftRHS_of_not_nat hnot_nat] at hdt
    dsimp only at hdt; rw [hcut] at hdt
    rw [mem_symInterval_iff] at ht
    have ht1 : -T < t := lt_of_le_of_ne ht.1 (Ne.symm h1)
    split_ifs at hdt with ha hb
    · have hp : piecewiseArg (T + t + s₀) = 0 :=
        piecewiseArg_Ioo_neg_one_one ⟨by linarith [ht1, hs0.1], by linarith [hT1]⟩
      have hlt2 : t < T - 2 * s₀ := by linarith [hs0.2]
      split_ifs; exact hdt.congr_deriv (by rw [hp]; ring)
    · have hgt1 : -s₀ < t := lt_of_le_of_ne (not_lt.mp ha) (Ne.symm h2)
      have hp : piecewiseArg (-T + t + s₀) = 0 :=
        piecewiseArg_Ioo_neg_one_one ⟨by linarith [hT1, hgt1], by linarith [hT1, hs0.2, ht.2]⟩
      split_ifs; exact hdt.congr_deriv (by rw [hp]; ring)
    · have hgt1 : -s₀ < t := lt_of_le_of_ne (not_lt.mp ha) (Ne.symm h2)
      have hp : piecewiseArg (-T + t + s₀) = 0 :=
        piecewiseArg_Ioo_neg_one_one ⟨by linarith [hT1, hgt1], by linarith [hT1, hs0.2, ht.2]⟩
      split_ifs; exact hdt.congr_deriv (by rw [hp]; ring)
  rcases hm0.eq_or_lt with rfl | hm_pos
  · exact firstDirichletEigenFullSmall_le_of_shift_Ioo_zero hT0 hs0 hμ0 hz_cd hdz_ac
      t₀ ht₀ hzt₀ hzNeg hzPos hae_clean
  · by_contra hlt
    push Not at hlt
    have hnr : IsNonResonantSimp T m := isNonResonantSimp_of_pos_lt_pi_div_two_sq hT0 hm_pos hm
    have hH_pos : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmm T m μ t s :=
      (greensHmm_pos_iff_lt_firstDirichletEigenFullSmall hT0 hT1 hm_pos.le hm hμ0.le
        (by linarith)).mpr hlt
    let v : ℝ → ℝ := fun y ↦ if y ≤ s₀ then z (y + T - s₀) else z (y - T - s₀)
    have hv_cont : ContinuousOn v (Icc (-T) T) := shift_v_continuousOn hs0 hz_cd hzNeg hzPos
    have hv_rep_Ioo := shift_v_rep_Ioo hT0 hnr hm_pos hs0 hz_cd hdz_ac hzNeg hzPos hae_clean hv_cont
    let J : ℝ := deriv z (-T) - deriv z T
    have hv_rep : ∀ x ∈ Icc (-T) T, v x = J * greensGm T m x s₀ - (μ / m) * v 0 := by
      let rhs : ℝ → ℝ := fun x ↦ J * greensGm T m x s₀ - (μ / m) * v 0
      have hrhs_cont : ContinuousOn rhs (Icc (-T) T) :=
        (continuous_const.mul ((greensGm_continuous T m).comp
          (continuous_id.prodMk continuous_const)) |>.sub continuous_const).continuousOn
      have hae_eq : v =ᵐ[volume.restrict (Ioc (-T) T ∪ Ioc T (-T))] rhs := by
        rw [Ioc_eq_empty (by linarith : ¬ T < -T), union_empty]
        change ∀ᵐ x ∂volume.restrict (Ioc (-T) T), v x = rhs x
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_ne_point T, ae_ne_point s₀] with x hxT hxs hx
        exact hv_rep_Ioo x ⟨hx.1, lt_of_le_of_ne hx.2 hxT⟩ hxs
      have hzero := eq_zero_on_Icc_of_ae_eq_zero (by linarith : -T < T) (hv_cont.sub hrhs_cont)
        (hae_eq.mono fun x hx ↦ by simp [hx])
      intro x hx
      have hzx : v x - rhs x = 0 := hzero x hx
      linarith
    have hv0_eq := hv_rep 0 ⟨by linarith, hT0.le⟩
    have hv0_sol : v 0 = J * (m / (m + μ)) * greensGm T m 0 s₀ := by
      have hmμ : m + μ ≠ 0 := by linarith
      have h1 : (1 + μ / m) * v 0 = J * greensGm T m 0 s₀ := by linarith [hv0_eq]
      have h2 : 1 + μ / m = (m + μ) / m := by field_simp [hm_pos.ne']
      rw [h2] at h1
      have h3 : (m + μ) / m * v 0 * (m / (m + μ)) = J * greensGm T m 0 s₀ * (m / (m + μ)) :=
        congrArg (· * (m / (m + μ))) h1
      have h4 : (m + μ) / m * v 0 * (m / (m + μ)) = v 0 := by field_simp [hm_pos.ne', hmμ]
      rw [h4] at h3; linarith
    have hJ_ne : J ≠ 0 := by
      intro hJ0
      have hv00 : v 0 = 0 := by rw [hv0_sol, hJ0]; ring
      have hv_all0 : ∀ x ∈ Icc (-T) T, v x = 0 := fun x hx ↦ by
        rw [hv_rep x hx, hJ0, hv00]; ring
      rw [mem_symInterval_iff] at ht₀
      by_cases ht_le : t₀ ≤ -s₀
      · have h1 := hv_all0 (t₀ + T + s₀) ⟨by linarith [ht₀.1, hs0.1], by linarith⟩
        dsimp only [v] at h1
        split_ifs at h1 with hle
        · have : t₀ = -T := by linarith [ht₀.1]
          exact hzt₀ (this ▸ hzNeg)
        · have : t₀ + T + s₀ - T - s₀ = t₀ := by ring
          rw [this] at h1; exact hzt₀ h1
      · have h1 := hv_all0 (t₀ - T + s₀) ⟨by linarith, by linarith [ht₀.2, hs0.2]⟩
        dsimp only [v] at h1
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [ht₀.2] : t₀ - T + s₀ ≤ s₀) h] at h1
        have : t₀ - T + s₀ + T - s₀ = t₀ := by ring
        rw [this] at h1; exact hzt₀ h1
    have hvs0 : v s₀ = 0 := by
      dsimp only [v]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      have : s₀ + T - s₀ = T := by ring
      rw [this, hzPos]
    have hrep_s0 := hv_rep s₀ ⟨by linarith [hs0.1], hs0.2.le⟩
    rw [hvs0, hv0_sol] at hrep_s0
    have hH_s0 : greensHmm T m μ s₀ s₀ = 0 := by
      rw [greensHmm_eq_of_le_one hT0 hT1 hnr (by linarith)
        (mem_symInterval_iff.mpr ⟨by linarith [hs0.1], hs0.2.le⟩) s₀]
      have hfactor : J * (greensGm T m s₀ s₀ - μ / (m + μ) * greensGm T m 0 s₀) = 0 := by
        have : μ / m * (J * (m / (m + μ)) * greensGm T m 0 s₀) =
            J * (μ / (m + μ) * greensGm T m 0 s₀) := by field_simp [hm_pos.ne']
        linarith
      exact (mul_eq_zero.mp hfactor).resolve_left hJ_ne
    have hpos_s0 := hH_pos s₀ (mem_symInterval_iff.mpr ⟨by linarith [hs0.1], hs0.2.le⟩)
      s₀ (mem_symInterval_iff.mpr ⟨by linarith [hs0.1], hs0.2.le⟩)
    linarith

/-! ### Counterexample and sharp repaired Theorem `\ref{teoautovalor}` -/

/-- Counterexample to the unguarded Theorem `\ref{teoautovalor}` (`L927`), which omits the upper
bound `m < (π / (2 T))²`: at `T = 1`, `m = (7 π / 4)²`, and `M = 0`, we have `0 ≤ m`, `0 ≤ M`,
`0 < m + M`, `H_{m, 0}` is the continuous Green's kernel of `(tot1)`, the shifted Dirichlet
eigenvalue problem `(zentero)` at `s₀ = 1` admits a positive eigenvalue `λ > 0`, and
`-m < M < λ₁` holds for every `λ₁ > 0`, yet `H_{m, 0}(1, 0) < 0`. -/
theorem teoautovalor_unguarded_counterexample :
    let T : ℝ := 1
    let m : ℝ := (7 * Real.pi / 4) ^ 2
    let M : ℝ := 0
    0 ≤ m ∧ 0 ≤ M ∧ 0 < m + M ∧
      IsGreensKernelTot1 T m M (greensHmm T m M) ∧
      (∃ lam > 0, IsDirichletEigenShift T m T lam) ∧
      greensHmm T m M 1 0 < 0 ∧
      ∀ lam1 : ℝ, 0 < lam1 →
        ¬ ((∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmm T m M t s) ↔
          (-m < M ∧ M < lam1)) := by
  dsimp only
  set β : ℝ := 7 * Real.pi / 4
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hm_pos : 0 < β ^ 2 := by positivity
  have hnr : IsNonResonantSimp 1 (β ^ 2) := by
    rw [isNonResonantSimp_iff]
    intro k hk
    rw [abs_of_pos hm_pos, div_one] at hk
    have h1 : β = (k : ℝ) * Real.pi := by
      have := congrArg Real.sqrt hk
      rwa [Real.sqrt_sq hβ_pos.le, Real.sqrt_sq (by positivity)] at this
    have h2 : (7 : ℝ) = 4 * (k : ℝ) := by
      dsimp only [β] at h1
      have : (7 : ℝ) * Real.pi = (4 * (k : ℝ)) * Real.pi := by linarith
      exact mul_right_cancel₀ Real.pi_ne_zero this
    have h3 : (7 : ℕ) = 4 * k := by exact_mod_cast h2
    omega
  have hH_eq : greensHmm 1 (β ^ 2) 0 = greensGm 1 (β ^ 2) := by
    have hA : greensMatrix 1 (β ^ 2) 0 = 1 := by
      ext l j; rw [greensMatrix_def, Matrix.one_apply]; simp
    have hdet : IsUnit (greensMatrix 1 (β ^ 2) 0).det := by
      rw [hA, Matrix.det_one]; exact isUnit_one
    rw [greensHmm_of_nonResonant hnr hdet]
    ext t s; rw [greensHmmExplicit_def]; simp
  have hker : IsGreensKernelTot1 1 (β ^ 2) 0 (greensHmm 1 (β ^ 2) 0) := by
    rw [hH_eq]; exact isGreensKernelTot1_greensGm zero_lt_one hnr
  have hcos_eq : Real.cos β = Real.sqrt 2 / 2 := by
    have h1 : β = 2 * Real.pi - Real.pi / 4 := by dsimp only [β]; ring
    rw [h1, Real.cos_two_pi_sub, Real.cos_pi_div_four]
  have hsin_eq : Real.sin β = -(Real.sqrt 2 / 2) := by
    have h1 : β = 2 * Real.pi - Real.pi / 4 := by dsimp only [β]; ring
    rw [h1, Real.sin_two_pi_sub, Real.sin_pi_div_four]
  have hcos_pos : 0 < Real.cos β := by rw [hcos_eq]; positivity
  have hcos_lt : Real.cos β < 1 := by
    rw [hcos_eq]
    have : Real.sqrt 2 < 2 := by
      have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); nlinarith [Real.sqrt_nonneg 2]
    linarith
  have h1m : -Real.cos β + 1 ≠ 0 := by linarith
  have hden_pos : 0 < -1 + 1 / Real.cos β := by
    have : 1 < 1 / Real.cos β := (one_lt_div hcos_pos).mpr hcos_lt
    linarith
  have heig : ∃ lam > 0, IsDirichletEigenShift 1 (β ^ 2) 1 lam := by
    refine ⟨β ^ 2 / (-1 + 1 / Real.cos β), div_pos hm_pos hden_pos, ?_⟩
    rw [isDirichletEigenShift_at_T_iff zero_lt_one le_rfl, isDirichletEigenFull_def]
    let z : ℝ → ℝ := fun t ↦ Real.cos β - Real.cos (β * t)
    have hz_cd : ContDiff ℝ ⊤ z :=
      contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    have hz_d1 : ∀ t : ℝ, HasDerivAt z (β * Real.sin (β * t)) t := fun t ↦ by
      have hlin : HasDerivAt (fun x ↦ β * x) β t := by simpa using (hasDerivAt_id t).const_mul β
      exact ((hasDerivAt_const t (Real.cos β)).sub
        ((Real.hasDerivAt_cos (β * t)).comp t hlin)).congr_deriv (by ring)
    have hderiv_eq : deriv z = fun t ↦ β * Real.sin (β * t) := funext fun t ↦ (hz_d1 t).deriv
    have hdv_cd : ContDiff ℝ ⊤ (deriv z) := by
      rw [hderiv_eq]
      exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    have hz0_ne : z 0 ≠ 0 := by dsimp [z]; simp only [mul_zero, Real.cos_zero]; linarith
    refine ⟨z, (isW21On_iff).mpr ⟨hz_cd.contDiffOn.of_le le_top,
        (hdv_cd.contDiffOn.of_le le_top).absolutelyContinuousOnInterval⟩,
      ⟨0, mem_symInterval_iff.mpr ⟨by norm_num, by norm_num⟩, hz0_ne⟩,
      by simp [z, Real.cos_neg], by simp [z], ?_⟩
    filter_upwards [ae_restrict_of_ae (ae_ne_point (-1)),
      ae_restrict_of_ae (ae_ne_point 1),
      ae_restrict_mem (symInterval_def 1 ▸ measurableSet_Icc)] with t h1 h2 ht
    rw [mem_symInterval_iff] at ht
    have hp0 : piecewiseArg t = 0 := piecewiseArg_Ioo_neg_one_one
      ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩
    rw [hderiv_eq, hp0]
    have hlin : HasDerivAt (fun x ↦ β * x) β t := by simpa using (hasDerivAt_id t).const_mul β
    refine (((Real.hasDerivAt_sin (β * t)).comp t hlin).const_mul β).congr_deriv ?_
    dsimp only [z]
    simp only [mul_neg, Real.cos_neg, mul_zero, Real.cos_zero]
    field_simp [hcos_pos.ne', hden_pos.ne', h1m]; ring
  have h10_neg : greensHmm 1 (β ^ 2) 0 1 0 < 0 := by
    rw [hH_eq]
    have hf : foldTriangle 1 0 = (1, 0) := by
      rw [foldTriangle_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨by norm_num, by norm_num⟩ h]
    rw [greensGm_def, ite_eq_left_iff.mpr fun h ↦ absurd hm_pos h, hf, greensGmTriPos_def,
      Real.sqrt_sq hβ_pos.le]
    simp only [mul_zero, Real.cos_zero, Real.sinh_zero, sub_self, zero_div, add_zero, mul_one]
    rw [hsin_eq]
    have hnum : (0 : ℝ) < 2 * β := by positivity
    have hden : -(Real.sqrt 2 / 2) < 0 := neg_lt_zero.mpr (by positivity)
    exact div_neg_of_neg_of_pos (div_neg_of_pos_of_neg zero_lt_one hden) hnum
  refine ⟨hm_pos.le, le_rfl, by linarith, hker, heig, h10_neg, fun lam1 hlam1 hiff ↦ ?_⟩
  have hpos := hiff.mpr ⟨by linarith, hlam1⟩
  linarith [hpos 1 (mem_symInterval_iff.mpr ⟨by norm_num, by norm_num⟩)
    0 (mem_symInterval_iff.mpr ⟨by norm_num, by norm_num⟩)]

/-- Sharp repaired Theorem `\ref{teoautovalor}` (`L925–959`) for `0 < T ≤ 1` and
`0 ≤ m < (π / (2 T))²`: for `0 ≤ M` and `0 < m + M`, `lam1 = firstDirichletEigenFullSmall T m` is
the smallest positive Dirichlet eigenvalue across all shifted problems `(znoentero)`/`(zentero)`
for `s₀ ∈ [0, T]` (attained at `s₀ = T`), and `H_{m, M} > 0` on `I × I` if and only if
`-m < M ∧ M < lam1`. -/
theorem teoautovalor_repaired {T m M : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) (hm0 : 0 ≤ m)
    (hm : m < (Real.pi / (2 * T)) ^ 2) (hM0 : 0 ≤ M) (hmM : 0 < m + M) :
    let lam1 := firstDirichletEigenFullSmall T m
    (0 < lam1 ∧ IsDirichletEigenShift T m T lam1 ∧
      ∀ s₀ ∈ Icc (0 : ℝ) T, ∀ μ : ℝ, 0 < μ → IsDirichletEigenShift T m s₀ μ → lam1 ≤ μ) ∧
    ((∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmm T m M t s) ↔
      -m < M ∧ M < lam1) := by
  dsimp only
  refine ⟨⟨firstDirichletEigenFullSmall_pos hT0 hm0 hm,
    (isDirichletEigenShift_at_T_iff hT0 hT1).mpr
      ((isDirichletEigenFull_small_iff hT0 hT1 hm0 hm
        (firstDirichletEigenFullSmall_pos hT0 hm0 hm)).mpr rfl),
    fun s₀ hs₀ μ hμ0 heig ↦ ?_⟩, ?_⟩
  · rcases hs₀.1.eq_or_lt with rfl | hs0_pos
    · exact absurd heig (not_isDirichletEigenShift_at_zero hT0 hT1 hm0 hm)
    · rcases hs₀.2.eq_or_lt with rfl | hs0_lt
      · exact ((isDirichletEigenFull_small_iff hT0 hT1 hm0 hm hμ0).mp
          ((isDirichletEigenShift_at_T_iff hT0 hT1).mp heig)).ge
      · exact firstDirichletEigenFullSmall_le_of_shift_Ioo hT0 hT1 hm0 hm ⟨hs0_pos, hs0_lt⟩ hμ0 heig
  · rw [greensHmm_pos_iff_lt_firstDirichletEigenFullSmall hT0 hT1 hm0 hm hM0 hmM]
    exact ⟨fun h ↦ ⟨by linarith, h⟩, fun h ↦ h.2⟩


end Papers.arxiv_2601_13291
