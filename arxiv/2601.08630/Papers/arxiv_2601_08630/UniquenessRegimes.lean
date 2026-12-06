module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Nadin, David Nahmani, Nicolas
   Vauchelet, "Optimal Dirac controls for time-periodic bistable ODEs, application to population
   replacement", arXiv:2601.08630v1, https://arxiv.org/abs/2601.08630. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08630.PeriodicSolutions

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Small-Period and Perturbed-Nonlinearity Uniqueness Regimes

Formalizes the first two uniqueness regimes from Section 1.4 (`main_results.tex`) of
`arXiv:2601.08630v1` under standard Lean axioms:

* Equivalence of the period mean `f_m(p) = (1/T) ∫₀ᵀ f(t, p) dt` with the rescaled `1`-periodic
  integral `∫₀¹ f̂(s, p) ds`, together with `C¹` differentiability of `f_m` on `[0, 1]`.
* Small-period uniqueness and non-attractivity (`Proposition uniqueness`, Contri Theorem 1.3),
  established uniformly from variational approximations of `Φ_T / T` and `Φ_T' / T` to `(f_m, f_m')`
  and a shared five-region `C¹` bistable zero-uniqueness lemma.
* Perturbed-nonlinearity Grönwall stability (`|P^0(α) - P^1(α)| ≤ C₁ δ`, Contri Proposition 6.2)
  and persistence of a unique non-attractive periodic solution (`Proposition perturbed`, Contri
  Theorem 1.5), generalized to any family `(f^ε)_{ε > 0}` with `ω(ε) → 0` as `ε → 0⁺`.

## Main declarations

* `Papers.arxiv_2601_08630.meanNonlinearity_eq_integral_rescaled`,
  `hasDerivWithinAt_meanNonlinearity`, `derivWithin_meanNonlinearity`.
* `Papers.arxiv_2601_08630.hasBistableODEHyps_rescaled_inv`, `proposition_uniqueness`.
* `Papers.arxiv_2601_08630.odefFlow_sub_le_of_partialP_sub_le`,
  `poincareMap_sub_le_of_partialP_sub_le`, `proposition_perturbed`.

## Source correspondence

* `main_results.tex`: `f_m(p) = ∫₀¹ f̂(s, p) ds`, Proposition
  `uniqueness`, and Proposition `perturbed`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

namespace Papers.arxiv_2601_08630

private lemma period_pos_u {f : ℝ → ℝ → ℝ} {T : ℝ} (hf : HasBistableODEHyps f T) : 0 < T :=
  (isTimePeriodic_iff.mp (hasBistableODEHyps_iff.mp hf).2.1).1

/-! ### Mean nonlinearity formula and `C¹` derivative -/

/-- Expression of `meanNonlinearity f T p` as the integral of the rescaled nonlinearity
`rescaledNonlinearity f T s p = f (T * s) p` over `[0, 1]`. -/
theorem meanNonlinearity_eq_integral_rescaled {f : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T) (p : ℝ) :
    meanNonlinearity f T p = ∫ s in (0 : ℝ)..1, rescaledNonlinearity f T s p := by
  rw [meanNonlinearity_def]
  have hcomp := intervalIntegral.integral_comp_mul_left (fun t ↦ f t p) hT.ne'
    (a := (0 : ℝ)) (b := 1)
  simpa [rescaledNonlinearity_apply, smul_eq_mul, mul_zero, mul_one, one_div] using hcomp.symm

private lemma partialP_mvt' {f : ℝ → ℝ → ℝ} {t x y : ℝ}
    (hslice : ContDiffOn ℝ 2 (f t) (Icc (0 : ℝ) 1))
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃ c ∈ Icc (0 : ℝ) 1,
      partialP f t y - partialP f t x = partialPP f t c * (y - x) ∧ |c - x| ≤ |y - x| := by
  rcases eq_or_ne x y with rfl | hne
  · exact ⟨x, hx, by simp, le_rfl⟩
  have hP_cd : ContDiffOn ℝ 1 (partialP f t) (Icc (0 : ℝ) 1) := by
    have hd : ContDiffOn ℝ 1 (derivWithin (f t) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
      hslice.derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
    have hfn : derivWithin (f t) (Icc (0 : ℝ) 1) = partialP f t :=
      funext fun p ↦ (partialP_def f t p).symm
    rwa [hfn] at hd
  have haux : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a < b →
      ∃ c ∈ Ioo a b, (partialP f t b - partialP f t a) / (b - a) = partialPP f t c :=
    fun a b ha hb hab ↦ by
      have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (partialP f t) hab
        (hP_cd.continuousOn.mono hsub)
        ((hP_cd.differentiableOn (by norm_num)).mono (Ioo_subset_Icc_self.trans hsub))
      have hcIoo : c ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans_lt hc.1, hc.2.trans_le hb.2⟩
      have hder : deriv (partialP f t) c = partialPP f t c := by
        rw [partialPP_def]
        exact ((((hP_cd.contDiffWithinAt (Ioo_subset_Icc_self hcIoo)).differentiableWithinAt
          (by simp)).differentiableAt (Icc_mem_nhds hcIoo.1 hcIoo.2)).hasDerivAt.hasDerivWithinAt
          (s := Icc 0 1)).derivWithin (uniqueDiffOn_Icc_zero_one c (Ioo_subset_Icc_self hcIoo))
          |>.symm
      exact ⟨c, hc, by rw [← hder, hslope]⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := haux x y hx hy hlt
    refine ⟨c, ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩, ?_, ?_⟩
    · rw [← hslope, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
    · rw [abs_of_nonneg (sub_nonneg.mpr hc.1.le), abs_of_nonneg (sub_nonneg.mpr hlt.le)]
      linarith [hc.2]
  · obtain ⟨c, hc, hslope⟩ := haux y x hy hx hgt
    refine ⟨c, ⟨hy.1.trans hc.1.le, hc.2.le.trans hx.2⟩, ?_, ?_⟩
    · have h1 : partialP f t x - partialP f t y = partialPP f t c * (x - y) := by
        rw [← hslope, div_mul_cancel₀ _ (sub_pos.mpr hgt).ne']
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hc.2.le), abs_of_nonpos (sub_nonpos.mpr hgt.le)]
      linarith [hc.1]

private lemma f_mvt_sub {f : ℝ → ℝ → ℝ} {t x y : ℝ}
    (hslice : ContDiffOn ℝ 2 (f t) (Icc (0 : ℝ) 1))
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃ c ∈ Icc (0 : ℝ) 1,
      f t y - f t x = partialP f t c * (y - x) ∧ |c - x| ≤ |y - x| := by
  rcases eq_or_ne x y with rfl | hne
  · exact ⟨x, hx, by simp, le_rfl⟩
  have haux : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a < b →
      ∃ c ∈ Ioo a b, (f t b - f t a) / (b - a) = partialP f t c :=
    fun a b ha hb hab ↦ by
      have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (f t) hab
        (hslice.continuousOn.mono hsub)
        ((hslice.differentiableOn (by norm_num)).mono (Ioo_subset_Icc_self.trans hsub))
      have hcIoo : c ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans_lt hc.1, hc.2.trans_le hb.2⟩
      have hder : deriv (f t) c = partialP f t c := by
        rw [partialP_def]
        exact ((((hslice.contDiffWithinAt (Ioo_subset_Icc_self hcIoo)).differentiableWithinAt
          (by simp)).differentiableAt (Icc_mem_nhds hcIoo.1 hcIoo.2)).hasDerivAt.hasDerivWithinAt
          (s := Icc 0 1)).derivWithin (uniqueDiffOn_Icc_zero_one c (Ioo_subset_Icc_self hcIoo))
          |>.symm
      exact ⟨c, hc, by rw [← hder, hslope]⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := haux x y hx hy hlt
    refine ⟨c, ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩, ?_, ?_⟩
    · rw [← hslope, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
    · rw [abs_of_nonneg (sub_nonneg.mpr hc.1.le), abs_of_nonneg (sub_nonneg.mpr hlt.le)]
      linarith [hc.2]
  · obtain ⟨c, hc, hslope⟩ := haux y x hy hx hgt
    refine ⟨c, ⟨hy.1.trans hc.1.le, hc.2.le.trans hx.2⟩, ?_, ?_⟩
    · have h1 : f t x - f t y = partialP f t c * (x - y) := by
        rw [← hslope, div_mul_cancel₀ _ (sub_pos.mpr hgt).ne']
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hc.2.le), abs_of_nonpos (sub_nonpos.mpr hgt.le)]
      linarith [hc.1]

private lemma f_taylor_rem_le' {f : ℝ → ℝ → ℝ} {M₂ t x y : ℝ}
    (hslice : ContDiffOn ℝ 2 (f t) (Icc (0 : ℝ) 1)) (hM₂_pos : 0 < M₂)
    (hM₂ : ∀ p ∈ Icc (0 : ℝ) 1, |partialPP f t p| ≤ M₂)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |f t y - f t x - partialP f t x * (y - x)| ≤ M₂ * (y - x) ^ 2 := by
  obtain ⟨c, hc, hmvt, hcx⟩ := f_mvt_sub hslice hx hy
  obtain ⟨d, hd, hmvt_P, _⟩ := partialP_mvt' hslice hx hc
  have hsplit : f t y - f t x - partialP f t x * (y - x) =
      (partialP f t c - partialP f t x) * (y - x) := by rw [hmvt]; ring
  rw [hsplit, abs_mul, hmvt_P, abs_mul]
  calc |partialPP f t d| * |c - x| * |y - x|
      ≤ M₂ * |y - x| * |y - x| :=
        mul_le_mul (mul_le_mul (hM₂ d hd) hcx (abs_nonneg _) hM₂_pos.le) le_rfl
          (abs_nonneg _) (mul_nonneg hM₂_pos.le (abs_nonneg _))
    _ = M₂ * (y - x) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- `C¹` derivative of `meanNonlinearity f T` on `[0, 1]`. -/
theorem hasDerivWithinAt_meanNonlinearity {f : ℝ → ℝ → ℝ} {T α : ℝ}
    (hreg : HasSpatialC2Regularity f) (hT : 0 < T) (hα : α ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (meanNonlinearity f T)
      ((1 / T) * ∫ t in (0 : ℝ)..T, partialP f t α) (Icc (0 : ℝ) 1) α := by
  obtain ⟨hcont_f, hslice, hcont_P, hcont_PP⟩ := hasSpatialC2Regularity_iff.mp hreg
  obtain ⟨M₂_raw, hM₂_raw⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      (hcont_PP.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
  set M₂ : ℝ := max M₂_raw 1
  have hM₂_pos : 0 < M₂ := by positivity
  have hM₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ p ∈ Icc (0 : ℝ) 1, |partialPP f t p| ≤ M₂ :=
    fun t ht p hp ↦ by
      rw [← Real.norm_eq_abs]
      exact (hM₂_raw (t, p) ⟨ht, hp⟩).trans (le_max_left _ _)
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨ε / M₂, div_pos hε hM₂_pos, fun β hβ hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  simp only [Real.norm_eq_abs]
  rw [Real.dist_eq] at hdist
  rcases eq_or_ne β α with rfl | hne
  · simpa using hε
  have habs_pos : 0 < |β - α| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hi_β : IntervalIntegrable (fun t ↦ f t β) volume 0 T :=
    (hcont_f.comp (continuous_id.prodMk continuous_const).continuousOn
      (s := Icc (0 : ℝ) T) fun t ht ↦ ⟨ht.1, hβ⟩).intervalIntegrable_of_Icc hT.le
  have hi_α : IntervalIntegrable (fun t ↦ f t α) volume 0 T :=
    (hcont_f.comp (continuous_id.prodMk continuous_const).continuousOn
      (s := Icc (0 : ℝ) T) fun t ht ↦ ⟨ht.1, hα⟩).intervalIntegrable_of_Icc hT.le
  have hi_P : IntervalIntegrable (fun t ↦ partialP f t α) volume 0 T :=
    (hcont_P.comp (continuous_id.prodMk continuous_const).continuousOn
      (s := Icc (0 : ℝ) T) fun t ht ↦ ⟨ht.1, hα⟩).intervalIntegrable_of_Icc hT.le
  have hcomb : meanNonlinearity f T β - meanNonlinearity f T α -
        (β - α) • ((1 / T) * ∫ t in (0 : ℝ)..T, partialP f t α) =
      (1 / T) * ∫ t in (0 : ℝ)..T, (f t β - f t α - partialP f t α * (β - α)) := by
    simp only [meanNonlinearity_def, smul_eq_mul]
    rw [← mul_sub, ← intervalIntegral.integral_sub hi_β hi_α]
    have hcmul : (β - α) * ((1 / T) * ∫ t in (0 : ℝ)..T, partialP f t α) =
        (1 / T) * ∫ t in (0 : ℝ)..T, (partialP f t α * (β - α)) := by
      rw [intervalIntegral.integral_mul_const]
      ring
    rw [hcmul, ← mul_sub,
      ← intervalIntegral.integral_sub (hi_β.sub hi_α) (hi_P.mul_const (β - α))]
  have hbd : ∀ t ∈ uIoc (0 : ℝ) T,
      ‖f t β - f t α - partialP f t α * (β - α)‖ ≤ M₂ * (β - α) ^ 2 := fun t ht ↦ by
    rw [uIoc_of_le hT.le] at ht
    rw [Real.norm_eq_abs]
    exact f_taylor_rem_le' (hslice t ht.1.le) hM₂_pos (hM₂ t ⟨ht.1.le, ht.2⟩) hα hβ
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hint
  rw [hcomb, abs_mul, abs_of_pos (one_div_pos.mpr hT)]
  calc |β - α|⁻¹ * ((1 / T) * |∫ t in (0 : ℝ)..T, (f t β - f t α - partialP f t α * (β - α))|)
      ≤ |β - α|⁻¹ * ((1 / T) * (M₂ * (β - α) ^ 2 * T)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint (one_div_nonneg.mpr hT.le))
          (inv_nonneg.mpr habs_pos.le)
    _ = M₂ * |β - α| := by rw [← sq_abs, sq]; field_simp [habs_pos.ne', hT.ne']
    _ < M₂ * (ε / M₂) := mul_lt_mul_of_pos_left hdist hM₂_pos
    _ = ε := mul_div_cancel₀ ε hM₂_pos.ne'

/-- Explicit formula for `derivWithin (meanNonlinearity f T) (Icc 0 1) α`. -/
theorem derivWithin_meanNonlinearity {f : ℝ → ℝ → ℝ} {T α : ℝ}
    (hreg : HasSpatialC2Regularity f) (hT : 0 < T) (hα : α ∈ Icc (0 : ℝ) 1) :
    derivWithin (meanNonlinearity f T) (Icc (0 : ℝ) 1) α =
      (1 / T) * ∫ t in (0 : ℝ)..T, partialP f t α :=
  (hasDerivWithinAt_meanNonlinearity hreg hT hα).derivWithin (uniqueDiffOn_Icc_zero_one α hα)

/-- Continuity of `α ↦ (1 / T) * ∫₀ᵀ ∂_p f(t, α) dt` on `[0, 1]`. -/
private lemma continuousOn_meanNonlinearity_deriv {f : ℝ → ℝ → ℝ} {T : ℝ}
    (hreg : HasSpatialC2Regularity f) (hT : 0 < T) :
    ContinuousOn (fun α ↦ (1 / T) * ∫ t in (0 : ℝ)..T, partialP f t α) (Icc (0 : ℝ) 1) := by
  have hcont_P := (hasSpatialC2Regularity_iff.mp hreg).2.2.1
  have hunif := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).uniformContinuousOn_of_continuous
    (hcont_P.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
  rw [Metric.uniformContinuousOn_iff] at hunif
  rw [Metric.continuousOn_iff]
  intro α hα ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / 2) (by linarith)
  refine ⟨δ, hδ_pos, fun β hβ hdist ↦ ?_⟩
  have hi_β : IntervalIntegrable (fun t ↦ partialP f t β) volume 0 T :=
    (hcont_P.comp (continuous_id.prodMk continuous_const).continuousOn
      (s := Icc (0 : ℝ) T) fun t ht ↦ ⟨ht.1, hβ⟩).intervalIntegrable_of_Icc hT.le
  have hi_α : IntervalIntegrable (fun t ↦ partialP f t α) volume 0 T :=
    (hcont_P.comp (continuous_id.prodMk continuous_const).continuousOn
      (s := Icc (0 : ℝ) T) fun t ht ↦ ⟨ht.1, hα⟩).intervalIntegrable_of_Icc hT.le
  have hdiff : (1 / T) * (∫ t in (0 : ℝ)..T, partialP f t β) -
        (1 / T) * (∫ t in (0 : ℝ)..T, partialP f t α) =
      (1 / T) * ∫ t in (0 : ℝ)..T, (partialP f t β - partialP f t α) := by
    rw [← mul_sub, ← intervalIntegral.integral_sub hi_β hi_α]
  have hbd : ∀ t ∈ uIoc (0 : ℝ) T, ‖partialP f t β - partialP f t α‖ ≤ ε / 2 := fun t ht ↦ by
    rw [uIoc_of_le hT.le] at ht
    have hclose : dist (t, β) (t, α) < δ := by
      rw [Prod.dist_eq, dist_self]; exact max_lt hδ_pos hdist
    have hlt := hδ (t, β) ⟨⟨ht.1.le, ht.2⟩, hβ⟩ (t, α) ⟨⟨ht.1.le, ht.2⟩, hα⟩ hclose
    rw [Real.dist_eq, ← Real.norm_eq_abs] at hlt
    exact hlt.le
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hint
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (one_div_pos.mpr hT)]
  calc (1 / T) * |∫ t in (0 : ℝ)..T, (partialP f t β - partialP f t α)|
      ≤ (1 / T) * (ε / 2 * T) := mul_le_mul_of_nonneg_left hint (one_div_nonneg.mpr hT.le)
    _ = ε / 2 := by field_simp [hT.ne']
    _ < ε := by linarith

/-! ### Shared five-region `C¹` bistable zero-uniqueness lemma -/

private lemma exists_unique_zero_of_c1_near_bistable
    {Φ₀ dΦ₀ : ℝ → ℝ} {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hdΦ₀ : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Φ₀ (dΦ₀ x) (Icc (0 : ℝ) 1) x)
    (hc_dΦ₀ : ContinuousOn dΦ₀ (Icc (0 : ℝ) 1))
    (hΦ_neg : ∀ x ∈ Ioo (0 : ℝ) θ, Φ₀ x < 0) (hΦ_pos : ∀ x ∈ Ioo θ (1 : ℝ), 0 < Φ₀ x)
    (hd0 : dΦ₀ 0 < 0) (hdθ : 0 < dΦ₀ θ) (hd1 : dΦ₀ 1 < 0) :
    ∃ η > 0, ∀ ψ dψ : ℝ → ℝ, ψ 0 = 0 → ψ 1 = 0 →
      (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ (dψ x) (Icc (0 : ℝ) 1) x) →
      (∀ x ∈ Icc (0 : ℝ) 1, |ψ x - Φ₀ x| ≤ η) →
      (∀ x ∈ Icc (0 : ℝ) 1, |dψ x - dΦ₀ x| ≤ η) →
      ∃ x₀ ∈ Ioo (0 : ℝ) 1, ψ x₀ = 0 ∧ 0 < dψ x₀ ∧
        ∀ y ∈ Ioo (0 : ℝ) 1, ψ y = 0 → y = x₀ := by
  have hc_Φ₀ : ContinuousOn Φ₀ (Icc (0 : ℝ) 1) :=
    fun x hx ↦ (hdΦ₀ x hx).continuousWithinAt
  have hnb0 : ∃ δ₀ ∈ Ioo (0 : ℝ) (θ / 3), ∀ x ∈ Icc (0 : ℝ) δ₀, dΦ₀ x ≤ dΦ₀ 0 / 2 := by
    obtain ⟨r, hr_pos, hr⟩ :=
      Metric.continuousWithinAt_iff.mp (hc_dΦ₀ 0 (left_mem_Icc.mpr zero_le_one))
        (-dΦ₀ 0 / 2) (by linarith)
    refine ⟨min (r / 2) (θ / 4), ⟨lt_min (by linarith) (by linarith [hθ.1]),
      (min_le_right _ _).trans_lt (by linarith [hθ.1])⟩, fun x hx ↦ ?_⟩
    have hxIcc : x ∈ Icc (0 : ℝ) 1 :=
      ⟨hx.1, hx.2.trans ((min_le_right _ _).trans (by linarith [hθ.1, hθ.2]))⟩
    have hdx : dist x 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      exact hx.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))
    have hdist := hr hxIcc hdx
    rw [Real.dist_eq, abs_lt] at hdist
    linarith [hdist.2]
  obtain ⟨δ₀, hδ₀, hd_le0⟩ := hnb0
  have hnb1 : ∃ δ₁ ∈ Ioo (0 : ℝ) ((1 - θ) / 3),
      ∀ x ∈ Icc (1 - δ₁) 1, dΦ₀ x ≤ dΦ₀ 1 / 2 := by
    obtain ⟨r, hr_pos, hr⟩ :=
      Metric.continuousWithinAt_iff.mp (hc_dΦ₀ 1 (right_mem_Icc.mpr zero_le_one))
        (-dΦ₀ 1 / 2) (by linarith)
    refine ⟨min (r / 2) ((1 - θ) / 4), ⟨lt_min (by linarith) (by linarith [hθ.2]),
      (min_le_right _ _).trans_lt (by linarith [hθ.2])⟩, fun x hx ↦ ?_⟩
    have hxIcc : x ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hx.1, min_le_right (r / 2) ((1 - θ) / 4), hθ.1, hθ.2], hx.2⟩
    have hdx : dist x 1 < r := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
      have h1 : 1 - x ≤ min (r / 2) ((1 - θ) / 4) := by linarith [hx.1]
      exact h1.trans_lt ((min_le_left _ _).trans_lt (by linarith))
    have hdist := hr hxIcc hdx
    rw [Real.dist_eq, abs_lt] at hdist
    linarith [hdist.2]
  obtain ⟨δ₁, hδ₁, hd_le1⟩ := hnb1
  have hnbθ : ∃ δ ∈ Ioo (0 : ℝ) (min (θ / 3) ((1 - θ) / 3)),
      ∀ x ∈ Icc (θ - δ) (θ + δ), dΦ₀ θ / 2 ≤ dΦ₀ x := by
    obtain ⟨r, hr_pos, hr⟩ :=
      Metric.continuousWithinAt_iff.mp (hc_dΦ₀ θ (Ioo_subset_Icc_self hθ))
        (dΦ₀ θ / 2) (by linarith)
    refine ⟨min (r / 2) (min (θ / 4) ((1 - θ) / 4)),
      ⟨lt_min (by linarith) (lt_min (by linarith [hθ.1]) (by linarith [hθ.2])),
       lt_min ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith [hθ.1])))
         ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith [hθ.2])))⟩,
      fun x hx ↦ ?_⟩
    have hδ_le_r2 : min (r / 2) (min (θ / 4) ((1 - θ) / 4)) ≤ r / 2 := min_le_left _ _
    have hδ_le_θ4 : min (r / 2) (min (θ / 4) ((1 - θ) / 4)) ≤ θ / 4 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hδ_le_14 : min (r / 2) (min (θ / 4) ((1 - θ) / 4)) ≤ (1 - θ) / 4 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hxIcc : x ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hx.1, hθ.1, hδ_le_θ4], by linarith [hx.2, hθ.2, hδ_le_14]⟩
    have hdx : dist x θ < r := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1, hδ_le_r2], by linarith [hx.2, hδ_le_r2]⟩
    have hdist := hr hxIcc hdx
    rw [Real.dist_eq, abs_lt] at hdist
    linarith [hdist.1]
  obtain ⟨δ, hδ, hd_geθ⟩ := hnbθ
  have hlt_lo : δ₀ < θ - δ := by
    have h1 := hδ.2.trans_le (min_le_left _ _)
    linarith [hδ₀.2, hθ.1]
  have hlt_hi : θ + δ < 1 - δ₁ := by
    have h1 := hδ.2.trans_le (min_le_right _ _)
    linarith [hδ₁.2, hθ.2]
  have hsub_lo : Icc δ₀ (θ - δ) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc hδ₀.1.le (by linarith [hδ.1, hθ.2])
  obtain ⟨x₁, hx₁, hx₁_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlt_lo.le)
    (hc_Φ₀.mono hsub_lo)
  set m₁ : ℝ := -Φ₀ x₁
  have hm₁_pos : 0 < m₁ := neg_pos.mpr <| hΦ_neg x₁
    ⟨hδ₀.1.trans_le hx₁.1, hx₁.2.trans_lt (by linarith [hδ.1])⟩
  have hsub_hi : Icc (θ + δ) (1 - δ₁) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (by linarith [hθ.1, hδ.1]) (by linarith [hδ₁.1])
  obtain ⟨x₂, hx₂, hx₂_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlt_hi.le)
    (hc_Φ₀.mono hsub_hi)
  set m₂ : ℝ := Φ₀ x₂
  have hm₂_pos : 0 < m₂ := hΦ_pos x₂
    ⟨(by linarith [hδ.1] : θ < θ + δ).trans_le hx₂.1, hx₂.2.trans_lt (by linarith [hδ₁.1])⟩
  set η : ℝ := min (min (-dΦ₀ 0 / 4) (-dΦ₀ 1 / 4)) (min (dΦ₀ θ / 4) (min (m₁ / 2) (m₂ / 2)))
  have hη_pos : 0 < η := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have hη_d0 : η ≤ -dΦ₀ 0 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_d1 : η ≤ -dΦ₀ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_dθ : η ≤ dΦ₀ θ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_m1 : η ≤ m₁ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη_m2 : η ≤ m₂ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨η, hη_pos, fun ψ dψ hψ0 hψ1 hdψ hbd_val hbd_der ↦ ?_⟩
  have hc_ψ : ContinuousOn ψ (Icc (0 : ℝ) 1) := fun x hx ↦ (hdψ x hx).continuousWithinAt
  have hneg_reg0 : ∀ x ∈ Ioc (0 : ℝ) δ₀, ψ x < 0 := by
    have hsub0 : Icc (0 : ℝ) δ₀ ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc_right (hδ₀.2.le.trans (by linarith [hθ.1, hθ.2]))
    have hanti : StrictAntiOn ψ (Icc (0 : ℝ) δ₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 δ₀) (hc_ψ.mono hsub0) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hxIoo : x ∈ Ioo (0 : ℝ) 1 :=
        ⟨hx.1, lt_trans hx.2 (hδ₀.2.trans_le (by linarith [hθ.1, hθ.2]))⟩
      have hxI : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hxIoo
      have hd_eq : deriv ψ x = dψ x :=
        ((hdψ x hxI).hasDerivAt (Icc_mem_nhds hxIoo.1 hxIoo.2)).deriv
      have hd_le : dψ x ≤ dΦ₀ 0 / 4 := by
        have h1 := (abs_le.mp (hbd_der x hxI)).2
        have h2 := hd_le0 x (Ioo_subset_Icc_self hx)
        linarith
      linarith
    intro x hx
    rw [← hψ0]
    exact hanti (left_mem_Icc.mpr hδ₀.1.le) ⟨hx.1.le, hx.2⟩ hx.1
  have hpos_reg1 : ∀ x ∈ Ico (1 - δ₁) 1, 0 < ψ x := by
    have hsub1 : Icc (1 - δ₁) 1 ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc_left (by linarith [hδ₁.2, hθ.1, hθ.2])
    have hanti : StrictAntiOn ψ (Icc (1 - δ₁) 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc (1 - δ₁) 1) (hc_ψ.mono hsub1) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hxIoo : x ∈ Ioo (0 : ℝ) 1 :=
        ⟨(by linarith [hδ₁.2, hθ.1] : (0 : ℝ) < 1 - δ₁).trans hx.1, hx.2⟩
      have hxI : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hxIoo
      have hd_eq : deriv ψ x = dψ x :=
        ((hdψ x hxI).hasDerivAt (Icc_mem_nhds hxIoo.1 hxIoo.2)).deriv
      have hd_le : dψ x ≤ dΦ₀ 1 / 4 := by
        have h1 := (abs_le.mp (hbd_der x hxI)).2
        have h2 := hd_le1 x (Ioo_subset_Icc_self hx)
        linarith
      linarith
    intro x hx
    rw [← hψ1]
    exact hanti ⟨hx.1, hx.2.le⟩ (right_mem_Icc.mpr (by linarith [hδ₁.1])) hx.2
  have hneg_lo : ∀ x ∈ Icc δ₀ (θ - δ), ψ x < 0 := fun x hx ↦ by
    have hxI := hsub_lo hx
    have h1 := (abs_le.mp (hbd_val x hxI)).2
    have h2 : Φ₀ x ≤ -m₁ := by
      simp only [m₁, neg_neg]
      exact hx₁_max hx
    linarith
  have hpos_hi : ∀ x ∈ Icc (θ + δ) (1 - δ₁), 0 < ψ x := fun x hx ↦ by
    have hxI := hsub_hi hx
    have h1 := (abs_le.mp (hbd_val x hxI)).1
    have h2 : m₂ ≤ Φ₀ x := hx₂_min hx
    linarith
  have hsubθ : Icc (θ - δ) (θ + δ) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc
      (by have := hδ.2.trans_le (min_le_left _ _); linarith [hθ.1])
      (by have := hδ.2.trans_le (min_le_right _ _); linarith [hθ.2])
  have hstrict_θ : StrictMonoOn ψ (Icc (θ - δ) (θ + δ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (θ - δ) (θ + δ)) (hc_ψ.mono hsubθ)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hxIoo : x ∈ Ioo (0 : ℝ) 1 :=
      ⟨(by have := hδ.2.trans_le (min_le_left _ _); linarith [hθ.1] : (0 : ℝ) < θ - δ).trans hx.1,
       lt_trans hx.2 (by have := hδ.2.trans_le (min_le_right _ _); linarith [hθ.2])⟩
    have hxI : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hxIoo
    have hd_eq : deriv ψ x = dψ x :=
      ((hdψ x hxI).hasDerivAt (Icc_mem_nhds hxIoo.1 hxIoo.2)).deriv
    have h1 := (abs_le.mp (hbd_der x hxI)).1
    have h2 := hd_geθ x (Ioo_subset_Icc_self hx)
    linarith
  have hψ_left : ψ (θ - δ) < 0 := hneg_lo (θ - δ) ⟨hlt_lo.le, le_rfl⟩
  have hψ_right : 0 < ψ (θ + δ) := hpos_hi (θ + δ) ⟨le_rfl, hlt_hi.le⟩
  obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ := intermediate_value_Icc (by linarith [hδ.1]) (hc_ψ.mono hsubθ)
    ⟨hψ_left.le, hψ_right.le⟩
  have hx₀_Ioo : x₀ ∈ Ioo (0 : ℝ) 1 := by
    have h := hsubθ hx₀_mem
    refine ⟨lt_of_le_of_ne h.1 ?_, lt_of_le_of_ne h.2 ?_⟩
    · intro hx
      rw [← hx, hψ0] at hx₀_zero
      have := hδ.2.trans_le (min_le_left _ _)
      linarith [hx₀_mem.1, hθ.1]
    · intro hx
      rw [hx, hψ1] at hx₀_zero
      have := hδ.2.trans_le (min_le_right _ _)
      linarith [hx₀_mem.2, hθ.2]
  have hd_pos : 0 < dψ x₀ := by
    have h1 := (abs_le.mp (hbd_der x₀ (Ioo_subset_Icc_self hx₀_Ioo))).1
    have h2 := hd_geθ x₀ hx₀_mem
    linarith
  refine ⟨x₀, hx₀_Ioo, hx₀_zero, hd_pos, fun y hy hy_zero ↦ ?_⟩
  by_cases hy0 : y ≤ δ₀
  · exact absurd hy_zero (hneg_reg0 y ⟨hy.1, hy0⟩).ne
  by_cases hy_lo : y ≤ θ - δ
  · exact absurd hy_zero (hneg_lo y ⟨not_le.mp hy0 |>.le, hy_lo⟩).ne
  by_cases hy1 : 1 - δ₁ ≤ y
  · exact absurd hy_zero (hpos_reg1 y ⟨hy1, hy.2⟩).ne'
  by_cases hy_hi : θ + δ ≤ y
  · exact absurd hy_zero (hpos_hi y ⟨hy_hi, not_le.mp hy1 |>.le⟩).ne'
  have hy_mem : y ∈ Icc (θ - δ) (θ + δ) := ⟨(not_le.mp hy_lo).le, (not_le.mp hy_hi).le⟩
  exact hstrict_θ.injOn hy_mem hx₀_mem (hy_zero.trans hx₀_zero.symm)

/-! ### Small-period regime (`Proposition uniqueness`, Contri Theorem 1.3) -/

/-- Rescaling a `1`-periodic nonlinearity `f̂` by period `T > 0` via `f^T(t, p) = f̂(t / T, p)`
preserves the standing hypotheses `(H1')`, `(H2)`, `(H3)`, `(H4)`. -/
theorem hasBistableODEHyps_rescaled_inv {fhat : ℝ → ℝ → ℝ} {T : ℝ}
    (hreg : HasSpatialC2Regularity fhat) (hper : IsTimePeriodic fhat 1)
    (hzero : HasZeroBoundary fhat) (hneg : HasNegBoundaryMeanDeriv fhat 1) (hT : 0 < T) :
    HasBistableODEHyps (fun t p ↦ fhat (t / T) p) T := by
  obtain ⟨hcont_f, hslice, hcont_P, hcont_PP⟩ := hasSpatialC2Regularity_iff.mp hreg
  obtain ⟨_, h1per⟩ := isTimePeriodic_iff.mp hper
  let sc : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1 / T, q.2)
  have hsc_cont : Continuous sc := (continuous_fst.div_const T).prodMk continuous_snd
  have hsc_maps : MapsTo sc (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    fun _ hq ↦ ⟨div_nonneg hq.1 hT.le, hq.2⟩
  have hpP : ∀ t p, partialP (fun t' p' ↦ fhat (t' / T) p') t p = partialP fhat (t / T) p :=
    fun _ _ ↦ by rw [partialP_def, partialP_def]
  have hpPP : ∀ t p, partialPP (fun t' p' ↦ fhat (t' / T) p') t p = partialPP fhat (t / T) p :=
    fun t p ↦ by rw [partialPP_def, partialPP_def]; congr 1; funext q; exact hpP t q
  refine hasBistableODEHyps_iff.mpr ⟨hasSpatialC2Regularity_iff.mpr
    ⟨hcont_f.comp hsc_cont.continuousOn hsc_maps, fun t ht ↦ hslice (t / T) (div_nonneg ht hT.le),
     ?_, ?_⟩, isTimePeriodic_iff.mpr ⟨hT, fun t ht p hp ↦ ?_⟩,
     hasZeroBoundary_iff.mpr fun t ht ↦ (hasZeroBoundary_iff.mp hzero) (t / T)
       (div_nonneg ht hT.le), ?_⟩
  · simp_rw [hpP]; exact hcont_P.comp hsc_cont.continuousOn hsc_maps
  · simp_rw [hpPP]; exact hcont_PP.comp hsc_cont.continuousOn hsc_maps
  · rw [add_div, div_self hT.ne']; exact h1per (t / T) (div_nonneg ht hT.le) p hp
  · obtain ⟨hneg0, hneg1⟩ := hasNegBoundaryMeanDeriv_iff.mp hneg
    have hch (p : ℝ) : (1 / T) * (∫ t in (0 : ℝ)..T, partialP fhat (t / T) p) =
        ∫ s in (0 : ℝ)..1, partialP fhat s p := by
      have hc := intervalIntegral.integral_comp_div (fun s ↦ partialP fhat s p) hT.ne'
        (a := (0 : ℝ)) (b := T)
      rw [zero_div, div_self hT.ne', smul_eq_mul] at hc
      rw [hc]
      field_simp [hT.ne']
    rw [hasNegBoundaryMeanDeriv_iff]
    simp_rw [hpP, hch]
    simpa only [one_div, inv_one, one_mul] using And.intro hneg0 hneg1

private lemma abs_exp_sub_one_sub_id_le {a : ℝ} (ha : |a| ≤ 1 / 2) :
    |Real.exp a - 1 - a| ≤ 2 * a ^ 2 := by
  have hlo : 0 ≤ Real.exp a - 1 - a := by linarith [Real.add_one_le_exp a]
  rw [abs_of_nonneg hlo]
  have ha_le : a ≤ 1 / 2 := (abs_le.mp ha).2
  have hpos_1ma : 0 < 1 - a := by linarith
  have hexp_neg : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  have hexp_inv : Real.exp a ≤ (1 - a)⁻¹ := by
    have heq : Real.exp a = (Real.exp (-a))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [heq]
    exact (inv_le_inv₀ (Real.exp_pos _) hpos_1ma).mpr hexp_neg
  have halg : (1 - a)⁻¹ - 1 - a = a ^ 2 / (1 - a) := by
    field_simp [hpos_1ma.ne']
    ring
  have h2 : a ^ 2 / (1 - a) ≤ 2 * a ^ 2 := by
    rw [div_le_iff₀ hpos_1ma]
    nlinarith [sq_nonneg a]
  linarith

/-- **Proposition `uniqueness` (Contri Theorem 1.3)**: for any `1`-periodic nonlinearity `f̂`
satisfying `(H1')`, `(H3)`, `(H4b)`, and bistable mean `(H7)`
(`HasBistableMean (meanNonlinearity f̂ 1)`), there exists `T₀ > 0` such that for all
`T ∈ (0, T₀)`, `p' = f̂(t / T, p)` admits a unique `T`-periodic solution strictly in `(0, 1)`,
and this solution is not attractive. -/
theorem proposition_uniqueness {fhat : ℝ → ℝ → ℝ}
    (hreg : HasSpatialC2Regularity fhat) (hper : IsTimePeriodic fhat 1)
    (hzero : HasZeroBoundary fhat) (hneg : HasNegBoundaryMeanDeriv fhat 1)
    (hmean : HasBistableMean (meanNonlinearity fhat 1)) :
    ∃ T₀ > 0, ∀ T ∈ Ioo (0 : ℝ) T₀,
      ∃ pT : ℝ → ℝ, IsPeriodicOdefSol (fun t p ↦ fhat (t / T) p) T pT ∧
        (∀ t ∈ Ici (0 : ℝ), pT t ∈ Ioo (0 : ℝ) 1) ∧
        ¬ IsAttractivePeriodicSol (fun t p ↦ fhat (t / T) p) T pT ∧
        ∀ q : ℝ → ℝ, IsPeriodicOdefSol (fun t p ↦ fhat (t / T) p) T q →
          (∀ t ∈ Ici (0 : ℝ), q t ∈ Ioo (0 : ℝ) 1) →
          ∀ t ∈ Ici (0 : ℝ), q t = pT t := by
  have h1 : HasBistableODEHyps fhat 1 := hasBistableODEHyps_iff.mpr ⟨hreg, hper, hzero, hneg⟩
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := h1.exists_abs_le
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := h1.exists_partialP_abs_le
  obtain ⟨M₂, hM₂_pos, hM₂⟩ := h1.exists_partialPP_abs_le
  obtain ⟨Lf, hLf⟩ := h1.exists_lipschitzOn
  obtain ⟨θ, hθ, _, _, _, hm_lo, hm_hi, hdmθ⟩ := hasBistableMean_iff.mp hmean
  let dΦ₀ : ℝ → ℝ := fun α ↦ ∫ s in (0 : ℝ)..1, partialP fhat s α
  have hd_eq : ∀ α ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (meanNonlinearity fhat 1) (dΦ₀ α) (Icc (0 : ℝ) 1) α := fun α hα ↦ by
    simpa only [dΦ₀, one_div_one, one_mul] using
      hasDerivWithinAt_meanNonlinearity hreg zero_lt_one hα
  have hc_dΦ₀ : ContinuousOn dΦ₀ (Icc (0 : ℝ) 1) := by
    simpa only [dΦ₀, one_div_one, one_mul] using
      continuousOn_meanNonlinearity_deriv hreg zero_lt_one
  have hd0 : dΦ₀ 0 < 0 := by
    simpa only [dΦ₀, one_div_one, one_mul] using (hasNegBoundaryMeanDeriv_iff.mp hneg).1
  have hd1 : dΦ₀ 1 < 0 := by
    simpa only [dΦ₀, one_div_one, one_mul] using (hasNegBoundaryMeanDeriv_iff.mp hneg).2
  have hdθ_pos : 0 < dΦ₀ θ := by
    have heq := (hd_eq θ (Ioo_subset_Icc_self hθ)).derivWithin
      (uniqueDiffOn_Icc_zero_one θ (Ioo_subset_Icc_self hθ))
    linarith
  obtain ⟨η, hη_pos, huniq_c1⟩ := exists_unique_zero_of_c1_near_bistable hθ hd_eq hc_dΦ₀
    hm_lo hm_hi hd0 hdθ_pos hd1
  set K : ℝ := (Lf : ℝ) * M₀ + 2 * M₁ ^ 2 * 1 + M₂ * M₀ + 1
  have hK_pos : 0 < K := by positivity
  set T₀ : ℝ := min (1 / (2 * M₁)) (η / K)
  have hT₀_pos : 0 < T₀ := lt_min (by positivity) (div_pos hη_pos hK_pos)
  refine ⟨T₀, hT₀_pos, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := hT.1
  have hfT : HasBistableODEHyps (fun t p ↦ fhat (t / T) p) T :=
    hasBistableODEHyps_rescaled_inv hreg hper hzero hneg hT_pos
  let fT : ℝ → ℝ → ℝ := fun t p ↦ fhat (t / T) p
  let ψ : ℝ → ℝ := fun α ↦ poincareDisp fT T α / T
  let dψ : ℝ → ℝ := fun α ↦
    (Real.exp (∫ t in (0 : ℝ)..T, partialP fT t (odefFlow fT 0 α t)) - 1) / T
  have hψ0 : ψ 0 = 0 := by
    rw [show ψ 0 = poincareDisp fT T 0 / T from rfl, poincareDisp_zero hfT, zero_div]
  have hψ1 : ψ 1 = 0 := by
    rw [show ψ 1 = poincareDisp fT T 1 / T from rfl, poincareDisp_one hfT, zero_div]
  have hdψ : ∀ α ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ (dψ α) (Icc (0 : ℝ) 1) α := fun α hα ↦ by
    have hmap := (hasDerivWithinAt_poincareMap hfT hα).sub (hasDerivWithinAt_id α (Icc 0 1))
    have hdisp : HasDerivWithinAt (poincareDisp fT T)
        (Real.exp (∫ t in (0 : ℝ)..T, partialP fT t (odefFlow fT 0 α t)) - 1) (Icc 0 1) α :=
      hmap.congr (fun x _ ↦ poincareDisp_def fT T x) (poincareDisp_def fT T α)
    exact (hdisp.div_const T).congr (fun _ _ ↦ rfl) rfl
  have hflow_close : ∀ α ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T,
      |odefFlow fT 0 α t - α| ≤ M₀ * T := fun α hα t ht ↦ by
    obtain ⟨hsol, hinit⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hfT le_rfl hα)
    obtain ⟨hmem, hderiv⟩ := isOdefSol_iff.mp hsol
    have hcont_fT := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hfT).1).1
    have hp_cont : ContinuousOn (odefFlow fT 0 α) (Ici 0) :=
      fun s hs ↦ (hderiv s hs).continuousWithinAt
    have hfp_cont : ContinuousOn (fun s ↦ fT s (odefFlow fT 0 α s)) (Icc 0 t) :=
      (hcont_fT.comp (continuousOn_id.prodMk hp_cont) fun s hs ↦ ⟨hs, hmem s hs⟩).mono
        Icc_subset_Ici_self
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hp_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ (hderiv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
      (hfp_cont.intervalIntegrable_of_Icc ht.1)
    rw [hinit] at hftc
    have hbd_int : ∀ s ∈ uIoc (0 : ℝ) t, ‖fT s (odefFlow fT 0 α s)‖ ≤ M₀ := fun s hs ↦ by
      rw [uIoc_of_le ht.1] at hs
      rw [Real.norm_eq_abs]
      exact hM₀ (s / T) (div_nonneg hs.1.le hT_pos.le) _ (hmem s hs.1.le)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd_int
    rw [Real.norm_eq_abs, hftc, sub_zero, abs_of_nonneg ht.1] at hint
    exact hint.trans (mul_le_mul_of_nonneg_left ht.2 hM₀_pos.le)
  have hbd_val : ∀ α ∈ Icc (0 : ℝ) 1, |ψ α - meanNonlinearity fhat 1 α| ≤ η := fun α hα ↦ by
    obtain ⟨hsol, hinit⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hfT le_rfl hα)
    obtain ⟨hmem, hderiv⟩ := isOdefSol_iff.mp hsol
    have hcont_fT := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hfT).1).1
    have hp_cont : ContinuousOn (odefFlow fT 0 α) (Ici 0) :=
      fun s hs ↦ (hderiv s hs).continuousWithinAt
    have hfp_cont : ContinuousOn (fun s ↦ fT s (odefFlow fT 0 α s)) (Icc 0 T) :=
      (hcont_fT.comp (continuousOn_id.prodMk hp_cont) fun s hs ↦ ⟨hs, hmem s hs⟩).mono
        Icc_subset_Ici_self
    have hfx_cont : ContinuousOn (fun s ↦ fT s α) (Icc 0 T) :=
      (hcont_fT.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨hs, hα⟩).mono Icc_subset_Ici_self
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT_pos.le
      (hp_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ (hderiv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
      (hfp_cont.intervalIntegrable_of_Icc hT_pos.le)
    rw [hinit, ← poincareMap_def, ← poincareDisp_def] at hftc
    have hmean_T : meanNonlinearity fhat 1 α = (1 / T) * ∫ s in (0 : ℝ)..T, fT s α := by
      have h1 := intervalIntegral.integral_comp_div (fun u ↦ fhat u α) hT_pos.ne'
        (a := (0 : ℝ)) (b := T)
      rw [zero_div, div_self hT_pos.ne', smul_eq_mul] at h1
      rw [meanNonlinearity_def, one_div_one, one_mul,
        show (fun s ↦ fT s α) = fun s ↦ fhat (s / T) α from rfl, h1]
      field_simp [hT_pos.ne']
    have hsub : ψ α - meanNonlinearity fhat 1 α =
        (1 / T) * ∫ s in (0 : ℝ)..T, (fT s (odefFlow fT 0 α s) - fT s α) := by
      rw [show ψ α = (1 / T) * poincareDisp fT T α by simp [ψ, div_eq_mul_inv, mul_comm],
        ← hftc, hmean_T, ← mul_sub,
        ← intervalIntegral.integral_sub (hfp_cont.intervalIntegrable_of_Icc hT_pos.le)
          (hfx_cont.intervalIntegrable_of_Icc hT_pos.le)]
    have hbd_int : ∀ s ∈ uIoc (0 : ℝ) T,
        ‖fT s (odefFlow fT 0 α s) - fT s α‖ ≤ (Lf : ℝ) * M₀ * T := fun s hs ↦ by
      rw [uIoc_of_le hT_pos.le] at hs
      have hs0 : 0 ≤ s := hs.1.le
      have hlip := (hLf (s / T) (div_nonneg hs0 hT_pos.le)).dist_le_mul
        (odefFlow fT 0 α s) (hmem s hs0) α hα
      rw [Real.dist_eq, Real.dist_eq, ← Real.norm_eq_abs] at hlip
      exact hlip.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hflow_close α hα s ⟨hs0, hs.2⟩) Lf.coe_nonneg)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd_int
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT_pos] at hint
    rw [hsub, abs_mul, abs_of_pos (one_div_pos.mpr hT_pos)]
    have hT_K : T ≤ η / K := hT.2.le.trans (min_le_right _ _)
    have hT_le : (Lf : ℝ) * M₀ * T ≤ K * T := by
      refine mul_le_mul_of_nonneg_right ?_ hT_pos.le
      have : 0 ≤ 2 * M₁ ^ 2 * 1 + M₂ * M₀ + 1 := by positivity
      dsimp only [K]
      linarith
    calc (1 / T) * |∫ s in (0 : ℝ)..T, (fT s (odefFlow fT 0 α s) - fT s α)|
        ≤ (1 / T) * ((Lf : ℝ) * M₀ * T * T) :=
          mul_le_mul_of_nonneg_left hint (one_div_nonneg.mpr hT_pos.le)
      _ = (Lf : ℝ) * M₀ * T := by field_simp [hT_pos.ne']
      _ ≤ K * T := hT_le
      _ ≤ K * (η / K) := mul_le_mul_of_nonneg_left hT_K hK_pos.le
      _ = η := mul_div_cancel₀ η hK_pos.ne'
  have hbd_der : ∀ α ∈ Icc (0 : ℝ) 1, |dψ α - dΦ₀ α| ≤ η := fun α hα ↦ by
    set A : ℝ := ∫ s in (0 : ℝ)..T, partialP fT s (odefFlow fT 0 α s)
    obtain ⟨hsol, _⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hfT le_rfl hα)
    obtain ⟨hmem, hderiv⟩ := isOdefSol_iff.mp hsol
    have hcont_P_fT := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hfT).1).2.2.1
    have hp_cont : ContinuousOn (odefFlow fT 0 α) (Ici 0) :=
      fun s hs ↦ (hderiv s hs).continuousWithinAt
    have hP1_cont : ContinuousOn (fun s ↦ partialP fT s (odefFlow fT 0 α s)) (Icc 0 T) :=
      (hcont_P_fT.comp (continuousOn_id.prodMk hp_cont) fun s hs ↦ ⟨hs, hmem s hs⟩).mono
        Icc_subset_Ici_self
    have hP0_cont : ContinuousOn (fun s ↦ partialP fT s α) (Icc 0 T) :=
      (hcont_P_fT.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨hs, hα⟩).mono Icc_subset_Ici_self
    have hpP_eq : ∀ t p, partialP fT t p = partialP fhat (t / T) p := fun _ _ ↦ by
      rw [partialP_def, partialP_def]
    have hA_abs : |A| ≤ M₁ * T := by
      rw [← Real.norm_eq_abs]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun s ↦ partialP fT s (odefFlow fT 0 α s)) (C := M₁) fun s hs ↦ by
        rw [uIoc_of_le hT_pos.le] at hs
        rw [Real.norm_eq_abs, hpP_eq]
        exact hM₁ (s / T) (div_nonneg hs.1.le hT_pos.le) _ (hmem s hs.1.le)
      simpa only [sub_zero, abs_of_pos hT_pos] using hbd
    have hA_half : |A| ≤ 1 / 2 := by
      have h1 : T ≤ 1 / (2 * M₁) := hT.2.le.trans (min_le_left _ _)
      calc |A| ≤ M₁ * T := hA_abs
        _ ≤ M₁ * (1 / (2 * M₁)) := mul_le_mul_of_nonneg_left h1 hM₁_pos.le
        _ = 1 / 2 := by field_simp [hM₁_pos.ne']
    have hexp_rem : |(Real.exp A - 1 - A) / T| ≤ 2 * M₁ ^ 2 * T := by
      rw [abs_div, abs_of_pos hT_pos, div_le_iff₀ hT_pos]
      have hsq : A ^ 2 ≤ (M₁ * T) ^ 2 := by
        rw [← sq_abs A]
        exact pow_le_pow_left₀ (abs_nonneg _) hA_abs 2
      calc |Real.exp A - 1 - A| ≤ 2 * A ^ 2 := abs_exp_sub_one_sub_id_le hA_half
        _ ≤ 2 * (M₁ * T) ^ 2 := by gcongr
        _ = (2 * M₁ ^ 2 * T) * T := by ring
    have hdΦ₀_T : dΦ₀ α = (1 / T) * ∫ s in (0 : ℝ)..T, partialP fT s α := by
      have h1 := intervalIntegral.integral_comp_div (fun u ↦ partialP fhat u α) hT_pos.ne'
        (a := (0 : ℝ)) (b := T)
      rw [zero_div, div_self hT_pos.ne', smul_eq_mul] at h1
      simp_rw [hpP_eq]
      rw [h1]
      dsimp only [dΦ₀]
      field_simp [hT_pos.ne']
    have hAT_sub : |A / T - dΦ₀ α| ≤ M₂ * M₀ * T := by
      have heq_sub : A / T - dΦ₀ α =
          (1 / T) * ∫ s in (0 : ℝ)..T, (partialP fT s (odefFlow fT 0 α s) - partialP fT s α) := by
        rw [hdΦ₀_T, div_eq_mul_inv, show A * T⁻¹ = (1 / T) * A by ring, ← mul_sub,
          ← intervalIntegral.integral_sub (hP1_cont.intervalIntegrable_of_Icc hT_pos.le)
            (hP0_cont.intervalIntegrable_of_Icc hT_pos.le)]
      have hbd_int : ∀ s ∈ uIoc (0 : ℝ) T,
          ‖partialP fT s (odefFlow fT 0 α s) - partialP fT s α‖ ≤ M₂ * M₀ * T := fun s hs ↦ by
        rw [uIoc_of_le hT_pos.le] at hs
        have hslice_s := (hasSpatialC2Regularity_iff.mp hreg).2.1 (s / T)
          (div_nonneg hs.1.le hT_pos.le)
        obtain ⟨d, hd, hmvt, _⟩ := partialP_mvt' hslice_s hα (hmem s hs.1.le)
        have hmvt' : partialP fT s (odefFlow fT 0 α s) - partialP fT s α =
            partialPP fhat (s / T) d * (odefFlow fT 0 α s - α) := by
          simpa only [partialP_def, partialPP_def] using hmvt
        rw [Real.norm_eq_abs, hmvt', abs_mul]
        calc |partialPP fhat (s / T) d| * |odefFlow fT 0 α s - α|
            ≤ M₂ * (M₀ * T) := mul_le_mul (hM₂ _ (div_nonneg hs.1.le hT_pos.le) d hd)
              (hflow_close α hα s ⟨hs.1.le, hs.2⟩) (abs_nonneg _) hM₂_pos.le
          _ = M₂ * M₀ * T := by ring
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd_int
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT_pos] at hint
      rw [heq_sub, abs_mul, abs_of_pos (one_div_pos.mpr hT_pos)]
      calc (1 / T) * |∫ s in (0 : ℝ)..T, (partialP fT s (odefFlow fT 0 α s) - partialP fT s α)|
          ≤ (1 / T) * (M₂ * M₀ * T * T) :=
            mul_le_mul_of_nonneg_left hint (one_div_nonneg.mpr hT_pos.le)
        _ = M₂ * M₀ * T := by field_simp [hT_pos.ne']
    have hsplit : dψ α - dΦ₀ α = (Real.exp A - 1 - A) / T + (A / T - dΦ₀ α) := by
      dsimp only [dψ, A]; ring
    have hT_K : T ≤ η / K := hT.2.le.trans (min_le_right _ _)
    have hsum_le : 2 * M₁ ^ 2 * T + M₂ * M₀ * T ≤ K * T := by
      have hK_le : 2 * M₁ ^ 2 + M₂ * M₀ ≤ K := by
        dsimp only [K]
        linarith [mul_nonneg Lf.coe_nonneg hM₀_pos.le]
      calc 2 * M₁ ^ 2 * T + M₂ * M₀ * T = (2 * M₁ ^ 2 + M₂ * M₀) * T := by ring
        _ ≤ K * T := mul_le_mul_of_nonneg_right hK_le hT_pos.le
    calc |dψ α - dΦ₀ α| ≤ |(Real.exp A - 1 - A) / T| + |A / T - dΦ₀ α| :=
          hsplit ▸ abs_add_le _ _
      _ ≤ 2 * M₁ ^ 2 * T + M₂ * M₀ * T := add_le_add hexp_rem hAT_sub
      _ ≤ K * T := hsum_le
      _ ≤ K * (η / K) := mul_le_mul_of_nonneg_left hT_K hK_pos.le
      _ = η := mul_div_cancel₀ η hK_pos.ne'
  obtain ⟨x₀, hx₀, hψx₀, hdψ_pos, hx₀_uniq⟩ := huniq_c1 ψ dψ hψ0 hψ1 hdψ hbd_val hbd_der
  have hfix : poincareMap fT T x₀ = x₀ := by
    have h0 : poincareDisp fT T x₀ = 0 := by
      have : poincareDisp fT T x₀ / T = 0 := hψx₀
      exact (div_eq_zero_iff.mp this).resolve_right hT_pos.ne'
    have hd := poincareDisp_def fT T x₀
    linarith
  have hpT_per : IsPeriodicOdefSol fT T (odefFlow fT 0 x₀) :=
    (isPeriodicOdefSol_iff_poincareMap_fixed hfT (Ioo_subset_Icc_self hx₀)).mp hfix
  have hpT_init : odefFlow fT 0 x₀ 0 = x₀ :=
    (isOdefSolFrom_iff.mp (odefFlow_spec hfT le_rfl (Ioo_subset_Icc_self hx₀))).2
  have hpT_Ioo : ∀ t ∈ Ici (0 : ℝ), odefFlow fT 0 x₀ t ∈ Ioo (0 : ℝ) 1 :=
    isOdefSol_mem_Ioo hfT le_rfl (isPeriodicOdefSol_iff.mp hpT_per).1 (hpT_init.symm ▸ hx₀)
  have hlam : principalEigenvalue fT T (odefFlow fT 0 x₀) < 0 := by
    have hdψ_num : 0 < Real.exp (∫ t in (0 : ℝ)..T, partialP fT t (odefFlow fT 0 x₀ t)) - 1 := by
      exact (div_pos_iff_of_pos_right hT_pos).mp hdψ_pos
    have hint_pos : 0 < ∫ t in (0 : ℝ)..T, partialP fT t (odefFlow fT 0 x₀ t) :=
      Real.exp_lt_exp.mp (by simpa only [Real.exp_zero] using by linarith)
    rw [principalEigenvalue_def]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (one_div_pos.mpr hT_pos)) hint_pos
  refine ⟨odefFlow fT 0 x₀, hpT_per, hpT_Ioo,
    not_isAttractivePeriodicSol_of_principalEigenvalue_neg hfT hpT_per hlam,
    fun q hq hq_Ioo t ht ↦ ?_⟩
  have hq0_zero : ψ (q 0) = 0 := by
    rw [show ψ (q 0) = poincareDisp fT T (q 0) / T from rfl, poincareDisp_def,
      hq.poincareMap_fixed hfT, sub_self, zero_div]
  have hq0_eq : q 0 = x₀ := hx₀_uniq (q 0) (hq_Ioo 0 le_rfl) hq0_zero
  have hq_flow := isOdefSolFrom_eq_odefFlow hfT le_rfl
    (isOdefSolFrom_iff.mpr ⟨(isPeriodicOdefSol_iff.mp hq).1, rfl⟩) t ht
  rwa [hq0_eq] at hq_flow

/-! ### Perturbed nonlinearity regime (`Proposition perturbed`, Contri Theorem 1.5 & Prop 6.2) -/

/-- Quantitative Grönwall stability (Contri Proposition 6.2): if `|∂_p f₀ - ∂_p f₁| ≤ δ` on
`[0, T] × [0, 1]`, then `|p₀(t; α) - p₁(t; α)| ≤ T * exp(L_{f₀} * T) * δ` for all
`t ∈ [0, T]` and `α ∈ [0, 1]`. -/
theorem odefFlow_sub_le_of_partialP_sub_le {f₀ f₁ : ℝ → ℝ → ℝ} {T δ : ℝ} {Lf₀ : ℝ≥0}
    (hf₀ : HasBistableODEHyps f₀ T) (hf₁ : HasBistableODEHyps f₁ T)
    (hLf₀ : ∀ t ∈ Ici (0 : ℝ), LipschitzOnWith Lf₀ (f₀ t) (Icc (0 : ℝ) 1))
    (hδ : ∀ t ∈ Icc (0 : ℝ) T, ∀ p ∈ Icc (0 : ℝ) 1, |partialP f₀ t p - partialP f₁ t p| ≤ δ)
    {α t : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) T) :
    |odefFlow f₀ 0 α t - odefFlow f₁ 0 α t| ≤ (T * Real.exp ((Lf₀ : ℝ) * T)) * δ := by
  have hT := period_pos_u hf₀
  have hδ_nn : 0 ≤ δ :=
    (abs_nonneg _).trans (hδ 0 (left_mem_Icc.mpr hT.le) 0 (left_mem_Icc.mpr zero_le_one))
  obtain ⟨hs0, hi0⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf₀ le_rfl hα)
  obtain ⟨hs1, hi1⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf₁ le_rfl hα)
  obtain ⟨hm0, hd0⟩ := isOdefSol_iff.mp hs0
  obtain ⟨hm1, hd1⟩ := isOdefSol_iff.mp hs1
  have hcont_f0 := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf₀).1).1
  have hcont_f1 := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf₁).1).1
  have hp0_cont : ContinuousOn (odefFlow f₀ 0 α) (Ici 0) :=
    fun s hs ↦ (hd0 s hs).continuousWithinAt
  have hp1_cont : ContinuousOn (odefFlow f₁ 0 α) (Ici 0) :=
    fun s hs ↦ (hd1 s hs).continuousWithinAt
  have hy_cont : ContinuousOn (fun s ↦ |odefFlow f₀ 0 α s - odefFlow f₁ 0 α s|) (Icc 0 T) :=
    ((hp0_cont.sub hp1_cont).abs).mono Icc_subset_Ici_self
  have hslice0 := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf₀).1).2.1
  have hslice1 := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf₁).1).2.1
  have hzb0 := hasZeroBoundary_iff.mp (hasBistableODEHyps_iff.mp hf₀).2.2.1
  have hzb1 := hasZeroBoundary_iff.mp (hasBistableODEHyps_iff.mp hf₁).2.2.1
  have hf_diff : ∀ s ∈ Icc (0 : ℝ) T, ∀ p ∈ Icc (0 : ℝ) 1, |f₀ s p - f₁ s p| ≤ δ := by
    intro s hs p hp
    rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
    · rw [(hzb0 s hs.1).1, (hzb1 s hs.1).1, sub_self, abs_zero]
      exact hδ_nn
    have hdiff_s : ContDiffOn ℝ 2 (fun q ↦ f₀ s q - f₁ s q) (Icc (0 : ℝ) 1) :=
      (hslice0 s hs.1).sub (hslice1 s hs.1)
    have hsub : Icc (0 : ℝ) p ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hp.2
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun q ↦ f₀ s q - f₁ s q) hp_pos
      (hdiff_s.continuousOn.mono hsub)
      ((hdiff_s.differentiableOn (by norm_num)).mono (Ioo_subset_Icc_self.trans hsub))
    have hcIoo : c ∈ Ioo (0 : ℝ) 1 := ⟨hc.1, hc.2.trans_le hp.2⟩
    have hcIcc : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hcIoo
    have hder : deriv (fun q ↦ f₀ s q - f₁ s q) c = partialP f₀ s c - partialP f₁ s c := by
      have hda0 := (((hslice0 s hs.1).contDiffWithinAt hcIcc).differentiableWithinAt
        (by simp)).differentiableAt (Icc_mem_nhds hcIoo.1 hcIoo.2) |>.hasDerivAt
      have hda1 := (((hslice1 s hs.1).contDiffWithinAt hcIcc).differentiableWithinAt
        (by simp)).differentiableAt (Icc_mem_nhds hcIoo.1 hcIoo.2) |>.hasDerivAt
      have heq0 : deriv (f₀ s) c = partialP f₀ s c := by
        rw [partialP_def]
        exact (hda0.hasDerivWithinAt (s := Icc 0 1)).derivWithin
          (uniqueDiffOn_Icc_zero_one c hcIcc) |>.symm
      have heq1 : deriv (f₁ s) c = partialP f₁ s c := by
        rw [partialP_def]
        exact (hda1.hasDerivWithinAt (s := Icc 0 1)).derivWithin
          (uniqueDiffOn_Icc_zero_one c hcIcc) |>.symm
      have hda := hda0.sub hda1
      rw [heq0, heq1] at hda
      exact (hda.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).deriv
    have heq_sub : f₀ s p - f₁ s p = (partialP f₀ s c - partialP f₁ s c) * p := by
      have h0 : f₀ s 0 - f₁ s 0 = 0 := by rw [(hzb0 s hs.1).1, (hzb1 s hs.1).1, sub_self]
      rw [hder, h0, sub_zero, sub_zero] at hslope
      exact ((eq_div_iff hp_pos.ne').mp hslope).symm
    rw [heq_sub, abs_mul, abs_of_pos hp_pos]
    calc |partialP f₀ s c - partialP f₁ s c| * p
        ≤ δ * 1 := mul_le_mul (hδ s hs c hcIcc) hp.2 hp_pos.le hδ_nn
      _ = δ := mul_one _
  have hgr : ∀ r ∈ Icc (0 : ℝ) T,
      |odefFlow f₀ 0 α r - odefFlow f₁ 0 α r| ≤
        T * δ + ∫ s in (0 : ℝ)..r, (Lf₀ : ℝ) * |odefFlow f₀ 0 α s - odefFlow f₁ 0 α s| := by
    intro r hr
    have hf0_c : ContinuousOn (fun s ↦ f₀ s (odefFlow f₀ 0 α s)) (Icc 0 r) :=
      (hcont_f0.comp (continuousOn_id.prodMk hp0_cont) fun s hs ↦ ⟨hs, hm0 s hs⟩).mono
        Icc_subset_Ici_self
    have hf1_c : ContinuousOn (fun s ↦ f₁ s (odefFlow f₁ 0 α s)) (Icc 0 r) :=
      (hcont_f1.comp (continuousOn_id.prodMk hp1_cont) fun s hs ↦ ⟨hs, hm1 s hs⟩).mono
        Icc_subset_Ici_self
    have hi0_r : IntervalIntegrable (fun s ↦ f₀ s (odefFlow f₀ 0 α s)) volume 0 r :=
      hf0_c.intervalIntegrable_of_Icc hr.1
    have hi1_r : IntervalIntegrable (fun s ↦ f₁ s (odefFlow f₁ 0 α s)) volume 0 r :=
      hf1_c.intervalIntegrable_of_Icc hr.1
    have hftc0 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
      (hp0_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ (hd0 s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)) hi0_r
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
      (hp1_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ (hd1 s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)) hi1_r
    have hdiff_r : odefFlow f₀ 0 α r - odefFlow f₁ 0 α r =
        ∫ s in (0 : ℝ)..r, (f₀ s (odefFlow f₀ 0 α s) - f₁ s (odefFlow f₁ 0 α s)) := by
      rw [intervalIntegral.integral_sub hi0_r hi1_r]; linarith [hftc0, hftc1, hi0, hi1]
    have habs_r : |odefFlow f₀ 0 α r - odefFlow f₁ 0 α r| ≤
        ∫ s in (0 : ℝ)..r, |f₀ s (odefFlow f₀ 0 α s) - f₁ s (odefFlow f₁ 0 α s)| := by
      rw [hdiff_r, ← Real.norm_eq_abs]
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
        (f := fun s ↦ f₀ s (odefFlow f₀ 0 α s) - f₁ s (odefFlow f₁ 0 α s)) hr.1
    have hmaj_i : IntervalIntegrable
        (fun s ↦ (Lf₀ : ℝ) * |odefFlow f₀ 0 α s - odefFlow f₁ 0 α s| + δ) volume 0 r :=
      (((hy_cont.mono (Icc_subset_Icc_right hr.2)).const_mul (Lf₀ : ℝ)).add
        continuousOn_const).intervalIntegrable_of_Icc hr.1
    have hpt : ∀ s ∈ Icc (0 : ℝ) r,
        |f₀ s (odefFlow f₀ 0 α s) - f₁ s (odefFlow f₁ 0 α s)| ≤
          (Lf₀ : ℝ) * |odefFlow f₀ 0 α s - odefFlow f₁ 0 α s| + δ := fun s hs ↦ by
      have hlip := (hLf₀ s hs.1).dist_le_mul (odefFlow f₀ 0 α s) (hm0 s hs.1)
        (odefFlow f₁ 0 α s) (hm1 s hs.1)
      rw [Real.dist_eq, Real.dist_eq] at hlip
      have hdf := hf_diff s ⟨hs.1, hs.2.trans hr.2⟩ (odefFlow f₁ 0 α s) (hm1 s hs.1)
      calc |f₀ s (odefFlow f₀ 0 α s) - f₁ s (odefFlow f₁ 0 α s)|
          = |(f₀ s (odefFlow f₀ 0 α s) - f₀ s (odefFlow f₁ 0 α s)) +
              (f₀ s (odefFlow f₁ 0 α s) - f₁ s (odefFlow f₁ 0 α s))| := by ring_nf
        _ ≤ |f₀ s (odefFlow f₀ 0 α s) - f₀ s (odefFlow f₁ 0 α s)| +
              |f₀ s (odefFlow f₁ 0 α s) - f₁ s (odefFlow f₁ 0 α s)| := abs_add_le _ _
        _ ≤ (Lf₀ : ℝ) * |odefFlow f₀ 0 α s - odefFlow f₁ 0 α s| + δ := add_le_add hlip hdf
    have hdiff_abs_c :
        ContinuousOn (fun s ↦ |f₀ s (odefFlow f₀ 0 α s) - f₁ s (odefFlow f₁ 0 α s)|) (Icc 0 r) :=
      fun s hs ↦ ((hf0_c s hs).sub (hf1_c s hs)).abs
    have hmono := intervalIntegral.integral_mono_on hr.1
      (hdiff_abs_c.intervalIntegrable_of_Icc hr.1) hmaj_i hpt
    have hadd_i := intervalIntegral.integral_add
      (((hy_cont.mono (Icc_subset_Icc_right hr.2)).const_mul (Lf₀ : ℝ)).intervalIntegrable_of_Icc
        (μ := volume) hr.1)
      (intervalIntegrable_const (c := δ))
    rw [hadd_i, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have hrδ : r * δ ≤ T * δ := mul_le_mul_of_nonneg_right hr.2 hδ_nn
    linarith [habs_r, hmono, hrδ]
  have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hy_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Filter.Eventually.of_forall fun _ ↦ Lf₀.coe_nonneg) hgr t ht
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hres
  have hexp_le : Real.exp (t * (Lf₀ : ℝ)) ≤ Real.exp ((Lf₀ : ℝ) * T) :=
    Real.exp_le_exp.mpr (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left ht.2 Lf₀.coe_nonneg)
  calc |odefFlow f₀ 0 α t - odefFlow f₁ 0 α t|
      ≤ (T * δ) * Real.exp (t * (Lf₀ : ℝ)) := hres
    _ ≤ (T * δ) * Real.exp ((Lf₀ : ℝ) * T) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (T * Real.exp ((Lf₀ : ℝ) * T)) * δ := by ring

/-- Quantitative Poincaré-map perturbation bound (Contri Proposition 6.2). -/
theorem poincareMap_sub_le_of_partialP_sub_le {f₀ f₁ : ℝ → ℝ → ℝ} {T δ : ℝ} {Lf₀ : ℝ≥0}
    (hf₀ : HasBistableODEHyps f₀ T) (hf₁ : HasBistableODEHyps f₁ T)
    (hLf₀ : ∀ t ∈ Ici (0 : ℝ), LipschitzOnWith Lf₀ (f₀ t) (Icc (0 : ℝ) 1))
    (hδ : ∀ t ∈ Icc (0 : ℝ) T, ∀ p ∈ Icc (0 : ℝ) 1, |partialP f₀ t p - partialP f₁ t p| ≤ δ)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    |poincareMap f₀ T α - poincareMap f₁ T α| ≤ (T * Real.exp ((Lf₀ : ℝ) * T)) * δ := by
  rw [poincareMap_def, poincareMap_def]
  exact odefFlow_sub_le_of_partialP_sub_le hf₀ hf₁ hLf₀ hδ hα ⟨(period_pos_u hf₀).le, le_rfl⟩

/-- **Proposition `perturbed` (Contri Theorem 1.5)**: if `(H1')`–`(H4)` hold for `f₀` and `f_ε`,
`f₀` has a unique `T`-periodic solution `pT` in `(0, 1)` with negative principal eigenvalue
`(1/T) ∫₀ᵀ ∂_p f₀(t, pT(t)) dt > 0`, and `|∂_p f₀ - ∂_p f_ε| ≤ err(ε) → 0` as `ε → 0⁺`, then
for all sufficiently small `ε > 0`, `p' = f_ε(t, p)` also has a unique non-attractive `T`-periodic
solution in `(0, 1)`. -/
theorem proposition_perturbed {f₀ : ℝ → ℝ → ℝ} {fε : ℝ → ℝ → ℝ → ℝ} {err : ℝ → ℝ} {T : ℝ}
    {pT : ℝ → ℝ}
    (hf₀ : HasBistableODEHyps f₀ T) (hfε : ∀ ε > 0, HasBistableODEHyps (fε ε) T)
    (herr_lim : Tendsto err (𝓝[>] (0 : ℝ)) (𝓝 0))
    (herr_bd : ∀ ε > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ p ∈ Icc (0 : ℝ) 1,
      |partialP f₀ t p - partialP (fε ε) t p| ≤ err ε)
    (hpT : IsPeriodicOdefSol f₀ T pT) (hpT_Ioo : ∀ t ∈ Ici (0 : ℝ), pT t ∈ Ioo (0 : ℝ) 1)
    (hpT_uniq : ∀ q : ℝ → ℝ, IsPeriodicOdefSol f₀ T q →
      (∀ t ∈ Ici (0 : ℝ), q t ∈ Ioo (0 : ℝ) 1) → ∀ t ∈ Ici (0 : ℝ), q t = pT t)
    (hneg_eig : 0 < (1 / T) * ∫ t in (0 : ℝ)..T, partialP f₀ t (pT t)) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∃ pε : ℝ → ℝ, IsPeriodicOdefSol (fε ε) T pε ∧
        (∀ t ∈ Ici (0 : ℝ), pε t ∈ Ioo (0 : ℝ) 1) ∧
        ¬ IsAttractivePeriodicSol (fε ε) T pε ∧
        ∀ q : ℝ → ℝ, IsPeriodicOdefSol (fε ε) T q →
          (∀ t ∈ Ici (0 : ℝ), q t ∈ Ioo (0 : ℝ) 1) →
          ∀ t ∈ Ici (0 : ℝ), q t = pε t := by
  have hT := period_pos_u hf₀
  obtain ⟨Lf₀, hLf₀⟩ := hf₀.exists_lipschitzOn
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := hf₀.exists_partialP_abs_le
  obtain ⟨M₂, hM₂_pos, hM₂⟩ := hf₀.exists_partialPP_abs_le
  set θ : ℝ := pT 0
  have hθ : θ ∈ Ioo (0 : ℝ) 1 := hpT_Ioo 0 le_rfl
  have hmax_eq : maximalPeriodicSol f₀ T 0 = θ := by
    obtain ⟨hm_per, hm_Ioo, _⟩ := maximalPeriodicSol_spec hf₀
    exact hpT_uniq _ hm_per hm_Ioo 0 le_rfl
  have hmin_eq : minimalPeriodicSol f₀ T 0 = θ := by
    obtain ⟨hm_per, hm_Ioo, _⟩ := minimalPeriodicSol_spec hf₀
    exact hpT_uniq _ hm_per hm_Ioo 0 le_rfl
  have hΦ_neg : ∀ x ∈ Ioo (0 : ℝ) θ, poincareDisp f₀ T x < 0 := fun x hx ↦ by
    have hsh := shiftedPoincareDisp_neg_of_lt_minimal hf₀ le_rfl (by rwa [hmin_eq])
    simpa only [shiftedPoincareDisp_def, shiftedPoincareMap_def, zero_add, poincareDisp_def,
      poincareMap_def] using hsh
  have hΦ_pos : ∀ x ∈ Ioo θ (1 : ℝ), 0 < poincareDisp f₀ T x := fun x hx ↦ by
    have hsh := shiftedPoincareDisp_pos_of_gt_maximal hf₀ le_rfl (by rwa [hmax_eq])
    simpa only [shiftedPoincareDisp_def, shiftedPoincareMap_def, zero_add, poincareDisp_def,
      poincareMap_def] using hsh
  let dΦ₀ : ℝ → ℝ := fun α ↦
    Real.exp (∫ t in (0 : ℝ)..T, partialP f₀ t (odefFlow f₀ 0 α t)) - 1
  have hdΦ₀ : ∀ α ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (poincareDisp f₀ T) (dΦ₀ α) (Icc (0 : ℝ) 1) α := fun α hα ↦ by
    have hmap := (hasDerivWithinAt_poincareMap hf₀ hα).sub (hasDerivWithinAt_id α (Icc 0 1))
    exact hmap.congr (fun x _ ↦ poincareDisp_def f₀ T x) (poincareDisp_def f₀ T α)
  have hc_dΦ₀ : ContinuousOn dΦ₀ (Icc (0 : ℝ) 1) := by
    have hcd : ContDiffOn ℝ 1 (derivWithin (poincareDisp f₀ T) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
      (contDiffOn_two_poincareDisp hf₀).derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
    refine hcd.continuousOn.congr fun α hα ↦ ?_
    exact ((hdΦ₀ α hα).derivWithin (uniqueDiffOn_Icc_zero_one α hα)).symm
  have hd0 : dΦ₀ 0 < 0 := by
    have heq := (hdΦ₀ 0 (left_mem_Icc.mpr zero_le_one)).derivWithin
      (uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.mpr zero_le_one))
    rw [← heq]; exact derivWithin_poincareDisp_zero_neg hf₀
  have hd1 : dΦ₀ 1 < 0 := by
    have heq := (hdΦ₀ 1 (right_mem_Icc.mpr zero_le_one)).derivWithin
      (uniqueDiffOn_Icc_zero_one 1 (right_mem_Icc.mpr zero_le_one))
    rw [← heq]; exact derivWithin_poincareDisp_one_neg hf₀
  have hdθ : 0 < dΦ₀ θ := by
    have hsol := (isPeriodicOdefSol_iff.mp hpT).1
    have hflow : ∀ t ∈ Ici (0 : ℝ), odefFlow f₀ 0 θ t = pT t := fun t ht ↦
      (isOdefSolFrom_eq_odefFlow hf₀ le_rfl (isOdefSolFrom_iff.mpr ⟨hsol, rfl⟩) t ht).symm
    have hint_eq : (∫ t in (0 : ℝ)..T, partialP f₀ t (odefFlow f₀ 0 θ t)) =
        ∫ t in (0 : ℝ)..T, partialP f₀ t (pT t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hT.le] at ht
        rw [hflow t ht.1]
    have hint_pos : 0 < ∫ t in (0 : ℝ)..T, partialP f₀ t (pT t) :=
      (mul_pos_iff_of_pos_left (one_div_pos.mpr hT)).mp hneg_eig
    dsimp only [dΦ₀]
    rw [hint_eq]
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr hint_pos)
  obtain ⟨η, hη_pos, huniq_c1⟩ := exists_unique_zero_of_c1_near_bistable hθ hdΦ₀ hc_dΦ₀
    hΦ_neg hΦ_pos hd0 hdθ hd1
  set C₁ : ℝ := T * Real.exp ((Lf₀ : ℝ) * T)
  set C₂ : ℝ := T * (1 + M₂ * C₁)
  set R : ℝ := M₁ * T + 1
  set K : ℝ := C₁ + Real.exp R * C₂ + 1
  have hK_pos : 0 < K := by positivity
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := (Metric.tendsto_nhdsWithin_nhds.mp herr_lim)
    (min (1 / (C₂ + 1)) (η / K)) (lt_min (by positivity) (div_pos hη_pos hK_pos))
  refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
  have herr_nn : 0 ≤ err ε :=
    (abs_nonneg _).trans
      (herr_bd ε hε.1 0 (left_mem_Icc.mpr hT.le) 0 (left_mem_Icc.mpr zero_le_one))
  have herr_dist : dist (err ε) 0 < min (1 / (C₂ + 1)) (η / K) :=
    hε₀ hε.1 (by rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg herr_nn] at herr_dist
  have herr_small1 : C₂ * err ε ≤ 1 := by
    have h1 : err ε < 1 / (C₂ + 1) := herr_dist.trans_le (min_le_left _ _)
    have hC₂_nn : 0 ≤ C₂ := by positivity
    calc C₂ * err ε ≤ C₂ * (1 / (C₂ + 1)) := mul_le_mul_of_nonneg_left h1.le hC₂_nn
      _ = C₂ / (C₂ + 1) := by rw [mul_one_div]
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have herr_K : K * err ε ≤ η := by
    have h1 : err ε < η / K := herr_dist.trans_le (min_le_right _ _)
    calc K * err ε ≤ K * (η / K) := mul_le_mul_of_nonneg_left h1.le hK_pos.le
      _ = η := mul_div_cancel₀ η hK_pos.ne'
  have hfc := hfε ε hε.1
  let dΦε : ℝ → ℝ := fun α ↦
    Real.exp (∫ t in (0 : ℝ)..T, partialP (fε ε) t (odefFlow (fε ε) 0 α t)) - 1
  have hdΦε : ∀ α ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (poincareDisp (fε ε) T) (dΦε α) (Icc (0 : ℝ) 1) α := fun α hα ↦ by
    have hmap := (hasDerivWithinAt_poincareMap hfc hα).sub (hasDerivWithinAt_id α (Icc 0 1))
    exact hmap.congr (fun x _ ↦ poincareDisp_def (fε ε) T x) (poincareDisp_def (fε ε) T α)
  have hbd_val : ∀ α ∈ Icc (0 : ℝ) 1, |poincareDisp (fε ε) T α - poincareDisp f₀ T α| ≤ η :=
    fun α hα ↦ by
      rw [poincareDisp_def, poincareDisp_def,
        show poincareMap (fε ε) T α - α - (poincareMap f₀ T α - α) =
          -(poincareMap f₀ T α - poincareMap (fε ε) T α) by ring, abs_neg]
      have hP := poincareMap_sub_le_of_partialP_sub_le hf₀ hfc hLf₀ (herr_bd ε hε.1) hα
      have hCK : C₁ ≤ K := by
        have : 0 ≤ Real.exp R * C₂ + 1 := by positivity
        dsimp only [K]
        linarith
      exact hP.trans ((mul_le_mul_of_nonneg_right hCK herr_nn).trans herr_K)
  have hbd_der : ∀ α ∈ Icc (0 : ℝ) 1, |dΦε α - dΦ₀ α| ≤ η := fun α hα ↦ by
    set A₀ : ℝ := ∫ t in (0 : ℝ)..T, partialP f₀ t (odefFlow f₀ 0 α t)
    set Aε : ℝ := ∫ t in (0 : ℝ)..T, partialP (fε ε) t (odefFlow (fε ε) 0 α t)
    have hm₀ := (isOdefSol_iff.mp (isOdefSolFrom_iff.mp (odefFlow_spec hf₀ le_rfl hα)).1).1
    have hd₀ := (isOdefSol_iff.mp (isOdefSolFrom_iff.mp (odefFlow_spec hf₀ le_rfl hα)).1).2
    have hmε := (isOdefSol_iff.mp (isOdefSolFrom_iff.mp (odefFlow_spec hfc le_rfl hα)).1).1
    have hdε := (isOdefSol_iff.mp (isOdefSolFrom_iff.mp (odefFlow_spec hfc le_rfl hα)).1).2
    have hcont_P0 := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf₀).1).2.2.1
    have hcont_Pε := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hfc).1).2.2.1
    have hP0_c : ContinuousOn (fun s ↦ partialP f₀ s (odefFlow f₀ 0 α s)) (Icc 0 T) :=
      (hcont_P0.comp (continuousOn_id.prodMk fun s hs ↦ (hd₀ s hs).continuousWithinAt)
        fun s hs ↦ ⟨hs, hm₀ s hs⟩).mono Icc_subset_Ici_self
    have hPε_c : ContinuousOn (fun s ↦ partialP (fε ε) s (odefFlow (fε ε) 0 α s)) (Icc 0 T) :=
      (hcont_Pε.comp (continuousOn_id.prodMk fun s hs ↦ (hdε s hs).continuousWithinAt)
        fun s hs ↦ ⟨hs, hmε s hs⟩).mono Icc_subset_Ici_self
    have hA₀_abs : |A₀| ≤ M₁ * T := by
      rw [← Real.norm_eq_abs]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun s ↦ partialP f₀ s (odefFlow f₀ 0 α s)) (C := M₁) fun s hs ↦ by
        rw [uIoc_of_le hT.le] at hs; rw [Real.norm_eq_abs]
        exact hM₁ s hs.1.le _ (hm₀ s hs.1.le)
      simpa only [sub_zero, abs_of_pos hT] using hbd
    have hA_diff : |Aε - A₀| ≤ C₂ * err ε := by
      rw [show Aε - A₀ = ∫ s in (0 : ℝ)..T,
          (partialP (fε ε) s (odefFlow (fε ε) 0 α s) - partialP f₀ s (odefFlow f₀ 0 α s)) from
        (intervalIntegral.integral_sub (hPε_c.intervalIntegrable_of_Icc hT.le)
          (hP0_c.intervalIntegrable_of_Icc hT.le)).symm]
      have hslice0 := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf₀).1).2.1
      have hbd : ∀ s ∈ uIoc (0 : ℝ) T,
          ‖partialP (fε ε) s (odefFlow (fε ε) 0 α s) - partialP f₀ s (odefFlow f₀ 0 α s)‖ ≤
            (1 + M₂ * C₁) * err ε := fun s hs ↦ by
        rw [uIoc_of_le hT.le] at hs
        have h1 : |partialP (fε ε) s (odefFlow (fε ε) 0 α s) -
            partialP f₀ s (odefFlow (fε ε) 0 α s)| ≤ err ε := by
          rw [abs_sub_comm]
          exact herr_bd ε hε.1 s ⟨hs.1.le, hs.2⟩ _ (hmε s hs.1.le)
        obtain ⟨d, hd, hmvt, _⟩ := partialP_mvt' (hslice0 s hs.1.le) (hm₀ s hs.1.le)
          (hmε s hs.1.le)
        have h2 : |partialP f₀ s (odefFlow (fε ε) 0 α s) - partialP f₀ s (odefFlow f₀ 0 α s)| ≤
            M₂ * C₁ * err ε := by
          rw [hmvt, abs_mul]
          have hfl := odefFlow_sub_le_of_partialP_sub_le hf₀ hfc hLf₀ (herr_bd ε hε.1) hα
            ⟨hs.1.le, hs.2⟩
          rw [abs_sub_comm] at hfl
          calc |partialPP f₀ s d| * |odefFlow (fε ε) 0 α s - odefFlow f₀ 0 α s|
              ≤ M₂ * (C₁ * err ε) :=
                mul_le_mul (hM₂ s hs.1.le d hd) hfl (abs_nonneg _) hM₂_pos.le
            _ = M₂ * C₁ * err ε := by ring
        rw [Real.norm_eq_abs]
        calc |partialP (fε ε) s (odefFlow (fε ε) 0 α s) - partialP f₀ s (odefFlow f₀ 0 α s)|
            ≤ |partialP (fε ε) s (odefFlow (fε ε) 0 α s) -
                  partialP f₀ s (odefFlow (fε ε) 0 α s)| +
                |partialP f₀ s (odefFlow (fε ε) 0 α s) - partialP f₀ s (odefFlow f₀ 0 α s)| :=
              abs_sub_le _ _ _
          _ ≤ err ε + M₂ * C₁ * err ε := add_le_add h1 h2
          _ = (1 + M₂ * C₁) * err ε := by ring
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hint
      exact hint.trans_eq (by simp only [C₂]; ring)
    have hAε_abs : |Aε| ≤ R := by
      calc |Aε| ≤ |Aε - A₀| + |A₀| := by
            simpa only [sub_add_cancel] using abs_add_le (Aε - A₀) A₀
        _ ≤ C₂ * err ε + M₁ * T := add_le_add hA_diff hA₀_abs
        _ ≤ 1 + M₁ * T := add_le_add herr_small1 le_rfl
        _ = R := by simp only [R]; ring
    have hexp_diff : |Real.exp Aε - Real.exp A₀| ≤ Real.exp R * |Aε - A₀| := by
      rcases eq_or_ne Aε A₀ with heq | hne
      · simp [heq]
      have hAux : ∀ a b : ℝ, a < b → |a| ≤ R → |b| ≤ R →
          |Real.exp b - Real.exp a| ≤ Real.exp R * |b - a| := fun a b hab ha hb ↦ by
        obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Real.exp hab
          Real.continuous_exp.continuousOn Real.differentiable_exp.differentiableOn
        rw [Real.deriv_exp] at hslope
        have heq : Real.exp b - Real.exp a = Real.exp c * (b - a) :=
          ((eq_div_iff (sub_pos.mpr hab).ne').mp hslope).symm
        have hcR : c ≤ R := hc.2.le.trans (abs_le.mp hb).2
        rw [heq, abs_mul, abs_of_pos (Real.exp_pos c)]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hcR) (abs_nonneg _)
      have hA₀_le_R : |A₀| ≤ R := by dsimp only [R]; linarith [hA₀_abs]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [abs_sub_comm, abs_sub_comm Aε A₀]
        exact hAux Aε A₀ hlt hAε_abs hA₀_le_R
      · exact hAux A₀ Aε hgt hA₀_le_R hAε_abs
    have hK_le : Real.exp R * C₂ ≤ K := by
      have : 0 ≤ C₁ + 1 := by positivity
      dsimp only [K]
      linarith
    calc |dΦε α - dΦ₀ α| = |Real.exp Aε - Real.exp A₀| := by
          simp only [dΦε, dΦ₀, Aε, A₀]; ring_nf
      _ ≤ Real.exp R * |Aε - A₀| := hexp_diff
      _ ≤ Real.exp R * (C₂ * err ε) := mul_le_mul_of_nonneg_left hA_diff (Real.exp_pos _).le
      _ = (Real.exp R * C₂) * err ε := by ring
      _ ≤ K * err ε := mul_le_mul_of_nonneg_right hK_le herr_nn
      _ ≤ η := herr_K
  obtain ⟨x₀, hx₀, hΦx₀, hdΦ_pos, hx₀_uniq⟩ := huniq_c1 (poincareDisp (fε ε) T) dΦε
    (poincareDisp_zero hfc) (poincareDisp_one hfc) hdΦε hbd_val hbd_der
  have hfix : poincareMap (fε ε) T x₀ = x₀ := by
    have h := poincareDisp_def (fε ε) T x₀; linarith
  have hpε_per : IsPeriodicOdefSol (fε ε) T (odefFlow (fε ε) 0 x₀) :=
    (isPeriodicOdefSol_iff_poincareMap_fixed hfc (Ioo_subset_Icc_self hx₀)).mp hfix
  have hpε_init : odefFlow (fε ε) 0 x₀ 0 = x₀ :=
    (isOdefSolFrom_iff.mp (odefFlow_spec hfc le_rfl (Ioo_subset_Icc_self hx₀))).2
  have hpε_Ioo : ∀ t ∈ Ici (0 : ℝ), odefFlow (fε ε) 0 x₀ t ∈ Ioo (0 : ℝ) 1 :=
    isOdefSol_mem_Ioo hfc le_rfl (isPeriodicOdefSol_iff.mp hpε_per).1 (hpε_init.symm ▸ hx₀)
  have hlam : principalEigenvalue (fε ε) T (odefFlow (fε ε) 0 x₀) < 0 := by
    have hint_pos : 0 < ∫ t in (0 : ℝ)..T, partialP (fε ε) t (odefFlow (fε ε) 0 x₀ t) :=
      Real.exp_lt_exp.mp (by
        dsimp only [dΦε] at hdΦ_pos
        simpa only [Real.exp_zero] using by linarith)
    rw [principalEigenvalue_def]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (one_div_pos.mpr hT)) hint_pos
  refine ⟨odefFlow (fε ε) 0 x₀, hpε_per, hpε_Ioo,
    not_isAttractivePeriodicSol_of_principalEigenvalue_neg hfc hpε_per hlam,
    fun q hq hq_Ioo t ht ↦ ?_⟩
  have hq0_zero : poincareDisp (fε ε) T (q 0) = 0 := by
    rw [poincareDisp_def, hq.poincareMap_fixed hfc, sub_self]
  have hq0_eq : q 0 = x₀ := hx₀_uniq (q 0) (hq_Ioo 0 le_rfl) hq0_zero
  have hq_flow := isOdefSolFrom_eq_odefFlow hfc le_rfl
    (isOdefSolFrom_iff.mpr ⟨(isPeriodicOdefSol_iff.mp hq).1, rfl⟩) t ht
  rwa [hq0_eq] at hq_flow

end Papers.arxiv_2601_08630
