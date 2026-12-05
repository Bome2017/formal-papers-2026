module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Stepanov, "Kendall Correlation
   Coefficient for non-Identically Distributed Variables", arXiv:2603.25055,
   https://arxiv.org/abs/2603.25055v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.BivariateGaussian.Basic
public import Papers.arxiv_2603_25055.Defs

import PaperLib.Probability.Distributions.BivariateGaussian.Limits
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Bivariate Normal Cross-Expectation and Sheppard's Orthant Formula

This module formalizes the cross-expectation `Q(t_1, t_2) = E[F_{t_1}(X_2, Y_2)]` for standard
bivariate normal vectors from Section 3, Example 1 (Equations `(3.1)` and line 371) of Alexei
Stepanov, *"Kendall Correlation Coefficient for non-Identically Distributed Variables"*
(`arXiv:2603.25055v1`), establishing Equation `(3.1)`, reduction to the bivariate normal orthant
probability `bivariateStdGaussianCDF 0 0 ((t_1 + t_2) / 2)`, Sheppard's orthant formula
`Φ₂(0, 0; ρ) = arcsin(ρ) / (2π) + 1 / 4`, and the closed form
`Q(t_1, t_2) = arcsin((t_1 + t_2) / 2) / (2π) + 1 / 4`.

## Main declarations

* `Papers.arxiv_2603_25055.jointCdf_bivariateStdNormal`,
  `Papers.arxiv_2603_25055.nullSingletonClass_bivariateStdNormal_fst`,
  `Papers.arxiv_2603_25055.nullSingletonClass_bivariateStdNormal_snd`: joint CDF and atom-free
  marginals of `ProbabilityTheory.bivariateStdNormal t`.
* `Papers.arxiv_2603_25055.bivariateNormalCrossExpectation`,
  `Papers.arxiv_2603_25055.bivariateNormalCrossExpectation_eq_integral_pdf`,
  `Papers.arxiv_2603_25055.bivariateNormalCrossExpectation_eq_integral_sub_prod_cdf`:
  cross-expectation `Q(t_1, t_2)` and Equation `(3.1)`.
* `Papers.arxiv_2603_25055.bivariateNormalCrossExpectation_eq_bivariateStdGaussianCDF_zero`,
  `Papers.arxiv_2603_25055.bivariateStdGaussianCDF_zero_zero_eq_arcsin`,
  `Papers.arxiv_2603_25055.bivariateNormalCrossExpectation_eq_arcsin`: orthant reduction,
  Sheppard's orthant identity, and the closed-form arcsine evaluation of `Q(t_1, t_2)`.

## Source correspondence

* Section 3, Example 1 (`Kendall_non-Identically_Distributed.tex`, lines 316–333 and 357–371,
  Equation `(3.1)`): `bivariateNormalCrossExpectation`,
  `bivariateNormalCrossExpectation_eq_integral_sub_prod_cdf`,
  `bivariateNormalCrossExpectation_eq_bivariateStdGaussianCDF_zero`,
  `bivariateStdGaussianCDF_zero_zero_eq_arcsin`,
  `bivariateNormalCrossExpectation_eq_arcsin`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_25055

private lemma measurable_bivariateStdGaussianCDF (t : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ ProbabilityTheory.bivariateStdGaussianCDF p.1 p.2 t := by
  suffices h : Measurable fun p : ℝ × ℝ ↦
      ProbabilityTheory.jointCdf (ProbabilityTheory.bivariateStdNormal t) p.1 p.2 by
    simpa only [ProbabilityTheory.jointCdf_def,
      ProbabilityTheory.bivariateStdGaussianCDF_def] using h
  let g : ℕ → ℝ × ℝ → ℝ := fun m p ↦
    ProbabilityTheory.jointCdf (ProbabilityTheory.bivariateStdNormal t)
      ((⌈(2 : ℝ) ^ m * p.1⌉ : ℝ) / (2 : ℝ) ^ m)
      ((⌈(2 : ℝ) ^ m * p.2⌉ : ℝ) / (2 : ℝ) ^ m)
  have hceil_int : ∀ m : ℕ, Measurable fun x : ℝ ↦ ⌈(2 : ℝ) ^ m * x⌉ := fun m ↦
    Monotone.measurable fun _ _ hab ↦ Int.ceil_mono (mul_le_mul_of_nonneg_left hab (by positivity))
  have hg_meas : ∀ m : ℕ, Measurable (g m) := fun m ↦ by
    let g_rat : ℤ × ℤ → ℝ := fun q ↦
      ProbabilityTheory.jointCdf (ProbabilityTheory.bivariateStdNormal t)
        ((q.1 : ℝ) / (2 : ℝ) ^ m) ((q.2 : ℝ) / (2 : ℝ) ^ m)
    have hg_rat : Measurable g_rat := fun s _ ↦ (Set.to_countable _).measurableSet
    exact hg_rat.comp
      (((hceil_int m).comp measurable_fst).prodMk ((hceil_int m).comp measurable_snd))
  have hanti : ∀ x : ℝ, Antitone fun m : ℕ ↦ (⌈(2 : ℝ) ^ m * x⌉ : ℝ) / (2 : ℝ) ^ m := fun x ↦ by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [pow_succ, div_le_div_iff₀ (by positivity) hpos]
    have hceil : ⌈(2 : ℝ) * ((2 : ℝ) ^ k * x)⌉ ≤ 2 * ⌈(2 : ℝ) ^ k * x⌉ := by
      rw [Int.ceil_le]; push_cast; linarith [Int.le_ceil ((2 : ℝ) ^ k * x)]
    have hcast : (⌈(2 : ℝ) * (2 : ℝ) ^ k * x⌉ : ℝ) ≤ 2 * (⌈(2 : ℝ) ^ k * x⌉ : ℝ) := by
      rw [mul_assoc]; exact_mod_cast hceil
    rw [mul_comm (2 : ℝ) ((2 : ℝ) ^ k)] at hcast
    nlinarith
  have htend : ∀ x : ℝ,
      Tendsto (fun m : ℕ ↦ (⌈(2 : ℝ) ^ m * x⌉ : ℝ) / (2 : ℝ) ^ m) atTop (nhds x) := fun x ↦ by
    have hup : Tendsto (fun m : ℕ ↦ x + (1 / 2 : ℝ) ^ m) atTop (nhds x) := by
      simpa using tendsto_const_nhds.add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun m ↦ by rw [le_div_iff₀ (by positivity), mul_comm]; exact Int.le_ceil _)
      (fun m ↦ ?_)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [div_le_iff₀ hpos, add_mul, one_div, inv_pow, inv_mul_cancel₀ hpos.ne', mul_comm x]
    linarith [Int.ceil_lt_add_one ((2 : ℝ) ^ m * x)]
  refine measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr fun p ↦ ?_)
  exact ProbabilityTheory.tendsto_jointCdf_of_antitone (ProbabilityTheory.bivariateStdNormal t)
    (hanti p.1) (hanti p.2) (htend p.1) (htend p.2)

/-! ### 1. Bivariate Standard Normal Marginals and Cross-Expectation -/

section BivariateNormalOrthant

/-- The joint CDF of `ProbabilityTheory.bivariateStdNormal t` coincides with
`ProbabilityTheory.bivariateStdGaussianCDF · · t`. -/
theorem jointCdf_bivariateStdNormal (x y t : ℝ) :
    ProbabilityTheory.jointCdf (ProbabilityTheory.bivariateStdNormal t) x y =
      ProbabilityTheory.bivariateStdGaussianCDF x y t := by
  rw [ProbabilityTheory.jointCdf_def, ProbabilityTheory.bivariateStdGaussianCDF_def]

/-- For `|t| ≤ 1`, the first marginal of `ProbabilityTheory.bivariateStdNormal t` is atom-free. -/
theorem nullSingletonClass_bivariateStdNormal_fst {t : ℝ} (ht : |t| ≤ 1) :
    NullSingletonClass (ProbabilityTheory.bivariateStdNormal t).fst :=
  ⟨fun x ↦ by
    have hpre1 : (Prod.fst ⁻¹' ({x} : Set ℝ)) = ({x} : Set ℝ) ×ˢ (univ : Set ℝ) := by
      ext ⟨u, v⟩; simp
    rw [Measure.fst_apply (measurableSet_singleton x), hpre1,
      bivariateStdGaussian_eq_map_prod_gaussianReal ht,
      Measure.map_apply (by fun_prop) ((measurableSet_singleton x).prod MeasurableSet.univ)]
    have hpre2 : ((fun p : ℝ × ℝ ↦ (p.1, t * p.1 + √(1 - t ^ 2) * p.2)) ⁻¹'
        (({x} : Set ℝ) ×ˢ (univ : Set ℝ))) = ({x} : Set ℝ) ×ˢ (univ : Set ℝ) := by
      ext ⟨u, v⟩; simp
    rw [hpre2, Measure.prod_prod]
    have h0 : gaussianReal (0 : ℝ) 1 {x} = 0 :=
      gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton
    simp [h0]⟩

/-- For `|t| ≤ 1`, the second marginal of `ProbabilityTheory.bivariateStdNormal t` is atom-free. -/
theorem nullSingletonClass_bivariateStdNormal_snd {t : ℝ} (ht : |t| ≤ 1) :
    NullSingletonClass (ProbabilityTheory.bivariateStdNormal t).snd :=
  ⟨fun y ↦ by
    have hpre1 : (Prod.snd ⁻¹' ({y} : Set ℝ)) = (univ : Set ℝ) ×ˢ ({y} : Set ℝ) := by
      ext ⟨u, v⟩; simp
    rw [Measure.snd_apply (measurableSet_singleton y), hpre1, ← bivariateStdGaussian_map_swap t,
      Measure.map_apply measurable_swap (MeasurableSet.univ.prod (measurableSet_singleton y))]
    have hpre2 : (Prod.swap ⁻¹' ((univ : Set ℝ) ×ˢ ({y} : Set ℝ))) =
        ({y} : Set ℝ) ×ˢ (univ : Set ℝ) := by
      ext ⟨u, v⟩; simp
    have hpre3 : ({y} : Set ℝ) ×ˢ (univ : Set ℝ) = Prod.fst ⁻¹' ({y} : Set ℝ) := by
      ext ⟨u, v⟩; simp
    rw [hpre2, hpre3, ← Measure.fst_apply (measurableSet_singleton y)]
    have := nullSingletonClass_bivariateStdNormal_fst ht
    exact measure_singleton y⟩

/-- The cross-concordance expectation
`Q(t₁, t₂) = E[F_{t₁}(X₂, Y₂)] = ∫ Φ₂(x, y; t₁) dP_{t₂}(x, y)` for standard bivariate normal
distributions with correlations `t₁` and `t₂`. -/
@[expose] def bivariateNormalCrossExpectation (t₁ t₂ : ℝ) : ℝ :=
  ∫ z, ProbabilityTheory.bivariateStdGaussianCDF z.1 z.2 t₁
    ∂ProbabilityTheory.bivariateStdNormal t₂

/-- Definitional unfolding of `bivariateNormalCrossExpectation`. -/
theorem bivariateNormalCrossExpectation_def (t₁ t₂ : ℝ) :
    bivariateNormalCrossExpectation t₁ t₂ =
      ∫ z, ProbabilityTheory.bivariateStdGaussianCDF z.1 z.2 t₁
        ∂ProbabilityTheory.bivariateStdNormal t₂ := rfl

/-- `lawCrossConcordance` for a family of standard bivariate normal laws `bivariateStdNormal (t k)`
equals `bivariateNormalCrossExpectation (t i) (t j)`. -/
theorem lawCrossConcordance_bivariateStdNormal {n : ℕ} (t : Fin n → ℝ) (j i : Fin n) :
    lawCrossConcordance (fun k ↦ ProbabilityTheory.bivariateStdNormal (t k)) j i =
      bivariateNormalCrossExpectation (t i) (t j) := by
  rw [lawCrossConcordance_def, bivariateNormalCrossExpectation_def]
  simp_rw [jointCdf_bivariateStdNormal]

/-- Density-integral representation of `bivariateNormalCrossExpectation t₁ t₂` when `|t₂| < 1`. -/
theorem bivariateNormalCrossExpectation_eq_integral_pdf (t₁ : ℝ) {t₂ : ℝ} (ht₂ : |t₂| < 1) :
    bivariateNormalCrossExpectation t₁ t₂ =
      ∫ p : ℝ × ℝ, ProbabilityTheory.bivariateStdGaussianCDF p.1 p.2 t₁ *
        ProbabilityTheory.bivariateStdGaussianPDF p.1 p.2 t₂ := by
  have h := lawCrossConcordance_eq_integral_density
    (fun k : Fin 2 ↦ if k = 0 then ProbabilityTheory.bivariateStdNormal t₂
      else ProbabilityTheory.bivariateStdNormal t₁) 0 1
    (measurable_bivariateStdGaussianPDF t₂)
    (fun p ↦ bivariateStdGaussianPDF_nonneg p.1 p.2 t₂)
    (bivariateStdGaussian_eq_withDensity ht₂)
  simpa [lawCrossConcordance_def, bivariateNormalCrossExpectation_def,
    jointCdf_bivariateStdNormal] using h

private lemma one_sub_sq_pos {t : ℝ} (ht : |t| < 1) : 0 < 1 - t ^ 2 := by
  rw [← sq_abs]; nlinarith [abs_nonneg t]

private lemma integrable_stdNormal_shift_scale (a : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 ((x - a) / s) / s) := by
  have haff := ((integrable_gaussianPDFReal 0 1).comp_add_right (-a / s)).comp_mul_left'
    (inv_ne_zero hs.ne')
  suffices h : (fun x : ℝ ↦ gaussianPDFReal 0 1 (s⁻¹ * x + -a / s) / s) =
      fun x : ℝ ↦ gaussianPDFReal 0 1 ((x - a) / s) / s from h ▸ haff.div_const s
  ext x; congr 2; field_simp [hs.ne']; ring

private lemma integral_Ioi_stdNormal_shift_scale (u a : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ x in Ioi u, gaussianPDFReal 0 1 ((x - a) / s) / s) =
      1 - cdf (gaussianReal 0 1) ((u - a) / s) := by
  let b : ℝ := (u - a) / s
  have hsplit := integral_add_compl (measurableSet_Iic (a := u))
    (integrable_stdNormal_shift_scale a hs)
  rw [compl_Iic] at hsplit
  have hsc_all := Measure.integral_comp_mul_left
    (fun w ↦ gaussianPDFReal 0 1 ((a + w - a) / s)) s
  rw [abs_of_pos (inv_pos.mpr hs), smul_eq_mul,
    integral_add_left_eq_self (μ := volume) (fun t ↦ gaussianPDFReal 0 1 ((t - a) / s)) a]
    at hsc_all
  have htot1 : (∫ v : ℝ, gaussianPDFReal 0 1 ((a + s * v - a) / s)) = 1 := by
    have harg : ∀ v : ℝ, (a + s * v - a) / s = v := fun v ↦ by field_simp [hs.ne']; ring
    simp_rw [harg]; exact integral_gaussianPDFReal_eq_one 0 one_ne_zero
  rw [htot1] at hsc_all
  have htot : (∫ x : ℝ, gaussianPDFReal 0 1 ((x - a) / s) / s) = 1 := by
    rw [integral_div, div_eq_iff hs.ne', one_mul]
    calc (∫ x : ℝ, gaussianPDFReal 0 1 ((x - a) / s))
        = s * (s⁻¹ * ∫ x : ℝ, gaussianPDFReal 0 1 ((x - a) / s)) := by field_simp [hs.ne']
      _ = s := by rw [← hsc_all, mul_one]
  have hIic : (∫ x in Iic u, gaussianPDFReal 0 1 ((x - a) / s) / s) =
      cdf (gaussianReal 0 1) b := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero b,
      ← TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero b,
      ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
    have hsc := Measure.integral_comp_mul_left
      (fun w ↦ (Iic u).indicator (fun x ↦ gaussianPDFReal 0 1 ((x - a) / s)) (a + w)) s
    rw [abs_of_pos (inv_pos.mpr hs), smul_eq_mul,
      integral_add_left_eq_self (μ := volume)
        ((Iic u).indicator (fun x ↦ gaussianPDFReal 0 1 ((x - a) / s))) a] at hsc
    have hinner : (∫ v : ℝ,
        (Iic u).indicator (fun x ↦ gaussianPDFReal 0 1 ((x - a) / s)) (a + s * v)) =
        ∫ v : ℝ, (Iic b).indicator (gaussianPDFReal 0 1) v := by
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_); dsimp only
      have hiff : a + s * v ≤ u ↔ v ≤ b := by
        dsimp [b]; rw [le_div_iff₀' hs]; constructor <;> intro h <;> linarith
      have harg : (a + s * v - a) / s = v := by field_simp [hs.ne']; ring
      by_cases hv : v ≤ b
      · rw [indicator_of_mem (mem_Iic.mpr (hiff.mpr hv)), indicator_of_mem (mem_Iic.mpr hv), harg]
      · rw [indicator_of_notMem (fun h ↦ hv (hiff.mp (mem_Iic.mp h))),
          indicator_of_notMem (fun h ↦ hv (mem_Iic.mp h))]
    have hind_mul :
        (fun x : ℝ ↦ (Iic u).indicator (fun z ↦ gaussianPDFReal 0 1 ((z - a) / s) / s) x) =
          fun x : ℝ ↦ s⁻¹ * (Iic u).indicator (fun z ↦ gaussianPDFReal 0 1 ((z - a) / s)) x := by
      ext x; by_cases hx : x ≤ u <;> simp [hx, div_eq_inv_mul]
    rw [hinner] at hsc; rw [hind_mul, integral_const_mul]; exact hsc.symm
  linarith

private lemma integral_prod_gaussianPDF_mul_cdf (t : ℝ) :
    (∫ p : ℝ × ℝ, gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2 *
      cdf (gaussianReal 0 1) ((p.2 - t * p.1) / √(1 - t ^ 2))) = 1 / 2 := by
  let s : ℝ := √(1 - t ^ 2)
  let g : ℝ × ℝ → ℝ := fun p ↦ gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2 *
    cdf (gaussianReal 0 1) ((p.2 - t * p.1) / s)
  have hg_meas : Measurable g :=
    ((measurable_gaussianPDFReal 0 1).comp measurable_fst |>.mul
      ((measurable_gaussianPDFReal 0 1).comp measurable_snd)).mul
      ((monotone_cdf _).measurable.comp (by fun_prop))
  have hg_int : Integrable g := by
    have hprod :
        Integrable (fun p : ℝ × ℝ ↦ gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2) := by
      rw [Measure.volume_eq_prod]
      exact (integrable_gaussianPDFReal 0 1).mul_prod (integrable_gaussianPDFReal 0 1)
    refine hprod.mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    have hp1 := gaussianPDFReal_nonneg 0 1 p.1
    have hp2 := gaussianPDFReal_nonneg 0 1 p.2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hp1 hp2) (cdf_nonneg _ _))]
    exact mul_le_of_le_one_right (mul_nonneg hp1 hp2) (cdf_le_one _ _)
  have hmap_neg : (volume : Measure (ℝ × ℝ)).map (fun p : ℝ × ℝ ↦ (-p.1, -p.2)) = volume := by
    symm; apply Measure.prod_eq; intro A B hA hB
    rw [Measure.map_apply (by fun_prop) (hA.prod hB)]
    have hpre : ((fun p : ℝ × ℝ ↦ (-p.1, -p.2)) ⁻¹' (A ×ˢ B)) =
        (Neg.neg ⁻¹' A) ×ˢ (Neg.neg ⁻¹' B) := by ext ⟨u, v⟩; simp
    rw [hpre, Measure.volume_eq_prod, Measure.prod_prod]
    congr 1 <;> rw [← Measure.map_apply measurable_neg (by assumption), Measure.map_neg_eq_self]
  have hneg : (∫ p : ℝ × ℝ, g (-p.1, -p.2)) = ∫ p : ℝ × ℝ, g p := by
    conv_rhs => rw [← hmap_neg]
    exact (integral_map (by fun_prop) hg_meas.aestronglyMeasurable).symm
  have hg_neg_int : Integrable (fun p : ℝ × ℝ ↦ g (-p.1, -p.2)) :=
    (hmap_neg.symm ▸ hg_int).comp_measurable (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (-p.1, -p.2))
  have hsum : (∫ p : ℝ × ℝ, g (-p.1, -p.2)) + (∫ p : ℝ × ℝ, g p) = 1 := by
    rw [← integral_add hg_neg_int hg_int]
    have hpt : ∀ p : ℝ × ℝ, g (-p.1, -p.2) + g p =
        gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2 := fun p ↦ by
      have harg : (-p.2 - t * (-p.1)) / s = -((p.2 - t * p.1) / s) := by ring
      have hpdf_even : ∀ z : ℝ, gaussianPDFReal 0 1 (-z) = gaussianPDFReal 0 1 z := fun z ↦ by
        simp [gaussianPDFReal_def]
      dsimp [g]
      rw [hpdf_even p.1, hpdf_even p.2, harg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
      ring
    simp_rw [hpt]
    rw [Measure.volume_eq_prod, integral_prod_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero,
      mul_one]
  linarith

/-- **Equation `(3.1)` (Section 3, Example 1, line 332)**: for `|t₁| < 1` and `|t₂| < 1`,
`Q(t₁, t₂) = 1 / 2 - ∫_{ℝ²} φ(x) φ(y) Φ((x - t₁ y)/√(1 - t₁^2)) Φ((y - t₂ x)/√(1 - t₂^2)) dx dy`. -/
theorem bivariateNormalCrossExpectation_eq_integral_sub_prod_cdf
    {t₁ t₂ : ℝ} (ht₁ : |t₁| < 1) (ht₂ : |t₂| < 1) :
    bivariateNormalCrossExpectation t₁ t₂ =
      1 / 2 - ∫ p : ℝ × ℝ, gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2 *
        cdf (gaussianReal 0 1) ((p.1 - t₁ * p.2) / √(1 - t₁ ^ 2)) *
        cdf (gaussianReal 0 1) ((p.2 - t₂ * p.1) / √(1 - t₂ ^ 2)) := by
  let s₁ : ℝ := √(1 - t₁ ^ 2)
  let s₂ : ℝ := √(1 - t₂ ^ 2)
  have hs₂ : 0 < s₂ := Real.sqrt_pos.mpr (one_sub_sq_pos ht₂)
  rw [bivariateNormalCrossExpectation_eq_integral_pdf t₁ ht₂]
  have hint_lhs : Integrable (fun p : ℝ × ℝ ↦
      ProbabilityTheory.bivariateStdGaussianCDF p.1 p.2 t₁ *
        ProbabilityTheory.bivariateStdGaussianPDF p.1 p.2 t₂) := by
    refine (integrable_bivariateStdGaussianPDF t₂).mono'
      ((measurable_bivariateStdGaussianCDF t₁).mul
        (measurable_bivariateStdGaussianPDF t₂)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (bivariateStdGaussianCDF_nonneg p.1 p.2 t₁),
      abs_of_nonneg (bivariateStdGaussianPDF_nonneg p.1 p.2 t₂)]
    exact mul_le_of_le_one_left (bivariateStdGaussianPDF_nonneg p.1 p.2 t₂)
      (bivariateStdGaussianCDF_le_one p.1 p.2 t₁)
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint_lhs]
  let A : ℝ → ℝ → ℝ := fun u y ↦ gaussianPDFReal 0 1 u *
    cdf (gaussianReal 0 1) ((y - t₁ * u) / s₁)
  let B : ℝ → ℝ → ℝ := fun x y ↦ ProbabilityTheory.bivariateStdGaussianPDF x y t₂
  have hB_cond : ∀ x y : ℝ, B x y = gaussianPDFReal 0 1 y *
      (gaussianPDFReal 0 1 ((x - t₂ * y) / s₂) / s₂) := fun x y ↦ by
    dsimp [B]; rw [bivariateStdGaussianPDF_symm x y t₂,
      bivariateStdGaussianPDF_eq_std_conditional_mul y x ht₂]
  have hinner_y : ∀ y : ℝ, (∫ x : ℝ,
      ProbabilityTheory.bivariateStdGaussianCDF x y t₁ * B x y) =
      ∫ u : ℝ, A u y * (∫ x in Ioi u, B x y) := by
    intro y
    have hA_nn : ∀ u : ℝ, 0 ≤ A u y := fun u ↦
      mul_nonneg (gaussianPDFReal_nonneg 0 1 u) (cdf_nonneg _ _)
    have hB_nn : ∀ x : ℝ, 0 ≤ B x y := fun x ↦ bivariateStdGaussianPDF_nonneg x y t₂
    have hA_m : Measurable (fun u : ℝ ↦ A u y) :=
      (measurable_gaussianPDFReal 0 1).mul ((monotone_cdf _).measurable.comp (by fun_prop))
    have hB_m : Measurable (fun x : ℝ ↦ B x y) := by dsimp [B]; fun_prop
    have hset : MeasurableSet {q : ℝ × ℝ | q.1 ≤ q.2} :=
      measurableSet_le measurable_fst measurable_snd
    let F : ℝ × ℝ → ENNReal := fun q ↦
      ENNReal.ofReal ({q : ℝ × ℝ | q.1 ≤ q.2}.indicator (fun q ↦ A q.1 y * B q.2 y) q)
    have hF_m : Measurable F :=
      ((hA_m.comp measurable_fst |>.mul (hB_m.comp measurable_snd)).indicator hset).ennreal_ofReal
    have h1 : (∫ x : ℝ, ProbabilityTheory.bivariateStdGaussianCDF x y t₁ * B x y) =
        (∫⁻ x : ℝ, ∫⁻ u : ℝ, F (u, x)).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x ↦ mul_nonneg (bivariateStdGaussianCDF_nonneg x y t₁) (hB_nn x))
        (((measurable_bivariateStdGaussianCDF t₁).comp
          (measurable_id.prodMk measurable_const)).mul hB_m).aestronglyMeasurable]
      congr 1; refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      have hslice_nn : ∀ u : ℝ, 0 ≤ (Iic x).indicator (fun u ↦ A u y) u * B x y := fun u ↦ by
        by_cases hu : u ≤ x
        · simp only [hu, indicator_of_mem, mem_Iic]; exact mul_nonneg (hA_nn u) (hB_nn x)
        · simp [hu]
      rw [bivariateStdGaussianCDF_eq_integral_cdf x y ht₁, ← integral_indicator measurableSet_Iic,
        ← integral_mul_const,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hslice_nn)
          (((hA_m.indicator measurableSet_Iic).mul_const (B x y)).aestronglyMeasurable),
        ENNReal.ofReal_toReal]
      · refine lintegral_congr_ae (ae_of_all _ fun u ↦ ?_)
        by_cases hu : u ≤ x <;> simp [F, A, s₁, hu]
      · refine ((lintegral_mono (g := fun u ↦ ENNReal.ofReal (gaussianPDFReal 0 1 u * B x y))
            fun u ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt ?_).ne
        · by_cases hu : u ≤ x
          · simp only [hu, indicator_of_mem, mem_Iic, A]
            exact mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 u) (cdf_le_one _ _)) (hB_nn x)
          · simp only [hu, not_false_eq_true, indicator_of_notMem, mem_Iic, zero_mul]
            exact mul_nonneg (gaussianPDFReal_nonneg 0 1 u) (hB_nn x)
        · rw [← ofReal_integral_eq_lintegral_ofReal
            ((integrable_gaussianPDFReal 0 1).mul_const (B x y))
            (ae_of_all _ fun u ↦ mul_nonneg (gaussianPDFReal_nonneg 0 1 u) (hB_nn x))]
          exact ENNReal.ofReal_lt_top
    have h2 : (∫ u : ℝ, A u y * (∫ x in Ioi u, B x y)) =
        (∫⁻ u : ℝ, ∫⁻ x : ℝ, F (u, x)).toReal := by
      have hB_int_all : Integrable (fun x : ℝ ↦ B x y) := by
        simp_rw [hB_cond]
        exact (integrable_stdNormal_shift_scale (t₂ * y) hs₂).const_mul (gaussianPDFReal 0 1 y)
      have hB_meas_int : Measurable (fun u : ℝ ↦ ∫ x in Ioi u, B x y) := by
        have h1 : StronglyMeasurable
            (fun u : ℝ ↦ ∫ x : ℝ, (Ioi u).indicator (fun z ↦ B z y) x) :=
          MeasureTheory.StronglyMeasurable.integral_prod_right (ν := volume)
            (f := fun u x ↦ (Ioi u).indicator (fun z ↦ B z y) x)
            (((hB_m.comp measurable_snd).indicator
              (measurableSet_lt measurable_fst measurable_snd)).stronglyMeasurable)
        have h2' : (fun u : ℝ ↦ ∫ x in Ioi u, B x y) =
            fun u : ℝ ↦ ∫ x : ℝ, (Ioi u).indicator (fun z ↦ B z y) x := by
          ext u; rw [integral_indicator measurableSet_Ioi]
        rw [h2']; exact h1.measurable
      rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun u ↦
          mul_nonneg (hA_nn u) (setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hB_nn x))
        (hA_m.mul hB_meas_int).aestronglyMeasurable]
      congr 1; refine lintegral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
      rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi,
        integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun x ↦ by
            by_cases hx : u < x
            · simp only [hx, indicator_of_mem, mem_Ioi]; exact mul_nonneg (hA_nn u) (hB_nn x)
            · simp only [hx, not_false_eq_true, indicator_of_notMem, mem_Ioi, Pi.zero_apply,
                le_refl])
          ((hB_m.const_mul (A u y)).indicator measurableSet_Ioi).aestronglyMeasurable,
        ENNReal.ofReal_toReal]
      · refine lintegral_congr_ae ?_; rw [Filter.EventuallyEq, ae_iff]
        have hsub : {x : ℝ | ¬(ENNReal.ofReal ((Ioi u).indicator (fun z ↦ A u y * B z y) x) =
            F (u, x))} ⊆ {u} := by
          intro x hx; simp only [mem_ofPred_eq, mem_singleton_iff] at hx ⊢
          by_contra hne; by_cases hux : u < x
          · exact hx (by simp [F, hux, hux.le])
          · exact hx (by
              simp [F, hux, show ¬(u ≤ x) from fun h ↦ hux (lt_of_le_of_ne h (Ne.symm hne))])
        exact measure_mono_null hsub Real.volume_singleton
      · refine ((lintegral_mono (g := fun x ↦ ENNReal.ofReal (A u y * B x y))
            fun x ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt ?_).ne
        · change (Ioi u).indicator (fun z ↦ A u y * B z y) x ≤ A u y * B x y
          by_cases hx : u < x
          · simp only [hx, indicator_of_mem, mem_Ioi, le_refl]
          · simp only [hx, not_false_eq_true, indicator_of_notMem, mem_Ioi]
            exact mul_nonneg (hA_nn u) (hB_nn x)
        · rw [← ofReal_integral_eq_lintegral_ofReal (hB_int_all.const_mul (A u y))
            (ae_of_all _ fun x ↦ mul_nonneg (hA_nn u) (hB_nn x))]
          exact ENNReal.ofReal_lt_top
    have hswap_lint : (∫⁻ x : ℝ, ∫⁻ u : ℝ, F (u, x)) = ∫⁻ u : ℝ, ∫⁻ x : ℝ, F (u, x) := by
      rw [← MeasureTheory.lintegral_prod_symm F hF_m.aemeasurable,
        ← MeasureTheory.lintegral_prod_symm (fun q : ℝ × ℝ ↦ F (q.2, q.1))
          (hF_m.comp measurable_swap).aemeasurable]
      conv_lhs =>
        rw [← MeasureTheory.Measure.prod_swap,
          MeasureTheory.lintegral_map hF_m measurable_swap]
      rfl
    rw [h1, h2, hswap_lint]
  refine (integral_congr_ae (ae_of_all _ fun y ↦ hinner_y y)).trans ?_
  have hB_int : ∀ u y : ℝ, (∫ x in Ioi u, B x y) =
      gaussianPDFReal 0 1 y * (1 - cdf (gaussianReal 0 1) ((u - t₂ * y) / s₂)) := fun u y ↦ by
    simp_rw [hB_cond]; rw [integral_const_mul, integral_Ioi_stdNormal_shift_scale u (t₂ * y) hs₂]
  simp_rw [hB_int]
  let G₁ : ℝ × ℝ → ℝ := fun q ↦ gaussianPDFReal 0 1 q.1 * gaussianPDFReal 0 1 q.2 *
    cdf (gaussianReal 0 1) ((q.1 - t₁ * q.2) / s₁)
  let G₂ : ℝ × ℝ → ℝ := fun q ↦ G₁ q * cdf (gaussianReal 0 1) ((q.2 - t₂ * q.1) / s₂)
  have hG₁_m : Measurable G₁ :=
    ((measurable_gaussianPDFReal 0 1).comp measurable_fst |>.mul
      ((measurable_gaussianPDFReal 0 1).comp measurable_snd)).mul
      ((monotone_cdf _).measurable.comp (by fun_prop))
  have hG₁_int : Integrable G₁ := by
    have hprod :
        Integrable (fun p : ℝ × ℝ ↦ gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2) := by
      rw [Measure.volume_eq_prod]
      exact (integrable_gaussianPDFReal 0 1).mul_prod (integrable_gaussianPDFReal 0 1)
    refine hprod.mono' hG₁_m.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    have hp1 := gaussianPDFReal_nonneg 0 1 q.1
    have hp2 := gaussianPDFReal_nonneg 0 1 q.2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hp1 hp2) (cdf_nonneg _ _))]
    exact mul_le_of_le_one_right (mul_nonneg hp1 hp2) (cdf_le_one _ _)
  have hG₂_int : Integrable G₂ := by
    refine hG₁_int.mono'
      (hG₁_m.mul ((monotone_cdf _).measurable.comp (by fun_prop))).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    have hG₁_nn : 0 ≤ G₁ q := mul_nonneg
      (mul_nonneg (gaussianPDFReal_nonneg 0 1 q.1) (gaussianPDFReal_nonneg 0 1 q.2))
      (cdf_nonneg _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hG₁_nn (cdf_nonneg _ _))]
    exact mul_le_of_le_one_right hG₁_nn (cdf_le_one _ _)
  have hfold : (∫ y : ℝ, ∫ u : ℝ,
      A u y * (gaussianPDFReal 0 1 y * (1 - cdf (gaussianReal 0 1) ((u - t₂ * y) / s₂)))) =
      ∫ q : ℝ × ℝ, (G₁ q - G₂ q) := by
    rw [Measure.volume_eq_prod,
      integral_prod (fun q : ℝ × ℝ ↦ G₁ q - G₂ q) (hG₁_int.sub hG₂_int)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only [A, G₁, G₂]; ring
  rw [hfold, integral_sub hG₁_int hG₂_int]
  have hG₁_half : (∫ q : ℝ × ℝ, G₁ q) = 1 / 2 := by
    have hG₁_swap_int : Integrable (fun p : ℝ × ℝ ↦ G₁ (p.2, p.1)) (volume.prod volume) := by
      have hG₁' : Integrable G₁ (Measure.map Prod.swap (volume.prod volume)) := by
        rw [Measure.prod_swap, ← Measure.volume_eq_prod]; exact hG₁_int
      exact hG₁'.comp_measurable measurable_swap
    rw [Measure.volume_eq_prod, integral_prod_symm _ hG₁_int,
      ← integral_prod (fun p : ℝ × ℝ ↦ G₁ (p.2, p.1)) hG₁_swap_int,
      ← Measure.volume_eq_prod]
    convert integral_prod_gaussianPDF_mul_cdf t₁ using 2
    ext p; dsimp [G₁, s₁]; ring
  rw [hG₁_half]; dsimp only [G₂]; rfl

/-- Reduction of `bivariateNormalCrossExpectation t₁ t₂` to
`bivariateStdGaussianCDF 0 0 ((t₁ + t₂) / 2)` for all `|t₁| ≤ 1` and `|t₂| ≤ 1` via the affine
Gaussian transformation
`((X₁ - X₂) / √2, (Y₁ - Y₂) / √2) ~ bivariateStdNormal ((t₁ + t₂) / 2)`. -/
theorem bivariateNormalCrossExpectation_eq_bivariateStdGaussianCDF_zero
    {t₁ t₂ : ℝ} (ht₁ : |t₁| ≤ 1) (ht₂ : |t₂| ≤ 1) :
    bivariateNormalCrossExpectation t₁ t₂ =
      ProbabilityTheory.bivariateStdGaussianCDF 0 0 ((t₁ + t₂) / 2) := by
  let P₁ := ProbabilityTheory.bivariateStdNormal t₁
  let P₂ := ProbabilityTheory.bivariateStdNormal t₂
  let μ := P₁.prod P₂
  let Q : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2}
  have hQ : MeasurableSet Q :=
    (measurableSet_le (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).inter
      (measurableSet_le (measurable_snd.comp measurable_fst)
        (measurable_snd.comp measurable_snd))
  have hcross : bivariateNormalCrossExpectation t₁ t₂ = μ.real Q := by
    have hq_int : Integrable (Q.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)) (P₁.prod P₂) :=
      (integrable_const (1 : ℝ)).indicator hQ
    dsimp only [μ]
    rw [← integral_indicator_one hQ, integral_prod_symm _ hq_int,
      bivariateNormalCrossExpectation_def]
    refine integral_congr_ae (ae_of_all _ fun z₂ ↦ ?_); dsimp only
    have hind : (fun z₁ : ℝ × ℝ ↦ Q.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (z₁, z₂)) =
        (Iic z₂.1 ×ˢ Iic z₂.2).indicator (1 : ℝ × ℝ → ℝ) := by
      ext z₁; dsimp only [Q]
      by_cases h : z₁.1 ≤ z₂.1 ∧ z₁.2 ≤ z₂.2 <;> simp [Prod.le_def, h]
    rw [hind, integral_indicator_one (measurableSet_Iic.prod measurableSet_Iic),
      ProbabilityTheory.bivariateStdGaussianCDF_def]
  let T : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ :=
    fun p ↦ ((p.1.1 - p.2.1) / √2, (p.1.2 - p.2.2) / √2)
  have hT_meas : Measurable T := by fun_prop
  have hpre : T ⁻¹' (Iic (0 : ℝ) ×ˢ Iic (0 : ℝ)) = Q := by
    ext p
    have h2 : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hdiv : ∀ u : ℝ, u / √2 ≤ 0 ↔ u ≤ 0 := fun u ↦
      ⟨fun h ↦ by nlinarith [div_mul_cancel₀ u h2.ne'],
       fun h ↦ div_nonpos_of_nonpos_of_nonneg h h2.le⟩
    simp only [mem_preimage, mem_prod, mem_Iic, T, Q, mem_ofPred_eq, hdiv, sub_nonpos]
  let g := gaussianReal (0 : ℝ) 1
  let P₄ : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ g
  let s₁ : ℝ := √(1 - t₁ ^ 2)
  let s₂ : ℝ := √(1 - t₂ ^ 2)
  have hs₁ : s₁ ^ 2 = 1 - t₁ ^ 2 :=
    Real.sq_sqrt (by rw [← sq_abs]; nlinarith [abs_nonneg t₁])
  have hs₂ : s₂ ^ 2 = 1 - t₂ ^ 2 :=
    Real.sq_sqrt (by rw [← sq_abs]; nlinarith [abs_nonneg t₂])
  let φ₁ : (Fin 4 → ℝ) → ℝ × ℝ := fun f ↦ (f 0, t₁ * f 0 + s₁ * f 1)
  let φ₂ : (Fin 4 → ℝ) → ℝ × ℝ := fun f ↦ (f 2, t₂ * f 2 + s₂ * f 3)
  have hmap_pair : ∀ (i j : Fin 4) (hij : i ≠ j),
      P₄.map (fun f : Fin 4 → ℝ ↦ (f i, f j)) = g.prod g := by
    intro i j hij; symm; apply Measure.prod_eq; intro U V hU hV
    rw [Measure.map_apply (by fun_prop) (hU.prod hV)]
    have hpreUV : ((fun f : Fin 4 → ℝ ↦ (f i, f j)) ⁻¹' (U ×ˢ V)) =
        Set.pi univ (fun k : Fin 4 ↦ if k = i then U else if k = j then V else univ) := by
      ext f; simp only [mem_preimage, mem_prod, mem_univ_pi]
      refine ⟨fun ⟨hu, hv⟩ k ↦ ?_, fun h ↦ ⟨by simpa using h i, by simpa [hij.symm] using h j⟩⟩
      split_ifs with h1 h2
      · subst h1; exact hu
      · subst h2; exact hv
      · trivial
    rw [hpreUV, Measure.pi_pi, Fin.prod_univ_four]
    fin_cases i <;> fin_cases j <;> simp_all [g, measure_univ] <;> ring
  have hφ₁ : P₄.map φ₁ = P₁ := by
    have hcomp : φ₁ = (fun p : ℝ × ℝ ↦ (p.1, t₁ * p.1 + s₁ * p.2)) ∘
        (fun f : Fin 4 → ℝ ↦ (f 0, f 1)) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hmap_pair 0 1 (by decide)]
    exact (bivariateStdGaussian_eq_map_prod_gaussianReal ht₁).symm
  have hφ₂ : P₄.map φ₂ = P₂ := by
    have hcomp : φ₂ = (fun p : ℝ × ℝ ↦ (p.1, t₂ * p.1 + s₂ * p.2)) ∘
        (fun f : Fin 4 → ℝ ↦ (f 2, f 3)) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hmap_pair 2 3 (by decide)]
    exact (bivariateStdGaussian_eq_map_prod_gaussianReal ht₂).symm
  have hindep : IndepFun φ₁ φ₂ P₄ := by
    have hi : iIndepFun (fun i : Fin 4 ↦ fun f : Fin 4 → ℝ ↦ f i) P₄ :=
      iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    have hsets : Disjoint ({0, 1} : Finset (Fin 4)) {2, 3} := by decide
    have hpair_ind := hi.indepFun_finset {0, 1} {2, 3} hsets fun i ↦ measurable_pi_apply i
    let ψ₁ : (({0, 1} : Finset (Fin 4)) → ℝ) → ℝ × ℝ :=
      fun x ↦ (x ⟨0, by decide⟩, t₁ * x ⟨0, by decide⟩ + s₁ * x ⟨1, by decide⟩)
    let ψ₂ : (({2, 3} : Finset (Fin 4)) → ℝ) → ℝ × ℝ :=
      fun x ↦ (x ⟨2, by decide⟩, t₂ * x ⟨2, by decide⟩ + s₂ * x ⟨3, by decide⟩)
    exact hpair_ind.comp (by fun_prop : Measurable ψ₁) (by fun_prop : Measurable ψ₂)
  have hμ_eq : μ = P₄.map (fun f : Fin 4 → ℝ ↦ (φ₁ f, φ₂ f)) := by
    change P₁.prod P₂ = P₄.map (fun f : Fin 4 → ℝ ↦ (φ₁ f, φ₂ f))
    rw [← hφ₁, ← hφ₂]
    exact ((indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp hindep).symm
  let A : Matrix (Fin 2) (Fin 4) ℝ :=
    !![(√2)⁻¹, 0, -(√2)⁻¹, 0; t₁ / √2, s₁ / √2, -t₂ / √2, -s₂ / √2]
  have hA_cov : A * (1 : Matrix (Fin 4) (Fin 4) ℝ) * A.transpose =
      corrMatrix ((t₁ + t₂) / 2) := by
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2ne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_four]
    · field_simp [h2ne]; rw [h2]; norm_num
    · field_simp [h2ne]; rw [h2]; ring
    · field_simp [h2ne]; rw [h2]; ring
    · have hnum : t₁ ^ 2 + s₁ ^ 2 + t₂ ^ 2 + s₂ ^ 2 = 2 := by linarith [hs₁, hs₂]
      field_simp [h2ne]; rw [h2]; linarith [hnum]
  have h_aff :
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4)) 1).map
          (fun x ↦ A.toEuclideanLin x + 0) =
        multivariateGaussian 0 (corrMatrix ((t₁ + t₂) / 2)) := by
    rw [TauCeti.Probability.map_affine_multivariateGaussian _ Matrix.PosSemidef.one A 0,
      hA_cov, map_zero, add_zero]
  have hmapT : μ.map T = ProbabilityTheory.bivariateStdNormal ((t₁ + t₂) / 2) := by
    rw [hμ_eq, Measure.map_map hT_meas (by fun_prop), ProbabilityTheory.bivariateStdNormal_def,
      ← h_aff, TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
      Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    refine congrArg (fun f ↦ P₄.map f) ?_
    ext f <;> simp [Function.comp_apply, T, φ₁, φ₂, A, Matrix.toLpLin_apply,
      dotProduct, Fin.sum_univ_four] <;> ring
  rw [hcross, ProbabilityTheory.bivariateStdGaussianCDF_def, ← hmapT,
    map_measureReal_apply hT_meas (measurableSet_Iic.prod measurableSet_Iic), hpre]

private lemma sin_cos_quad_pos {ρ : ℝ} (hρ : |ρ| < 1) (θ : ℝ) :
    0 < 1 - 2 * ρ * Real.sin θ * Real.cos θ := by
  have h1 : |2 * ρ * Real.sin θ * Real.cos θ| ≤ |ρ| := by
    have h2sc : |2 * Real.sin θ * Real.cos θ| ≤ 1 := by
      rw [← Real.sin_two_mul]; exact Real.abs_sin_le_one (2 * θ)
    calc |2 * ρ * Real.sin θ * Real.cos θ|
        = |ρ| * |2 * Real.sin θ * Real.cos θ| := by rw [← abs_mul]; congr 1; ring
      _ ≤ |ρ| * 1 := mul_le_mul_of_nonneg_left h2sc (abs_nonneg ρ)
      _ = |ρ| := mul_one _
  linarith [(abs_lt.mp hρ).2, (abs_le.mp h1).2]

private lemma radial_gaussian_integral {c : ℝ} (hc : 0 < c) :
    (∫ r in Ioi (0 : ℝ), r * Real.exp (-c * r ^ 2)) = 1 / (2 * c) := by
  let g : ℝ → ℝ := fun r ↦ -(1 / (2 * c)) * Real.exp (-c * r ^ 2)
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt g (r * Real.exp (-c * r ^ 2)) r := fun r _ ↦ by
    have hexp := ((hasDerivAt_pow 2 r).const_mul (-c)).exp
    convert hexp.const_mul (-(1 / (2 * c))) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hc.ne']
  have htend : Tendsto g atTop (nhds 0) := by
    have hlim : Tendsto (fun r : ℝ ↦ Real.exp (-c * r ^ 2)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith)
        (tendsto_pow_atTop (by norm_num)))
    simpa [g] using hlim.const_mul (-(1 / (2 * c)))
  simpa [g, sub_zero, neg_mul] using integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun r hr ↦ mul_nonneg (le_of_lt hr) (Real.exp_nonneg _)) htend

private lemma integrableOn_radial_gaussian {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun r : ℝ ↦ r * Real.exp (-c * r ^ 2)) (Ioi (0 : ℝ)) := by
  let g : ℝ → ℝ := fun r ↦ -(1 / (2 * c)) * Real.exp (-c * r ^ 2)
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt g (r * Real.exp (-c * r ^ 2)) r := fun r _ ↦ by
    have hexp := ((hasDerivAt_pow 2 r).const_mul (-c)).exp
    convert hexp.const_mul (-(1 / (2 * c))) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hc.ne']
  have htend : Tendsto g atTop (nhds 0) := by
    have hlim : Tendsto (fun r : ℝ ↦ Real.exp (-c * r ^ 2)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith)
        (tendsto_pow_atTop (by norm_num)))
    simpa [g] using hlim.const_mul (-(1 / (2 * c)))
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun r hr ↦ mul_nonneg (le_of_lt hr) (Real.exp_nonneg _)) htend

private lemma arctan_div_sqrt_eq_arcsin {ρ : ℝ} (hρ : |ρ| < 1) :
    Real.arctan (ρ / √(1 - ρ ^ 2)) = Real.arcsin ρ := by
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr (one_sub_sq_pos hρ)
  have hsq : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (one_sub_sq_pos hρ).le
  rw [← Real.arcsin_sin (Real.arctan_mem_Ioo _).1.le (Real.arctan_mem_Ioo _).2.le,
    Real.sin_arctan]
  congr 1
  have hden : √(1 + (ρ / √(1 - ρ ^ 2)) ^ 2) = 1 / √(1 - ρ ^ 2) := by
    rw [div_pow, hsq, one_add_div (one_sub_sq_pos hρ).ne', sub_add_cancel,
      Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [hden]; field_simp [hs.ne']

/-- **Sheppard's orthant probability formula**: for `|ρ| ≤ 1`,
`bivariateStdGaussianCDF 0 0 ρ = arcsin(ρ) / (2π) + 1 / 4`. -/
theorem bivariateStdGaussianCDF_zero_zero_eq_arcsin {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    ProbabilityTheory.bivariateStdGaussianCDF 0 0 ρ = Real.arcsin ρ / (2 * π) + 1 / 4 := by
  suffices hopen : ∀ r : ℝ, |r| < 1 →
      ProbabilityTheory.bivariateStdGaussianCDF 0 0 r = Real.arcsin r / (2 * π) + 1 / 4 by
    rcases lt_or_eq_of_le hρ with hlt | heq
    · exact hopen ρ hlt
    · rcases (abs_eq (zero_le_one (α := ℝ))).mp heq with rfl | rfl
      · have h1 := ProbabilityTheory.tendsto_bivariateStdGaussianCDF_one 0 0
        rw [← ProbabilityTheory.bivariateStdGaussianCDF_one 0 0] at h1
        have h2 : Tendsto (fun r : ℝ ↦ Real.arcsin r / (2 * π) + 1 / 4)
            (𝓝[<] (1 : ℝ)) (𝓝 (Real.arcsin 1 / (2 * π) + 1 / 4)) :=
          (((Real.continuous_arcsin.tendsto 1).mono_left nhdsWithin_le_nhds).div_const
            (2 * π)).add_const (1 / 4 : ℝ)
        have h2' : Tendsto (fun r : ℝ ↦ ProbabilityTheory.bivariateStdGaussianCDF 0 0 r)
            (𝓝[<] (1 : ℝ)) (𝓝 (Real.arcsin 1 / (2 * π) + 1 / 4)) :=
          h2.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1))
            fun r hr ↦ (hopen r (abs_lt.mpr hr)).symm)
        exact tendsto_nhds_unique h1 h2'
      · have h1 := ProbabilityTheory.tendsto_bivariateStdGaussianCDF_neg_one 0 0
        rw [← ProbabilityTheory.bivariateStdGaussianCDF_neg_one 0 0] at h1
        have h2 : Tendsto (fun r : ℝ ↦ Real.arcsin r / (2 * π) + 1 / 4)
            (𝓝[>] (-1 : ℝ)) (𝓝 (Real.arcsin (-1) / (2 * π) + 1 / 4)) :=
          (((Real.continuous_arcsin.tendsto (-1)).mono_left nhdsWithin_le_nhds).div_const
            (2 * π)).add_const (1 / 4 : ℝ)
        have h2' : Tendsto (fun r : ℝ ↦ ProbabilityTheory.bivariateStdGaussianCDF 0 0 r)
            (𝓝[>] (-1 : ℝ)) (𝓝 (Real.arcsin (-1) / (2 * π) + 1 / 4)) :=
          h2.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1))
            fun r hr ↦ (hopen r (abs_lt.mpr hr)).symm)
        exact tendsto_nhds_unique h1 h2'
  clear hρ ρ
  intro ρ hlt
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr (one_sub_sq_pos hlt)
  have hsq : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (one_sub_sq_pos hlt).le
  let Q₀ : Set (ℝ × ℝ) := Iic (0 : ℝ) ×ˢ Iic (0 : ℝ)
  have hQ₀ : MeasurableSet Q₀ := measurableSet_Iic.prod measurableSet_Iic
  have hcdf_eq : ProbabilityTheory.bivariateStdGaussianCDF 0 0 ρ =
      ∫ p : ℝ × ℝ,
        Q₀.indicator (fun p ↦ ProbabilityTheory.bivariateStdGaussianPDF p.1 p.2 ρ) p := by
    rw [ProbabilityTheory.bivariateStdGaussianCDF_def, bivariateStdGaussian_eq_withDensity hlt,
      measureReal_def, withDensity_apply _ hQ₀,
      ← ofReal_integral_eq_lintegral_ofReal
        ((integrable_bivariateStdGaussianPDF ρ).integrableOn)
        (ae_of_all _ fun p ↦ bivariateStdGaussianPDF_nonneg p.1 p.2 ρ),
      ENNReal.toReal_ofReal (setIntegral_nonneg hQ₀ fun p _ ↦
        bivariateStdGaussianPDF_nonneg p.1 p.2 ρ),
      integral_indicator hQ₀]
  rw [hcdf_eq]
  have hpol := integral_comp_polarCoord_symm
    (fun p : ℝ × ℝ ↦ Q₀.indicator (fun p ↦ ProbabilityTheory.bivariateStdGaussianPDF p.1 p.2 ρ) p)
  rw [← hpol]
  let fpol : ℝ × ℝ → ℝ := fun p ↦ p.1 •
    Q₀.indicator (fun q ↦ ProbabilityTheory.bivariateStdGaussianPDF q.1 q.2 ρ)
      (polarCoord.symm p)
  have hfpol_meas : Measurable fpol :=
    measurable_fst.smul (((measurable_bivariateStdGaussianPDF ρ).indicator hQ₀).comp
      continuous_polarCoord_symm.measurable)
  have hfpol_nn : ∀ p ∈ polarCoord.target, 0 ≤ fpol p := by
    intro p hp; rw [polarCoord_target] at hp
    exact smul_nonneg hp.1.le
      (indicator_nonneg (fun q _ ↦ bivariateStdGaussianPDF_nonneg q.1 q.2 ρ) _)
  have hind_ofReal : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (polarCoord.target.indicator fpol p)) =
      polarCoord.target.indicator (fun p ↦ ENNReal.ofReal (fpol p)) := by
    ext p; by_cases hp : p ∈ polarCoord.target
    · simp only [hp, indicator_of_mem]
    · simp only [hp, not_false_eq_true, indicator_of_notMem, ENNReal.ofReal_zero]
  have hlint_ind :
      lintegral volume (polarCoord.target.indicator (fun p ↦ ENNReal.ofReal (fpol p))) =
        ∫⁻ p in polarCoord.target, ENNReal.ofReal (fpol p) :=
    lintegral_indicator polarCoord.open_target.measurableSet _
  rw [← integral_indicator polarCoord.open_target.measurableSet,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun p ↦ by
        by_cases hp : p ∈ polarCoord.target
        · simp only [hp, indicator_of_mem]; exact hfpol_nn p hp
        · simp only [hp, not_false_eq_true, indicator_of_notMem, Pi.zero_apply, le_refl])
      (hfpol_meas.indicator polarCoord.open_target.measurableSet).aestronglyMeasurable,
    hind_ofReal, hlint_ind,
    polarCoord_target, Measure.volume_eq_prod,
    MeasureTheory.setLIntegral_prod_symm _ (hfpol_meas.ennreal_ofReal.aemeasurable)]
  let ang : ℝ → ℝ := fun θ ↦ √(1 - ρ ^ 2) / (2 * π * (1 - 2 * ρ * Real.sin θ * Real.cos θ))
  have hAng_cont : Continuous ang := by
    refine Continuous.div continuous_const ?_ fun θ ↦ ?_
    · fun_prop
    · exact mul_ne_zero (by positivity) (sin_cos_quad_pos hlt θ).ne'
  have hAng_nn : ∀ θ : ℝ, 0 ≤ ang θ := fun θ ↦
    div_nonneg hs.le (mul_nonneg (by positivity) (sin_cos_quad_pos hlt θ).le)
  have hinner_θ : ∀ᵐ θ ∂(volume.restrict (Ioo (-π) π)),
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (fpol (r, θ))) =
      ENNReal.ofReal ((Ioo (-π) (-(π / 2))).indicator ang θ) := by
    have hne_pt : ∀ᵐ θ ∂(volume.restrict (Ioo (-π) π)), θ ∈ Ioo (-π) π \ {-(π / 2)} := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      have hsub : {θ : ℝ | ¬(θ ∈ Ioo (-π) π → θ ∈ Ioo (-π) π \ {-(π / 2)})} ⊆ {-(π / 2)} := by
        intro θ hθ; simp only [mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff] at hθ ⊢
        by_contra hne; exact hθ fun h ↦ ⟨h, hne⟩
      exact measure_mono_null hsub Real.volume_singleton
    refine hne_pt.mono fun θ ⟨hθ_all, hθ_ne⟩ ↦ ?_
    by_cases hθ : θ ∈ Ioo (-π) (-(π / 2))
    · rw [indicator_of_mem hθ]
      have hcos : Real.cos θ < 0 := by
        have h := Real.cos_pos_of_mem_Ioo ⟨(by linarith [hθ.1, Real.pi_pos] : -(π / 2) < θ + π),
          (by linarith [hθ.2] : θ + π < π / 2)⟩
        rw [Real.cos_add_pi] at h; linarith
      have hsin : Real.sin θ < 0 := by
        have h := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1] : 0 < θ + π)
          (by linarith [hθ.2, Real.pi_pos] : θ + π < π)
        rw [Real.sin_add_pi] at h; linarith
      have hcongr : Set.EqOn (fun r : ℝ ↦ fpol (r, θ))
          (fun r : ℝ ↦ (1 / (2 * π * √(1 - ρ ^ 2))) *
            (r * Real.exp (-((1 - 2 * ρ * Real.sin θ * Real.cos θ) / (2 * (1 - ρ ^ 2))) * r ^ 2)))
          (Ioi (0 : ℝ)) := by
        intro r hr
        have hmem : polarCoord.symm (r, θ) ∈ Q₀ := by
          simp only [polarCoord_symm_apply, Q₀, mem_prod, mem_Iic]
          exact ⟨mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr) hcos.le,
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr) hsin.le⟩
        dsimp only [fpol]
        rw [indicator_of_mem hmem, smul_eq_mul, polarCoord_symm_apply,
          bivariateStdGaussianPDF_of_abs_lt_one hlt]
        have hexp : -((r * Real.cos θ) ^ 2 - 2 * ρ * (r * Real.cos θ) * (r * Real.sin θ) +
            (r * Real.sin θ) ^ 2) / (2 * (1 - ρ ^ 2)) =
            -((1 - 2 * ρ * Real.sin θ * Real.cos θ) / (2 * (1 - ρ ^ 2))) * r ^ 2 := by
          have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
          have hnum : (r * Real.cos θ) ^ 2 - 2 * ρ * (r * Real.cos θ) * (r * Real.sin θ) +
              (r * Real.sin θ) ^ 2 = (1 - 2 * ρ * Real.sin θ * Real.cos θ) * r ^ 2 := by
            calc (r * Real.cos θ) ^ 2 - 2 * ρ * (r * Real.cos θ) * (r * Real.sin θ) +
                  (r * Real.sin θ) ^ 2
                = (Real.cos θ ^ 2 + Real.sin θ ^ 2 - 2 * ρ * Real.sin θ * Real.cos θ) * r ^ 2 := by
                  ring
              _ = (1 - 2 * ρ * Real.sin θ * Real.cos θ) * r ^ 2 := by rw [hsc]
          rw [hnum]; ring
        rw [hexp]; ring
      have hreal : (∫ r in Ioi (0 : ℝ), fpol (r, θ)) = ang θ := by
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
          radial_gaussian_integral (div_pos (sin_cos_quad_pos hlt θ)
            (mul_pos two_pos (one_sub_sq_pos hlt)))]
        dsimp [ang]
        have hsq_ne : √(1 - ρ ^ 2) ≠ 0 := hs.ne'
        have hq_ne : 1 - 2 * ρ * Real.sin θ * Real.cos θ ≠ 0 := (sin_cos_quad_pos hlt θ).ne'
        have h1m : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos hlt).ne'
        calc (1 / (2 * π * √(1 - ρ ^ 2))) *
              (1 / (2 * ((1 - 2 * ρ * Real.sin θ * Real.cos θ) / (2 * (1 - ρ ^ 2)))))
            = (1 - ρ ^ 2) / (2 * π * √(1 - ρ ^ 2) * (1 - 2 * ρ * Real.sin θ * Real.cos θ)) := by
              field_simp [hsq_ne, hq_ne, h1m]
          _ = √(1 - ρ ^ 2) ^ 2 /
                (2 * π * √(1 - ρ ^ 2) * (1 - 2 * ρ * Real.sin θ * Real.cos θ)) := by rw [hsq]
          _ = √(1 - ρ ^ 2) / (2 * π * (1 - 2 * ρ * Real.sin θ * Real.cos θ)) := by
              field_simp [hsq_ne, hq_ne, Real.pi_ne_zero]
      have hint_fpol : IntegrableOn (fun r : ℝ ↦ fpol (r, θ)) (Ioi (0 : ℝ)) := by
        rw [IntegrableOn, integrable_congr ((ae_restrict_mem measurableSet_Ioi).mono hcongr)]
        exact (integrableOn_radial_gaussian (div_pos (sin_cos_quad_pos hlt θ)
          (mul_pos two_pos (one_sub_sq_pos hlt)))).const_mul _
      rw [← hreal, ofReal_integral_eq_lintegral_ofReal hint_fpol
        ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦
          hfpol_nn (r, θ) (by rw [polarCoord_target]; exact ⟨hr, hθ_all⟩))]
    · rw [indicator_of_notMem hθ, ENNReal.ofReal_zero]
      have hgt_neg_half : -(π / 2) < θ := by
        have hge : -(π / 2) ≤ θ := by
          by_contra hlt'; exact hθ ⟨hθ_all.1, not_le.mp hlt'⟩
        exact lt_of_le_of_ne hge (Ne.symm hθ_ne)
      have hzero_ae : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ENNReal.ofReal (fpol (r, θ)) = 0 := by
        refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ ?_
        have hnot : polarCoord.symm (r, θ) ∉ Q₀ := by
          simp only [polarCoord_symm_apply, Q₀, mem_prod, mem_Iic, not_and_or, not_le]
          by_cases hlt_half : θ < π / 2
          · left; exact mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨hgt_neg_half, hlt_half⟩)
          · right
            have hsin_pos : 0 < Real.sin (π - θ) :=
              Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ_all.2])
                (by linarith [not_lt.mp hlt_half, Real.pi_pos])
            rw [Real.sin_pi_sub] at hsin_pos
            exact mul_pos hr hsin_pos
        dsimp only [fpol]; rw [indicator_of_notMem hnot, smul_zero, ENNReal.ofReal_zero]
      rw [lintegral_congr_ae hzero_ae, lintegral_zero]
  rw [lintegral_congr_ae hinner_θ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((hAng_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).indicator measurableSet_Ioo)
      (ae_of_all _ fun θ ↦ indicator_nonneg (fun u _ ↦ hAng_nn u) θ),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun θ _ ↦
      indicator_nonneg (fun u _ ↦ hAng_nn u) θ)]
  have hint_eq : (∫ θ in Ioo (-π) π, (Ioo (-π) (-(π / 2))).indicator ang θ) =
      ∫ θ in (-π)..(-(π / 2)), ang θ := by
    have hsub : Ioo (-π) (-(π / 2)) ⊆ Ioo (-π) π :=
      fun x hx ↦ ⟨hx.1, lt_trans hx.2 (by linarith [Real.pi_pos])⟩
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  rw [hint_eq]
  let g : ℝ → ℝ := fun θ ↦ -Real.arctan ((Real.cos θ / Real.sin θ - ρ) / √(1 - ρ ^ 2)) / (2 * π)
  have hderiv_g : ∀ θ ∈ Ioo (-π) 0, HasDerivAt g (ang θ) θ := by
    intro θ hθ
    have hsin_neg : Real.sin θ < 0 := by
      have h := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1] : 0 < θ + π)
        (by linarith [hθ.2] : θ + π < π)
      rw [Real.sin_add_pi] at h; linarith
    have hcot : HasDerivAt (fun x : ℝ ↦ Real.cos x / Real.sin x) (-1 / Real.sin θ ^ 2) θ := by
      convert (Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hsin_neg.ne using 1
      have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      symm
      calc (-Real.sin θ * Real.sin θ - Real.cos θ * Real.cos θ) / Real.sin θ ^ 2
          = -(Real.cos θ ^ 2 + Real.sin θ ^ 2) / Real.sin θ ^ 2 := by ring
        _ = -1 / Real.sin θ ^ 2 := by rw [hsc]
    have harg_deriv : HasDerivAt (fun x : ℝ ↦ (Real.cos x / Real.sin x - ρ) / √(1 - ρ ^ 2))
        ((-1 / Real.sin θ ^ 2) / √(1 - ρ ^ 2)) θ :=
      (hcot.sub_const ρ).div_const √(1 - ρ ^ 2)
    have hatan := (Real.hasDerivAt_arctan _).comp θ harg_deriv
    convert hatan.neg.div_const (2 * π) using 1
    · dsimp [g]
    · dsimp [ang]
      have hsin_ne : Real.sin θ ≠ 0 := hsin_neg.ne
      have hsq_ne : √(1 - ρ ^ 2) ≠ 0 := hs.ne'
      have h1m : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos hlt).ne'
      have hq_ne : 1 - 2 * ρ * Real.sin θ * Real.cos θ ≠ 0 := (sin_cos_quad_pos hlt θ).ne'
      have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hquad_id : (1 - ρ ^ 2) * Real.sin θ ^ 2 + (Real.cos θ - ρ * Real.sin θ) ^ 2 =
          1 - 2 * ρ * Real.sin θ * Real.cos θ := by
        calc (1 - ρ ^ 2) * Real.sin θ ^ 2 + (Real.cos θ - ρ * Real.sin θ) ^ 2
            = (Real.cos θ ^ 2 + Real.sin θ ^ 2) - 2 * ρ * Real.sin θ * Real.cos θ := by ring
          _ = 1 - 2 * ρ * Real.sin θ * Real.cos θ := by rw [hsc]
      have h1 : 1 + ((Real.cos θ / Real.sin θ - ρ) / √(1 - ρ ^ 2)) ^ 2 =
          (1 - 2 * ρ * Real.sin θ * Real.cos θ) / ((1 - ρ ^ 2) * Real.sin θ ^ 2) := by
        rw [div_pow, hsq]
        field_simp [hsin_ne, h1m]; linarith [hquad_id]
      rw [h1]
      field_simp [hsin_ne, hsq_ne, h1m, hq_ne, Real.pi_ne_zero]
      rw [hsq]
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫ θ in (-π + 1 / ((n : ℝ) + 2))..(-(π / 2)), ang θ)
      atTop (nhds (∫ θ in (-π)..(-(π / 2)), ang θ)) := by
    have harg : Tendsto (fun n : ℕ ↦ -π + 1 / ((n : ℝ) + 2)) atTop (nhds (-π)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        have hfun : (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) =
            fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) := by
          ext n; push_cast; ring
        rw [hfun]; exact h0
      simpa using tendsto_const_nhds.add h1
    have hrew : (fun n : ℕ ↦ ∫ θ in (-π + 1 / ((n : ℝ) + 2))..(-(π / 2)), ang θ) =
        fun n : ℕ ↦ -(∫ θ in (-(π / 2))..(-π + 1 / ((n : ℝ) + 2)), ang θ) := by
      ext n; exact intervalIntegral.integral_symm _ _
    have hlim' : Tendsto (fun n : ℕ ↦ ∫ θ in (-(π / 2))..(-π + 1 / ((n : ℝ) + 2)), ang θ)
        atTop (nhds (∫ θ in (-(π / 2))..(-π), ang θ)) :=
      (intervalIntegral.continuous_primitive (hAng_cont.intervalIntegrable · ·)
        (-(π / 2))).continuousAt.tendsto.comp harg
    rw [hrew, intervalIntegral.integral_symm (-(π / 2)) (-π)]
    exact hlim'.neg
  have hlim_ftc : Tendsto (fun n : ℕ ↦ ∫ θ in (-π + 1 / ((n : ℝ) + 2))..(-(π / 2)), ang θ)
      atTop (nhds (Real.arcsin ρ / (2 * π) + 1 / 4)) := by
    have heq_n : ∀ᶠ n : ℕ in atTop,
        (∫ θ in (-π + 1 / ((n : ℝ) + 2))..(-(π / 2)), ang θ) =
          g (-(π / 2)) - g (-π + 1 / ((n : ℝ) + 2)) := by
      filter_upwards [eventually_ge_atTop 1] with n _
      have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
      have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hle : -π + 1 / ((n : ℝ) + 2) ≤ -(π / 2) := by linarith [Real.two_le_pi]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ hθ ↦ hderiv_g θ ⟨by rw [uIcc_of_le hle] at hθ; linarith [hθ.1],
          by rw [uIcc_of_le hle] at hθ; linarith [hθ.2, Real.pi_pos]⟩)
        (hAng_cont.intervalIntegrable _ _)
    refine Tendsto.congr' (heq_n.mono fun _ h ↦ h.symm) ?_
    have hg_right : g (-(π / 2)) = Real.arcsin ρ / (2 * π) := by
      dsimp [g]; simp only [Real.cos_neg, Real.cos_pi_div_two, zero_div, zero_sub, neg_div,
        Real.arctan_neg, neg_neg, arctan_div_sqrt_eq_arcsin hlt]
    have hden_neg : ∀ᶠ n : ℕ in atTop, Real.sin (-π + 1 / ((n : ℝ) + 2)) < 0 := by
      filter_upwards [eventually_ge_atTop 1] with n _
      have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
      have h2 : 1 / ((n : ℝ) + 2) < π := by
        have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith [Real.two_le_pi]
      have h := Real.sin_pos_of_pos_of_lt_pi h1 h2
      have hshift : (-π + 1 / ((n : ℝ) + 2)) + π = 1 / ((n : ℝ) + 2) := by ring
      linarith [Real.sin_add_pi (-π + 1 / ((n : ℝ) + 2)), hshift ▸ h]
    have hcot_top : Tendsto (fun n : ℕ ↦
        Real.cos (-π + 1 / ((n : ℝ) + 2)) / Real.sin (-π + 1 / ((n : ℝ) + 2))) atTop atTop := by
      have harg : Tendsto (fun n : ℕ ↦ -π + 1 / ((n : ℝ) + 2)) atTop (nhds (-π)) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
          have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
          have hfun : (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) =
              fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) := by
            ext n; push_cast; ring
          rw [hfun]; exact h0
        simpa using tendsto_const_nhds.add h1
      have hnum : Tendsto (fun n : ℕ ↦ -Real.cos (-π + 1 / ((n : ℝ) + 2))) atTop (nhds 1) := by
        simpa using (Real.continuous_cos.continuousAt.tendsto.comp harg).neg
      have hden : Tendsto (fun n : ℕ ↦ -Real.sin (-π + 1 / ((n : ℝ) + 2)))
          atTop (nhdsWithin 0 (Ioi 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using (Real.continuous_sin.continuousAt.tendsto.comp harg).neg
        · filter_upwards [hden_neg] with n hn; exact neg_pos.mpr hn
      simpa [div_eq_mul_inv, neg_div_neg_eq] using
        Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1) hnum
          (tendsto_inv_nhdsGT_zero.comp hden)
    have hu_top := Tendsto.atTop_div_const hs (hcot_top.atTop_add (tendsto_const_nhds (x := -ρ)))
    have hg_left :
        Tendsto (fun n : ℕ ↦ g (-π + 1 / ((n : ℝ) + 2))) atTop (nhds (-(1 / 4 : ℝ))) := by
      have h0 := ((tendsto_nhds_of_tendsto_nhdsWithin
        (Real.tendsto_arctan_atTop.comp hu_top)).neg).div_const (2 * π)
      have hfun : (fun n : ℕ ↦ g (-π + 1 / ((n : ℝ) + 2))) =
          fun n : ℕ ↦ -(Real.arctan (((Real.cos (-π + 1 / ((n : ℝ) + 2)) /
            Real.sin (-π + 1 / ((n : ℝ) + 2)) + -ρ) / √(1 - ρ ^ 2)))) / (2 * π) := by
        ext n; dsimp [g]; ring_nf
      have hlim : -(π / 2) / (2 * π) = -(1 / 4 : ℝ) := by field_simp [Real.pi_ne_zero]; ring
      rw [hfun, ← hlim]; exact h0
    rw [hg_right]
    convert tendsto_const_nhds.sub hg_left using 2; ring
  exact tendsto_nhds_unique hlim_int hlim_ftc

/-- **General bivariate normal cross-expectation (Section 3, Example 1, line 371)**:
for `|t₁| ≤ 1` and `|t₂| ≤ 1`,
`E[F_{t₁}(X₂, Y₂)] = arcsin((t₁ + t₂) / 2) / (2π) + 1 / 4`. -/
theorem bivariateNormalCrossExpectation_eq_arcsin
    {t₁ t₂ : ℝ} (ht₁ : |t₁| ≤ 1) (ht₂ : |t₂| ≤ 1) :
    bivariateNormalCrossExpectation t₁ t₂ = Real.arcsin ((t₁ + t₂) / 2) / (2 * π) + 1 / 4 := by
  have havg : |(t₁ + t₂) / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_add_le t₁ t₂]
  rw [bivariateNormalCrossExpectation_eq_bivariateStdGaussianCDF_zero ht₁ ht₂,
    bivariateStdGaussianCDF_zero_zero_eq_arcsin havg]

end BivariateNormalOrthant

end Papers.arxiv_2603_25055

end
