module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sie Hendrata Dharmawan (Hendrata Dharmawan) and Peter Chin, "When Is Membership Graded?
Identifiability and Resolution Limits of a Graded Gaussian Mixture Model", arXiv:2611.21863 (v1),
https://arxiv.org/abs/2611.21863. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Papers.arxiv_2611_21863.CumulantsLookalike

import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Le Cam Sample-Size Bounds and KL Divergence Properties

This module formalizes the Le Cam testing lower bound in Section 4.3 (`\label{thm:lecam}`) and
the supporting KL divergence positivity, finiteness, and scale-invariance lemmas in Appendix B
(`\label{app:hard}`) of Dharmawan and Chin, *When Is Membership Graded? Identifiability and
Resolution Limits of a Graded Gaussian Mixture Model* (`arXiv:2611.21863v1`).

## Main definitions

- `Papers.arxiv_2611_21863.nHard`: the certified sample size against the hard-membership look-alike,
  `n_hard(θ) = (2 KL(f_θ ‖ G_θ))⁻¹`.

## Main results

- `Papers.arxiv_2611_21863.klDiv_pi_const`,
  `Papers.arxiv_2611_21863.abs_measureReal_sub_le_half_tvDist`,
  `Papers.arxiv_2611_21863.llr_withDensity_ofReal_ae`,
  `Papers.arxiv_2611_21863.klDiv_withDensity_ne_top_and_toReal`,
  `Papers.arxiv_2611_21863.pinsker_pi_lower_bound`: product-KL tensorization, Pinsker lower bounds,
  and log-likelihood ratio formulas for positive densities.
- `Papers.arxiv_2611_21863.symG2M2Measure_ne_lookalikeMeasure`,
  `Papers.arxiv_2611_21863.klDiv_symG2M2_lookalike_pos`,
  `Papers.arxiv_2611_21863.klDiv_symG2M2_lookalike_ne_top`,
  `Papers.arxiv_2611_21863.klDiv_symG2M2_lookalike_scale`: strict positivity, finiteness, and
  `(d, c)`-scale invariance of `KL(f_θ ‖ G_θ)`.
- `Papers.arxiv_2611_21863.nHard_pos`, `Papers.arxiv_2611_21863.nHard_scale`,
  `Papers.arxiv_2611_21863.lecam_pinsker_lower_bound_set`,
  `Papers.arxiv_2611_21863.lecam_pinsker_lower_bound`,
  `Papers.arxiv_2611_21863.lecam_pinsker_lower_bound_of_le_nHard` (`thm:lecam`): strict positivity
  and scale invariance of `nHard`, and the Pinsker / Le Cam testing lower bound
  `1 - (1 / 2) √(n / nHard s r t)` for measurable sets and Boolean tests.

## Source correspondence

- `sections/graded_vs_hard.tex` (`\label{thm:lecam}`).
- `sections/appendix_proofs.tex` (`\label{app:hard}`).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2611_21863

/-! ### Definition of `nHard` and general KL / TV helpers -/

/-- Certified sample size for distinguishing `symG2M2Measure s r t` from the hard-membership
look-alike `lookalikeMeasure s r t`: `n_hard(θ) = (2 KL(f_θ ‖ G_θ))⁻¹`. -/
def nHard (s r t : ℝ) : ℝ :=
  1 / (2 * (klDiv (symG2M2Measure s r t) (lookalikeMeasure s r t)).toReal)

/-- Unfolding lemma for `nHard`. -/
theorem nHard_def (s r t : ℝ) :
    nHard s r t = 1 / (2 * (klDiv (symG2M2Measure s r t) (lookalikeMeasure s r t)).toReal) :=
  (rfl)

private lemma klDiv_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  let _ : IsFiniteMeasure (μ.map e) := Measure.isFiniteMeasure_map μ e
  let _ : IsFiniteMeasure (ν.map e) := Measure.isFiniteMeasure_map ν e
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rw [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable] at h
  simpa using h

private lemma measure_pi_fin_zero_eq {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Measure.pi (fun _ : Fin 0 ↦ μ) = Measure.pi (fun _ : Fin 0 ↦ ν) := by
  ext s _
  by_cases h0 : (Fin.elim0 : Fin 0 → α) ∈ s
  · have hs_univ : s = Set.univ := by
      ext f; simp only [Set.mem_univ, iff_true]; convert h0 using 1
    subst hs_univ; simp
  · have hs_empty : s = ∅ := by
      ext f; simp only [Set.mem_empty_iff_false, iff_false]
      intro hf; apply h0; convert hf using 1
    subst hs_empty; simp

/-- Tensorization of relative entropy over `n`-fold i.i.d. products. -/
theorem klDiv_pi_const {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    klDiv (Measure.pi (fun _ : Fin n ↦ μ)) (Measure.pi (fun _ : Fin n ↦ ν)) = n * klDiv μ ν := by
  induction n with
  | zero => rw [measure_pi_fin_zero_eq μ ν, klDiv_self, Nat.cast_zero, zero_mul]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0)
    have hmp1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).map_eq
    have hmp2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0).map_eq
    rw [← klDiv_map_equiv e, hmp1, hmp2, TauCeti.klDiv_prod_prod, ih]
    push_cast; ring

/-- Upper bound on the absolute difference of event probabilities by half the total variation
distance. -/
theorem abs_measureReal_sub_le_half_tvDist {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Set α} (hA : MeasurableSet A) :
    |P.real A - Q.real A| ≤ (1 / 2 : ℝ) * tvDist P Q := by
  have hle : ∀ (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      μ.real A - ν.real A ≤ (1 / 2 : ℝ) * tvDist μ ν := by
    intro μ ν _ _
    have h2c : etvDist μ ν ≤ 2 * ENNReal.ofReal ((1 / 2 : ℝ) * tvDist μ ν) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
        show (2 : ℝ) * (1 / 2 * tvDist μ ν) = tvDist μ ν by ring, ofReal_tvDist]
    have hr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν A, ENNReal.ofReal_ne_top⟩)
      ((etvDist_le_two_mul_iff (μ := μ) (ν := ν) (by simp)).mp h2c A hA)
    rw [ENNReal.toReal_add (measure_ne_top ν A) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num) tvDist_nonneg)] at hr
    simpa [Measure.real] using sub_le_iff_le_add'.mpr hr
  rw [abs_le]
  exact ⟨by have h := hle Q P; rw [tvDist_comm] at h; linarith, hle P Q⟩

/-- Almost-everywhere formula for the log-likelihood ratio of two measures with strictly positive
Lebesgue densities. -/
lemma llr_withDensity_ofReal_ae {f g : ℝ → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_pos : ∀ x, 0 < f x) (hg_pos : ∀ x, 0 < g x) :
    llr (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) =ᵐ[
      volume.withDensity fun x ↦ ENNReal.ofReal (f x)] fun x ↦ Real.log (f x) - Real.log (g x) := by
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have hμv : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hvν : volume ≪ volume.withDensity fun x ↦ ENNReal.ofReal (g x) :=
    absolutelyContinuous_withDensity_ofReal hg_meas.aemeasurable (ae_of_all _ hg_pos)
  have hinv_ν : ((volume.withDensity fun x ↦ ENNReal.ofReal (g x)).rnDeriv volume)⁻¹ =ᵐ[volume]
      volume.rnDeriv (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) := by
    filter_upwards [Measure.inv_rnDeriv hvν] with x hx
    simp only [Pi.inv_apply] at hx ⊢; rw [← hx, inv_inv]
  filter_upwards [(hμv.trans hvν).ae_le (Measure.rnDeriv_mul_rnDeriv hμv),
    hμv.ae_le (Measure.rnDeriv_withDensity volume hf_meas.ennreal_ofReal),
    hμv.ae_le (Measure.rnDeriv_withDensity volume hg_meas.ennreal_ofReal),
    hμv.ae_le hinv_ν] with x hprod hfx hgx hinv
  have hfx' : μ.rnDeriv (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) x =
      ENNReal.ofReal (f x) * (ENNReal.ofReal (g x))⁻¹ := by
    rw [← hprod, Pi.mul_apply, hfx, ← hinv, Pi.inv_apply, hgx]
  rw [llr, hfx', ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (hf_pos x).le, ENNReal.toReal_ofReal (hg_pos x).le,
    Real.log_mul (hf_pos x).ne' (inv_ne_zero (hg_pos x).ne'),
    Real.log_inv, sub_eq_add_neg]

/-- Finiteness and integral formula for `klDiv μ ν` when `μ` and `ν` have strictly positive
Lebesgue densities `f` and `g` whose logarithms are `μ`-integrable. -/
lemma klDiv_withDensity_ne_top_and_toReal {μ ν : Measure ℝ} {f g : ℝ → ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_eq : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hν_eq : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x))
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_pos : ∀ x, 0 < f x) (hg_pos : ∀ x, 0 < g x)
    (hf_int : Integrable (fun x ↦ Real.log (f x)) μ)
    (hg_int : Integrable (fun x ↦ Real.log (g x)) μ) :
    klDiv μ ν ≠ ∞ ∧ (klDiv μ ν).toReal = (∫ x, Real.log (f x) ∂μ) - ∫ x, Real.log (g x) ∂μ := by
  have hμν : μ ≪ ν := by
    rw [hμ_eq, hν_eq]
    exact (withDensity_absolutelyContinuous _ _).trans (absolutelyContinuous_withDensity_ofReal
      hg_meas.aemeasurable (ae_of_all _ hg_pos))
  have hllr : llr μ ν =ᵐ[μ] fun x ↦ Real.log (f x) - Real.log (g x) := by
    rw [hμ_eq, hν_eq]; exact llr_withDensity_ofReal_ae hf_meas hg_meas hf_pos hg_pos
  have hint : Integrable (llr μ ν) μ := (integrable_congr hllr).mpr (hf_int.sub hg_int)
  refine ⟨klDiv_ne_top hμν hint, ?_⟩
  rw [toReal_klDiv_of_measure_eq hμν (by simp), integral_congr_ae hllr, integral_sub hf_int hg_int]

/-! ### MGF tail bounds and non-equality of `symG2M2Measure` and `lookalikeMeasure` -/

private lemma rpow_mul_sq_neg {a z r : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) :
    (a * z ^ 2) ^ (-r) = a ^ (-r) * z ^ (-(2 * r)) := by
  rw [Real.mul_rpow ha (sq_nonneg z), ← Real.rpow_natCast z 2, ← Real.rpow_mul hz]
  congr 2; ring

private lemma mgf_symG2M2Measure_sandwich {s r t : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (ht : 0 < t) :
    ∃ c C z₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ z₀ ∧ ∀ z ≥ z₀,
      c * z ^ (-(2 * r)) * Real.exp (s * z + t ^ 2 * z ^ 2 / 2) ≤
        mgf id (symG2M2Measure s r t) z ∧
      mgf id (symG2M2Measure s r t) z ≤
        C * z ^ (-(2 * r)) * Real.exp (s * z + t ^ 2 * z ^ 2 / 2) := by
  let _ := isProbabilityMeasureBeta hr hr
  have hB : 0 < beta r r := beta_pos hr hr
  have h2t : 0 < t ^ 2 := sq_pos_of_pos ht
  let c₁ : ℝ := min 1 ((1 / 2 : ℝ) ^ (r - 1))
  let C₁ : ℝ := max 1 ((1 / 2 : ℝ) ^ (r - 1))
  let z₀ : ℝ := max 1 (√(2 / t ^ 2))
  let c : ℝ := (beta r r)⁻¹ * c₁ * (Real.exp (-1) / r) * (2 * s + t ^ 2) ^ (-r)
  let C : ℝ := 2 * (beta r r)⁻¹ * C₁ * Real.Gamma r * (t ^ 2 / 2) ^ (-r)
  have hc₁ : 0 < c₁ := lt_min one_pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hC₁ : 0 < C₁ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hc : 0 < c := by dsimp only [c]; positivity [hB, hc₁, Real.exp_pos (-1), hr]
  have hC : 0 < C := by dsimp only [C]; positivity [hB, hC₁, Real.Gamma_pos_of_pos hr]
  refine ⟨c, C, z₀, hc, hC, le_max_left _ _, fun z hz ↦ ?_⟩
  have hz1 : 1 ≤ z := le_trans (le_max_left _ _) hz
  have hz_pos : 0 < z := lt_of_lt_of_le one_pos hz1
  let A : ℝ := s * z + t ^ 2 * z ^ 2 / 2
  let B : ℝ := 2 * s * z + t ^ 2 * z ^ 2
  have hB_ge2 : 2 ≤ B := by
    have htz : 2 / t ^ 2 ≤ z ^ 2 := by
      calc 2 / t ^ 2 = (√(2 / t ^ 2)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ z ^ 2 := by nlinarith [Real.sqrt_nonneg (2 / t ^ 2), le_trans (le_max_right _ _) hz]
    linarith [(div_le_iff₀' h2t).mp htz, show 0 ≤ 2 * s * z by positivity]
  have hB_pos : 0 < B := by linarith
  have hB_le : B ≤ (2 * s + t ^ 2) * z ^ 2 := by
    have : z ≤ z ^ 2 := by nlinarith
    dsimp only [B]; nlinarith [show 0 ≤ 2 * s by positivity]
  let φ : ℝ → ℝ := fun u ↦
    Real.exp (s * z * (-1 + 2 * u) + t ^ 2 * z ^ 2 * (1 + (-1 + 2 * u) ^ 2) / 4 - A) *
      ((beta r r)⁻¹ * u ^ (r - 1) * (1 - u) ^ (r - 1))
  have hmgf_int : Integrable (fun u : ℝ ↦
      Real.exp (z * (u * s + (1 - u) * -s) + z ^ 2 * (condVar t t u : ℝ) / 2))
      (betaMeasure r r) := by
    refine (integrable_const (Real.exp A)).mono' (by fun_prop) ?_
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure r r] with u hu
    rw [Real.norm_of_nonneg (by positivity)]; refine Real.exp_le_exp.mpr ?_
    have hu' : -1 + 2 * u ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hu2 : (2 * u - 1) ^ 2 ≤ 1 := by nlinarith [hu'.1, hu'.2]
    have h2 : s * z * (-1 + 2 * u) ≤ s * z := by nlinarith [hu'.2, show 0 ≤ s * z by positivity]
    rw [show z * (u * s + (1 - u) * -s) = s * z * (-1 + 2 * u) by ring, coe_condVar_sym]
    dsimp only [A]; nlinarith [show 0 ≤ z ^ 2 * t ^ 2 by positivity]
  have harg_id : ∀ u,
      A + (s * z * (-1 + 2 * u) + t ^ 2 * z ^ 2 * (1 + (-1 + 2 * u) ^ 2) / 4 - A) =
        z * (u * s + (1 - u) * -s) + z ^ 2 * (condVar t t u : ℝ) / 2 := fun u ↦ by
    rw [coe_condVar_sym]; ring
  have hmgf_eq : mgf id (symG2M2Measure s r t) z = Real.exp A * ∫ u in Ioo (0 : ℝ) 1, φ u := by
    rw [symG2M2Measure_def, mgf_g2m2Measure hr hr,
      TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hr hr, smul_eq_mul,
      one_div, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun (u : ℝ) _ ↦ ?_
    dsimp only [φ]; rw [smul_eq_mul, ← harg_id u, Real.exp_add]; ring
  have hφ_int : IntegrableOn φ (Ioo 0 1) := by
    rw [TauCeti.Probability.integrable_betaMeasure_iff hr hr] at hmgf_int
    refine ((hmgf_int.const_mul (Real.exp (-A))).integrableOn).congr_fun
      (fun u hu ↦ ?_) measurableSet_Ioo
    have hpdf : betaPDFReal r r u = (beta r r)⁻¹ * u ^ (r - 1) * (1 - u) ^ (r - 1) := by
      rw [betaPDFReal, ite_eq_left ⟨hu.1, hu.2⟩]; ring
    simp only [smul_eq_mul, hpdf]; dsimp only [φ]
    rw [← harg_id u, Real.exp_add, mul_left_comm (Real.exp (-A)), mul_assoc,
      ← mul_assoc (Real.exp (-A)), ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]; ring
  have hφ_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ φ u := fun u hu ↦ by
    dsimp only [φ]; positivity [hB.le, Real.rpow_nonneg hu.1.le (r - 1),
      Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) (r - 1)]
  have hsplit_int : ∫ u in Ioo (0 : ℝ) 1, φ u =
      (∫ u in Ioo (0 : ℝ) (1 / 2), φ u) + ∫ u in Ioo (1 / 2 : ℝ) 1, φ u := by
    have hdisj : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ico (1 / 2 : ℝ) 1) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
    rw [← Ioo_union_Ico_eq_Ioo (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num),
      setIntegral_union hdisj measurableSet_Ico
        (hφ_int.mono_set (Ioo_subset_Ioo_right (by norm_num)))
        (hφ_int.mono_set fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩),
      integral_Ico_eq_integral_Ioo]
  have hchange_right :
      ∫ u in Ioo (1 / 2 : ℝ) 1, φ u = ∫ y in Ioo (0 : ℝ) (1 / 2), φ (1 - y) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      intervalIntegral.integral_comp_sub_left φ 1]; norm_num
  have hφ_sub_int : IntegrableOn (fun y ↦ φ (1 - y)) (Ioo 0 (1 / 2)) := by
    have hi : IntervalIntegrable (fun y ↦ φ (1 - y)) volume 0 (1 / 2) := by
      have h12 : (1 / 2 : ℝ) ≤ 1 := by norm_num
      have h := (((intervalIntegrable_iff_integrableOn_Ioo_of_le h12).mpr
        (hφ_int.mono_set (Ioo_subset_Ioo_left (by norm_num)))).comp_sub_left 1).symm
      norm_num at h; exact h
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hi
  have hleft_le_right : ∫ u in Ioo (0 : ℝ) (1 / 2), φ u ≤ ∫ u in Ioo (1 / 2 : ℝ) 1, φ u := by
    rw [hchange_right]
    refine setIntegral_mono_on (hφ_int.mono_set (Ioo_subset_Ioo_right (by norm_num)))
      hφ_sub_int measurableSet_Ioo fun u hu ↦ ?_
    dsimp only [φ]
    have h1 : s * z * (-1 + 2 * u) ≤ s * z * (-1 + 2 * (1 - u)) := by
      nlinarith [hu.2, show 0 ≤ s * z by positivity]
    rw [show (-1 + 2 * u) ^ 2 = (-1 + 2 * (1 - u)) ^ 2 by ring,
      show (beta r r)⁻¹ * u ^ (r - 1) * (1 - u) ^ (r - 1) =
        (beta r r)⁻¹ * (1 - u) ^ (r - 1) * (1 - (1 - u)) ^ (r - 1) by ring_nf]
    gcongr
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hB.le)
      (Real.rpow_nonneg (sub_nonneg.mpr (le_trans hu.2.le (by norm_num))) _))
      (Real.rpow_nonneg (by linarith [hu.1]) _)
  have hφ_sub : ∀ y, φ (1 - y) =
      Real.exp (-(2 * s * z * y + t ^ 2 * z ^ 2 * y * (1 - y))) *
        ((beta r r)⁻¹ * (1 - y) ^ (r - 1) * y ^ (r - 1)) := fun y ↦ by
    dsimp only [φ]
    rw [show s * z * (-1 + 2 * (1 - y)) + t ^ 2 * z ^ 2 * (1 + (-1 + 2 * (1 - y)) ^ 2) / 4 - A =
      -(2 * s * z * y + t ^ 2 * z ^ 2 * y * (1 - y)) by dsimp only [A]; ring, sub_sub_cancel]
  have h1y_bounds : ∀ y ∈ Ioo (0 : ℝ) (1 / 2),
      c₁ ≤ (1 - y) ^ (r - 1) ∧ (1 - y) ^ (r - 1) ≤ C₁ := fun y hy ↦ by
    by_cases hr1 : 0 ≤ r - 1
    · exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow (by norm_num) (by linarith [hy.2]) hr1),
        ((Real.rpow_le_rpow (by linarith [hy.2]) (by linarith [hy.1]) hr1).trans_eq
          (Real.one_rpow _)).trans (le_max_left _ _)⟩
    · exact ⟨(min_le_left _ _).trans ((Real.one_rpow _).symm.trans_le
          (Real.rpow_le_rpow_of_nonpos (by linarith [hy.2]) (by linarith [hy.1])
            (le_of_not_ge hr1))),
        (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hy.2])
          (le_of_not_ge hr1)).trans (le_max_right _ _)⟩
  have hlower_int :
      (beta r r)⁻¹ * c₁ * (Real.exp (-1) / r) * (2 * s + t ^ 2) ^ (-r) * z ^ (-(2 * r)) ≤
        ∫ u in Ioo (0 : ℝ) 1, φ u := by
    have hge_right : ∫ u in Ioo (1 / 2 : ℝ) 1, φ u ≤ ∫ u in Ioo (0 : ℝ) 1, φ u := by
      linarith [hsplit_int, setIntegral_nonneg (μ := volume) measurableSet_Ioo fun u hu ↦
        hφ_nn u (Ioo_subset_Ioo_right (by norm_num : (1 / 2 : ℝ) ≤ 1) hu)]
    have hsub_B : Ioo (0 : ℝ) (1 / B) ⊆ Ioo (0 : ℝ) (1 / 2) :=
      Ioo_subset_Ioo_right (one_div_le_one_div_of_le two_pos hB_ge2)
    have hmono_set :
        ∫ y in Ioo (0 : ℝ) (1 / B), φ (1 - y) ≤ ∫ y in Ioo (0 : ℝ) (1 / 2), φ (1 - y) :=
      setIntegral_mono_set hφ_sub_int (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦
        hφ_nn (1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩) hsub_B.eventuallySubset
    have hpow_eq : ∫ y in Ioo (0 : ℝ) (1 / B), ((beta r r)⁻¹ * c₁ * Real.exp (-1)) * y ^ (r - 1) =
        (beta r r)⁻¹ * c₁ * (Real.exp (-1) / r) * B ^ (-r) := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (one_div_nonneg.mpr hB_pos.le),
        integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith),
        show r - 1 + 1 = r by ring, sub_zero, one_div, Real.inv_rpow hB_pos.le,
        ← Real.rpow_neg hB_pos.le]; ring
    have hpt_lb : ∀ y ∈ Ioo (0 : ℝ) (1 / B),
        ((beta r r)⁻¹ * c₁ * Real.exp (-1)) * y ^ (r - 1) ≤ φ (1 - y) := fun y hy ↦ by
      rw [hφ_sub]
      have hBy : 2 * s * z * y + t ^ 2 * z ^ 2 * y * (1 - y) ≤ B * y := by
        dsimp only [B]
        nlinarith [mul_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg z)) (sq_nonneg y)]
      have hBy1 : B * y ≤ 1 := by
        have := mul_lt_mul_of_pos_left (by simpa [one_div] using hy.2 : y < B⁻¹) hB_pos
        rw [mul_inv_cancel₀ hB_pos.ne'] at this; exact this.le
      have hexp := Real.exp_le_exp.mpr
        (by linarith : (-1 : ℝ) ≤ -(2 * s * z * y + t ^ 2 * z ^ 2 * y * (1 - y)))
      have h1y := (h1y_bounds y (hsub_B hy)).1
      have hyr : 0 ≤ y ^ (r - 1) := Real.rpow_nonneg hy.1.le _
      rw [show ((beta r r)⁻¹ * c₁ * Real.exp (-1)) * y ^ (r - 1) =
        Real.exp (-1) * ((beta r r)⁻¹ * c₁ * y ^ (r - 1)) by ring]
      gcongr
    have hBr : (2 * s + t ^ 2) ^ (-r) * z ^ (-(2 * r)) ≤ B ^ (-r) := by
      rw [← rpow_mul_sq_neg (by positivity) hz_pos.le]
      exact Real.rpow_le_rpow_of_nonpos hB_pos hB_le (by linarith)
    have hint_lb : IntegrableOn
        (fun y ↦ ((beta r r)⁻¹ * c₁ * Real.exp (-1)) * y ^ (r - 1)) (Ioo 0 (1 / B)) := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ 1 / B)]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    calc (beta r r)⁻¹ * c₁ * (Real.exp (-1) / r) * (2 * s + t ^ 2) ^ (-r) * z ^ (-(2 * r))
        = (beta r r)⁻¹ * c₁ * (Real.exp (-1) / r) *
            ((2 * s + t ^ 2) ^ (-r) * z ^ (-(2 * r))) := by ring
      _ ≤ (beta r r)⁻¹ * c₁ * (Real.exp (-1) / r) * B ^ (-r) := by gcongr
      _ ≤ ∫ y in Ioo (0 : ℝ) (1 / B), φ (1 - y) :=
          hpow_eq ▸ setIntegral_mono_on hint_lb (hφ_sub_int.mono_set hsub_B)
            measurableSet_Ioo hpt_lb
      _ ≤ ∫ u in Ioo (0 : ℝ) 1, φ u := hmono_set.trans (hchange_right.symm.trans_le hge_right)
  let K : ℝ := t ^ 2 / 2 * z ^ 2
  have hK : 0 < K := by positivity
  have hGamma_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-K * y) * y ^ (r - 1)) (Ioi 0) := by
    have h0 : IntegrableOn (fun y : ℝ ↦ Real.exp (-(K * y)) * (K * y) ^ (r - 1)) (Ioi 0) := by
      simpa using
        (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ Real.exp (-u) * u ^ (r - 1)) 0 hK).mpr
          (by simpa using Real.GammaIntegral_convergent hr)
    refine IntegrableOn.congr_fun (h0.const_mul (K ^ (-(r - 1))))
      (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
    rw [Real.mul_rpow hK.le hy.le]
    calc K ^ (-(r - 1)) * (Real.exp (-(K * y)) * (K ^ (r - 1) * y ^ (r - 1)))
        = (K ^ (-(r - 1)) * K ^ (r - 1)) * (Real.exp (-(K * y)) * y ^ (r - 1)) := by ring
      _ = Real.exp (-K * y) * y ^ (r - 1) := by
          rw [← Real.rpow_add hK, neg_add_cancel, Real.rpow_zero, one_mul, neg_mul]
  have hGamma_eq : ∫ y in Ioi (0 : ℝ), Real.exp (-K * y) * y ^ (r - 1) =
      Real.Gamma r * (t ^ 2 / 2) ^ (-r) * z ^ (-(2 * r)) := by
    have hcomp :=
      integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u) * (K⁻¹ * u) ^ (r - 1)) 0 hK
    have hfun : (fun y : ℝ ↦ Real.exp (-K * y) * y ^ (r - 1)) =
        fun y ↦ Real.exp (-(K * y)) * (K⁻¹ * (K * y)) ^ (r - 1) := by
      ext y; rw [neg_mul, ← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul]
    have hpull : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * (K⁻¹ * u) ^ (r - 1) =
        K⁻¹ ^ (r - 1) * ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (r - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      rw [Real.mul_rpow (inv_nonneg.mpr hK.le) hu.le]; ring
    have hKpow : K⁻¹ * K⁻¹ ^ (r - 1) = K ^ (-r) := by
      rw [← Real.rpow_neg_one K, ← Real.rpow_mul hK.le, ← Real.rpow_add hK]; congr 1; ring
    rw [hfun, hcomp, mul_zero, smul_eq_mul, hpull, ← Real.Gamma_eq_integral hr, ← mul_assoc,
      hKpow, rpow_mul_sq_neg (by positivity) hz_pos.le]; ring
  have hupper_int : ∫ u in Ioo (0 : ℝ) 1, φ u ≤
      2 * (beta r r)⁻¹ * C₁ * Real.Gamma r * (t ^ 2 / 2) ^ (-r) * z ^ (-(2 * r)) := by
    have h2right : ∫ u in Ioo (0 : ℝ) 1, φ u ≤ 2 * ∫ y in Ioo (0 : ℝ) (1 / 2), φ (1 - y) := by
      rw [hsplit_int, ← hchange_right]; linarith
    have hpt_ub : ∀ y ∈ Ioo (0 : ℝ) (1 / 2),
        φ (1 - y) ≤ ((beta r r)⁻¹ * C₁) * (Real.exp (-K * y) * y ^ (r - 1)) := by
      intro y hy; rw [hφ_sub]
      have hexp := Real.exp_le_exp.mpr (by
        have : K * y ≤ t ^ 2 * z ^ 2 * y * (1 - y) := by
          dsimp only [K]
          nlinarith [mul_nonneg (sq_nonneg t) (mul_nonneg (sq_nonneg z) hy.1.le), hy.2]
        linarith [mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hs) hz_pos.le) hy.1.le] :
        -(2 * s * z * y + t ^ 2 * z ^ 2 * y * (1 - y)) ≤ -K * y)
      have h1y := (h1y_bounds y hy).2; have hyr : 0 ≤ y ^ (r - 1) := Real.rpow_nonneg hy.1.le _
      calc Real.exp (-(2 * s * z * y + t ^ 2 * z ^ 2 * y * (1 - y))) *
            ((beta r r)⁻¹ * (1 - y) ^ (r - 1) * y ^ (r - 1))
          ≤ Real.exp (-K * y) * ((beta r r)⁻¹ * C₁ * y ^ (r - 1)) := by
            gcongr
            exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hB.le)
              (Real.rpow_nonneg (by linarith [hy.2]) _)) hyr
        _ = ((beta r r)⁻¹ * C₁) * (Real.exp (-K * y) * y ^ (r - 1)) := by ring
    have hIoo_sub : Ioo (0 : ℝ) (1 / 2) ⊆ Ioi 0 := fun _ hy ↦ hy.1
    have hmono_ub := setIntegral_mono_on hφ_sub_int
      ((hGamma_int.mono_set hIoo_sub).const_mul _) measurableSet_Ioo hpt_ub
    have hset_ub := setIntegral_mono_set hGamma_int (ae_restrict_of_forall_mem measurableSet_Ioi
      fun y (hy : 0 < y) ↦ mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hy.le _))
      hIoo_sub.eventuallySubset
    have hright_ub : ∫ y in Ioo (0 : ℝ) (1 / 2), φ (1 - y) ≤
        (beta r r)⁻¹ * C₁ * Real.Gamma r * (t ^ 2 / 2) ^ (-r) * z ^ (-(2 * r)) := by
      calc ∫ y in Ioo (0 : ℝ) (1 / 2), φ (1 - y)
          ≤ ((beta r r)⁻¹ * C₁) * ∫ y in Ioo (0 : ℝ) (1 / 2), Real.exp (-K * y) * y ^ (r - 1) := by
              simpa [integral_const_mul] using hmono_ub
        _ ≤ ((beta r r)⁻¹ * C₁) * ∫ y in Ioi (0 : ℝ), Real.exp (-K * y) * y ^ (r - 1) :=
              mul_le_mul_of_nonneg_left hset_ub (mul_nonneg (inv_nonneg.mpr hB.le) hC₁.le)
        _ = (beta r r)⁻¹ * C₁ * Real.Gamma r * (t ^ 2 / 2) ^ (-r) * z ^ (-(2 * r)) := by
              rw [hGamma_eq]; ring
    linarith
  rw [hmgf_eq]; constructor
  · calc c * z ^ (-(2 * r)) * Real.exp (s * z + t ^ 2 * z ^ 2 / 2)
        = Real.exp A * ((beta r r)⁻¹ * c₁ * (Real.exp (-1) / r) *
            (2 * s + t ^ 2) ^ (-r) * z ^ (-(2 * r))) := by dsimp only [c, A]; ring
      _ ≤ Real.exp A * ∫ u in Ioo (0 : ℝ) 1, φ u :=
            mul_le_mul_of_nonneg_left hlower_int (Real.exp_pos _).le
  · calc Real.exp A * ∫ u in Ioo (0 : ℝ) 1, φ u
        ≤ Real.exp A * (2 * (beta r r)⁻¹ * C₁ * Real.Gamma r *
            (t ^ 2 / 2) ^ (-r) * z ^ (-(2 * r))) :=
            mul_le_mul_of_nonneg_left hupper_int (Real.exp_pos _).le
      _ = C * z ^ (-(2 * r)) * Real.exp (s * z + t ^ 2 * z ^ 2 / 2) := by
            dsimp only [C, A]; ring

private lemma mgf_lookalikeMeasure_sandwich {s r t : ℝ} (hr : 0 < r) :
    ∃ a b c₀ C₀ : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < c₀ ∧ 0 < C₀ ∧ ∀ z ≥ 0,
      c₀ * Real.exp (b * z + a * z ^ 2 / 2) ≤ mgf id (lookalikeMeasure s r t) z ∧
      mgf id (lookalikeMeasure s r t) z ≤ C₀ * Real.exp (b * z + a * z ^ 2 / 2) := by
  by_cases hlt : symKurtosis s r t < 0
  · refine ⟨(lookalikeT s r t) ^ 2, lookalikeS s r t, 1 / 2, 1,
      sq_nonneg _, by rw [lookalikeS_def]; exact Real.sqrt_nonneg _,
      by norm_num, one_pos, fun z hz ↦ ?_⟩
    rw [mgf_lookalikeMeasure_of_lt hr hlt z]
    have hs0 : 0 ≤ lookalikeS s r t := by rw [lookalikeS_def]; exact Real.sqrt_nonneg _
    have hexp :
        Real.exp (-lookalikeS s r t * z + (lookalikeT s r t) ^ 2 * z ^ 2 / 2) ≤
          Real.exp (lookalikeS s r t * z + (lookalikeT s r t) ^ 2 * z ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    constructor <;>
      linarith [Real.exp_pos (-lookalikeS s r t * z + (lookalikeT s r t) ^ 2 * z ^ 2 / 2)]
  · by_cases heq : symKurtosis s r t = 0
    · refine ⟨symVar s r t, 0, 1, 1, by rw [symVar_def]; positivity, le_rfl,
        one_pos, one_pos, fun z _ ↦ ?_⟩
      rw [mgf_lookalikeMeasure_of_eq hr heq z, zero_mul, zero_add, one_mul]
      exact ⟨le_rfl, le_rfl⟩
    · have hgt : 0 < symKurtosis s r t := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      have hv_nn : 0 ≤ symVar s r t := by rw [symVar_def]; positivity
      refine ⟨lookalikeVarPlus s r t, 0, 1 / 2, 1,
        by rw [lookalikeVarPlus_def]; exact mul_nonneg hv_nn (by positivity),
        le_rfl, by norm_num, one_pos, fun z _ ↦ ?_⟩
      rw [mgf_lookalikeMeasure_of_gt hr hgt z, zero_mul, zero_add]
      have hvm_le : lookalikeVarMinus s r t ≤ lookalikeVarPlus s r t := by
        rw [lookalikeVarMinus_def, lookalikeVarPlus_def]
        nlinarith [Real.sqrt_nonneg (symKurtosis s r t / 3)]
      have hexp :
          Real.exp (lookalikeVarMinus s r t * z ^ 2 / 2) ≤
            Real.exp (lookalikeVarPlus s r t * z ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg z])
      constructor <;> linarith [Real.exp_pos (lookalikeVarMinus s r t * z ^ 2 / 2)]

private lemma tendsto_add_log_div_sq (a b c : ℝ) :
    Tendsto (fun z : ℝ ↦ (a + b * Real.log z + c * z) / z ^ 2) atTop (𝓝 0) := by
  have hlog2 : Tendsto (fun z : ℝ ↦ Real.log z / z ^ 2) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2)).tendsto_div_nhds_zero).congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with z _; rw [Real.rpow_two])
  have h1 : Tendsto (fun z : ℝ ↦ a / z ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have h2 : Tendsto (fun z : ℝ ↦ b * (Real.log z / z ^ 2)) atTop (𝓝 0) := by
    simpa using hlog2.const_mul b
  have h3 : Tendsto (fun z : ℝ ↦ c / z) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hsum := (h1.add h2).add h3; rw [add_zero, add_zero] at hsum
  exact hsum.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with z _; field_simp)

private lemma tendsto_add_log_div (a b : ℝ) :
    Tendsto (fun z : ℝ ↦ (a + b * Real.log z) / z) atTop (𝓝 0) := by
  have hlog1 : Tendsto (fun z : ℝ ↦ Real.log z / z) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero).congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with z _; rw [Real.rpow_one])
  have h1 : Tendsto (fun z : ℝ ↦ a / z) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun z : ℝ ↦ b * (Real.log z / z)) atTop (𝓝 0) := by
    simpa using hlog1.const_mul b
  have hsum := h1.add h2; rw [add_zero] at hsum
  exact hsum.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with z _; field_simp)

/-- For `r > 0` and `t > 0`, `symG2M2Measure s r t` never equals `lookalikeMeasure s r t`. -/
theorem symG2M2Measure_ne_lookalikeMeasure {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    symG2M2Measure s r t ≠ lookalikeMeasure s r t := by
  intro heq
  wlog hs : 0 ≤ s
  · refine this hr ht ?_ (neg_nonneg.mpr (le_of_not_ge hs))
    have hk : symKurtosis (-s) r t = symKurtosis s r t := by
      simp only [symKurtosis_def, symKappa4_def, symVar_def, neg_sq]; ring
    have hv : symVar (-s) r t = symVar s r t := by simp [symVar_def]
    have hsG : lookalikeS (-s) r t = lookalikeS s r t := by simp [lookalikeS_def, hv, hk]
    have htG : lookalikeT (-s) r t = lookalikeT s r t := by simp [lookalikeT_def, hv, hsG]
    have hvp : lookalikeVarPlus (-s) r t = lookalikeVarPlus s r t := by
      simp [lookalikeVarPlus_def, hv, hk]
    have hvm : lookalikeVarMinus (-s) r t = lookalikeVarMinus s r t := by
      simp [lookalikeVarMinus_def, hv, hk]
    rw [symG2M2Measure_neg_s, heq]; simp only [lookalikeMeasure_def, hk, hv, hsG, htG, hvp, hvm]
  obtain ⟨c, C, z₀, hc, hC, hz₀, hmix⟩ := mgf_symG2M2Measure_sandwich hs hr ht
  obtain ⟨a, b, c₀, C₀, _, _, hc₀, hC₀, hlook⟩ := mgf_lookalikeMeasure_sandwich (s := s) hr
  have hmgf : ∀ z ≥ z₀,
      c * z ^ (-(2 * r)) * Real.exp (s * z + t ^ 2 * z ^ 2 / 2) ≤
        C₀ * Real.exp (b * z + a * z ^ 2 / 2) ∧
      c₀ * Real.exp (b * z + a * z ^ 2 / 2) ≤
        C * z ^ (-(2 * r)) * Real.exp (s * z + t ^ 2 * z ^ 2 / 2) := fun z hz ↦ by
    have h1 := hmix z hz; have h2 := hlook z (le_trans (by linarith) hz); rw [heq] at h1
    exact ⟨h1.1.trans h2.2, h2.1.trans h1.2⟩
  have hlog : ∀ z ≥ z₀,
      Real.log c - (2 * r) * Real.log z + s * z + t ^ 2 * z ^ 2 / 2 ≤
        Real.log C₀ + b * z + a * z ^ 2 / 2 ∧
      Real.log c₀ + b * z + a * z ^ 2 / 2 ≤
        Real.log C - (2 * r) * Real.log z + s * z + t ^ 2 * z ^ 2 / 2 := fun z hz ↦ by
    have hz_pos : 0 < z := lt_of_lt_of_le (by linarith) hz
    have hzr : 0 < z ^ (-(2 * r)) := Real.rpow_pos_of_pos hz_pos _
    obtain ⟨hlo, hhi⟩ := hmgf z hz
    have hlog1 := Real.log_le_log (by positivity) hlo
    have hlog2 := Real.log_le_log (by positivity) hhi
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hc.ne' hzr.ne',
      Real.log_rpow hz_pos, Real.log_exp,
      Real.log_mul hC₀.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog1
    rw [Real.log_mul hc₀.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hC.ne' hzr.ne',
      Real.log_rpow hz_pos, Real.log_exp] at hlog2
    exact ⟨by linarith, by linarith⟩
  have ha_eq : a = t ^ 2 := by
    have h1 : t ^ 2 / 2 - a / 2 ≤ 0 := ge_of_tendsto
      (tendsto_add_log_div_sq (Real.log C₀ - Real.log c) (2 * r) (b - s)) (by
      filter_upwards [eventually_ge_atTop z₀, eventually_gt_atTop (0 : ℝ)] with z hz hz0
      rw [le_div_iff₀ (sq_pos_of_pos hz0)]; linarith [(hlog z hz).1])
    have h2 : a / 2 - t ^ 2 / 2 ≤ 0 := ge_of_tendsto
      (tendsto_add_log_div_sq (Real.log C - Real.log c₀) (-(2 * r)) (s - b)) (by
      filter_upwards [eventually_ge_atTop z₀, eventually_gt_atTop (0 : ℝ)] with z hz hz0
      rw [le_div_iff₀ (sq_pos_of_pos hz0)]; linarith [(hlog z hz).2])
    linarith
  have hb_eq : b = s := by
    have h1 : s - b ≤ 0 := ge_of_tendsto (tendsto_add_log_div (Real.log C₀ - Real.log c) (2 * r))
      (by
        filter_upwards [eventually_ge_atTop z₀, eventually_gt_atTop (0 : ℝ)] with z hz hz0
        rw [le_div_iff₀ hz0]; have := (hlog z hz).1; rw [ha_eq] at this; linarith)
    have h2 : b - s ≤ 0 := ge_of_tendsto
      (tendsto_add_log_div (Real.log C - Real.log c₀) (-(2 * r))) (by
        filter_upwards [eventually_ge_atTop z₀, eventually_gt_atTop (0 : ℝ)] with z hz hz0
        rw [le_div_iff₀ hz0]; have := (hlog z hz).2; rw [ha_eq] at this; linarith)
    linarith
  have hc₀_le : c₀ ≤ 0 := ge_of_tendsto
    (by simpa [neg_mul] using (tendsto_rpow_neg_atTop (by positivity : 0 < 2 * r)).const_mul C)
    (by
      filter_upwards [eventually_ge_atTop z₀] with z hz
      have h2 := (hmgf z hz).2; rw [ha_eq, hb_eq] at h2
      exact le_of_mul_le_mul_right h2 (Real.exp_pos _))
  linarith

/-- For `r > 0` and `t > 0`, `KL(symG2M2Measure s r t ‖ lookalikeMeasure s r t) > 0`. -/
theorem klDiv_symG2M2_lookalike_pos {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    0 < klDiv (symG2M2Measure s r t) (lookalikeMeasure s r t) := by
  let _ := isProbabilityMeasure_symG2M2Measure (s := s) (r := r) (t := t) hr
  let _ := isProbabilityMeasure_lookalikeMeasure (s := s) (r := r) (t := t) hr
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  rw [klDiv_eq_zero_iff] at h0
  exact symG2M2Measure_ne_lookalikeMeasure hr ht h0

/-! ### Finiteness, scale invariance, and `thm:lecam` -/

/-- Uniform upper bound on `symG2M2Density s r t x` for `r > 0` and `t > 0`. -/
lemma symG2M2Density_le_const {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) (x : ℝ) :
    symG2M2Density s r t x ≤ (√(2 * π * (t ^ 2 / 2)))⁻¹ := by
  let _ := isProbabilityMeasureBeta hr hr
  rw [symG2M2Density_def, g2m2Density_def]
  have hle :
      (fun u ↦ gaussianPDFReal (u * s + (1 - u) * -s) (condVar t t u) x) ≤ᵐ[betaMeasure r r]
        fun _ ↦ (√(2 * π * (t ^ 2 / 2)))⁻¹ := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure r r] with u _
    have hcv : t ^ 2 / 2 ≤ (condVar t t u : ℝ) := by
      rw [coe_condVar_sym]; nlinarith [sq_nonneg (2 * u - 1), sq_nonneg t]
    have hinv : (√(2 * π * (condVar t t u : ℝ)))⁻¹ ≤ (√(2 * π * (t ^ 2 / 2)))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcv (by positivity)))
    have hexp :
        Real.exp (-(x - (u * s + (1 - u) * -s)) ^ 2 / (2 * (condVar t t u : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    rw [gaussianPDFReal_def]
    exact (mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) hexp).trans hinv
  calc ∫ u, gaussianPDFReal (u * s + (1 - u) * -s) (condVar t t u) x ∂(betaMeasure r r)
      ≤ ∫ _, (√(2 * π * (t ^ 2 / 2)))⁻¹ ∂(betaMeasure r r) :=
        integral_mono_ae (integrable_gaussianPDFReal_cond_betaMeasure hr hr ht ht x)
          (integrable_const _) hle
    _ = (√(2 * π * (t ^ 2 / 2)))⁻¹ := by simp [integral_const, probReal_univ]

/-- Gaussian lower tail bound on `symG2M2Density s r t x` for `r > 0` and `t > 0`. -/
lemma symG2M2Density_ge_exp_neg_sq {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) (x : ℝ) :
    (√(2 * π * t ^ 2))⁻¹ * Real.exp (-((2 * x ^ 2 + 2 * s ^ 2) / t ^ 2)) ≤
      symG2M2Density s r t x := by
  let _ := isProbabilityMeasureBeta hr hr
  rw [symG2M2Density_def, g2m2Density_def]
  have hge :
      (fun _ ↦ (√(2 * π * t ^ 2))⁻¹ * Real.exp (-((2 * x ^ 2 + 2 * s ^ 2) / t ^ 2))) ≤ᵐ[
        betaMeasure r r] fun u ↦ gaussianPDFReal (u * s + (1 - u) * -s) (condVar t t u) x := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure r r] with u hu
    have hcv_ge : t ^ 2 / 2 ≤ (condVar t t u : ℝ) := by
      rw [coe_condVar_sym]; nlinarith [sq_nonneg (2 * u - 1), sq_nonneg t]
    have hcv_le : (condVar t t u : ℝ) ≤ t ^ 2 := by
      simpa [max_self] using condVar_le_max (σ₁ := t) (σ₂ := t) hu
    have hinv : (√(2 * π * t ^ 2))⁻¹ ≤ (√(2 * π * (condVar t t u : ℝ)))⁻¹ :=
      inv_anti₀
        (Real.sqrt_pos.mpr (mul_pos (by positivity) (lt_of_lt_of_le (by positivity) hcv_ge)))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcv_le (by positivity)))
    have hmean_sq : (x - (u * s + (1 - u) * -s)) ^ 2 ≤ 2 * x ^ 2 + 2 * s ^ 2 := by
      have hw : (-1 + 2 * u) ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      have h1 : (u * s + (1 - u) * -s) ^ 2 ≤ s ^ 2 := by
        rw [show u * s + (1 - u) * -s = s * (-1 + 2 * u) by ring, mul_pow]
        nlinarith [sq_nonneg s]
      nlinarith [sq_nonneg (x + (u * s + (1 - u) * -s))]
    have hexp_arg : -((2 * x ^ 2 + 2 * s ^ 2) / t ^ 2) ≤
        -(x - (u * s + (1 - u) * -s)) ^ 2 / (2 * (condVar t t u : ℝ)) := by
      rw [neg_div, neg_le_neg_iff]
      exact div_le_div₀ (by positivity) hmean_sq (by positivity) (by linarith)
    rw [gaussianPDFReal_def]
    exact mul_le_mul hinv (Real.exp_le_exp.mpr hexp_arg)
      (Real.exp_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  calc (√(2 * π * t ^ 2))⁻¹ * Real.exp (-((2 * x ^ 2 + 2 * s ^ 2) / t ^ 2))
      = ∫ _, (√(2 * π * t ^ 2))⁻¹ * Real.exp (-((2 * x ^ 2 + 2 * s ^ 2) / t ^ 2)) ∂(
          betaMeasure r r) := by simp [integral_const, probReal_univ]
    _ ≤ ∫ u, gaussianPDFReal (u * s + (1 - u) * -s) (condVar t t u) x ∂(betaMeasure r r) :=
          integral_mono_ae (integrable_const _)
            (integrable_gaussianPDFReal_cond_betaMeasure hr hr ht ht x) hge

/-- Quadratic envelope bound on `|Real.log (symG2M2Density s' r' t' x)|`. -/
lemma abs_log_symG2M2Density_le {s' r' t' : ℝ} (hr' : 0 < r') (ht' : 0 < t') (x : ℝ) :
    |Real.log (symG2M2Density s' r' t' x)| ≤
      (|Real.log ((√(2 * π * (t' ^ 2 / 2)))⁻¹)| +
        |Real.log ((√(2 * π * t' ^ 2))⁻¹) - 2 * s' ^ 2 / t' ^ 2|) + (2 / t' ^ 2) * x ^ 2 := by
  let C₁ : ℝ := Real.log ((√(2 * π * (t' ^ 2 / 2)))⁻¹)
  let C₂ : ℝ := Real.log ((√(2 * π * t' ^ 2))⁻¹) - 2 * s' ^ 2 / t' ^ 2
  let D : ℝ := 2 / t' ^ 2
  have hup :=
    Real.log_le_log (symG2M2Density_pos (s := s') hr' ht' x) (symG2M2Density_le_const hr' ht' x)
  have hlo : C₂ - D * x ^ 2 ≤ Real.log (symG2M2Density s' r' t' x) := by
    have h1 :=
      Real.log_le_log (by positivity) (symG2M2Density_ge_exp_neg_sq (s := s') hr' ht' x)
    rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') (Real.exp_ne_zero _),
      Real.log_exp] at h1
    linarith [show Real.log (√(2 * π * t' ^ 2))⁻¹ + -((2 * x ^ 2 + 2 * s' ^ 2) / t' ^ 2) =
      C₂ - D * x ^ 2 by dsimp [C₂, D]; ring]
  have hD : 0 ≤ D * x ^ 2 := mul_nonneg (by positivity) (sq_nonneg x)
  rw [abs_le]
  constructor <;> linarith [abs_nonneg C₁, neg_abs_le C₂, le_abs_self C₁, abs_nonneg C₂]

/-- Integrability of `Real.log (symG2M2Density s' r' t' x)` under `symG2M2Measure s r t`. -/
lemma integrable_log_symG2M2Density {s r t s' r' t' : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hr' : 0 < r') (ht' : 0 < t') :
    Integrable (fun x ↦ Real.log (symG2M2Density s' r' t' x)) (symG2M2Measure s r t) := by
  let _ := isProbabilityMeasure_symG2M2Measure (s := s) (r := r) (t := t) hr; let _ := ht
  have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) (symG2M2Measure s r t) := by
    rw [symG2M2Measure_def]; exact integrable_pow_g2m2Measure hr hr 2
  let C₁ : ℝ := Real.log ((√(2 * π * (t' ^ 2 / 2)))⁻¹)
  let C₂ : ℝ := Real.log ((√(2 * π * t' ^ 2))⁻¹) - 2 * s' ^ 2 / t' ^ 2
  refine ((integrable_const (|C₁| + |C₂|)).add (hx2.const_mul (2 / t' ^ 2))).mono'
    ((continuous_symG2M2Density hr' ht').log
      fun x ↦ (symG2M2Density_pos hr' ht' x).ne').aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_log_symG2M2Density_le (s' := s') hr' ht' x)

private lemma gaussianPDFReal_le_const (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal m v x ≤ (√(2 * π * v))⁻¹ := by
  let _ := hv; rw [gaussianPDFReal_def]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

private lemma gaussianPDFReal_ge_exp_neg_sq (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    (√(2 * π * v))⁻¹ * Real.exp (-((x ^ 2 + m ^ 2) / v)) ≤ gaussianPDFReal m v x := by
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [gaussianPDFReal_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  rw [show -((x ^ 2 + m ^ 2) / (v : ℝ)) = -(2 * x ^ 2 + 2 * m ^ 2) / (2 * (v : ℝ)) by field_simp]
  exact div_le_div_of_nonneg_right (neg_le_neg (by nlinarith [sq_nonneg (x + m)])) (by positivity)

/-- Strict positivity of `(lookalikeT s r t) ^ 2` in the platykurtic regime `symKurtosis < 0`. -/
lemma lookalikeT_sq_pos_of_lt {s r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hlt : symKurtosis s r t < 0) : 0 < (lookalikeT s r t) ^ 2 := by
  have hv : 0 < symVar s r t := symVar_pos hr (Or.inl ht.ne')
  have hgt : -2 < symKurtosis s r t := symKurtosis_gt_neg_two hr (Or.inl ht.ne')
  have hsqrt : √(-symKurtosis s r t / 2) < 1 :=
    (Real.sqrt_lt_sqrt (by linarith) (by linarith)).trans_eq Real.sqrt_one
  have hs_sq : (lookalikeS s r t) ^ 2 = symVar s r t * √(-symKurtosis s r t / 2) := by
    rw [lookalikeS_def, Real.sq_sqrt (mul_nonneg hv.le (Real.sqrt_nonneg _))]
  have hsub : 0 < symVar s r t - (lookalikeS s r t) ^ 2 := by rw [hs_sq]; nlinarith
  rw [lookalikeT_def, Real.sq_sqrt hsub.le]; exact hsub

private lemma lookalikeVarMinus_pos_of_gt {s r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hgt : 0 < symKurtosis s r t) : 0 < lookalikeVarMinus s r t := by
  have hv : 0 < symVar s r t := symVar_pos hr (Or.inl ht.ne')
  have hlt : symKurtosis s r t < 3 := symKurtosis_lt_three hr (Or.inl ht.ne')
  have hsqrt : √(symKurtosis s r t / 3) < 1 :=
    (Real.sqrt_lt_sqrt (by positivity) (by linarith)).trans_eq Real.sqrt_one
  rw [lookalikeVarMinus_def]; exact mul_pos hv (sub_pos.mpr hsqrt)

/-- Strict positivity of `lookalikeT s r t` in the platykurtic regime `symKurtosis < 0`. -/
lemma lookalikeT_pos_of_lt {s r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hlt : symKurtosis s r t < 0) : 0 < lookalikeT s r t := by
  have hsq := lookalikeT_sq_pos_of_lt hr ht hlt
  rw [lookalikeT_def] at hsq ⊢
  exact Real.sqrt_pos.mpr (by contrapose! hsq; rw [Real.sqrt_eq_zero_of_nonpos hsq]; norm_num)

private lemma sandwich_log_gauss_mix (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    ∃ C₁ C₂ D : ℝ, 0 ≤ D ∧ ∀ x,
      C₂ - D * x ^ 2 ≤
        Real.log ((1 / 2 : ℝ) * gaussianPDFReal m₁ v₁ x + (1 / 2 : ℝ) * gaussianPDFReal m₂ v₂ x) ∧
      Real.log ((1 / 2 : ℝ) * gaussianPDFReal m₁ v₁ x + (1 / 2 : ℝ) * gaussianPDFReal m₂ v₂ x) ≤
        C₁ := by
  have hv1p : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  let C₁ : ℝ := max (√(2 * π * v₁))⁻¹ (√(2 * π * v₂))⁻¹
  let c₂ : ℝ := (√(2 * π * v₁))⁻¹ * Real.exp (-(m₁ ^ 2 / v₁))
  let D : ℝ := (v₁ : ℝ)⁻¹
  refine ⟨Real.log C₁, Real.log (c₂ / 2), D, by positivity, fun x ↦ ?_⟩
  have hlo : (c₂ / 2) * Real.exp (-D * x ^ 2) ≤
      (1 / 2 : ℝ) * gaussianPDFReal m₁ v₁ x + (1 / 2 : ℝ) * gaussianPDFReal m₂ v₂ x := by
    have hge : c₂ * Real.exp (-D * x ^ 2) ≤ gaussianPDFReal m₁ v₁ x := by
      calc c₂ * Real.exp (-D * x ^ 2)
          = (√(2 * π * v₁))⁻¹ * Real.exp (-((x ^ 2 + m₁ ^ 2) / v₁)) := by
              dsimp only [c₂, D]; rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring
        _ ≤ gaussianPDFReal m₁ v₁ x := gaussianPDFReal_ge_exp_neg_sq m₁ hv₁ x
    linarith [gaussianPDFReal_nonneg m₂ v₂ x]
  have hup :
      (1 / 2 : ℝ) * gaussianPDFReal m₁ v₁ x + (1 / 2 : ℝ) * gaussianPDFReal m₂ v₂ x ≤ C₁ := by
    dsimp only [C₁]
    linarith [
      (gaussianPDFReal_le_const m₁ hv₁ x).trans (le_max_left (√(2 * π * v₁))⁻¹ (√(2 * π * v₂))⁻¹),
      (gaussianPDFReal_le_const m₂ hv₂ x).trans (le_max_right (√(2 * π * v₁))⁻¹ (√(2 * π * v₂))⁻¹)]
  have hpos_mix :
      0 < (1 / 2 : ℝ) * gaussianPDFReal m₁ v₁ x + (1 / 2 : ℝ) * gaussianPDFReal m₂ v₂ x := by
    linarith [gaussianPDFReal_pos m₁ v₁ x hv₁, gaussianPDFReal_nonneg m₂ v₂ x]
  constructor
  · have h1 := Real.log_le_log (by positivity) hlo
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1; linarith
  · exact Real.log_le_log hpos_mix hup

/-- Integrability of `Real.log (lookalikeDensity s r t x)` under `symG2M2Measure s r t`. -/
lemma integrable_log_lookalikeDensity {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    Integrable (fun x ↦ Real.log (lookalikeDensity s r t x)) (symG2M2Measure s r t) := by
  let _ := isProbabilityMeasure_symG2M2Measure (s := s) (r := r) (t := t) hr
  have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) (symG2M2Measure s r t) := by
    rw [symG2M2Measure_def]; exact integrable_pow_g2m2Measure hr hr 2
  have hsandwich : ∃ C₁ C₂ D : ℝ, 0 ≤ D ∧
      ∀ x, C₂ - D * x ^ 2 ≤ Real.log (lookalikeDensity s r t x) ∧
        Real.log (lookalikeDensity s r t x) ≤ C₁ := by
    by_cases hlt : symKurtosis s r t < 0
    · have htG : (⟨(lookalikeT s r t) ^ 2, sq_nonneg _⟩ : ℝ≥0) ≠ 0 := by
        rw [ne_eq, Subtype.ext_iff]; exact (lookalikeT_sq_pos_of_lt hr ht hlt).ne'
      obtain ⟨C₁, C₂, D, hD, hb⟩ :=
        sandwich_log_gauss_mix (lookalikeS s r t) (-lookalikeS s r t) htG htG
      exact ⟨C₁, C₂, D, hD, fun x ↦ by rw [lookalikeDensity_def, ite_eq_left hlt]; exact hb x⟩
    · by_cases heq : symKurtosis s r t = 0
      · have hv : Real.toNNReal (symVar s r t) ≠ 0 := by
          rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact symVar_pos hr (Or.inl ht.ne')
        have hvpos : (0 : ℝ) < Real.toNNReal (symVar s r t) :=
          NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
        let C₁ := (√(2 * π * (Real.toNNReal (symVar s r t) : ℝ)))⁻¹
        refine ⟨Real.log C₁, Real.log C₁, (Real.toNNReal (symVar s r t) : ℝ)⁻¹,
          by positivity, fun x ↦ ?_⟩
        rw [lookalikeDensity_def, ite_eq_right hlt, ite_eq_left heq]
        constructor
        · have hge : C₁ * Real.exp (-(Real.toNNReal (symVar s r t) : ℝ)⁻¹ * x ^ 2) ≤
              gaussianPDFReal 0 (Real.toNNReal (symVar s r t)) x := by
            have hg := gaussianPDFReal_ge_exp_neg_sq 0 hv x
            simpa [C₁, zero_pow two_ne_zero, add_zero, neg_div, inv_mul_eq_div] using hg
          have h1 := Real.log_le_log (by positivity) hge
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1; linarith
        · exact Real.log_le_log (gaussianPDFReal_pos 0 _ x hv) (gaussianPDFReal_le_const 0 hv x)
      · have hgt : 0 < symKurtosis s r t := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        have hvp : Real.toNNReal (lookalikeVarPlus s r t) ≠ 0 := by
          rw [ne_eq, Real.toNNReal_eq_zero, not_le, lookalikeVarPlus_def]
          exact mul_pos (symVar_pos hr (Or.inl ht.ne')) (by positivity)
        have hvm : Real.toNNReal (lookalikeVarMinus s r t) ≠ 0 := by
          rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact lookalikeVarMinus_pos_of_gt hr ht hgt
        obtain ⟨C₁, C₂, D, hD, hb⟩ := sandwich_log_gauss_mix 0 0 hvp hvm
        exact ⟨C₁, C₂, D, hD, fun x ↦ by
          rw [lookalikeDensity_def, ite_eq_right hlt, ite_eq_right heq]; exact hb x⟩
  obtain ⟨C₁, C₂, D, hD, hb⟩ := hsandwich
  refine ((integrable_const (|C₁| + |C₂|)).add (hx2.const_mul D)).mono'
    ((continuous_lookalikeDensity hr ht).log
      fun x ↦ (lookalikeDensity_pos hr ht x).ne').aestronglyMeasurable ?_
  filter_upwards with x
  obtain ⟨hlo, hhi⟩ := hb x
  have hDx : 0 ≤ D * x ^ 2 := mul_nonneg hD (sq_nonneg x)
  rw [Real.norm_eq_abs, abs_le]; dsimp only [Pi.add_apply]
  constructor <;> linarith [abs_nonneg C₁, neg_abs_le C₂, le_abs_self C₁, abs_nonneg C₂]

/-- For `r > 0` and `t > 0`, `KL(symG2M2Measure s r t ‖ lookalikeMeasure s r t)` is finite. -/
theorem klDiv_symG2M2_lookalike_ne_top {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    klDiv (symG2M2Measure s r t) (lookalikeMeasure s r t) ≠ ∞ := by
  let _ := isProbabilityMeasure_symG2M2Measure (s := s) (r := r) (t := t) hr
  let _ := isProbabilityMeasure_lookalikeMeasure (s := s) (r := r) (t := t) hr
  exact (klDiv_withDensity_ne_top_and_toReal (symG2M2Measure_eq_withDensity hr ht)
    (lookalikeMeasure_eq_withDensity hr ht) (continuous_symG2M2Density hr ht).measurable
    (continuous_lookalikeDensity hr ht).measurable (symG2M2Density_pos hr ht)
    (lookalikeDensity_pos hr ht) (integrable_log_symG2M2Density hr ht hr ht)
    (integrable_log_lookalikeDensity hr ht)).1

/-- Scale invariance of `KL(f_θ ‖ G_θ)` under `(d, c)` normalization (`thm:lecam`): for `t > 0`,
`KL(symG2M2Measure s r t ‖ lookalikeMeasure s r t)` equals
`KL(symG2M2Measure (s / t) r 1 ‖ lookalikeMeasure (s / t) r 1)`. -/
theorem klDiv_symG2M2_lookalike_scale {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    klDiv (symG2M2Measure s r t) (lookalikeMeasure s r t) =
      klDiv (symG2M2Measure (s / t) r 1) (lookalikeMeasure (s / t) r 1) := by
  let _ := isProbabilityMeasure_symG2M2Measure (s := s / t) (r := r) (t := 1) hr
  let _ := isProbabilityMeasure_lookalikeMeasure (s := s / t) (r := r) (t := 1) hr
  let e : ℝ ≃ᵐ ℝ :=
    { toFun := fun y ↦ t * y, invFun := fun y ↦ t⁻¹ * y
      left_inv := fun y ↦ by simp [ht.ne'], right_inv := fun y ↦ by simp [ht.ne']
      measurable_toFun := measurable_const_mul t, measurable_invFun := measurable_const_mul t⁻¹ }
  rw [symG2M2Measure_scale (s := s) (r := r) ht, lookalikeMeasure_scale (s := s) (r := r) ht]
  exact klDiv_map_equiv e (symG2M2Measure (s / t) r 1) (lookalikeMeasure (s / t) r 1)

/-- For `r > 0` and `t > 0`, the certified sample size `nHard s r t` is strictly positive. -/
theorem nHard_pos {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) : 0 < nHard s r t := by
  rw [nHard_def]
  have hpos : 0 < (klDiv (symG2M2Measure s r t) (lookalikeMeasure s r t)).toReal :=
    ENNReal.toReal_pos (klDiv_symG2M2_lookalike_pos hr ht).ne'
      (klDiv_symG2M2_lookalike_ne_top hr ht)
  positivity

/-- Scale invariance of `nHard` (`thm:lecam`): for `t > 0`, `nHard s r t = nHard (s / t) r 1`. -/
theorem nHard_scale {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) : nHard s r t = nHard (s / t) r 1 := by
  rw [nHard_def, nHard_def, klDiv_symG2M2_lookalike_scale hr ht]

/-- General Pinsker testing lower bound for `n`-fold i.i.d. product probability measures `μⁿ` and
`νⁿ` with finite relative entropy `klDiv μ ν ≠ ∞`. -/
lemma pinsker_pi_lower_bound {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (n : ℕ) (hkl : klDiv μ ν ≠ ∞) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    1 - (1 / 2 : ℝ) * √(2 * (n : ℝ) * (klDiv μ ν).toReal) ≤
      (Measure.pi fun _ : Fin n ↦ μ).real A + (Measure.pi fun _ : Fin n ↦ ν).real Aᶜ := by
  let P := Measure.pi fun _ : Fin n ↦ μ
  let Q := Measure.pi fun _ : Fin n ↦ ν
  have hpinsk := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := P) (ν := Q)
  rw [klDiv_pi_const μ ν n] at hpinsk
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hkl)) hpinsk
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat, ENNReal.toReal_natCast] at htoReal
  have hPQ_tv : (1 / 2 : ℝ) * tvDist P Q ≤ (1 / 2 : ℝ) * √(2 * (n : ℝ) * (klDiv μ ν).toReal) :=
    mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (by simpa [tvDist, mul_assoc] using htoReal)) (by norm_num)
  have hcompl : Q.real Aᶜ = 1 - Q.real A := by rw [measureReal_compl hA, probReal_univ]
  have h1 : 1 - (1 / 2 : ℝ) * tvDist P Q ≤ P.real A + Q.real Aᶜ := by
    rw [hcompl]; linarith [(abs_le.mp (abs_measureReal_sub_le_half_tvDist P Q hA)).1]
  linarith

/-- **Le Cam / Pinsker testing lower bound (`thm:lecam`, measurable-set form):** For `r > 0`,
`t > 0`, any sample size `n`, and any measurable rejection region `A : Set (Fin n → ℝ)`,
`1 - (1 / 2) √(n / nHard s r t) ≤ Pⁿ(A) + Qⁿ(Aᶜ)`. -/
theorem lecam_pinsker_lower_bound_set {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) (n : ℕ)
    {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    1 - (1 / 2 : ℝ) * √((n : ℝ) / nHard s r t) ≤
      (Measure.pi fun _ : Fin n ↦ symG2M2Measure s r t).real A +
        (Measure.pi fun _ : Fin n ↦ lookalikeMeasure s r t).real Aᶜ := by
  let _ := isProbabilityMeasure_symG2M2Measure (s := s) (r := r) (t := t) hr
  let _ := isProbabilityMeasure_lookalikeMeasure (s := s) (r := r) (t := t) hr
  have h := pinsker_pi_lower_bound n (klDiv_symG2M2_lookalike_ne_top (s := s) hr ht) hA
  rwa [show 2 * (n : ℝ) * (klDiv (symG2M2Measure s r t) (lookalikeMeasure s r t)).toReal =
    (n : ℝ) / nHard s r t by rw [nHard_def, one_div, div_inv_eq_mul]; ring] at h

/-- **Le Cam / Pinsker testing lower bound (`thm:lecam`, Boolean-test form):** For `r > 0`, `t > 0`,
any sample size `n`, and any measurable test `φ : (Fin n → ℝ) → Bool`,
`1 - (1 / 2) √(n / nHard s r t) ≤ Pⁿ(φ = true) + Qⁿ(φ = false)`. -/
theorem lecam_pinsker_lower_bound {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) (n : ℕ)
    {φ : (Fin n → ℝ) → Bool} (hφ : Measurable φ) :
    1 - (1 / 2 : ℝ) * √((n : ℝ) / nHard s r t) ≤
      (Measure.pi fun _ : Fin n ↦ symG2M2Measure s r t).real {x | φ x = true} +
        (Measure.pi fun _ : Fin n ↦ lookalikeMeasure s r t).real {x | φ x = false} := by
  rw [show {x : Fin n → ℝ | φ x = true} = φ ⁻¹' {true} from rfl,
    show {x : Fin n → ℝ | φ x = false} = (φ ⁻¹' {true})ᶜ from by ext x; cases φ x <;> simp]
  exact lecam_pinsker_lower_bound_set (s := s) hr ht n (hφ (measurableSet_singleton true))

/-- **Le Cam / Pinsker testing lower bound (`thm:lecam`, sub-horizon corollary):** When
`n ≤ nHard s r t`, every measurable Boolean test has error sum at least `1 / 2`. -/
theorem lecam_pinsker_lower_bound_of_le_nHard {s r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {n : ℕ} (hn : (n : ℝ) ≤ nHard s r t) {φ : (Fin n → ℝ) → Bool} (hφ : Measurable φ) :
    (1 / 2 : ℝ) ≤
      (Measure.pi fun _ : Fin n ↦ symG2M2Measure s r t).real {x | φ x = true} +
        (Measure.pi fun _ : Fin n ↦ lookalikeMeasure s r t).real {x | φ x = false} := by
  have hsqrt : √((n : ℝ) / nHard s r t) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one (nHard_pos hr ht)).mpr hn)
  linarith [lecam_pinsker_lower_bound (s := s) hr ht n hφ]

end Papers.arxiv_2611_21863

end
