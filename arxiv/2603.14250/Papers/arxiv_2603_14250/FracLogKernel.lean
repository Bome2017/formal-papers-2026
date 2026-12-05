module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maha Daoud, Hichem Hajaiej, "Lower and
   Upper Bounds for Sums of Eigenvalues of the Fractional-Logarithmic Laplacian",
   arXiv:2603.14250 (v2), https://arxiv.org/abs/2603.14250v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14250.CutoffEstimates

import PaperLib.Analysis.FractionalSobolev.FractionalLogLaplacian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Singular-Kernel Representation and Remainder Bound for $(-\Delta)^{s+\ln}$

This module establishes the singular-kernel representation of the symbol
`fracLogSymbol s η = ‖η‖^(2s) * log(‖η‖^2)` for `0 < s < 1` and the Fubini–Plancherel bound
connecting `∫ ξ, (fracLogSymbol s (ξ - z) - fracLogSymbol s z) * ‖bochnerFourier w_σ ξ‖^2` to the
boundary-layer kernel integral `∫ h, (1 + |log ‖h‖|) * ‖h‖^{-(n+2s)} * ∫ x, (w_σ(x+h) - w_σ x)^2`.

## Main declarations

- `Papers.arxiv_2603_14250.exists_fracLogKernel_repr`: singular-kernel representation of
  `fracLogSymbol s η`.
- `Papers.arxiv_2603_14250.abs_integral_fracLogSymbol_sub_planeWave_le`: uniform-in-`z`
  Fubini–Plancherel remainder bound.

## Source correspondence

Corresponds to `arXiv:2603.14250v2` (`..._With_Numerical_Part_V2-26aout2026.tex`), Proof Steps 1–4
of `Lemma 3.1` (`lines 981–1163`).
-/

public section
noncomputable section

open Filter FractionalLogLaplacian MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2603_14250

section RadialDominationAndDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma one_sub_cos_inner_le_half_sq (η h : E) :
    1 - Real.cos ⟪η, h⟫_ℝ ≤ ((1 / 2 : ℝ) * ‖η‖ ^ 2) * ‖h‖ ^ 2 := by
  have hsin : 1 - Real.cos ⟪η, h⟫_ℝ = 2 * Real.sin (⟪η, h⟫_ℝ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (⟪η, h⟫_ℝ / 2)
    rw [show 2 * (⟪η, h⟫_ℝ / 2) = ⟪η, h⟫_ℝ by ring] at h1
    linarith [Real.cos_sq_add_sin_sq (⟪η, h⟫_ℝ / 2)]
  have hsin_le : Real.sin (⟪η, h⟫_ℝ / 2) ^ 2 ≤ (⟪η, h⟫_ℝ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin _), ← sq_abs (⟪η, h⟫_ℝ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  have hcs : ⟪η, h⟫_ℝ ^ 2 ≤ ‖η‖ ^ 2 * ‖h‖ ^ 2 := by
    rw [← sq_abs ⟪η, h⟫_ℝ, show ‖η‖ ^ 2 * ‖h‖ ^ 2 = (‖η‖ * ‖h‖) ^ 2 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm η h) 2
  have hstep : 2 * Real.sin (⟪η, h⟫_ℝ / 2) ^ 2 ≤ (1 / 2 : ℝ) * ⟪η, h⟫_ℝ ^ 2 := by linarith
  exact (hsin.symm ▸ hstep).trans ((mul_le_mul_of_nonneg_left hcs (by norm_num)).trans_eq
    (mul_assoc _ _ _).symm)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma one_sub_cos_inner_le (η h : E) :
    1 - Real.cos ⟪η, h⟫_ℝ ≤ max ((1 / 2 : ℝ) * ‖η‖ ^ 2) 2 * min (‖h‖ ^ 2) 1 := by
  have h2 : 1 - Real.cos ⟪η, h⟫_ℝ ≤ 2 := by linarith [Real.neg_one_le_cos ⟪η, h⟫_ℝ]
  rcases le_total (‖h‖ ^ 2) 1 with hle | hge
  · rw [min_eq_left hle]
    exact (one_sub_cos_inner_le_half_sq η h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · rw [min_eq_right hge, mul_one]; exact h2.trans (le_max_right _ _)

private def radialDomWeight (d : ℕ) (s₀ s₁ r : ℝ) : ℝ :=
  min (r ^ 2) 1 * (1 + |Real.log r|) *
    (if r ≤ 1 then r ^ (-((d : ℝ) + 2 * s₁)) else r ^ (-((d : ℝ) + 2 * s₀)))

private lemma radialDomWeight_nonneg (d : ℕ) (s₀ s₁ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ radialDomWeight d s₀ s₁ r := by
  unfold radialDomWeight
  refine mul_nonneg (mul_nonneg (le_min (sq_nonneg r) zero_le_one) (by positivity)) ?_
  split_ifs <;> positivity

private lemma measurable_radialDomWeight (d : ℕ) (s₀ s₁ : ℝ) :
    Measurable (radialDomWeight d s₀ s₁) := by
  unfold radialDomWeight
  refine (((measurable_id.pow_const 2).min measurable_const).mul
    (measurable_const.add (continuous_abs.measurable.comp Real.measurable_log))).mul
    (Measurable.ite (measurableSet_le measurable_id measurable_const)
      (measurable_id.pow_const _) (measurable_id.pow_const _))

private lemma rpow_mul_neg_log_le {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    t ^ q * (-Real.log t) ≤ 1 / (q * Real.exp 1) := by
  have htq : 0 < t ^ q := Real.rpow_pos_of_pos ht q
  have hy := Real.log_le_sub_one_of_pos (show 0 < 1 / (t ^ q * Real.exp 1) by positivity)
  rw [one_div, Real.log_inv, Real.log_mul htq.ne' (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_rpow ht] at hy
  have hmul : -(Real.exp 1)⁻¹ ≤ (t ^ q * Real.log t) * q := by
    rw [show -(Real.exp 1)⁻¹ = t ^ q * -((t ^ q * Real.exp 1)⁻¹) by
        field_simp [htq.ne', (Real.exp_pos 1).ne'],
      show (t ^ q * Real.log t) * q = t ^ q * (q * Real.log t) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) htq.le
  have hdiv := (div_le_iff₀ hq).mpr hmul
  rw [show -(Real.exp 1)⁻¹ / q = -(1 / (q * Real.exp 1)) by
    field_simp [hq.ne', (Real.exp_pos 1).ne']] at hdiv
  rw [mul_neg]; linarith

private lemma integrableOn_rpow_mul_one_sub_log_Ioo01 {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun r : ℝ ↦ r ^ (p - 1) * (1 - Real.log r)) (Ioo 0 1) volume := by
  let q : ℝ := p / 2; have hq : 0 < q := half_pos hp
  have hdom1 : IntegrableOn (fun r : ℝ ↦ r ^ (p - 1)) (Ioo 0 1) volume :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := p - 1)
      (by linarith)).1).mono_set Ioo_subset_Ioc_self
  have hdom2 : IntegrableOn (fun r : ℝ ↦ (1 / (q * Real.exp 1)) * r ^ (q - 1))
      (Ioo 0 1) volume :=
    (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := q - 1)
      (by linarith)).1).mono_set Ioo_subset_Ioc_self).const_mul (1 / (q * Real.exp 1))
  refine (hdom1.add hdom2).mono' ((measurable_id.pow_const _).mul
    (measurable_const.sub Real.measurable_log)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hr0 : 0 < r := hr.1
  have hlog : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr.2.le
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) (by linarith))]
  have h3 := (mul_le_mul_of_nonneg_left (rpow_mul_neg_log_le hq hr0)
    (Real.rpow_nonneg hr0.le (q - 1))).trans_eq (mul_comm _ _)
  have hpow : r ^ (p - 1) * (1 - Real.log r) =
      r ^ (p - 1) + r ^ (q - 1) * (r ^ q * (-Real.log r)) := by
    rw [← mul_assoc, ← Real.rpow_add hr0, show q - 1 + q = p - 1 by dsimp [q]; ring]; ring
  change r ^ (p - 1) * (1 - Real.log r) ≤ r ^ (p - 1) + 1 / (q * Real.exp 1) * r ^ (q - 1)
  linarith

private lemma integrable_domWeight (hd : 1 ≤ Module.finrank ℝ E) {s₀ s₁ : ℝ}
    (hs₀ : 0 < s₀) (hs₁ : s₁ < 1) :
    Integrable (fun h : E ↦ radialDomWeight (Module.finrank ℝ E) s₀ s₁ ‖h‖) volume := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) hd
  let d : ℕ := Module.finrank ℝ E
  rw [integrable_fun_norm_addHaar volume (f := radialDomWeight d s₀ s₁)]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext r; simp only [mem_union, mem_Ioc, mem_Ioi]
    exact ⟨fun hr ↦ (le_or_gt r 1).imp (fun h ↦ ⟨hr, h⟩) id,
      fun h ↦ h.elim And.left zero_lt_one.trans⟩
  rw [hsplit]
  have hmeas_rad : Measurable (fun r : ℝ ↦ r ^ (d - 1) • radialDomWeight d s₀ s₁ r) :=
    (measurable_id.pow_const (d - 1)).smul (measurable_radialDomWeight d s₀ s₁)
  refine IntegrableOn.union ?_ ?_
  · rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine (integrableOn_rpow_mul_one_sub_log_Ioo01 (by linarith : 0 < 2 - 2 * s₁)).congr_fun
      (fun r hr ↦ ?_) measurableSet_Ioo
    have hr0 : 0 < r := hr.1; have hr1 : r < 1 := hr.2
    have hsq : r ^ 2 ≤ 1 := by nlinarith
    simp only [smul_eq_mul, radialDomWeight, min_eq_left hsq, hr1.le, ↓reduceIte,
      abs_of_neg (Real.log_neg hr0 hr1), sub_eq_add_neg]
    rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub hd, Nat.cast_one]
    have hpow : r ^ ((d : ℝ) - 1) * (r ^ 2 * r ^ (-((d : ℝ) + 2 * s₁))) =
        r ^ ((2 - 2 * s₁) - 1) := by
      rw [← Real.rpow_natCast r 2, Nat.cast_ofNat, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
      congr 1; ring
    rw [show r ^ ((d : ℝ) - 1) * (r ^ 2 * (1 + -Real.log r) * r ^ (-((d : ℝ) + 2 * s₁))) =
        (r ^ ((d : ℝ) - 1) * (r ^ 2 * r ^ (-((d : ℝ) + 2 * s₁)))) * (1 + -Real.log r) by ring,
      hpow]
    congr 2
  · have hdom : IntegrableOn (fun r : ℝ ↦ (1 + 1 / s₀) * r ^ (-1 - s₀)) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (1 + 1 / s₀)
    refine hdom.mono' hmeas_rad.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
    have hr0 : 0 < r := zero_lt_one.trans hr; have hsq : 1 ≤ r ^ 2 := by nlinarith
    rw [Real.norm_of_nonneg (smul_nonneg (pow_nonneg hr0.le _)
      (radialDomWeight_nonneg d s₀ s₁ hr0.le))]
    simp only [smul_eq_mul, radialDomWeight, min_eq_right hsq, not_le.mpr hr, ↓reduceIte,
      abs_of_pos (Real.log_pos hr), one_mul]
    have hlog_le : Real.log r ≤ (1 / s₀) * r ^ s₀ := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr0 s₀)
      rw [Real.log_rpow hr0, one_div_mul_eq_div, le_div_iff₀' hs₀] at *; linarith
    have h1_le : 1 ≤ r ^ s₀ := Real.one_le_rpow hr.le hs₀.le
    have hlog_bound : 1 + Real.log r ≤ (1 + 1 / s₀) * r ^ s₀ := by
      linarith [show (1 + 1 / s₀) * r ^ s₀ = r ^ s₀ + 1 / s₀ * r ^ s₀ by ring]
    have hpow : r ^ (d - 1) * (r ^ s₀ * r ^ (-((d : ℝ) + 2 * s₀))) = r ^ (-1 - s₀) := by
      rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub hd, Nat.cast_one,
        ← Real.rpow_add hr0, ← Real.rpow_add hr0]
      congr 1; ring
    calc r ^ (d - 1) * ((1 + Real.log r) * r ^ (-((d : ℝ) + 2 * s₀)))
        ≤ r ^ (d - 1) * (((1 + 1 / s₀) * r ^ s₀) * r ^ (-((d : ℝ) + 2 * s₀))) := by gcongr
      _ = (1 + 1 / s₀) * (r ^ (d - 1) * (r ^ s₀ * r ^ (-((d : ℝ) + 2 * s₀)))) := by ring
      _ = (1 + 1 / s₀) * r ^ (-1 - s₀) := by rw [hpow]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma kernelWeight_le_radialDomWeight {d : ℕ} {s₀ s₁ t : ℝ}
    (ht0 : s₀ ≤ t) (ht1 : t ≤ s₁) (h : E) :
    min (‖h‖ ^ 2) 1 * (1 + |Real.log ‖h‖|) * ‖h‖ ^ (-((d : ℝ) + 2 * t)) ≤
      radialDomWeight d s₀ s₁ ‖h‖ := by
  by_cases h0 : h = 0
  · simp [h0, radialDomWeight]
  have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.mpr h0
  unfold radialDomWeight; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split_ifs with hle
  · exact Real.rpow_le_rpow_of_exponent_ge hnorm_pos hle (by linarith)
  · push Not at hle; exact Real.rpow_le_rpow_of_exponent_le hle.le (by linarith)

private lemma integrable_kernelWeight (hd : 1 ≤ Module.finrank ℝ E) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    Integrable (fun h : E ↦
      min (‖h‖ ^ 2) 1 * (1 + |Real.log ‖h‖|) *
        ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s))) volume := by
  have hmeas : Measurable (fun h : E ↦
      min (‖h‖ ^ 2) 1 * (1 + |Real.log ‖h‖|) *
        ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s))) :=
    (((measurable_norm.pow_const 2).min measurable_const).mul
      (measurable_const.add (continuous_abs.measurable.comp
        (Real.measurable_log.comp measurable_norm)))).mul (measurable_norm.pow_const _)
  refine (integrable_domWeight (E := E) hd (by linarith : 0 < s / 2)
    (by linarith : (s + 1) / 2 < 1)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with h; rw [Real.norm_of_nonneg (by positivity)]
  exact kernelWeight_le_radialDomWeight (by linarith) (by linarith) h

private lemma radialKernel_integrable_and_hasDerivAt (hd : 1 ≤ Module.finrank ℝ E)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (η : E) :
    Integrable (fun h : E ↦
      (1 - Real.cos ⟪η, h⟫_ℝ) * ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s))) volume ∧
    Integrable (fun h : E ↦
      (1 - Real.cos ⟪η, h⟫_ℝ) *
        (-2 * Real.log ‖h‖ * ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)))) volume ∧
    HasDerivAt
      (fun t : ℝ ↦ ∫ h : E,
        (1 - Real.cos ⟪η, h⟫_ℝ) * ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * t)))
      (∫ h : E, (1 - Real.cos ⟪η, h⟫_ℝ) *
        (-2 * Real.log ‖h‖ * ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)))) s := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) hd
  let d : ℝ := (Module.finrank ℝ E : ℝ); let s₀ : ℝ := s / 2; let s₁ : ℝ := (s + 1) / 2
  have hs₀ : 0 < s₀ := by dsimp [s₀]; linarith
  have hs₁ : s₁ < 1 := by dsimp [s₁]; linarith
  have hs₀_le : s₀ ≤ s := by dsimp [s₀]; linarith
  have hs₁_ge : s ≤ s₁ := by dsimp [s₁]; linarith
  let δ : ℝ := min (s - s₀) (s₁ - s)
  have hδ : 0 < δ := lt_min (by dsimp [s₀]; linarith) (by dsimp [s₁]; linarith)
  let M : ℝ := max ((1 / 2 : ℝ) * ‖η‖ ^ 2) 2
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let F : ℝ → E → ℝ := fun t h ↦ (1 - Real.cos ⟪η, h⟫_ℝ) * ‖h‖ ^ (-(d + 2 * t))
  let F' : ℝ → E → ℝ := fun t h ↦
    (1 - Real.cos ⟪η, h⟫_ℝ) * (-2 * Real.log ‖h‖ * ‖h‖ ^ (-(d + 2 * t)))
  let bound : E → ℝ := fun h ↦ (2 * M) * radialDomWeight (Module.finrank ℝ E) s₀ s₁ ‖h‖
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) volume := fun t ↦
    ((measurable_const.sub (Real.measurable_cos.comp
      ((continuous_const.inner continuous_id).measurable))).mul
      (measurable_norm.pow_const _)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' s) volume :=
    ((measurable_const.sub (Real.measurable_cos.comp
      ((continuous_const.inner continuous_id).measurable))).mul
      (((measurable_const.mul (Real.measurable_log.comp measurable_norm))).mul
        (measurable_norm.pow_const _))).aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (integrable_domWeight (E := E) hd hs₀ hs₁).const_mul (2 * M)
  have hF_int : Integrable (F s) volume := by
    refine hbound_int.mono' (hF_meas s) ?_
    filter_upwards with h
    rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
      (Real.rpow_nonneg (norm_nonneg h) _))]
    have hcos := one_sub_cos_inner_le η h
    have hk := kernelWeight_le_radialDomWeight (d := Module.finrank ℝ E) hs₀_le hs₁_ge h
    have h1 : (1 - Real.cos ⟪η, h⟫_ℝ) * ‖h‖ ^ (-(d + 2 * s)) ≤
        (M * min (‖h‖ ^ 2) 1) * ‖h‖ ^ (-(d + 2 * s)) :=
      mul_le_mul_of_nonneg_right hcos (Real.rpow_nonneg (norm_nonneg h) _)
    have h2 : (M * min (‖h‖ ^ 2) 1) * ‖h‖ ^ (-(d + 2 * s)) ≤
        M * (min (‖h‖ ^ 2) 1 * (1 + |Real.log ‖h‖|) * ‖h‖ ^ (-(d + 2 * s))) := by
      have hle : min (‖h‖ ^ 2) 1 ≤ min (‖h‖ ^ 2) 1 * (1 + |Real.log ‖h‖|) :=
        le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (abs_nonneg _))
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (norm_nonneg h) (-(d + 2 * s)))) hM.le
    calc F s h = (1 - Real.cos ⟪η, h⟫_ℝ) * ‖h‖ ^ (-(d + 2 * s)) := rfl
      _ ≤ (M * min (‖h‖ ^ 2) 1) * ‖h‖ ^ (-(d + 2 * s)) := h1
      _ ≤ M * (min (‖h‖ ^ 2) 1 * (1 + |Real.log ‖h‖|) * ‖h‖ ^ (-(d + 2 * s))) := h2
      _ ≤ M * radialDomWeight (Module.finrank ℝ E) s₀ s₁ ‖h‖ := mul_le_mul_of_nonneg_left hk hM.le
      _ ≤ bound h := by
          dsimp [bound]
          nlinarith [radialDomWeight_nonneg (Module.finrank ℝ E) s₀ s₁ (norm_nonneg h)]
  have hae_ne0 : ∀ᵐ h ∂volume, h ≠ (0 : E) := compl_mem_ae_iff.mpr (measure_singleton (0 : E))
  have hbound : ∀ᵐ h ∂volume, ∀ t ∈ ball s δ, ‖F' t h‖ ≤ bound h := by
    filter_upwards [hae_ne0] with h _ t ht
    rw [mem_ball, Real.dist_eq, abs_lt] at ht
    have ht0 : s₀ ≤ t := by have := min_le_left (s - s₀) (s₁ - s); linarith
    have ht1 : t ≤ s₁ := by have := min_le_right (s - s₀) (s₁ - s); linarith
    have hcos_nn : 0 ≤ 1 - Real.cos ⟪η, h⟫_ℝ := sub_nonneg.mpr (Real.cos_le_one _)
    have hrpow_nn : 0 ≤ ‖h‖ ^ (-(d + 2 * t)) := Real.rpow_nonneg (norm_nonneg h) _
    have hnorm_eq : ‖F' t h‖ =
        (1 - Real.cos ⟪η, h⟫_ℝ) * (2 * |Real.log ‖h‖| * ‖h‖ ^ (-(d + 2 * t))) := by
      change |(1 - Real.cos ⟪η, h⟫_ℝ) * (-2 * Real.log ‖h‖ * ‖h‖ ^ (-(d + 2 * t)))| = _
      rw [abs_mul, abs_of_nonneg hcos_nn, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hrpow_nn]
    rw [hnorm_eq]
    have hcos := one_sub_cos_inner_le η h
    have hk := kernelWeight_le_radialDomWeight (d := Module.finrank ℝ E) ht0 ht1 h
    have hlog_le : |Real.log ‖h‖| ≤ 1 + |Real.log ‖h‖| := by linarith
    calc (1 - Real.cos ⟪η, h⟫_ℝ) * (2 * |Real.log ‖h‖| * ‖h‖ ^ (-(d + 2 * t)))
        ≤ (M * min (‖h‖ ^ 2) 1) * (2 * (1 + |Real.log ‖h‖|) * ‖h‖ ^ (-(d + 2 * t))) := by gcongr
      _ = (2 * M) * (min (‖h‖ ^ 2) 1 * (1 + |Real.log ‖h‖|) * ‖h‖ ^ (-(d + 2 * t))) := by ring
      _ ≤ (2 * M) * radialDomWeight (Module.finrank ℝ E) s₀ s₁ ‖h‖ :=
          mul_le_mul_of_nonneg_left hk (by positivity)
  have hdiff : ∀ᵐ h ∂volume, ∀ t ∈ ball s δ, HasDerivAt (F · h) (F' t h) t := by
    filter_upwards [hae_ne0] with h hh t _
    have hadd : HasDerivAt (fun x : ℝ ↦ d + 2 * x) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_add d
    simpa [F, F', mul_assoc, mul_left_comm, mul_comm] using
      (hadd.neg.const_rpow (norm_pos_iff.mpr hh)).const_mul (1 - Real.cos ⟪η, h⟫_ℝ)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s hδ)
    (Eventually.of_forall hF_meas) hF_int hF'_meas hbound hbound_int hdiff
  exact ⟨hF_int, hres.1, hres.2⟩

end RadialDominationAndDerivative

section ScalingOrthogonalAndRepr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def radialKernelVal (t : ℝ) (η : E) : ℝ :=
  ∫ h : E, (1 - Real.cos ⟪η, h⟫_ℝ) * ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * t))

private def radialKernelDeriv (t : ℝ) (η : E) : ℝ :=
  ∫ h : E, (1 - Real.cos ⟪η, h⟫_ℝ) *
    (-2 * Real.log ‖h‖ * ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * t)))

private lemma radialKernelVal_unit_eq (e₀ u : E) (he₀ : ‖e₀‖ = 1) (hu : ‖u‖ = 1) (t : ℝ) :
    radialKernelVal t u = radialKernelVal t e₀ := by
  let T : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ (e₀ - u))ᗮ
  have hTe₀ : T e₀ = u := Submodule.reflection_sub (he₀.trans hu.symm)
  let g : E → ℝ := fun h ↦
    (1 - Real.cos ⟪u, h⟫_ℝ) * ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * t))
  have hcomp := (LinearIsometryEquiv.measurePreserving T).integral_comp
    T.toHomeomorph.measurableEmbedding g
  change ∫ y : E, g y = _
  rw [← hcomp]
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  simp only [g, ← hTe₀, T.inner_map_map, T.norm_map]

private lemma radialKernelVal_eq_mul_rpow (e₀ : E) (he₀ : ‖e₀‖ = 1)
    {η : E} (hη : η ≠ 0) (t : ℝ) :
    radialKernelVal t η = radialKernelVal t e₀ * ‖η‖ ^ (2 * t) := by
  let d : ℕ := Module.finrank ℝ E
  let r : ℝ := ‖η‖; have hr : 0 < r := norm_pos_iff.mpr hη; let u : E := r⁻¹ • η
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hr.ne', r]
  have hη_eq : η = r • u := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  let g : E → ℝ := fun y ↦ (1 - Real.cos ⟪u, y⟫_ℝ) * ‖y‖ ^ (-((d : ℝ) + 2 * t))
  have hfn : (fun h : E ↦ (1 - Real.cos ⟪η, h⟫_ℝ) * ‖h‖ ^ (-((d : ℝ) + 2 * t))) =
      fun h : E ↦ r ^ ((d : ℝ) + 2 * t) * g (r • h) := by
    ext h; dsimp only [g]
    have hinner : ⟪η, h⟫_ℝ = ⟪u, r • h⟫_ℝ := by
      rw [hη_eq, real_inner_smul_left, real_inner_smul_right]
    rw [hinner]; by_cases hh : h = 0
    · simp [hh]
    have hnorm_eq : ‖h‖ = r⁻¹ * ‖r • h‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    have hrpow : ‖h‖ ^ (-((d : ℝ) + 2 * t)) =
        r ^ ((d : ℝ) + 2 * t) * ‖r • h‖ ^ (-((d : ℝ) + 2 * t)) := by
      conv_lhs => rw [hnorm_eq]
      rw [Real.mul_rpow (inv_nonneg.mpr hr.le) (norm_nonneg _), Real.inv_rpow hr.le,
        ← Real.rpow_neg hr.le, neg_neg]
    rw [hrpow]; ring
  change ∫ h : E, (1 - Real.cos ⟪η, h⟫_ℝ) * ‖h‖ ^ (-((d : ℝ) + 2 * t)) = _
  rw [hfn, integral_const_mul, Measure.integral_comp_smul_of_nonneg volume g r (hR := hr.le),
    smul_eq_mul, ← mul_assoc]
  have hcoeff : r ^ ((d : ℝ) + 2 * t) * (r ^ d)⁻¹ = r ^ (2 * t) := by
    rw [← Real.rpow_natCast r d, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]; congr 1; ring
  rw [hcoeff]; change r ^ (2 * t) * radialKernelVal t u = _
  rw [radialKernelVal_unit_eq e₀ u he₀ hu t, mul_comm]

private lemma radialKernelVal_unit_pos (hd : 1 ≤ Module.finrank ℝ E) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {e₀ : E} (he₀ : ‖e₀‖ = 1) :
    0 < radialKernelVal s e₀ := by
  let f : E → ℝ := fun h ↦
    (1 - Real.cos ⟪e₀, h⟫_ℝ) * ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s))
  have hf_int : Integrable f volume := (radialKernel_integrable_and_hasDerivAt hd hs0 hs1 e₀).1
  have hf_nn : 0 ≤ f := fun h ↦
    mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (Real.rpow_nonneg (norm_nonneg h) _)
  rw [radialKernelVal, integral_pos_iff_support_of_nonneg hf_nn hf_int]
  let h₀ : E := Real.pi • e₀
  have hh₀_norm : ‖h₀‖ = Real.pi := by
    simp [h₀, norm_smul, Real.norm_of_nonneg Real.pi_pos.le, he₀]
  have hf_h₀ : 0 < f h₀ := by
    have hinner : ⟪e₀, h₀⟫_ℝ = Real.pi := by
      dsimp [h₀]; rw [inner_smul_right, real_inner_self_eq_norm_sq, he₀]; ring
    have hpow_pos : 0 < ‖h₀‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) :=
      Real.rpow_pos_of_pos (by rw [hh₀_norm]; exact Real.pi_pos) _
    dsimp only [f]; rw [hinner,
      Real.cos_pi]; linarith [mul_pos (by norm_num : (0 : ℝ) < 2) hpow_pos]
  have hf_cont : ContinuousAt f h₀ :=
    ((continuous_const.sub (Real.continuous_cos.comp
      (continuous_const.inner continuous_id))).continuousAt).mul
      ((Real.continuousAt_rpow_const ‖h₀‖ _
        (Or.inl (by rw [hh₀_norm]; exact Real.pi_pos.ne'))).comp continuous_norm.continuousAt)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hf_cont.preimage_mem_nhds (Ioi_mem_nhds hf_h₀))
  exact (measure_ball_pos volume h₀ hδ).trans_le (measure_mono fun h hh ↦ ne_of_gt (hsub hh))

end ScalingOrthogonalAndRepr

/-- Singular-kernel representation of `fracLogSymbol s η` for `0 < s < 1` on a finite-dimensional
real inner product space `E` of dimension `n ≥ 1`. -/
theorem exists_fracLogKernel_repr
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hd : 1 ≤ Module.finrank ℝ E) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ a b : ℝ,
      Integrable (fun h : E ↦
        min (‖h‖ ^ 2) 1 * (1 + |Real.log ‖h‖|) *
          ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s))) volume ∧
      ∀ η : E,
        Integrable (fun h : E ↦
          (1 - Real.cos ⟪η, h⟫_ℝ) *
            ((a + b * Real.log ‖h‖) *
              ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)))) volume ∧
        fracLogSymbol s η =
          ∫ h : E, (1 - Real.cos ⟪η, h⟫_ℝ) *
            ((a + b * Real.log ‖h‖) *
              ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s))) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) hd
  obtain ⟨v, hv⟩ := exists_ne (0 : E); let e₀ : E := ‖v‖⁻¹ • v
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, norm_smul, norm_ne_zero_iff.mpr hv]
  have hI0_pos : 0 < radialKernelVal s e₀ := radialKernelVal_unit_pos hd hs0 hs1 he₀
  have he₀_deriv := radialKernel_integrable_and_hasDerivAt hd hs0 hs1 e₀
  let a : ℝ := -(radialKernelDeriv s e₀) / (radialKernelVal s e₀) ^ 2
  let b : ℝ := -2 / radialKernelVal s e₀
  refine ⟨a, b, integrable_kernelWeight hd hs0 hs1, fun η ↦ ?_⟩
  have hη_deriv := radialKernel_integrable_and_hasDerivAt hd hs0 hs1 η
  have hfn_eq : (fun h : E ↦ (1 - Real.cos ⟪η, h⟫_ℝ) *
      ((a + b * Real.log ‖h‖) * ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)))) =
      fun h : E ↦ a * ((1 - Real.cos ⟪η, h⟫_ℝ) * ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s))) +
        (-b / 2) * ((1 - Real.cos ⟪η, h⟫_ℝ) *
          (-2 * Real.log ‖h‖ * ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)))) := by ext h; ring
  have hint_prod : Integrable (fun h : E ↦
      (1 - Real.cos ⟪η, h⟫_ℝ) *
        ((a + b * Real.log ‖h‖) * ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)))) volume := by
    rw [hfn_eq]; exact (hη_deriv.1.const_mul a).add (hη_deriv.2.1.const_mul (-b / 2))
  refine ⟨hint_prod, ?_⟩
  rw [hfn_eq, integral_add (hη_deriv.1.const_mul a) (hη_deriv.2.1.const_mul (-b / 2)),
    integral_const_mul, integral_const_mul]
  change fracLogSymbol s η = a * radialKernelVal s η + (-b / 2) * radialKernelDeriv s η
  by_cases hη : η = 0
  · subst hη
    have hz1 : radialKernelVal s (0 : E) = 0 := by simp [radialKernelVal]
    have hz2 : radialKernelDeriv s (0 : E) = 0 := by simp [radialKernelDeriv]
    rw [fracLogSymbol_zero, hz1, hz2, mul_zero, mul_zero, add_zero]
  · have hnorm_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
    have hrpow_deriv : HasDerivAt (fun t : ℝ ↦ ‖η‖ ^ (2 * t)) (fracLogSymbol s η) s := by
      have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
      convert h2.const_rpow hnorm_pos using 1; rw [fracLogSymbol_def, Real.log_pow]; push_cast; ring
    have hrhs_deriv : HasDerivAt (fun t : ℝ ↦ radialKernelVal t e₀ * ‖η‖ ^ (2 * t))
        (radialKernelDeriv s e₀ * ‖η‖ ^ (2 * s) + radialKernelVal s e₀ * fracLogSymbol s η) s :=
      he₀_deriv.2.2.mul hrpow_deriv
    have heq_nhds : (fun t : ℝ ↦ radialKernelVal t η) =ᶠ[𝓝 s]
        fun t : ℝ ↦ radialKernelVal t e₀ * ‖η‖ ^ (2 * t) := by
      filter_upwards [Ioo_mem_nhds hs0 hs1] with t _
      exact radialKernelVal_eq_mul_rpow e₀ he₀ hη t
    have huniq : radialKernelDeriv s e₀ * ‖η‖ ^ (2 * s) +
        radialKernelVal s e₀ * fracLogSymbol s η = radialKernelDeriv s η :=
      (hrhs_deriv.congr_of_eventuallyEq heq_nhds).unique hη_deriv.2.2
    have hval := radialKernelVal_eq_mul_rpow e₀ he₀ hη s
    dsimp [a, b]; rw [hval, ← huniq]; field_simp [hI0_pos.ne']; ring

section RemainderBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma norm_exp_mul_I_sub_one_sq (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 2 * (1 - Real.cos θ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
    Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
  linarith [Real.cos_sq_add_sin_sq θ]

private lemma bochnerFourier_ofReal_neg (w : E → ℝ) (ξ : E) :
    bochnerFourier (fun x : E ↦ (w x : ℂ)) (-ξ) =
      starRingEnd ℂ (bochnerFourier (fun x : E ↦ (w x : ℂ)) ξ) := by
  rw [bochnerFourier_def, bochnerFourier_def]
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_ofReal,
    Complex.conj_I, inner_neg_right, Complex.ofReal_neg]
  congr 2; ring

private lemma bochnerFourier_sub_shift_ofReal {f : E → ℂ} (hf : Integrable f volume) (h ξ : E) :
    bochnerFourier (fun x : E ↦ f (x + h) - f x) ξ =
      (Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) - 1) * bochnerFourier f ξ := by
  have h1 : Integrable (fun x : E ↦
      Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f x) volume := by
    refine hf.norm.mono' (((by fun_prop : Continuous fun x : E ↦
      Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I)).aestronglyMeasurable.smul
      hf.aestronglyMeasurable)) ?_
    filter_upwards with x; rw [norm_smul, Complex.norm_exp]; simp
  have hker : Integrable (fun x : E ↦
      Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f (x + h)) volume := by
    refine ((h1.comp_add_right h).const_mul (Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I))).congr ?_
    filter_upwards with x; simp only [smul_eq_mul (α := ℂ), inner_add_left]; push_cast
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hshift : bochnerFourier (fun x : E ↦ f (x + h)) ξ =
      Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) * bochnerFourier f ξ := by
    rw [bochnerFourier_def, bochnerFourier_def]; simp only [Complex.real_smul, smul_eq_mul]
    rw [mul_left_comm, ← integral_const_mul]
    have h_fn : (fun x : E ↦ (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        (Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * f (x + h))) =
        fun x : E ↦ (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
          (Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) *
            (Complex.exp (-(⟪x + h, ξ⟫_ℝ : ℂ) * Complex.I) * f (x + h))) := by
      ext x; simp only [inner_add_left]; push_cast
      rw [← mul_assoc (Complex.exp _), ← Complex.exp_add]; congr 3; ring
    rw [h_fn, integral_const_mul, integral_const_mul,
      MeasureTheory.integral_add_right_eq_self (E := ℂ) (μ := volume)
        (fun y : E ↦ Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) * f y) h]
  have hsub : bochnerFourier (fun x : E ↦ f (x + h) - f x) ξ =
      bochnerFourier (fun x : E ↦ f (x + h)) ξ - bochnerFourier f ξ := by
    rw [bochnerFourier_def, bochnerFourier_def, bochnerFourier_def, ← smul_sub]; congr 1
    have h_eq : (fun x : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • (f (x + h) - f x)) =
        fun x : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f (x + h) -
          Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f x := by
      ext x; rw [smul_sub]
    rw [h_eq]; simpa [Pi.sub_apply] using integral_sub hker h1
  rw [hsub, hshift, sub_one_mul]

private lemma integral_sin_inner_mul_bochnerFourier_sq (w : E → ℝ) (h : E) :
    ∫ ξ : E, Real.sin ⟪ξ, h⟫_ℝ * ‖bochnerFourier (fun x : E ↦ (w x : ℂ)) ξ‖ ^ 2 = 0 := by
  let g : E → ℝ := fun ξ ↦
    Real.sin ⟪ξ, h⟫_ℝ * ‖bochnerFourier (fun x : E ↦ (w x : ℂ)) ξ‖ ^ 2
  have hneg_eq : (fun ξ : E ↦ g (-ξ)) = fun ξ : E ↦ -g ξ := by
    ext ξ; dsimp only [g]
    rw [inner_neg_left, Real.sin_neg, bochnerFourier_ofReal_neg, Complex.norm_conj]; ring
  have hsym := integral_neg_eq_self g volume
  rw [hneg_eq, integral_neg] at hsym; linarith

private lemma integral_one_sub_cos_mul_bochnerFourier_sq {w : E → ℝ}
    (hw_int : Integrable (fun x : E ↦ (w x : ℂ)) volume)
    (hw_mem : MemLp (fun x : E ↦ (w x : ℂ)) 2 volume) (h : E) :
    ∫ ξ : E, (1 - Real.cos ⟪ξ, h⟫_ℝ) * ‖bochnerFourier (fun x : E ↦ (w x : ℂ)) ξ‖ ^ 2 =
      (1 / 2 : ℝ) * ∫ x : E, (w (x + h) - w x) ^ 2 := by
  let wc : E → ℂ := fun x ↦ (w x : ℂ); let Δ : E → ℂ := fun x ↦ wc (x + h) - wc x
  have hΔ_int : Integrable Δ volume := (hw_int.comp_add_right h).sub hw_int
  have hΔ_mem : MemLp Δ 2 volume :=
    (hw_mem.comp_measurePreserving (measurePreserving_add_right volume h)).sub hw_mem
  have hplanch := hΔ_int.integral_norm_sq_bochnerFourier_eq hΔ_mem
  have hΔ_rhs : ∫ x : E, ‖Δ x‖ ^ 2 = ∫ x : E, (w (x + h) - w x) ^ 2 := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [Δ, wc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hΔ_lhs : ∫ ξ : E, ‖bochnerFourier Δ ξ‖ ^ 2 =
      2 * ∫ ξ : E, (1 - Real.cos ⟪ξ, h⟫_ℝ) * ‖bochnerFourier wc ξ‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_); dsimp only [Δ]
    rw [bochnerFourier_sub_shift_ofReal hw_int h ξ, norm_mul, mul_pow, real_inner_comm h ξ,
      norm_exp_mul_I_sub_one_sq]; ring
  linarith [hplanch, hΔ_rhs, hΔ_lhs]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma cos_sub_cos_sub_identity (ξ z h : E) :
    (1 - Real.cos ⟪ξ - z, h⟫_ℝ) - (1 - Real.cos ⟪z, h⟫_ℝ) =
      Real.cos ⟪z, h⟫_ℝ * (1 - Real.cos ⟪ξ, h⟫_ℝ) - Real.sin ⟪z, h⟫_ℝ * Real.sin ⟪ξ, h⟫_ℝ := by
  rw [inner_sub_left, show ⟪ξ, h⟫_ℝ - ⟪z, h⟫_ℝ = ⟪ξ, h⟫_ℝ + -⟪z, h⟫_ℝ from sub_eq_add_neg _ _,
    Real.cos_add, Real.cos_neg, Real.sin_neg]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma abs_cos_sub_cos_sub_le (ξ z h : E) :
    |(1 - Real.cos ⟪ξ - z, h⟫_ℝ) - (1 - Real.cos ⟪z, h⟫_ℝ)| ≤
      3 * (1 + ‖z‖) * (1 + ‖ξ‖ ^ 2) * min (‖h‖ ^ 2) 1 := by
  rw [cos_sub_cos_sub_identity]
  rcases le_total (‖h‖ ^ 2) 1 with hle | hge
  · rw [min_eq_left hle]
    have hcos_nn : 0 ≤ 1 - Real.cos ⟪ξ, h⟫_ℝ := sub_nonneg.mpr (Real.cos_le_one _)
    have hterm1 : |Real.cos ⟪z, h⟫_ℝ * (1 - Real.cos ⟪ξ, h⟫_ℝ)| ≤
        ((1 / 2 : ℝ) * ‖ξ‖ ^ 2) * ‖h‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg hcos_nn]
      exact (mul_le_of_le_one_left hcos_nn (Real.abs_cos_le_one _)).trans
        (one_sub_cos_inner_le_half_sq ξ h)
    have hterm2 : |Real.sin ⟪z, h⟫_ℝ * Real.sin ⟪ξ, h⟫_ℝ| ≤ (‖z‖ * ‖ξ‖) * ‖h‖ ^ 2 := by
      rw [abs_mul]
      have hs1 := Real.abs_sin_le_abs.trans (abs_real_inner_le_norm z h)
      have hs2 := Real.abs_sin_le_abs.trans (abs_real_inner_le_norm ξ h)
      exact (mul_le_mul hs1 hs2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have htri : |Real.cos ⟪z, h⟫_ℝ * (1 - Real.cos ⟪ξ, h⟫_ℝ) -
        Real.sin ⟪z, h⟫_ℝ * Real.sin ⟪ξ, h⟫_ℝ| ≤ ((1 / 2 : ℝ) * ‖ξ‖ ^ 2 + ‖z‖ * ‖ξ‖) * ‖h‖ ^ 2 :=
      (abs_sub _ _).trans (by linarith)
    have hξ_le : ‖ξ‖ ≤ 1 + ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg (‖ξ‖ - 1)]
    exact htri.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [norm_nonneg z, sq_nonneg ‖ξ‖]) (sq_nonneg _))
  · rw [min_eq_right hge, mul_one]
    have h1 : |Real.cos ⟪z, h⟫_ℝ * (1 - Real.cos ⟪ξ, h⟫_ℝ)| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
      exact (mul_le_mul (Real.abs_cos_le_one _) (by linarith [Real.neg_one_le_cos ⟪ξ, h⟫_ℝ])
        (sub_nonneg.mpr (Real.cos_le_one _)) zero_le_one).trans_eq (one_mul 2)
    have h2 : |Real.sin ⟪z, h⟫_ℝ * Real.sin ⟪ξ, h⟫_ℝ| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have htri : |Real.cos ⟪z, h⟫_ℝ * (1 - Real.cos ⟪ξ, h⟫_ℝ) -
        Real.sin ⟪z, h⟫_ℝ * Real.sin ⟪ξ, h⟫_ℝ| ≤ 3 := (abs_sub _ _).trans (by linarith)
    exact htri.trans (by nlinarith [norm_nonneg z, sq_nonneg ‖ξ‖])

end RemainderBound

/-- Uniform-in-`z` Fubini–Plancherel remainder bound comparing
`∫ ξ, fracLogSymbol s (ξ - z) * ‖bochnerFourier w_σ ξ‖^2` with
`fracLogSymbol s z * ∫ y in Ω, (w_σ y)^2`. -/
theorem abs_integral_fracLogSymbol_sub_planeWave_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hd : 1 ≤ Module.finrank ℝ E) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C > 0, ∀ {Ω : Set E}, IsOpen Ω → Bornology.IsBounded Ω →
      ∀ {σ : ℝ}, 0 < σ →
        Integrable (fun h : E ↦
          (1 + |Real.log ‖h‖|) * ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
            ∫ x : E, (domainCutoff Ω σ (x + h) - domainCutoff Ω σ x) ^ 2) volume →
        ∀ z : E,
          |(∫ ξ : E, fracLogSymbol s (ξ - z) *
              ‖bochnerFourier (fun x : E ↦ (domainCutoff Ω σ x : ℂ)) ξ‖ ^ 2) -
            fracLogSymbol s z * ∫ y in Ω, (domainCutoff Ω σ y) ^ 2| ≤
          C * ∫ h : E,
            (1 + |Real.log ‖h‖|) * ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
              ∫ x : E, (domainCutoff Ω σ (x + h) - domainCutoff Ω σ x) ^ 2 := by
  obtain ⟨a, b, hw_int, hrepr⟩ := exists_fracLogKernel_repr (E := E) hd hs0 hs1
  let K : E → ℝ := fun h ↦
    (a + b * Real.log ‖h‖) * ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s))
  let C : ℝ := (max |a| |b| + 1) / 2
  have hC_pos : 0 < C := by
    have : 0 ≤ max |a| |b| := le_max_of_le_left (abs_nonneg a); dsimp [C]; linarith
  have hK_le : ∀ h : E,
      |K h| ≤ 2 * C * ((1 + |Real.log ‖h‖|) * ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s))) := by
    intro h
    have hab : |a + b * Real.log ‖h‖| ≤ max |a| |b| * (1 + |Real.log ‖h‖|) := by
      have h1 : |a + b * Real.log ‖h‖| ≤ |a| + |b| * |Real.log ‖h‖| := by
        rw [← abs_mul]; exact abs_add_le a (b * Real.log ‖h‖)
      have h2 : |a| + |b| * |Real.log ‖h‖| ≤ max |a| |b| * (1 + |Real.log ‖h‖|) := by
        nlinarith [le_max_left |a| |b|, le_max_right |a| |b|, abs_nonneg (Real.log ‖h‖)]
      exact h1.trans h2
    have hM : max |a| |b| ≤ 2 * C := by dsimp [C]; linarith
    have hrpow_nn : 0 ≤ ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) :=
      Real.rpow_nonneg (norm_nonneg h) _
    dsimp only [K]; rw [abs_mul, abs_of_nonneg hrpow_nn]
    have : |a + b * Real.log ‖h‖| ≤ 2 * C * (1 + |Real.log ‖h‖|) :=
      hab.trans (mul_le_mul_of_nonneg_right hM (by positivity))
    calc |a + b * Real.log ‖h‖| * ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s))
        ≤ (2 * C * (1 + |Real.log ‖h‖|)) * ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) := by
          gcongr
      _ = 2 * C * ((1 + |Real.log ‖h‖|) * ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s))) := by ring
  obtain ⟨C₀, _, hsym_quad⟩ :=
    FractionalLogLaplacian.exists_const_abs_fracLogSymbol_le (E := E) hs0 hs1
  refine ⟨C, hC_pos, fun {Ω} hΩ_open hΩ_bdd {σ} hσ hint_ker z ↦ ?_⟩
  let w : E → ℝ := domainCutoff Ω σ; let wc : E → ℂ := fun x ↦ (w x : ℂ)
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hΩ_fin : volume Ω ≠ ⊤ := hΩ_bdd.measure_lt_top.ne
  have hw_lip := lipschitzWith_domainCutoff Ω hσ
  have hwc_cont : Continuous wc := Complex.continuous_ofReal.comp hw_lip.continuous
  have hw_bound : ∀ x, |w x| ≤ 1 := fun x ↦
    abs_le.mpr ⟨by linarith [domainCutoff_nonneg Ω σ x], domainCutoff_le_one Ω σ x⟩
  have hwc_le : ∀ x : E, ‖wc x‖ ≤ Ω.indicator (fun _ : E ↦ (1 : ℝ)) x := fun x ↦ by
    by_cases hx : x ∈ Ω
    · simp [indicator_of_mem hx, wc, Complex.norm_real, hw_bound x]
    · dsimp only [wc, w]; rw [indicator_of_notMem hx, domainCutoff_eq_zero_of_notMem σ hx]; simp
  have hwc_int : Integrable wc volume :=
    ((integrableOn_const (C := (1 : ℝ)) hΩ_fin).integrable_indicator hΩ_meas).mono'
      hwc_cont.aestronglyMeasurable (Eventually.of_forall hwc_le)
  have hwc_mem : MemLp wc 2 volume := by
    refine (memLp_indicator_const 2 hΩ_meas.nullMeasurableSet (1 : ℂ) (Or.inr hΩ_fin)).mono
      hwc_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ω
    · simpa [indicator_of_mem hx] using hwc_le x
    · simpa [indicator_of_notMem hx] using hwc_le x
  have hwc_hat_mem : MemLp (bochnerFourier wc) 2 volume := hwc_int.memLp_bochnerFourier_two hwc_mem
  have hhat_sq_int : Integrable (fun ξ : E ↦ ‖bochnerFourier wc ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hwc_hat_mem.aestronglyMeasurable).mp hwc_hat_mem
  have hdiff_supp : ∀ (e : E), ‖e‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) σ,
      volume {x : E | w (x + t • e) ≠ w x} ≤ ENNReal.ofReal (2 * volume.real Ω) := by
    intro e _ t _
    have hsub : {x : E | w (x + t • e) ≠ w x} ⊆ Ω ∪ ((fun x : E ↦ x + t • e) ⁻¹' Ω) := by
      intro x hx; by_contra hnot; rw [mem_union, not_or, mem_preimage] at hnot
      exact hx ((domainCutoff_eq_zero_of_notMem σ hnot.2).trans
        (domainCutoff_eq_zero_of_notMem σ hnot.1).symm)
    have hpre : volume ((fun x : E ↦ x + t • e) ⁻¹' Ω) = volume Ω :=
      (measurePreserving_add_right volume (t • e)).measure_preimage hΩ_meas.nullMeasurableSet
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans_eq ?_)
    rw [hpre, ← two_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, measureReal_def,
      ENNReal.ofReal_toReal hΩ_fin]
  have hgrad_int : Integrable (fun ξ : E ↦ ‖ξ‖ ^ 2 * ‖bochnerFourier wc ξ‖ ^ 2) volume :=
    (integral_norm_sq_mul_bochnerFourier_le_of_lipschitz hΩ_meas hΩ_fin zero_le_one hw_bound
      hw_lip (fun x hx ↦ domainCutoff_eq_zero_of_notMem σ hx) hσ (by positivity) hdiff_supp).1
  have hplanch_w : ∫ y in Ω, (w y) ^ 2 = ∫ ξ : E, ‖bochnerFourier wc ξ‖ ^ 2 := by
    rw [hwc_int.integral_norm_sq_bochnerFourier_eq hwc_mem, ← integral_indicator hΩ_meas]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); by_cases hx : x ∈ Ω
    · simp [indicator_of_mem hx, wc, Complex.norm_real, sq_abs]
    · dsimp only [wc, w]; rw [indicator_of_notMem hx, domainCutoff_eq_zero_of_notMem σ hx]; simp
  have hsym_shift_int : Integrable (fun ξ : E ↦
      fracLogSymbol s (ξ - z) * ‖bochnerFourier wc ξ‖ ^ 2) volume := by
    have hmeas : Measurable (fun ξ : E ↦ fracLogSymbol s (ξ - z)) := by
      have : (fun ξ : E ↦ fracLogSymbol s (ξ - z)) =
          fun ξ : E ↦ ‖ξ - z‖ ^ (2 * s) * Real.log (‖ξ - z‖ ^ 2) := by
        ext ξ; exact fracLogSymbol_def s (ξ - z)
      rw [this]; fun_prop
    refine ((hhat_sq_int.const_mul (C₀ * (1 + 2 * ‖z‖ ^ 2))).add
      (hgrad_int.const_mul (2 * C₀))).mono'
      (hmeas.aestronglyMeasurable.mul hhat_sq_int.aestronglyMeasurable) ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖bochnerFourier wc ξ‖)]
    have h1 := hsym_quad (ξ - z)
    have hsq : ‖ξ - z‖ ^ 2 ≤ (‖ξ‖ + ‖z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ξ z) 2
    have hnorm : ‖ξ - z‖ ^ 2 ≤ 2 * ‖ξ‖ ^ 2 + 2 * ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖ξ‖ - ‖z‖)]
    calc |fracLogSymbol s (ξ - z)| * ‖bochnerFourier wc ξ‖ ^ 2
        ≤ (C₀ * (1 + ‖ξ - z‖ ^ 2)) * ‖bochnerFourier wc ξ‖ ^ 2 := by gcongr
      _ ≤ (C₀ * (1 + (2 * ‖ξ‖ ^ 2 + 2 * ‖z‖ ^ 2))) * ‖bochnerFourier wc ξ‖ ^ 2 := by gcongr
      _ = C₀ * (1 + 2 * ‖z‖ ^ 2) * ‖bochnerFourier wc ξ‖ ^ 2 +
            (2 * C₀) * (‖ξ‖ ^ 2 * ‖bochnerFourier wc ξ‖ ^ 2) := by ring
  have hlhs_eq : (∫ ξ : E, fracLogSymbol s (ξ - z) * ‖bochnerFourier wc ξ‖ ^ 2) -
      fracLogSymbol s z * ∫ y in Ω, (w y) ^ 2 =
      ∫ ξ : E, (fracLogSymbol s (ξ - z) - fracLogSymbol s z) * ‖bochnerFourier wc ξ‖ ^ 2 := by
    rw [hplanch_w, ← integral_const_mul, ← integral_sub hsym_shift_int (hhat_sq_int.const_mul _)]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_); ring
  let Φ : E → E → ℝ := fun ξ h ↦
    ((1 - Real.cos ⟪ξ - z, h⟫_ℝ) - (1 - Real.cos ⟪z, h⟫_ℝ)) * K h * ‖bochnerFourier wc ξ‖ ^ 2
  have hΦ_meas : AEStronglyMeasurable (Function.uncurry Φ) (volume.prod volume) := by
    have hm_cos1 : Measurable (fun p : E × E ↦ 1 - Real.cos ⟪p.1 - z, p.2⟫_ℝ) :=
      measurable_const.sub (Real.measurable_cos.comp
        ((continuous_fst.sub continuous_const).inner continuous_snd).measurable)
    have hm_cos2 : Measurable (fun p : E × E ↦ 1 - Real.cos ⟪z, p.2⟫_ℝ) :=
      measurable_const.sub (Real.measurable_cos.comp
        (continuous_const.inner continuous_snd).measurable)
    have hm_K : Measurable (fun p : E × E ↦ K p.2) :=
      ((measurable_const.add (measurable_const.mul (Real.measurable_log.comp measurable_norm))).mul
        (measurable_norm.pow_const _)).comp measurable_snd
    exact ((hm_cos1.sub hm_cos2).mul hm_K).aestronglyMeasurable.mul
      hhat_sq_int.aestronglyMeasurable.comp_fst
  let g₁ : E → ℝ := fun ξ ↦ (6 * C * (1 + ‖z‖)) * ((1 + ‖ξ‖ ^ 2) * ‖bochnerFourier wc ξ‖ ^ 2)
  have hg₁_int : Integrable g₁ volume := by
    have hsum : g₁ = fun ξ : E ↦ (6 * C * (1 + ‖z‖)) *
        (‖bochnerFourier wc ξ‖ ^ 2 + ‖ξ‖ ^ 2 * ‖bochnerFourier wc ξ‖ ^ 2) := by
      ext ξ; dsimp [g₁]; ring
    rw [hsum]; exact (hhat_sq_int.add hgrad_int).const_mul _
  have hΦ_int : Integrable (Function.uncurry Φ) (volume.prod volume) := by
    refine (hg₁_int.mul_prod hw_int).mono' hΦ_meas ?_
    filter_upwards with p; rw [Real.norm_eq_abs, Function.uncurry_apply_pair]
    dsimp only [Φ, g₁]; rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖bochnerFourier wc p.1‖)]
    have hb := mul_le_mul (abs_cos_sub_cos_sub_le p.1 z p.2) (hK_le p.2)
      (abs_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans_eq (by ring)
  have houter_eq : ∫ ξ : E, (fracLogSymbol s (ξ - z) - fracLogSymbol s z) *
        ‖bochnerFourier wc ξ‖ ^ 2 = ∫ ξ : E, ∫ h : E, Φ ξ h := by
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_); dsimp only
    have h1 := hrepr (ξ - z); have h2 := hrepr z
    rw [h1.2, h2.2, ← integral_sub h1.1 h2.1, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun h ↦ ?_); dsimp only [Φ, K]; ring
  have hinner_eq : ∀ h : E, ∫ ξ : E, Φ ξ h =
      (1 / 2 : ℝ) * K h * Real.cos ⟪z, h⟫_ℝ * ∫ x : E, (w (x + h) - w x) ^ 2 := by
    intro h
    have h1_int : Integrable (fun ξ : E ↦
        (1 - Real.cos ⟪ξ, h⟫_ℝ) * ‖bochnerFourier wc ξ‖ ^ 2) volume := by
      refine (hhat_sq_int.const_mul 2).mono' (((measurable_const.sub (Real.measurable_cos.comp
        ((continuous_id.inner continuous_const).measurable))).aestronglyMeasurable).mul
        hhat_sq_int.aestronglyMeasurable) ?_
      filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _)),
        abs_of_nonneg (sq_nonneg ‖bochnerFourier wc ξ‖)]
      have hle2 : 1 - Real.cos ⟪ξ, h⟫_ℝ ≤ 2 := by linarith [Real.neg_one_le_cos ⟪ξ, h⟫_ℝ]
      gcongr
    have h2_int : Integrable (fun ξ : E ↦
        Real.sin ⟪ξ, h⟫_ℝ * ‖bochnerFourier wc ξ‖ ^ 2) volume := by
      refine hhat_sq_int.mono' (((Real.measurable_sin.comp
        ((continuous_id.inner continuous_const).measurable)).aestronglyMeasurable).mul
        hhat_sq_int.aestronglyMeasurable) ?_
      filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖bochnerFourier wc ξ‖)]
      exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (sq_nonneg _)).trans_eq (one_mul _)
    have hΦ_split : (fun ξ : E ↦ Φ ξ h) = fun ξ : E ↦
        (K h * Real.cos ⟪z, h⟫_ℝ) * ((1 - Real.cos ⟪ξ, h⟫_ℝ) * ‖bochnerFourier wc ξ‖ ^ 2) -
          (K h * Real.sin ⟪z, h⟫_ℝ) * (Real.sin ⟪ξ, h⟫_ℝ * ‖bochnerFourier wc ξ‖ ^ 2) := by
      ext ξ; dsimp only [Φ]; rw [cos_sub_cos_sub_identity]; ring
    rw [hΦ_split, integral_sub (h1_int.const_mul _) (h2_int.const_mul _), integral_const_mul,
      integral_const_mul, integral_sin_inner_mul_bochnerFourier_sq w h,
      integral_one_sub_cos_mul_bochnerFourier_sq hwc_int hwc_mem h]; ring
  rw [hlhs_eq, houter_eq, integral_integral_swap hΦ_int]
  have hnorm : |∫ h : E, ∫ ξ : E, Φ ξ h| ≤ ∫ h : E, |∫ ξ : E, Φ ξ h| := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun h : E ↦ ∫ ξ : E, Φ ξ h)
  have hint_abs : Integrable (fun h : E ↦ |∫ ξ : E, Φ ξ h|) volume := by
    simpa only [Real.norm_eq_abs, Function.uncurry_apply_pair] using
      hΦ_int.integral_prod_right.norm
  refine hnorm.trans ((integral_mono hint_abs (hint_ker.const_mul C) fun h ↦ ?_).trans_eq
    (integral_const_mul C _))
  rw [hinner_eq h, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_nonneg (integral_nonneg fun x ↦ sq_nonneg _)]
  have hcos1 := Real.abs_cos_le_one ⟪z, h⟫_ℝ; have hK := hK_le h
  have hint_nn : 0 ≤ ∫ x : E, (w (x + h) - w x) ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
  exact (show (1 / 2 : ℝ) * |K h| * |Real.cos ⟪z, h⟫_ℝ| * ∫ x : E, (w (x + h) - w x) ^ 2 ≤
    (1 / 2 : ℝ) * (2 * C * ((1 + |Real.log ‖h‖|) * ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)))) *
      1 * ∫ x : E, (w (x + h) - w x) ^ 2 by gcongr).trans_eq (by dsimp only [w]; ring)

end Papers.arxiv_2603_14250
