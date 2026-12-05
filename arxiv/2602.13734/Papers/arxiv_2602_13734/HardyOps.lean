module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "The $L^2$-Norm of the Cauchy
   transform on circular annuli", arXiv:2602.13734, https://arxiv.org/abs/2602.13734, DOI:
   https://doi.org/10.1112/mtk.70114. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13734.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Weighted Radial Hardy Operators $T_m$ and $S_m$

This module constructs the bounded one-dimensional weighted Hardy integral operators
$T_m : L^2((r, R), \rho\,d\rho) \to L^2((r, R), \rho\,d\rho)$ ($m \ge 1$) and
$S_m : L^2((r, R), \rho\,d\rho) \to L^2((r, R), \rho\,d\rho)$ ($m \le 0$) arising from the
angular Fourier mode decomposition of the Cauchy transform on the circular annulus $A(r, R)$.

## Main declarations

* `Papers.«arxiv-2602.13734».hardyFunPos`, `Papers.«arxiv-2602.13734».hardyOpPos`:
  pointwise and bounded $L^2$ realizations of
  $(T_m g)(\rho) = -2\rho^{m-1}\int_\rho^R g(t) t^{1-m}\,dt$.
* `Papers.«arxiv-2602.13734».hardyFunNonpos`, `Papers.«arxiv-2602.13734».hardyOpNonpos`:
  pointwise and bounded $L^2$ realizations of
  $(S_m g)(\rho) = 2\rho^{m-1}\int_r^\rho g(t) t^{1-m}\,dt$.

## Source correspondence

* `main.tex` (`arXiv:2602.13734`):
  - Section 2 (`\label{lem:mode-action}`, equations defining $T_m$ and $S_m$).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2602_13734

/-- Pointwise weighted Hardy operator $(T_m g)(\rho) = -2\rho^{m-1}\int_\rho^R g(t) t^{1-m}\,dt$
for $m \ge 1$. -/
def hardyFunPos (R : ℝ) (m : ℕ) (g : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  (-2 : ℂ) * ((ρ : ℂ) ^ (m - 1)) * ∫ t in Ioo ρ R, g t * ((t : ℂ) ^ (1 - (m : ℤ)))

/-- Unfolding formula for `hardyFunPos`. -/
lemma hardyFunPos_def (R : ℝ) (m : ℕ) (g : ℝ → ℂ) (ρ : ℝ) :
    hardyFunPos R m g ρ =
      (-2 : ℂ) * ((ρ : ℂ) ^ (m - 1)) *
        ∫ t in Ioo ρ R, g t * ((t : ℂ) ^ (1 - (m : ℤ))) := by rfl

/-- Expression of `hardyFunPos` as an interval integral when `ρ ≤ R`. -/
theorem hardyFunPos_eq_intervalIntegral {R : ℝ} (m : ℕ) (g : ℝ → ℂ) {ρ : ℝ} (hρR : ρ ≤ R) :
    hardyFunPos R m g ρ =
      (-2 : ℂ) * ((ρ : ℂ) ^ (m - 1)) * ∫ t in ρ..R, g t * ((t : ℂ) ^ (1 - (m : ℤ))) := by
  rw [hardyFunPos_def, intervalIntegral.integral_of_le hρR,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

/-- Pointwise weighted Hardy operator $(S_m g)(\rho) = 2\rho^{m-1}\int_r^\rho g(t) t^{1-m}\,dt$
for $m \le 0$. -/
def hardyFunNonpos (r : ℝ) (m : ℤ) (g : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  (2 : ℂ) * ((ρ : ℂ) ^ (m - 1)) * ∫ t in Ioo r ρ, g t * ((t : ℂ) ^ (1 - m))

/-- Unfolding formula for `hardyFunNonpos`. -/
lemma hardyFunNonpos_def (r : ℝ) (m : ℤ) (g : ℝ → ℂ) (ρ : ℝ) :
    hardyFunNonpos r m g ρ =
      (2 : ℂ) * ((ρ : ℂ) ^ (m - 1)) * ∫ t in Ioo r ρ, g t * ((t : ℂ) ^ (1 - m)) := by rfl

/-- Expression of `hardyFunNonpos` as an interval integral when `r ≤ ρ`. -/
theorem hardyFunNonpos_eq_intervalIntegral {r : ℝ} (m : ℤ) (g : ℝ → ℂ) {ρ : ℝ} (hrρ : r ≤ ρ) :
    hardyFunNonpos r m g ρ =
      (2 : ℂ) * ((ρ : ℂ) ^ (m - 1)) * ∫ t in r..ρ, g t * ((t : ℂ) ^ (1 - m)) := by
  rw [hardyFunNonpos_def, intervalIntegral.integral_of_le hrρ,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private lemma zpow_le_max_endpoints {r R : ℝ} (hr : 0 < r) (k : ℤ) {t : ℝ} (ht : t ∈ Ioo r R) :
    t ^ k ≤ max (r ^ k) (R ^ k) := by
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk
    simp only [zpow_natCast]
    exact (pow_le_pow_left₀ (hr.trans ht.1).le ht.2.le k).trans (le_max_right _ _)
  · have hk' : 0 < -k := neg_pos.2 hk
    lift -k to ℕ using hk'.le with n hn
    have hkn : k = -(n : ℤ) := by omega
    rw [hkn, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    exact (inv_anti₀ (pow_pos hr n) (pow_le_pow_left₀ hr.le ht.1.le n)).trans (le_max_left _ _)

/-- Integrability of `g t * t ^ k` on `(r, R)` whenever `g ∈ L²((r, R), ρ dρ)` and `0 < r`. -/
theorem integrableOn_mul_zpow_of_memLp {r R : ℝ} (hr : 0 < r) (k : ℤ)
    {g : ℝ → ℂ} (hg : MemLp g 2 (radialMeasure r R)) :
    IntegrableOn (fun t : ℝ ↦ g t * ((t : ℂ) ^ k)) (Ioo r R) := by
  have hg' : MemLp g 2 (volume.restrict (Ioo r R)) := (memLp_two_radialMeasure_iff hr).1 hg
  have : IsFiniteMeasure (volume.restrict (Ioo r R)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have h1 : IntegrableOn g (Ioo r R) := hg'.integrable one_le_two
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ k) (volume.restrict (Ioo r R)) :=
    (Complex.continuous_ofReal.measurable.pow_const k).aestronglyMeasurable
  have hC : ∀ t ∈ Ioo r R, ‖(t : ℂ) ^ k‖ ≤ max (r ^ k) (R ^ k) := fun t ht ↦ by
    rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg (hr.trans ht.1).le]
    exact zpow_le_max_endpoints hr k ht
  exact (h1.bdd_mul hmeas ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hC))).congr
    (ae_of_all _ fun t ↦ mul_comm _ _)

private lemma integral_norm_le_of_radialL2 {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (h : RadialL2 r R) :
    ∫ t in Ioo r R, ‖h t‖ ≤ Real.sqrt (R - r) / Real.sqrt r * ‖h‖ := by
  have : IsFiniteMeasure (volume.restrict (Ioo r R)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hh2 : MemLp (fun t ↦ ‖h t‖) 2 (volume.restrict (Ioo r R)) :=
    ((memLp_two_radialMeasure_iff hr).1 (Lp.memLp h)).norm
  have hh2' : MemLp (fun t ↦ ‖h t‖) (ENNReal.ofReal 2) (volume.restrict (Ioo r R)) := by
    simpa using hh2
  have hcs : ∫ t in Ioo r R, 1 * ‖h t‖ ≤
      (∫ t in Ioo r R, (1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (∫ t in Ioo r R, ‖h t‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
    integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all _ fun _ ↦ zero_le_one) (ae_of_all _ fun _ ↦ norm_nonneg _)
      (memLp_const (1 : ℝ)) hh2'
  have hone : (∫ t in Ioo r R, (1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = Real.sqrt (R - r) := by
    rw [Real.sqrt_eq_rpow]
    congr 1
    simp [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.2 hR.le)]
  have hrad : r * ∫ t in Ioo r R, ‖h t‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    rw [norm_sq_radialL2_eq hr.le, ← integral_const_mul]
    refine setIntegral_mono_on (hh2.integrable_sq.const_mul r) ?_ measurableSet_Ioo
      fun t ht ↦ by rw [mul_comm]; exact mul_le_mul_of_nonneg_left ht.1.le (sq_nonneg _)
    refine (hh2.integrable_sq.bdd_mul (c := R) continuous_id.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht ↦ ?_))).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)
    rw [id, Real.norm_of_nonneg (hr.trans ht.1).le]
    exact ht.2.le
  have hsq_le : (∫ t in Ioo r R, ‖h t‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ‖h‖ / Real.sqrt r := by
    simp_rw [Real.rpow_two]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    refine ⟨div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    rw [div_pow, Real.sq_sqrt hr.le, le_div_iff₀ hr, mul_comm]
    exact hrad
  calc ∫ t in Ioo r R, ‖h t‖ = ∫ t in Ioo r R, 1 * ‖h t‖ := by simp
    _ ≤ Real.sqrt (R - r) * (‖h‖ / Real.sqrt r) := by
        rw [← hone]
        exact hcs.trans (mul_le_mul_of_nonneg_left hsq_le (Real.rpow_nonneg
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity) _))
    _ = Real.sqrt (R - r) / Real.sqrt r * ‖h‖ := by ring

private lemma memLp_hardyFunPos {r R : ℝ} (hr : 0 < r) (hR : r < R) (m : ℕ)
    (g : RadialL2 r R) :
    MemLp (hardyFunPos R m g) 2 (radialMeasure r R) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ h : RadialL2 r R,
        eLpNorm (hardyFunPos R m h) 2 (radialMeasure r R) ≤
          ENNReal.ofReal C * eLpNorm h 2 (radialMeasure r R) := by
  have : IsFiniteMeasure (radialMeasure r R) := isFiniteMeasure_radialMeasure r R
  have : IsFiniteMeasure (volume.restrict (Ioo r R)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  set B : ℝ := max (r ^ (1 - (m : ℤ))) (R ^ (1 - (m : ℤ)))
  set K : ℝ := 2 * R ^ (m - 1) * B * Real.sqrt (R - r) / Real.sqrt r
  have hB : 0 ≤ B := le_trans (zpow_nonneg hr.le _) (le_max_left _ _)
  have hR0 : 0 ≤ R := hr.le.trans hR.le
  have hK_nonneg : 0 ≤ K := by positivity
  have hpt : ∀ h : RadialL2 r R, ∀ ρ ∈ Ioo r R, ‖hardyFunPos R m h ρ‖ ≤ K * ‖h‖ := by
    intro h ρ hρ
    rw [hardyFunPos_def, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (hr.trans hρ.1).le]
    have hpow : ρ ^ (m - 1) ≤ R ^ (m - 1) :=
      pow_le_pow_left₀ (hr.trans hρ.1).le hρ.2.le _
    have hint : ‖∫ t in Ioo ρ R, h t * ((t : ℂ) ^ (1 - (m : ℤ)))‖ ≤ B * ∫ t in Ioo r R, ‖h t‖ := by
      calc ‖∫ t in Ioo ρ R, h t * ((t : ℂ) ^ (1 - (m : ℤ)))‖
          ≤ ∫ t in Ioo ρ R, ‖h t * ((t : ℂ) ^ (1 - (m : ℤ)))‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioo r R, ‖h t * ((t : ℂ) ^ (1 - (m : ℤ)))‖ :=
            setIntegral_mono_set
              (integrableOn_mul_zpow_of_memLp hr (1 - (m : ℤ)) (Lp.memLp h)).norm
              (ae_of_all _ fun _ ↦ norm_nonneg _)
              (Ioo_subset_Ioo_left hρ.1.le).eventuallySubset
        _ ≤ ∫ t in Ioo r R, B * ‖h t‖ := by
            have hh1 : IntegrableOn (fun t ↦ ‖h t‖) (Ioo r R) :=
              (((memLp_two_radialMeasure_iff hr).1 (Lp.memLp h)).integrable one_le_two).norm
            refine setIntegral_mono_on
              (integrableOn_mul_zpow_of_memLp hr (1 - (m : ℤ)) (Lp.memLp h)).norm
              (hh1.const_mul B) measurableSet_Ioo fun t ht ↦ ?_
            rw [norm_mul, mul_comm, norm_zpow, Complex.norm_real,
              Real.norm_of_nonneg (hr.trans ht.1).le]
            exact mul_le_mul_of_nonneg_right (zpow_le_max_endpoints hr (1 - (m : ℤ)) ht)
              (norm_nonneg _)
        _ = B * ∫ t in Ioo r R, ‖h t‖ := integral_const_mul _ _
    have hint2 : ‖∫ t in Ioo ρ R, h t * ((t : ℂ) ^ (1 - (m : ℤ)))‖ ≤
        B * (Real.sqrt (R - r) / Real.sqrt r * ‖h‖) :=
      hint.trans (mul_le_mul_of_nonneg_left (integral_norm_le_of_radialL2 hr hR h) hB)
    calc 2 * ρ ^ (m - 1) * ‖∫ t in Ioo ρ R, h t * ((t : ℂ) ^ (1 - (m : ℤ)))‖
        ≤ 2 * R ^ (m - 1) * (B * (Real.sqrt (R - r) / Real.sqrt r * ‖h‖)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow zero_le_two) hint2 (norm_nonneg _)
            (by positivity)
      _ = K * ‖h‖ := by simp only [K]; ring
  have hcont : ∀ h : RadialL2 r R, ContinuousOn (hardyFunPos R m h) (Icc r R) := by
    intro h
    have hint : IntervalIntegrable (fun t : ℝ ↦ h t * ((t : ℂ) ^ (1 - (m : ℤ)))) volume r R := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le]
      exact integrableOn_mul_zpow_of_memLp hr (1 - (m : ℤ)) (Lp.memLp h)
    have hcont_int : ContinuousOn (fun ρ : ℝ ↦ ∫ t in ρ..R, h t * ((t : ℂ) ^ (1 - (m : ℤ))))
        (Icc r R) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval' hint right_mem_uIcc
      rw [uIcc_of_le hR.le] at h1
      have h2 : ContinuousOn (fun ρ : ℝ ↦ -(∫ t in R..ρ, h t * ((t : ℂ) ^ (1 - (m : ℤ)))))
          (Icc r R) := h1.neg
      refine h2.congr fun ρ _ ↦ ?_
      exact intervalIntegral.integral_symm R ρ
    have hcont_pow : ContinuousOn (fun ρ : ℝ ↦ (-2 : ℂ) * ((ρ : ℂ) ^ (m - 1))) (Icc r R) :=
      (continuous_const.mul (Complex.continuous_ofReal.pow _)).continuousOn
    refine (hcont_pow.mul hcont_int).congr fun ρ hρ ↦ ?_
    exact hardyFunPos_eq_intervalIntegral m h hρ.2
  have hmeas : ∀ h : RadialL2 r R, AEStronglyMeasurable (hardyFunPos R m h) (radialMeasure r R) :=
    fun h ↦ by
      obtain ⟨g', hg', hfg⟩ := ((hcont h).mono Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo
      exact ⟨g', hg', (ae_radialMeasure_iff hr.le).2 hfg⟩
  have hmem : ∀ h : RadialL2 r R, MemLp (hardyFunPos R m h) 2 (radialMeasure r R) := fun h ↦
    MemLp.of_bound (hmeas h) (K * ‖h‖) ((ae_radialMeasure_iff hr.le).2
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ (hpt h))))
  refine ⟨hmem g, (radialMeasure r R Set.univ).toReal ^ (2 : ℝ)⁻¹ * K, by positivity, fun h ↦ ?_⟩
  have hbd : ∀ᵐ ρ ∂radialMeasure r R, ‖hardyFunPos R m h ρ‖ ≤ K * ‖h‖ :=
    (ae_radialMeasure_iff hr.le).2 ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ (hpt h)))
  have hle := eLpNorm_le_of_ae_bound (p := 2) (hmeas h) hbd
  rw [ENNReal.toReal_ofNat] at hle
  calc eLpNorm (hardyFunPos R m h) 2 (radialMeasure r R)
      ≤ (radialMeasure r R Set.univ) ^ (2 : ℝ)⁻¹ * ENNReal.ofReal (K * ‖h‖) := hle
    _ = ENNReal.ofReal ((radialMeasure r R Set.univ).toReal ^ (2 : ℝ)⁻¹ * K) *
          eLpNorm h 2 (radialMeasure r R) := by
        rw [ENNReal.ofReal_mul (p := (radialMeasure r R Set.univ).toReal ^ (2 : ℝ)⁻¹)
            (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
          ENNReal.ofReal_toReal (measure_ne_top (radialMeasure r R) Set.univ),
          ENNReal.ofReal_mul hK_nonneg, mul_assoc, Lp.norm_def,
          ENNReal.ofReal_toReal (Lp.memLp h).eLpNorm_lt_top.ne]

/-- The bounded weighted Hardy operator
$T_m : L^2((r, R), \rho\,d\rho) \to L^2((r, R), \rho\,d\rho)$ for $m \ge 1$. -/
def hardyOpPos (r R : ℝ) (hr : 0 < r) (hR : r < R) (m : ℕ) :
    RadialL2 r R →L[ℂ] RadialL2 r R :=
  let hC := (memLp_hardyFunPos hr hR m (0 : RadialL2 r R)).2
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_hardyFunPos hr hR m g).1.toLp _
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(memLp_hardyFunPos hr hR m (f + g)).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_hardyFunPos hr hR m f).1.toLp _)
            ((memLp_hardyFunPos hr hR m g).1.toLp _),
          (memLp_hardyFunPos hr hR m f).1.coeFn_toLp,
          (memLp_hardyFunPos hr hR m g).1.coeFn_toLp,
          (ae_radialMeasure_iff hr.le).2 (ae_restrict_mem measurableSet_Ioo)] with
            ρ hfg hadd hf hg hρ
        rw [hfg, hadd, Pi.add_apply, hf, hg, hardyFunPos_def, hardyFunPos_def, hardyFunPos_def,
          ← mul_add]
        congr 1
        have hsub : Ioo ρ R ⊆ Ioo r R := Ioo_subset_Ioo_left hρ.1.le
        have hadd_ae : ∀ᵐ t ∂volume.restrict (Ioo ρ R),
            (f + g : RadialL2 r R) t * (t : ℂ) ^ (1 - (m : ℤ)) =
              f t * (t : ℂ) ^ (1 - (m : ℤ)) + g t * (t : ℂ) ^ (1 - (m : ℤ)) := by
          have hae := ae_restrict_of_ae_restrict_of_subset hsub
            ((ae_radialMeasure_iff hr.le).1 (Lp.coeFn_add f g))
          filter_upwards [hae] with t ht
          rw [ht, Pi.add_apply, add_mul]
        rw [integral_congr_ae hadd_ae]
        exact integral_add
          ((integrableOn_mul_zpow_of_memLp hr _ (Lp.memLp f)).mono_set hsub)
          ((integrableOn_mul_zpow_of_memLp hr _ (Lp.memLp g)).mono_set hsub)
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(memLp_hardyFunPos hr hR m (c • f)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_hardyFunPos hr hR m f).1.toLp _),
          (memLp_hardyFunPos hr hR m f).1.coeFn_toLp,
          (ae_radialMeasure_iff hr.le).2 (ae_restrict_mem measurableSet_Ioo)] with
            ρ hcf hsmul hf hρ
        rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf, smul_eq_mul,
          hardyFunPos_def, hardyFunPos_def]
        have hsub : Ioo ρ R ⊆ Ioo r R := Ioo_subset_Ioo_left hρ.1.le
        have hsmul_ae : ∀ᵐ t ∂volume.restrict (Ioo ρ R),
            (c • f : RadialL2 r R) t * (t : ℂ) ^ (1 - (m : ℤ)) =
              c * (f t * (t : ℂ) ^ (1 - (m : ℤ))) := by
          have hae := ae_restrict_of_ae_restrict_of_subset hsub
            ((ae_radialMeasure_iff hr.le).1 (Lp.coeFn_smul c f))
          filter_upwards [hae] with t ht
          rw [ht, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [integral_congr_ae hsmul_ae, integral_const_mul]
        ring }
    hC.choose
    (fun f ↦ by
      change ‖(memLp_hardyFunPos hr hR m f).1.toLp _‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def]
      have hle := hC.choose_spec.2 f
      calc (eLpNorm (hardyFunPos R m f) 2 (radialMeasure r R)).toReal
          ≤ (ENNReal.ofReal hC.choose * eLpNorm f 2 (radialMeasure r R)).toReal :=
            ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_lt_top.ne) hle
        _ = hC.choose * (eLpNorm f 2 (radialMeasure r R)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.choose_spec.1])

/-- Almost everywhere evaluation of `hardyOpPos`. -/
theorem hardyOpPos_apply_ae {r R : ℝ} (hr : 0 < r) (hR : r < R) (m : ℕ) (g : RadialL2 r R) :
    (hardyOpPos r R hr hR m g : ℝ → ℂ) =ᵐ[radialMeasure r R] hardyFunPos R m g :=
  (memLp_hardyFunPos hr hR m g).1.coeFn_toLp

private lemma memLp_hardyFunNonpos {r R : ℝ} (hr : 0 < r) (hR : r < R) (m : ℤ)
    (g : RadialL2 r R) :
    MemLp (hardyFunNonpos r m g) 2 (radialMeasure r R) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ h : RadialL2 r R,
        eLpNorm (hardyFunNonpos r m h) 2 (radialMeasure r R) ≤
          ENNReal.ofReal C * eLpNorm h 2 (radialMeasure r R) := by
  have : IsFiniteMeasure (radialMeasure r R) := isFiniteMeasure_radialMeasure r R
  have : IsFiniteMeasure (volume.restrict (Ioo r R)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  set A : ℝ := max (r ^ (m - 1)) (R ^ (m - 1))
  set B : ℝ := max (r ^ (1 - m)) (R ^ (1 - m))
  set K : ℝ := 2 * A * B * Real.sqrt (R - r) / Real.sqrt r
  have hA : 0 ≤ A := le_trans (zpow_nonneg hr.le _) (le_max_left _ _)
  have hB : 0 ≤ B := le_trans (zpow_nonneg hr.le _) (le_max_left _ _)
  have hK_nonneg : 0 ≤ K := by positivity
  have hpt : ∀ h : RadialL2 r R, ∀ ρ ∈ Ioo r R, ‖hardyFunNonpos r m h ρ‖ ≤ K * ‖h‖ := by
    intro h ρ hρ
    rw [hardyFunNonpos_def, norm_mul, norm_mul, Complex.norm_ofNat, norm_zpow,
      Complex.norm_real, Real.norm_of_nonneg (hr.trans hρ.1).le]
    have h1 : ρ ^ (m - 1) ≤ A := zpow_le_max_endpoints hr (m - 1) hρ
    have hint : ‖∫ t in Ioo r ρ, h t * ((t : ℂ) ^ (1 - m))‖ ≤ B * ∫ t in Ioo r R, ‖h t‖ := by
      calc ‖∫ t in Ioo r ρ, h t * ((t : ℂ) ^ (1 - m))‖
          ≤ ∫ t in Ioo r ρ, ‖h t * ((t : ℂ) ^ (1 - m))‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioo r R, ‖h t * ((t : ℂ) ^ (1 - m))‖ :=
            setIntegral_mono_set
              (integrableOn_mul_zpow_of_memLp hr (1 - m) (Lp.memLp h)).norm
              (ae_of_all _ fun _ ↦ norm_nonneg _)
              (Ioo_subset_Ioo_right hρ.2.le).eventuallySubset
        _ ≤ ∫ t in Ioo r R, B * ‖h t‖ := by
            have hh1 : IntegrableOn (fun t ↦ ‖h t‖) (Ioo r R) :=
              (((memLp_two_radialMeasure_iff hr).1 (Lp.memLp h)).integrable one_le_two).norm
            refine setIntegral_mono_on
              (integrableOn_mul_zpow_of_memLp hr (1 - m) (Lp.memLp h)).norm
              (hh1.const_mul B) measurableSet_Ioo fun t ht ↦ ?_
            rw [norm_mul, mul_comm, norm_zpow, Complex.norm_real,
              Real.norm_of_nonneg (hr.trans ht.1).le]
            exact mul_le_mul_of_nonneg_right (zpow_le_max_endpoints hr (1 - m) ht) (norm_nonneg _)
        _ = B * ∫ t in Ioo r R, ‖h t‖ := integral_const_mul _ _
    have hint2 : ‖∫ t in Ioo r ρ, h t * ((t : ℂ) ^ (1 - m))‖ ≤
        B * (Real.sqrt (R - r) / Real.sqrt r * ‖h‖) :=
      hint.trans (mul_le_mul_of_nonneg_left (integral_norm_le_of_radialL2 hr hR h) hB)
    calc 2 * ρ ^ (m - 1) * ‖∫ t in Ioo r ρ, h t * ((t : ℂ) ^ (1 - m))‖
        ≤ 2 * A * (B * (Real.sqrt (R - r) / Real.sqrt r * ‖h‖)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) hint2 (norm_nonneg _)
            (by positivity)
      _ = K * ‖h‖ := by simp only [K]; ring
  have hcont : ∀ h : RadialL2 r R, ContinuousOn (hardyFunNonpos r m h) (Icc r R) := by
    intro h
    have hint : IntervalIntegrable (fun t : ℝ ↦ h t * ((t : ℂ) ^ (1 - m))) volume r R := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le]
      exact integrableOn_mul_zpow_of_memLp hr (1 - m) (Lp.memLp h)
    have hcont_int : ContinuousOn (fun ρ : ℝ ↦ ∫ t in r..ρ, h t * ((t : ℂ) ^ (1 - m)))
        (Icc r R) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
      rwa [uIcc_of_le hR.le] at h1
    have hcont_pow : ContinuousOn (fun ρ : ℝ ↦ (2 : ℂ) * ((ρ : ℂ) ^ (m - 1))) (Icc r R) :=
      continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.zpow₀ _
        fun ρ hρ ↦ Or.inl (Complex.ofReal_ne_zero.2 (hr.trans_le hρ.1).ne'))
    refine (hcont_pow.mul hcont_int).congr fun ρ hρ ↦ ?_
    exact hardyFunNonpos_eq_intervalIntegral m h hρ.1
  have hmeas : ∀ h : RadialL2 r R,
      AEStronglyMeasurable (hardyFunNonpos r m h) (radialMeasure r R) := fun h ↦ by
    obtain ⟨g', hg', hfg⟩ := ((hcont h).mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo
    exact ⟨g', hg', (ae_radialMeasure_iff hr.le).2 hfg⟩
  have hmem : ∀ h : RadialL2 r R, MemLp (hardyFunNonpos r m h) 2 (radialMeasure r R) := fun h ↦
    MemLp.of_bound (hmeas h) (K * ‖h‖) ((ae_radialMeasure_iff hr.le).2
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ (hpt h))))
  refine ⟨hmem g, (radialMeasure r R Set.univ).toReal ^ (2 : ℝ)⁻¹ * K, by positivity, fun h ↦ ?_⟩
  have hbd : ∀ᵐ ρ ∂radialMeasure r R, ‖hardyFunNonpos r m h ρ‖ ≤ K * ‖h‖ :=
    (ae_radialMeasure_iff hr.le).2 ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ (hpt h)))
  have hle := eLpNorm_le_of_ae_bound (p := 2) (hmeas h) hbd
  rw [ENNReal.toReal_ofNat] at hle
  calc eLpNorm (hardyFunNonpos r m h) 2 (radialMeasure r R)
      ≤ (radialMeasure r R Set.univ) ^ (2 : ℝ)⁻¹ * ENNReal.ofReal (K * ‖h‖) := hle
    _ = ENNReal.ofReal ((radialMeasure r R Set.univ).toReal ^ (2 : ℝ)⁻¹ * K) *
          eLpNorm h 2 (radialMeasure r R) := by
        rw [ENNReal.ofReal_mul (p := (radialMeasure r R Set.univ).toReal ^ (2 : ℝ)⁻¹)
            (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
          ENNReal.ofReal_toReal (measure_ne_top (radialMeasure r R) Set.univ),
          ENNReal.ofReal_mul hK_nonneg, mul_assoc, Lp.norm_def,
          ENNReal.ofReal_toReal (Lp.memLp h).eLpNorm_lt_top.ne]

/-- The bounded weighted Hardy operator
$S_m : L^2((r, R), \rho\,d\rho) \to L^2((r, R), \rho\,d\rho)$ for $m \le 0$. -/
def hardyOpNonpos (r R : ℝ) (hr : 0 < r) (hR : r < R) (m : ℤ) :
    RadialL2 r R →L[ℂ] RadialL2 r R :=
  let hC := (memLp_hardyFunNonpos hr hR m (0 : RadialL2 r R)).2
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_hardyFunNonpos hr hR m g).1.toLp _
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(memLp_hardyFunNonpos hr hR m (f + g)).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_hardyFunNonpos hr hR m f).1.toLp _)
            ((memLp_hardyFunNonpos hr hR m g).1.toLp _),
          (memLp_hardyFunNonpos hr hR m f).1.coeFn_toLp,
          (memLp_hardyFunNonpos hr hR m g).1.coeFn_toLp,
          (ae_radialMeasure_iff hr.le).2 (ae_restrict_mem measurableSet_Ioo)] with
            ρ hfg hadd hf hg hρ
        rw [hfg, hadd, Pi.add_apply, hf, hg, hardyFunNonpos_def, hardyFunNonpos_def,
          hardyFunNonpos_def, ← mul_add]
        congr 1
        have hsub : Ioo r ρ ⊆ Ioo r R := Ioo_subset_Ioo_right hρ.2.le
        have hadd_ae : ∀ᵐ t ∂volume.restrict (Ioo r ρ),
            (f + g : RadialL2 r R) t * (t : ℂ) ^ (1 - m) =
              f t * (t : ℂ) ^ (1 - m) + g t * (t : ℂ) ^ (1 - m) := by
          have hae := ae_restrict_of_ae_restrict_of_subset hsub
            ((ae_radialMeasure_iff hr.le).1 (Lp.coeFn_add f g))
          filter_upwards [hae] with t ht
          rw [ht, Pi.add_apply, add_mul]
        rw [integral_congr_ae hadd_ae]
        exact integral_add
          ((integrableOn_mul_zpow_of_memLp hr _ (Lp.memLp f)).mono_set hsub)
          ((integrableOn_mul_zpow_of_memLp hr _ (Lp.memLp g)).mono_set hsub)
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(memLp_hardyFunNonpos hr hR m (c • f)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_hardyFunNonpos hr hR m f).1.toLp _),
          (memLp_hardyFunNonpos hr hR m f).1.coeFn_toLp,
          (ae_radialMeasure_iff hr.le).2 (ae_restrict_mem measurableSet_Ioo)] with
            ρ hcf hsmul hf hρ
        rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf, smul_eq_mul,
          hardyFunNonpos_def, hardyFunNonpos_def]
        have hsub : Ioo r ρ ⊆ Ioo r R := Ioo_subset_Ioo_right hρ.2.le
        have hsmul_ae : ∀ᵐ t ∂volume.restrict (Ioo r ρ),
            (c • f : RadialL2 r R) t * (t : ℂ) ^ (1 - m) =
              c * (f t * (t : ℂ) ^ (1 - m)) := by
          have hae := ae_restrict_of_ae_restrict_of_subset hsub
            ((ae_radialMeasure_iff hr.le).1 (Lp.coeFn_smul c f))
          filter_upwards [hae] with t ht
          rw [ht, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [integral_congr_ae hsmul_ae, integral_const_mul]
        ring }
    hC.choose
    (fun f ↦ by
      change ‖(memLp_hardyFunNonpos hr hR m f).1.toLp _‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def]
      have hle := hC.choose_spec.2 f
      calc (eLpNorm (hardyFunNonpos r m f) 2 (radialMeasure r R)).toReal
          ≤ (ENNReal.ofReal hC.choose * eLpNorm f 2 (radialMeasure r R)).toReal :=
            ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_lt_top.ne) hle
        _ = hC.choose * (eLpNorm f 2 (radialMeasure r R)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.choose_spec.1])

/-- Almost everywhere evaluation of `hardyOpNonpos`. -/
theorem hardyOpNonpos_apply_ae {r R : ℝ} (hr : 0 < r) (hR : r < R) (m : ℤ) (g : RadialL2 r R) :
    (hardyOpNonpos r R hr hR m g : ℝ → ℂ) =ᵐ[radialMeasure r R] hardyFunNonpos r m g :=
  (memLp_hardyFunNonpos hr hR m g).1.coeFn_toLp

end Papers.arxiv_2602_13734
