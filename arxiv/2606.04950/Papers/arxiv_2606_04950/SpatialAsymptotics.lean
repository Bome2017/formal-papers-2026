module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Bernardi, Alberto Lanconelli, "The
   Tricomi equation in the hyperbolic half plane under additive space-time Gaussian White Noise
   perturbation", arXiv:2606.04950, https://arxiv.org/abs/2606.04950. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_04950.AiryPropagator

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2606_04950.AiryAsymptotics
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower

/-!
# Frequency Energy Kernel and Spatial Correlation Asymptotics

This module formalizes under standard Lean axioms the frequency-space energy kernel
$K_t(\rho) = \int_0^t |C(t, s, \rho)|^2\, ds$, its integrability and positivity on $(0, \infty)$,
its exact high-frequency limit $\rho^2 K_t(\rho) \to 1$ as $\rho \to +\infty$, the small-lag
cusp asymptotic $\int_0^{+\infty} (1 - \cos(\rho h)) K_t(\rho)\, d\rho = \frac{\pi}{2}|h| + o(|h|)$
as $h \to 0$, the resulting spatial correlation expansion $r_t(h) = 1 - \alpha_t |h| + o(|h|)$, and
the global linear increment bound in $|h|$ for the stochastic Tricomi solution of
`arXiv:2606.04950`.

## Main declarations

* `Papers.arxiv_2606_04950.tricomiEnergyKernel`: the frequency energy kernel
  $K_t(\rho) = \int_0^t C(t, s, \rho)^2\, ds$, together with its boundary values, nonnegativity,
  continuity on $[0, \infty)$, integrability on $(0, \infty)$, and strict positivity of
  $\int_0^{+\infty} K_t(\rho)\, d\rho$ for $t > 0$.
* `Papers.arxiv_2606_04950.tendsto_sq_mul_tricomiEnergyKernel_atTop`,
  `Papers.arxiv_2606_04950.isLittleO_tricomiEnergyKernel_sub_inv_sq_atTop`,
  `Papers.arxiv_2606_04950.isLittleO_tricomiEnergyKernel_sub_one_div_sq_atTop`: high-frequency
  asymptotics $\rho^2 K_t(\rho) \to 1$ and $K_t(\rho) = \rho^{-2} + o(\rho^{-2})$ as
  $\rho \to +\infty$ for $t > 0$.
* `Papers.arxiv_2606_04950.integral_Ioi_one_sub_cos_div_sq`,
  `Papers.arxiv_2606_04950.isLittleO_integral_one_sub_cos_mul_tricomiEnergyKernel`: exact
  evaluation $\int_0^{+\infty} \frac{1 - \cos(\rho h)}{\rho^2}\, d\rho = \frac{\pi}{2}|h|$ and
  small-lag frequency-increment asymptotic as $h \to 0$.
* `Papers.arxiv_2606_04950.tricomiSpatialSlope`,
  `Papers.arxiv_2606_04950.tricomiSpatialCorr`,
  `Papers.arxiv_2606_04950.isLittleO_tricomiSpatialCorr_sub`,
  `Papers.arxiv_2606_04950.exists_integral_one_sub_cos_mul_tricomiEnergyKernel_le`: spatial
  correlation slope $\alpha_t > 0$, correlation ratio expansion $1 - \alpha_t |h| + o(|h|)$, and
  global linear bound in $|h|$ on $\mathbb{R}$.

## Source correspondence

* `Additive_Tricomi.tex`:
  - Section 1 (`\label{corollary}`, `\eqref{norma}`, `\eqref{cov}`, lines 291--320) and Section 2
    (`\eqref{z}`, lines 393--416): `tricomiEnergyKernel`, `integrableOn_tricomiEnergyKernel`,
    `integral_Ioi_tricomiEnergyKernel_pos`, `tricomiSpatialSlope`, `tricomiSpatialCorr`.
  - Section 3 (`\label{proof corollary}`, Lemma 3.1 `\label{as}`, Remark 3.2 `\label{cross}`, and
    `\eqref{r}`, lines 476--918): `tendsto_sq_mul_tricomiEnergyKernel_atTop`,
    `isLittleO_tricomiEnergyKernel_sub_inv_sq_atTop`,
    `isLittleO_tricomiEnergyKernel_sub_one_div_sq_atTop`, `integral_Ioi_one_sub_cos_div_sq`,
    `isLittleO_integral_one_sub_cos_mul_tricomiEnergyKernel`, `isLittleO_tricomiSpatialCorr_sub`,
    `exists_integral_one_sub_cos_mul_tricomiEnergyKernel_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology Asymptotics FourierTransform ContDiff Interval

namespace Papers.arxiv_2606_04950

/-! ### 1. Frequency energy kernel `K_t(ρ)` -/

/-- Frequency-space energy kernel $K_t(\rho) = \int_0^t C(t, s, \rho)^2\, ds$ associated with the
Tricomi Fourier propagator. -/
def tricomiEnergyKernel (t ρ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2

/-- Definitional unfolding of `tricomiEnergyKernel`. -/
@[grind =]
theorem tricomiEnergyKernel_def (t ρ : ℝ) :
    tricomiEnergyKernel t ρ = ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2 := by
  rfl

/-- At initial time `t = 0`, the frequency energy kernel vanishes identically. -/
@[simp, grind =]
theorem tricomiEnergyKernel_zero_left (ρ : ℝ) :
    tricomiEnergyKernel 0 ρ = 0 := by
  simp [tricomiEnergyKernel_def]

/-- At zero frequency `ρ = 0`, `tricomiEnergyKernel t 0 = t ^ 3 / 3` since `C(t, s, 0) = t - s`. -/
@[grind =]
theorem tricomiEnergyKernel_zero_right (t : ℝ) :
    tricomiEnergyKernel t 0 = t ^ 3 / 3 := by
  rw [tricomiEnergyKernel_def]
  simp only [tricomiPropagator_zero_right]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ -(t - u) ^ 3 / 3) ((t - s) ^ 2) s := fun s _ ↦ by
    have hsub : HasDerivAt (fun u : ℝ ↦ t - u) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    exact (((hsub.pow 3).neg).div_const 3).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ 2) volume 0 t :=
    ((continuous_const.sub continuous_id).pow 2).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring

/-- Nonnegativity of `tricomiEnergyKernel t ρ` for `0 ≤ t`. -/
theorem tricomiEnergyKernel_nonneg {t : ℝ} (ht : 0 ≤ t) (ρ : ℝ) :
    0 ≤ tricomiEnergyKernel t ρ := by
  rw [tricomiEnergyKernel_def]; exact intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _

/-- Continuity of `ρ ↦ tricomiEnergyKernel t ρ` on `[0, ∞)` for every `t : ℝ`. -/
theorem continuousOn_tricomiEnergyKernel (t : ℝ) :
    ContinuousOn (tricomiEnergyKernel t) (Ici 0) := by
  have hcd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (tricomiPropagator t p.2 |p.1|) ^ 2) :=
    (contDiff_tricomiPropagator_abs.comp
      (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_fst))).pow 2
  have hcont : Continuous (fun ρ : ℝ ↦ ∫ s in (0 : ℝ)..t, (tricomiPropagator t s |ρ|) ^ 2) :=
    (hcd.parametric_intervalIntegral (μ := volume)).continuous
  refine hcont.continuousOn.congr fun ρ hρ ↦ ?_
  simp only [tricomiEnergyKernel_def, abs_of_nonneg hρ]

private theorem tricomiPropagator_sq_le_of_pos {t s ρ M : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hρ : 0 < ρ) (hAiBi : ∀ x : ℝ, 0 ≤ x → |Real.airyAi (-x)| ≤ M ∧ |Real.airyBi (-x)| ≤ M) :
    (tricomiPropagator t s ρ) ^ 2 ≤ (2 * Real.pi * M ^ 2) ^ 2 * ρ ^ (-(4 / 3 : ℝ)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hAiBi 0 le_rfl).1
  set a := ρ ^ (2 / 3 : ℝ)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hρ _
  obtain ⟨hAt, hBt⟩ := hAiBi (a * t) (mul_nonneg ha_pos.le ht)
  obtain ⟨hAs, hBs⟩ := hAiBi (a * s) (mul_nonneg ha_pos.le hs)
  have hcross : |Real.airyBi (-(a * t)) * Real.airyAi (-(a * s)) -
      Real.airyAi (-(a * t)) * Real.airyBi (-(a * s))| ≤ 2 * M ^ 2 := by
    have htri := abs_sub (Real.airyBi (-(a * t)) * Real.airyAi (-(a * s)))
      (Real.airyAi (-(a * t)) * Real.airyBi (-(a * s)))
    rw [abs_mul, abs_mul] at htri
    have h1 := mul_le_mul hBt hAs (abs_nonneg _) hM
    have h2 := mul_le_mul hAt hBs (abs_nonneg _) hM
    linarith
  have habs : |tricomiPropagator t s ρ| ≤ 2 * Real.pi * M ^ 2 * a⁻¹ := by
    rw [tricomiPropagator_of_pos hρ, abs_mul, abs_neg, abs_of_pos (div_pos Real.pi_pos ha_pos)]
    exact (mul_le_mul_of_nonneg_left hcross (div_nonneg Real.pi_pos.le ha_pos.le)).trans_eq
      (by ring)
  have ha_sq : (a⁻¹) ^ 2 = ρ ^ (-(4 / 3 : ℝ)) := by
    dsimp [a]; rw [← Real.rpow_neg hρ.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hρ.le]
    congr 1; norm_num
  calc (tricomiPropagator t s ρ) ^ 2 = |tricomiPropagator t s ρ| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * Real.pi * M ^ 2 * a⁻¹) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = (2 * Real.pi * M ^ 2) ^ 2 * ρ ^ (-(4 / 3 : ℝ)) := by rw [mul_pow, ha_sq]

/-- Integrability of `tricomiEnergyKernel t` on `(0, ∞)` for every `t ≥ 0`. -/
theorem integrableOn_tricomiEnergyKernel {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (tricomiEnergyKernel t) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine IntegrableOn.union
    (((continuousOn_tricomiEnergyKernel t).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self) ?_
  obtain ⟨M, _, hAiBi⟩ := exists_abs_airyAi_airyBi_neg_le_const
  have hpow : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (-(4 / 3 : ℝ))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hmeas : AEStronglyMeasurable (tricomiEnergyKernel t) (volume.restrict (Ioi 1)) :=
    ((continuousOn_tricomiEnergyKernel t).mono
      (Ioi_subset_Ici zero_le_one)).aestronglyMeasurable measurableSet_Ioi
  refine (hpow.const_mul ((2 * Real.pi * M ^ 2) ^ 2 * t)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  rw [Real.norm_of_nonneg (tricomiEnergyKernel_nonneg ht ρ), tricomiEnergyKernel_def]
  have hcont : IntervalIntegrable (fun s : ℝ ↦ (tricomiPropagator t s ρ) ^ 2) volume 0 t :=
    (((contDiff_tricomiPropagator ρ).continuous.comp
      (continuous_const.prodMk continuous_id)).pow 2).intervalIntegrable 0 t
  simpa [mul_assoc, mul_comm t] using
    intervalIntegral.integral_mono_on ht hcont intervalIntegrable_const fun s hs ↦
      tricomiPropagator_sq_le_of_pos ht hs.1 hρ0 hAiBi

/-- Strict positivity of the total frequency energy `∫ ρ in (0, ∞), tricomiEnergyKernel t ρ` for
every `t > 0`. -/
theorem integral_Ioi_tricomiEnergyKernel_pos {t : ℝ} (ht : 0 < t) :
    0 < ∫ ρ in Ioi (0 : ℝ), tricomiEnergyKernel t ρ := by
  have hc0 : ContinuousWithinAt (tricomiEnergyKernel t) (Ici 0) 0 :=
    continuousOn_tricomiEnergyKernel t 0 le_rfl
  have hpos0 : 0 < t ^ 3 / 6 := by positivity
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp hc0 (t ^ 3 / 6) hpos0
  set r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ
  have hlow : ∀ ρ ∈ Ioc 0 r, t ^ 3 / 6 ≤ tricomiEnergyKernel t ρ := fun ρ hρ ↦ by
    have hdist : dist ρ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hρ.1]; exact hρ.2.trans_lt (half_lt_self hδ)
    have hK := hclose hρ.1.le hdist
    rw [Real.dist_eq, tricomiEnergyKernel_zero_right, abs_lt] at hK; linarith [hK.1]
  have hint_Ioi := integrableOn_tricomiEnergyKernel ht.le
  have hle1 : ∫ ρ in Ioc 0 r, (t ^ 3 / 6 : ℝ) ≤ ∫ ρ in Ioc 0 r, tricomiEnergyKernel t ρ :=
    setIntegral_mono_on (integrableOn_const (hs := by simp))
      (hint_Ioi.mono_set fun _ h ↦ h.1) measurableSet_Ioc hlow
  have hle2 : ∫ ρ in Ioc 0 r, tricomiEnergyKernel t ρ ≤
      ∫ ρ in Ioi (0 : ℝ), tricomiEnergyKernel t ρ :=
    setIntegral_mono_set hint_Ioi
      (Eventually.of_forall fun ρ ↦ tricomiEnergyKernel_nonneg ht.le ρ)
      (Eventually.of_forall fun _ hρ ↦ hρ.1)
  have hval : ∫ ρ in Ioc 0 r, (t ^ 3 / 6 : ℝ) = r * (t ^ 3 / 6) := by
    simp [sub_zero, hr_pos.le, smul_eq_mul]
  linarith [mul_pos hr_pos hpos0]

/-! ### 2. High-frequency asymptotics of `tricomiEnergyKernel` (`ρ → +∞`) -/

private theorem integral_rpow_neg_half_of_pos {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) :
    ∫ s in a..t, s ^ (-(1 / 2 : ℝ)) = 2 * (t ^ (1 / 2 : ℝ) - a ^ (1 / 2 : ℝ)) := by
  have hderiv : ∀ s ∈ uIcc a t,
      HasDerivAt (fun u : ℝ ↦ 2 * u ^ (1 / 2 : ℝ)) (s ^ (-(1 / 2 : ℝ))) s := by
    intro s hs
    rw [uIcc_of_le hat] at hs
    have hs_pos : 0 < s := ha.trans_le hs.1
    refine ((Real.hasDerivAt_rpow_const (p := 1 / 2) (Or.inl hs_pos.ne')).const_mul 2).congr_deriv
      ?_
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]; ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) volume a t := by
    refine (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ ?_).intervalIntegrable
    rw [uIcc_of_le hat] at hs
    exact Or.inl (ha.trans_le hs.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private theorem small_interval_energy_bound {t L ρ M₀ C₀ : ℝ}
    (ht : 0 < t) (hL : 0 ≤ L) (hρ : 0 < ρ)
    (hAiBi_const : ∀ x : ℝ, 0 ≤ x → |Real.airyAi (-x)| ≤ M₀ ∧ |Real.airyBi (-x)| ≤ M₀)
    (hAiBi_rpow : ∀ x : ℝ, 0 < x →
      |Real.airyAi (-x)| + |Real.airyBi (-x)| ≤ C₀ * x ^ (-(1 / 4 : ℝ))) :
    ρ ^ 2 * (∫ s in (0 : ℝ)..(L * ρ ^ (-(2 / 3 : ℝ))), (tricomiPropagator t s ρ) ^ 2) ≤
      L * (Real.pi * M₀ * C₀ * t ^ (-(1 / 4 : ℝ))) ^ 2 * ρ ^ (-(1 / 3 : ℝ)) := by
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hAiBi_const 0 le_rfl).1
  have hC₀ : 0 ≤ C₀ := by
    have h1 := hAiBi_rpow 1 zero_lt_one
    rw [Real.one_rpow, mul_one] at h1
    exact ((add_nonneg (abs_nonneg _) (abs_nonneg _)).trans h1)
  set a := ρ ^ (2 / 3 : ℝ)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hρ _
  set sL := L * ρ ^ (-(2 / 3 : ℝ))
  have hsL_nn : 0 ≤ sL := mul_nonneg hL (Real.rpow_nonneg hρ.le _)
  set At := Real.pi * M₀ * C₀ * t ^ (-(1 / 4 : ℝ))
  have hAt_nn : 0 ≤ At := by positivity
  have hpoint : ∀ s ∈ Icc 0 sL,
      (tricomiPropagator t s ρ) ^ 2 ≤ At ^ 2 * ρ ^ (-(5 / 3 : ℝ)) := by
    intro s hs
    obtain ⟨hAs, hBs⟩ := hAiBi_const (a * s) (mul_nonneg ha_pos.le hs.1)
    have hxt_pos : 0 < a * t := mul_pos ha_pos ht
    have hAtBt := hAiBi_rpow (a * t) hxt_pos
    have hxt_pow : (a * t) ^ (-(1 / 4 : ℝ)) = ρ ^ (-(1 / 6 : ℝ)) * t ^ (-(1 / 4 : ℝ)) := by
      rw [Real.mul_rpow ha_pos.le ht.le]
      dsimp [a]
      rw [← Real.rpow_mul hρ.le, show (2 / 3 : ℝ) * -(1 / 4) = -(1 / 6) by norm_num]
    have hcross :
        |Real.airyBi (-(a * t)) * Real.airyAi (-(a * s)) -
            Real.airyAi (-(a * t)) * Real.airyBi (-(a * s))| ≤
          M₀ * C₀ * t ^ (-(1 / 4 : ℝ)) * ρ ^ (-(1 / 6 : ℝ)) := by
      calc
        |Real.airyBi (-(a * t)) * Real.airyAi (-(a * s)) -
            Real.airyAi (-(a * t)) * Real.airyBi (-(a * s))|
          ≤ |Real.airyBi (-(a * t))| * |Real.airyAi (-(a * s))| +
              |Real.airyAi (-(a * t))| * |Real.airyBi (-(a * s))| := by
            simpa [abs_mul] using abs_sub (Real.airyBi (-(a * t)) * Real.airyAi (-(a * s)))
              (Real.airyAi (-(a * t)) * Real.airyBi (-(a * s)))
        _ ≤ |Real.airyBi (-(a * t))| * M₀ + |Real.airyAi (-(a * t))| * M₀ :=
          add_le_add (mul_le_mul_of_nonneg_left hAs (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hBs (abs_nonneg _))
        _ = M₀ * (|Real.airyAi (-(a * t))| + |Real.airyBi (-(a * t))|) := by ring
        _ ≤ M₀ * (C₀ * (a * t) ^ (-(1 / 4 : ℝ))) := mul_le_mul_of_nonneg_left hAtBt hM₀
        _ = M₀ * C₀ * t ^ (-(1 / 4 : ℝ)) * ρ ^ (-(1 / 6 : ℝ)) := by rw [hxt_pow]; ring
    have habs : |tricomiPropagator t s ρ| ≤ At * ρ ^ (-(5 / 6 : ℝ)) := by
      rw [tricomiPropagator_of_pos hρ, abs_mul, abs_neg,
        abs_of_pos (div_pos Real.pi_pos ha_pos)]
      have ha_inv : a⁻¹ * ρ ^ (-(1 / 6 : ℝ)) = ρ ^ (-(5 / 6 : ℝ)) := by
        dsimp [a]
        rw [← Real.rpow_neg hρ.le, ← Real.rpow_add hρ]
        congr 1; norm_num
      calc
        Real.pi / a * |Real.airyBi (-(a * t)) * Real.airyAi (-(a * s)) -
            Real.airyAi (-(a * t)) * Real.airyBi (-(a * s))|
          ≤ Real.pi / a * (M₀ * C₀ * t ^ (-(1 / 4 : ℝ)) * ρ ^ (-(1 / 6 : ℝ))) :=
            mul_le_mul_of_nonneg_left hcross (div_nonneg Real.pi_pos.le ha_pos.le)
        _ = At * (a⁻¹ * ρ ^ (-(1 / 6 : ℝ))) := by dsimp [At]; ring
        _ = At * ρ ^ (-(5 / 6 : ℝ)) := by rw [ha_inv]
    have hsq_pow : (ρ ^ (-(5 / 6 : ℝ))) ^ 2 = ρ ^ (-(5 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hρ.le]
      congr 1; norm_num
    calc
      (tricomiPropagator t s ρ) ^ 2 = |tricomiPropagator t s ρ| ^ 2 := (sq_abs _).symm
      _ ≤ (At * ρ ^ (-(5 / 6 : ℝ))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = At ^ 2 * ρ ^ (-(5 / 3 : ℝ)) := by rw [mul_pow, hsq_pow]
  have hcont : IntervalIntegrable (fun s : ℝ ↦ (tricomiPropagator t s ρ) ^ 2) volume 0 sL :=
    (((contDiff_tricomiPropagator ρ).continuous.comp
      (continuous_const.prodMk continuous_id)).pow 2).intervalIntegrable 0 sL
  have hint_le := intervalIntegral.integral_mono_on hsL_nn hcont intervalIntegrable_const hpoint
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
  calc
    ρ ^ 2 * (∫ s in (0 : ℝ)..sL, (tricomiPropagator t s ρ) ^ 2)
      ≤ ρ ^ 2 * (sL * (At ^ 2 * ρ ^ (-(5 / 3 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hint_le (sq_nonneg ρ)
    _ = L * At ^ 2 * (ρ ^ (2 : ℝ) * ρ ^ (-(2 / 3 : ℝ)) * ρ ^ (-(5 / 3 : ℝ))) := by
        dsimp [sL]
        rw [Real.rpow_two]
        ring
    _ = L * At ^ 2 * ρ ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
        congr 2; norm_num

private def airyCrossRem (x y : ℝ) : ℝ :=
  Real.cos (airyNegPhase x) * airyAiNegRem y +
    airyBiNegRem x * Real.sin (airyNegPhase y) +
    airyBiNegRem x * airyAiNegRem y -
    Real.sin (airyNegPhase x) * airyBiNegRem y -
    airyAiNegRem x * Real.cos (airyNegPhase y) -
    airyAiNegRem x * airyBiNegRem y

private theorem abs_airyCrossRem_le {L x y : ℝ} (hL : 1 ≤ L) (hx : L ≤ x) (hy : L ≤ y) :
    |airyCrossRem x y| ≤ 2 * airyNegRemSup L + airyNegRemSup L ^ 2 := by
  have hεx := abs_airyNegRem_le_airyNegRemSup hL hx
  have hεy := abs_airyNegRem_le_airyNegRemSup hL hy
  set t1 := Real.cos (airyNegPhase x) * airyAiNegRem y
  set t2 := airyBiNegRem x * Real.sin (airyNegPhase y)
  set t3 := airyBiNegRem x * airyAiNegRem y
  set t4 := Real.sin (airyNegPhase x) * airyBiNegRem y
  set t5 := airyAiNegRem x * Real.cos (airyNegPhase y)
  set t6 := airyAiNegRem x * airyBiNegRem y
  have h1 : |t1| ≤ |airyAiNegRem y| := by
    dsimp [t1]; rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  have h2 : |t2| ≤ |airyBiNegRem x| := by
    dsimp [t2]; rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have h3 : |t4| ≤ |airyBiNegRem y| := by
    dsimp [t4]; rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have h4 : |t5| ≤ |airyAiNegRem x| := by
    dsimp [t5]; rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hquad : |t3| + |t6| ≤ airyNegRemSup L ^ 2 := by
    dsimp [t3, t6]; rw [abs_mul, abs_mul]
    calc |airyBiNegRem x| * |airyAiNegRem y| + |airyAiNegRem x| * |airyBiNegRem y|
        ≤ (|airyAiNegRem x| + |airyBiNegRem x|) * (|airyAiNegRem y| + |airyBiNegRem y|) := by
          nlinarith [abs_nonneg (airyAiNegRem x), abs_nonneg (airyBiNegRem x),
            abs_nonneg (airyAiNegRem y), abs_nonneg (airyBiNegRem y)]
      _ ≤ airyNegRemSup L * airyNegRemSup L :=
          mul_le_mul hεx hεy (by positivity) (airyNegRemSup_nonneg L)
      _ = airyNegRemSup L ^ 2 := (sq _).symm
  change |t1 + t2 + t3 - t4 - t5 - t6| ≤ _
  linarith [abs_sub (t1 + t2 + t3 - t4 - t5) t6, abs_sub (t1 + t2 + t3 - t4) t5,
    abs_sub (t1 + t2 + t3) t4, abs_add_le (t1 + t2) t3, abs_add_le t1 t2]

private theorem tricomiPropagator_bulk_decomp {t s ρ : ℝ} (ht : 0 < t) (hs : 0 < s) (hρ : 0 < ρ) :
    ρ ^ 2 * (tricomiPropagator t s ρ) ^ 2 =
      (t * s) ^ (-(1 / 2 : ℝ)) *
        (Real.sin (2 / 3 * ρ * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ))) -
          airyCrossRem (ρ ^ (2 / 3 : ℝ) * t) (ρ ^ (2 / 3 : ℝ) * s)) ^ 2 := by
  set xt := ρ ^ (2 / 3 : ℝ) * t
  set xs := ρ ^ (2 / 3 : ℝ) * s
  have ha_pos : 0 < ρ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hρ _
  have hcross := airyBi_mul_airyAi_sub_airyAi_mul_airyBi_neg (mul_pos ha_pos ht) (mul_pos ha_pos hs)
  change Real.airyBi (-xt) * Real.airyAi (-xs) - Real.airyAi (-xt) * Real.airyBi (-xs) =
    (Real.pi)⁻¹ * (xt * xs) ^ (-(1 / 4 : ℝ)) *
      (-Real.sin (2 / 3 * (xt ^ (3 / 2 : ℝ) - xs ^ (3 / 2 : ℝ))) + airyCrossRem xt xs) at hcross
  have hxt32 : xt ^ (3 / 2 : ℝ) = ρ * t ^ (3 / 2 : ℝ) := by
    dsimp [xt]; rw [Real.mul_rpow ha_pos.le ht.le, ← Real.rpow_mul hρ.le,
      show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one]
  have hxs32 : xs ^ (3 / 2 : ℝ) = ρ * s ^ (3 / 2 : ℝ) := by
    dsimp [xs]; rw [Real.mul_rpow ha_pos.le hs.le, ← Real.rpow_mul hρ.le,
      show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one]
  have hxts_pow : (xt * xs) ^ (-(1 / 4 : ℝ)) =
      ρ ^ (-(1 / 3 : ℝ)) * (t * s) ^ (-(1 / 4 : ℝ)) := by
    have hprod : xt * xs = (ρ ^ (2 / 3 : ℝ)) ^ 2 * (t * s) := by dsimp [xt, xs]; ring
    have ha2 : (ρ ^ (2 / 3 : ℝ)) ^ 2 = ρ ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hρ.le]; congr 1; norm_num
    rw [hprod, ha2, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hρ.le,
      show (4 / 3 : ℝ) * -(1 / 4) = -(1 / 3) by norm_num]
  have hρ_pref : -(Real.pi / ρ ^ (2 / 3 : ℝ)) * (Real.pi)⁻¹ * ρ ^ (-(1 / 3 : ℝ)) = -ρ⁻¹ := by
    have hpow : (ρ ^ (2 / 3 : ℝ))⁻¹ * ρ ^ (-(1 / 3 : ℝ)) = ρ⁻¹ := by
      rw [← Real.rpow_neg hρ.le, ← Real.rpow_add hρ,
        show -(2 / 3 : ℝ) + -(1 / 3) = -1 by norm_num, Real.rpow_neg_one]
    calc -(Real.pi / ρ ^ (2 / 3 : ℝ)) * (Real.pi)⁻¹ * ρ ^ (-(1 / 3 : ℝ))
        = -(Real.pi * (Real.pi)⁻¹) * ((ρ ^ (2 / 3 : ℝ))⁻¹ * ρ ^ (-(1 / 3 : ℝ))) := by ring
      _ = -ρ⁻¹ := by rw [mul_inv_cancel₀ Real.pi_ne_zero, hpow]; ring
  have hC : tricomiPropagator t s ρ = ρ⁻¹ * (t * s) ^ (-(1 / 4 : ℝ)) *
      (Real.sin (2 / 3 * ρ * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ))) - airyCrossRem xt xs) := by
    rw [tricomiPropagator_of_pos hρ]
    change -(Real.pi / ρ ^ (2 / 3 : ℝ)) *
        (Real.airyBi (-xt) * Real.airyAi (-xs) - Real.airyAi (-xt) * Real.airyBi (-xs)) = _
    rw [hcross, hxt32, hxs32, hxts_pow,
      show 2 / 3 * (ρ * t ^ (3 / 2 : ℝ) - ρ * s ^ (3 / 2 : ℝ)) =
        2 / 3 * ρ * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ)) by ring]
    linear_combination (t * s) ^ (-(1 / 4 : ℝ)) *
      (-Real.sin (2 / 3 * ρ * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ))) + airyCrossRem xt xs) * hρ_pref
  have hts_sq : ((t * s) ^ (-(1 / 4 : ℝ))) ^ 2 = (t * s) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; norm_num
  rw [hC]
  calc ρ ^ 2 * (ρ⁻¹ * (t * s) ^ (-(1 / 4 : ℝ)) *
        (Real.sin (2 / 3 * ρ * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ))) - airyCrossRem xt xs)) ^ 2
      = (ρ * ρ⁻¹) ^ 2 * ((t * s) ^ (-(1 / 4 : ℝ))) ^ 2 *
          (Real.sin (2 / 3 * ρ * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ))) - airyCrossRem xt xs) ^ 2 :=
        by ring
    _ = (t * s) ^ (-(1 / 2 : ℝ)) *
          (Real.sin (2 / 3 * ρ * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ))) - airyCrossRem xt xs) ^ 2 :=
        by rw [mul_inv_cancel₀ hρ.ne', hts_sq]; ring

private def bulkErrorBound (L : ℝ) : ℝ :=
  let η := 2 * airyNegRemSup L + airyNegRemSup L ^ 2
  2 * (2 * η + η ^ 2)

private theorem tendsto_bulkErrorBound_atTop :
    Tendsto bulkErrorBound atTop (𝓝 0) := by
  have hη : Tendsto (fun L : ℝ ↦ 2 * airyNegRemSup L + airyNegRemSup L ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_sup_airyNegRem_atTop.const_mul 2).add (tendsto_sup_airyNegRem_atTop.pow 2)
  unfold bulkErrorBound
  simpa using ((hη.const_mul 2).add (hη.pow 2)).const_mul 2

private theorem bulk_error_integral_le {t L ρ : ℝ} (ht : 0 < t) (hL : 1 ≤ L) (hρ : 0 < ρ)
    (hsL_lt : L * ρ ^ (-(2 / 3 : ℝ)) < t) :
    |(ρ ^ 2 * ∫ s in (L * ρ ^ (-(2 / 3 : ℝ)))..t, (tricomiPropagator t s ρ) ^ 2) -
        ∫ s in (L * ρ ^ (-(2 / 3 : ℝ)))..t,
          (t * s) ^ (-(1 / 2 : ℝ)) *
            Real.sin (2 / 3 * ρ * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ))) ^ 2| ≤
      bulkErrorBound L := by
  set a := L * ρ ^ (-(2 / 3 : ℝ))
  have ha_pos : 0 < a := mul_pos (zero_lt_one.trans_le hL) (Real.rpow_pos_of_pos hρ _)
  set η := 2 * airyNegRemSup L + airyNegRemSup L ^ 2
  have hη_nn : 0 ≤ η := by have := airyNegRemSup_nonneg L; positivity
  let f₁ : ℝ → ℝ := fun s ↦ ρ ^ 2 * (tricomiPropagator t s ρ) ^ 2
  let f₂ : ℝ → ℝ := fun s ↦ (t * s) ^ (-(1 / 2 : ℝ)) *
    Real.sin (2 / 3 * ρ * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ))) ^ 2
  have hf₁_int : IntervalIntegrable f₁ volume a t :=
    (continuous_const.mul (((contDiff_tricomiPropagator ρ).continuous.comp
      (continuous_const.prodMk continuous_id)).pow 2)).intervalIntegrable a t
  have hts_cont : ContinuousOn (fun s : ℝ ↦ (t * s) ^ (-(1 / 2 : ℝ))) (uIcc a t) := by
    refine ContinuousOn.rpow_const (continuousOn_const.mul continuousOn_id) fun s hs ↦ ?_
    rw [uIcc_of_le hsL_lt.le] at hs; exact Or.inl (mul_pos ht (ha_pos.trans_le hs.1)).ne'
  have hf₂_int : IntervalIntegrable f₂ volume a t := by
    refine (hts_cont.mul ?_).intervalIntegrable
    exact ((Real.continuous_sin.comp (continuous_const.mul (continuous_const.sub
      (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))))).pow 2).continuousOn
  have hw_int : IntervalIntegrable (fun s : ℝ ↦ (t * s) ^ (-(1 / 2 : ℝ)) * (2 * η + η ^ 2))
      volume a t := (hts_cont.mul continuousOn_const).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hf₁_int hf₂_int]
  have hpt : ∀ s ∈ Ioc a t, |f₁ s - f₂ s| ≤ (t * s) ^ (-(1 / 2 : ℝ)) * (2 * η + η ^ 2) := by
    intro s hs
    have hs_pos : 0 < s := ha_pos.trans hs.1
    dsimp [f₁, f₂]
    rw [tricomiPropagator_bulk_decomp ht hs_pos hρ, ← mul_sub, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (mul_pos ht hs_pos) _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (mul_nonneg ht.le hs_pos.le) _)
    set S := Real.sin (2 / 3 * ρ * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ)))
    set R := airyCrossRem (ρ ^ (2 / 3 : ℝ) * t) (ρ ^ (2 / 3 : ℝ) * s)
    have hxs_ge : L ≤ ρ ^ (2 / 3 : ℝ) * s := by
      calc L = ρ ^ (2 / 3 : ℝ) * a := by
            dsimp [a]; rw [← mul_assoc, mul_comm (ρ ^ (2 / 3 : ℝ)) L, mul_assoc,
              ← Real.rpow_add hρ, show (2 / 3 : ℝ) + -(2 / 3) = 0 by norm_num, Real.rpow_zero,
              mul_one]
        _ ≤ ρ ^ (2 / 3 : ℝ) * s := mul_le_mul_of_nonneg_left hs.1.le (by positivity)
    have hR : |R| ≤ η := abs_airyCrossRem_le hL
      (hxs_ge.trans (mul_le_mul_of_nonneg_left hs.2 (by positivity))) hxs_ge
    have hS : |S| ≤ 1 := Real.abs_sin_le_one _
    calc |(S - R) ^ 2 - S ^ 2| = |-(2 * S * R) + R ^ 2| := by ring_nf
      _ ≤ |-(2 * S * R)| + |R ^ 2| := abs_add_le _ _
      _ = 2 * |S| * |R| + |R| ^ 2 := by
          rw [abs_neg, abs_mul, abs_mul, abs_of_pos two_pos, abs_pow]
      _ ≤ 2 * 1 * η + η ^ 2 := add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_left hS two_pos.le) hR (abs_nonneg _) (by positivity))
          (pow_le_pow_left₀ (abs_nonneg _) hR 2)
      _ = 2 * η + η ^ 2 := by ring
  have habs_le : |∫ s in a..t, (f₁ s - f₂ s)| ≤
      ∫ s in a..t, (t * s) ^ (-(1 / 2 : ℝ)) * (2 * η + η ^ 2) :=
    (intervalIntegral.abs_integral_le_integral_abs hsL_lt.le).trans
      (intervalIntegral.integral_mono_on_of_le_Ioo hsL_lt.le (hf₁_int.sub hf₂_int).abs hw_int
        fun s hs ↦ hpt s ⟨hs.1, hs.2.le⟩)
  refine habs_le.trans ?_
  have hpull : (∫ s in a..t, (t * s) ^ (-(1 / 2 : ℝ)) * (2 * η + η ^ 2)) =
      t ^ (-(1 / 2 : ℝ)) * (2 * η + η ^ 2) * ∫ s in a..t, s ^ (-(1 / 2 : ℝ)) := by
    have hcongr : ∀ s ∈ uIoc a t, (t * s) ^ (-(1 / 2 : ℝ)) * (2 * η + η ^ 2) =
        (t ^ (-(1 / 2 : ℝ)) * (2 * η + η ^ 2)) * s ^ (-(1 / 2 : ℝ)) := fun s hs ↦ by
      rw [uIoc_of_le hsL_lt.le] at hs; rw [Real.mul_rpow ht.le (ha_pos.trans hs.1).le]; ring
    rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hcongr),
      intervalIntegral.integral_const_mul]
  rw [hpull, integral_rpow_neg_half_of_pos ha_pos hsL_lt.le]
  have ht_prod : t ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add ht, show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero]
  have hle_two : t ^ (-(1 / 2 : ℝ)) * (2 * (t ^ (1 / 2 : ℝ) - a ^ (1 / 2 : ℝ))) ≤ 2 := by
    have hnn : 0 ≤ t ^ (-(1 / 2 : ℝ)) * a ^ (1 / 2 : ℝ) := by positivity
    nlinarith [ht_prod]
  dsimp [bulkErrorBound, η]
  calc t ^ (-(1 / 2 : ℝ)) * (2 * η + η ^ 2) * (2 * (t ^ (1 / 2 : ℝ) - a ^ (1 / 2 : ℝ)))
      = (t ^ (-(1 / 2 : ℝ)) * (2 * (t ^ (1 / 2 : ℝ) - a ^ (1 / 2 : ℝ)))) * (2 * η + η ^ 2) :=
        by ring
    _ ≤ 2 * (2 * η + η ^ 2) := mul_le_mul_of_nonneg_right hle_two (by positivity)

private theorem osc_phase_subst {t a ρ : ℝ} (ha : 0 < a) (hat : a ≤ t) :
    ∫ s in a..t, s ^ (-(1 / 2 : ℝ)) *
        Real.cos (4 / 3 * ρ * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ))) =
      ∫ u in (0 : ℝ)..(2 / 3 * (t ^ (3 / 2 : ℝ) - a ^ (3 / 2 : ℝ))),
        (t ^ (3 / 2 : ℝ) - 3 / 2 * u) ^ (-(2 / 3 : ℝ)) * Real.cos (2 * ρ * u) := by
  let f : ℝ → ℝ := fun s ↦ 2 / 3 * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ))
  let f' : ℝ → ℝ := fun s ↦ -(s ^ (1 / 2 : ℝ))
  let g : ℝ → ℝ := fun u ↦ (t ^ (3 / 2 : ℝ) - 3 / 2 * u) ^ (-(2 / 3 : ℝ)) * Real.cos (2 * ρ * u)
  have hf_cont : ContinuousOn f [[a, t]] :=
    (continuous_const.mul (continuous_const.sub
      (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)))).continuousOn
  have hff' : ∀ s ∈ Ioo (min a t) (max a t), HasDerivAt f (f' s) s := fun s hs ↦ by
    rw [min_eq_left hat] at hs
    refine (((Real.hasDerivAt_rpow_const (p := 3 / 2)
      (Or.inl (ha.trans hs.1).ne')).const_sub (t ^ (3 / 2 : ℝ))).const_mul (2 / 3)).congr_deriv ?_
    dsimp [f']; rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]; ring
  have hf'_nonpos : ∀ s ∈ Ioo (min a t) (max a t), f' s ≤ 0 := fun s hs ↦ by
    rw [min_eq_left hat] at hs
    exact neg_nonpos.mpr (Real.rpow_nonneg (ha.trans hs.1).le _)
  have hsubst := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (g := g)
    hf_cont hff' hf'_nonpos
  have hft : f t = 0 := by simp [f]
  rw [hft, intervalIntegral.integral_symm 0 (f a)] at hsubst
  have hcongr : (∫ s in a..t, (g ∘ f) s * f' s) =
      -∫ s in a..t, s ^ (-(1 / 2 : ℝ)) *
        Real.cos (4 / 3 * ρ * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hat] at hs
    have hs_pos : 0 < s := ha.trans_le hs.1
    dsimp [g, f, f', Function.comp_apply]
    have h1 : t ^ (3 / 2 : ℝ) - 3 / 2 * (2 / 3 * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ))) =
        s ^ (3 / 2 : ℝ) := by ring
    have h2 : (s ^ (3 / 2 : ℝ)) ^ (-(2 / 3 : ℝ)) * -(s ^ (1 / 2 : ℝ)) = -(s ^ (-(1 / 2 : ℝ))) := by
      rw [← Real.rpow_mul hs_pos.le, show (3 / 2 : ℝ) * -(2 / 3) = -1 by norm_num, mul_neg,
        ← Real.rpow_add hs_pos, show (-1 : ℝ) + 1 / 2 = -(1 / 2) by norm_num]
    rw [h1, show 2 * ρ * (2 / 3 * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ))) =
        4 / 3 * ρ * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ)) by ring]
    linear_combination Real.cos (4 / 3 * ρ * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ))) * h2
  linarith

private theorem integrableOn_phaseWeight {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u : ℝ ↦ (t ^ (3 / 2 : ℝ) - 3 / 2 * u) ^ (-(2 / 3 : ℝ)))
      (Ioc 0 (2 / 3 * t ^ (3 / 2 : ℝ))) ∧
    ∀ b ∈ Icc (0 : ℝ) (2 / 3 * t ^ (3 / 2 : ℝ)),
      ∫ u in b..(2 / 3 * t ^ (3 / 2 : ℝ)), (t ^ (3 / 2 : ℝ) - 3 / 2 * u) ^ (-(2 / 3 : ℝ)) =
        2 * (t ^ (3 / 2 : ℝ) - 3 / 2 * b) ^ (1 / 3 : ℝ) := by
  set Ut := 2 / 3 * t ^ (3 / 2 : ℝ)
  have hUt_pos : 0 < Ut := by positivity
  let G : ℝ → ℝ := fun u ↦ -2 * (t ^ (3 / 2 : ℝ) - 3 / 2 * u) ^ (1 / 3 : ℝ)
  let g : ℝ → ℝ := fun u ↦ (t ^ (3 / 2 : ℝ) - 3 / 2 * u) ^ (-(2 / 3 : ℝ))
  have hG_cont : Continuous G :=
    continuous_const.mul ((continuous_const.sub (continuous_const.mul continuous_id)).rpow_const
      fun _ ↦ Or.inr (by norm_num))
  have hG_deriv : ∀ u < Ut, HasDerivAt G (g u) u := fun u hu ↦ by
    have hw_pos : 0 < t ^ (3 / 2 : ℝ) - 3 / 2 * u := by dsimp [Ut] at hu; linarith
    have hlin : HasDerivAt (fun v : ℝ ↦ t ^ (3 / 2 : ℝ) - 3 / 2 * v) (-(3 / 2 : ℝ)) u := by
      simpa using ((hasDerivAt_id u).const_mul (3 / 2 : ℝ)).const_sub (t ^ (3 / 2 : ℝ))
    refine (((Real.hasDerivAt_rpow_const (p := 1 / 3) (Or.inl hw_pos.ne')).comp u hlin).const_mul
      (-2)).congr_deriv ?_
    dsimp [g]; rw [show (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) by norm_num]; ring
  have hg_int : IntegrableOn g (Ioc 0 Ut) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hG_cont.continuousOn
      (fun u hu ↦ hG_deriv u hu.2) (fun u hu ↦ by
        have hw : 0 ≤ t ^ (3 / 2 : ℝ) - 3 / 2 * u := by dsimp [Ut] at hu; linarith [hu.2]
        exact Real.rpow_nonneg hw _)
  refine ⟨hg_int, fun b hb ↦ ?_⟩
  rcases hb.2.eq_or_lt with rfl | hb_lt
  · simp [Ut]; ring_nf; simp
  · have hb_int : IntervalIntegrable g volume b Ut := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb_lt.le]
      exact hg_int.mono_set (Ioc_subset_Ioc hb.1 le_rfl)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb_lt.le hG_cont.continuousOn
      (fun u hu ↦ hG_deriv u hu.2) hb_int]
    dsimp [G, Ut]
    rw [show t ^ (3 / 2 : ℝ) - 3 / 2 * (2 / 3 * t ^ (3 / 2 : ℝ)) = 0 by ring,
      Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)]
    ring

private theorem tendsto_osc_bulk_integral_atTop {t L : ℝ} (ht : 0 < t) (hL : 0 < L) :
    Tendsto (fun ρ : ℝ ↦
      ∫ s in (L * ρ ^ (-(2 / 3 : ℝ)))..t,
        s ^ (-(1 / 2 : ℝ)) * Real.cos (4 / 3 * ρ * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ))))
      atTop (𝓝 0) := by
  set Ut := 2 / 3 * t ^ (3 / 2 : ℝ)
  have hUt_pos : 0 < Ut := by positivity
  obtain ⟨hg_Ioc, hg_tail⟩ := integrableOn_phaseWeight ht
  let g0 : ℝ → ℝ := fun u ↦ (t ^ (3 / 2 : ℝ) - 3 / 2 * u) ^ (-(2 / 3 : ℝ))
  let g : ℝ → ℝ := indicator (Ioo 0 Ut) g0
  have hg_int : Integrable g volume := (integrable_indicator_iff measurableSet_Ioo).mpr
    ((integrableOn_Ioc_iff_integrableOn_Ioo).mp hg_Ioc)
  have hcocomp : Tendsto (fun ρ : ℝ ↦ ρ / Real.pi) atTop (cocompact ℝ) := by
    rw [← comap_dist_left_atTop_eq_cocompact (0 : ℝ), tendsto_comap_iff]
    refine (tendsto_id.const_mul_atTop' (inv_pos.mpr Real.pi_pos)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ hρ
    dsimp only [Function.comp_apply, id_eq]
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (div_nonneg hρ Real.pi_pos.le),
      div_eq_inv_mul]
  have hRL_c : Tendsto (fun ρ : ℝ ↦ spatialFourier (fun u ↦ (g u : ℂ)) (2 * ρ)) atTop (𝓝 0) := by
    have heq : (fun ρ : ℝ ↦ spatialFourier (fun u ↦ (g u : ℂ)) (2 * ρ)) =
        fun ρ : ℝ ↦ 𝓕 (fun u ↦ (g u : ℂ)) (ρ / Real.pi) := by
      ext ρ; rw [spatialFourier_eq_fourier]; field_simp [Real.pi_ne_zero]
    rw [heq]; exact (Real.zero_at_infty_fourier (fun u ↦ (g u : ℂ))).comp hcocomp
  have hRL_re : Tendsto (fun ρ : ℝ ↦ ∫ u in (0 : ℝ)..Ut, g0 u * Real.cos (2 * ρ * u))
      atTop (𝓝 0) := by
    have hre := (Complex.continuous_re.tendsto 0).comp hRL_c
    simp only [Complex.zero_re] at hre
    refine hre.congr fun ρ ↦ ?_
    dsimp only [Function.comp_apply]; rw [spatialFourier_def]
    have hf_int : Integrable (fun u : ℝ ↦
        Complex.exp (-Complex.I * ((2 * ρ : ℝ) : ℂ) * (u : ℂ)) * (g u : ℂ)) volume := by
      refine hg_int.norm.mono' ?_ (Eventually.of_forall fun u ↦ ?_)
      · exact ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable).mul
          hg_int.ofReal.aestronglyMeasurable
      · rw [norm_mul, show -Complex.I * ((2 * ρ : ℝ) : ℂ) * (u : ℂ) =
            ((-(2 * ρ * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    change Complex.reCLM _ = _
    rw [← Complex.reCLM.integral_comp_comm hf_int]
    have hpt : (fun u : ℝ ↦
        Complex.reCLM (Complex.exp (-Complex.I * ((2 * ρ : ℝ) : ℂ) * (u : ℂ)) * (g u : ℂ))) =
        indicator (Ioo 0 Ut) (fun u ↦ g0 u * Real.cos (2 * ρ * u)) := by
      ext u
      change (Complex.exp (-Complex.I * ((2 * ρ : ℝ) : ℂ) * (u : ℂ)) * (g u : ℂ)).re = _
      rw [show -Complex.I * ((2 * ρ : ℝ) : ℂ) * (u : ℂ) =
          ((-(2 * ρ * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      by_cases hu : u ∈ Ioo 0 Ut <;> simp [g, hu]
    rw [hpt, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hUt_pos.le]
  have hsL_zero : Tendsto (fun ρ : ℝ ↦ L * ρ ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul L
  have htail_zero : Tendsto (fun ρ : ℝ ↦ 2 * (L * ρ ^ (-(2 / 3 : ℝ))) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) := by
    have h0 : ((0 : ℝ) ^ (1 / 2 : ℝ)) = 0 := Real.zero_rpow (by norm_num)
    have hr := ((Continuous.rpow_const (p := 1 / 2) continuous_id
      fun _ ↦ Or.inr (by norm_num)).tendsto 0).comp hsL_zero
    simpa [Function.comp_apply, h0] using hr.const_mul 2
  refine squeeze_zero_norm' (a := fun ρ : ℝ ↦
      |∫ u in (0 : ℝ)..Ut, g0 u * Real.cos (2 * ρ * u)| +
        2 * (L * ρ ^ (-(2 / 3 : ℝ))) ^ (1 / 2 : ℝ)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hsL_zero.eventually (gt_mem_nhds ht)] with ρ hρ hsL
    set a := L * ρ ^ (-(2 / 3 : ℝ))
    have ha_pos : 0 < a := mul_pos hL (Real.rpow_pos_of_pos hρ _)
    rw [Real.norm_eq_abs, osc_phase_subst ha_pos hsL.le]
    set b := 2 / 3 * (t ^ (3 / 2 : ℝ) - a ^ (3 / 2 : ℝ))
    have hb_Icc : b ∈ Icc 0 Ut := by
      have ha_pow : a ^ (3 / 2 : ℝ) < t ^ (3 / 2 : ℝ) :=
        Real.rpow_lt_rpow ha_pos.le hsL (by norm_num)
      refine ⟨?_, ?_⟩ <;> dsimp [b, Ut]
      · linarith
      · linarith [Real.rpow_pos_of_pos ha_pos (3 / 2 : ℝ)]
    have hcos_int : IntegrableOn (fun u ↦ g0 u * Real.cos (2 * ρ * u)) (Ioc 0 Ut) := by
      refine hg_Ioc.norm.mono' (hg_Ioc.aestronglyMeasurable.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hint1 : IntervalIntegrable (fun u ↦ g0 u * Real.cos (2 * ρ * u)) volume 0 b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb_Icc.1]
      exact hcos_int.mono_set (Ioc_subset_Ioc le_rfl hb_Icc.2)
    have hint2 : IntervalIntegrable (fun u ↦ g0 u * Real.cos (2 * ρ * u)) volume b Ut := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb_Icc.2]
      exact hcos_int.mono_set (Ioc_subset_Ioc hb_Icc.1 le_rfl)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hsub : (∫ u in (0 : ℝ)..b, g0 u * Real.cos (2 * ρ * u)) =
        (∫ u in (0 : ℝ)..Ut, g0 u * Real.cos (2 * ρ * u)) -
          ∫ u in b..Ut, g0 u * Real.cos (2 * ρ * u) := by linarith
    have hg0_bUt : IntervalIntegrable g0 volume b Ut := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb_Icc.2]
      exact hg_Ioc.mono_set (Ioc_subset_Ioc hb_Icc.1 le_rfl)
    have htail_le : |∫ u in b..Ut, g0 u * Real.cos (2 * ρ * u)| ≤ 2 * a ^ (1 / 2 : ℝ) := by
      calc |∫ u in b..Ut, g0 u * Real.cos (2 * ρ * u)|
          ≤ ∫ u in b..Ut, |g0 u * Real.cos (2 * ρ * u)| :=
            intervalIntegral.abs_integral_le_integral_abs hb_Icc.2
        _ ≤ ∫ u in b..Ut, g0 u := by
            refine intervalIntegral.integral_mono_on_of_le_Ioo hb_Icc.2 hint2.abs hg0_bUt
              fun u hu ↦ ?_
            have hw : 0 ≤ t ^ (3 / 2 : ℝ) - 3 / 2 * u := by dsimp [Ut] at hu; linarith [hu.2]
            rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hw _)]
            exact mul_le_of_le_one_right (Real.rpow_nonneg hw _) (Real.abs_cos_le_one _)
        _ = 2 * (t ^ (3 / 2 : ℝ) - 3 / 2 * b) ^ (1 / 3 : ℝ) := hg_tail b hb_Icc
        _ = 2 * a ^ (1 / 2 : ℝ) := by
            rw [show t ^ (3 / 2 : ℝ) - 3 / 2 * b = a ^ (3 / 2 : ℝ) by dsimp [b]; ring,
              ← Real.rpow_mul ha_pos.le]; congr 2; norm_num
    rw [hsub]
    exact (abs_sub _ _).trans (add_le_add le_rfl htail_le)
  · simpa using hRL_re.abs.add htail_zero

private theorem tendsto_principal_bulk_integral_atTop {t L : ℝ} (ht : 0 < t) (hL : 0 < L) :
    Tendsto (fun ρ : ℝ ↦
      ∫ s in (L * ρ ^ (-(2 / 3 : ℝ)))..t,
        (t * s) ^ (-(1 / 2 : ℝ)) *
          Real.sin (2 / 3 * ρ * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ))) ^ 2)
      atTop (𝓝 1) := by
  have hsL_zero : Tendsto (fun ρ : ℝ ↦ L * ρ ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul L
  have hnon_osc : Tendsto (fun ρ : ℝ ↦
      1 - t ^ (-(1 / 2 : ℝ)) * (L * ρ ^ (-(2 / 3 : ℝ))) ^ (1 / 2 : ℝ)) atTop (𝓝 1) := by
    have h0 : ((0 : ℝ) ^ (1 / 2 : ℝ)) = 0 := Real.zero_rpow (by norm_num)
    have hr := ((Continuous.rpow_const (p := 1 / 2) continuous_id
      fun _ ↦ Or.inr (by norm_num)).tendsto 0).comp hsL_zero
    have hmul : Tendsto (fun ρ : ℝ ↦
        t ^ (-(1 / 2 : ℝ)) * (L * ρ ^ (-(2 / 3 : ℝ))) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_apply, h0] using hr.const_mul (t ^ (-(1 / 2 : ℝ)))
    simpa using tendsto_const_nhds.sub hmul
  have hosc := (tendsto_osc_bulk_integral_atTop ht hL).const_mul (1 / 2 * t ^ (-(1 / 2 : ℝ)))
  simp only [mul_zero] at hosc
  have hcomb := hnon_osc.sub hosc
  rw [sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hsL_zero.eventually (gt_mem_nhds ht)] with ρ hρ hsL
  set a := L * ρ ^ (-(2 / 3 : ℝ))
  have ha_pos : 0 < a := mul_pos hL (Real.rpow_pos_of_pos hρ _)
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ 1 / 2 * t ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)))
      volume a t := by
    refine (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ ?_))
      |>.intervalIntegrable
    rw [uIcc_of_le hsL.le] at hs
    exact Or.inl (ha_pos.trans_le hs.1).ne'
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ 1 / 2 * t ^ (-(1 / 2 : ℝ)) *
      (s ^ (-(1 / 2 : ℝ)) * Real.cos (4 / 3 * ρ * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ)))))
      volume a t := by
    refine (continuousOn_const.mul ((ContinuousOn.rpow_const continuousOn_id fun s hs ↦ ?_).mul
      ((Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub
        (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))))).continuousOn)))
      |>.intervalIntegrable
    rw [uIcc_of_le hsL.le] at hs
    exact Or.inl (ha_pos.trans_le hs.1).ne'
  have hcongr : (∫ s in a..t,
      (t * s) ^ (-(1 / 2 : ℝ)) *
        Real.sin (2 / 3 * ρ * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ))) ^ 2) =
      ∫ s in a..t,
        (1 / 2 * t ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) -
          1 / 2 * t ^ (-(1 / 2 : ℝ)) * (s ^ (-(1 / 2 : ℝ)) *
            Real.cos (4 / 3 * ρ * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ))))) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hsL.le] at hs
    have hs_pos : 0 < s := ha_pos.trans_le hs.1
    set θ := 2 / 3 * ρ * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ))
    have hsin2 : Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
      linarith [Real.sin_sq_add_cos_sq θ, Real.cos_two_mul θ]
    have h2θ : 2 * θ = 4 / 3 * ρ * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ)) := by dsimp [θ]; ring
    rw [Real.mul_rpow ht.le hs_pos.le, hsin2, h2θ]
    ring
  rw [hcongr, intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow_neg_half_of_pos ha_pos hsL.le]
  have ht_prod : t ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add ht, show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero]
  linear_combination -ht_prod

/-- High-frequency limit $\lim_{\rho \to +\infty} \rho^2 K_t(\rho) = 1$ for every fixed $t > 0$. -/
theorem tendsto_sq_mul_tricomiEnergyKernel_atTop {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ρ : ℝ ↦ ρ ^ 2 * tricomiEnergyKernel t ρ) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, _, hAiBi_const⟩ := exists_abs_airyAi_airyBi_neg_le_const
  obtain ⟨C₀, _, hAiBi_rpow⟩ := exists_abs_airyAi_add_abs_airyBi_neg_le_rpow
  obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.mp tendsto_bulkErrorBound_atTop) (ε / 2) (half_pos hε)
  set L := max L₀ 1
  have hL1 : 1 ≤ L := le_max_right _ _
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  have hbulk_err : bulkErrorBound L < ε / 2 := by
    have h := hL₀ L (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h
    · exact h
    · dsimp [bulkErrorBound]
      have := airyNegRemSup_nonneg L; positivity
  have hsmall : Tendsto (fun ρ : ℝ ↦
      L * (Real.pi * M₀ * C₀ * t ^ (-(1 / 4 : ℝ))) ^ 2 * ρ ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul
      (L * (Real.pi * M₀ * C₀ * t ^ (-(1 / 4 : ℝ))) ^ 2)
  have hJ := tendsto_principal_bulk_integral_atTop ht hL_pos
  have hsL_zero : Tendsto (fun ρ : ℝ ↦ L * ρ ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul L
  have hev := (eventually_gt_atTop (0 : ℝ)).and
    ((hsL_zero.eventually (gt_mem_nhds ht)).and
      (((Metric.tendsto_nhds.mp hsmall) (ε / 4) (by positivity)).and
        ((Metric.tendsto_nhds.mp hJ) (ε / 4) (by positivity))))
  obtain ⟨R, hR⟩ := eventually_atTop.mp hev
  refine ⟨R, fun ρ hρR ↦ ?_⟩
  obtain ⟨hρ, hsL, hsm_lt, hJ_lt⟩ := hR ρ hρR
  set a := L * ρ ^ (-(2 / 3 : ℝ))
  have ha_nn : 0 ≤ a := mul_nonneg hL_pos.le (Real.rpow_nonneg hρ.le _)
  have hint_all : ∀ u v : ℝ, IntervalIntegrable (fun s : ℝ ↦ (tricomiPropagator t s ρ) ^ 2)
      volume u v := fun u v ↦
    (((contDiff_tricomiPropagator ρ).continuous.comp
      (continuous_const.prodMk continuous_id)).pow 2).intervalIntegrable u v
  have hsplit : ρ ^ 2 * tricomiEnergyKernel t ρ =
      (ρ ^ 2 * ∫ s in (0 : ℝ)..a, (tricomiPropagator t s ρ) ^ 2) +
        (ρ ^ 2 * ∫ s in a..t, (tricomiPropagator t s ρ) ^ 2) := by
    rw [tricomiEnergyKernel_def,
      ← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 a) (hint_all a t), mul_add]
  set Ism := ρ ^ 2 * ∫ s in (0 : ℝ)..a, (tricomiPropagator t s ρ) ^ 2
  set Ibk := ρ ^ 2 * ∫ s in a..t, (tricomiPropagator t s ρ) ^ 2
  set J := ∫ s in a..t,
    (t * s) ^ (-(1 / 2 : ℝ)) * Real.sin (2 / 3 * ρ * (t ^ (3 / 2 : ℝ) - s ^ (3 / 2 : ℝ))) ^ 2
  have hIsm_nn : 0 ≤ Ism :=
    mul_nonneg (sq_nonneg ρ) (intervalIntegral.integral_nonneg ha_nn fun _ _ ↦ sq_nonneg _)
  have hIsm_le := small_interval_energy_bound ht hL_pos.le hρ hAiBi_const hAiBi_rpow
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsm_lt
  have hIsm_lt : |Ism| < ε / 4 := by
    rw [abs_of_nonneg hIsm_nn]; exact hIsm_le.trans_lt hsm_lt
  rw [Real.dist_eq] at hJ_lt ⊢
  have hE_le : |Ibk - J| ≤ bulkErrorBound L := bulk_error_integral_le ht hL1 hρ hsL
  rw [hsplit]
  calc
    |Ism + Ibk - 1| = |Ism + (Ibk - J) + (J - 1)| := by ring_nf
    _ ≤ |Ism| + |Ibk - J| + |J - 1| := by
        linarith [abs_add_le (Ism + (Ibk - J)) (J - 1), abs_add_le Ism (Ibk - J)]
    _ < ε / 4 + ε / 2 + ε / 4 := by linarith
    _ = ε := by ring

/-- High-frequency asymptotic $K_t(\rho) - \rho^{-2} = o(\rho^{-2})$ as $\rho \to +\infty$ for
fixed $t > 0$ (stated with `ρ ^ (-2 : ℝ)`). -/
theorem isLittleO_tricomiEnergyKernel_sub_inv_sq_atTop {t : ℝ} (ht : 0 < t) :
    (fun ρ : ℝ ↦ tricomiEnergyKernel t ρ - ρ ^ (-2 : ℝ)) =o[atTop]
      (fun ρ : ℝ ↦ ρ ^ (-2 : ℝ)) := by
  have htend : Tendsto (fun ρ : ℝ ↦ ρ ^ 2 * tricomiEnergyKernel t ρ - 1) atTop (𝓝 0) := by
    simpa using (tendsto_sq_mul_tricomiEnergyKernel_atTop ht).sub_const 1
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (Metric.tendsto_nhds.mp htend) c hc] with ρ hρ hclose
  rw [Real.dist_eq, sub_zero] at hclose
  have hrpow : ρ ^ (-2 : ℝ) = (ρ ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hρ.le, Real.rpow_natCast]
  have hfac : tricomiEnergyKernel t ρ - ρ ^ (-2 : ℝ) =
      (ρ ^ 2 * tricomiEnergyKernel t ρ - 1) * ρ ^ (-2 : ℝ) := by
    rw [hrpow]; field_simp [hρ.ne']
  rw [hfac, Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (ρ ^ (-2 : ℝ))]
  exact mul_le_mul_of_nonneg_right hclose.le (norm_nonneg _)

/-- High-frequency asymptotic $K_t(\rho) - 1 / \rho^2 = o(1 / \rho^2)$ as $\rho \to +\infty$ for
fixed $t > 0$. -/
theorem isLittleO_tricomiEnergyKernel_sub_one_div_sq_atTop {t : ℝ} (ht : 0 < t) :
    (fun ρ : ℝ ↦ tricomiEnergyKernel t ρ - 1 / ρ ^ 2) =o[atTop]
      (fun ρ : ℝ ↦ 1 / ρ ^ 2) := by
  refine (isLittleO_tricomiEnergyKernel_sub_inv_sq_atTop ht).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hρ.le, Real.rpow_natCast,
      one_div]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hρ.le, Real.rpow_natCast,
      one_div]

/-! ### 3. Small-lag spatial increment integral, correlation slope, and global linear bound -/

/-- Integrability of the singular cosine kernel `(1 - cos (ρ * h)) / ρ ^ 2` on `(0, ∞)` for every
`h : ℝ`. -/
theorem integrableOn_one_sub_cos_div_sq (h : ℝ) :
    IntegrableOn (fun ρ : ℝ ↦ (1 - Real.cos (ρ * h)) / ρ ^ 2) (Ioi 0) := by
  refine (TauCeti.integrableOn_rpow_neg_mul_one_sub_cos (q := 1) (t := h) zero_lt_one
    one_lt_two).congr_fun ?_ measurableSet_Ioi
  intro ρ hρ
  have hρ_pos : 0 < ρ := hρ
  dsimp only
  rw [show -((1 : ℝ) + 1) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hρ_pos.le,
    Real.rpow_natCast, mul_comm h ρ, div_eq_inv_mul]

/-- Exact singular half-line integral
$\int_0^{+\infty} \frac{1 - \cos(\rho h)}{\rho^2}\, d\rho = \frac{\pi}{2}|h|$ for all
$h \in \mathbb{R}$. -/
theorem integral_Ioi_one_sub_cos_div_sq (h : ℝ) :
    ∫ ρ in Ioi (0 : ℝ), (1 - Real.cos (ρ * h)) / ρ ^ 2 = Real.pi / 2 * |h| := by
  have htc := TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos (q := 1) zero_lt_one one_lt_two h
  have hcongr : (∫ ρ in Ioi (0 : ℝ), (1 - Real.cos (ρ * h)) / ρ ^ 2) =
      ∫ ρ in Ioi (0 : ℝ), ρ ^ (-((1 : ℝ) + 1)) * (1 - Real.cos (h * ρ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
    have hρ_pos : 0 < ρ := hρ
    rw [show -((1 : ℝ) + 1) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hρ_pos.le,
      Real.rpow_natCast, mul_comm h ρ, div_eq_inv_mul]
  rw [hcongr, htc, Real.rpow_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two,
    show Real.pi * 1 / 2 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  ring

/-- Integrability of `ρ ↦ cos (ρ * h) * tricomiEnergyKernel t ρ` on `(0, ∞)` for `t ≥ 0` and
`h : ℝ`. -/
theorem integrableOn_cos_mul_tricomiEnergyKernel {t : ℝ} (ht : 0 ≤ t) (h : ℝ) :
    IntegrableOn (fun ρ : ℝ ↦ Real.cos (ρ * h) * tricomiEnergyKernel t ρ) (Ioi 0) := by
  have hcont : ContinuousOn (fun ρ : ℝ ↦ Real.cos (ρ * h) * tricomiEnergyKernel t ρ) (Ioi 0) :=
    ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousOn).mul
      ((continuousOn_tricomiEnergyKernel t).mono Ioi_subset_Ici_self)
  refine (integrableOn_tricomiEnergyKernel ht).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tricomiEnergyKernel_nonneg ht ρ)]
  exact mul_le_of_le_one_left (tricomiEnergyKernel_nonneg ht ρ) (Real.abs_cos_le_one _)

/-- Integrability of `ρ ↦ (1 - cos (ρ * h)) * tricomiEnergyKernel t ρ` on `(0, ∞)` for `t ≥ 0` and
`h : ℝ`. -/
theorem integrableOn_one_sub_cos_mul_tricomiEnergyKernel {t : ℝ} (ht : 0 ≤ t) (h : ℝ) :
    IntegrableOn (fun ρ : ℝ ↦ (1 - Real.cos (ρ * h)) * tricomiEnergyKernel t ρ) (Ioi 0) := by
  have hsub := (integrableOn_tricomiEnergyKernel ht).sub
    (integrableOn_cos_mul_tricomiEnergyKernel ht h)
  exact hsub.congr_fun (fun ρ _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi

/-- Nonnegativity of the frequency-increment integral
`∫ ρ in (0, ∞), (1 - cos (ρ * h)) * tricomiEnergyKernel t ρ` for `t ≥ 0` and `h : ℝ`. -/
theorem integral_one_sub_cos_mul_tricomiEnergyKernel_nonneg {t : ℝ} (ht : 0 ≤ t) (h : ℝ) :
    0 ≤ ∫ ρ in Ioi (0 : ℝ), (1 - Real.cos (ρ * h)) * tricomiEnergyKernel t ρ :=
  setIntegral_nonneg measurableSet_Ioi fun ρ _ ↦
    mul_nonneg (by linarith [Real.cos_le_one (ρ * h)]) (tricomiEnergyKernel_nonneg ht ρ)

/-- Small-lag cusp asymptotic for the frequency-increment integral when $t > 0$:
$\int_0^{+\infty} (1 - \cos(\rho h)) K_t(\rho)\, d\rho - \frac{\pi}{2}|h| = o(|h|)$ as
$h \to 0$. -/
theorem isLittleO_integral_one_sub_cos_mul_tricomiEnergyKernel {t : ℝ} (ht : 0 < t) :
    (fun h : ℝ ↦
      (∫ ρ in Ioi (0 : ℝ), (1 - Real.cos (ρ * h)) * tricomiEnergyKernel t ρ) -
        Real.pi / 2 * |h|) =o[𝓝 0] (fun h : ℝ ↦ |h|) := by
  let Ktilde : ℝ → ℝ := fun ρ ↦ tricomiEnergyKernel t ρ - 1 / ρ ^ 2
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  have hε_pi : 0 < ε / Real.pi := div_pos hε Real.pi_pos
  have htail_o := (Asymptotics.isLittleO_iff.mp
    (isLittleO_tricomiEnergyKernel_sub_one_div_sq_atTop ht)) hε_pi
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℝ)).and htail_o)
  set ρ₀ := max R 1
  have hρ₀_pos : 0 < ρ₀ := zero_lt_one.trans_le (le_max_right _ _)
  have hKtilde_tail : ∀ ρ ≥ ρ₀, |Ktilde ρ| ≤ ε / Real.pi * (1 / ρ ^ 2) := fun ρ hρ ↦ by
    have ⟨_, hbd⟩ := hR ρ ((le_max_left R 1).trans hρ)
    simpa [Ktilde, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ρ ^ 2)] using hbd
  let B : ℝ → ℝ := fun ρ ↦ ρ ^ 2 * tricomiEnergyKernel t ρ + 1
  have hB_int : IntegrableOn B (Ioc 0 ρ₀) :=
    (((continuous_id.pow 2).continuousOn.mul
      ((continuousOn_tricomiEnergyKernel t).mono Icc_subset_Ici_self)).add
      continuousOn_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  set M₀ := ∫ ρ in Ioc 0 ρ₀, B ρ
  have hM₀_nn : 0 ≤ M₀ := setIntegral_nonneg measurableSet_Ioc fun ρ _ ↦ by
    dsimp [B]; have := tricomiEnergyKernel_nonneg ht.le ρ; positivity
  set δ := ε / (M₀ + 1)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hε (by positivity : 0 < M₀ + 1))] with h hh
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
  have hf₁ := integrableOn_one_sub_cos_mul_tricomiEnergyKernel ht.le h
  have hf₂ := integrableOn_one_sub_cos_div_sq h
  let fdiff : ℝ → ℝ := fun ρ ↦ (1 - Real.cos (ρ * h)) * Ktilde ρ
  have hfdiff_eq : ∀ ρ : ℝ, fdiff ρ =
      (1 - Real.cos (ρ * h)) * tricomiEnergyKernel t ρ - (1 - Real.cos (ρ * h)) / ρ ^ 2 :=
    fun ρ ↦ by dsimp [fdiff, Ktilde]; ring
  have hfdiff_int : IntegrableOn fdiff (Ioi 0) :=
    (hf₁.sub hf₂).congr_fun (fun ρ _ ↦ (hfdiff_eq ρ).symm) measurableSet_Ioi
  have hint_rew :
      (∫ ρ in Ioi (0 : ℝ), (1 - Real.cos (ρ * h)) * tricomiEnergyKernel t ρ) -
        Real.pi / 2 * |h| = ∫ ρ in Ioi (0 : ℝ), fdiff ρ := by
    rw [← integral_Ioi_one_sub_cos_div_sq h, ← integral_sub hf₁ hf₂]
    exact setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ (hfdiff_eq ρ).symm
  rw [hint_rew, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  have habs_int : IntegrableOn (fun ρ ↦ |fdiff ρ|) (Ioi 0) := hfdiff_int.abs
  have hsplit : (∫ ρ in Ioi (0 : ℝ), |fdiff ρ|) =
      (∫ ρ in Ioc 0 ρ₀, |fdiff ρ|) + ∫ ρ in Ioi ρ₀, |fdiff ρ| := by
    rw [← Ioc_union_Ioi_eq_Ioi hρ₀_pos.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (habs_int.mono_set Ioc_subset_Ioi_self) (habs_int.mono_set (Ioi_subset_Ioi hρ₀_pos.le))]
  have hlow_bd : ∫ ρ in Ioc 0 ρ₀, |fdiff ρ| ≤ (ε / 2) * |h| := by
    have hpt : ∀ ρ ∈ Ioc 0 ρ₀, |fdiff ρ| ≤ h ^ 2 / 2 * B ρ := fun ρ hρ ↦ by
      have hcos_nn : 0 ≤ 1 - Real.cos (ρ * h) := by linarith [Real.cos_le_one (ρ * h)]
      have hcos_sq : 1 - Real.cos (ρ * h) ≤ h ^ 2 / 2 * ρ ^ 2 := by
        linarith [Real.one_sub_sq_div_two_le_cos (x := ρ * h)]
      have hKt_le : |Ktilde ρ| ≤ tricomiEnergyKernel t ρ + 1 / ρ ^ 2 :=
        (abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg (tricomiEnergyKernel_nonneg ht.le ρ), abs_of_nonneg (by positivity)])
      dsimp [fdiff]; rw [abs_mul, abs_of_nonneg hcos_nn]
      exact (mul_le_mul hcos_sq hKt_le (abs_nonneg _) (by positivity)).trans_eq
        (by dsimp [B]; field_simp [hρ.1.ne'])
    have hint_low : ∫ ρ in Ioc 0 ρ₀, |fdiff ρ| ≤ h ^ 2 / 2 * M₀ :=
      (setIntegral_mono_on (habs_int.mono_set Ioc_subset_Ioi_self)
        (hB_int.const_mul (h ^ 2 / 2)) measurableSet_Ioc hpt).trans_eq (integral_const_mul _ _)
    have hM_div : M₀ / (M₀ + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    calc ∫ ρ in Ioc 0 ρ₀, |fdiff ρ| ≤ (|h| * M₀ / 2) * |h| := by
            have hsq : h ^ 2 / 2 * M₀ = (|h| * M₀ / 2) * |h| := by
              rw [← sq_abs]; ring
            exact hint_low.trans_eq hsq
      _ ≤ (δ * M₀ / 2) * |h| := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh.le hM₀_nn) two_pos.le)
            (abs_nonneg h)
      _ = (ε / 2 * (M₀ / (M₀ + 1))) * |h| := by dsimp [δ]; ring
      _ ≤ (ε / 2) * |h| := by
          simpa using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hM_div (half_pos hε).le) (abs_nonneg h)
  have hhigh_bd : ∫ ρ in Ioi ρ₀, |fdiff ρ| ≤ (ε / 2) * |h| := by
    have hpt : ∀ ρ ∈ Ioi ρ₀, |fdiff ρ| ≤ ε / Real.pi * ((1 - Real.cos (ρ * h)) / ρ ^ 2) :=
      fun ρ hρ ↦ by
        have hcos_nn : 0 ≤ 1 - Real.cos (ρ * h) := by linarith [Real.cos_le_one (ρ * h)]
        dsimp [fdiff]; rw [abs_mul, abs_of_nonneg hcos_nn]
        exact (mul_le_mul_of_nonneg_left (hKtilde_tail ρ hρ.le) hcos_nn).trans_eq (by ring)
    have hmono1 : ∫ ρ in Ioi ρ₀, |fdiff ρ| ≤
        ε / Real.pi * ∫ ρ in Ioi ρ₀, (1 - Real.cos (ρ * h)) / ρ ^ 2 := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (habs_int.mono_set (Ioi_subset_Ioi hρ₀_pos.le))
        ((hf₂.mono_set (Ioi_subset_Ioi hρ₀_pos.le)).const_mul (ε / Real.pi))
        measurableSet_Ioi hpt
    have hmono2 : ∫ ρ in Ioi ρ₀, (1 - Real.cos (ρ * h)) / ρ ^ 2 ≤
        ∫ ρ in Ioi (0 : ℝ), (1 - Real.cos (ρ * h)) / ρ ^ 2 :=
      setIntegral_mono_set hf₂
        (Eventually.of_forall fun ρ ↦ div_nonneg (by linarith [Real.cos_le_one (ρ * h)])
          (sq_nonneg ρ))
        (Eventually.of_forall fun _ hρ ↦ hρ₀_pos.trans hρ)
    calc ∫ ρ in Ioi ρ₀, |fdiff ρ|
        ≤ ε / Real.pi * ∫ ρ in Ioi (0 : ℝ), (1 - Real.cos (ρ * h)) / ρ ^ 2 :=
          hmono1.trans (mul_le_mul_of_nonneg_left hmono2 hε_pi.le)
      _ = (ε / 2) * |h| := by rw [integral_Ioi_one_sub_cos_div_sq]; field_simp [Real.pi_ne_zero]
  calc |∫ ρ in Ioi (0 : ℝ), fdiff ρ| ≤ ∫ ρ in Ioi (0 : ℝ), |fdiff ρ| :=
        abs_integral_le_integral_abs
    _ = (∫ ρ in Ioc 0 ρ₀, |fdiff ρ|) + ∫ ρ in Ioi ρ₀, |fdiff ρ| := hsplit
    _ ≤ (ε / 2) * |h| + (ε / 2) * |h| := add_le_add hlow_bd hhigh_bd
    _ = ε * |h| := by ring

/-- Spatial correlation cusp slope
$\alpha_t = \frac{\pi}{2 \int_0^{+\infty} K_t(\rho)\, d\rho}$ of the stationary spatial slice
$x \mapsto U(t, x)$ at time $t > 0$. -/
def tricomiSpatialSlope (t : ℝ) : ℝ :=
  Real.pi / (2 * ∫ ρ in Ioi (0 : ℝ), tricomiEnergyKernel t ρ)

/-- Definitional unfolding of `tricomiSpatialSlope`. -/
@[grind =]
theorem tricomiSpatialSlope_def (t : ℝ) :
    tricomiSpatialSlope t = Real.pi / (2 * ∫ ρ in Ioi (0 : ℝ), tricomiEnergyKernel t ρ) := by
  rfl

/-- Strict positivity of `tricomiSpatialSlope t` for every `t > 0`. -/
theorem tricomiSpatialSlope_pos {t : ℝ} (ht : 0 < t) :
    0 < tricomiSpatialSlope t :=
  div_pos Real.pi_pos (mul_pos two_pos (integral_Ioi_tricomiEnergyKernel_pos ht))

/-- Analytic frequency-space correlation ratio
$r_t(h) = \frac{\int_0^{+\infty} \cos(\rho |h|) K_t(\rho)\, d\rho}{\int_0^{+\infty} K_t(\rho)\,
d\rho}$ associated with the spatial slice at time $t$. -/
def tricomiSpatialCorr (t h : ℝ) : ℝ :=
  (∫ ρ in Ioi (0 : ℝ), Real.cos (ρ * |h|) * tricomiEnergyKernel t ρ) /
    ∫ ρ in Ioi (0 : ℝ), tricomiEnergyKernel t ρ

/-- Definitional unfolding of `tricomiSpatialCorr`. -/
@[grind =]
theorem tricomiSpatialCorr_def (t h : ℝ) :
    tricomiSpatialCorr t h =
      (∫ ρ in Ioi (0 : ℝ), Real.cos (ρ * |h|) * tricomiEnergyKernel t ρ) /
        ∫ ρ in Ioi (0 : ℝ), tricomiEnergyKernel t ρ := by
  rfl

/-- At zero spatial lag `h = 0`, `tricomiSpatialCorr t 0 = 1` for every `t > 0`. -/
@[simp]
theorem tricomiSpatialCorr_zero_right {t : ℝ} (ht : 0 < t) :
    tricomiSpatialCorr t 0 = 1 := by
  rw [tricomiSpatialCorr_def]
  simp only [abs_zero, mul_zero, Real.cos_zero, one_mul]
  exact div_self (integral_Ioi_tricomiEnergyKernel_pos ht).ne'

/-- Small-lag spatial correlation ratio expansion for fixed $t > 0$:
$\frac{\int_0^{+\infty} \cos(\rho |h|) K_t(\rho)\, d\rho}{\int_0^{+\infty} K_t(\rho)\, d\rho} -
(1 - \alpha_t |h|) = o(|h|)$ as $h \to 0$. -/
theorem isLittleO_tricomiSpatialCorr_sub {t : ℝ} (ht : 0 < t) :
    (fun h : ℝ ↦
      (∫ ρ in Ioi (0 : ℝ), Real.cos (ρ * |h|) * tricomiEnergyKernel t ρ) /
          (∫ ρ in Ioi (0 : ℝ), tricomiEnergyKernel t ρ) -
        (1 - tricomiSpatialSlope t * |h|)) =o[𝓝 0] (fun h : ℝ ↦ |h|) := by
  set IK := ∫ ρ in Ioi (0 : ℝ), tricomiEnergyKernel t ρ
  have hIK_ne : IK ≠ 0 := (integral_Ioi_tricomiEnergyKernel_pos ht).ne'
  have hscaled :=
    (isLittleO_integral_one_sub_cos_mul_tricomiEnergyKernel ht).const_mul_left (-IK⁻¹)
  refine hscaled.congr_left fun h ↦ ?_
  set Icos := ∫ ρ in Ioi (0 : ℝ), Real.cos (ρ * h) * tricomiEnergyKernel t ρ
  have hcos_abs : (∫ ρ in Ioi (0 : ℝ), Real.cos (ρ * |h|) * tricomiEnergyKernel t ρ) = Icos := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
    have hρ_pos : 0 < ρ := hρ
    rw [← abs_of_pos hρ_pos, ← abs_mul, Real.cos_abs, abs_of_pos hρ_pos]
  have hdiff :
      (∫ ρ in Ioi (0 : ℝ), (1 - Real.cos (ρ * h)) * tricomiEnergyKernel t ρ) = IK - Icos := by
    dsimp [IK, Icos]
    rw [← integral_sub (integrableOn_tricomiEnergyKernel ht.le)
      (integrableOn_cos_mul_tricomiEnergyKernel ht.le h)]
    exact setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ by ring
  rw [hcos_abs, hdiff, tricomiSpatialSlope_def]
  change -IK⁻¹ * (IK - Icos - Real.pi / 2 * |h|) = Icos / IK - (1 - Real.pi / (2 * IK) * |h|)
  field_simp [hIK_ne]
  ring

/-- Small-lag expansion stated directly in terms of `tricomiSpatialCorr t`:
`tricomiSpatialCorr t h - (1 - tricomiSpatialSlope t * |h|) = o(|h|)` as `h → 0` for `t > 0`. -/
theorem isLittleO_tricomiSpatialCorr {t : ℝ} (ht : 0 < t) :
    (fun h : ℝ ↦ tricomiSpatialCorr t h - (1 - tricomiSpatialSlope t * |h|)) =o[𝓝 0]
      (fun h : ℝ ↦ |h|) := by
  simpa only [tricomiSpatialCorr_def] using isLittleO_tricomiSpatialCorr_sub ht

/-- Global linear bound in `|h|` on the spatial frequency-increment integral for all `t ≥ 0`:
there exists `C ≥ 0` such that
`∫ ρ in (0, ∞), (1 - cos (ρ * h)) * tricomiEnergyKernel t ρ ≤ C * |h|` for every `h : ℝ`. -/
theorem exists_integral_one_sub_cos_mul_tricomiEnergyKernel_le {t : ℝ} (ht : 0 ≤ t) :
    ∃ C ≥ 0, ∀ h : ℝ,
      ∫ ρ in Ioi (0 : ℝ), (1 - Real.cos (ρ * h)) * tricomiEnergyKernel t ρ ≤ C * |h| := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · refine ⟨0, le_rfl, fun h ↦ ?_⟩
    simp [tricomiEnergyKernel_zero_left]
  · have hnear := (isLittleO_integral_one_sub_cos_mul_tricomiEnergyKernel ht_pos).bound zero_lt_one
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnear
    set IK := ∫ ρ in Ioi (0 : ℝ), tricomiEnergyKernel t ρ
    have hIK_pos : 0 < IK := integral_Ioi_tricomiEnergyKernel_pos ht_pos
    set C := max (Real.pi / 2 + 1) (2 * IK / δ)
    have hC_nn : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
    refine ⟨C, hC_nn, fun h ↦ ?_⟩
    by_cases hh : |h| < δ
    · have hb := hδ (by simpa [Real.dist_eq] using hh)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, one_mul] at hb
      have h1 : ∫ ρ in Ioi (0 : ℝ), (1 - Real.cos (ρ * h)) * tricomiEnergyKernel t ρ ≤
          (Real.pi / 2 + 1) * |h| := by
        linarith [(abs_le.mp hb).2]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg h))
    · push Not at hh
      have h2IK : ∫ ρ in Ioi (0 : ℝ), (1 - Real.cos (ρ * h)) * tricomiEnergyKernel t ρ ≤
          2 * IK := by
        have h1 := integrableOn_one_sub_cos_mul_tricomiEnergyKernel ht_pos.le h
        have h2 := (integrableOn_tricomiEnergyKernel ht_pos.le).const_mul 2
        calc
          ∫ ρ in Ioi (0 : ℝ), (1 - Real.cos (ρ * h)) * tricomiEnergyKernel t ρ
            ≤ ∫ ρ in Ioi (0 : ℝ), 2 * tricomiEnergyKernel t ρ := by
              refine setIntegral_mono_on h1 h2 measurableSet_Ioi fun ρ _ ↦ ?_
              exact mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos (ρ * h)])
                (tricomiEnergyKernel_nonneg ht_pos.le ρ)
          _ = 2 * IK := integral_const_mul 2 _
      have hdiv : 2 * IK ≤ (2 * IK / δ) * |h| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]
        exact mul_le_mul_of_nonneg_left hh (by positivity)
      exact (h2IK.trans hdiv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg h))

end Papers.arxiv_2606_04950

end
