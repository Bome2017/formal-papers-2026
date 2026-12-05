module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaushlendra Pandey, Nithin V Sabu, Abhishek
   K. Gupta, "Modeling and Analysis of Sensing Assisted UAV Networks for Urban Vehicular
   Communications", arXiv:2606.28940 (v1), https://arxiv.org/abs/2606.28940. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_28940/README.md.
-/

public import Papers.arxiv_2606_28940.ChordGeometry
public import TauCeti.Probability.GeneratingFunction

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Sector Vehicle Count Probability Generating Function (Theorem 3 & Appendix C)

This module formalizes Theorem 3 and Appendix C of `arXiv:2606.28940v1`
(see `ActivationAnalysis.lean` for Corollaries 3.5–3.6 and Remark 4):

1. **Theorem 3 & Appendix C (sector PGF)**:
   definitions `sectorPGFExponent`, `horizSectorPGF`, `vertSectorPGF`, and `sectorVehiclePGF`,
   the Poisson road-count deconditioning identities `hasSum_poisson_deconditioned_pgf` and
   `hasSum_poisson_deconditioned_symm_pgf`, exact LoS-thinned Cox directing measure evaluations
   `mplpLosIntensity`, and the genuine stochastic Cox process theorem `pgf_sectorVehicleCount_eq`
   proving $\mathcal{P}_{N(r_{\mathrm{s}})}(s) = \exp(g_\gamma(s, r_{\mathrm{s}}))$ for all
   $|s| \le 1$ on `IsCoxProcess`, inhabited by `exists_sectorVehicleCount_realization`.

## Main declarations

- `Papers.arxiv_2606_28940.sectorPGFExponent`,
  `Papers.arxiv_2606_28940.horizSectorPGF`, `Papers.arxiv_2606_28940.vertSectorPGF`,
  `Papers.arxiv_2606_28940.sectorVehiclePGF`,
  `Papers.arxiv_2606_28940.sectorVehiclePGF_eq_mul_horiz_vert`:
  Theorem 3 closed-form sector PGF and horizontal/vertical factorization.
- `Papers.arxiv_2606_28940.hasSum_poisson_deconditioned_pgf`,
  `Papers.arxiv_2606_28940.hasSum_poisson_deconditioned_symm_pgf`:
  Appendix C Poisson road-count deconditioning identities.
- `Papers.arxiv_2606_28940.mplpLosIntensity`,
  `Papers.arxiv_2606_28940.mplpLosIntensity_cartesianSectorRegion`,
  `Papers.arxiv_2606_28940.integral_exp_setLIntegral_mul_sub_one`,
  `Papers.arxiv_2606_28940.integral_exp_setLIntegral_symm_mul_sub_one`,
  `Papers.arxiv_2606_28940.pgf_cox_sum_two_eq`,
  `Papers.arxiv_2606_28940.pgf_sectorVehicleCount_eq`,
  `Papers.arxiv_2606_28940.exists_sectorVehicleCount_realization`:
  genuine stochastic LoS-thinned Cox process PGF derivation and canonical inhabitation.

## Source correspondence

- `uav_isac_f.tex` (`arXiv:2606.28940v1`):
  Section III, lines 818–869 (Theorem 3, eqs. (30)–(35)), and Appendix C (`\label{proofthmpmf}`,
  lines 1859–1897).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2606_28940

/-! ### Sector PGF exponent and Poisson road-count deconditioning -/

/-- PGF exponent $g_\gamma(s, r_{\mathrm{s}})$ of the sensing load $N(r_{\mathrm{s}})$ in a single
angular sector of beamwidth $\gamma \in (0, \pi)$:
$$g_\gamma(s, r_{\mathrm{s}}) = \lambda_\ell \left[
  2 \int_0^{r_{\mathrm{s}}\sin(\gamma/2)} \left(\exp(\Lambda_{\mathrm{h}}(\rho)(s - 1)) - 1\right)
    \mathrm{d}\rho +
  \int_0^{r_{\mathrm{s}}} \left(\exp(\Lambda_{\mathrm{v}}(\rho)(s - 1)) - 1\right)
    \mathrm{d}\rho \right].$$ -/
def sectorPGFExponent (a b H rs γ lamL lamV s : ℝ) : ℝ :=
  lamL *
    (2 * (∫ ρ in (0 : ℝ)..(rs * Real.sin (γ / 2)),
        (Real.exp (horizChordIntensity a b H rs γ lamV ρ * (s - 1)) - 1)) +
      (∫ ρ in (0 : ℝ)..rs,
        (Real.exp (vertChordIntensity a b H rs γ lamV ρ * (s - 1)) - 1)))

/-- Defining equation for `sectorPGFExponent`. -/
theorem sectorPGFExponent_def (a b H rs γ lamL lamV s : ℝ) :
    sectorPGFExponent a b H rs γ lamL lamV s =
      lamL *
        (2 * (∫ ρ in (0 : ℝ)..(rs * Real.sin (γ / 2)),
            (Real.exp (horizChordIntensity a b H rs γ lamV ρ * (s - 1)) - 1)) +
          (∫ ρ in (0 : ℝ)..rs,
            (Real.exp (vertChordIntensity a b H rs γ lamV ρ * (s - 1)) - 1))) := (rfl)

/-- At $s = 1$, the sector PGF exponent vanishes. -/
@[simp, grind =]
theorem sectorPGFExponent_one (a b H rs γ lamL lamV : ℝ) :
    sectorPGFExponent a b H rs γ lamL lamV 1 = 0 := by
  simp [sectorPGFExponent_def]

/-- Horizontal-road contribution $\mathcal{P}_{N_{\mathrm{h}}(r_{\mathrm{s}})}(s)$ to the
sector PGF. -/
def horizSectorPGF (a b H rs γ lamL lamV s : ℝ) : ℝ :=
  Real.exp (lamL * (2 * (∫ ρ in (0 : ℝ)..(rs * Real.sin (γ / 2)),
    (Real.exp (horizChordIntensity a b H rs γ lamV ρ * (s - 1)) - 1))))

/-- Defining equation for `horizSectorPGF`. -/
theorem horizSectorPGF_def (a b H rs γ lamL lamV s : ℝ) :
    horizSectorPGF a b H rs γ lamL lamV s =
      Real.exp (lamL * (2 * (∫ ρ in (0 : ℝ)..(rs * Real.sin (γ / 2)),
        (Real.exp (horizChordIntensity a b H rs γ lamV ρ * (s - 1)) - 1)))) := (rfl)

/-- Vertical-road contribution $\mathcal{P}_{N_{\mathrm{v}}(r_{\mathrm{s}})}(s)$ to the
sector PGF. -/
def vertSectorPGF (a b H rs γ lamL lamV s : ℝ) : ℝ :=
  Real.exp (lamL * (∫ ρ in (0 : ℝ)..rs,
    (Real.exp (vertChordIntensity a b H rs γ lamV ρ * (s - 1)) - 1)))

/-- Defining equation for `vertSectorPGF`. -/
theorem vertSectorPGF_def (a b H rs γ lamL lamV s : ℝ) :
    vertSectorPGF a b H rs γ lamL lamV s =
      Real.exp (lamL * (∫ ρ in (0 : ℝ)..rs,
        (Real.exp (vertChordIntensity a b H rs γ lamV ρ * (s - 1)) - 1))) := (rfl)

/-- Sector vehicle count probability generating function
$\mathcal{P}_{N(r_{\mathrm{s}})}(s) = \exp(g_\gamma(s, r_{\mathrm{s}}))$. -/
def sectorVehiclePGF (a b H rs γ lamL lamV s : ℝ) : ℝ :=
  Real.exp (sectorPGFExponent a b H rs γ lamL lamV s)

/-- Defining equation for `sectorVehiclePGF`. -/
theorem sectorVehiclePGF_def (a b H rs γ lamL lamV s : ℝ) :
    sectorVehiclePGF a b H rs γ lamL lamV s =
      Real.exp (sectorPGFExponent a b H rs γ lamL lamV s) := (rfl)

/-- Product factorization of the sector PGF into independent horizontal-road and vertical-road
components. -/
theorem sectorVehiclePGF_eq_mul_horiz_vert (a b H rs γ lamL lamV s : ℝ) :
    sectorVehiclePGF a b H rs γ lamL lamV s =
      horizSectorPGF a b H rs γ lamL lamV s * vertSectorPGF a b H rs γ lamL lamV s := by
  rw [sectorVehiclePGF_def, sectorPGFExponent_def, horizSectorPGF_def, vertSectorPGF_def,
    mul_add, Real.exp_add]

/-- At $s = 1$, `sectorVehiclePGF` equals $1$. -/
@[simp, grind =]
theorem sectorVehiclePGF_one (a b H rs γ lamL lamV : ℝ) :
    sectorVehiclePGF a b H rs γ lamL lamV 1 = 1 := by
  simp [sectorVehiclePGF_def]

/-- `sectorVehiclePGF` is strictly positive everywhere. -/
theorem sectorVehiclePGF_pos (a b H rs γ lamL lamV s : ℝ) :
    0 < sectorVehiclePGF a b H rs γ lamL lamV s :=
  Real.exp_pos _

/-- Poisson road-count deconditioning identity:
for any road density $\lambda_\ell \in \mathbb{R}$, positive span $L > 0$, and integrable
per-road PGF $f : \mathbb{R} \to \mathbb{R}$ on $[0, L]$, deconditioning the $n$-fold conditional
PGF $\left(\frac{1}{L} \int_0^L f(\rho)\,\mathrm{d}\rho\right)^n$ against the Poisson road-count
PMF $\frac{e^{-\lambda_\ell L} (\lambda_\ell L)^n}{n!}$ yields
$\exp\!\left(\lambda_\ell \int_0^L (f(\rho) - 1)\,\mathrm{d}\rho\right)$. -/
theorem hasSum_poisson_deconditioned_pgf {lamL L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 L) :
    HasSum
      (fun n : ℕ ↦
        (Real.exp (-(lamL * L)) * (lamL * L) ^ n / (n ! : ℝ)) *
          ((1 / L) * ∫ ρ in (0 : ℝ)..L, f ρ) ^ n)
      (Real.exp (lamL * ∫ ρ in (0 : ℝ)..L, (f ρ - 1))) := by
  set I : ℝ := ∫ ρ in (0 : ℝ)..L, f ρ
  have hexp : HasSum (fun n : ℕ ↦ ((lamL * I) ^ n / (n ! : ℝ))) (Real.exp (lamL * I)) := by
    have hns := NormedSpace.expSeries_div_hasSum_exp (lamL * I)
    rw [← Real.exp_eq_exp_ℝ] at hns
    exact hns
  have hmul := hexp.mul_left (Real.exp (-(lamL * L)))
  have hpow (n : ℕ) :
      Real.exp (-(lamL * L)) * ((lamL * I) ^ n / (n ! : ℝ)) =
        (Real.exp (-(lamL * L)) * (lamL * L) ^ n / (n ! : ℝ)) * ((1 / L) * I) ^ n := by
    have hL0 : L ≠ 0 := hL.ne'
    have hpow_eq : (lamL * I) ^ n = (lamL * L) ^ n * ((1 / L) * I) ^ n := by
      rw [← mul_pow]
      congr 1
      field_simp [hL0]
    rw [hpow_eq]
    ring
  have hrhs : Real.exp (-(lamL * L)) * Real.exp (lamL * I) =
      Real.exp (lamL * ∫ ρ in (0 : ℝ)..L, (f ρ - 1)) := by
    rw [← Real.exp_add, intervalIntegral.integral_sub hf intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    congr 1
    ring
  rw [hrhs] at hmul
  exact hmul.congr_fun fun n ↦ (hpow n).symm

/-- Symmetric two-sided $[-L, L]$ Poisson road-count deconditioning identity for horizontal roads
with even chord intensity `f (-ρ) = f ρ`. -/
theorem hasSum_poisson_deconditioned_symm_pgf {lamL L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-L) L) (heven : ∀ ρ, f (-ρ) = f ρ) :
    HasSum
      (fun n : ℕ ↦
        (Real.exp (-(2 * lamL * L)) * (2 * lamL * L) ^ n / (n ! : ℝ)) *
          ((1 / (2 * L)) * ∫ ρ in (-L)..L, f ρ) ^ n)
      (Real.exp (2 * lamL * ∫ ρ in (0 : ℝ)..L, (f ρ - 1))) := by
  have h0L : IntervalIntegrable f volume 0 L := hf.mono_set (by
    rw [uIcc_of_le (by linarith : -L ≤ L), uIcc_of_le hL.le]
    exact fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
  have hL0 : IntervalIntegrable f volume (-L) 0 := hf.mono_set (by
    rw [uIcc_of_le (by linarith : -L ≤ L), uIcc_of_le (by linarith : -L ≤ 0)]
    exact fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩)
  have hsplit : (∫ ρ in (-L)..L, f ρ) = 2 * ∫ ρ in (0 : ℝ)..L, f ρ := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals hL0 h0L
    have hcomp := intervalIntegral.integral_comp_neg f (a := -L) (b := 0)
    simp only [neg_neg, neg_zero] at hcomp
    have hfun : (fun x ↦ f (-x)) = f := funext heven
    rw [hfun] at hcomp
    linarith
  have h := hasSum_poisson_deconditioned_pgf (lamL := 2 * lamL) hL h0L
  refine h.congr_fun fun n ↦ ?_
  have hL0' : L ≠ 0 := hL.ne'
  have havg : (1 / L) * ∫ ρ in (0 : ℝ)..L, f ρ = (1 / (2 * L)) * ∫ ρ in (-L)..L, f ρ := by
    rw [hsplit]
    field_simp [hL0']
  rw [havg]

/-! ### Cox-process directing intensity and Laplace functional bridges -/

/-- PGF of any probability `mixedPoissonMeasure ρ` at `|s| ≤ 1` equals the exponential
expectation `∫ x : ℝ≥0, Real.exp ((x : ℝ) * (s - 1)) ∂ρ` (extending
`TauCeti.Probability.pgf_mixedPoissonMeasure` from `0 ≤ s` to all `|s| ≤ 1`). -/
theorem pgf_mixedPoissonMeasure_of_abs_le_one {ρ : Measure ℝ≥0} [IsProbabilityMeasure ρ]
    {s : ℝ} (hs : |s| ≤ 1) :
    TauCeti.Probability.pgf id (TauCeti.Probability.mixedPoissonMeasure ρ) s =
      ∫ x : ℝ≥0, Real.exp ((x : ℝ) * (s - 1)) ∂ρ := by
  have hint : Integrable (fun k : ℕ ↦ s ^ k) (TauCeti.Probability.mixedPoissonMeasure ρ) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun k ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg s) hs
  rw [TauCeti.Probability.pgf_def]
  simp only [id_eq]
  rw [TauCeti.Probability.mixedPoissonMeasure_def]
  rw [TauCeti.Probability.mixedPoissonMeasure_def] at hint
  rw [Measure.integral_bind TauCeti.Probability.measurable_poissonMeasure.aemeasurable hint]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simpa [TauCeti.Probability.pgf_def] using TauCeti.Probability.pgf_poissonMeasure x s

/-- LoS-thinned directing random intensity measure of detectable vehicles on $\mathbb{R}^2$
conditioned on horizontal roads $\xi_{\mathrm{h}}$ and vertical roads $\xi_{\mathrm{v}}$. -/
def mplpLosIntensity (a b H : ℝ) (lamV : ℝ≥0) (ξh ξv : Measure ℝ) : Measure (ℝ × ℝ) :=
  (mplpVehicleIntensity lamV ξh ξv).withDensity
    fun z ↦ ENNReal.ofReal (losProb a b (√(z.1 ^ 2 + z.2 ^ 2)) H)

/-- Defining equation for `mplpLosIntensity`. -/
theorem mplpLosIntensity_def (a b H : ℝ) (lamV : ℝ≥0) (ξh ξv : Measure ℝ) :
    mplpLosIntensity a b H lamV ξh ξv =
      (mplpVehicleIntensity lamV ξh ξv).withDensity
        fun z ↦ ENNReal.ofReal (losProb a b (√(z.1 ^ 2 + z.2 ^ 2)) H) := (rfl)

/-- Measurability of `mplpLosIntensity a b H lamV (Φh ω) (Φv ω)` for measurable road processes. -/
theorem measurable_mplpLosIntensity {Ω : Type*} [MeasurableSpace Ω] (a b H : ℝ) (lamV : ℝ≥0)
    {Φh Φv : Ω → Measure ℝ} (hΦh : Measurable Φh) (hΦv : Measurable Φv) :
    Measurable fun ω ↦ mplpLosIntensity a b H lamV (Φh ω) (Φv ω) := by
  let p : ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (losProb a b (√(z.1 ^ 2 + z.2 ^ 2)) H)
  have hp : Measurable p := ENNReal.measurable_ofReal.comp (measurable_losProb_euclid a b H)
  have hΛ : Measurable fun ω ↦ mplpVehicleIntensity lamV (Φh ω) (Φv ω) := by
    simp_rw [mplpVehicleIntensity_def]
    exact ((measurable_mplpHorizIntensity lamV).comp hΦh).add
      ((measurable_mplpVertIntensity lamV).comp hΦv)
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hs_eq : (fun ω ↦ mplpLosIntensity a b H lamV (Φh ω) (Φv ω) s) =
      fun ω ↦ ∫⁻ z, s.indicator p z ∂mplpVehicleIntensity lamV (Φh ω) (Φv ω) := by
    ext ω
    rw [mplpLosIntensity_def, withDensity_apply _ hs, ← lintegral_indicator hs]
  rw [hs_eq]
  exact (Measure.measurable_lintegral (hp.indicator hs)).comp hΛ

private lemma lintegral_ofReal_interval_eq {f : ℝ → ℝ} {a0 b0 : ℝ} (hab : a0 ≤ b0)
    (hint : IntegrableOn f (Icc a0 b0) volume)
    (hf_nn : ∀ x, a0 ≤ x → x ≤ b0 → 0 ≤ f x) :
    ∫⁻ x, (if a0 ≤ x ∧ x ≤ b0 then ENNReal.ofReal (f x) else 0) =
      ENNReal.ofReal (∫ x in a0..b0, f x) := by
  have h_eq_ind : (fun x ↦ if a0 ≤ x ∧ x ≤ b0 then ENNReal.ofReal (f x) else 0) =
      (Icc a0 b0).indicator (fun x ↦ ENNReal.ofReal (f x)) := by
    ext x
    simp [indicator, mem_Icc]
  have h_set_nn : 0 ≤ᵐ[volume.restrict (Icc a0 b0)] f :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ hf_nn x hx.1 hx.2
  rw [h_eq_ind, lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hint h_set_nn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

/-- Exact evaluation of `mplpLosIntensity` on the sector region `cartesianSectorRegion rs γ`:
the total expected number of LoS-detectable vehicles separates into horizontal-road and
vertical-road integrals of `horizChordIntensity` and `vertChordIntensity`. -/
theorem mplpLosIntensity_cartesianSectorRegion {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) (lamV : ℝ≥0)
    {rs γ : ℝ} (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (ξh ξv : Measure ℝ) :
    mplpLosIntensity a b H lamV ξh ξv (cartesianSectorRegion rs γ) =
      (∫⁻ ρ in Icc (-(rs * Real.sin (γ / 2))) (rs * Real.sin (γ / 2)),
          ENNReal.ofReal (horizChordIntensity a b H rs γ (lamV : ℝ) ρ) ∂ξh) +
        (∫⁻ ρ in Icc 0 rs,
          ENNReal.ofReal (vertChordIntensity a b H rs γ (lamV : ℝ) ρ) ∂ξv) := by
  let K : Set (ℝ × ℝ) := cartesianSectorRegion rs γ
  have hK : MeasurableSet K := measurableSet_cartesianSectorRegion rs γ
  let p : ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (losProb a b (√(z.1 ^ 2 + z.2 ^ 2)) H)
  have hp : Measurable p := ENNReal.measurable_ofReal.comp (measurable_losProb_euclid a b H)
  have hp_ind : Measurable (K.indicator p) := hp.indicator hK
  rw [mplpLosIntensity_def, withDensity_apply _ hK, mplpVehicleIntensity_def,
    Measure.restrict_add, lintegral_add_measure, ← lintegral_indicator hK,
    ← lintegral_indicator hK, lintegral_mplpHorizIntensity lamV ξh hp_ind,
    lintegral_mplpVertIntensity lamV ξv hp_ind]
  have hsin_le : Real.sin (γ / 2) ≤ 1 := Real.sin_le_one _
  have hHoriz :
      (∫⁻ ρ, ∫⁻ x, (lamV : ℝ≥0∞) * K.indicator p (x, ρ) ∂volume ∂ξh) =
        ∫⁻ ρ in Icc (-(rs * Real.sin (γ / 2))) (rs * Real.sin (γ / 2)),
          ENNReal.ofReal (horizChordIntensity a b H rs γ (lamV : ℝ) ρ) ∂ξh := by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun ρ ↦ ?_
    by_cases hρ : |ρ| ≤ rs * Real.sin (γ / 2)
    · have hρ_mem : ρ ∈ Icc (-(rs * Real.sin (γ / 2))) (rs * Real.sin (γ / 2)) := abs_le.mp hρ
      have hρ_rs : |ρ| ≤ rs := hρ.trans (mul_le_of_le_one_right hrs hsin_le)
      have hlen : |ρ| * (Real.cos (γ / 2) / Real.sin (γ / 2)) ≤ √(rs ^ 2 - ρ ^ 2) := by
        simpa [horizChordLength_def, sub_nonneg] using horizChordLength_nonneg hrs hγ0 hγπ hρ
      have hint : IntegrableOn (fun x : ℝ ↦ (lamV : ℝ) * losProb a b (√(x ^ 2 + ρ ^ 2)) H)
          (Icc (|ρ| * (Real.cos (γ / 2) / Real.sin (γ / 2))) (√(rs ^ 2 - ρ ^ 2))) volume := by
        rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hlen]
        exact intervalIntegrable_lamV_mul_losProb ha b H (lamV : ℝ) ρ _ _
      have h_eq : (fun x ↦ (lamV : ℝ≥0∞) * K.indicator p (x, ρ)) =
          fun x ↦ if |ρ| * (Real.cos (γ / 2) / Real.sin (γ / 2)) ≤ x ∧ x ≤ √(rs ^ 2 - ρ ^ 2)
            then ENNReal.ofReal ((lamV : ℝ) * losProb a b (√(x ^ 2 + ρ ^ 2)) H) else 0 := by
        ext x
        have hmem := mem_cartesianSectorRegion_horiz_iff hrs hγ0 hγπ hρ_rs (x := x)
        rw [horizChordInterval_def, mem_Icc] at hmem
        by_cases hx : |ρ| * (Real.cos (γ / 2) / Real.sin (γ / 2)) ≤ x ∧ x ≤ √(rs ^ 2 - ρ ^ 2)
        · have hxK : (x, ρ) ∈ K := hmem.mpr hx
          simp only [hx, and_self, ↓reduceIte, indicator_of_mem hxK]
          simp only [p, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (NNReal.coe_nonneg lamV)]
        · have hxK : (x, ρ) ∉ K := fun h ↦ hx (hmem.mp h)
          simp only [hx, ite_false, indicator_of_notMem hxK, mul_zero]
      rw [h_eq, lintegral_ofReal_interval_eq hlen hint
        (fun x _ _ ↦ mul_nonneg lamV.coe_nonneg (losProb_pos ha b _ H).le),
        indicator_of_mem hρ_mem, horizChordIntensity_def]
    · have hρ_not : ρ ∉ Icc (-(rs * Real.sin (γ / 2))) (rs * Real.sin (γ / 2)) := by
        simpa [mem_Icc, ← abs_le] using hρ
      rw [indicator_of_notMem hρ_not]
      have h0 : ∀ x, (lamV : ℝ≥0∞) * K.indicator p (x, ρ) = 0 := fun x ↦ by
        have hxK : (x, ρ) ∉ K := fun hx ↦
          hρ (abs_le_mul_sin_of_mem_cartesianSectorRegion hrs hγ0 hγπ hx)
        simp [hxK]
      simp [h0]
  have htan : 0 < Real.tan (γ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hVert :
      (∫⁻ ρ, ∫⁻ y, (lamV : ℝ≥0∞) * K.indicator p (ρ, y) ∂volume ∂ξv) =
        ∫⁻ ρ in Icc 0 rs, ENNReal.ofReal (vertChordIntensity a b H rs γ (lamV : ℝ) ρ) ∂ξv := by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun ρ ↦ ?_
    by_cases hρ : ρ ∈ Icc 0 rs
    · have hhalf_nn : 0 ≤ vertChordHalfLength rs γ ρ := by
        rw [vertChordHalfLength_def]
        exact le_min (Real.sqrt_nonneg _) (mul_nonneg hρ.1 htan.le)
      have hlen : -vertChordHalfLength rs γ ρ ≤ vertChordHalfLength rs γ ρ := by linarith
      have hint : IntegrableOn (fun y : ℝ ↦ (lamV : ℝ) * losProb a b (√(ρ ^ 2 + y ^ 2)) H)
          (Icc (-vertChordHalfLength rs γ ρ) (vertChordHalfLength rs γ ρ)) volume := by
        rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hlen]
        have hswap : (fun y : ℝ ↦ (lamV : ℝ) * losProb a b (√(ρ ^ 2 + y ^ 2)) H) =
            fun y ↦ (lamV : ℝ) * losProb a b (√(y ^ 2 + ρ ^ 2)) H := by
          ext y; simp only [add_comm]
        rw [hswap]
        exact intervalIntegrable_lamV_mul_losProb ha b H (lamV : ℝ) ρ _ _
      have h_eq : (fun y ↦ (lamV : ℝ≥0∞) * K.indicator p (ρ, y)) =
          fun y ↦ if -vertChordHalfLength rs γ ρ ≤ y ∧ y ≤ vertChordHalfLength rs γ ρ
            then ENNReal.ofReal ((lamV : ℝ) * losProb a b (√(ρ ^ 2 + y ^ 2)) H) else 0 := by
        ext y
        have hmem := mem_cartesianSectorRegion_vert_iff hrs (γ := γ) (ρ := ρ) (y := y)
        rw [vertChordInterval_def, mem_Icc] at hmem
        by_cases hy : -vertChordHalfLength rs γ ρ ≤ y ∧ y ≤ vertChordHalfLength rs γ ρ
        · have hyK : (ρ, y) ∈ K := hmem.mpr ⟨hρ.1, hρ.2, hy⟩
          simp only [hy, and_self, ↓reduceIte, indicator_of_mem hyK]
          simp only [p, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (NNReal.coe_nonneg lamV)]
        · have hyK : (ρ, y) ∉ K := fun h ↦ hy (hmem.mp h).2.2
          simp only [hy, ite_false, indicator_of_notMem hyK, mul_zero]
      rw [h_eq, lintegral_ofReal_interval_eq hlen hint
        (fun y _ _ ↦ mul_nonneg lamV.coe_nonneg (losProb_pos ha b _ H).le),
        indicator_of_mem hρ, vertChordIntensity_def]
    · rw [indicator_of_notMem hρ]
      have h0 : ∀ y, (lamV : ℝ≥0∞) * K.indicator p (ρ, y) = 0 := fun y ↦ by
        have hyK : (ρ, y) ∉ K := fun hy ↦ by
          have := (mem_cartesianSectorRegion_vert_iff hrs).mp hy
          exact hρ ⟨this.1, this.2.1⟩
        simp [hyK]
      simp [h0]
  rw [hHoriz, hVert]

-- See `ActivationAnalysis.lean` for Corollaries 3.5-3.6 and Remark 4 (full-scan disk PGF,
-- UAV idle/activation probabilities, and high-density asymptotics).

/-- On any bounded interval `[a0, b0]`, the Poisson-weighted integral of a bounded nonnegative
measurable function `g` is finite almost surely. -/
theorem ae_setLIntegral_ofReal_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → Measure ℝ} {lamL : ℝ≥0}
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure P Φ ((lamL : ℝ≥0∞) • volume))
    {a0 b0 : ℝ} {g : ℝ → ℝ} {M : ℝ} (hg_bnd : ∀ ρ ∈ Icc a0 b0, g ρ ≤ M) :
    ∀ᵐ ω ∂P, (∫⁻ ρ in Icc a0 b0, ENNReal.ofReal (g ρ) ∂(Φ ω)) < ∞ := by
  have hfin : ((lamL : ℝ≥0∞) • (volume : Measure ℝ)) (Icc a0 b0) < ∞ := by
    rw [smul_apply, smul_eq_mul, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  filter_upwards [hΦ.ae_lt_top measurableSet_Icc hfin] with ω hω
  calc ∫⁻ ρ in Icc a0 b0, ENNReal.ofReal (g ρ) ∂(Φ ω)
      ≤ ∫⁻ _ in Icc a0 b0, ENNReal.ofReal M ∂(Φ ω) := by
        refine setLIntegral_mono' measurableSet_Icc fun ρ hρ ↦ ?_
        exact ENNReal.ofReal_le_ofReal (hg_bnd ρ hρ)
    _ = ENNReal.ofReal M * Φ ω (Icc a0 b0) := setLIntegral_const (Icc a0 b0) (ENNReal.ofReal M)
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω

private lemma ennreal_expNeg_ofReal {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.expNeg (ENNReal.ofReal x) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x)) := by
  have hcoe : ENNReal.ofReal x = ((Real.toNNReal x : ℝ≥0) : ℝ≥0∞) := rfl
  rw [hcoe, ENNReal.expNeg_coe]
  simp [ENNReal.ofReal, max_eq_left hx]

/-- Interval Poisson-exponential Laplace expectation for nonnegative bounded `g` on `[a0, b0]`. -/
theorem integral_exp_setLIntegral_mul_sub_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ : Ω → Measure ℝ} {lamL : ℝ≥0}
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure P Φ ((lamL : ℝ≥0∞) • volume))
    {a0 b0 : ℝ} (hab : a0 ≤ b0) {g : ℝ → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (hg_nn : ∀ ρ ∈ Icc a0 b0, 0 ≤ g ρ) (hg_bnd : ∀ ρ ∈ Icc a0 b0, g ρ ≤ M)
    {s : ℝ} (hs : s ≤ 1) :
    ∫ ω, Real.exp ((∫⁻ ρ in Icc a0 b0, ENNReal.ofReal (g ρ) ∂(Φ ω)).toReal * (s - 1)) ∂P =
      Real.exp ((lamL : ℝ) * ∫ ρ in a0..b0, (Real.exp (g ρ * (s - 1)) - 1)) := by
  let I : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ ρ in Icc a0 b0, ENNReal.ofReal (g ρ) ∂(Φ ω)
  let f : ℝ → ℝ≥0∞ := (Icc a0 b0).indicator fun ρ ↦ ENNReal.ofReal ((1 - s) * g ρ)
  have hf_meas : Measurable f :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul hg_meas)).indicator measurableSet_Icc
  have hI_meas : Measurable I := by
    have h_eq : I = fun ω ↦
        ∫⁻ ρ, (Icc a0 b0).indicator (fun r ↦ ENNReal.ofReal (g r)) ρ ∂(Φ ω) := by
      ext ω
      exact (lintegral_indicator measurableSet_Icc _).symm
    rw [h_eq]
    exact (Measure.measurable_lintegral
      ((ENNReal.measurable_ofReal.comp hg_meas).indicator measurableSet_Icc)).comp hΦ.measurable
  have hI_lt : ∀ᵐ ω ∂P, I ω < ∞ := ae_setLIntegral_ofReal_lt_top hΦ hg_bnd
  have hs0 : 0 ≤ 1 - s := sub_nonneg.mpr hs
  have hmul_f (ω : Ω) : ∫⁻ ρ, f ρ ∂(Φ ω) = ENNReal.ofReal (1 - s) * I ω := by
    have hpt : f =
        (Icc a0 b0).indicator (fun ρ ↦ ENNReal.ofReal (1 - s) * ENNReal.ofReal (g ρ)) := by
      ext ρ
      by_cases hρ : ρ ∈ Icc a0 b0
      · simp [f, hρ, ENNReal.ofReal_mul hs0]
      · simp [f, hρ]
    rw [hpt, lintegral_indicator measurableSet_Icc,
      MeasureTheory.lintegral_const_mul (ENNReal.ofReal (1 - s))
        (f := fun r ↦ ENNReal.ofReal (g r)) (ENNReal.measurable_ofReal.comp hg_meas)]
  have hL := hΦ.laplaceFunctional_eq_expNeg hf_meas
  rw [Measure.laplaceFunctional_def] at hL
  have h_ae : (fun ω ↦ ENNReal.ofReal (Real.exp ((I ω).toReal * (s - 1)))) =ᵐ[P]
      fun ω ↦ (ENNReal.expNeg (∫⁻ ρ, f ρ ∂(Φ ω)) : ℝ≥0∞) := by
    filter_upwards [hI_lt] with ω hω
    have hmul_nn : 0 ≤ (1 - s) * (I ω).toReal := mul_nonneg hs0 ENNReal.toReal_nonneg
    have h_mul_eq : ENNReal.ofReal ((1 - s) * (I ω).toReal) = ∫⁻ ρ, f ρ ∂(Φ ω) := by
      rw [hmul_f ω, ENNReal.ofReal_mul hs0, ENNReal.ofReal_toReal hω.ne]
    rw [← h_mul_eq, ennreal_expNeg_ofReal hmul_nn,
      show -((1 - s) * (I ω).toReal) = (I ω).toReal * (s - 1) by ring]
  have hint_fn_meas : Measurable fun ω ↦ Real.exp ((I ω).toReal * (s - 1)) :=
    Real.continuous_exp.measurable.comp
      ((ENNReal.measurable_toReal.comp hI_meas).mul measurable_const)
  have hlhs : ∫ ω, Real.exp ((I ω).toReal * (s - 1)) ∂P =
      (∫⁻ ω, (ENNReal.expNeg (∫⁻ ρ, f ρ ∂(Φ ω)) : ℝ≥0∞) ∂P).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ (Real.exp_pos _).le)
      hint_fn_meas.aestronglyMeasurable, lintegral_congr_ae h_ae]
  have h_rhs_integrand (ρ : ℝ) :
      (1 : ℝ≥0∞) - (ENNReal.expNeg (f ρ) : ℝ≥0∞) =
        (Icc a0 b0).indicator (fun r ↦ ENNReal.ofReal (1 - Real.exp (g r * (s - 1)))) ρ := by
    by_cases hρ : ρ ∈ Icc a0 b0
    · have hprod_nn : 0 ≤ (1 - s) * g ρ := mul_nonneg hs0 (hg_nn ρ hρ)
      rw [indicator_of_mem hρ]
      simp only [f, indicator_of_mem hρ]
      rw [ennreal_expNeg_ofReal hprod_nn, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ (Real.exp_nonneg _),
        show -((1 - s) * g ρ) = g ρ * (s - 1) by ring]
    · simp [f, hρ, ENNReal.expNeg_zero]
  have h_int_rhs : IntegrableOn (fun ρ ↦ 1 - Real.exp (g ρ * (s - 1))) (Icc a0 b0) volume := by
    have hm : Measurable (fun ρ ↦ 1 - Real.exp (g ρ * (s - 1))) :=
      measurable_const.sub (Real.continuous_exp.measurable.comp (hg_meas.mul measurable_const))
    refine Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrableOn_const (by simp))
      hm.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Icc fun ρ hρ ↦ ?_)
    have hexp_pos : 0 < Real.exp (g ρ * (s - 1)) := Real.exp_pos _
    have hexp_le : Real.exp (g ρ * (s - 1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (hg_nn ρ hρ) (by linarith))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hexp_le)]
    linarith
  have h_rhs_nn : 0 ≤ᵐ[volume.restrict (Icc a0 b0)] fun ρ ↦ 1 - Real.exp (g ρ * (s - 1)) :=
    ae_restrict_of_forall_mem measurableSet_Icc fun ρ hρ ↦
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos (hg_nn ρ hρ) (by linarith)))
  have hrhs_lint :
      ∫⁻ ρ, 1 - (ENNReal.expNeg (f ρ) : ℝ≥0∞) ∂((lamL : ℝ≥0∞) • volume) =
        ENNReal.ofReal ((lamL : ℝ) * ∫ ρ in a0..b0, (1 - Real.exp (g ρ * (s - 1)))) := by
    simp_rw [h_rhs_integrand]
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_indicator measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal h_int_rhs h_rhs_nn, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul lamL.coe_nonneg]
  have h_int_nonneg : 0 ≤ (lamL : ℝ) * ∫ ρ in a0..b0, (1 - Real.exp (g ρ * (s - 1))) := by
    refine mul_nonneg lamL.coe_nonneg (intervalIntegral.integral_nonneg hab fun ρ hρ ↦ ?_)
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (hg_nn ρ hρ) (by linarith)))
  rw [hlhs, hL, hrhs_lint, ennreal_expNeg_ofReal h_int_nonneg,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  congr 1
  have h_neg : (fun ρ ↦ -(Real.exp (g ρ * (s - 1)) - 1)) =
      fun ρ ↦ 1 - Real.exp (g ρ * (s - 1)) := by
    ext ρ; ring
  rw [← h_neg, intervalIntegral.integral_neg]
  ring

/-- Symmetric $[-L, L]$ interval Poisson-exponential Laplace expectation for even `g`. -/
theorem integral_exp_setLIntegral_symm_mul_sub_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ : Ω → Measure ℝ} {lamL : ℝ≥0}
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure P Φ ((lamL : ℝ≥0∞) • volume))
    {L : ℝ} (hL : 0 ≤ L) {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_even : ∀ ρ, g (-ρ) = g ρ)
    {M : ℝ} (hg_nn : ∀ ρ ∈ Icc (-L) L, 0 ≤ g ρ) (hg_bnd : ∀ ρ ∈ Icc (-L) L, g ρ ≤ M)
    {s : ℝ} (hs : s ≤ 1) :
    ∫ ω, Real.exp ((∫⁻ ρ in Icc (-L) L, ENNReal.ofReal (g ρ) ∂(Φ ω)).toReal * (s - 1)) ∂P =
      Real.exp ((lamL : ℝ) * (2 * ∫ ρ in (0 : ℝ)..L, (Real.exp (g ρ * (s - 1)) - 1))) := by
  have hbase := integral_exp_setLIntegral_mul_sub_one hΦ (by linarith : -L ≤ L) hg_meas
    hg_nn hg_bnd hs
  rw [hbase]
  congr 2
  let k : ℝ → ℝ := fun ρ ↦ Real.exp (g ρ * (s - 1)) - 1
  have hk_int : IntervalIntegrable k volume (-L) L := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    have hm : Measurable k :=
      (Real.continuous_exp.measurable.comp (hg_meas.mul measurable_const)).sub measurable_const
    refine Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrableOn_const (by simp))
      hm.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Icc fun ρ hρ ↦ ?_)
    have hexp_pos : 0 < Real.exp (g ρ * (s - 1)) := Real.exp_pos _
    have hexp_le : Real.exp (g ρ * (s - 1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (hg_nn ρ hρ) (by linarith))
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hexp_le)]
    linarith
  have hk_L0 : IntervalIntegrable k volume (-L) 0 := hk_int.mono_set (by
    rw [uIcc_of_le (by linarith : -L ≤ L), uIcc_of_le (by linarith : -L ≤ 0)]
    exact fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩)
  have hk_0L : IntervalIntegrable k volume 0 L := hk_int.mono_set (by
    rw [uIcc_of_le (by linarith : -L ≤ L), uIcc_of_le hL]
    exact fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
  have hadd := intervalIntegral.integral_add_adjacent_intervals hk_L0 hk_0L
  have hcomp := intervalIntegral.integral_comp_neg k (a := -L) (b := 0)
  simp only [neg_neg, neg_zero] at hcomp
  have hk_even : (fun x ↦ k (-x)) = k := by
    ext x
    simp [k, hg_even]
  rw [hk_even] at hcomp
  linarith

/-- Shared Cox PGF decomposition over independent horizontal and vertical intensity components. -/
theorem pgf_cox_sum_two_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Ψth : Ω → Measure (ℝ × ℝ)} {Λ : Ω → Measure (ℝ × ℝ)}
    (hCox : IsCoxProcess P Ψth Λ) {K : Set (ℝ × ℝ)} (hK : MeasurableSet K)
    {Φh Φv : Ω → Measure ℝ} (hind : IndepFun Φh Φv P)
    (hΦh : Measurable Φh) (hΦv : Measurable Φv)
    {Ih Iv : Measure ℝ → ℝ≥0∞} (hIh : Measurable Ih) (hIv : Measurable Iv)
    (hΛ : ∀ ω, Λ ω K = Ih (Φh ω) + Iv (Φv ω))
    (hIh_lt : ∀ᵐ ω ∂P, Ih (Φh ω) < ∞) (hIv_lt : ∀ᵐ ω ∂P, Iv (Φv ω) < ∞)
    {s : ℝ} (hs : |s| ≤ 1) :
    TauCeti.Probability.pgf (fun ω ↦ ⌊(Ψth ω K).toNNReal⌋₊) P s =
      (∫ ω, Real.exp ((Ih (Φh ω)).toReal * (s - 1)) ∂P) *
        (∫ ω, Real.exp ((Iv (Φv ω)).toReal * (s - 1)) ∂P) := by
  have hfin : ∀ᵐ ω ∂P, Λ ω K < ∞ := by
    filter_upwards [hIh_lt, hIv_lt] with ω h1 h2
    rw [hΛ ω]
    exact ENNReal.add_lt_top.mpr ⟨h1, h2⟩
  have hlaw := hCox.hasLaw_natFloor hK hfin
  have hΛ_meas : Measurable Λ := (isCoxProcess_iff.mp hCox).2.2.1
  have hmeas_nnreal : Measurable fun ω ↦ (Λ ω K).toNNReal :=
    ENNReal.measurable_toNNReal.comp ((Measure.measurable_coe hK).comp hΛ_meas)
  have : IsProbabilityMeasure (P.map fun ω ↦ (Λ ω K).toNNReal) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_nnreal.aemeasurable).mpr inferInstance
  rw [TauCeti.Probability.HasLaw.pgf_eq hlaw s, pgf_mixedPoissonMeasure_of_abs_le_one hs,
    integral_map hmeas_nnreal.aemeasurable (by fun_prop)]
  have h_ae_eq : (fun ω ↦ Real.exp (((Λ ω K).toNNReal : ℝ) * (s - 1))) =ᵐ[P]
      fun ω ↦ Real.exp ((Ih (Φh ω)).toReal * (s - 1)) *
        Real.exp ((Iv (Φv ω)).toReal * (s - 1)) := by
    filter_upwards [hIh_lt, hIv_lt] with ω h1 h2
    have hcoe : ((Λ ω K).toNNReal : ℝ) = (Ih (Φh ω)).toReal + (Iv (Φv ω)).toReal := by
      change (Λ ω K).toReal = (Ih (Φh ω)).toReal + (Iv (Φv ω)).toReal
      rw [hΛ ω, ENNReal.toReal_add h1.ne h2.ne]
    rw [hcoe, add_mul, Real.exp_add]
  have hX_meas : Measurable fun ω ↦ Real.exp ((Ih (Φh ω)).toReal * (s - 1)) :=
    Real.continuous_exp.measurable.comp
      ((ENNReal.measurable_toReal.comp (hIh.comp hΦh)).mul measurable_const)
  have hY_meas : Measurable fun ω ↦ Real.exp ((Iv (Φv ω)).toReal * (s - 1)) :=
    Real.continuous_exp.measurable.comp
      ((ENNReal.measurable_toReal.comp (hIv.comp hΦv)).mul measurable_const)
  have hind_exp : IndepFun (fun ω ↦ Real.exp ((Ih (Φh ω)).toReal * (s - 1)))
      (fun ω ↦ Real.exp ((Iv (Φv ω)).toReal * (s - 1))) P :=
    hind.comp
      (Real.continuous_exp.measurable.comp ((ENNReal.measurable_toReal.comp hIh).mul
        measurable_const))
      (Real.continuous_exp.measurable.comp ((ENNReal.measurable_toReal.comp hIv).mul
        measurable_const))
  rw [integral_congr_ae h_ae_eq]
  exact hind_exp.integral_mul_eq_mul_integral hX_meas.aestronglyMeasurable
    hY_meas.aestronglyMeasurable

/-! ### Sector count PGF theorem on LoS-thinned MPLP-PPP Cox processes -/

/-- On any probability space `(Ω, P)` carrying independent horizontal and vertical MPLP road
Poisson random measures `Φh, Φv` of rate `lamL` and an LoS-thinned MPLP-PPP Cox process `Ψth` with
directing intensity `mplpLosIntensity a b H lamV (Φh ω) (Φv ω)`, the detectable vehicle count
$N(r_{\mathrm{s}}) = \Psi_{\mathrm{th}}(\mathcal{S}_{\mathrm{cart}}(r_{\mathrm{s}}, \gamma))$
has probability generating function
$$\mathcal{P}_{N(r_{\mathrm{s}})}(s) = \mathrm{sectorVehiclePGF}\, a\, b\, H\, r_{\mathrm{s}}\,
  \gamma\, \lambda_\ell\, \lambda\, s$$
for every $s \in [-1, 1]$. -/
theorem pgf_sectorVehicleCount_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Φh Φv : Ω → Measure ℝ} {Ψth : Ω → Measure (ℝ × ℝ)}
    {a b H rs γ : ℝ} {lamL lamV : ℝ≥0}
    (ha : 0 ≤ a) (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hind : IndepFun Φh Φv P)
    (hΦh : TauCeti.Probability.IsPoissonRandomMeasure P Φh ((lamL : ℝ≥0∞) • volume))
    (hΦv : TauCeti.Probability.IsPoissonRandomMeasure P Φv ((lamL : ℝ≥0∞) • volume))
    (hCox : IsCoxProcess P Ψth fun ω ↦ mplpLosIntensity a b H lamV (Φh ω) (Φv ω))
    {s : ℝ} (hs : |s| ≤ 1) :
    TauCeti.Probability.pgf
        (fun ω ↦ ⌊(Ψth ω (cartesianSectorRegion rs γ)).toNNReal⌋₊) P s =
      sectorVehiclePGF a b H rs γ (lamL : ℝ) (lamV : ℝ) s := by
  let Lh : ℝ := rs * Real.sin (γ / 2)
  have hsin_nn : 0 ≤ Real.sin (γ / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hLh_nn : 0 ≤ Lh := mul_nonneg hrs hsin_nn
  let Ih : Measure ℝ → ℝ≥0∞ := fun ξ ↦
    ∫⁻ ρ in Icc (-Lh) Lh, ENNReal.ofReal (horizChordIntensity a b H rs γ (lamV : ℝ) ρ) ∂ξ
  let Iv : Measure ℝ → ℝ≥0∞ := fun ξ ↦
    ∫⁻ ρ in Icc 0 rs, ENNReal.ofReal (vertChordIntensity a b H rs γ (lamV : ℝ) ρ) ∂ξ
  have hIh_meas : Measurable Ih := by
    have h_eq : Ih = fun ξ : Measure ℝ ↦ ∫⁻ ρ, (Icc (-Lh) Lh).indicator
        (fun r ↦ ENNReal.ofReal (horizChordIntensity a b H rs γ (lamV : ℝ) r)) ρ ∂ξ := by
      ext ξ
      exact (lintegral_indicator measurableSet_Icc _).symm
    rw [h_eq]
    exact Measure.measurable_lintegral
      ((ENNReal.measurable_ofReal.comp (measurable_horizChordIntensity a b H rs γ lamV)).indicator
        measurableSet_Icc)
  have hIv_meas : Measurable Iv := by
    have h_eq : Iv = fun ξ : Measure ℝ ↦ ∫⁻ ρ, (Icc 0 rs).indicator
        (fun r ↦ ENNReal.ofReal (vertChordIntensity a b H rs γ (lamV : ℝ) r)) ρ ∂ξ := by
      ext ξ
      exact (lintegral_indicator measurableSet_Icc _).symm
    rw [h_eq]
    exact Measure.measurable_lintegral
      ((ENNReal.measurable_ofReal.comp (measurable_vertChordIntensity a b H rs γ lamV)).indicator
        measurableSet_Icc)
  have hh_nn : ∀ ρ ∈ Icc (-Lh) Lh, 0 ≤ horizChordIntensity a b H rs γ (lamV : ℝ) ρ :=
    fun ρ hρ ↦ horizChordIntensity_nonneg ha b H hrs hγ0 hγπ (abs_le.mpr hρ) lamV.coe_nonneg
  have hh_bnd : ∀ ρ ∈ Icc (-Lh) Lh,
      horizChordIntensity a b H rs γ (lamV : ℝ) ρ ≤ (lamV : ℝ) * rs :=
    fun ρ hρ ↦ horizChordIntensity_le ha b H hrs hγ0 hγπ (abs_le.mpr hρ) lamV.coe_nonneg
  have hv_nn : ∀ ρ ∈ Icc 0 rs, 0 ≤ vertChordIntensity a b H rs γ (lamV : ℝ) ρ :=
    fun ρ hρ ↦ vertChordIntensity_nonneg ha b H rs hγ0 hγπ hρ.1 lamV.coe_nonneg
  have hv_bnd : ∀ ρ ∈ Icc 0 rs,
      vertChordIntensity a b H rs γ (lamV : ℝ) ρ ≤ 2 * (lamV : ℝ) * rs :=
    fun ρ hρ ↦ vertChordIntensity_le ha b H hrs hγ0 hγπ hρ.1 lamV.coe_nonneg
  have hcomb := pgf_cox_sum_two_eq hCox (measurableSet_cartesianSectorRegion rs γ) hind
    hΦh.measurable hΦv.measurable hIh_meas hIv_meas
    (fun ω ↦ mplpLosIntensity_cartesianSectorRegion ha b H lamV hrs hγ0 hγπ (Φh ω) (Φv ω))
    (ae_setLIntegral_ofReal_lt_top hΦh hh_bnd) (ae_setLIntegral_ofReal_lt_top hΦv hv_bnd) hs
  have hs1 : s ≤ 1 := (abs_le.mp hs).2
  have hL1 := integral_exp_setLIntegral_symm_mul_sub_one hΦh hLh_nn
    (measurable_horizChordIntensity a b H rs γ lamV) (horizChordIntensity_neg a b H rs γ lamV)
    hh_nn hh_bnd hs1
  have hL2 := integral_exp_setLIntegral_mul_sub_one hΦv hrs
    (measurable_vertChordIntensity a b H rs γ lamV) hv_nn hv_bnd hs1
  rw [hcomb, hL1, hL2, sectorVehiclePGF_eq_mul_horiz_vert, horizSectorPGF_def, vertSectorPGF_def]

/-- Canonical non-vacuous stochastic inhabitation of `pgf_sectorVehicleCount_eq` on a genuine
probability space. -/
theorem exists_sectorVehicleCount_realization (lamL lamV : ℝ≥0) {a : ℝ} (ha : 0 ≤ a)
    (b H : ℝ) {rs γ : ℝ} (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Φh Φv : Ω → Measure ℝ) (Ψ Ψth : Ω → Measure (ℝ × ℝ)),
      IsProbabilityMeasure P ∧ IndepFun Φh Φv P ∧
        TauCeti.Probability.IsPoissonRandomMeasure P Φh ((lamL : ℝ≥0∞) • volume) ∧
        TauCeti.Probability.IsPoissonRandomMeasure P Φv ((lamL : ℝ≥0∞) • volume) ∧
        IsCoxProcess P Ψ (fun ω ↦ mplpVehicleIntensity lamV (Φh ω) (Φv ω)) ∧
        IsCoxProcess P Ψth (fun ω ↦ mplpLosIntensity a b H lamV (Φh ω) (Φv ω)) ∧
        (∀ ω A, Ψth ω A ≤ Ψ ω A) ∧
        ∀ s : ℝ, |s| ≤ 1 →
          TauCeti.Probability.pgf
              (fun ω ↦ ⌊(Ψth ω (cartesianSectorRegion rs γ)).toNNReal⌋₊) P s =
            sectorVehiclePGF a b H rs γ (lamL : ℝ) (lamV : ℝ) s := by
  let p : ℝ × ℝ → ℝ := fun z ↦ losProb a b (√(z.1 ^ 2 + z.2 ^ 2)) H
  have hp_meas : Measurable p := measurable_losProb_euclid a b H
  have hp1 : ∀ z, p z ≤ 1 := fun z ↦ losProb_le_one ha b _ H
  obtain ⟨Ω, _, P, Φh, Φv, Ψ, Ψth, hP, hind, hΦh, hΦv, hCox, hCox_th, hsub⟩ :=
    exists_mplp_cox_vehicleProcess lamL lamV hp_meas hp1
  refine ⟨Ω, inferInstance, P, Φh, Φv, Ψ, Ψth, hP, hind, hΦh, hΦv, hCox, hCox_th, hsub, ?_⟩
  intro s hs
  exact pgf_sectorVehicleCount_eq ha hrs hγ0 hγπ hind hΦh hΦv hCox_th hs

end Papers.arxiv_2606_28940

