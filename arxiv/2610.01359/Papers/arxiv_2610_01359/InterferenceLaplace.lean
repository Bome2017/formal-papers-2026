module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harris K. Armeniakos, Petros S. Bithas,
   Athanasios G. Kanatas, Harpreet S. Dhillon, "Joint Communication and Sensing in Aerial
   Corridors: A Novel Stochastic Geometry Framework", arXiv:2610.01359 (v1),
   https://arxiv.org/abs/2610.01359. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2610_01359.CylinderSpherical
public import TauCeti.Probability.Distributions.Nakagami.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.CondExp

/-!
# Conditional Laplace Transforms of Sensing Clutter and Communication Interference

This module formalizes Lemma 2 (`eqLTs`, Eq. 5), Appendix B (`eqLTproof`, Eq. 13), Lemma 3
(`eqLTc`, Eq. 7), the Nakagami-to-Gamma power-gain bridge (`main_v2.tex:191`), and the Case 1
clutter normalization counterexample (`main_v2.tex:203` vs. `eqLTs`, `eqLTproof`), verified under
standard Lean axioms.

## Source correspondence

* Sec. II.C (`main_v2.tex:191`): `hasLaw_gamma_of_nakagami`.
* Sec. III Eq. (5) & Eq. (7) (`main_v2.tex:233-238`): `condLaplaceSensingFactor`,
  `condLaplaceSensingFormula`, `condLaplaceCommFactor`, `condLaplaceCommFormula`,
  `condLaplaceSensingFormula_eq_raw`, `condLaplaceCommFormula_eq_raw`.
* Sec. III Lemma 2 & App. B (`main_v2.tex:243, 358-371`):
  `condLaplaceSensingFactor_eq_prod_integral`, `condLaplace_sensing_given_eq`,
  `condExp_exp_neg_sensingClutterNorm_ae_eq`.
* Sec. III Lemma 3 (`main_v2.tex:263-266`): `condLaplaceCommFactor_eq_integral`,
  `condLaplace_comm_given_eq`, `condExp_exp_neg_commInterference_ae_eq`.
* Sec. II.D.2 normalization discrepancy (`main_v2.tex:203` vs `eqLTs`, `eqLTproof`):
  `condLaplace_sensing_unnormalized_eq`, `jcasProductMeasure`,
  `exists_unnormalized_sensingClutter_laplace_ne`.

## Formalization Notes

* `main_v2.tex:203` defines the unnormalized clutter power `I_s = radarScale * I_s^norm`, whereas
  Lemma 2 (`eqLTs`, `main_v2.tex:234`) and Appendix B (`eqLTproof`, `main_v2.tex:366`) compute the
  Laplace transform of `I_s^norm`. Theorem `condLaplace_sensing_unnormalized_eq` gives the exact
  rescaled Laplace transform of unnormalized `I_s`, and
  `exists_unnormalized_sensingClutter_laplace_ne` exhibits a concrete Section IV witness where the
  unnormalized `I_s` Laplace transform differs strictly from `eqLTs` at `s = 1`.
-/

public section

namespace Papers.arxiv_2610_01359

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Conditional Laplace Transform Formulas (`eqLTs` Eq. 5 & `eqLTc` Eq. 7) -/

/-- Single-interferer conditional Laplace transform factor in `(eqLTs)` (Eq. 5). -/
def condLaplaceSensingFactor (L R α θ3dB φ3dB gMaxDB sla σBar : ℝ) (m : ℕ)
    (θ₀ φ₀ s : ℝ) : ℝ :=
  ∫ σ in Set.Ioi (0 : ℝ), ∫ θ in Set.Icc 0 Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
    ∫ r in Set.Icc 0 (cylinderMaxRadius L R θ φ),
      (1 + s * σ * antennaGain3GPP θ θ₀ φ φ₀ θ3dB φ3dB gMaxDB sla ^ 2 *
        pathLoss α r ^ 2 / (m : ℝ)) ^ (-(m : ℝ)) * corridorSphericalPDF L R r θ φ * rcsPDF σBar σ

theorem condLaplaceSensingFactor_def (L R α θ3dB φ3dB gMaxDB sla σBar : ℝ) (m : ℕ)
    (θ₀ φ₀ s : ℝ) :
    condLaplaceSensingFactor L R α θ3dB φ3dB gMaxDB sla σBar m θ₀ φ₀ s =
      ∫ σ in Set.Ioi (0 : ℝ), ∫ θ in Set.Icc 0 Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
        ∫ r in Set.Icc 0 (cylinderMaxRadius L R θ φ),
          (1 + s * σ * antennaGain3GPP θ θ₀ φ φ₀ θ3dB φ3dB gMaxDB sla ^ 2 *
            pathLoss α r ^ 2 / (m : ℝ)) ^ (-(m : ℝ)) *
            corridorSphericalPDF L R r θ φ * rcsPDF σBar σ := by
  simp only [condLaplaceSensingFactor]

/-- Conditional Laplace transform formula `L_{I_s}(s | p₀)` in `(eqLTs)` (Eq. 5). -/
def condLaplaceSensingFormula (L R α θ3dB φ3dB gMaxDB sla σBar : ℝ) (N m : ℕ)
    (θ₀ φ₀ s : ℝ) : ℝ :=
  (condLaplaceSensingFactor L R α θ3dB φ3dB gMaxDB sla σBar m θ₀ φ₀ s) ^ (N - 1)

theorem condLaplaceSensingFormula_def (L R α θ3dB φ3dB gMaxDB sla σBar : ℝ) (N m : ℕ)
    (θ₀ φ₀ s : ℝ) :
    condLaplaceSensingFormula L R α θ3dB φ3dB gMaxDB sla σBar N m θ₀ φ₀ s =
      (condLaplaceSensingFactor L R α θ3dB φ3dB gMaxDB sla σBar m θ₀ φ₀ s) ^ (N - 1) := by
  simp only [condLaplaceSensingFormula]

/-- Single-interferer conditional Laplace transform factor in `(eqLTc)` (Eq. 7). -/
def condLaplaceCommFactor (L R α θ3dB φ3dB gMaxDB sla : ℝ) (m : ℕ) (θ₀ φ₀ s : ℝ) : ℝ :=
  ∫ θ in Set.Icc 0 Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
    ∫ r in Set.Icc 0 (cylinderMaxRadius L R θ φ),
      (1 + s * antennaGain3GPP θ θ₀ φ φ₀ θ3dB φ3dB gMaxDB sla *
        pathLoss α r / (m : ℝ)) ^ (-(m : ℝ)) * corridorSphericalPDF L R r θ φ

theorem condLaplaceCommFactor_def (L R α θ3dB φ3dB gMaxDB sla : ℝ) (m : ℕ) (θ₀ φ₀ s : ℝ) :
    condLaplaceCommFactor L R α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ s =
      ∫ θ in Set.Icc 0 Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
        ∫ r in Set.Icc 0 (cylinderMaxRadius L R θ φ),
          (1 + s * antennaGain3GPP θ θ₀ φ φ₀ θ3dB φ3dB gMaxDB sla *
            pathLoss α r / (m : ℝ)) ^ (-(m : ℝ)) * corridorSphericalPDF L R r θ φ := by
  simp only [condLaplaceCommFactor]

/-- Conditional Laplace transform formula `L_{I_c}(s | p₀)` in `(eqLTc)` (Eq. 7). -/
def condLaplaceCommFormula (L R α θ3dB φ3dB gMaxDB sla : ℝ) (N m : ℕ)
    (θ₀ φ₀ s : ℝ) : ℝ :=
  (condLaplaceCommFactor L R α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ s) ^ (N - 1)

theorem condLaplaceCommFormula_def (L R α θ3dB φ3dB gMaxDB sla : ℝ) (N m : ℕ)
    (θ₀ φ₀ s : ℝ) :
    condLaplaceCommFormula L R α θ3dB φ3dB gMaxDB sla N m θ₀ φ₀ s =
      (condLaplaceCommFactor L R α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ s) ^ (N - 1) := by
  simp only [condLaplaceCommFormula]

private lemma ae_cylinderMaxRadius_eq_raw (L R : ℝ) :
    ∀ᵐ θ ∂volume.restrict (Set.Icc 0 Real.pi),
      ∀ᵐ φ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        cylinderMaxRadius L R θ φ = cylinderMaxRadiusRaw L R θ φ := by
  have hθ_ae : ∀ᵐ θ ∂volume.restrict (Set.Icc 0 Real.pi),
      θ ∈ Set.Icc 0 Real.pi ∧ θ ≠ 0 ∧ θ ≠ Real.pi / 2 ∧ θ ≠ Real.pi := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_iff.mpr (by simp : (volume : Measure ℝ) {θ | ¬θ ≠ 0} = 0),
      ae_iff.mpr (by simp : (volume : Measure ℝ) {θ | ¬θ ≠ Real.pi / 2} = 0),
      ae_iff.mpr (by simp : (volume : Measure ℝ) {θ | ¬θ ≠ Real.pi} = 0)] with θ h0 h1 h2 hm
    exact ⟨hm, h0, h1, h2⟩
  have hφ_ae : ∀ᵐ φ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      φ ∈ Set.Icc (-Real.pi) Real.pi ∧ φ ≠ -Real.pi / 2 ∧ φ ≠ Real.pi / 2 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_iff.mpr (by simp : (volume : Measure ℝ) {φ | ¬φ ≠ -Real.pi / 2} = 0),
      ae_iff.mpr (by simp : (volume : Measure ℝ) {φ | ¬φ ≠ Real.pi / 2} = 0)] with φ h0 h1 hm
    exact ⟨hm, h0, h1⟩
  filter_upwards [hθ_ae] with θ ⟨hθm, hθ0, hθpi2, hθpi⟩
  filter_upwards [hφ_ae] with φ ⟨hφm, hφnpi2, hφpi2⟩
  have hθ_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθm.1 hθ0.symm) (lt_of_le_of_ne hθm.2 hθpi)
  have hθ_lt1 : Real.sin θ < 1 := lt_of_le_of_ne (Real.sin_le_one θ) fun hsin1 ↦ hθpi2 <| by
    have hcos0 : Real.cos θ = 0 := sq_eq_zero_iff.mp <| by
      linarith [Real.sin_sq_add_cos_sq θ, show Real.sin θ ^ 2 = 1 by rw [hsin1, one_pow]]
    rw [← Real.arccos_cos hθm.1 hθm.2, hcos0, Real.arccos_zero]
  have hφ_cos0 : Real.cos φ ≠ 0 := fun hcos0 ↦ by
    rcases le_or_gt 0 φ with hnn | hneg
    · exact hφpi2 (by rw [← Real.arccos_cos hnn hφm.2, hcos0, Real.arccos_zero])
    · have hne : -φ = Real.pi / 2 := (Real.arccos_cos (x := -φ) (by linarith)
        (by linarith [hφm.1])).symm.trans (by rw [Real.cos_neg, hcos0, Real.arccos_zero])
      exact hφnpi2 (by linarith)
  have hsc_sq : (Real.sin θ * Real.cos φ) ^ 2 < 1 := by
    have : Real.sin θ ^ 2 < 1 := by nlinarith
    nlinarith [Real.sin_sq_add_cos_sq φ, sq_nonneg (Real.sin φ), sq_nonneg (Real.sin θ)]
  exact cylinderMaxRadius_eq_raw (mul_ne_zero hθ_pos.ne' hφ_cos0) hsc_sq

private lemma integral_sph_eq_raw (L R : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    (∫ θ in Set.Icc 0 Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
        ∫ r in Set.Icc 0 (cylinderMaxRadius L R θ φ), f θ φ r) =
      ∫ θ in Set.Icc 0 Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
        ∫ r in Set.Icc 0 (cylinderMaxRadiusRaw L R θ φ), f θ φ r := by
  refine integral_congr_ae ?_
  filter_upwards [ae_cylinderMaxRadius_eq_raw L R] with θ hθ
  refine integral_congr_ae ?_
  filter_upwards [hθ] with φ hφ
  rw [hφ]

/-- `condLaplaceSensingFactor` agrees with the unguarded radial upper bound
`cylinderMaxRadiusRaw`. -/
theorem condLaplaceSensingFactor_eq_raw (L R α θ3dB φ3dB gMaxDB sla σBar : ℝ) (m : ℕ)
    (θ₀ φ₀ s : ℝ) :
    condLaplaceSensingFactor L R α θ3dB φ3dB gMaxDB sla σBar m θ₀ φ₀ s =
      ∫ σ in Set.Ioi (0 : ℝ), ∫ θ in Set.Icc 0 Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
        ∫ r in Set.Icc 0 (cylinderMaxRadiusRaw L R θ φ),
          (1 + s * σ * antennaGain3GPP θ θ₀ φ φ₀ θ3dB φ3dB gMaxDB sla ^ 2 *
            pathLoss α r ^ 2 / (m : ℝ)) ^ (-(m : ℝ)) *
            corridorSphericalPDF L R r θ φ * rcsPDF σBar σ := by
  rw [condLaplaceSensingFactor_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun σ _ ↦ integral_sph_eq_raw L R _

/-- `condLaplaceSensingFormula` agrees with the unguarded radial upper bound
`cylinderMaxRadiusRaw`. -/
theorem condLaplaceSensingFormula_eq_raw (L R α θ3dB φ3dB gMaxDB sla σBar : ℝ) (N m : ℕ)
    (θ₀ φ₀ s : ℝ) :
    condLaplaceSensingFormula L R α θ3dB φ3dB gMaxDB sla σBar N m θ₀ φ₀ s =
      (∫ σ in Set.Ioi (0 : ℝ), ∫ θ in Set.Icc 0 Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
        ∫ r in Set.Icc 0 (cylinderMaxRadiusRaw L R θ φ),
          (1 + s * σ * antennaGain3GPP θ θ₀ φ φ₀ θ3dB φ3dB gMaxDB sla ^ 2 *
            pathLoss α r ^ 2 / (m : ℝ)) ^ (-(m : ℝ)) *
            corridorSphericalPDF L R r θ φ * rcsPDF σBar σ) ^ (N - 1) := by
  rw [condLaplaceSensingFormula_def, condLaplaceSensingFactor_eq_raw]

/-- `condLaplaceCommFactor` agrees with the unguarded radial upper bound
`cylinderMaxRadiusRaw`. -/
theorem condLaplaceCommFactor_eq_raw (L R α θ3dB φ3dB gMaxDB sla : ℝ) (m : ℕ) (θ₀ φ₀ s : ℝ) :
    condLaplaceCommFactor L R α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ s =
      ∫ θ in Set.Icc 0 Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
        ∫ r in Set.Icc 0 (cylinderMaxRadiusRaw L R θ φ),
          (1 + s * antennaGain3GPP θ θ₀ φ φ₀ θ3dB φ3dB gMaxDB sla *
            pathLoss α r / (m : ℝ)) ^ (-(m : ℝ)) * corridorSphericalPDF L R r θ φ := by
  rw [condLaplaceCommFactor_def, integral_sph_eq_raw]

/-- `condLaplaceCommFormula` agrees with the unguarded radial upper bound
`cylinderMaxRadiusRaw`. -/
theorem condLaplaceCommFormula_eq_raw (L R α θ3dB φ3dB gMaxDB sla : ℝ) (N m : ℕ)
    (θ₀ φ₀ s : ℝ) :
    condLaplaceCommFormula L R α θ3dB φ3dB gMaxDB sla N m θ₀ φ₀ s =
      (∫ θ in Set.Icc 0 Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
        ∫ r in Set.Icc 0 (cylinderMaxRadiusRaw L R θ φ),
          (1 + s * antennaGain3GPP θ θ₀ φ φ₀ θ3dB φ3dB gMaxDB sla *
            pathLoss α r / (m : ℝ)) ^ (-(m : ℝ)) *
            corridorSphericalPDF L R r θ φ) ^ (N - 1) := by
  rw [condLaplaceCommFormula_def, condLaplaceCommFactor_eq_raw]

/-! ### 2. Nakagami-m Power-Gain Bridge & Shared Helpers -/

/-- If the fading amplitude follows `nakagamiMeasure m 1` (`1 ≤ m`), then its squared power gain
follows `gammaMeasure m m`. -/
theorem hasLaw_gamma_of_nakagami {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 1 ≤ m) {amp : Ω → ℝ}
    (hamp : HasLaw amp (TauCeti.Probability.nakagamiMeasure (m : ℝ) 1) P) :
    HasLaw (fun ω ↦ amp ω ^ 2) (gammaMeasure (m : ℝ) m) P := by
  simpa only [div_one] using TauCeti.Probability.hasLaw_gammaMeasure_of_hasLaw_nakagamiMeasure
    (Nat.cast_pos.mpr hm) one_pos hamp

private lemma measurable_gain_point (θ₀ φ₀ θ3dB φ3dB gMaxDB sla : ℝ) :
    Measurable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      antennaGain3GPP (sphPolar w) θ₀ (sphAzimuth w) φ₀ θ3dB φ3dB gMaxDB sla) :=
  (measurable_antennaGain3GPP θ3dB φ3dB gMaxDB sla).comp
    (measurable_sphPolar.prodMk (measurable_const.prodMk
      (measurable_sphAzimuth.prodMk measurable_const)))

private lemma measurable_gain_pair (θ3dB φ3dB gMaxDB sla : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      antennaGain3GPP (sphPolar p.1) (sphPolar p.2) (sphAzimuth p.1) (sphAzimuth p.2)
        θ3dB φ3dB gMaxDB sla) :=
  (measurable_antennaGain3GPP θ3dB φ3dB gMaxDB sla).comp
    ((measurable_sphPolar.comp measurable_fst).prodMk
      ((measurable_sphPolar.comp measurable_snd).prodMk
        ((measurable_sphAzimuth.comp measurable_fst).prodMk
          (measurable_sphAzimuth.comp measurable_snd))))

private lemma measurable_pathLoss_norm (α : ℝ) :
    Measurable (fun w : EuclideanSpace ℝ (Fin 3) ↦ pathLoss α ‖w‖) :=
  (measurable_pathLoss α).comp measurable_norm

private lemma integral_sph_Icc_congr (L R : ℝ) (f g : ℝ → ℝ → ℝ → ℝ)
    (hfg : ∀ θ ∈ Set.Ioo 0 Real.pi, ∀ φ ∈ Set.Ioc (-Real.pi) Real.pi,
      ∀ r ∈ Set.Ioc 0 (cylinderMaxRadius L R θ φ), f θ φ r = g θ φ r) :
    (∫ θ in Set.Icc 0 Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
        ∫ r in Set.Icc 0 (cylinderMaxRadius L R θ φ), f θ φ r) =
      ∫ θ in Set.Icc 0 Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
        ∫ r in Set.Icc 0 (cylinderMaxRadius L R θ φ), g θ φ r := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  refine setIntegral_congr_fun measurableSet_Ioc fun φ hφ ↦ ?_
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ hfg θ hθ φ hφ r hr

private lemma ae_nonneg_of_hasLaw_gamma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N m : ℕ} {h : Fin (N - 1) → Ω → ℝ}
    (hh : ∀ i, HasLaw (h i) (gammaMeasure (m : ℝ) m) P) : ∀ᵐ ω ∂P, ∀ i, 0 ≤ h i ω :=
  ae_all_iff.mpr fun i ↦ ((hh i).ae_iff measurableSet_Ioi.mem |>.mpr
    (TauCeti.Probability.ae_pos_gammaMeasure m m)).mono fun _ hω ↦ hω.le

private lemma ae_nonneg_of_hasLaw_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σBar : ℝ} {N : ℕ} {σ : Fin (N - 1) → Ω → ℝ}
    (hσ : ∀ i, HasLaw (σ i) (expMeasure σBar⁻¹) P) : ∀ᵐ ω ∂P, ∀ i, 0 ≤ σ i ω :=
  ae_all_iff.mpr fun i ↦ ((hσ i).ae_iff measurableSet_Ioi.mem |>.mpr
    (TauCeti.Probability.ae_pos_expMeasure σBar⁻¹)).mono fun _ hω ↦ hω.le

private lemma integral_prod_exp_neg_gamma {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 1 ≤ m) (c : α → ℝ) (hc_meas : Measurable c)
    (hc_nn : ∀ᵐ x ∂μ, 0 ≤ c x) :
    ∫ q : α × ℝ, Real.exp (-c q.1 * q.2) ∂(μ.prod (gammaMeasure (m : ℝ) m)) =
      ∫ x, (1 + c x / (m : ℝ)) ^ (-(m : ℝ)) ∂μ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have _ := isProbabilityMeasure_gammaMeasure hm_pos hm_pos
  have hψ_meas : Measurable (fun q : α × ℝ ↦ Real.exp (-c q.1 * q.2)) :=
    Real.measurable_exp.comp ((hc_meas.comp measurable_fst).neg.mul measurable_snd)
  have hψ_int : Integrable (fun q : α × ℝ ↦ Real.exp (-c q.1 * q.2))
      (μ.prod (gammaMeasure (m : ℝ) m)) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hψ_meas.aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := gammaMeasure (m : ℝ) m)).ae hc_nn,
      Measure.quasiMeasurePreserving_snd.ae (TauCeti.Probability.ae_pos_gammaMeasure m m)]
      with q hq1 hq2
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq1) hq2.le
  rw [integral_prod _ hψ_int]
  refine integral_congr_ae (hc_nn.mono fun x hx ↦ ?_)
  dsimp only
  rw [show (∫ y, Real.exp (-c x * y) ∂gammaMeasure (m : ℝ) m) =
      mgf id (gammaMeasure (m : ℝ) m) (-c x) from rfl,
    TauCeti.Probability.mgf_id_gammaMeasure hm_pos hm_pos ((neg_nonpos.mpr hx).trans_lt hm_pos)]
  congr 1; ring

private lemma condExp_comap_eq_integral_of_indep {Ω α β : Type*} [MeasurableSpace Ω]
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Z : Ω → β} (hX : Measurable X) (hZ : AEMeasurable Z P) (hInd : X ⟂ᵢ[P] Z)
    {F : α × β → ℝ} (hF : Measurable F) (hbound : ∀ᵐ ω ∂P, ‖F (X ω, Z ω)‖ ≤ 1) :
    P[fun ω ↦ F (X ω, Z ω) | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ ∫ x, F (X ω, Z x) ∂P := by
  let Z' : Ω → β := hZ.mk Z
  have hZ_eq : Z =ᵐ[P] Z' := hZ.ae_eq_mk
  have hF_int : Integrable (fun ω ↦ F (X ω, Z' ω)) P := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (hF.comp (hX.prodMk hZ.measurable_mk)).aestronglyMeasurable ?_
    filter_upwards [hZ_eq, hbound] with ω hωZ hb; rwa [← hωZ]
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep hX.comap_le
    (measurable_iff_comap_le.mpr le_rfl) hZ.measurable_mk
    (hInd.congr Filter.EventuallyEq.rfl hZ_eq).symm hF.stronglyMeasurable hF_int
  refine (condExp_congr_ae (hZ_eq.mono fun _ h ↦ by rw [h])).trans
    (hcond.trans (Filter.Eventually.of_forall fun ω ↦ ?_))
  have hFv : Measurable (fun z : β ↦ F (X ω, z)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  dsimp only
  rw [integral_map hZ.measurable_mk.aemeasurable hFv.aestronglyMeasurable]
  exact integral_congr_ae
    (hZ_eq.symm.mono fun x h ↦ by dsimp only; exact congrArg (fun z ↦ F (X ω, z)) h)

/-! ### 3. Lemma 2 & Appendix B: Conditional Sensing Clutter Laplace Transform -/

private def sensingKernel (α θ3dB φ3dB gMaxDB sla : ℝ) (m : ℕ) (θ₀ φ₀ s : ℝ)
    (σ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 + s * σ * antennaGain3GPP (sphPolar w) θ₀ (sphAzimuth w) φ₀ θ3dB φ3dB gMaxDB sla ^ 2 *
    pathLoss α ‖w‖ ^ 2 / (m : ℝ)) ^ (-(m : ℝ))

private lemma measurable_sensingKernel (α θ3dB φ3dB gMaxDB sla : ℝ) (m : ℕ) (θ₀ φ₀ s : ℝ) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      sensingKernel α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ s p.1 p.2) :=
  (measurable_const.add ((((measurable_const.mul measurable_fst).mul
    (((measurable_gain_point θ₀ φ₀ θ3dB φ3dB gMaxDB sla).comp measurable_snd).pow_const 2)).mul
      (((measurable_pathLoss_norm α).comp measurable_snd).pow_const 2)).div_const _)).pow_const
    (-(m : ℝ))

private lemma ae_fst_pos_exp_prod (L R σBar : ℝ) :
    ∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin 3)
      ∂(expMeasure σBar⁻¹).prod (corridorUniformMeasure L R), 0 < p.1 :=
  Measure.quasiMeasurePreserving_fst.ae (TauCeti.Probability.ae_pos_expMeasure σBar⁻¹)

private lemma sensingKernel_nonneg (α θ3dB φ3dB gMaxDB sla : ℝ) (m : ℕ) (θ₀ φ₀ : ℝ)
    {s σ : ℝ} (hs : 0 ≤ s) (hσ : 0 ≤ σ) (w : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ sensingKernel α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ s σ w := by
  have : 0 ≤ s * σ * antennaGain3GPP (sphPolar w) θ₀ (sphAzimuth w) φ₀
      θ3dB φ3dB gMaxDB sla ^ 2 * pathLoss α ‖w‖ ^ 2 / (m : ℝ) := by positivity
  exact Real.rpow_nonneg (by linarith) _

private lemma sensingKernel_le_one (α θ3dB φ3dB gMaxDB sla : ℝ) (m : ℕ) (θ₀ φ₀ : ℝ)
    {s σ : ℝ} (hs : 0 ≤ s) (hσ : 0 ≤ σ) (w : EuclideanSpace ℝ (Fin 3)) :
    sensingKernel α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ s σ w ≤ 1 := by
  have : 0 ≤ s * σ * antennaGain3GPP (sphPolar w) θ₀ (sphAzimuth w) φ₀
      θ3dB φ3dB gMaxDB sla ^ 2 * pathLoss α ‖w‖ ^ 2 / (m : ℝ) := by positivity
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)

private lemma integrable_sensingKernel_prod {L R σBar : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hσBar : 0 < σBar) (α θ3dB φ3dB gMaxDB sla : ℝ) (m : ℕ) (θ₀ φ₀ : ℝ) {s : ℝ}
    (hs : 0 ≤ s) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      sensingKernel α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ s p.1 p.2)
      ((expMeasure σBar⁻¹).prod (corridorUniformMeasure L R)) := by
  have _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hσBar)
  have _ := isProbabilityMeasure_corridorUniformMeasure hL hR
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_sensingKernel α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ s).aestronglyMeasurable ?_
  filter_upwards [ae_fst_pos_exp_prod L R σBar] with p hp
  rw [Real.norm_of_nonneg (sensingKernel_nonneg α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ hs hp.le p.2)]
  exact sensingKernel_le_one α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ hs hp.le p.2

/-- Representation of `condLaplaceSensingFactor` as a product integral over
`(expMeasure σBar⁻¹).prod (corridorUniformMeasure L R)`. -/
theorem condLaplaceSensingFactor_eq_prod_integral {L R σBar : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hσBar : 0 < σBar) (α θ3dB φ3dB gMaxDB sla : ℝ) (m : ℕ) (θ₀ φ₀ : ℝ) {s : ℝ}
    (hs : 0 ≤ s) :
    condLaplaceSensingFactor L R α θ3dB φ3dB gMaxDB sla σBar m θ₀ φ₀ s =
      ∫ p, (1 + s * p.1 * antennaGain3GPP (sphPolar p.2) θ₀ (sphAzimuth p.2) φ₀
        θ3dB φ3dB gMaxDB sla ^ 2 * pathLoss α ‖p.2‖ ^ 2 / (m : ℝ)) ^ (-(m : ℝ))
        ∂((expMeasure σBar⁻¹).prod (corridorUniformMeasure L R)) := by
  have _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hσBar)
  have _ := isProbabilityMeasure_corridorUniformMeasure hL hR
  have hint := integrable_sensingKernel_prod hL hR hσBar α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ hs
  change condLaplaceSensingFactor L R α θ3dB φ3dB gMaxDB sla σBar m θ₀ φ₀ s =
    ∫ p, sensingKernel α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ s p.1 p.2
      ∂((expMeasure σBar⁻¹).prod (corridorUniformMeasure L R))
  rw [integral_prod _ hint,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi (inv_pos.mpr hσBar),
    condLaplaceSensingFactor_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ ↦ ?_
  have hσ_nn : 0 ≤ σ := (Set.mem_Ioi.mp hσ).le
  have hrcs : σBar⁻¹ * Real.exp (-(σBar⁻¹ * σ)) = rcsPDF σBar σ := by
    rw [rcsPDF_of_nonneg σBar hσ_nn]; congr 2; ring
  have hw_int : Integrable (sensingKernel α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ s σ)
      (corridorUniformMeasure L R) := Integrable.mono' (integrable_const (1 : ℝ))
    ((measurable_sensingKernel α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ s).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w ↦ by
      rw [Real.norm_of_nonneg (sensingKernel_nonneg α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ hs hσ_nn w)]
      exact sensingKernel_le_one α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ hs hσ_nn w)
  rw [hrcs, corridorUniform_integral_eq_spherical hL hR hw_int]
  simp_rw [← integral_smul, smul_eq_mul]
  refine (integral_sph_Icc_congr L R _ _ fun θ hθ φ hφ r hr ↦ ?_).symm
  rw [sensingKernel, norm_sphToCart hr.1.le θ φ,
    sphPolar_sphToCart hr.1 ⟨hθ.1.le, hθ.2.le⟩ φ, sphAzimuth_sphToCart hr.1 hθ hφ]
  ring

theorem condLaplaceSensingFactor_nonneg {L R σBar : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hσBar : 0 < σBar) (α θ3dB φ3dB gMaxDB sla : ℝ) (m : ℕ) (θ₀ φ₀ : ℝ) {s : ℝ}
    (hs : 0 ≤ s) :
    0 ≤ condLaplaceSensingFactor L R α θ3dB φ3dB gMaxDB sla σBar m θ₀ φ₀ s := by
  rw [condLaplaceSensingFactor_eq_prod_integral hL hR hσBar α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ hs]
  exact integral_nonneg_of_ae <| (ae_fst_pos_exp_prod L R σBar).mono fun p hp ↦
    sensingKernel_nonneg α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ hs hp.le p.2

theorem condLaplaceSensingFactor_le_one {L R σBar : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hσBar : 0 < σBar) (α θ3dB φ3dB gMaxDB sla : ℝ) (m : ℕ) (θ₀ φ₀ : ℝ) {s : ℝ}
    (hs : 0 ≤ s) :
    condLaplaceSensingFactor L R α θ3dB φ3dB gMaxDB sla σBar m θ₀ φ₀ s ≤ 1 := by
  have _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hσBar)
  have _ := isProbabilityMeasure_corridorUniformMeasure hL hR
  rw [condLaplaceSensingFactor_eq_prod_integral hL hR hσBar α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ hs]
  exact (integral_mono_ae
    (integrable_sensingKernel_prod hL hR hσBar α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ hs)
    (integrable_const 1) ((ae_fst_pos_exp_prod L R σBar).mono fun p hp ↦
      sensingKernel_le_one α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ hs hp.le p.2)).trans_eq (by simp)

/-- Lemma 2 (`eqLTs`, Eq. 5) & Appendix B (`eqLTproof`, Eq. 13) for deterministic tracked UE
location `w₀`: the conditional MGF of normalized clutter `sensingClutterNormGiven` at `-s`
equals `condLaplaceSensingFormula`. -/
theorem condLaplace_sensing_given_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L R σBar : ℝ} (hL : 0 < L) (hR : 0 < R) (hσBar : 0 < σBar)
    {N m : ℕ} (hm : 1 ≤ m) (α θ3dB φ3dB gMaxDB sla : ℝ) (w₀ : EuclideanSpace ℝ (Fin 3))
    {s : ℝ} (hs : 0 ≤ s) {wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)}
    {hS σ : Fin (N - 1) → Ω → ℝ}
    (hInd : iIndepFun (fun i ω ↦ (wS i ω, hS i ω, σ i ω)) P)
    (hIndFad : ∀ i, (fun ω ↦ (wS i ω, σ i ω)) ⟂ᵢ[P] hS i) (hIndRcs : ∀ i, wS i ⟂ᵢ[P] σ i)
    (hwS : ∀ i, HasLaw (wS i) (corridorUniformMeasure L R) P)
    (hhS : ∀ i, HasLaw (hS i) (gammaMeasure (m : ℝ) m) P)
    (hσ : ∀ i, HasLaw (σ i) (expMeasure σBar⁻¹) P) :
    mgf (sensingClutterNormGiven α θ3dB φ3dB gMaxDB sla w₀ wS hS σ) P (-s) =
      condLaplaceSensingFormula L R α θ3dB φ3dB gMaxDB sla σBar N m
        (sphPolar w₀) (sphAzimuth w₀) s := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hσBar)
  have _ := isProbabilityMeasure_corridorUniformMeasure hL hR
  have _ := isProbabilityMeasure_gammaMeasure hm_pos hm_pos
  let μ := (expMeasure σBar⁻¹).prod (corridorUniformMeasure L R)
  have _ : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure _ _
  let term : EuclideanSpace ℝ (Fin 3) × ℝ × ℝ → ℝ := fun q ↦
    antennaGain3GPP (sphPolar q.1) (sphPolar w₀) (sphAzimuth q.1) (sphAzimuth w₀)
      θ3dB φ3dB gMaxDB sla ^ 2 * q.2.1 * q.2.2 * pathLoss α ‖q.1‖ ^ 2
  have hterm_meas : Measurable term :=
    ((((measurable_gain_point (sphPolar w₀) (sphAzimuth w₀) θ3dB φ3dB gMaxDB sla).comp
      measurable_fst).pow_const 2).mul (measurable_fst.comp measurable_snd)).mul
      (measurable_snd.comp measurable_snd) |>.mul
      (((measurable_pathLoss_norm α).comp measurable_fst).pow_const 2)
  let Y : Fin (N - 1) → Ω → ℝ := fun i ω ↦ term (wS i ω, hS i ω, σ i ω)
  have hY_sum : sensingClutterNormGiven α θ3dB φ3dB gMaxDB sla w₀ wS hS σ = ∑ i, Y i := by
    funext ω; rw [sensingClutterNormGiven_def, Finset.sum_apply]
  have hY_ae : ∀ i, AEMeasurable (Y i) P := fun i ↦
    hterm_meas.comp_aemeasurable
      ((hwS i).aemeasurable.prodMk ((hhS i).aemeasurable.prodMk (hσ i).aemeasurable))
  have hY_ind : iIndepFun Y P := hInd.comp (fun _ ↦ term) (fun _ ↦ hterm_meas)
  rw [hY_sum, hY_ind.mgf_sum₀ hY_ae Finset.univ]
  let c : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦
    s * p.1 * antennaGain3GPP (sphPolar p.2) (sphPolar w₀) (sphAzimuth p.2) (sphAzimuth w₀)
      θ3dB φ3dB gMaxDB sla ^ 2 * pathLoss α ‖p.2‖ ^ 2
  have hc_meas : Measurable c :=
    ((measurable_const.mul measurable_fst).mul
      (((measurable_gain_point (sphPolar w₀) (sphAzimuth w₀) θ3dB φ3dB gMaxDB sla).comp
        measurable_snd).pow_const 2)).mul
      (((measurable_pathLoss_norm α).comp measurable_snd).pow_const 2)
  have hc_nn : ∀ᵐ p ∂μ, 0 ≤ c p :=
    (ae_fst_pos_exp_prod L R σBar).mono fun p hp ↦ by have := hp.le; dsimp only [c]; positivity
  have hfactor : ∀ i : Fin (N - 1), mgf (Y i) P (-s) =
      condLaplaceSensingFactor L R α θ3dB φ3dB gMaxDB sla σBar m
        (sphPolar w₀) (sphAzimuth w₀) s := by
    intro i
    have hlaw_all := ((hIndFad i).comp measurable_swap measurable_id).hasLaw_prod
      ((hIndRcs i).symm.hasLaw_prod (hσ i) (hwS i)) (hhS i)
    have hψ_meas : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ ↦
        Real.exp (-c q.1 * q.2)) :=
      Real.measurable_exp.comp ((hc_meas.comp measurable_fst).neg.mul measurable_snd)
    have hfun : (fun ω ↦ Real.exp (-s * Y i ω)) =
        (fun q : (ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ ↦ Real.exp (-c q.1 * q.2)) ∘
          fun ω ↦ ((σ i ω, wS i ω), hS i ω) := by
      funext ω; simp only [Function.comp_apply, c, Y, term]; congr 1; ring
    rw [mgf, hfun, hlaw_all.integral_comp hψ_meas.aestronglyMeasurable,
      integral_prod_exp_neg_gamma μ hm c hc_meas hc_nn,
      condLaplaceSensingFactor_eq_prod_integral hL hR hσBar α θ3dB φ3dB gMaxDB sla m
        (sphPolar w₀) (sphAzimuth w₀) hs]
  simp_rw [hfactor]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, condLaplaceSensingFormula_def]

/-- Conditional expectation formulation of Lemma 2 (`eqLTs`, Eq. 5) with random tracked UE
location `w₀`: conditioning `exp (-s * I_s^norm)` on `σ(w₀)` gives `condLaplaceSensingFormula`
evaluated at `(sphPolar (w₀ ω), sphAzimuth (w₀ ω))`. -/
theorem condExp_exp_neg_sensingClutterNorm_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L R σBar : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hσBar : 0 < σBar) {N m : ℕ} (hm : 1 ≤ m) (α θ3dB φ3dB gMaxDB sla : ℝ)
    {s : ℝ} (hs : 0 ≤ s) {w₀ : Ω → EuclideanSpace ℝ (Fin 3)}
    {wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)} {hS σ : Fin (N - 1) → Ω → ℝ}
    (hw₀ : Measurable w₀) (hIndW₀ : w₀ ⟂ᵢ[P] (fun ω i ↦ (wS i ω, hS i ω, σ i ω)))
    (hInd : iIndepFun (fun i ω ↦ (wS i ω, hS i ω, σ i ω)) P)
    (hIndFad : ∀ i, (fun ω ↦ (wS i ω, σ i ω)) ⟂ᵢ[P] hS i) (hIndRcs : ∀ i, wS i ⟂ᵢ[P] σ i)
    (hwS : ∀ i, HasLaw (wS i) (corridorUniformMeasure L R) P)
    (hhS : ∀ i, HasLaw (hS i) (gammaMeasure (m : ℝ) m) P)
    (hσ : ∀ i, HasLaw (σ i) (expMeasure σBar⁻¹) P) :
    P[fun ω ↦ Real.exp (-s * sensingClutterNorm α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω) |
        MeasurableSpace.comap w₀ inferInstance] =ᵐ[P]
      fun ω ↦ condLaplaceSensingFormula L R α θ3dB φ3dB gMaxDB sla σBar N m
        (sphPolar (w₀ ω)) (sphAzimuth (w₀ ω)) s := by
  let Z : Ω → Fin (N - 1) → EuclideanSpace ℝ (Fin 3) × ℝ × ℝ :=
    fun ω i ↦ (wS i ω, hS i ω, σ i ω)
  have hZ_ae : AEMeasurable Z P := aemeasurable_pi_iff.mpr fun i ↦
    (hwS i).aemeasurable.prodMk ((hhS i).aemeasurable.prodMk (hσ i).aemeasurable)
  let F : EuclideanSpace ℝ (Fin 3) ×
      (Fin (N - 1) → EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) → ℝ := fun q ↦
    Real.exp (-s * ∑ i : Fin (N - 1),
      antennaGain3GPP (sphPolar (q.2 i).1) (sphPolar q.1) (sphAzimuth (q.2 i).1)
        (sphAzimuth q.1) θ3dB φ3dB gMaxDB sla ^ 2 *
        (q.2 i).2.1 * (q.2 i).2.2 * pathLoss α ‖(q.2 i).1‖ ^ 2)
  have hF_meas : Measurable F := by
    refine Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_))
    have hzi : Measurable (fun q : EuclideanSpace ℝ (Fin 3) ×
        (Fin (N - 1) → EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) ↦ q.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact (((((measurable_gain_pair θ3dB φ3dB gMaxDB sla).comp
      ((measurable_fst.comp hzi).prodMk measurable_fst)).pow_const 2).mul
        (measurable_fst.comp (measurable_snd.comp hzi))).mul
      (measurable_snd.comp (measurable_snd.comp hzi))).mul
      (((measurable_pathLoss_norm α).comp (measurable_fst.comp hzi)).pow_const 2)
  have hF_eq : (fun ω ↦ Real.exp (-s * sensingClutterNorm α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω)) =
      fun ω ↦ F (w₀ ω, Z ω) := by funext ω; simp only [F, Z, sensingClutterNorm_def]
  have hbound : ∀ᵐ ω ∂P, ‖F (w₀ ω, Z ω)‖ ≤ 1 := by
    filter_upwards [ae_nonneg_of_hasLaw_gamma hhS, ae_nonneg_of_hasLaw_exp hσ] with ω hhω hσω
    rw [← congrFun hF_eq ω, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (sensingClutterNorm_nonneg hhω hσω)
  rw [hF_eq]
  refine (condExp_comap_eq_integral_of_indep hw₀ hZ_ae hIndW₀ hF_meas hbound).trans
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hmgf_eq : (∫ x, F (w₀ ω, Z x) ∂P) =
      mgf (sensingClutterNormGiven α θ3dB φ3dB gMaxDB sla (w₀ ω) wS hS σ) P (-s) := by
    rw [mgf]; congr 1; funext x; simp only [F, Z, sensingClutterNormGiven_def]
  dsimp only
  rw [hmgf_eq]
  exact condLaplace_sensing_given_eq hL hR hσBar hm α θ3dB φ3dB gMaxDB sla (w₀ ω) hs
    hInd hIndFad hIndRcs hwS hhS hσ

/-! ### 4. Case 1 Normalization Discrepancy (`I_s` vs. `I_s^norm`) -/

/-- Exact conditional Laplace transform of the unnormalized clutter power
`sensingClutterPowerGiven` (`main_v2.tex:203`): it rescales `s` by `radarScale pₜ wl`. -/
theorem condLaplace_sensing_unnormalized_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L R σBar : ℝ} (hL : 0 < L) (hR : 0 < R) (hσBar : 0 < σBar)
    {N m : ℕ} (hm : 1 ≤ m) {pₜ : ℝ} (hpₜ : 0 ≤ pₜ) (wl α θ3dB φ3dB gMaxDB sla : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin 3)) {s : ℝ} (hs : 0 ≤ s)
    {wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)} {hS σ : Fin (N - 1) → Ω → ℝ}
    (hInd : iIndepFun (fun i ω ↦ (wS i ω, hS i ω, σ i ω)) P)
    (hIndFad : ∀ i, (fun ω ↦ (wS i ω, σ i ω)) ⟂ᵢ[P] hS i) (hIndRcs : ∀ i, wS i ⟂ᵢ[P] σ i)
    (hwS : ∀ i, HasLaw (wS i) (corridorUniformMeasure L R) P)
    (hhS : ∀ i, HasLaw (hS i) (gammaMeasure (m : ℝ) m) P)
    (hσ : ∀ i, HasLaw (σ i) (expMeasure σBar⁻¹) P) :
    mgf (sensingClutterPowerGiven pₜ wl α θ3dB φ3dB gMaxDB sla w₀ wS hS σ) P (-s) =
      condLaplaceSensingFormula L R α θ3dB φ3dB gMaxDB sla σBar N m
        (sphPolar w₀) (sphAzimuth w₀) (radarScale pₜ wl * s) := by
  have hfun : sensingClutterPowerGiven pₜ wl α θ3dB φ3dB gMaxDB sla w₀ wS hS σ = fun ω ↦
      radarScale pₜ wl * sensingClutterNormGiven α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω :=
    funext fun ω ↦ sensingClutterPowerGiven_def pₜ wl α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω
  rw [hfun, mgf_const_mul, mul_neg]
  exact condLaplace_sensing_given_eq hL hR hσBar hm α θ3dB φ3dB gMaxDB sla w₀
    (mul_nonneg (radarScale_nonneg hpₜ wl) hs) hInd hIndFad hIndRcs hwS hhS hσ

/-- Local finiteness instance for `JCASChannel N` so product-measure APIs stay module-scoped. -/
local instance instFintypeJCASChannel (N : ℕ) : Fintype (JCASChannel N) :=
  Fintype.ofEquiv (Fin 4 ⊕ (Fin 5 × Fin (N - 1)))
    { toFun := fun
        | Sum.inl 0 => .trackedLoc | Sum.inl 1 => .trackedSensingFading
        | Sum.inl 2 => .trackedCommFading | Sum.inl 3 => .trackedRCS
        | Sum.inr (0, i) => .sensingLoc i | Sum.inr (1, i) => .commLoc i
        | Sum.inr (2, i) => .sensingFading i | Sum.inr (3, i) => .commFading i
        | Sum.inr (4, i) => .sensingRCS i
      invFun := fun
        | .trackedLoc => Sum.inl 0 | .trackedSensingFading => Sum.inl 1
        | .trackedCommFading => Sum.inl 2 | .trackedRCS => Sum.inl 3
        | .sensingLoc i => Sum.inr (0, i) | .commLoc i => Sum.inr (1, i)
        | .sensingFading i => Sum.inr (2, i) | .commFading i => Sum.inr (3, i)
        | .sensingRCS i => Sum.inr (4, i)
      left_inv := fun x ↦ by rcases x with a | ⟨a, i⟩ <;> fin_cases a <;> rfl
      right_inv := fun c ↦ by cases c <;> rfl }

private def jcasChannelMeasure (L R σBar : ℝ) (m N : ℕ) :
    (c : JCASChannel N) → Measure (jcasChannelType N c)
  | .trackedLoc | .sensingLoc _ | .commLoc _ => corridorUniformMeasure L R
  | .trackedSensingFading | .trackedCommFading | .sensingFading _ | .commFading _ =>
      gammaMeasure (m : ℝ) m
  | .trackedRCS | .sensingRCS _ => expMeasure σBar⁻¹

private lemma isProbabilityMeasure_jcasChannelMeasure {L R σBar : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hσBar : 0 < σBar) {m N : ℕ} (hm : 1 ≤ m) (c : JCASChannel N) :
    IsProbabilityMeasure (jcasChannelMeasure L R σBar m N c) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  cases c with
  | trackedLoc | sensingLoc _ | commLoc _ => exact isProbabilityMeasure_corridorUniformMeasure hL hR
  | trackedSensingFading | trackedCommFading | sensingFading _ | commFading _ =>
      exact isProbabilityMeasure_gammaMeasure hm_pos hm_pos
  | trackedRCS | sensingRCS _ => exact isProbabilityMeasure_expMeasure (inv_pos.mpr hσBar)

/-- Canonical product probability measure on `∀ c : JCASChannel N, jcasChannelType N c`
realizing all independent spatial, fading, and RCS random variables jointly. -/
def jcasProductMeasure (L R σBar : ℝ) (m N : ℕ) :
    Measure (∀ c : JCASChannel N, jcasChannelType N c) :=
  Measure.pi (jcasChannelMeasure L R σBar m N)

theorem jcasProductMeasure_def (L R σBar : ℝ) (m N : ℕ) :
    jcasProductMeasure L R σBar m N =
      Measure.pi fun c : JCASChannel N ↦
        (match c with
        | .trackedLoc | .sensingLoc _ | .commLoc _ => corridorUniformMeasure L R
        | .trackedSensingFading | .trackedCommFading | .sensingFading _ | .commFading _ =>
            gammaMeasure (m : ℝ) m
        | .trackedRCS | .sensingRCS _ => expMeasure σBar⁻¹ : Measure (jcasChannelType N c)) := by
  rw [jcasProductMeasure]; congr 1

/-- For positive parameters and `1 ≤ m`, `jcasProductMeasure` is a probability measure. -/
theorem isProbabilityMeasure_jcasProductMeasure {L R σBar : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hσBar : 0 < σBar) {m N : ℕ} (hm : 1 ≤ m) :
    IsProbabilityMeasure (jcasProductMeasure L R σBar m N) := by
  have _ := isProbabilityMeasure_jcasChannelMeasure (N := N) hL hR hσBar hm
  rw [jcasProductMeasure]; infer_instance

/-- The coordinate evaluations under `jcasProductMeasure` form an independent family. -/
theorem iIndepFun_eval_jcasProductMeasure {L R σBar : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hσBar : 0 < σBar) {m N : ℕ} (hm : 1 ≤ m) :
    iIndepFun (fun (c : JCASChannel N) (ω : ∀ j : JCASChannel N, jcasChannelType N j) ↦ ω c)
      (jcasProductMeasure L R σBar m N) := by
  have _ := isProbabilityMeasure_jcasChannelMeasure (N := N) hL hR hσBar hm
  rw [jcasProductMeasure]
  exact ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)

/-- Each coordinate evaluation `ω ↦ ω c` under `jcasProductMeasure` has its prescribed marginal
law. -/
theorem hasLaw_eval_jcasProductMeasure {L R σBar : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hσBar : 0 < σBar) {m N : ℕ} (hm : 1 ≤ m) (c : JCASChannel N) :
    HasLaw (fun ω : ∀ j : JCASChannel N, jcasChannelType N j ↦ ω c)
      (match c with
      | .trackedLoc | .sensingLoc _ | .commLoc _ => corridorUniformMeasure L R
      | .trackedSensingFading | .trackedCommFading | .sensingFading _ | .commFading _ =>
          gammaMeasure (m : ℝ) m
      | .trackedRCS | .sensingRCS _ => expMeasure σBar⁻¹ : Measure (jcasChannelType N c))
      (jcasProductMeasure L R σBar m N) := by
  have _ := isProbabilityMeasure_jcasChannelMeasure (N := N) hL hR hσBar hm
  rw [jcasProductMeasure]
  convert (MeasureTheory.measurePreserving_eval (jcasChannelMeasure L R σBar m N) c).hasLaw
  cases c <;> rfl

/-- Counterexample for Case 1 normalization discrepancy (`main_v2.tex:203` vs. `eqLTs`,
`main_v2.tex:234`): on the Section IV parameter values with `pₜ = 1`, `wl = 1`, `s = 1`, the
Laplace transform of unnormalized `sensingClutterPowerGiven` is strictly different from
`condLaplaceSensingFormula`. -/
theorem exists_unnormalized_sensingClutter_laplace_ne :
    let L : ℝ := 100
    let R : ℝ := 5
    let α : ℝ := 2.2
    let m : ℕ := 2
    let N : ℕ := 10
    let σBar : ℝ := 0.7
    let θ3dB : ℝ := Real.pi / 4
    let φ3dB : ℝ := Real.pi / 4
    let gMaxDB : ℝ := 8
    let sla : ℝ := 30
    let pₜ : ℝ := 1
    let wl : ℝ := 1
    let s : ℝ := 1
    let w₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)) (hS σ : Fin (N - 1) → Ω → ℝ),
      iIndepFun (fun i ω ↦ (wS i ω, hS i ω, σ i ω)) P ∧
      (∀ i, (fun ω ↦ (wS i ω, σ i ω)) ⟂ᵢ[P] hS i) ∧ (∀ i, wS i ⟂ᵢ[P] σ i) ∧
      (∀ i, HasLaw (wS i) (corridorUniformMeasure L R) P) ∧
      (∀ i, HasLaw (hS i) (gammaMeasure (m : ℝ) m) P) ∧
      (∀ i, HasLaw (σ i) (expMeasure σBar⁻¹) P) ∧
      mgf (sensingClutterPowerGiven pₜ wl α θ3dB φ3dB gMaxDB sla w₀ wS hS σ) P (-s) ≠
        condLaplaceSensingFormula L R α θ3dB φ3dB gMaxDB sla σBar N m
          (sphPolar w₀) (sphAzimuth w₀) s := by
  intro L R α m N σBar θ3dB φ3dB gMaxDB sla pₜ wl s w₀
  have ⟨hL, hR, hσBar, hpₜ, hs, hm⟩ :
      0 < L ∧ 0 < R ∧ 0 < σBar ∧ 0 ≤ pₜ ∧ 0 ≤ s ∧ 1 ≤ m := by
    norm_num [L, R, σBar, pₜ, s, m]
  let Ω : Type := ∀ c : JCASChannel N, jcasChannelType N c
  let P : Measure Ω := jcasProductMeasure L R σBar m N
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_jcasProductMeasure hL hR hσBar hm
  let wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3) := fun i ω ↦ ω (.sensingLoc i)
  let hS : Fin (N - 1) → Ω → ℝ := fun i ω ↦ ω (.sensingFading i)
  let σ : Fin (N - 1) → Ω → ℝ := fun i ω ↦ ω (.sensingRCS i)
  let fam := jcasChannelFamily (fun ω : Ω ↦ ω .trackedLoc) wS (fun i ω ↦ ω (.commLoc i))
    (fun ω ↦ ω .trackedSensingFading) (fun ω ↦ ω .trackedCommFading) hS
    (fun i ω ↦ ω (.commFading i)) (fun ω ↦ ω .trackedRCS) σ
  have hfam_meas (c : JCASChannel N) : AEMeasurable (fam c) P := by
    cases c <;> exact (measurable_pi_apply _).aemeasurable
  have hfam_ind : iIndepFun fam P := by
    convert iIndepFun_eval_jcasProductMeasure hL hR hσBar hm using 1; funext c ω; cases c <;> rfl
  have hInd := iIndepFun_sensingInterferers hfam_meas hfam_ind
  have hIndFad := indepFun_sensingLoc_rcs_sensingFading hfam_meas hfam_ind
  have hIndRcs := indepFun_sensingLoc_sensingRCS hfam_ind
  have hwS (i : Fin (N - 1)) := hasLaw_eval_jcasProductMeasure hL hR hσBar hm (.sensingLoc i)
  have hhS (i : Fin (N - 1)) := hasLaw_eval_jcasProductMeasure hL hR hσBar hm (.sensingFading i)
  have hσLaw (i : Fin (N - 1)) := hasLaw_eval_jcasProductMeasure hL hR hσBar hm (.sensingRCS i)
  refine ⟨Ω, inferInstance, P, hP, wS, hS, σ, hInd, hIndFad, hIndRcs, hwS, hhS, hσLaw, ?_⟩
  rw [condLaplace_sensing_unnormalized_eq hL hR hσBar hm hpₜ wl α θ3dB φ3dB gMaxDB sla w₀ hs
    hInd hIndFad hIndRcs hwS hhS hσLaw]
  have hcs_nn : 0 ≤ radarScale pₜ wl * s := mul_nonneg (radarScale_nonneg hpₜ wl) hs
  have hc_lt1 : radarScale pₜ wl * s < 1 := by
    rw [radarScale_def, show pₜ * wl ^ 2 = 1 by norm_num [pₜ, wl], show s = 1 from rfl, mul_one]
    exact (div_lt_one (by positivity)).mpr
      (by nlinarith [Real.pi_gt_three, sq_nonneg (4 * Real.pi)])
  let μ := (expMeasure σBar⁻¹).prod (corridorUniformMeasure L R)
  have _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hσBar)
  have _ := isProbabilityMeasure_corridorUniformMeasure hL hR
  let f1 := fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
    sensingKernel α θ3dB φ3dB gMaxDB sla m (sphPolar w₀) (sphAzimuth w₀) s p.1 p.2
  let f2 := fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
    sensingKernel α θ3dB φ3dB gMaxDB sla m (sphPolar w₀) (sphAzimuth w₀)
      (radarScale pₜ wl * s) p.1 p.2
  have hf1_int := integrable_sensingKernel_prod hL hR hσBar α θ3dB φ3dB gMaxDB sla m
    (sphPolar w₀) (sphAzimuth w₀) hs
  have hf2_int := integrable_sensingKernel_prod hL hR hσBar α θ3dB φ3dB gMaxDB sla m
    (sphPolar w₀) (sphAzimuth w₀) hcs_nn
  have hdiff_pos_ae : ∀ᵐ p ∂μ, 0 < f2 p - f1 p := by
    filter_upwards [ae_fst_pos_exp_prod L R σBar,
      Measure.quasiMeasurePreserving_snd.ae (ae_ne_zero_corridorUniformMeasure L R)]
      with p hpσ hpw
    set g := antennaGain3GPP (sphPolar p.2) (sphPolar w₀) (sphAzimuth p.2) (sphAzimuth w₀)
      θ3dB φ3dB gMaxDB sla
    set l := pathLoss α ‖p.2‖
    have hg_pos : 0 < g ^ 2 := sq_pos_of_pos (antennaGain3GPP_pos _ _ _ _ _ _ _ _)
    have hl_pos : 0 < l ^ 2 := sq_pos_of_pos (pathLoss_pos α (norm_pos_iff.mpr hpw))
    have hb2_pos : 0 < 1 + radarScale pₜ wl * s * p.1 * g ^ 2 * l ^ 2 / (m : ℝ) :=
      add_pos_of_pos_of_nonneg one_pos (by positivity)
    have hb_lt : 1 + radarScale pₜ wl * s * p.1 * g ^ 2 * l ^ 2 / (m : ℝ) <
        1 + s * p.1 * g ^ 2 * l ^ 2 / (m : ℝ) := by
      linarith [mul_pos (sub_pos.mpr (by simpa [s] using hc_lt1))
        (show 0 < p.1 * g ^ 2 * l ^ 2 / (m : ℝ) by positivity)]
    refine sub_pos.mpr ?_
    dsimp only [f1, f2, sensingKernel]
    rw [Real.rpow_neg (hb2_pos.trans hb_lt).le, Real.rpow_neg hb2_pos.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hb2_pos _)
      (Real.rpow_lt_rpow hb2_pos.le hb_lt (Nat.cast_pos.mpr hm))
  have hsupp_pos : 0 < μ (Function.support (f2 - f1)) := pos_iff_ne_zero.mpr fun h0 ↦ by
    have hz : ∀ᵐ p ∂μ, f2 p - f1 p = 0 := ae_iff.mpr (by simpa [Function.support] using h0)
    have hfalse : ∀ᵐ p ∂μ, False := by filter_upwards [hdiff_pos_ae, hz] with p hp hzp; linarith
    exact one_ne_zero ((measure_univ (μ := μ)).symm.trans (by simpa using ae_iff.mp hfalse))
  have hfac_lt : condLaplaceSensingFactor L R α θ3dB φ3dB gMaxDB sla σBar m (sphPolar w₀)
        (sphAzimuth w₀) s <
      condLaplaceSensingFactor L R α θ3dB φ3dB gMaxDB sla σBar m (sphPolar w₀) (sphAzimuth w₀)
        (radarScale pₜ wl * s) := by
    rw [condLaplaceSensingFactor_eq_prod_integral hL hR hσBar α θ3dB φ3dB gMaxDB sla m
        (sphPolar w₀) (sphAzimuth w₀) hs, condLaplaceSensingFactor_eq_prod_integral hL hR hσBar
        α θ3dB φ3dB gMaxDB sla m (sphPolar w₀) (sphAzimuth w₀) hcs_nn, ← sub_pos]
    change 0 < (∫ p, f2 p ∂μ) - ∫ p, f1 p ∂μ
    rw [← integral_sub hf2_int hf1_int]
    exact (integral_pos_iff_support_of_nonneg_ae
      (hdiff_pos_ae.mono fun _ h ↦ h.le) (hf2_int.sub hf1_int)).mpr hsupp_pos
  rw [condLaplaceSensingFormula_def, condLaplaceSensingFormula_def]
  exact ne_of_gt (pow_lt_pow_left₀ hfac_lt (condLaplaceSensingFactor_nonneg hL hR hσBar α θ3dB φ3dB
    gMaxDB sla m (sphPolar w₀) (sphAzimuth w₀) hs) (by decide : N - 1 ≠ 0))

/-! ### 5. Lemma 3 (`eqLTc` Eq. 7): Conditional Communication Interference Laplace Transform -/

private def commKernel (α θ3dB φ3dB gMaxDB sla : ℝ) (m : ℕ) (θ₀ φ₀ s : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 + s * antennaGain3GPP (sphPolar w) θ₀ (sphAzimuth w) φ₀ θ3dB φ3dB gMaxDB sla *
    pathLoss α ‖w‖ / (m : ℝ)) ^ (-(m : ℝ))

private lemma measurable_commKernel (α θ3dB φ3dB gMaxDB sla : ℝ) (m : ℕ) (θ₀ φ₀ s : ℝ) :
    Measurable (commKernel α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ s) :=
  (measurable_const.add (((measurable_const.mul
    (measurable_gain_point θ₀ φ₀ θ3dB φ3dB gMaxDB sla)).mul
      (measurable_pathLoss_norm α)).div_const _)).pow_const (-(m : ℝ))

private lemma commKernel_nonneg (α θ3dB φ3dB gMaxDB sla : ℝ) (m : ℕ) (θ₀ φ₀ : ℝ)
    {s : ℝ} (hs : 0 ≤ s) (w : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ commKernel α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ s w := by
  have := (antennaGain3GPP_pos (sphPolar w) θ₀ (sphAzimuth w) φ₀ θ3dB φ3dB gMaxDB sla).le
  have := pathLoss_nonneg α (norm_nonneg w)
  exact Real.rpow_nonneg (by positivity) _

private lemma commKernel_le_one (α θ3dB φ3dB gMaxDB sla : ℝ) (m : ℕ) (θ₀ φ₀ : ℝ)
    {s : ℝ} (hs : 0 ≤ s) (w : EuclideanSpace ℝ (Fin 3)) :
    commKernel α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ s w ≤ 1 := by
  have := (antennaGain3GPP_pos (sphPolar w) θ₀ (sphAzimuth w) φ₀ θ3dB φ3dB gMaxDB sla).le
  have := pathLoss_nonneg α (norm_nonneg w)
  have : 0 ≤ s * antennaGain3GPP (sphPolar w) θ₀ (sphAzimuth w) φ₀ θ3dB φ3dB gMaxDB sla *
      pathLoss α ‖w‖ / (m : ℝ) := by positivity
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)

private lemma integrable_commKernel {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    (α θ3dB φ3dB gMaxDB sla : ℝ) (m : ℕ) (θ₀ φ₀ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (commKernel α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ s) (corridorUniformMeasure L R) := by
  have _ := isProbabilityMeasure_corridorUniformMeasure hL hR
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_commKernel α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ s).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (commKernel_nonneg α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ hs w)]
  exact commKernel_le_one α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ hs w

/-- Representation of `condLaplaceCommFactor` as a spatial integral over
`corridorUniformMeasure L R`. -/
theorem condLaplaceCommFactor_eq_integral {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    (α θ3dB φ3dB gMaxDB sla : ℝ) (m : ℕ) (θ₀ φ₀ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    condLaplaceCommFactor L R α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ s =
      ∫ w, (1 + s * antennaGain3GPP (sphPolar w) θ₀ (sphAzimuth w) φ₀ θ3dB φ3dB gMaxDB sla *
        pathLoss α ‖w‖ / (m : ℝ)) ^ (-(m : ℝ)) ∂corridorUniformMeasure L R := by
  have hint := integrable_commKernel hL hR α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ hs
  change condLaplaceCommFactor L R α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ s =
    ∫ w, commKernel α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ s w ∂corridorUniformMeasure L R
  rw [corridorUniform_integral_eq_spherical hL hR hint, condLaplaceCommFactor_def]
  refine (integral_sph_Icc_congr L R _ _ fun θ hθ φ hφ r hr ↦ ?_).symm
  rw [smul_eq_mul, commKernel, norm_sphToCart hr.1.le θ φ,
    sphPolar_sphToCart hr.1 ⟨hθ.1.le, hθ.2.le⟩ φ, sphAzimuth_sphToCart hr.1 hθ hφ]
  ring

theorem condLaplaceCommFactor_nonneg {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    (α θ3dB φ3dB gMaxDB sla : ℝ) (m : ℕ) (θ₀ φ₀ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ condLaplaceCommFactor L R α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ s := by
  rw [condLaplaceCommFactor_eq_integral hL hR α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ hs]
  exact integral_nonneg (commKernel_nonneg α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ hs)

theorem condLaplaceCommFactor_le_one {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    (α θ3dB φ3dB gMaxDB sla : ℝ) (m : ℕ) (θ₀ φ₀ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    condLaplaceCommFactor L R α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ s ≤ 1 := by
  have _ := isProbabilityMeasure_corridorUniformMeasure hL hR
  rw [condLaplaceCommFactor_eq_integral hL hR α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ hs]
  exact (integral_mono (integrable_commKernel hL hR α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ hs)
    (integrable_const 1) (commKernel_le_one α θ3dB φ3dB gMaxDB sla m θ₀ φ₀ hs)).trans_eq
    (by simp)

/-- Lemma 3 (`eqLTc`, Eq. 7) for deterministic tracked UE location `w₀`: the conditional MGF of
`commInterferenceGiven` at `-s` equals `condLaplaceCommFormula`. -/
theorem condLaplace_comm_given_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L R : ℝ} (hL : 0 < L) (hR : 0 < R) {N m : ℕ} (hm : 1 ≤ m)
    (α θ3dB φ3dB gMaxDB sla : ℝ) (w₀ : EuclideanSpace ℝ (Fin 3)) {s : ℝ} (hs : 0 ≤ s)
    {wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)} {hC : Fin (N - 1) → Ω → ℝ}
    (hInd : iIndepFun (fun i ω ↦ (wC i ω, hC i ω)) P) (hIndWC : ∀ i, wC i ⟂ᵢ[P] hC i)
    (hwC : ∀ i, HasLaw (wC i) (corridorUniformMeasure L R) P)
    (hhC : ∀ i, HasLaw (hC i) (gammaMeasure (m : ℝ) m) P) :
    mgf (commInterferenceGiven α θ3dB φ3dB gMaxDB sla w₀ wC hC) P (-s) =
      condLaplaceCommFormula L R α θ3dB φ3dB gMaxDB sla N m
        (sphPolar w₀) (sphAzimuth w₀) s := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have _ := isProbabilityMeasure_corridorUniformMeasure hL hR
  have _ := isProbabilityMeasure_gammaMeasure hm_pos hm_pos
  let term : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun q ↦
    antennaGain3GPP (sphPolar q.1) (sphPolar w₀) (sphAzimuth q.1) (sphAzimuth w₀)
      θ3dB φ3dB gMaxDB sla * q.2 * pathLoss α ‖q.1‖
  have hterm_meas : Measurable term :=
    (((measurable_gain_point (sphPolar w₀) (sphAzimuth w₀) θ3dB φ3dB gMaxDB sla).comp
      measurable_fst).mul measurable_snd).mul ((measurable_pathLoss_norm α).comp measurable_fst)
  let Y : Fin (N - 1) → Ω → ℝ := fun i ω ↦ term (wC i ω, hC i ω)
  have hY_sum : commInterferenceGiven α θ3dB φ3dB gMaxDB sla w₀ wC hC = ∑ i, Y i := by
    funext ω; rw [commInterferenceGiven_def, Finset.sum_apply]
  have hY_ae : ∀ i, AEMeasurable (Y i) P := fun i ↦
    hterm_meas.comp_aemeasurable ((hwC i).aemeasurable.prodMk (hhC i).aemeasurable)
  have hY_ind : iIndepFun Y P := hInd.comp (fun _ ↦ term) (fun _ ↦ hterm_meas)
  rw [hY_sum, hY_ind.mgf_sum₀ hY_ae Finset.univ]
  let c : EuclideanSpace ℝ (Fin 3) → ℝ := fun w ↦
    s * antennaGain3GPP (sphPolar w) (sphPolar w₀) (sphAzimuth w) (sphAzimuth w₀)
      θ3dB φ3dB gMaxDB sla * pathLoss α ‖w‖
  have hc_meas : Measurable c :=
    (measurable_const.mul (measurable_gain_point (sphPolar w₀) (sphAzimuth w₀)
      θ3dB φ3dB gMaxDB sla)).mul (measurable_pathLoss_norm α)
  have hc_nn : ∀ᵐ w ∂corridorUniformMeasure L R, 0 ≤ c w := Filter.Eventually.of_forall fun w ↦ by
    have := (antennaGain3GPP_pos (sphPolar w) (sphPolar w₀)
      (sphAzimuth w) (sphAzimuth w₀) θ3dB φ3dB gMaxDB sla).le
    have := pathLoss_nonneg α (norm_nonneg w); dsimp only [c]; positivity
  have hfactor : ∀ i : Fin (N - 1), mgf (Y i) P (-s) =
      condLaplaceCommFactor L R α θ3dB φ3dB gMaxDB sla m (sphPolar w₀) (sphAzimuth w₀) s := by
    intro i
    have hlaw_prod := (hIndWC i).hasLaw_prod (hwC i) (hhC i)
    have hψ_meas : Measurable (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ Real.exp (-c q.1 * q.2)) :=
      Real.measurable_exp.comp ((hc_meas.comp measurable_fst).neg.mul measurable_snd)
    have hfun : (fun ω ↦ Real.exp (-s * Y i ω)) =
        (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ Real.exp (-c q.1 * q.2)) ∘
          fun ω ↦ (wC i ω, hC i ω) := by
      funext ω; simp only [Function.comp_apply, c, Y, term]; congr 1; ring
    rw [mgf, hfun, hlaw_prod.integral_comp hψ_meas.aestronglyMeasurable,
      integral_prod_exp_neg_gamma (corridorUniformMeasure L R) hm c hc_meas hc_nn,
      condLaplaceCommFactor_eq_integral hL hR α θ3dB φ3dB gMaxDB sla m
        (sphPolar w₀) (sphAzimuth w₀) hs]
  simp_rw [hfactor]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, condLaplaceCommFormula_def]

/-- Conditional expectation formulation of Lemma 3 (`eqLTc`, Eq. 7) with random tracked UE
location `w₀`: conditioning `exp (-s * I_c)` on `σ(w₀)` gives `condLaplaceCommFormula`
evaluated at `(sphPolar (w₀ ω), sphAzimuth (w₀ ω))`. -/
theorem condExp_exp_neg_commInterference_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L R : ℝ} (hL : 0 < L) (hR : 0 < R) {N m : ℕ} (hm : 1 ≤ m)
    (α θ3dB φ3dB gMaxDB sla : ℝ) {s : ℝ} (hs : 0 ≤ s) {w₀ : Ω → EuclideanSpace ℝ (Fin 3)}
    {wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)} {hC : Fin (N - 1) → Ω → ℝ}
    (hw₀ : Measurable w₀) (hIndW₀ : w₀ ⟂ᵢ[P] (fun ω i ↦ (wC i ω, hC i ω)))
    (hInd : iIndepFun (fun i ω ↦ (wC i ω, hC i ω)) P) (hIndWC : ∀ i, wC i ⟂ᵢ[P] hC i)
    (hwC : ∀ i, HasLaw (wC i) (corridorUniformMeasure L R) P)
    (hhC : ∀ i, HasLaw (hC i) (gammaMeasure (m : ℝ) m) P) :
    P[fun ω ↦ Real.exp (-s * commInterference α θ3dB φ3dB gMaxDB sla w₀ wC hC ω) |
        MeasurableSpace.comap w₀ inferInstance] =ᵐ[P]
      fun ω ↦ condLaplaceCommFormula L R α θ3dB φ3dB gMaxDB sla N m
        (sphPolar (w₀ ω)) (sphAzimuth (w₀ ω)) s := by
  let Z : Ω → Fin (N - 1) → EuclideanSpace ℝ (Fin 3) × ℝ := fun ω i ↦ (wC i ω, hC i ω)
  have hZ_ae : AEMeasurable Z P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hwC i).aemeasurable.prodMk (hhC i).aemeasurable
  let F : EuclideanSpace ℝ (Fin 3) × (Fin (N - 1) → EuclideanSpace ℝ (Fin 3) × ℝ) → ℝ :=
    fun q ↦ Real.exp (-s * ∑ i : Fin (N - 1),
      antennaGain3GPP (sphPolar (q.2 i).1) (sphPolar q.1) (sphAzimuth (q.2 i).1)
        (sphAzimuth q.1) θ3dB φ3dB gMaxDB sla * (q.2 i).2 * pathLoss α ‖(q.2 i).1‖)
  have hF_meas : Measurable F := by
    refine Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_))
    have hzi : Measurable (fun q : EuclideanSpace ℝ (Fin 3) ×
        (Fin (N - 1) → EuclideanSpace ℝ (Fin 3) × ℝ) ↦ q.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact (((measurable_gain_pair θ3dB φ3dB gMaxDB sla).comp
      ((measurable_fst.comp hzi).prodMk measurable_fst)).mul (measurable_snd.comp hzi)).mul
      ((measurable_pathLoss_norm α).comp (measurable_fst.comp hzi))
  have hF_eq : (fun ω ↦ Real.exp (-s * commInterference α θ3dB φ3dB gMaxDB sla w₀ wC hC ω)) =
      fun ω ↦ F (w₀ ω, Z ω) := by funext ω; simp only [F, Z, commInterference_def]
  have hbound : ∀ᵐ ω ∂P, ‖F (w₀ ω, Z ω)‖ ≤ 1 := by
    filter_upwards [ae_nonneg_of_hasLaw_gamma hhC] with ω hhω
    rw [← congrFun hF_eq ω, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (commInterference_nonneg hhω)
  rw [hF_eq]
  refine (condExp_comap_eq_integral_of_indep hw₀ hZ_ae hIndW₀ hF_meas hbound).trans
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hmgf_eq : (∫ x, F (w₀ ω, Z x) ∂P) =
      mgf (commInterferenceGiven α θ3dB φ3dB gMaxDB sla (w₀ ω) wC hC) P (-s) := by
    rw [mgf]; congr 1; funext x; simp only [F, Z, commInterferenceGiven_def]
  dsimp only
  rw [hmgf_eq]
  exact condLaplace_comm_given_eq hL hR hm α θ3dB φ3dB gMaxDB sla (w₀ ω) hs
    hInd hIndWC hwC hhC

end

end Papers.arxiv_2610_01359

end
