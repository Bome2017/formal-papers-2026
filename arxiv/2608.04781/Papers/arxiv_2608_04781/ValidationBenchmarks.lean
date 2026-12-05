module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khanh Chau Le, Thi My Kieu Tran, "A phase
   field model of coupled crack and dislocations: emission, blunting, and the necessity of
   dissipative toughening", arXiv:2608.04781 (v1), https://arxiv.org/abs/2608.04781v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04781.ChordCriterion
public import Papers.arxiv_2608_04781.NumericalCertificates

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Parameter Calibration, Limit Validations, and Coupled Shielding Brackets

Formalization of Section 2.4 (Table 1 dimensionless tungsten calibration), Section 5 (Griffith
limit under kinematic slip suppression $\beta \equiv 0$, exact $4\ell \ln 2$ half-maximum AT2
damage band width, positive-lag surfing rule, and linear-load scaling of the analytic nucleation
threshold on the pinned unit square), and Section 6.1–6.2 (two-stage load regime partition,
quantitative stress-intensity shielding bracket $1.22\text{--}1.73$, and non-vacuity witnesses on
the notched disk) from `arXiv:2608.04781v1` (`PCD_F.tex`) under standard Lean axioms.

## Source correspondence (`PCD_F.tex`)

- `\label{sec:model-param}`, `Table 1`: `tungsten_coupled_moduli`, `tungsten_nucl_moduli`,
  `griffithLoad_eq_sqrt`, `tungsten_griffithLoad_bracket`, `tungsten_notchTipRadius_lt_quarter_ell`.
- `\label{sec:val-griffith}`, B.5: `griffithFunctional`,
  `totalEnergyFunctional_zero_slip_eq_griffith`, `at2BandWidth`,
  `volume_at2Profile_gt_half`, `surfingLag`, `positive_lag_tip_behind_center`.
- `\label{sec:val-nucl}`, `\eqref{eq:domain}`: `unitSquare`, `notchedDisk_measurableSet`,
  `notchedDisk_nonempty`, `chordPotential_linearLoad`, `chordOsc_linearLoad`,
  `analyticNucleationLoad`, `analyticNucleationLoad_criterion_iff`.
- `\label{sec:coupled-seq}`, `App. B.6`:
  `twoStage_regime_partition`, `coupled_tungsten_shielding_bracket`,
  `traveling_dislocEnergy_lt_preGrowth`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped Interval

namespace Papers.arxiv_2608_04781

/-! ### 1. Dimensionless Tungsten Parameter Calibration (`\label{sec:model-param}`, Table 1) -/

section ParameterCalibration

/-- Coupled tungsten calibration (`Table 1`): for $\ell_d = 0.02$ and $k = 0.03$,
$q_c = 6 \times 10^{-4}\mu$ and $c_2 = 1.2 \times 10^{-5}\mu$. -/
theorem tungsten_coupled_moduli (mu : ℝ) :
    thresholdModulus mu 0.03 1 (1 / 0.02) = 6e-4 * mu ∧
      hardeningModulus mu 0.03 1 (1 / 0.02) = 1.2e-5 * mu := by
  rw [thresholdModulus_def, hardeningModulus_def, dislocLength_def]
  constructor <;> ring

/-- Nucleation-validation parameter set (`Table 1`): for $\ell_d = 0.02$ and $k = 0.42$,
$q_c = 8.4 \times 10^{-3}\mu$ and $c_2 = 1.68 \times 10^{-4}\mu$. -/
theorem tungsten_nucl_moduli (mu : ℝ) :
    thresholdModulus mu 0.42 1 (1 / 0.02) = 8.4e-3 * mu ∧
      hardeningModulus mu 0.42 1 (1 / 0.02) = 1.68e-4 * mu := by
  rw [thresholdModulus_def, hardeningModulus_def, dislocLength_def]
  constructor <;> ring

/-- Dimensionless sharp-crack Griffith load formula
$\kappa_c = \frac{\sqrt{E' G_c}}{\mu} = \sqrt{\frac{2 (G_c / \mu)}{1 - \nu}}$ for $\mu > 0$
and $\nu < 1$. -/
theorem griffithLoad_eq_sqrt {mu nu Gc : ℝ} (hmu : 0 < mu) (hnu : nu < 1) :
    griffithLoad mu nu Gc = Real.sqrt (2 * (Gc / mu) / (1 - nu)) := by
  have h1nu : 0 < 1 - nu := sub_pos.mpr hnu
  rw [griffithLoad_def, planeStrainModulus_def]
  have hsq : Real.sqrt (2 * mu / (1 - nu) * Gc) =
      mu * Real.sqrt (2 * (Gc / mu) / (1 - nu)) := by
    rw [show 2 * mu / (1 - nu) * Gc = mu ^ 2 * (2 * (Gc / mu) / (1 - nu)) by field_simp,
      Real.sqrt_mul (sq_nonneg mu), Real.sqrt_sq hmu.le]
  rw [hsq, mul_div_cancel_left₀ _ hmu.ne']

/-- Quantitative tungsten Griffith load bracket: for $\mu > 0$,
$\nu = 0.30$, and $G_c = 3.2 \times 10^{-4} \mu$, $0.0302 < \kappa_c < 0.0303$. -/
theorem tungsten_griffithLoad_bracket {mu : ℝ} (hmu : 0 < mu) :
    0.0302 < griffithLoad mu 0.30 (3.2e-4 * mu) ∧
      griffithLoad mu 0.30 (3.2e-4 * mu) < 0.0303 := by
  rw [griffithLoad_eq_sqrt hmu (by norm_num),
    mul_div_cancel_right₀ _ hmu.ne']
  have hlo : (0.0302 : ℝ) = Real.sqrt (0.0302 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
  have hhi : (0.0303 : ℝ) = Real.sqrt (0.0303 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
  constructor
  · rw [hlo]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [hhi]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Sharp-crack notch root radius check: for $\epsilon = 0.05$,
$L_0 = 1$, and $\ell = 0.02$, $\rho_{\rm tip} = 2.5 \times 10^{-3} < \ell / 4$. -/
theorem tungsten_notchTipRadius_lt_quarter_ell :
    notchTipRadius 0.05 1 = 2.5e-3 ∧ notchTipRadius 0.05 1 < (0.02 : ℝ) / 4 := by
  rw [notchTipRadius_def]
  constructor <;> norm_num

end ParameterCalibration

/-! ### 2. Griffith Limit, AT2 Band Width $4\ell\ln 2$, and Surfing Lag
-/

section GriffithLimitAndBandWidth

/-- Pure AT2 brittle fracture energy functional $J_{\mathrm{Griffith}}[\mathbf{u}, \alpha] =
\int_\Omega \big[g(\alpha)\psi_e(\boldsymbol{\varepsilon}(\mathbf{u})) +
\psi_c(\alpha, \nabla\alpha)\big]\,da$ obtained when slip is kinematically suppressed. -/
noncomputable def griffithFunctional (lam mu eta Gc ell : ℝ)
    (μΩ : Measure (EuclideanSpace ℝ (Fin 2))) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (α : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ x in Ω, (degradation eta (α x) * elasticEnergyDensity lam mu (totalStrain u x) +
    fractureEnergyDensity Gc ell (α x) (‖fderiv ℝ α x‖ ^ 2)) ∂μΩ

lemma griffithFunctional_def (lam mu eta Gc ell : ℝ)
    (μΩ : Measure (EuclideanSpace ℝ (Fin 2))) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (α : EuclideanSpace ℝ (Fin 2) → ℝ) :
    griffithFunctional lam mu eta Gc ell μΩ Ω u α =
      ∫ x in Ω, (degradation eta (α x) * elasticEnergyDensity lam mu (totalStrain u x) +
        fractureEnergyDensity Gc ell (α x) (‖fderiv ℝ α x‖ ^ 2)) ∂μΩ := by
  rw [griffithFunctional]

/-- **Griffith Limit**: suppressing plastic slip ($\beta \equiv 0$)
reduces the total coupled functional $J[\mathbf{u}, 0, \alpha]$ identically to the regularized
AT2 Griffith fracture functional $J_{\mathrm{Griffith}}[\mathbf{u}, \alpha]$. -/
theorem totalEnergyFunctional_zero_slip_eq_griffith (lam mu eta φ qc c2 Gc ell : ℝ)
    (μΩ : Measure (EuclideanSpace ℝ (Fin 2))) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (α : EuclideanSpace ℝ (Fin 2) → ℝ) :
    totalEnergyFunctional lam mu eta φ qc c2 Gc ell μΩ Ω u (fun _ ↦ 0) α =
      griffithFunctional lam mu eta Gc ell μΩ Ω u α := by
  rw [totalEnergyFunctional_def, griffithFunctional_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hel : elasticStrain φ u (fun _ ↦ 0) x = totalStrain u x := by
    ext i j; simp [elasticStrain_def, plasticStrain_def]
  rw [hel, slipDirDeriv_zero, dislocEnergyDensity_zero, add_zero]

/-- Theoretical full width at half maximum $w_{1/2} = 4\ell \ln 2$ of the optimal 1D AT2
damage band $\alpha(d) = e^{-|d|/(2\ell)}$ (`Table 1` caption). -/
noncomputable def at2BandWidth (ell : ℝ) : ℝ := 4 * ell * Real.log 2

lemma at2BandWidth_def (ell : ℝ) : at2BandWidth ell = 4 * ell * Real.log 2 := by
  rw [at2BandWidth]

/-- **Exact AT2 half-maximum band width (`Table 1`)**: for $\ell > 0$, the 1D Lebesgue measure of
the half-maximum core $\{d \in \mathbb{R} \mid \alpha(d) > 1/2\}$ equals $4\ell \ln 2$. -/
theorem volume_at2Profile_gt_half {ell : ℝ} (hell : 0 < ell) :
    volume {d : ℝ | (1 / 2 : ℝ) < at2Profile ell d} = ENNReal.ofReal (at2BandWidth ell) := by
  have hset : {d : ℝ | (1 / 2 : ℝ) < at2Profile ell d} =
      Ioo (-(2 * ell * Real.log 2)) (2 * ell * Real.log 2) := by
    ext d; simp only [mem_ofPred_eq, mem_Ioo, at2Profile_gt_half_iff hell, abs_lt]
  rw [hset, Real.volume_Ioo, at2BandWidth_def]
  congr 1; ring

/-- Lag $\Delta x_{\mathrm{lag}} = x_{\mathrm{center}} - x_{\mathrm{tip}}$ of the crack tip behind
the moving surfing load center (`\label{sec:num-load}`, Appendix B.5). -/
def surfingLag (xCenter xTip : ℝ) : ℝ := xCenter - xTip

lemma surfingLag_def (xCenter xTip : ℝ) : surfingLag xCenter xTip = xCenter - xTip := by
  rw [surfingLag]

/-- **Positive-lag rule (Appendix B.5)**: $\Delta x_{\mathrm{lag}} > 0$ holds if and only if
the crack tip strictly trails the moving load center ($x_{\mathrm{tip}} < x_{\mathrm{center}}$). -/
theorem positive_lag_tip_behind_center (xCenter xTip : ℝ) :
    0 < surfingLag xCenter xTip ↔ xTip < xCenter := by
  rw [surfingLag_def, sub_pos]

end GriffithLimitAndBandWidth

/-! ### 3. Pinned-Square Nucleation Threshold & Notched-Disk Non-Vacuity
-/

section NucleationValidationAndNonVacuity

/-- Open unit square single-crystal domain $(0, 1) \times (0, 1)$ used in the quantitative
nucleation-threshold validation (`\label{sec:val-nucl}`, Table 1). -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1}

lemma mem_unitSquare_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitSquare ↔ 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1 := by rfl

/-- Measurability of the notched-disk domain $\Omega = \mathcal{D} \setminus \mathcal{C}$
(`\eqref{eq:domain}`). -/
theorem notchedDisk_measurableSet (eps : ℝ) : MeasurableSet (notchedDisk eps) := by
  have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  have hD : IsClosed (outerDisk) := by
    have heq : outerDisk = {p : EuclideanSpace ℝ (Fin 2) | p 0 ^ 2 + p 1 ^ 2 ≤ 1} := by
      ext p; exact mem_outerDisk_iff p
    rw [heq]
    exact isClosed_le (hc0.pow 2 |>.add (hc1.pow 2)) continuous_const
  have hC : IsClosed (ellipticNotch eps) := by
    have heq : ellipticNotch eps =
        {p : EuclideanSpace ℝ (Fin 2) | (p 0 + 1) ^ 2 + p 1 ^ 2 / eps ^ 2 ≤ 1} := by
      ext p; exact mem_ellipticNotch_iff eps p
    rw [heq]
    exact isClosed_le (((hc0.add continuous_const).pow 2).add ((hc1.pow 2).div_const _))
      continuous_const
  rw [notchedDisk_def]
  exact hD.measurableSet.diff hC.measurableSet

/-- **Non-vacuity witness on the notched disk (`\eqref{eq:domain}`)**: for every $\epsilon \in
(0, 1)$, the point $\mathbf{x}_* = (1/2, 0)$ lies strictly inside $\Omega = \mathcal{D} \setminus
\mathcal{C}$, establishing joint non-vacuity of the domain and variational functionals. -/
theorem notchedDisk_nonempty (eps : ℝ) : (notchedDisk eps).Nonempty :=
  ⟨WithLp.toLp 2 ![1 / 2, 0], aheadTip_mem_notchedDisk (by norm_num) (by norm_num)⟩

/-- Linearity of the chord potential $Q_{\bar v}(s) = \int_0^s \bar v\,\tau_0(s')\,ds' =
\bar v\,Q_1(s)$ under proportional boundary loading $\tau = \bar v\,\tau_0$. -/
theorem chordPotential_linearLoad (vBar : ℝ) (τ₀ : ℝ → ℝ) (s : ℝ) :
    chordPotential (fun s' ↦ vBar * τ₀ s') s = vBar * chordPotential τ₀ s := by
  rw [chordPotential_def, chordPotential_def, intervalIntegral.integral_const_mul]

/-- Linear load scaling of chord oscillation: $\mathrm{osc}_{[0,L]} Q_{\bar v} =
|\bar v|\,\mathrm{osc}_{[0,L]} Q_1$. -/
theorem chordOsc_linearLoad {vBar L : ℝ} (hL : 0 ≤ L)
    {τ₀ : ℝ → ℝ} (hτ₀ : ContinuousOn τ₀ (Icc 0 L)) :
    chordOsc (chordPotential (fun s' ↦ vBar * τ₀ s')) L =
      |vBar| * chordOsc (chordPotential τ₀) L := by
  have hQ₀ := continuousOn_chordPotential hL hτ₀
  have hcont_lin : ContinuousOn (fun s' ↦ vBar * τ₀ s') (Icc 0 L) :=
    continuousOn_const.mul hτ₀
  have hQv := continuousOn_chordPotential hL hcont_lin
  refine le_antisymm ?_ ?_
  · refine chordOsc_le_of_forall_abs_sub hL hQv fun s₁ hs₁ s₂ hs₂ ↦ ?_
    rw [chordPotential_linearLoad, chordPotential_linearLoad, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_chordOsc hL hQ₀ hs₁ hs₂) (abs_nonneg _)
  · obtain ⟨smin, hsmin_mem, smax, hsmax_mem, _, _, _, _, hosc₀⟩ :=
      chordOsc_eq_sub_extremizers hL hQ₀
    have h1 := abs_sub_le_chordOsc hL hQv hsmax_mem hsmin_mem
    rw [chordPotential_linearLoad, chordPotential_linearLoad, ← mul_sub, abs_mul,
      ← hosc₀, abs_of_nonneg (chordOsc_nonneg hL hQ₀)] at h1
    exact h1

/-- Analytic single-chord nucleation load $\bar v_{\mathrm{nucl}} =
\frac{2 q_c}{\mathrm{osc}_{[0,L]} Q_1}$. -/
noncomputable def analyticNucleationLoad (qc osc₁ : ℝ) : ℝ := 2 * qc / osc₁

lemma analyticNucleationLoad_def (qc osc₁ : ℝ) :
    analyticNucleationLoad qc osc₁ = 2 * qc / osc₁ := by
  rw [analyticNucleationLoad]

/-- **Linear-scaling nucleation threshold equivalence**: on a
pinned–pinned chord $[0, L]$ ($0 < L$) with $\mathrm{osc}_{[0,L]} Q_1 > 0$, proportional load
$\tau = \bar v\,\tau_0$ satisfies the $C^1$ nucleation criterion iff
$|\bar v| \le \bar v_{\mathrm{nucl}} = \frac{2 q_c}{\mathrm{osc}_{[0,L]} Q_1}$. -/
theorem analyticNucleationLoad_criterion_iff {vBar L qc : ℝ} (hL : 0 < L)
    {τ₀ : ℝ → ℝ} (hτ₀ : ContinuousOn τ₀ (Icc 0 L))
    (hosc_pos : 0 < chordOsc (chordPotential τ₀) L) :
    (∀ v : ℝ → ℝ, ContDiff ℝ 1 v → v 0 = 0 → v L = 0 →
      |∫ s in (0 : ℝ)..L, (vBar * τ₀ s) * v s| ≤ qc * ∫ s in (0 : ℝ)..L, |deriv v s|) ↔
      |vBar| ≤ analyticNucleationLoad qc (chordOsc (chordPotential τ₀) L) := by
  have hcont_lin : ContinuousOn (fun s' ↦ vBar * τ₀ s') (Icc 0 L) :=
    continuousOn_const.mul hτ₀
  rw [pinnedPinned_c1_iff_chordOsc hL hcont_lin,
    chordOsc_linearLoad hL.le hτ₀, analyticNucleationLoad_def, le_div_iff₀ hosc_pos]

end NucleationValidationAndNonVacuity

/-! ### 4. Two-Stage Coupled Response and Shielding Bracket -/

section CoupledShieldingAndTwoStage

/-- **Two-stage load regime partition**:
when $0 < \kappa_{\mathrm{emit}} < \kappa_c < \kappa_{\mathrm{init}}$, the non-negative load axis
$[0, \infty)$ decomposes into three disjoint ordered regimes: purely elastic
$[0, \kappa_{\mathrm{emit}})$, first-stage band emission and tip blunting
$[\kappa_{\mathrm{emit}}, \kappa_{\mathrm{init}})$, and second-stage crack growth with a
traveling cluster $[\kappa_{\mathrm{init}}, \infty)$. -/
theorem twoStage_regime_partition {kappaEmit kappaC kappaInit : ℝ}
    (hemit : 0 < kappaEmit) (hord1 : kappaEmit < kappaC) (hord2 : kappaC < kappaInit) :
    Disjoint (Ico 0 kappaEmit) (Ico kappaEmit kappaInit) ∧
      Disjoint (Ico kappaEmit kappaInit) (Ici kappaInit) ∧
      Ico 0 kappaEmit ∪ Ico kappaEmit kappaInit ∪ Ici kappaInit = Ici 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
  · rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, show kappaInit ≤ x from hx2]
  · ext x; simp only [mem_union, mem_Ico, mem_Ici]
    constructor
    · rintro ((⟨h0, _⟩ | ⟨h1, _⟩) | h2) <;> linarith [hemit, hord1, hord2]
    · intro h0
      by_cases h1 : x < kappaEmit
      · exact Or.inl (Or.inl ⟨h0, h1⟩)
      · push Not at h1
        by_cases h2 : x < kappaInit
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · push Not at h2; exact Or.inr h2

/-- **Quantitative coupled shielding bracket (`\label{sec:coupled-dipole}`, Appendix B.6)**:
in the coupled tungsten benchmark ($G_{\mathrm{hold}} = 1.5\,G_c$ without crack growth and
$G_{\mathrm{init}} = 3.0\,G_c$ at initiation), the normalized stress-intensity ratios satisfy
$1.22 < \kappa_{\mathrm{hold}} / \kappa_c < 1.23$ and
$1.73 < \kappa_{\mathrm{init}} / \kappa_c < 1.74$, yielding a shielding elevation
$\Delta K_{\mathrm{shield}} / \kappa_c \ge \sqrt{1.5} - 1 > 0.22$. -/
theorem coupled_tungsten_shielding_bracket {mu nu Gc kappaHold kappaInit : ℝ}
    (hmu : 0 < mu) (hnu : nu < 1) (hGc : 0 < Gc)
    (hkHold : 0 ≤ kappaHold) (hkInit : 0 ≤ kappaInit)
    (hG_hold : energyReleaseRate mu nu kappaHold = 1.5 * Gc)
    (hG_init : energyReleaseRate mu nu kappaInit = 3.0 * Gc) :
    1.22 < kappaHold / griffithLoad mu nu Gc ∧
      kappaHold / griffithLoad mu nu Gc < 1.23 ∧
      1.73 < kappaInit / griffithLoad mu nu Gc ∧
      kappaInit / griffithLoad mu nu Gc < 1.74 ∧
      0.22 < shieldingIncrement mu nu Gc kappaInit / griffithLoad mu nu Gc := by
  have hE : 0 < planeStrainModulus mu nu := by
    rw [planeStrainModulus_def]; have : 0 < 1 - nu := sub_pos.mpr hnu; positivity
  have hκc : 0 < griffithLoad mu nu Gc := by rw [griffithLoad_def]; positivity
  rw [energyReleaseRate_def] at hG_hold hG_init
  have hratio_hold : kappaHold / griffithLoad mu nu Gc = Real.sqrt 1.5 := by
    have hsq : (kappaHold / griffithLoad mu nu Gc) ^ 2 = 1.5 := by
      rw [div_pow, griffithLoad_def, div_pow, Real.sq_sqrt (by positivity)]
      have h1 : (mu * kappaHold) ^ 2 = 1.5 * Gc * planeStrainModulus mu nu :=
        (div_eq_iff hE.ne').mp hG_hold
      calc kappaHold ^ 2 / (planeStrainModulus mu nu * Gc / mu ^ 2)
          = (mu * kappaHold) ^ 2 / (planeStrainModulus mu nu * Gc) := by field_simp
        _ = (1.5 * Gc * planeStrainModulus mu nu) / (planeStrainModulus mu nu * Gc) := by rw [h1]
        _ = 1.5 := by field_simp
    rw [← Real.sqrt_sq (div_nonneg hkHold hκc.le), hsq]
  have hratio_init : kappaInit / griffithLoad mu nu Gc = Real.sqrt 3.0 := by
    have hsq : (kappaInit / griffithLoad mu nu Gc) ^ 2 = 3.0 := by
      rw [div_pow, griffithLoad_def, div_pow, Real.sq_sqrt (by positivity)]
      have h1 : (mu * kappaInit) ^ 2 = 3.0 * Gc * planeStrainModulus mu nu :=
        (div_eq_iff hE.ne').mp hG_init
      calc kappaInit ^ 2 / (planeStrainModulus mu nu * Gc / mu ^ 2)
          = (mu * kappaInit) ^ 2 / (planeStrainModulus mu nu * Gc) := by field_simp
        _ = (3.0 * Gc * planeStrainModulus mu nu) / (planeStrainModulus mu nu * Gc) := by rw [h1]
        _ = 3.0 := by field_simp
    rw [← Real.sqrt_sq (div_nonneg hkInit hκc.le), hsq]
  have hs15_lo : (1.22 : ℝ) < Real.sqrt 1.5 := by
    have h : (1.22 : ℝ) = Real.sqrt (1.22 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs15_hi : Real.sqrt 1.5 < 1.23 := by
    have h : (1.23 : ℝ) = Real.sqrt (1.23 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs30_lo : (1.73 : ℝ) < Real.sqrt 3.0 := by
    have h : (1.73 : ℝ) = Real.sqrt (1.73 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs30_hi : Real.sqrt 3.0 < 1.74 := by
    have h : (1.74 : ℝ) = Real.sqrt (1.74 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsh : shieldingIncrement mu nu Gc kappaInit / griffithLoad mu nu Gc =
      kappaInit / griffithLoad mu nu Gc - 1 := by
    rw [shieldingIncrement_def, sub_div, div_self hκc.ne']
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  rw [hsh, hratio_init]; linarith

/-- **Second-stage wake healing energy drop**: when the traveling
cluster retains $56\%$ of the pre-growth stored dislocation energy
($E_{\mathrm{dis}}^{\mathrm{travel}} = 0.56\,E_{\mathrm{dis}}^{\mathrm{pre}}$ with
$E_{\mathrm{dis}}^{\mathrm{pre}} > 0$), the stored dislocation energy strictly decreases upon band
healing while remaining strictly positive. -/
theorem traveling_dislocEnergy_lt_preGrowth {ePre eTravel : ℝ}
    (hePre : 0 < ePre) (hratio : eTravel = 0.56 * ePre) :
    0 < eTravel ∧ eTravel < ePre := by
  rw [hratio]; constructor <;> linarith

end CoupledShieldingAndTwoStage

end Papers.arxiv_2608_04781
