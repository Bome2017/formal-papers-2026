module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taha El Hajji, Lars Sjöberg,
   "Electromagnetic Characterization of Magnetic Ring: Case of Circular Cross-Section Shape",
   arXiv:2606.18270 (v1), https://arxiv.org/abs/2606.18270. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Kelvin
public import Papers.arxiv_2606_18270.BesselFields
public import Papers.arxiv_2606_18270.Geometry

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Primary Complex Impedance, Core and Winding Losses, Admittance, and Apparent Permeability

Formalizes Sections 3.3, 4.6–4.8, 5, and 6 (Eqs. 136–137, 224–301, Table 1) of
`arXiv:2606.18270v1`:

1. **Induced EMF, core impedance, winding AC resistance, and transformer equations
   (Eqs. 136–137, 224–237, 285)**: defines `inducedEmf`, `coreImpedance`, `windingAcResistance`,
   and `totalImpedance`; proves `E₁ = Z_core I`, the wave-number impedance form Eq. (285),
   positivity and the complex Bessel-ratio form of `R_winding`, and the time-harmonic
   transformer voltage and turns-ratio equations.
2. **Losses and complex Poynting energy balance (Eqs. 244, 250, 254, 257)**: defines
   `windingPowerLoss`, `eddyCurrentLoss`, and `hysteresisLoss`; establishes equivalence with the
   3D toroidal volume integrals `∫_Vol σ |E_φ|² dV` and `∫_Vol ω μ'' |H_z|² dV`; and proves the
   complex Poynting balance identity `Z_core ‖I‖² = (P_e + P_h) + j (2 π l_m ω μ' ∫₀ᵃ ρ |H_z|² dρ)`.
3. **Admittance method, `σ → 0⁺` limit, and Eq. (267) erratum + repair (Eqs. 261–268)**:
   defines `coreAdmittance`, `coreConductance`, `coreSusceptance`, and `hysteresisConductance`;
   proves `G_core(σ) → G_h` as `σ → 0⁺` and `‖E₁‖² G_core = P_e + P_h`; proves that Eq. (267)
   (`P_h = |E₁|² G_h`) fails strictly (`‖E₁‖² G_h < P_h`) whenever `0 < μ', μ'', ω, N₁` and
   `I ≠ 0`, instantiated on `compliantCoreWitness`; and proves equality at `μ'' = 0` and
   asymptotic convergence `(‖E₁(σ)‖² G_h) / P_h(σ) → 1` as `σ → 0⁺`.
4. **Apparent permeability and low-frequency scaling (Eqs. 275–301, Table 1, Sec. 6.2–6.3)**:
   defines `apparentPermeability`, proves equivalence with `(l_m / (ω N₁² A)) Im(Z_core)` and
   with the weighted magnetic-energy average `μ' (2 / a²) ∫₀ᵃ ρ ‖J₀(k ρ) / J₀(k a)‖² dρ > 0`,
   and establishes the low-frequency limits as `ω → 0⁺`: `μ_app → μ'`,
   `P_h / ω → (N₁² A / l_m) ‖I‖² μ''`, and `P_e / ω² → (N₁² A² σ ‖μ_c‖² ‖I‖²) / (8 π l_m)`.

All declarations are proved under standard Lean axioms (`#print axioms`).

## Source correspondence

* `main.tex`:
  * Section 3.3 (Eqs. 136–137): `harmonicTransformer_voltage_eq`,
    `harmonicTransformer_turns_ratio`.
  * Section 4.6 (Eqs. 224–237): `inducedEmf`, `coreImpedance`, `inducedEmf_eq_coreImpedance_mul`,
    `windingAcResistance`, `windingAcResistance_pos`, `windingAcResistance_eq_besselRatio_re`,
    `totalImpedance`.
  * Section 4.7 (Eqs. 244–268): `windingPowerLoss`, `eddyCurrentLoss`, `hysteresisLoss`,
    `eddyCurrentLoss_eq_volume_integral`, `hysteresisLoss_eq_volume_integral`,
    `coreImpedance_mul_normSq_eq`, `coreImpedance_re_mul_normSq`, `coreImpedance_im_mul_normSq`,
    `coreAdmittance`, `coreConductance`, `coreSusceptance`, `hysteresisConductance`,
    `tendsto_coreConductance_nhdsGT_zero`, `normSq_inducedEmf_mul_coreConductance`,
    `circuitHysteresisLoss_lt_hysteresisLoss`, `compliantCoreWitness_circuitHysteresisLoss_lt`,
    `circuitHysteresisLoss_eq_of_muLoss_eq_zero`,
    `tendsto_circuitHysteresisLoss_div_hysteresisLoss_nhdsGT_zero`.
  * Section 4.8 & Table 1 (Eqs. 275–301, L318): `coreImpedance_eq_waveNumber_form`,
    `apparentPermeability`, `apparentPermeability_eq_coreImpedance_im`,
    `apparentPermeability_eq_energy_avg`, `apparentPermeability_pos`.
  * Section 6.2–6.3 (L399, L419): `tendsto_apparentPermeability_nhdsGT_zero`,
    `tendsto_hysteresisLoss_div_omega_nhdsGT_zero`,
    `tendsto_eddyCurrentLoss_div_omega_sq_nhdsGT_zero`.

## Formalization Notes

* Section 4.7, Eq. (267) (and Table 1, L320–L321): states `P_h = |E_{1,rms}|² G_h` and
  `P_e = |E_{1,rms}|² (G_core - G_h)` at arbitrary operating frequency. While total core loss
  `P_e + P_h = |E₁|² G_core` holds identically, `|E₁|² G_h < P_h` holds strictly whenever
  `μ', μ'', ω, N₁ > 0` and `I ≠ 0` because skin-effect spatial non-uniformity of `H_z(ρ)`
  makes the Cauchy–Schwarz inequality for `∫₀ᵃ ρ H_z(ρ) dρ` strict. Equality holds at `μ'' = 0`
  and in the low-conductivity limit `(‖E₁(σ)‖² G_h) / P_h(σ) → 1` as `σ → 0⁺`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_18270

open Complex Filter MeasureTheory Set
open scoped Real Topology

/-- Toroidal core obtained by varying the electrical conductivity `σ > 0` while holding geometry
and complex permeability fixed. -/
def coreWithConductivity (c : ToroidalCore) (σ : ℝ) (hσ : 0 < σ) : ToroidalCore where
  innerDiam := c.innerDiam
  outerDiam := c.outerDiam
  permeability := c.permeability
  conductivity := σ
  innerDiam_pos := c.innerDiam_pos
  innerDiam_lt_outerDiam := c.innerDiam_lt_outerDiam
  conductivity_pos := hσ

lemma coreWithConductivity_def (c : ToroidalCore) (σ : ℝ) (hσ : 0 < σ) :
    coreWithConductivity c σ hσ =
      ⟨c.innerDiam, c.outerDiam, c.permeability, σ,
        c.innerDiam_pos, c.innerDiam_lt_outerDiam, hσ⟩ := by rfl

/-! ### Private Analytic & Integral Utilities -/

private lemma integral_ball_radial_real {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ) :
    ∫ z in Metric.ball (0 : ℂ) a, g ‖z‖ =
      (2 * Real.pi) * ∫ ρ in (0 : ℝ)..a, ρ * g ρ := by
  rw [← MeasureTheory.integral_indicator measurableSet_ball,
    ← Complex.integral_comp_polarCoord_symm]
  have heq : Set.EqOn
      (fun p : ℝ × ℝ ↦ p.1 • (Metric.ball (0 : ℂ) a).indicator (fun z ↦ g ‖z‖)
        (Complex.polarCoord.symm p))
      ((Set.Ioo 0 a ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
        (fun p : ℝ × ℝ ↦ p.1 * g p.1))
      polarCoord.target := by
    intro p hp; dsimp only
    rw [polarCoord_target, Set.mem_prod, Set.mem_Ioi] at hp
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
    have hmem_ball : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) a ↔ p.1 < a := by
      rw [Metric.mem_ball, dist_zero_right, hnorm]
    by_cases hpa : p.1 < a
    · have h1 : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) a := hmem_ball.mpr hpa
      have h2 : p ∈ Set.Ioo 0 a ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp.1, hpa⟩, hp.2⟩
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hnorm, smul_eq_mul]
    · have h1 : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) a := by rwa [hmem_ball]
      have h2 : p ∉ Set.Ioo 0 a ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hpa h.1.2
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, smul_zero]
  rw [MeasureTheory.setIntegral_congr_fun polarCoord.open_target.measurableSet heq,
    MeasureTheory.setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  have hinter : polarCoord.target ∩ (Set.Ioo 0 a ×ˢ Set.Ioo (-Real.pi) Real.pi) =
      Set.Ioo 0 a ×ˢ Set.Ioo (-Real.pi) Real.pi := by
    apply Set.inter_eq_right.mpr
    rw [polarCoord_target]
    exact Set.prod_mono Set.Ioo_subset_Ioi_self subset_rfl
  rw [hinter, Measure.volume_eq_prod]
  have hprod := MeasureTheory.setIntegral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) (fun ρ : ℝ ↦ ρ * g ρ) (fun _ : ℝ ↦ (1 : ℝ))
    (Set.Ioo 0 a) (Set.Ioo (-Real.pi) Real.pi)
  simp only [mul_one] at hprod
  rw [hprod, MeasureTheory.setIntegral_const,
    Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]),
    smul_eq_mul, mul_one, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ha.le]
  ring

private lemma besselJ_zero_continuous : Continuous (Complex.besselJ 0) := by
  simpa only [Int.cast_zero] using (Complex.analyticOnNhd_besselJ_int 0).continuous

private lemma besselJ_one_continuous : Continuous (Complex.besselJ 1) := by
  simpa only [Int.cast_one] using (Complex.analyticOnNhd_besselJ_int 1).continuous

private lemma hasDerivAt_besselJ_one_at_zero :
    HasDerivAt (Complex.besselJ 1) (1 / 2 : ℂ) 0 := by
  have hd := Complex.hasDerivAt_besselJ_int 1 0
  simp only [Int.cast_one, sub_self, Complex.besselJ_zero, ↓reduceIte, one_add_one_eq_two,
    OfNat.ofNat_ne_zero, sub_zero] at hd
  exact hd

private def besselJOneDiv (z : ℂ) : ℂ :=
  if z = 0 then (1 / 2 : ℂ) else Complex.besselJ 1 z / z

private lemma besselJ_one_eq_mul_besselJOneDiv (z : ℂ) :
    Complex.besselJ 1 z = z * besselJOneDiv z := by
  by_cases hz : z = 0
  · subst hz; have h0 : Complex.besselJ 1 0 = 0 := by simpa using Complex.besselJ_zero (1 : ℂ)
    simp [h0]
  · simp [besselJOneDiv, hz, mul_div_cancel₀ _ hz]

private lemma besselJOneDiv_continuous : Continuous besselJOneDiv := by
  rw [continuous_iff_continuousAt]; intro z
  by_cases hz : z = 0
  · subst hz; rw [ContinuousAt, besselJOneDiv, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have h0 : Complex.besselJ 1 0 = 0 := by simpa using Complex.besselJ_zero (1 : ℂ)
    have hlim : Tendsto (fun w : ℂ ↦ Complex.besselJ 1 w / w) (𝓝[≠] 0) (𝓝 (1 / 2 : ℂ)) :=
      (hasDerivAt_iff_tendsto_slope.mp hasDerivAt_besselJ_one_at_zero).congr'
        (eventually_mem_nhdsWithin.mono fun w (_ : w ≠ 0) ↦ by
          simp [slope_def_field, h0, sub_zero, div_eq_inv_mul])
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun w hw ↦ ?_
    by_cases hw0 : w = 0
    · subst hw0; simp [besselJOneDiv, hε]
    · simpa [besselJOneDiv, hw0] using hball (Set.mem_compl_singleton_iff.mpr hw0) hw
  · exact ((besselJ_one_continuous.continuousAt.div continuousAt_id hz)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun w (hw : w ≠ 0) ↦ by
        simp [besselJOneDiv, hw])

private lemma tendsto_two_mul_besselJ_one_div :
    Tendsto (fun z : ℂ ↦ 2 * Complex.besselJ 1 z / (z * Complex.besselJ 0 z))
      (𝓝[≠] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun z : ℂ ↦ 2 * besselJOneDiv z / Complex.besselJ 0 z) 0 :=
    (continuousAt_const.mul besselJOneDiv_continuous.continuousAt).div
      besselJ_zero_continuous.continuousAt (by simp [Complex.besselJ_zero])
  have h1 : Tendsto (fun z : ℂ ↦ 2 * besselJOneDiv z / Complex.besselJ 0 z) (𝓝 0) (𝓝 1) := by
    simpa [besselJOneDiv, Complex.besselJ_zero] using hc.tendsto
  refine (h1.mono_left nhdsWithin_le_nhds).congr'
    (eventually_mem_nhdsWithin.mono fun z (hz : z ≠ 0) ↦ ?_)
  dsimp only; rw [besselJ_one_eq_mul_besselJOneDiv z]; field_simp [hz]

private lemma tendsto_canonicalComplexSqrt_zero :
    Tendsto canonicalComplexSqrt (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [Metric.ball_mem_nhds 0 (sq_pos_of_pos hε)] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz; rw [dist_zero_right]
  rw [← sq_lt_sq₀ (norm_nonneg _) hε.le, ← norm_pow, canonicalComplexSqrt_sq]; exact hz

private lemma tendsto_canonicalWaveNumber_nhdsGT_zero_right (ω : ℝ) (μ : ℂ) :
    Tendsto (fun σ : ℝ ↦ canonicalWaveNumber ω μ σ) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous fun σ : ℝ ↦ -(Complex.I * (ω : ℂ) * μ * (σ : ℂ)) := by fun_prop
  have h0 : Tendsto (fun σ : ℝ ↦ waveNumberSq ω μ σ) (𝓝[>] 0) (𝓝 0) := by
    simp only [waveNumberSq_def]; simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  simp only [canonicalWaveNumber_def]; exact tendsto_canonicalComplexSqrt_zero.comp h0

private lemma tendsto_canonicalWaveNumber_nhdsGT_zero_left (μ : ℂ) (σ : ℝ) :
    Tendsto (fun ω : ℝ ↦ canonicalWaveNumber ω μ σ) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous fun ω : ℝ ↦ -(Complex.I * (ω : ℂ) * μ * (σ : ℂ)) := by fun_prop
  have h0 : Tendsto (fun ω : ℝ ↦ waveNumberSq ω μ σ) (𝓝[>] 0) (𝓝 0) := by
    simp only [waveNumberSq_def]; simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  simp only [canonicalWaveNumber_def]; exact tendsto_canonicalComplexSqrt_zero.comp h0

private lemma continuous_complex_param_intervalIntegral_real {a : ℝ} (ha : 0 ≤ a)
    {F : ℂ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous fun k : ℂ ↦ ∫ ρ in (0 : ℝ)..a, F k ρ := by
  have h2 : Continuous fun p : ℝ × ℝ ↦ ∫ ρ in (0 : ℝ)..a, F ⟨p.1, p.2⟩ ρ := by
    rw [continuous_iff_continuousAt]; intro p₀
    have hcomp : IsCompact (Set.Icc (p₀.1 - 1) (p₀.1 + 1) ×ˢ
        Set.Icc (p₀.2 - 1) (p₀.2 + 1) ×ˢ Set.Icc (0 : ℝ) a) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hG : Continuous fun q : ℝ × ℝ × ℝ ↦ F ⟨q.1, q.2.1⟩ q.2.2 := by
      have hmk : Continuous fun q : ℝ × ℝ × ℝ ↦ (⟨q.1, q.2.1⟩ : ℂ) := by
        have heq : (fun q : ℝ × ℝ × ℝ ↦ (⟨q.1, q.2.1⟩ : ℂ)) =
            fun q : ℝ × ℝ × ℝ ↦ (q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I := by
          ext q; apply Complex.ext <;> simp
        rw [heq]; fun_prop
      exact hF.comp (hmk.prodMk (continuous_snd.comp continuous_snd))
    have hunif := Metric.uniformContinuousOn_iff.mp
      (hcomp.uniformContinuousOn_of_continuous hG.continuousOn)
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have ha1 : 0 < a + 1 := by linarith
    obtain ⟨δ, hδ, hball⟩ := hunif (ε / (a + 1)) (div_pos hε ha1)
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds p₀ (lt_min hδ zero_lt_one)) fun p hp ↦ ?_
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hp
    have hp1 : p.1 ∈ Set.Icc (p₀.1 - 1) (p₀.1 + 1) := by
      have h1 := (le_max_left _ _).trans_lt (hp.trans_le (min_le_right _ _))
      rw [abs_lt] at h1; exact ⟨by linarith, by linarith⟩
    have hp2 : p.2 ∈ Set.Icc (p₀.2 - 1) (p₀.2 + 1) := by
      have h2 := (le_max_right _ _).trans_lt (hp.trans_le (min_le_right _ _))
      rw [abs_lt] at h2; exact ⟨by linarith, by linarith⟩
    have hpt : ∀ ρ ∈ Set.Icc (0 : ℝ) a, ‖F ⟨p.1, p.2⟩ ρ - F ⟨p₀.1, p₀.2⟩ ρ‖ ≤ ε / (a + 1) := by
      intro ρ hρ
      have hdist : dist (p.1, p.2, ρ) (p₀.1, p₀.2, ρ) < δ := by
        rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
          sub_self, abs_zero, max_eq_left (abs_nonneg (p.2 - p₀.2))]
        exact hp.trans_le (min_le_left _ _)
      simpa [Real.dist_eq] using (hball (p.1, p.2, ρ) ⟨hp1, hp2, hρ⟩
        (p₀.1, p₀.2, ρ) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hρ⟩ hdist).le
    have hint_p : IntervalIntegrable (fun ρ : ℝ ↦ F ⟨p.1, p.2⟩ ρ) volume 0 a :=
      (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 a
    have hint_p0 : IntervalIntegrable (fun ρ : ℝ ↦ F ⟨p₀.1, p₀.2⟩ ρ) volume 0 a :=
      (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 a
    have hupper : ∫ ρ in (0 : ℝ)..a, (F ⟨p.1, p.2⟩ ρ - F ⟨p₀.1, p₀.2⟩ ρ) ≤ (ε / (a + 1)) * a := by
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
        intervalIntegral.integral_mono_on ha (hint_p.sub hint_p0) intervalIntegrable_const
          (fun ρ hρ ↦ (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hpt ρ hρ))
    have hlower : -((ε / (a + 1)) * a) ≤
        ∫ ρ in (0 : ℝ)..a, (F ⟨p.1, p.2⟩ ρ - F ⟨p₀.1, p₀.2⟩ ρ) := by
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
        intervalIntegral.integral_mono_on ha intervalIntegrable_const (hint_p.sub hint_p0)
          (fun ρ hρ ↦ neg_le_of_abs_le (by simpa [Real.norm_eq_abs] using hpt ρ hρ))
    have hlt : (ε / (a + 1)) * a < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ ha1]; nlinarith
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_p hint_p0, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have heq : (fun k : ℂ ↦ ∫ ρ in (0 : ℝ)..a, F k ρ) =
      fun k : ℂ ↦ ∫ ρ in (0 : ℝ)..a, F ⟨k.re, k.im⟩ ρ := by ext k; simp
  rw [heq]; exact h2.comp (Complex.continuous_re.prodMk Complex.continuous_im)

private lemma continuous_complex_param_intervalIntegral_complex {a : ℝ} (ha : 0 ≤ a)
    {F : ℂ → ℝ → ℂ} (hF : Continuous (Function.uncurry F)) :
    Continuous fun k : ℂ ↦ ∫ ρ in (0 : ℝ)..a, F k ρ := by
  have hre := continuous_complex_param_intervalIntegral_real ha
    (F := fun k ρ ↦ (F k ρ).re) (Complex.continuous_re.comp hF)
  have him := continuous_complex_param_intervalIntegral_real ha
    (F := fun k ρ ↦ (F k ρ).im) (Complex.continuous_im.comp hF)
  have heq : (fun k : ℂ ↦ ∫ ρ in (0 : ℝ)..a, F k ρ) = fun k : ℂ ↦
      ((∫ ρ in (0 : ℝ)..a, (F k ρ).re : ℝ) : ℂ) +
        Complex.I * ((∫ ρ in (0 : ℝ)..a, (F k ρ).im : ℝ) : ℂ) := by
    ext k
    have hint : IntervalIntegrable (fun ρ : ℝ ↦ F k ρ) volume 0 a :=
      (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 a
    have h1 := Complex.reCLM.intervalIntegral_comp_comm hint
    have h2 := Complex.imCLM.intervalIntegral_comp_comm hint
    dsimp only [Complex.reCLM_apply, Complex.imCLM_apply] at h1 h2
    rw [h1, h2, mul_comm Complex.I _, Complex.re_add_im]
  rw [heq]; exact (Complex.continuous_ofReal.comp hre).add
    (continuous_const.mul (Complex.continuous_ofReal.comp him))

private lemma integral_mul_besselJ_zero_normSq_pos {a : ℝ} (ha : 0 < a) (k : ℂ) :
    0 < ∫ ρ in (0 : ℝ)..a, ρ * ‖Complex.besselJ 0 (k * (ρ : ℂ))‖ ^ 2 := by
  have harg : Continuous fun ρ : ℝ ↦ k * (ρ : ℂ) :=
    (continuous_const : Continuous fun _ : ℝ ↦ k).mul Complex.continuous_ofReal
  have hcont : Continuous fun ρ : ℝ ↦ ρ * ‖Complex.besselJ 0 (k * (ρ : ℂ))‖ ^ 2 := by
    have hc := besselJ_zero_continuous.comp harg
    fun_prop
  have hne : ∀ᶠ ρ : ℝ in 𝓝[>] 0, Complex.besselJ 0 (k * (ρ : ℂ)) ≠ 0 :=
    ((besselJ_zero_continuous.comp harg).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).eventually_ne (by simp [Complex.besselJ_zero])
  obtain ⟨r, hrne, hrIoo⟩ := (hne.and (Ioo_mem_nhdsGT ha)).exists
  exact intervalIntegral.integral_pos ha hcont.continuousOn
    (fun ρ hρ ↦ mul_nonneg hρ.1.le (sq_nonneg _))
    ⟨r, Ioo_subset_Icc_self hrIoo, mul_pos hrIoo.1 (sq_pos_of_pos (norm_pos_iff.mpr hrne))⟩

/-! ### 1. Induced EMF, Core Impedance, Winding AC Resistance, & Circuit Equations -/

/-- Primary induced electromotive force `E₁ = j ω N₁ Φ` (Section 4.6, L224). -/
def inducedEmf (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ) (I k : ℂ) : ℂ :=
  Complex.I * (ω : ℂ) * (N₁ : ℂ) * magneticFluxPhi c N₁ I k

lemma inducedEmf_def (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ) (I k : ℂ) :
    inducedEmf c N₁ ω I k = Complex.I * (ω : ℂ) * (N₁ : ℂ) * magneticFluxPhi c N₁ I k := by rfl

/-- Complex impedance of the magnetic core
`Z_core = j ω (N₁² A / l_m) μ_c (2 J₁(k a) / (k a J₀(k a)))` (Eq. 226, Table 1 L319). -/
def coreImpedance (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ) (k : ℂ) : ℂ :=
  Complex.I * (ω : ℂ) * ((N₁ : ℂ) ^ 2 * (c.crossArea : ℂ) / (c.meanPathLength : ℂ)) *
    c.permeability * (2 * Complex.besselJ 1 (k * (c.crossRadius : ℂ)) /
      (k * (c.crossRadius : ℂ) * Complex.besselJ 0 (k * (c.crossRadius : ℂ))))

lemma coreImpedance_def (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ) (k : ℂ) :
    coreImpedance c N₁ ω k =
      Complex.I * (ω : ℂ) * ((N₁ : ℂ) ^ 2 * (c.crossArea : ℂ) / (c.meanPathLength : ℂ)) *
        c.permeability * (2 * Complex.besselJ 1 (k * (c.crossRadius : ℂ)) /
          (k * (c.crossRadius : ℂ) * Complex.besselJ 0 (k * (c.crossRadius : ℂ)))) := by rfl

/-- Primary induced EMF satisfies `E₁ = Z_core I` whenever `k ≠ 0` (Section 4.6, L224). -/
theorem inducedEmf_eq_coreImpedance_mul (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ) (I : ℂ)
    {k : ℂ} (hk : k ≠ 0) :
    inducedEmf c N₁ ω I k = coreImpedance c N₁ ω k * I := by
  rw [inducedEmf_def, magneticFluxPhi_eq c N₁ I hk, coreImpedance_def]
  ring

/-- Wave-number representation of the core impedance (Eq. 285):
`Z_core = -(N₁² A k / (σ a l_m)) (2 J₁(k a) / J₀(k a))` whenever `k² = -j ω μ_c σ`. -/
theorem coreImpedance_eq_waveNumber_form (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ) {k : ℂ}
    (hk : k ^ 2 = waveNumberSq ω c.permeability c.conductivity) :
    coreImpedance c N₁ ω k =
      -((N₁ : ℂ) ^ 2 * (c.crossArea : ℂ) * k /
          ((c.conductivity : ℂ) * (c.crossRadius : ℂ) * (c.meanPathLength : ℂ))) *
        (2 * Complex.besselJ 1 (k * (c.crossRadius : ℂ)) /
          Complex.besselJ 0 (k * (c.crossRadius : ℂ))) := by
  by_cases hk0 : k = 0
  · subst hk0; simp [coreImpedance_def]
  · have ha : (c.crossRadius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.crossRadius_pos.ne'
    have hσ : (c.conductivity : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.conductivity_pos.ne'
    have hlm : (c.meanPathLength : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr c.meanPathLength_pos.ne'
    rw [coreImpedance_def]
    have hsub : Complex.I * (ω : ℂ) * c.permeability * (c.conductivity : ℂ) = -k ^ 2 := by
      rw [hk, waveNumberSq_def]; ring
    by_cases hJ0 : Complex.besselJ 0 (k * (c.crossRadius : ℂ)) = 0
    · simp [hJ0]
    · field_simp [hk0, ha, hσ, hlm, hJ0]
      linear_combination ((N₁ : ℂ) ^ 2 * (c.crossArea : ℂ) *
        Complex.besselJ 1 (k * (c.crossRadius : ℂ))) * hsub

/-- Primary winding AC resistance `R_winding = R_DC * kelvinSkinFactor ξ` accounting for
conductor skin effect via Kelvin functions (Eq. 231). -/
def windingAcResistance (w : ToroidalWinding) : ℝ :=
  w.dcResistance * Real.kelvinSkinFactor w.wireSizeFactor

lemma windingAcResistance_def (w : ToroidalWinding) :
    windingAcResistance w = w.dcResistance * Real.kelvinSkinFactor w.wireSizeFactor := by rfl

/-- Strict positivity `R_winding > 0` for any physical winding configuration. -/
theorem windingAcResistance_pos (w : ToroidalWinding) : 0 < windingAcResistance w :=
  mul_pos w.dcResistance_pos (Real.kelvinSkinFactor_pos w.wireSizeFactor_pos)

/-- Equivalence of the Kelvin-function AC resistance ratio `R_winding / R_DC` with the real part
of `(ξ ζ / 2) J₀(ξ ζ) / J₁(ξ ζ)` where `ζ = exp(3 π i / 4)` (Eq. 231). -/
theorem windingAcResistance_eq_besselRatio_re (w : ToroidalWinding) :
    windingAcResistance w / w.dcResistance =
      (((w.wireSizeFactor : ℂ) * Complex.exp (3 * Real.pi * Complex.I / 4) / 2) *
        Complex.besselJ 0 ((w.wireSizeFactor : ℂ) * Complex.exp (3 * Real.pi * Complex.I / 4)) /
        Complex.besselJ 1
          ((w.wireSizeFactor : ℂ) * Complex.exp (3 * Real.pi * Complex.I / 4))).re := by
  set ξ : ℝ := w.wireSizeFactor
  have hξ : 0 < ξ := w.wireSizeFactor_pos
  have hR : windingAcResistance w / w.dcResistance = Real.kelvinSkinFactor ξ := by
    rw [windingAcResistance_def, mul_div_cancel_left₀ _ w.dcResistance_pos.ne']
  rw [hR, Real.kelvinSkinFactor_def]
  set ζ : ℂ := Complex.exp (3 * Real.pi * Complex.I / 4)
  have hs_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have harg : 3 * (Real.pi : ℂ) * Complex.I / 4 =
      (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have hζ_re : ζ.re = -(Real.sqrt 2)⁻¹ := by
    rw [show ζ = Complex.exp (3 * (Real.pi : ℂ) * Complex.I / 4) from rfl, harg,
      Complex.exp_mul_I, Complex.add_re, Complex.mul_re, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four, inv_eq_one_div]
    congr 1; rw [div_eq_div_iff two_ne_zero hs_ne]; nlinarith [Real.sq_sqrt zero_le_two]
  have hζ_im : ζ.im = (Real.sqrt 2)⁻¹ := by
    rw [show ζ = Complex.exp (3 * (Real.pi : ℂ) * Complex.I / 4) from rfl, harg,
      Complex.exp_mul_I, Complex.add_im, Complex.mul_im, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, zero_add, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_four, inv_eq_one_div, div_eq_div_iff two_ne_zero hs_ne]
    nlinarith [Real.sq_sqrt zero_le_two]
  set u₀ : ℝ := Real.kelvinBer 0 ξ
  set v₀ : ℝ := Real.kelvinBei 0 ξ
  set u₁ : ℝ := Real.kelvinBer 1 ξ
  set v₁ : ℝ := Real.kelvinBei 1 ξ
  have hJ0 : Complex.besselJ 0 ((ξ : ℂ) * ζ) = (u₀ : ℂ) + Complex.I * (v₀ : ℂ) := by
    have h := Real.kelvinBer_add_I_mul_kelvinBei 0 ξ
    rw [Real.kelvinComplex_def] at h; simpa [u₀, v₀, ζ] using h.symm
  have hJ1 : Complex.besselJ 1 ((ξ : ℂ) * ζ) = (u₁ : ℂ) + Complex.I * (v₁ : ℂ) := by
    have h := Real.kelvinBer_add_I_mul_kelvinBei 1 ξ
    rw [Real.kelvinComplex_def] at h; simpa [u₁, v₁, ζ] using h.symm
  have hd_ber : deriv (Real.kelvinBer 0) ξ = (u₁ + v₁) / Real.sqrt 2 :=
    Real.deriv_kelvinBer_zero ξ
  have hd_bei : deriv (Real.kelvinBei 0) ξ = (v₁ - u₁) / Real.sqrt 2 :=
    Real.deriv_kelvinBei_zero ξ
  have hden_eq : deriv (Real.kelvinBer 0) ξ ^ 2 + deriv (Real.kelvinBei 0) ξ ^ 2 =
      u₁ ^ 2 + v₁ ^ 2 := by
    rw [hd_ber, hd_bei]
    calc ((u₁ + v₁) / Real.sqrt 2) ^ 2 + ((v₁ - u₁) / Real.sqrt 2) ^ 2
        = ((u₁ + v₁) ^ 2 + (v₁ - u₁) ^ 2) / Real.sqrt 2 ^ 2 := by ring
      _ = u₁ ^ 2 + v₁ ^ 2 := by rw [hs2]; ring
  have hden_pos : 0 < u₁ ^ 2 + v₁ ^ 2 := by
    rw [← hden_eq]; exact Real.deriv_kelvinBer_sq_add_deriv_kelvinBei_sq_pos hξ
  have hns : Complex.normSq ((u₁ : ℂ) + Complex.I * (v₁ : ℂ)) = u₁ ^ 2 + v₁ ^ 2 := by
    simp [Complex.normSq_apply, sq]
  have hnum_eq : (((ξ : ℂ) * ζ / 2) * ((u₀ : ℂ) + Complex.I * (v₀ : ℂ)) /
      ((u₁ : ℂ) + Complex.I * (v₁ : ℂ))).re =
      ξ * (u₀ * (v₁ - u₁) - v₀ * (u₁ + v₁)) /
        (2 * Real.sqrt 2 * (u₁ ^ 2 + v₁ ^ 2)) := by
    rw [Complex.div_re, hns]
    simp only [Complex.mul_re, Complex.mul_im, Complex.div_ofNat, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
      hζ_re, hζ_im]
    field_simp [hs_ne, hden_pos.ne']
    ring
  rw [hJ0, hJ1, hnum_eq, hden_eq, hd_ber, hd_bei]
  field_simp [hs_ne, hden_pos.ne']

/-- Total primary complex impedance `Z = R_winding + j ω L_leak + Z_core` (Eq. 236). -/
def totalImpedance (c : ToroidalCore) (w : ToroidalWinding) (ω : ℝ) (k : ℂ) : ℂ :=
  (windingAcResistance w : ℂ) + Complex.I * (ω : ℂ) * (w.leakageInductance : ℂ) +
    coreImpedance c w.turnsPrimary ω k

lemma totalImpedance_def (c : ToroidalCore) (w : ToroidalWinding) (ω : ℝ) (k : ℂ) :
    totalImpedance c w ω k =
      (windingAcResistance w : ℂ) + Complex.I * (ω : ℂ) * (w.leakageInductance : ℂ) +
        coreImpedance c w.turnsPrimary ω k := by rfl

/-- Time-harmonic transformer primary KVL equation `V₁ = R_winding i₁ + L_leak di₁/dt + E₁`
for `i₁(t) = I e^{j ω t}`, `E₁ = Z_core I`, and `V₁ = Z I` (Eq. 136). -/
theorem harmonicTransformer_voltage_eq (c : ToroidalCore) (w : ToroidalWinding) (ω : ℝ)
    (I k : ℂ) (t : ℝ) :
    let i₁ : ℝ → ℂ := fun s ↦ I * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))
    (windingAcResistance w : ℂ) * i₁ t + (w.leakageInductance : ℂ) * deriv i₁ t +
      (coreImpedance c w.turnsPrimary ω k * I) *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) =
      (totalImpedance c w ω k * I) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
  intro i₁
  have hd : HasDerivAt i₁
      (I * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (Complex.I * (ω : ℂ)))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (ω : ℂ) * (s : ℂ))
        (Complex.I * (ω : ℂ)) t := by
      simpa using ((hasDerivAt_id' t).ofReal_comp).const_mul (Complex.I * (ω : ℂ))
    exact (hlin.cexp).const_mul I
  rw [hd.deriv, totalImpedance_def]; dsimp [i₁]; ring

/-- Ideal no-load transformer turns-ratio relation `E₁ / N₁ = V₂ / N₂` when
`V₂ = (N₂ / N₁) E₁` and `N₂ ≠ 0` (Eq. 137). -/
theorem harmonicTransformer_turns_ratio (w : ToroidalWinding) (E₁ V₂ : ℂ)
    (hN₂ : w.turnsSecondary ≠ 0)
    (hV₂ : V₂ = ((w.turnsSecondary : ℂ) / (w.turnsPrimary : ℂ)) * E₁) :
    E₁ / (w.turnsPrimary : ℂ) = V₂ / (w.turnsSecondary : ℂ) := by
  have h1 : (w.turnsPrimary : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr w.turnsPrimary_pos.ne'
  have h2 : (w.turnsSecondary : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN₂
  rw [hV₂]; field_simp [h1, h2]

/-! ### 2. Winding & Core Losses and Complex Poynting Energy Balance -/

/-- Winding resistive power loss `P_w = I_rms² R_winding` (Eq. 244). -/
def windingPowerLoss (w : ToroidalWinding) (I_rms : ℝ) : ℝ :=
  I_rms ^ 2 * windingAcResistance w

lemma windingPowerLoss_def (w : ToroidalWinding) (I_rms : ℝ) :
    windingPowerLoss w I_rms = I_rms ^ 2 * windingAcResistance w := by rfl

/-- Nonnegativity of `windingPowerLoss`. -/
theorem windingPowerLoss_nonneg (w : ToroidalWinding) (I_rms : ℝ) :
    0 ≤ windingPowerLoss w I_rms :=
  mul_nonneg (sq_nonneg I_rms) (windingAcResistance_pos w).le

/-- Eddy-current core power loss
`P_e = (2 π l_m ‖k‖² ‖H_surf‖² / (σ ‖J₀(k a)‖²)) ∫₀ᵃ ρ ‖J₁(k ρ)‖² dρ` (Eq. 254). -/
def eddyCurrentLoss (c : ToroidalCore) (N₁ : ℕ) (I k : ℂ) : ℝ :=
  (2 * Real.pi * c.meanPathLength * ‖k‖ ^ 2 * ‖surfaceMagneticField c N₁ I‖ ^ 2 /
      (c.conductivity * ‖Complex.besselJ 0 (k * (c.crossRadius : ℂ))‖ ^ 2)) *
    ∫ ρ in (0 : ℝ)..c.crossRadius, ρ * ‖Complex.besselJ 1 (k * (ρ : ℂ))‖ ^ 2

lemma eddyCurrentLoss_def (c : ToroidalCore) (N₁ : ℕ) (I k : ℂ) :
    eddyCurrentLoss c N₁ I k =
      (2 * Real.pi * c.meanPathLength * ‖k‖ ^ 2 * ‖surfaceMagneticField c N₁ I‖ ^ 2 /
          (c.conductivity * ‖Complex.besselJ 0 (k * (c.crossRadius : ℂ))‖ ^ 2)) *
        ∫ ρ in (0 : ℝ)..c.crossRadius, ρ * ‖Complex.besselJ 1 (k * (ρ : ℂ))‖ ^ 2 := by rfl

/-- Nonnegativity of `eddyCurrentLoss`. -/
theorem eddyCurrentLoss_nonneg (c : ToroidalCore) (N₁ : ℕ) (I k : ℂ) :
    0 ≤ eddyCurrentLoss c N₁ I k := by
  rw [eddyCurrentLoss_def]
  have hint : 0 ≤ ∫ ρ in (0 : ℝ)..c.crossRadius, ρ * ‖Complex.besselJ 1 (k * (ρ : ℂ))‖ ^ 2 :=
    intervalIntegral.integral_nonneg c.crossRadius_pos.le fun ρ hρ ↦ mul_nonneg hρ.1 (sq_nonneg _)
  have h1 := Real.pi_pos.le; have h2 := c.meanPathLength_pos.le; have h3 := c.conductivity_pos.le
  exact mul_nonneg (by positivity) hint

/-- Hysteresis core power loss
`P_h = (2 π l_m ω μ'' ‖H_surf‖² / ‖J₀(k a)‖²) ∫₀ᵃ ρ ‖J₀(k ρ)‖² dρ` (Eq. 257). -/
def hysteresisLoss (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ) (I k : ℂ) : ℝ :=
  (2 * Real.pi * c.meanPathLength * ω * c.muLoss * ‖surfaceMagneticField c N₁ I‖ ^ 2 /
      ‖Complex.besselJ 0 (k * (c.crossRadius : ℂ))‖ ^ 2) *
    ∫ ρ in (0 : ℝ)..c.crossRadius, ρ * ‖Complex.besselJ 0 (k * (ρ : ℂ))‖ ^ 2

lemma hysteresisLoss_def (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ) (I k : ℂ) :
    hysteresisLoss c N₁ ω I k =
      (2 * Real.pi * c.meanPathLength * ω * c.muLoss * ‖surfaceMagneticField c N₁ I‖ ^ 2 /
          ‖Complex.besselJ 0 (k * (c.crossRadius : ℂ))‖ ^ 2) *
        ∫ ρ in (0 : ℝ)..c.crossRadius, ρ * ‖Complex.besselJ 0 (k * (ρ : ℂ))‖ ^ 2 := by rfl

/-- Nonnegativity of `hysteresisLoss` for `0 ≤ ω` and `0 ≤ μ''`. -/
theorem hysteresisLoss_nonneg (c : ToroidalCore) (N₁ : ℕ) {ω : ℝ} (hω : 0 ≤ ω)
    (hμ : 0 ≤ c.muLoss) (I k : ℂ) :
    0 ≤ hysteresisLoss c N₁ ω I k := by
  rw [hysteresisLoss_def]
  have hint : 0 ≤ ∫ ρ in (0 : ℝ)..c.crossRadius, ρ * ‖Complex.besselJ 0 (k * (ρ : ℂ))‖ ^ 2 :=
    intervalIntegral.integral_nonneg c.crossRadius_pos.le fun ρ hρ ↦ mul_nonneg hρ.1 (sq_nonneg _)
  have h1 := Real.pi_pos.le; have h2 := c.meanPathLength_pos.le
  exact mul_nonneg (by positivity) hint

/-- Volume-integral identity for eddy-current loss (Eq. 250, first term):
`P_e = l_m ∫_{B(0, a)} σ ‖E_φ(‖z‖)‖² dz`. -/
theorem eddyCurrentLoss_eq_volume_integral (c : ToroidalCore) (N₁ : ℕ) (I k : ℂ) :
    eddyCurrentLoss c N₁ I k =
      c.meanPathLength * ∫ z in Metric.ball (0 : ℂ) c.crossRadius,
        c.conductivity * ‖inducedElectricFieldEphi c N₁ I k ‖z‖‖ ^ 2 := by
  rw [integral_ball_radial_real c.crossRadius_pos
      (fun ρ ↦ c.conductivity * ‖inducedElectricFieldEphi c N₁ I k ρ‖ ^ 2), eddyCurrentLoss_def]
  have hσ : ‖(c.conductivity : ℂ)‖ = c.conductivity := by
    rw [Complex.norm_real, Real.norm_of_nonneg c.conductivity_pos.le]
  have heq : (fun ρ : ℝ ↦ ρ * (c.conductivity * ‖inducedElectricFieldEphi c N₁ I k ρ‖ ^ 2)) =
      fun ρ : ℝ ↦
        (‖k‖ ^ 2 * ‖surfaceMagneticField c N₁ I‖ ^ 2 /
          (c.conductivity * ‖Complex.besselJ 0 (k * (c.crossRadius : ℂ))‖ ^ 2)) *
          (ρ * ‖Complex.besselJ 1 (k * (ρ : ℂ))‖ ^ 2) := by
    ext ρ
    rw [inducedElectricFieldEphi_def, norm_div, norm_mul, norm_div, norm_mul, hσ,
      div_pow, mul_pow, div_pow, mul_pow]
    field_simp [c.conductivity_pos.ne']
  rw [heq, intervalIntegral.integral_const_mul]; ring

/-- Volume-integral identity for hysteresis loss (Eq. 250, second term):
`P_h = l_m ∫_{B(0, a)} ω μ'' ‖H_z(‖z‖)‖² dz`. -/
theorem hysteresisLoss_eq_volume_integral (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ) (I k : ℂ) :
    hysteresisLoss c N₁ ω I k =
      c.meanPathLength * ∫ z in Metric.ball (0 : ℂ) c.crossRadius,
        ω * c.muLoss * ‖magneticFieldHz c N₁ I k ‖z‖‖ ^ 2 := by
  rw [integral_ball_radial_real c.crossRadius_pos
      (fun ρ ↦ ω * c.muLoss * ‖magneticFieldHz c N₁ I k ρ‖ ^ 2), hysteresisLoss_def]
  have heq : (fun ρ : ℝ ↦ ρ * (ω * c.muLoss * ‖magneticFieldHz c N₁ I k ρ‖ ^ 2)) =
      fun ρ : ℝ ↦
        (ω * c.muLoss * ‖surfaceMagneticField c N₁ I‖ ^ 2 /
          ‖Complex.besselJ 0 (k * (c.crossRadius : ℂ))‖ ^ 2) *
          (ρ * ‖Complex.besselJ 0 (k * (ρ : ℂ))‖ ^ 2) := by
    ext ρ; rw [magneticFieldHz_def, norm_div, norm_mul, div_pow, mul_pow]; ring
  rw [heq, intervalIntegral.integral_const_mul]; ring

private lemma radial_eddy_integral_eq (c : ToroidalCore) (N₁ : ℕ) (I k : ℂ) :
    2 * Real.pi * c.meanPathLength * c.conductivity *
        ∫ ρ in (0 : ℝ)..c.crossRadius, ρ * ‖inducedElectricFieldEphi c N₁ I k ρ‖ ^ 2 =
      eddyCurrentLoss c N₁ I k := by
  have h := eddyCurrentLoss_eq_volume_integral c N₁ I k
  rw [integral_ball_radial_real c.crossRadius_pos
    (fun ρ ↦ c.conductivity * ‖inducedElectricFieldEphi c N₁ I k ρ‖ ^ 2)] at h
  have heq : (fun ρ : ℝ ↦ ρ * (c.conductivity * ‖inducedElectricFieldEphi c N₁ I k ρ‖ ^ 2)) =
      fun ρ : ℝ ↦ c.conductivity * (ρ * ‖inducedElectricFieldEphi c N₁ I k ρ‖ ^ 2) := by ext ρ; ring
  rw [heq, intervalIntegral.integral_const_mul] at h
  linarith [show c.meanPathLength * (2 * Real.pi * (c.conductivity *
      ∫ ρ in (0 : ℝ)..c.crossRadius, ρ * ‖inducedElectricFieldEphi c N₁ I k ρ‖ ^ 2)) =
    2 * Real.pi * c.meanPathLength * c.conductivity *
      ∫ ρ in (0 : ℝ)..c.crossRadius, ρ * ‖inducedElectricFieldEphi c N₁ I k ρ‖ ^ 2 by ring]

private lemma radial_hysteresis_integral_eq (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ) (I k : ℂ) :
    2 * Real.pi * c.meanPathLength * ω * c.muLoss *
        ∫ ρ in (0 : ℝ)..c.crossRadius, ρ * ‖magneticFieldHz c N₁ I k ρ‖ ^ 2 =
      hysteresisLoss c N₁ ω I k := by
  have h := hysteresisLoss_eq_volume_integral c N₁ ω I k
  rw [integral_ball_radial_real c.crossRadius_pos
    (fun ρ ↦ ω * c.muLoss * ‖magneticFieldHz c N₁ I k ρ‖ ^ 2)] at h
  have heq : (fun ρ : ℝ ↦ ρ * (ω * c.muLoss * ‖magneticFieldHz c N₁ I k ρ‖ ^ 2)) =
      fun ρ : ℝ ↦ (ω * c.muLoss) * (ρ * ‖magneticFieldHz c N₁ I k ρ‖ ^ 2) := by ext ρ; ring
  rw [heq, intervalIntegral.integral_const_mul] at h
  linarith [show c.meanPathLength * (2 * Real.pi * ((ω * c.muLoss) *
      ∫ ρ in (0 : ℝ)..c.crossRadius, ρ * ‖magneticFieldHz c N₁ I k ρ‖ ^ 2)) =
    2 * Real.pi * c.meanPathLength * ω * c.muLoss *
      ∫ ρ in (0 : ℝ)..c.crossRadius, ρ * ‖magneticFieldHz c N₁ I k ρ‖ ^ 2 by ring]

/-- **Complex Poynting Energy Balance Theorem (Eqs. 248–257)**:
integrating `(d/dρ)(ρ E_φ(ρ) conj(H_z(ρ)))` over `[0, a]` via the radial Maxwell laws yields
`Z_core ‖I‖² = (P_e + P_h) + j (2 π l_m ω μ' ∫₀ᵃ ρ ‖H_z(ρ)‖² dρ)`
whenever `k² = -j ω μ_c σ` and `J₀(k a) ≠ 0`. -/
theorem coreImpedance_mul_normSq_eq (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ) (I : ℂ) {k : ℂ}
    (hk : k ^ 2 = waveNumberSq ω c.permeability c.conductivity)
    (hJ : Complex.besselJ 0 (k * (c.crossRadius : ℂ)) ≠ 0) :
    coreImpedance c N₁ ω k * ((‖I‖ ^ 2 : ℝ) : ℂ) =
      ((eddyCurrentLoss c N₁ I k + hysteresisLoss c N₁ ω I k : ℝ) : ℂ) +
        Complex.I * ((2 * Real.pi * c.meanPathLength * ω * c.muReal *
          ∫ ρ in (0 : ℝ)..c.crossRadius, ρ * ‖magneticFieldHz c N₁ I k ρ‖ ^ 2 : ℝ) : ℂ) := by
  set a : ℝ := c.crossRadius
  set F : ℝ → ℂ := fun ρ ↦
    ((ρ : ℂ) * inducedElectricFieldEphi c N₁ I k ρ) *
      starRingEnd ℂ (magneticFieldHz c N₁ I k ρ)
  set G : ℝ → ℂ := fun ρ ↦
    -(((c.conductivity : ℝ) * ρ * ‖inducedElectricFieldEphi c N₁ I k ρ‖ ^ 2 +
        ω * c.muLoss * ρ * ‖magneticFieldHz c N₁ I k ρ‖ ^ 2 : ℝ) : ℂ) -
      Complex.I * (((ω * c.muReal * ρ * ‖magneticFieldHz c N₁ I k ρ‖ ^ 2 : ℝ) : ℂ))
  have hF_deriv : ∀ ρ ∈ Set.uIcc 0 a, HasDerivAt F (G ρ) ρ := by
    intro ρ _
    have h1 := hasDerivAt_mul_inducedElectricFieldEphi c N₁ I hk ρ
    have h2 : HasDerivAt (fun r : ℝ ↦ starRingEnd ℂ (magneticFieldHz c N₁ I k r))
        (starRingEnd ℂ (-(c.conductivity : ℂ) * inducedElectricFieldEphi c N₁ I k ρ)) ρ :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt ρ (hasDerivAt_magneticFieldHz c N₁ I k ρ)
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [G]
    rw [map_mul, map_neg, Complex.conj_ofReal, magneticFluxDensityBz_def,
      c.permeability_eq_muReal_sub_I_mul_muLoss]
    have hH : magneticFieldHz c N₁ I k ρ * starRingEnd ℂ (magneticFieldHz c N₁ I k ρ) =
        ((‖magneticFieldHz c N₁ I k ρ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hE : inducedElectricFieldEphi c N₁ I k ρ *
        starRingEnd ℂ (inducedElectricFieldEphi c N₁ I k ρ) =
          ((‖inducedElectricFieldEphi c N₁ I k ρ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast at hH hE; push_cast
    linear_combination -Complex.I * (ω : ℂ) * (ρ : ℂ) *
        ((c.muReal : ℂ) - Complex.I * (c.muLoss : ℂ)) * hH -
      (c.conductivity : ℂ) * (ρ : ℂ) * hE +
      ((ω : ℂ) * (c.muLoss : ℂ) * (ρ : ℂ) * ((‖magneticFieldHz c N₁ I k ρ‖ : ℂ) ^ 2)) *
        Complex.I_sq
  have hE_cont : Continuous (inducedElectricFieldEphi c N₁ I k) := by
    have heq : inducedElectricFieldEphi c N₁ I k = fun ρ : ℝ ↦
        (k * surfaceMagneticField c N₁ I / (c.conductivity : ℂ) /
          Complex.besselJ 0 (k * (c.crossRadius : ℂ))) *
          Complex.besselJ 1 (k * (ρ : ℂ)) := by
      ext ρ; rw [inducedElectricFieldEphi_def]; ring
    rw [heq]
    exact continuous_const.mul
      (besselJ_one_continuous.comp (continuous_const.mul Complex.continuous_ofReal))
  have hH_cont : Continuous (magneticFieldHz c N₁ I k) :=
    (contDiff_magneticFieldHz c N₁ I k).continuous
  have hG_cont : Continuous G := by dsimp only [G]; fun_prop
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hG_cont.intervalIntegrable 0 a)
  rw [show F 0 = 0 by simp [F], sub_zero] at hftc
  have hLHS : -((2 * Real.pi * c.meanPathLength : ℝ) : ℂ) * F a =
      coreImpedance c N₁ ω k * ((‖I‖ ^ 2 : ℝ) : ℂ) := by
    rw [coreImpedance_eq_waveNumber_form c N₁ ω hk]; dsimp only [F, a]
    rw [magneticFieldHz_crossRadius c N₁ I k hJ, inducedElectricFieldEphi_def,
      surfaceMagneticField_def, c.crossArea_def, map_div₀, map_mul, Complex.conj_natCast,
      Complex.conj_ofReal]
    have hI : I * starRingEnd ℂ I = ((‖I‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hσ : (c.conductivity : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.conductivity_pos.ne'
    have hlm : (c.meanPathLength : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.meanPathLength_pos.ne'
    have ha_ne : (c.crossRadius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.crossRadius_pos.ne'
    calc -((2 * Real.pi * c.meanPathLength : ℝ) : ℂ) *
          (((c.crossRadius : ℂ) *
            ((k * ((N₁ : ℂ) * I / (c.meanPathLength : ℂ)) / (c.conductivity : ℂ)) *
              Complex.besselJ 1 (k * (c.crossRadius : ℂ)) /
              Complex.besselJ 0 (k * (c.crossRadius : ℂ)))) *
            ((N₁ : ℂ) * starRingEnd ℂ I / (c.meanPathLength : ℂ)))
        = -((N₁ : ℂ) ^ 2 * ((Real.pi * c.crossRadius ^ 2 : ℝ) : ℂ) * k /
            ((c.conductivity : ℂ) * (c.crossRadius : ℂ) * (c.meanPathLength : ℂ))) *
            (2 * Complex.besselJ 1 (k * (c.crossRadius : ℂ)) /
              Complex.besselJ 0 (k * (c.crossRadius : ℂ))) * (I * starRingEnd ℂ I) := by
            push_cast; field_simp [hσ, hlm, ha_ne, hJ]
      _ = -((N₁ : ℂ) ^ 2 * ((Real.pi * c.crossRadius ^ 2 : ℝ) : ℂ) * k /
            ((c.conductivity : ℂ) * (c.crossRadius : ℂ) * (c.meanPathLength : ℂ))) *
            (2 * Complex.besselJ 1 (k * (c.crossRadius : ℂ)) /
              Complex.besselJ 0 (k * (c.crossRadius : ℂ))) * ((‖I‖ ^ 2 : ℝ) : ℂ) := by rw [hI]
  set IE : ℝ := ∫ ρ in (0 : ℝ)..a, ρ * ‖inducedElectricFieldEphi c N₁ I k ρ‖ ^ 2
  set IH : ℝ := ∫ ρ in (0 : ℝ)..a, ρ * ‖magneticFieldHz c N₁ I k ρ‖ ^ 2
  have hIE_int : IntervalIntegrable
      (fun ρ : ℝ ↦ ρ * ‖inducedElectricFieldEphi c N₁ I k ρ‖ ^ 2) volume 0 a :=
    (by fun_prop : Continuous fun ρ : ℝ ↦
      ρ * ‖inducedElectricFieldEphi c N₁ I k ρ‖ ^ 2).intervalIntegrable 0 a
  have hIH_int : IntervalIntegrable
      (fun ρ : ℝ ↦ ρ * ‖magneticFieldHz c N₁ I k ρ‖ ^ 2) volume 0 a :=
    (by fun_prop : Continuous fun ρ : ℝ ↦
      ρ * ‖magneticFieldHz c N₁ I k ρ‖ ^ 2).intervalIntegrable 0 a
  have hG_int : ∫ ρ in (0 : ℝ)..a, G ρ =
      -(((c.conductivity * IE + ω * c.muLoss * IH : ℝ) : ℂ)) -
        Complex.I * (((ω * c.muReal * IH : ℝ) : ℂ)) := by
    have heqG : G = fun ρ : ℝ ↦ Complex.ofRealCLM
        (-((c.conductivity : ℝ) * (ρ * ‖inducedElectricFieldEphi c N₁ I k ρ‖ ^ 2) +
          (ω * c.muLoss) * (ρ * ‖magneticFieldHz c N₁ I k ρ‖ ^ 2))) -
        Complex.I *
          Complex.ofRealCLM ((ω * c.muReal) * (ρ * ‖magneticFieldHz c N₁ I k ρ‖ ^ 2)) := by
      ext ρ; dsimp only [G, Complex.ofRealCLM_apply]; push_cast; ring
    have hint1 : IntervalIntegrable (fun ρ : ℝ ↦
        -((c.conductivity : ℝ) * (ρ * ‖inducedElectricFieldEphi c N₁ I k ρ‖ ^ 2) +
          (ω * c.muLoss) * (ρ * ‖magneticFieldHz c N₁ I k ρ‖ ^ 2))) volume 0 a :=
      ((hIE_int.const_mul _).add (hIH_int.const_mul _)).neg
    have hint2 : IntervalIntegrable
        (fun ρ : ℝ ↦ (ω * c.muReal) * (ρ * ‖magneticFieldHz c N₁ I k ρ‖ ^ 2)) volume 0 a :=
      hIH_int.const_mul _
    rw [heqG, intervalIntegral.integral_sub
        ((by dsimp only [Complex.ofRealCLM_apply]; fun_prop : Continuous _).intervalIntegrable 0 a)
        (((by dsimp only [Complex.ofRealCLM_apply]; fun_prop :
          Continuous _).intervalIntegrable 0 a).const_mul Complex.I),
      intervalIntegral.integral_const_mul, Complex.ofRealCLM.intervalIntegral_comp_comm hint1,
      Complex.ofRealCLM.intervalIntegral_comp_comm hint2, intervalIntegral.integral_neg,
      intervalIntegral.integral_add (hIE_int.const_mul _) (hIH_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    dsimp only [Complex.ofRealCLM_apply, IE, IH]; push_cast; ring
  rw [← hLHS, ← hftc, hG_int]
  have hpe := radial_eddy_integral_eq c N₁ I k
  have hph := radial_hysteresis_integral_eq c N₁ ω I k
  have hre_match : 2 * Real.pi * c.meanPathLength *
      (c.conductivity * IE + ω * c.muLoss * IH) =
      eddyCurrentLoss c N₁ I k + hysteresisLoss c N₁ ω I k := by
    dsimp only [IE, IH, a] at *; linarith [hpe, hph]
  calc -((2 * Real.pi * c.meanPathLength : ℝ) : ℂ) *
        (-(((c.conductivity * IE + ω * c.muLoss * IH : ℝ) : ℂ)) -
          Complex.I * (((ω * c.muReal * IH : ℝ) : ℂ)))
      = ((2 * Real.pi * c.meanPathLength *
          (c.conductivity * IE + ω * c.muLoss * IH) : ℝ) : ℂ) +
        Complex.I * ((2 * Real.pi * c.meanPathLength * ω * c.muReal * IH : ℝ) : ℂ) := by
        push_cast; ring
    _ = ((eddyCurrentLoss c N₁ I k + hysteresisLoss c N₁ ω I k : ℝ) : ℂ) +
        Complex.I * ((2 * Real.pi * c.meanPathLength * ω * c.muReal *
          ∫ ρ in (0 : ℝ)..c.crossRadius, ρ * ‖magneticFieldHz c N₁ I k ρ‖ ^ 2 : ℝ) : ℂ) := by
        rw [hre_match]

/-- Real-part Poynting balance: `Re(Z_core) ‖I‖² = P_e + P_h` (Section 4.7, L250). -/
theorem coreImpedance_re_mul_normSq (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ) (I : ℂ) {k : ℂ}
    (hk : k ^ 2 = waveNumberSq ω c.permeability c.conductivity)
    (hJ : Complex.besselJ 0 (k * (c.crossRadius : ℂ)) ≠ 0) :
    (coreImpedance c N₁ ω k).re * ‖I‖ ^ 2 =
      eddyCurrentLoss c N₁ I k + hysteresisLoss c N₁ ω I k := by
  have h := congrArg Complex.re (coreImpedance_mul_normSq_eq c N₁ ω I hk hJ)
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero] at h
  exact h

/-- Imaginary-part Poynting balance:
`Im(Z_core) ‖I‖² = 2 π l_m ω μ' ∫₀ᵃ ρ ‖H_z(ρ)‖² dρ` (Section 4.8, L271–295). -/
theorem coreImpedance_im_mul_normSq (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ) (I : ℂ) {k : ℂ}
    (hk : k ^ 2 = waveNumberSq ω c.permeability c.conductivity)
    (hJ : Complex.besselJ 0 (k * (c.crossRadius : ℂ)) ≠ 0) :
    (coreImpedance c N₁ ω k).im * ‖I‖ ^ 2 =
      2 * Real.pi * c.meanPathLength * ω * c.muReal *
        ∫ ρ in (0 : ℝ)..c.crossRadius, ρ * ‖magneticFieldHz c N₁ I k ρ‖ ^ 2 := by
  have h := congrArg Complex.im (coreImpedance_mul_normSq_eq c N₁ ω I hk hJ)
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, one_mul, zero_add] at h
  exact h

/-! ### 3. Admittance Method, `σ → 0⁺` Limit, & Eq. (267) Erratum + Repair -/

/-- Core complex admittance `Y_core = 1 / Z_core` (Eq. 261). -/
def coreAdmittance (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ) (k : ℂ) : ℂ :=
  (coreImpedance c N₁ ω k)⁻¹

lemma coreAdmittance_def (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ) (k : ℂ) :
    coreAdmittance c N₁ ω k = (coreImpedance c N₁ ω k)⁻¹ := by rfl

/-- Core conductance `G_core = Re(Y_core)` in `Y_core = G_core - j B_core` (Eq. 261). -/
def coreConductance (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ) (k : ℂ) : ℝ :=
  (coreAdmittance c N₁ ω k).re

lemma coreConductance_def (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ) (k : ℂ) :
    coreConductance c N₁ ω k = (coreAdmittance c N₁ ω k).re := by rfl

/-- Core susceptance `B_core = -Im(Y_core)` in `Y_core = G_core - j B_core` (Eq. 261). -/
def coreSusceptance (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ) (k : ℂ) : ℝ :=
  -(coreAdmittance c N₁ ω k).im

lemma coreSusceptance_def (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ) (k : ℂ) :
    coreSusceptance c N₁ ω k = -(coreAdmittance c N₁ ω k).im := by rfl

/-- Zero-conductivity hysteresis conductance `G_h = Re(1 / (j ω μ_c N₁² A / l_m))` (Eq. 263). -/
def hysteresisConductance (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ) : ℝ :=
  ((Complex.I * (ω : ℂ) * c.permeability *
    ((N₁ : ℂ) ^ 2 * (c.crossArea : ℂ) / (c.meanPathLength : ℂ)))⁻¹).re

lemma hysteresisConductance_def (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ) :
    hysteresisConductance c N₁ ω =
      ((Complex.I * (ω : ℂ) * c.permeability *
        ((N₁ : ℂ) ^ 2 * (c.crossArea : ℂ) / (c.meanPathLength : ℂ)))⁻¹).re := by rfl

/-- Explicit rational expression `G_h = l_m μ'' / (ω N₁² A ‖μ_c‖²)` (Eq. 263). -/
theorem hysteresisConductance_eq (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ) :
    hysteresisConductance c N₁ ω =
      c.meanPathLength * c.muLoss /
        (ω * (N₁ : ℝ) ^ 2 * c.crossArea * Complex.normSq c.permeability) := by
  rw [hysteresisConductance_def, Complex.inv_re]
  set α : ℝ := ω * (N₁ : ℝ) ^ 2 * c.crossArea / c.meanPathLength
  have hz : Complex.I * (ω : ℂ) * c.permeability *
      ((N₁ : ℂ) ^ 2 * (c.crossArea : ℂ) / (c.meanPathLength : ℂ)) =
        (α : ℂ) * ((c.muLoss : ℂ) + Complex.I * (c.muReal : ℂ)) := by
    rw [c.permeability_eq_muReal_sub_I_mul_muLoss]
    dsimp only [α]; push_cast
    linear_combination -((ω : ℂ) * (c.muLoss : ℂ) *
      ((N₁ : ℂ) ^ 2 * (c.crossArea : ℂ) / (c.meanPathLength : ℂ))) * Complex.I_sq
  have hns : Complex.normSq ((c.muLoss : ℂ) + Complex.I * (c.muReal : ℂ)) =
      Complex.normSq c.permeability := by
    rw [c.permeability_eq_muReal_sub_I_mul_muLoss]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  rw [hz, Complex.normSq_mul, Complex.normSq_ofReal, hns]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul]
  dsimp only [α]
  by_cases h0 : ω * (N₁ : ℝ) ^ 2 * c.crossArea * Complex.normSq c.permeability = 0
  · have hcase :
        ((ω = 0 ∨ (N₁ : ℝ) = 0) ∨ c.crossArea = 0) ∨ Complex.normSq c.permeability = 0 := by
      simpa [mul_eq_zero] using h0
    rcases hcase with ((rfl | hN) | hA) | hμ
    · simp
    · simp [hN]
    · simp [hA]
    · simp [hμ]
  · field_simp [c.meanPathLength_pos.ne', h0]

/-- Limit of `coreConductance` as `σ → 0⁺` equals `hysteresisConductance` (Eq. 263). -/
theorem tendsto_coreConductance_nhdsGT_zero (c : ToroidalCore) (N₁ : ℕ) {ω : ℝ}
    (hω : 0 < ω) (hN₁ : N₁ ≠ 0) (hμ : c.permeability ≠ 0) :
    Tendsto
      (fun σ : ℝ ↦ if hσ : 0 < σ then
        coreConductance (coreWithConductivity c σ hσ) N₁ ω
          (canonicalWaveNumber ω c.permeability σ)
      else 0)
      (𝓝[>] 0) (𝓝 (hysteresisConductance c N₁ ω)) := by
  set Z₀ : ℂ := Complex.I * (ω : ℂ) *
    ((N₁ : ℂ) ^ 2 * (c.crossArea : ℂ) / (c.meanPathLength : ℂ)) * c.permeability
  have hZ₀ : Z₀ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr hω.ne'))
    (div_ne_zero (mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN₁))
      (Complex.ofReal_ne_zero.mpr c.crossArea_pos.ne'))
      (Complex.ofReal_ne_zero.mpr c.meanPathLength_pos.ne'))) hμ
  have hka_tend : Tendsto
      (fun σ : ℝ ↦ canonicalWaveNumber ω c.permeability σ * (c.crossRadius : ℂ))
      (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((tendsto_canonicalWaveNumber_nhdsGT_zero_right ω c.permeability).mul_const
        (c.crossRadius : ℂ)), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    have hk0 : canonicalWaveNumber ω c.permeability σ ≠ 0 := by
      intro hk_eq
      have hsq := canonicalWaveNumber_sq ω c.permeability σ
      rw [hk_eq, zero_pow two_ne_zero, waveNumberSq_def] at hsq
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hω.ne')) hμ) (Complex.ofReal_ne_zero.mpr hσ.ne') hsq.symm
    exact mul_ne_zero hk0 (Complex.ofReal_ne_zero.mpr c.crossRadius_pos.ne')
  have hZ_tend : Tendsto (fun σ : ℝ ↦
      Z₀ * (2 * Complex.besselJ 1
        (canonicalWaveNumber ω c.permeability σ * (c.crossRadius : ℂ)) /
        (canonicalWaveNumber ω c.permeability σ * (c.crossRadius : ℂ) *
          Complex.besselJ 0 (canonicalWaveNumber ω c.permeability σ * (c.crossRadius : ℂ)))))
      (𝓝[>] 0) (𝓝 Z₀) := by
    simpa using tendsto_const_nhds.mul (tendsto_two_mul_besselJ_one_div.comp hka_tend)
  have hG_tend : Tendsto (fun σ : ℝ ↦
      ((Z₀ * (2 * Complex.besselJ 1
        (canonicalWaveNumber ω c.permeability σ * (c.crossRadius : ℂ)) /
        (canonicalWaveNumber ω c.permeability σ * (c.crossRadius : ℂ) *
          Complex.besselJ 0 (canonicalWaveNumber ω c.permeability σ * (c.crossRadius : ℂ)))))⁻¹).re)
      (𝓝[>] 0) (𝓝 (Z₀⁻¹).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (hZ_tend.inv₀ hZ₀)
  have hlim_eq : (Z₀⁻¹).re = hysteresisConductance c N₁ ω := by
    rw [hysteresisConductance_def]; dsimp only [Z₀]; ring_nf
  rw [hlim_eq] at hG_tend
  refine hG_tend.congr' (eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦ ?_)
  symm; simp only [hσ, ↓reduceDIte]
  simp only [coreConductance_def, coreAdmittance_def, coreImpedance_def,
    ToroidalCore.crossArea_def, ToroidalCore.meanPathLength_def,
    ToroidalCore.meanDiam_def, ToroidalCore.crossRadius_def, coreWithConductivity, Z₀]

/-- Exact total core-loss admittance identity `‖E₁‖² G_core = P_e + P_h` (Eqs. 261, 267). -/
theorem normSq_inducedEmf_mul_coreConductance (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ) (I : ℂ)
    {k : ℂ} (hk0 : k ≠ 0)
    (hk : k ^ 2 = waveNumberSq ω c.permeability c.conductivity)
    (hJ : Complex.besselJ 0 (k * (c.crossRadius : ℂ)) ≠ 0) :
    ‖inducedEmf c N₁ ω I k‖ ^ 2 * coreConductance c N₁ ω k =
      eddyCurrentLoss c N₁ I k + hysteresisLoss c N₁ ω I k := by
  have hre := coreImpedance_re_mul_normSq c N₁ ω I hk hJ
  rw [inducedEmf_eq_coreImpedance_mul c N₁ ω I hk0, norm_mul, mul_pow,
    coreConductance_def, coreAdmittance_def, Complex.inv_re, Complex.normSq_eq_norm_sq]
  by_cases hZ : coreImpedance c N₁ ω k = 0
  · rw [hZ, Complex.zero_re, zero_mul] at hre
    simp only [hZ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, Complex.zero_re, zero_div]
    exact hre
  · have hZn : ‖coreImpedance c N₁ ω k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hZ)
    calc (‖coreImpedance c N₁ ω k‖ ^ 2 * ‖I‖ ^ 2) *
          ((coreImpedance c N₁ ω k).re / ‖coreImpedance c N₁ ω k‖ ^ 2)
        = (coreImpedance c N₁ ω k).re * ‖I‖ ^ 2 := by field_simp [hZn]
      _ = eddyCurrentLoss c N₁ I k + hysteresisLoss c N₁ ω I k := hre

private lemma normSq_weighted_integral_lt_of_nonconst {a : ℝ} (ha : 0 < a) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc 0 a))
    (hnc : ¬ ∀ ρ ∈ Set.Icc (0 : ℝ) a, f ρ = f 0) :
    (2 / a ^ 2) * ‖∫ ρ in (0 : ℝ)..a, (ρ : ℂ) * f ρ‖ ^ 2 <
      ∫ ρ in (0 : ℝ)..a, ρ * ‖f ρ‖ ^ 2 := by
  set m : ℂ := ((2 / a ^ 2 : ℝ) : ℂ) * ∫ ρ in (0 : ℝ)..a, (ρ : ℂ) * f ρ
  have ha_ne : a ≠ 0 := ha.ne'
  have hint_ρ : ∫ ρ in (0 : ℝ)..a, ρ = a ^ 2 / 2 := by simp [sub_zero]
  have hint_f : IntervalIntegrable (fun ρ : ℝ ↦ (ρ : ℂ) * f ρ) volume 0 a :=
    (Complex.continuous_ofReal.continuousOn.mul hf).intervalIntegrable_of_Icc ha.le
  have hint_n2 : IntervalIntegrable (fun ρ : ℝ ↦ ρ * ‖f ρ‖ ^ 2) volume 0 a :=
    (continuous_id.continuousOn.mul (hf.norm.pow 2)).intervalIntegrable_of_Icc ha.le
  have h_expand : ∀ ρ : ℝ,
      ρ * ‖f ρ - m‖ ^ 2 =
        ρ * ‖f ρ‖ ^ 2 + ρ * ‖m‖ ^ 2 - 2 * (((ρ : ℂ) * f ρ) * starRingEnd ℂ m).re := by
    intro ρ
    have hn1 : ((‖f ρ - m‖ ^ 2 : ℝ) : ℂ) = (f ρ - m) * starRingEnd ℂ (f ρ - m) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hn2 : ((‖f ρ‖ ^ 2 : ℝ) : ℂ) = f ρ * starRingEnd ℂ (f ρ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hn3 : ((‖m‖ ^ 2 : ℝ) : ℂ) = m * starRingEnd ℂ m := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre_id : (f ρ * starRingEnd ℂ m + m * starRingEnd ℂ (f ρ)).re =
        2 * (f ρ * starRingEnd ℂ m).re := by
      have hconj : starRingEnd ℂ (f ρ * starRingEnd ℂ m) = m * starRingEnd ℂ (f ρ) := by
        rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
      rw [Complex.add_re, ← hconj, Complex.conj_re]; ring
    have hre1 := congrArg Complex.re hn1
    have hre2 := congrArg Complex.re hn2
    have hre3 := congrArg Complex.re hn3
    simp only [Complex.ofReal_re] at hre1 hre2 hre3
    have hsub : (f ρ - m) * starRingEnd ℂ (f ρ - m) =
        f ρ * starRingEnd ℂ (f ρ) + m * starRingEnd ℂ m -
          (f ρ * starRingEnd ℂ m + m * starRingEnd ℂ (f ρ)) := by rw [map_sub]; ring
    rw [hsub, Complex.sub_re, Complex.add_re] at hre1
    have hre_ρ : (((ρ : ℂ) * f ρ) * starRingEnd ℂ m).re = ρ * (f ρ * starRingEnd ℂ m).re := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]; ring
    rw [hre_ρ, hre1, ← hre2, ← hre3, hre_id]; ring
  have hint_m2 : IntervalIntegrable (fun ρ : ℝ ↦ ρ * ‖m‖ ^ 2) volume 0 a :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 a
  have hint_cross : IntervalIntegrable
      (fun ρ : ℝ ↦ 2 * (((ρ : ℂ) * f ρ) * starRingEnd ℂ m).re) volume 0 a :=
    (Complex.reCLM.continuous.comp_continuousOn
      ((Complex.continuous_ofReal.continuousOn.mul hf).mul continuousOn_const)).const_mul 2
      |>.intervalIntegrable_of_Icc ha.le
  have h_int_eq : ∫ ρ in (0 : ℝ)..a, ρ * ‖f ρ - m‖ ^ 2 =
      (∫ ρ in (0 : ℝ)..a, ρ * ‖f ρ‖ ^ 2) -
        (2 / a ^ 2) * ‖∫ ρ in (0 : ℝ)..a, (ρ : ℂ) * f ρ‖ ^ 2 := by
    have heq_fn : (fun ρ : ℝ ↦ ρ * ‖f ρ - m‖ ^ 2) = fun ρ : ℝ ↦
        (ρ * ‖f ρ‖ ^ 2 + ρ * ‖m‖ ^ 2) - 2 * (((ρ : ℂ) * f ρ) * starRingEnd ℂ m).re := by
      ext ρ; exact h_expand ρ
    rw [heq_fn, intervalIntegral.integral_sub (hint_n2.add hint_m2) hint_cross,
      intervalIntegral.integral_add hint_n2 hint_m2, intervalIntegral.integral_mul_const,
      hint_ρ, intervalIntegral.integral_const_mul]
    have hre_comm : ∫ ρ in (0 : ℝ)..a, (((ρ : ℂ) * f ρ) * starRingEnd ℂ m).re =
        ((∫ ρ in (0 : ℝ)..a, (ρ : ℂ) * f ρ) * starRingEnd ℂ m).re := by
      have h1 : (fun ρ : ℝ ↦ (((ρ : ℂ) * f ρ) * starRingEnd ℂ m).re) =
          fun ρ : ℝ ↦ Complex.reCLM (((ρ : ℂ) * f ρ) * starRingEnd ℂ m) := rfl
      rw [h1, Complex.reCLM.intervalIntegral_comp_comm (hint_f.mul_const _),
        intervalIntegral.integral_mul_const]; rfl
    rw [hre_comm]; dsimp only [m]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
    have hm_re : ((∫ ρ in (0 : ℝ)..a, (ρ : ℂ) * f ρ) *
        starRingEnd ℂ (((2 / a ^ 2 : ℝ) : ℂ) * ∫ ρ in (0 : ℝ)..a, (ρ : ℂ) * f ρ)).re =
          (2 / a ^ 2) * ‖∫ ρ in (0 : ℝ)..a, (ρ : ℂ) * f ρ‖ ^ 2 := by
      rw [map_mul, Complex.conj_ofReal, ← mul_assoc, mul_comm _ (((2 / a ^ 2 : ℝ) : ℂ)),
        mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    rw [hm_re]; field_simp [ha_ne]; ring
  have h_pos : 0 < ∫ ρ in (0 : ℝ)..a, ρ * ‖f ρ - m‖ ^ 2 := by
    have hcont_g : ContinuousOn (fun ρ : ℝ ↦ ρ * ‖f ρ - m‖ ^ 2) (Set.Icc 0 a) :=
      continuous_id.continuousOn.mul ((hf.sub continuousOn_const).norm.pow 2)
    have hex : ∃ ρ₀ ∈ Set.Icc (0 : ℝ) a, 0 < ρ₀ * ‖f ρ₀ - m‖ ^ 2 := by
      by_contra h_all0; push Not at h_all0
      have hpt0 : ∀ ρ ∈ Set.Icc (0 : ℝ) a, ρ * ‖f ρ - m‖ ^ 2 = 0 := fun ρ hρ ↦
        le_antisymm (h_all0 ρ hρ) (mul_nonneg hρ.1 (sq_nonneg _))
      have heq_m_Ioc : ∀ ρ ∈ Set.Ioc (0 : ℝ) a, f ρ = m := fun ρ hρ ↦ by
        rcases mul_eq_zero.mp (hpt0 ρ (Set.Ioc_subset_Icc_self hρ)) with hρ0 | hnm
        · exact absurd hρ0 hρ.1.ne'
        · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnm))
      have heq_m_0 : f 0 = m := by
        have ht := (hf 0 ⟨le_rfl, ha.le⟩).tendsto
        have hlim_m : Tendsto f (𝓝[>] 0) (𝓝 m) :=
          tendsto_const_nhds.congr'
            (Filter.eventually_of_mem (Ioo_mem_nhdsGT ha) fun r hr ↦
              (heq_m_Ioc r ⟨hr.1, hr.2.le⟩).symm)
        have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc (0 : ℝ) a] 0 :=
          nhdsWithin_le_iff.mpr
            (Filter.eventually_of_mem (Ioo_mem_nhdsGT ha) fun r hr ↦ ⟨hr.1.le, hr.2.le⟩)
        exact tendsto_nhds_unique (ht.mono_left hsub) hlim_m
      apply hnc; intro ρ hρ
      rcases eq_or_lt_of_le hρ.1 with rfl | hpos_ρ
      · rfl
      · rw [heq_m_Ioc ρ ⟨hpos_ρ, hρ.2⟩, heq_m_0]
    exact intervalIntegral.integral_pos ha hcont_g
      (fun ρ hρ ↦ mul_nonneg hρ.1.le (sq_nonneg _)) hex
  linarith [h_int_eq, h_pos]

/-- **Erratum Counterexample Theorem for Eq. (267)**:
the circuit-admittance formula `‖E₁‖² G_h` strictly underestimates the true hysteresis loss `P_h`
(`‖E₁‖² G_h < P_h`) whenever `0 < μ'`, `0 < μ''`, `0 < ω`, `0 < N₁`, and `I ≠ 0`. -/
theorem circuitHysteresisLoss_lt_hysteresisLoss (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ) (I : ℂ)
    {k : ℂ} (hω : 0 < ω) (hN₁ : N₁ ≠ 0) (hI : I ≠ 0)
    (hμ_re : 0 < c.muReal) (hμ_im : 0 < c.muLoss)
    (hk : k ^ 2 = waveNumberSq ω c.permeability c.conductivity) :
    ‖inducedEmf c N₁ ω I k‖ ^ 2 * hysteresisConductance c N₁ ω <
      hysteresisLoss c N₁ ω I k := by
  have hμ_re' : 0 < c.permeability.re := by rwa [ToroidalCore.muReal_def] at hμ_re
  have hk0 : k ≠ 0 := by
    intro hk_eq; have hsq := hk; rw [hk_eq, zero_pow two_ne_zero] at hsq
    have him := waveNumberSq_im_neg hω hμ_re' c.conductivity_pos
    rw [← hsq, Complex.zero_im] at him; exact lt_irrefl 0 him
  have hJ : Complex.besselJ 0 (k * (c.crossRadius : ℂ)) ≠ 0 :=
    besselJ_zero_ne_zero_of_sq_eq_waveNumberSq c.crossRadius_pos hω c.conductivity_pos
      (Or.inl hμ_re') hk
  have hμ_ne : c.permeability ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hμ_re'; exact lt_irrefl 0 hμ_re'
  have hΦ : inducedEmf c N₁ ω I k =
      Complex.I * (ω : ℂ) * (N₁ : ℂ) * (2 * Real.pi : ℂ) * c.permeability *
        ∫ ρ in (0 : ℝ)..c.crossRadius, (ρ : ℂ) * magneticFieldHz c N₁ I k ρ := by
    rw [inducedEmf_def, magneticFluxPhi_eq_two_pi_mul_integral]
    have heq : (fun ρ : ℝ ↦ (ρ : ℂ) * magneticFluxDensityBz c N₁ I k ρ) =
        fun ρ : ℝ ↦ c.permeability * ((ρ : ℂ) * magneticFieldHz c N₁ I k ρ) := by
      ext ρ; rw [magneticFluxDensityBz_def]; ring
    rw [heq, intervalIntegral.integral_const_mul]; ring
  have hLHS_eq : ‖inducedEmf c N₁ ω I k‖ ^ 2 * hysteresisConductance c N₁ ω =
      (2 * Real.pi * c.meanPathLength * ω * c.muLoss) *
        ((2 / c.crossRadius ^ 2) *
          ‖∫ ρ in (0 : ℝ)..c.crossRadius, (ρ : ℂ) * magneticFieldHz c N₁ I k ρ‖ ^ 2) := by
    rw [hΦ, hysteresisConductance_eq, c.crossArea_def]
    simp only [norm_mul, Complex.norm_I, Complex.norm_ofNat, one_mul, Complex.norm_real,
      Complex.norm_natCast, Real.norm_of_nonneg hω.le, Real.norm_of_nonneg Real.pi_pos.le,
      mul_pow, Complex.normSq_eq_norm_sq]
    have hμn_ne : ‖c.permeability‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hμ_ne)
    field_simp [hω.ne', (Nat.cast_ne_zero.mpr hN₁ : (N₁ : ℝ) ≠ 0),
      c.crossRadius_pos.ne', Real.pi_ne_zero, hμn_ne]
  have hRHS_eq : hysteresisLoss c N₁ ω I k =
      (2 * Real.pi * c.meanPathLength * ω * c.muLoss) *
        ∫ ρ in (0 : ℝ)..c.crossRadius, ρ * ‖magneticFieldHz c N₁ I k ρ‖ ^ 2 :=
    (radial_hysteresis_integral_eq c N₁ ω I k).symm
  rw [hLHS_eq, hRHS_eq]
  have hpre_pos : 0 < 2 * Real.pi * c.meanPathLength * ω * c.muLoss := by
    have h1 := Real.pi_pos; have h2 := c.meanPathLength_pos; positivity
  refine mul_lt_mul_of_pos_left
    (normSq_weighted_integral_lt_of_nonconst c.crossRadius_pos
      (contDiff_magneticFieldHz c N₁ I k).continuous.continuousOn ?_) hpre_pos
  intro hconst
  have hHa : magneticFieldHz c N₁ I k c.crossRadius = surfaceMagneticField c N₁ I :=
    magneticFieldHz_crossRadius c N₁ I k hJ
  have hJ_val : ∀ ρ ∈ Set.Icc (0 : ℝ) c.crossRadius,
      Complex.besselJ 0 (k * (ρ : ℂ)) = Complex.besselJ 0 (k * (c.crossRadius : ℂ)) := by
    intro ρ hρ
    have hH := hconst ρ hρ
    rw [← hconst c.crossRadius ⟨c.crossRadius_pos.le, le_rfl⟩, hHa, magneticFieldHz_def] at hH
    have hsurf : surfaceMagneticField c N₁ I ≠ 0 := by
      rw [surfaceMagneticField_def]
      exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hN₁) hI)
        (Complex.ofReal_ne_zero.mpr c.meanPathLength_pos.ne')
    exact mul_left_cancel₀ hsurf ((div_eq_iff hJ).mp hH)
  have hIoo : Set.Ioo (0 : ℝ) c.crossRadius ∈ 𝓝 (c.crossRadius / 2) :=
    Ioo_mem_nhds (half_pos c.crossRadius_pos) (half_lt_self c.crossRadius_pos)
  have hev : (fun ρ : ℝ ↦ Complex.besselJ 0 (k * (ρ : ℂ))) =ᶠ[𝓝 (c.crossRadius / 2)]
      fun _ : ℝ ↦ Complex.besselJ 0 (k * (c.crossRadius : ℂ)) := by
    filter_upwards [hIoo] with ρ hρ; exact hJ_val ρ (Ioo_subset_Icc_self hρ)
  have hd1 : deriv (fun ρ : ℝ ↦ Complex.besselJ 0 (k * (ρ : ℂ))) (c.crossRadius / 2) = 0 := by
    rw [hev.deriv_eq, deriv_const]
  have hd2 : deriv (deriv (fun ρ : ℝ ↦ Complex.besselJ 0 (k * (ρ : ℂ))))
      (c.crossRadius / 2) = 0 := by
    have hev' : deriv (fun ρ : ℝ ↦ Complex.besselJ 0 (k * (ρ : ℂ))) =ᶠ[𝓝 (c.crossRadius / 2)]
        fun _ : ℝ ↦ (0 : ℂ) := by
      filter_upwards [hIoo] with ρ hρ
      have hev_ρ : (fun r : ℝ ↦ Complex.besselJ 0 (k * (r : ℂ))) =ᶠ[𝓝 ρ]
          fun _ : ℝ ↦ Complex.besselJ 0 (k * (c.crossRadius : ℂ)) := by
        filter_upwards [Ioo_mem_nhds hρ.1 hρ.2] with r hr
        exact hJ_val r (Ioo_subset_Icc_self hr)
      rw [hev_ρ.deriv_eq, deriv_const]
    rw [hev'.deriv_eq, deriv_const]
  have hode := besselJ_zero_ode_radial k (c.crossRadius / 2)
  rw [hd1, hd2, hJ_val (c.crossRadius / 2)
    ⟨(half_pos c.crossRadius_pos).le, (half_lt_self c.crossRadius_pos).le⟩] at hode
  simp [pow_ne_zero 2 hk0, hJ, c.crossRadius_pos.ne'] at hode

/-- Concrete counterexample to Eq. (267) on `compliantCoreWitness` (`N₁ = 60`, `f = 100 kHz`,
`I = 1 A`). -/
theorem compliantCoreWitness_circuitHysteresisLoss_lt :
    ‖inducedEmf compliantCoreWitness 60 (2 * Real.pi * 100000) 1
        (canonicalWaveNumber (2 * Real.pi * 100000)
          compliantCoreWitness.permeability compliantCoreWitness.conductivity)‖ ^ 2 *
      hysteresisConductance compliantCoreWitness 60 (2 * Real.pi * 100000) <
    hysteresisLoss compliantCoreWitness 60 (2 * Real.pi * 100000) 1
      (canonicalWaveNumber (2 * Real.pi * 100000)
        compliantCoreWitness.permeability compliantCoreWitness.conductivity) := by
  obtain ⟨_, _, hμ_re, hμ_im, _⟩ := compliantCoreWitness_valid
  exact circuitHysteresisLoss_lt_hysteresisLoss compliantCoreWitness 60
    (2 * Real.pi * 100000) 1 (by positivity) (by norm_num) one_ne_zero hμ_re hμ_im
    (canonicalWaveNumber_sq _ _ _)

/-- Repair (1) for Eq. (267): when `μ'' = 0`, both `‖E₁‖² G_h` and `P_h` vanish identically. -/
theorem circuitHysteresisLoss_eq_of_muLoss_eq_zero (c : ToroidalCore) (N₁ : ℕ) (ω : ℝ)
    (I k : ℂ) (hμ : c.muLoss = 0) :
    ‖inducedEmf c N₁ ω I k‖ ^ 2 * hysteresisConductance c N₁ ω =
      hysteresisLoss c N₁ ω I k := by
  simp [hysteresisConductance_eq, hysteresisLoss_def, hμ]

private def j0Integral (a : ℝ) (k : ℂ) : ℂ :=
  ∫ ρ in (0 : ℝ)..a, (ρ : ℂ) * Complex.besselJ 0 (k * (ρ : ℂ))

private def j0NormSqIntegral (a : ℝ) (k : ℂ) : ℝ :=
  ∫ ρ in (0 : ℝ)..a, ρ * ‖Complex.besselJ 0 (k * (ρ : ℂ))‖ ^ 2

private def j1DivNormSqIntegral (a : ℝ) (k : ℂ) : ℝ :=
  ∫ ρ in (0 : ℝ)..a, ρ ^ 3 * ‖besselJOneDiv (k * (ρ : ℂ))‖ ^ 2

private lemma continuous_j0Integral {a : ℝ} (ha : 0 ≤ a) : Continuous (j0Integral a) :=
  continuous_complex_param_intervalIntegral_complex ha
    ((Complex.continuous_ofReal.comp continuous_snd).mul
      (besselJ_zero_continuous.comp
        (continuous_fst.mul (Complex.continuous_ofReal.comp continuous_snd))))

private lemma continuous_j0NormSqIntegral {a : ℝ} (ha : 0 ≤ a) : Continuous (j0NormSqIntegral a) :=
  continuous_complex_param_intervalIntegral_real ha
    (continuous_snd.mul
      (((besselJ_zero_continuous.comp
        (continuous_fst.mul (Complex.continuous_ofReal.comp continuous_snd))).norm).pow 2))

private lemma continuous_j1DivNormSqIntegral {a : ℝ} (ha : 0 ≤ a) :
    Continuous (j1DivNormSqIntegral a) :=
  continuous_complex_param_intervalIntegral_real ha
    ((continuous_snd.pow 3).mul
      (((besselJOneDiv_continuous.comp
        (continuous_fst.mul (Complex.continuous_ofReal.comp continuous_snd))).norm).pow 2))

private lemma j0Integral_zero (a : ℝ) : j0Integral a 0 = ((a ^ 2 / 2 : ℝ) : ℂ) := by
  have heq : (fun ρ : ℝ ↦ (ρ : ℂ) * Complex.besselJ 0 (0 * (ρ : ℂ))) =
      fun ρ : ℝ ↦ Complex.ofRealCLM (id ρ) := by
    ext ρ; simp [Complex.besselJ_zero]
  rw [j0Integral, heq,
    Complex.ofRealCLM.intervalIntegral_comp_comm (continuous_id.intervalIntegrable 0 a)]
  simp [Complex.ofRealCLM_apply]

private lemma j0NormSqIntegral_zero (a : ℝ) : j0NormSqIntegral a 0 = a ^ 2 / 2 := by
  simp [j0NormSqIntegral, Complex.besselJ_zero]

private lemma j1DivNormSqIntegral_zero (a : ℝ) : j1DivNormSqIntegral a 0 = a ^ 4 / 16 := by
  have h0 : ‖besselJOneDiv 0‖ ^ 2 = (1 / 4 : ℝ) := by
    simp only [besselJOneDiv, ↓reduceIte, one_div, norm_inv, Complex.norm_ofNat]; norm_num
  have hint : ∫ ρ in (0 : ℝ)..a, ρ ^ 3 = a ^ 4 / 4 := by rw [integral_pow]; ring
  simp only [j1DivNormSqIntegral, zero_mul, h0, intervalIntegral.integral_mul_const, hint]; ring

private lemma tendsto_normSq_besselJ_zero_nhdsGT_zero (c : ToroidalCore) :
    Tendsto
      (fun ω : ℝ ↦ ‖Complex.besselJ 0
        (canonicalWaveNumber ω c.permeability c.conductivity * (c.crossRadius : ℂ))‖ ^ 2)
      (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous fun k : ℂ ↦ ‖Complex.besselJ 0 (k * (c.crossRadius : ℂ))‖ ^ 2 :=
    ((besselJ_zero_continuous.comp (continuous_id.mul continuous_const)).norm).pow 2
  simpa [Function.comp_def, Complex.besselJ_zero] using
    (hc.continuousAt.tendsto.comp
      (tendsto_canonicalWaveNumber_nhdsGT_zero_left c.permeability c.conductivity))

private lemma tendsto_j0NormSqIntegral_nhdsGT_zero (c : ToroidalCore) :
    Tendsto
      (fun ω : ℝ ↦ j0NormSqIntegral c.crossRadius
        (canonicalWaveNumber ω c.permeability c.conductivity))
      (𝓝[>] 0) (𝓝 (c.crossRadius ^ 2 / 2)) := by
  simpa [Function.comp_def, j0NormSqIntegral_zero] using
    ((continuous_j0NormSqIntegral c.crossRadius_pos.le).continuousAt.tendsto.comp
      (tendsto_canonicalWaveNumber_nhdsGT_zero_left c.permeability c.conductivity))

/-- Repair (2) for Eq. (267): in the low-conductivity limit `σ → 0⁺`, the ratio
`(‖E₁(σ)‖² G_h) / P_h(σ)` converges to `1`. -/
theorem tendsto_circuitHysteresisLoss_div_hysteresisLoss_nhdsGT_zero (c : ToroidalCore)
    (N₁ : ℕ) {ω : ℝ} {I : ℂ} (hω : 0 < ω) (hN₁ : N₁ ≠ 0) (hI : I ≠ 0)
    (hμ_re : 0 < c.muReal) (hμ_im : 0 < c.muLoss) :
    Tendsto
      (fun σ : ℝ ↦ if hσ : 0 < σ then
        (‖inducedEmf (coreWithConductivity c σ hσ) N₁ ω I
            (canonicalWaveNumber ω c.permeability σ)‖ ^ 2 *
          hysteresisConductance c N₁ ω) /
          hysteresisLoss (coreWithConductivity c σ hσ) N₁ ω I
            (canonicalWaveNumber ω c.permeability σ)
      else 0)
      (𝓝[>] 0) (𝓝 1) := by
  set a : ℝ := c.crossRadius
  have ha : 0 < a := c.crossRadius_pos
  have hμ_re' : 0 < c.permeability.re := by rwa [ToroidalCore.muReal_def] at hμ_re
  have hμ_ne : c.permeability ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hμ_re'; exact lt_irrefl 0 hμ_re'
  have hk_tend := tendsto_canonicalWaveNumber_nhdsGT_zero_right ω c.permeability
  have hnum_tend : Tendsto
      (fun σ : ℝ ↦ (2 / a ^ 2) * ‖j0Integral a (canonicalWaveNumber ω c.permeability σ)‖ ^ 2)
      (𝓝[>] 0) (𝓝 (a ^ 2 / 2)) := by
    have hc : Continuous fun k : ℂ ↦ (2 / a ^ 2) * ‖j0Integral a k‖ ^ 2 :=
      continuous_const.mul (((continuous_j0Integral ha.le).norm).pow 2)
    have hlim : (2 / a ^ 2) * ‖j0Integral a 0‖ ^ 2 = a ^ 2 / 2 := by
      rw [j0Integral_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      field_simp [ha.ne']
    simpa [Function.comp_def, hlim] using (hc.continuousAt.tendsto.comp hk_tend)
  have hden_tend : Tendsto
      (fun σ : ℝ ↦ j0NormSqIntegral a (canonicalWaveNumber ω c.permeability σ))
      (𝓝[>] 0) (𝓝 (a ^ 2 / 2)) := by
    simpa [Function.comp_def, j0NormSqIntegral_zero] using
      ((continuous_j0NormSqIntegral ha.le).continuousAt.tendsto.comp hk_tend)
  have hquo : Tendsto
      (fun σ : ℝ ↦ ((2 / a ^ 2) * ‖j0Integral a (canonicalWaveNumber ω c.permeability σ)‖ ^ 2) /
        j0NormSqIntegral a (canonicalWaveNumber ω c.permeability σ))
      (𝓝[>] 0) (𝓝 1) := by
    have h := hnum_tend.div hden_tend (by positivity)
    rwa [div_self (by positivity)] at h
  refine hquo.congr' (eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦ ?_)
  dsimp only; symm; simp only [hσ, ↓reduceDIte]
  set cσ : ToroidalCore := coreWithConductivity c σ hσ
  set k : ℂ := canonicalWaveNumber ω c.permeability σ
  have hcσ_r : cσ.crossRadius = a := by
    dsimp only [a]; rw [ToroidalCore.crossRadius_def, ToroidalCore.crossRadius_def]; rfl
  have hcσ_lm : cσ.meanPathLength = c.meanPathLength := by
    rw [ToroidalCore.meanPathLength_def, ToroidalCore.meanDiam_def,
      c.meanPathLength_def, c.meanDiam_def]; rfl
  have hcσ_loss : cσ.muLoss = c.muLoss := by rw [ToroidalCore.muLoss_def, c.muLoss_def]; rfl
  have hJ : Complex.besselJ 0 (k * (a : ℂ)) ≠ 0 :=
    besselJ_zero_ne_zero_of_sq_eq_waveNumberSq ha hω hσ (Or.inl hμ_re')
      (canonicalWaveNumber_sq ω c.permeability σ)
  have hΦ : inducedEmf cσ N₁ ω I k =
      Complex.I * (ω : ℂ) * (N₁ : ℂ) * (2 * Real.pi : ℂ) * c.permeability *
        (surfaceMagneticField cσ N₁ I / Complex.besselJ 0 (k * (a : ℂ))) *
        j0Integral a k := by
    rw [inducedEmf_def, magneticFluxPhi_eq_two_pi_mul_integral, hcσ_r]
    have heq : (fun ρ : ℝ ↦ (ρ : ℂ) * magneticFluxDensityBz cσ N₁ I k ρ) =
        fun ρ : ℝ ↦ (c.permeability * surfaceMagneticField cσ N₁ I /
          Complex.besselJ 0 (k * (a : ℂ))) * ((ρ : ℂ) * Complex.besselJ 0 (k * (ρ : ℂ))) := by
      ext ρ; rw [magneticFluxDensityBz_def, magneticFieldHz_def, hcσ_r]
      dsimp only [cσ, coreWithConductivity]; ring
    rw [heq, intervalIntegral.integral_const_mul]; dsimp only [j0Integral]; ring
  have hPh : hysteresisLoss cσ N₁ ω I k =
      (2 * Real.pi * c.meanPathLength * ω * c.muLoss * ‖surfaceMagneticField cσ N₁ I‖ ^ 2 /
        ‖Complex.besselJ 0 (k * (a : ℂ))‖ ^ 2) * j0NormSqIntegral a k := by
    rw [hysteresisLoss_def, hcσ_r, hcσ_lm, hcσ_loss, j0NormSqIntegral]
  rw [hΦ, hPh, hysteresisConductance_eq, c.crossArea_def]
  simp only [norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, one_mul, Complex.norm_real,
    Complex.norm_natCast, Real.norm_of_nonneg hω.le, Real.norm_of_nonneg Real.pi_pos.le,
    mul_pow, div_pow, Complex.normSq_eq_norm_sq]
  have hsurf1_ne : ‖surfaceMagneticField cσ N₁ I‖ ≠ 0 := by
    refine norm_ne_zero_iff.mpr ?_
    rw [surfaceMagneticField_def]
    exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hN₁) hI)
      (Complex.ofReal_ne_zero.mpr cσ.meanPathLength_pos.ne')
  have hsurf_ne : ‖surfaceMagneticField cσ N₁ I‖ ^ 2 ≠ 0 := pow_ne_zero 2 hsurf1_ne
  have hJ_ne : ‖Complex.besselJ 0 (k * (a : ℂ))‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hJ)
  have hμn_ne : ‖c.permeability‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hμ_ne)
  have hden_ne : j0NormSqIntegral a k ≠ 0 := (integral_mul_besselJ_zero_normSq_pos ha k).ne'
  dsimp only [a] at *
  field_simp [hsurf1_ne, hsurf_ne, hJ_ne, hω.ne', (Nat.cast_ne_zero.mpr hN₁ : (N₁ : ℝ) ≠ 0),
    c.crossRadius_pos.ne', Real.pi_ne_zero, c.meanPathLength_pos.ne', hμ_im.ne', hμn_ne, hden_ne]

/-! ### 4. Apparent Permeability & Low-Frequency Scaling -/

/-- Apparent magnetic permeability `μ_app = Im(-(k / (ω σ a)) (2 J₁(k a) / J₀(k a)))`
extracted from the reactive core impedance (Eq. 300). -/
def apparentPermeability (a ω σ : ℝ) (k : ℂ) : ℝ :=
  (-(k / ((ω : ℂ) * (σ : ℂ) * (a : ℂ))) *
    (2 * Complex.besselJ 1 (k * (a : ℂ)) / Complex.besselJ 0 (k * (a : ℂ)))).im

lemma apparentPermeability_def (a ω σ : ℝ) (k : ℂ) :
    apparentPermeability a ω σ k =
      (-(k / ((ω : ℂ) * (σ : ℂ) * (a : ℂ))) *
        (2 * Complex.besselJ 1 (k * (a : ℂ)) / Complex.besselJ 0 (k * (a : ℂ)))).im := by rfl

/-- Equivalence of `apparentPermeability` with `(l_m / (ω N₁² A)) Im(Z_core)`
(Eq. 295, Table 1 L318). -/
theorem apparentPermeability_eq_coreImpedance_im (c : ToroidalCore) (N₁ : ℕ) {ω : ℝ}
    (hω : ω ≠ 0) (hN₁ : N₁ ≠ 0) {k : ℂ}
    (hk : k ^ 2 = waveNumberSq ω c.permeability c.conductivity) :
    apparentPermeability c.crossRadius ω c.conductivity k =
      (c.meanPathLength / (ω * (N₁ : ℝ) ^ 2 * c.crossArea)) *
        (coreImpedance c N₁ ω k).im := by
  rw [coreImpedance_eq_waveNumber_form c N₁ ω hk, apparentPermeability_def]
  have hfac : -((N₁ : ℂ) ^ 2 * (c.crossArea : ℂ) * k /
      ((c.conductivity : ℂ) * (c.crossRadius : ℂ) * (c.meanPathLength : ℂ))) *
      (2 * Complex.besselJ 1 (k * (c.crossRadius : ℂ)) /
        Complex.besselJ 0 (k * (c.crossRadius : ℂ))) =
      ((ω * (N₁ : ℝ) ^ 2 * c.crossArea / c.meanPathLength : ℝ) : ℂ) *
        (-(k / ((ω : ℂ) * (c.conductivity : ℂ) * (c.crossRadius : ℂ))) *
          (2 * Complex.besselJ 1 (k * (c.crossRadius : ℂ)) /
            Complex.besselJ 0 (k * (c.crossRadius : ℂ)))) := by
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    have hσc : (c.conductivity : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.conductivity_pos.ne'
    have hac : (c.crossRadius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.crossRadius_pos.ne'
    have hlmc : (c.meanPathLength : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr c.meanPathLength_pos.ne'
    push_cast; field_simp [hωc, hσc, hac, hlmc]
  rw [hfac]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  field_simp [hω, (Nat.cast_ne_zero.mpr hN₁ : (N₁ : ℝ) ≠ 0),
    c.crossArea_pos.ne', c.meanPathLength_pos.ne']

/-- Exact magnetic-energy weighted average formula for `μ_app`:
`μ_app = μ' (2 / a²) ∫₀ᵃ ρ ‖J₀(k ρ) / J₀(k a)‖² dρ` whenever `k² = -j ω μ_c σ`
and `J₀(k a) ≠ 0`. -/
theorem apparentPermeability_eq_energy_avg (c : ToroidalCore) {ω : ℝ} (hω : ω ≠ 0) {k : ℂ}
    (hk : k ^ 2 = waveNumberSq ω c.permeability c.conductivity)
    (hJ : Complex.besselJ 0 (k * (c.crossRadius : ℂ)) ≠ 0) :
    apparentPermeability c.crossRadius ω c.conductivity k =
      c.muReal * (2 / c.crossRadius ^ 2) *
        ∫ ρ in (0 : ℝ)..c.crossRadius,
          ρ * ‖Complex.besselJ 0 (k * (ρ : ℂ)) /
            Complex.besselJ 0 (k * (c.crossRadius : ℂ))‖ ^ 2 := by
  have him := coreImpedance_im_mul_normSq c 1 ω 1 hk hJ
  simp only [norm_one, one_pow, mul_one] at him
  rw [apparentPermeability_eq_coreImpedance_im c 1 hω one_ne_zero hk, him, c.crossArea_def]
  have heq : (fun ρ : ℝ ↦ ρ * ‖magneticFieldHz c 1 1 k ρ‖ ^ 2) =
      fun ρ : ℝ ↦ (1 / c.meanPathLength ^ 2) *
        (ρ * ‖Complex.besselJ 0 (k * (ρ : ℂ)) /
          Complex.besselJ 0 (k * (c.crossRadius : ℂ))‖ ^ 2) := by
    ext ρ; rw [magneticFieldHz_def, surfaceMagneticField_def]
    simp only [Nat.cast_one, one_mul, norm_mul, norm_div, norm_one, Complex.norm_real,
      Real.norm_of_nonneg c.meanPathLength_pos.le, mul_pow, div_pow]
    ring
  rw [heq, intervalIntegral.integral_const_mul]
  field_simp [hω, Real.pi_ne_zero, c.crossRadius_pos.ne', c.meanPathLength_pos.ne']; ring

/-- Positivity `0 < μ_app` whenever `0 < μ'`, `0 < ω`, and `k² = -j ω μ_c σ`. -/
theorem apparentPermeability_pos (c : ToroidalCore) {ω : ℝ} (hω : 0 < ω)
    (hμ_re : 0 < c.muReal) {k : ℂ}
    (hk : k ^ 2 = waveNumberSq ω c.permeability c.conductivity) :
    0 < apparentPermeability c.crossRadius ω c.conductivity k := by
  have hμ_re' : 0 < c.permeability.re := by rwa [ToroidalCore.muReal_def] at hμ_re
  have hJ : Complex.besselJ 0 (k * (c.crossRadius : ℂ)) ≠ 0 :=
    besselJ_zero_ne_zero_of_sq_eq_waveNumberSq c.crossRadius_pos hω c.conductivity_pos
      (Or.inl hμ_re') hk
  rw [apparentPermeability_eq_energy_avg c hω.ne' hk hJ]
  have heq : (fun ρ : ℝ ↦ ρ * ‖Complex.besselJ 0 (k * (ρ : ℂ)) /
        Complex.besselJ 0 (k * (c.crossRadius : ℂ))‖ ^ 2) =
      fun ρ : ℝ ↦ (1 / ‖Complex.besselJ 0 (k * (c.crossRadius : ℂ))‖ ^ 2) *
        (ρ * ‖Complex.besselJ 0 (k * (ρ : ℂ))‖ ^ 2) := by
    ext ρ; rw [norm_div, div_pow]; ring
  rw [heq, intervalIntegral.integral_const_mul]
  have hint := integral_mul_besselJ_zero_normSq_pos c.crossRadius_pos k
  have ha := c.crossRadius_pos
  have hJn : 0 < ‖Complex.besselJ 0 (k * (c.crossRadius : ℂ))‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hJ)
  positivity

/-- Low-frequency apparent permeability limit (Section 6.2, L399):
`μ_app(ω) → μ'` as `ω → 0⁺`. -/
theorem tendsto_apparentPermeability_nhdsGT_zero (c : ToroidalCore) (hμ_re : 0 < c.muReal) :
    Tendsto
      (fun ω : ℝ ↦ apparentPermeability c.crossRadius ω c.conductivity
        (canonicalWaveNumber ω c.permeability c.conductivity))
      (𝓝[>] 0) (𝓝 c.muReal) := by
  set a : ℝ := c.crossRadius
  have ha : 0 < a := c.crossRadius_pos
  have hμ_re' : 0 < c.permeability.re := by rwa [ToroidalCore.muReal_def] at hμ_re
  have hprod : Tendsto
      (fun ω : ℝ ↦ (c.muReal * (2 / a ^ 2)) *
        (j0NormSqIntegral a (canonicalWaveNumber ω c.permeability c.conductivity) /
          ‖Complex.besselJ 0
            (canonicalWaveNumber ω c.permeability c.conductivity * (a : ℂ))‖ ^ 2))
      (𝓝[>] 0) (𝓝 c.muReal) := by
    have h := ((tendsto_j0NormSqIntegral_nhdsGT_zero c).div
      (tendsto_normSq_besselJ_zero_nhdsGT_zero c) one_ne_zero).const_mul (c.muReal * (2 / a ^ 2))
    have hlim : (c.muReal * (2 / a ^ 2)) * ((a ^ 2 / 2) / 1) = c.muReal := by field_simp [ha.ne']
    rwa [hlim] at h
  refine hprod.congr' (eventually_mem_nhdsWithin.mono fun ω (hω : 0 < ω) ↦ ?_)
  dsimp only
  set k : ℂ := canonicalWaveNumber ω c.permeability c.conductivity
  have hJ : Complex.besselJ 0 (k * (a : ℂ)) ≠ 0 :=
    besselJ_zero_ne_zero_of_sq_eq_waveNumberSq ha hω c.conductivity_pos (Or.inl hμ_re')
      (canonicalWaveNumber_sq ω c.permeability c.conductivity)
  change _ = apparentPermeability a ω c.conductivity k
  rw [apparentPermeability_eq_energy_avg c hω.ne'
    (canonicalWaveNumber_sq ω c.permeability c.conductivity) hJ]
  have heq : (fun ρ : ℝ ↦ ρ * ‖Complex.besselJ 0 (k * (ρ : ℂ)) /
        Complex.besselJ 0 (k * (a : ℂ))‖ ^ 2) =
      fun ρ : ℝ ↦ (1 / ‖Complex.besselJ 0 (k * (a : ℂ))‖ ^ 2) *
        (ρ * ‖Complex.besselJ 0 (k * (ρ : ℂ))‖ ^ 2) := by
    ext ρ; rw [norm_div, div_pow]; ring
  rw [heq, intervalIntegral.integral_const_mul]; dsimp only [j0NormSqIntegral, a]; ring

/-- Low-frequency linear hysteresis-loss scaling (Section 6.3, L419):
`P_h(ω) / ω → (N₁² A / l_m) ‖I‖² μ''` as `ω → 0⁺`. -/
theorem tendsto_hysteresisLoss_div_omega_nhdsGT_zero (c : ToroidalCore) (N₁ : ℕ) (I : ℂ) :
    Tendsto
      (fun ω : ℝ ↦ hysteresisLoss c N₁ ω I
        (canonicalWaveNumber ω c.permeability c.conductivity) / ω)
      (𝓝[>] 0) (𝓝 (((N₁ : ℝ) ^ 2 * c.crossArea / c.meanPathLength) * ‖I‖ ^ 2 * c.muLoss)) := by
  set a : ℝ := c.crossRadius
  set C₀ : ℝ := 2 * Real.pi * c.meanPathLength * c.muLoss * ‖surfaceMagneticField c N₁ I‖ ^ 2
  have hlim_eq : C₀ * ((a ^ 2 / 2) / 1) =
      ((N₁ : ℝ) ^ 2 * c.crossArea / c.meanPathLength) * ‖I‖ ^ 2 * c.muLoss := by
    dsimp only [C₀, a]; rw [surfaceMagneticField_def, c.crossArea_def]
    simp only [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg c.meanPathLength_pos.le, div_pow, mul_pow]
    field_simp [c.meanPathLength_pos.ne']
  have hprod : Tendsto
      (fun ω : ℝ ↦ C₀ *
        (j0NormSqIntegral a (canonicalWaveNumber ω c.permeability c.conductivity) /
          ‖Complex.besselJ 0
            (canonicalWaveNumber ω c.permeability c.conductivity * (a : ℂ))‖ ^ 2))
      (𝓝[>] 0) (𝓝 (((N₁ : ℝ) ^ 2 * c.crossArea / c.meanPathLength) * ‖I‖ ^ 2 * c.muLoss)) := by
    have h := ((tendsto_j0NormSqIntegral_nhdsGT_zero c).div
      (tendsto_normSq_besselJ_zero_nhdsGT_zero c) one_ne_zero).const_mul C₀
    rwa [hlim_eq] at h
  refine hprod.congr' (eventually_mem_nhdsWithin.mono fun ω (hω : 0 < ω) ↦ ?_)
  dsimp only; rw [hysteresisLoss_def]; dsimp only [C₀, j0NormSqIntegral, a]
  field_simp [hω.ne']

/-- Low-frequency quadratic eddy-current loss scaling (Section 6.3, L419):
`P_e(ω) / ω² → (N₁² A² σ ‖μ_c‖² ‖I‖²) / (8 π l_m)` as `ω → 0⁺`. -/
theorem tendsto_eddyCurrentLoss_div_omega_sq_nhdsGT_zero (c : ToroidalCore) (N₁ : ℕ) (I : ℂ) :
    Tendsto
      (fun ω : ℝ ↦ eddyCurrentLoss c N₁ I
        (canonicalWaveNumber ω c.permeability c.conductivity) / ω ^ 2)
      (𝓝[>] 0)
      (𝓝 (((N₁ : ℝ) ^ 2 * c.crossArea ^ 2 * c.conductivity *
        ‖c.permeability‖ ^ 2 * ‖I‖ ^ 2) / (8 * Real.pi * c.meanPathLength))) := by
  set a : ℝ := c.crossRadius
  have hint_tend : Tendsto
      (fun ω : ℝ ↦ j1DivNormSqIntegral a (canonicalWaveNumber ω c.permeability c.conductivity))
      (𝓝[>] 0) (𝓝 (a ^ 4 / 16)) := by
    simpa [Function.comp_def, j1DivNormSqIntegral_zero] using
      ((continuous_j1DivNormSqIntegral c.crossRadius_pos.le).continuousAt.tendsto.comp
        (tendsto_canonicalWaveNumber_nhdsGT_zero_left c.permeability c.conductivity))
  set C₁ : ℝ := 2 * Real.pi * c.meanPathLength * c.conductivity *
    ‖c.permeability‖ ^ 2 * ‖surfaceMagneticField c N₁ I‖ ^ 2
  have hlim_eq : C₁ * ((a ^ 4 / 16) / 1) =
      ((N₁ : ℝ) ^ 2 * c.crossArea ^ 2 * c.conductivity *
        ‖c.permeability‖ ^ 2 * ‖I‖ ^ 2) / (8 * Real.pi * c.meanPathLength) := by
    dsimp only [C₁, a]; rw [surfaceMagneticField_def, c.crossArea_def]
    simp only [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg c.meanPathLength_pos.le, div_pow, mul_pow]
    field_simp [Real.pi_ne_zero, c.meanPathLength_pos.ne']; ring
  have hprod : Tendsto
      (fun ω : ℝ ↦ C₁ *
        (j1DivNormSqIntegral a (canonicalWaveNumber ω c.permeability c.conductivity) /
          ‖Complex.besselJ 0
            (canonicalWaveNumber ω c.permeability c.conductivity * (a : ℂ))‖ ^ 2))
      (𝓝[>] 0)
      (𝓝 (((N₁ : ℝ) ^ 2 * c.crossArea ^ 2 * c.conductivity *
        ‖c.permeability‖ ^ 2 * ‖I‖ ^ 2) / (8 * Real.pi * c.meanPathLength))) := by
    have h := (hint_tend.div (tendsto_normSq_besselJ_zero_nhdsGT_zero c)
      one_ne_zero).const_mul C₁
    rwa [hlim_eq] at h
  refine hprod.congr' (eventually_mem_nhdsWithin.mono fun ω (hω : 0 < ω) ↦ ?_)
  dsimp only
  set k : ℂ := canonicalWaveNumber ω c.permeability c.conductivity
  have hk_norm_sq : ‖k‖ ^ 2 = ω * ‖c.permeability‖ * c.conductivity := by
    have hsq : ‖k‖ ^ 2 = ‖k ^ 2‖ := (norm_pow k 2).symm
    rw [hsq, canonicalWaveNumber_sq, waveNumberSq_def]
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hω.le, Real.norm_of_nonneg c.conductivity_pos.le]
  have hint_j1 : ∫ ρ in (0 : ℝ)..a, ρ * ‖Complex.besselJ 1 (k * (ρ : ℂ))‖ ^ 2 =
      ‖k‖ ^ 2 * j1DivNormSqIntegral a k := by
    have heq : (fun ρ : ℝ ↦ ρ * ‖Complex.besselJ 1 (k * (ρ : ℂ))‖ ^ 2) =
        fun ρ : ℝ ↦ ‖k‖ ^ 2 * (ρ ^ 3 * ‖besselJOneDiv (k * (ρ : ℂ))‖ ^ 2) := by
      ext ρ
      rw [besselJ_one_eq_mul_besselJOneDiv (k * (ρ : ℂ)), norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
      ring
    rw [heq, intervalIntegral.integral_const_mul]; rfl
  rw [eddyCurrentLoss_def]
  dsimp only [C₁, j1DivNormSqIntegral, a] at *
  rw [hint_j1, hk_norm_sq]
  field_simp [hω.ne', c.conductivity_pos.ne']

end Papers.arxiv_2606_18270
