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

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2606_28940.SensingZones
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic

/-!
# Sensing Analysis: Detection Probability and Lambert-$W$ Sensing Radius

This module formalizes Section III (Theorems 1–2 and Remarks 2–3) and Appendices A–B of
`arXiv:2606.28940v1`:

1. **Theorem 1 & Appendix A**:
   product probability space (`detectionProductMeasure`) carrying independent uniform azimuthal
   beam offset $\phi \sim \mathrm{Unif}[-\pi, \pi]$, Bernoulli LoS indicator
   $B_{\mathrm{LoS}} \sim \mathrm{Bernoulli}(p_{\mathsf{L}}(r, H))$, and Swerling I RCS
   $\sigma \sim \mathrm{Exp}(1/\bar{\sigma})$, mutual independence (`iIndepFun`), derivation of
   $\mathrm{P_d}(r) = \frac{\gamma}{2\pi} p_{\mathsf{L}}(r, H) e^{-\sigma_{\min}/\bar{\sigma}}$,
   and the power-independent LoS ceiling of Remark 2.
2. **Theorem 2 & Appendix B**:
   closed-form power-limited 3D sensing distance $d_{\mathrm{s}}$ via `Real.lambertW`, exact
   equivalence $\mathrm{P_d^{snr}}(r) \ge \delta \iff d(r, H) \le d_{\mathrm{s}} \iff r \le
   \sqrt{d_{\mathrm{s}}^2 - H^2}$, supremum characterization $r_{\mathrm{s}} =
   \min(r_{\mathrm{s}}^{\mathrm{snr}}, r_{\mathrm{L}})$, and the blockage-dominant versus
   SNR-dominant regime dichotomy of Remark 3.

## Main declarations

- `Papers.arxiv_2606_28940.uniformOffsetMeasure`,
  `Papers.arxiv_2606_28940.detectionProductMeasure`,
  `Papers.arxiv_2606_28940.iIndepFun_detectionProductMeasure`,
  `Papers.arxiv_2606_28940.detectionProb_eq_measureReal_product`,
  `Papers.arxiv_2606_28940.detectionProb_eq_product`,
  `Papers.arxiv_2606_28940.detectionProb_le_los_ceiling`:
  Theorem 1, Appendix A product-space derivation, and Remark 2 LoS ceiling.
- `Papers.arxiv_2606_28940.snrCapacityConst`,
  `Papers.arxiv_2606_28940.criticalSlantDist`,
  `Papers.arxiv_2606_28940.criticalSlantDistNorm`,
  `Papers.arxiv_2606_28940.criticalSlantDist_rpow_mul_exp`,
  `Papers.arxiv_2606_28940.le_snrCondDetectionProb_iff_slantDist_le`,
  `Papers.arxiv_2606_28940.le_snrCondDetectionProb_iff_le_snrSensingRadius`,
  `Papers.arxiv_2606_28940.reliableSensingDistSup_snrCondDetectionProb`,
  `Papers.arxiv_2606_28940.reliableSensingDistSup_condDetectionProb_le_snrSensingRadius`,
  `Papers.arxiv_2606_28940.reliableSensingDistSup_stepCondDetectionProb`,
  `Papers.arxiv_2606_28940.reliableSensingDistSup_condDetectionProb_lt_maxReliableSensingRadius`,
  `Papers.arxiv_2606_28940.maxReliableSensingRadius_regime_dichotomy`:
  Theorem 2, Appendix B Lambert-$W$ derivation, Remark 3 regime decomposition, and smooth vs. step
  blockage separation.

## Source correspondence

- `uav_isac_f.tex` (`arXiv:2606.28940v1`):
  - Section III, lines 772–813: Theorem 1, Remark 2, Theorem 2 (eqs. (28)–(29)), Remark 3.
  - Appendices A and B.

## Formalization Notes

- In Theorem 2 (eq. (29), line 805) and Appendix B (line 1815), the mean RCS factor $\bar{\sigma}$
  present in eq. `\label{eq:Pd_cond}` (line 420) and Theorem 1 (eq. `\label{detectionprobability}`,
  line 780) is omitted (matching $\bar{\sigma} = 1$ in Table III, line 1003). Both the general
  $\bar{\sigma} > 0$ formula (`criticalSlantDist`) and the $\bar{\sigma} = 1$ specialization
  (`criticalSlantDistNorm`) are formalized here.
- Definition 4 (eqs. `\label{eq:rs_def}`–`\label{eq:rs_min}`) and Theorem 2 (lines 791–795) write
  smooth $\mathrm{P_d^{cond}}(r)$ inside $\sup\{r \ge 0 : \mathrm{P_d^{cond}}(r) \ge \delta\}$
  while evaluating the step-blockage model (`stepCondDetectionProb`). Theorem
  `reliableSensingDistSup_condDetectionProb_lt_maxReliableSensingRadius` proves strict inequality
  for finite $b \ge 0$ when $1/(1+a) < \delta < 1$ in the blockage-dominant regime.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_28940

/-! ### Theorem 1 & Appendix A: Blockage-aware directional detection probability -/

/-- When the vehicle azimuth $\theta$ lies within the main-lobe sector
$|\theta - \Theta_{\mathrm{o}}| \le \gamma / 2$, the radar sensing SNR meets threshold
$\tau_{\mathrm{s}}$ if and only if the target RCS $\sigma$ meets `rcsThreshold`. -/
theorem le_sensingSNR_iff_rcsThreshold_le {Pt γ Θo lamC α κf N0 d θ σ τs : ℝ}
    (hPt : 0 < Pt) (hγ : 0 < γ) (hlamC : lamC ≠ 0) (hd : 0 < d) (hN0 : 0 < N0)
    (halign : |θ - Θo| ≤ γ / 2) :
    τs ≤ sensingSNR Pt γ Θo lamC α κf N0 d θ σ ↔ rcsThreshold Pt γ lamC α κf N0 τs d ≤ σ := by
  have hGs : 0 < mainLobeGain γ := mainLobeGain_pos hγ
  have hnum_pos : 0 < Pt * mainLobeGain γ ^ 2 * lamC ^ 2 :=
    mul_pos (mul_pos hPt (sq_pos_of_pos hGs)) (sq_pos_of_ne_zero hlamC)
  have hden_pos : 0 < (4 * Real.pi) ^ 3 * d ^ (2 * α) * N0 :=
    mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hd _)) hN0
  have hexp_pos : 0 < Real.exp (-2 * κf * d) := Real.exp_pos _
  rw [sensingSNR_def, effectiveSensingGain_of_le γ halign, rcsThreshold_def,
    ← div_le_iff₀ hexp_pos, le_div_iff₀ hden_pos, div_le_iff₀ hnum_pos,
    div_eq_mul_inv, ← Real.exp_neg]
  have hneg : -(-2 * κf * d) = 2 * κf * d := by ring
  rw [hneg]
  constructor <;> intro h <;> linarith

/-- When the vehicle azimuth $\theta$ lies outside the main-lobe sector
$|\theta - \Theta_{\mathrm{o}}| > \gamma / 2$, the radar sensing SNR is $0$. -/
@[simp]
theorem sensingSNR_of_gt (Pt γ : ℝ) {Θo θ : ℝ} (lamC α κf N0 d σ : ℝ)
    (h : γ / 2 < |θ - Θo|) :
    sensingSNR Pt γ Θo lamC α κf N0 d θ σ = 0 := by
  simp [sensingSNR_def, effectiveSensingGain_of_gt γ h]

/-- Under the Swerling I exponential RCS model $\sigma \sim \mathrm{Exp}(1/\bar{\sigma})$, the
conditional detection probability given main-lobe alignment and LoS equals
`snrCondDetectionProb`. -/
theorem measureReal_rcsThreshold_le_swerlingRCSMeasure
    {H Pt γ lamC σBar α κf N0 τs r : ℝ}
    (hPt : 0 < Pt) (hγ : 0 < γ) (hlamC : lamC ≠ 0) (hσ : 0 < σBar)
    (hd : 0 < slantDist r H) (hN0 : 0 ≤ N0) (hτs : 0 ≤ τs) :
    (swerlingRCSMeasure σBar).real (Ici (rcsThreshold Pt γ lamC α κf N0 τs (slantDist r H))) =
      snrCondDetectionProb H Pt γ lamC σBar α κf N0 τs r := by
  have hGs : 0 < mainLobeGain γ := mainLobeGain_pos hγ
  have hlam2 : 0 < lamC ^ 2 := sq_pos_of_ne_zero hlamC
  have hd2α : 0 < slantDist r H ^ (2 * α) := Real.rpow_pos_of_pos hd _
  have hpi : 0 < Real.pi := Real.pi_pos
  have hthresh_nonneg : 0 ≤ rcsThreshold Pt γ lamC α κf N0 τs (slantDist r H) := by
    rw [rcsThreshold_def]
    positivity
  rw [measureReal_Ici_swerlingRCSMeasure hσ hthresh_nonneg, snrCondDetectionProb_def]

/-- Normalized uniform probability measure on the azimuth offset interval $[-\pi, \pi]$. -/
def uniformOffsetMeasure : Measure ℝ :=
  TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi

/-- Defining equation for `uniformOffsetMeasure`. -/
theorem uniformOffsetMeasure_def :
    uniformOffsetMeasure = TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi := (rfl)

/-- `uniformOffsetMeasure` is a genuine probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUniformOffsetMeasure :
    IsProbabilityMeasure uniformOffsetMeasure :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith [Real.pi_pos])

/-- For $\bar{\sigma} > 0$, `swerlingRCSMeasure σBar` is a genuine probability measure on `ℝ`. -/
theorem isProbabilityMeasure_swerlingRCSMeasure {σBar : ℝ} (hσ : 0 < σBar) :
    IsProbabilityMeasure (swerlingRCSMeasure σBar) := by
  rw [swerlingRCSMeasure_def]
  exact isProbabilityMeasure_expMeasure (one_div_pos.mpr hσ)

/-- Under a uniform azimuth offset on $[-\pi, \pi]$, the probability of beam alignment
$\{|\theta - \Theta_{\mathrm{o}}| \le \gamma / 2\}$ for $\gamma \in [0, 2\pi]$ is
$\frac{\gamma}{2\pi}$. -/
theorem uniformOffsetProb_abs_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ2π : γ ≤ 2 * Real.pi) :
    uniformOffsetMeasure.real {ϕ : ℝ | |ϕ| ≤ γ / 2} = γ / (2 * Real.pi) := by
  have hset : {ϕ : ℝ | |ϕ| ≤ γ / 2} = Icc (-(γ / 2)) (γ / 2) := by
    ext ϕ; simp [abs_le]
  have hvol : volume (Icc (-(γ / 2)) (γ / 2) ∩ Ioc (-Real.pi) Real.pi) = ENNReal.ofReal γ := by
    refine le_antisymm ?_ ?_
    · calc volume (Icc (-(γ / 2)) (γ / 2) ∩ Ioc (-Real.pi) Real.pi)
          ≤ volume (Icc (-(γ / 2)) (γ / 2)) := measure_mono inter_subset_left
        _ = ENNReal.ofReal γ := by rw [Real.volume_Icc]; ring_nf
    · have hsub : Ioc (-(γ / 2)) (γ / 2) ⊆ Icc (-(γ / 2)) (γ / 2) ∩ Ioc (-Real.pi) Real.pi :=
        fun ϕ hϕ ↦ ⟨⟨hϕ.1.le, hϕ.2⟩, ⟨by linarith [hϕ.1], by linarith [hϕ.2]⟩⟩
      calc ENNReal.ofReal γ
          = volume (Ioc (-(γ / 2)) (γ / 2)) := by rw [Real.volume_Ioc]; ring_nf
        _ ≤ volume (Icc (-(γ / 2)) (γ / 2) ∩ Ioc (-Real.pi) Real.pi) := measure_mono hsub
  rw [hset, uniformOffsetMeasure_def, measureReal_def, TauCeti.Probability.uniformMeasure_apply,
    hvol, show Real.pi - -Real.pi = 2 * Real.pi by ring, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hγ0]
  ring

/-- Unit-interval LoS probability parameter for Bernoulli trial construction. -/
def losUnitInterval (a b r H : ℝ) (ha : 0 ≤ a) : unitInterval :=
  ⟨losProb a b r H, (losProb_pos ha b r H).le, losProb_le_one ha b r H⟩

/-- Joint product probability measure on `ℝ × ℝ × ℝ` modeling independent
`(beamOffset, losIndicator, rcs)` for a vehicle at horizontal distance $r$ and UAV altitude $H$. -/
def detectionProductMeasure (a b r H σBar : ℝ) (ha : 0 ≤ a) : Measure (ℝ × ℝ × ℝ) :=
  uniformOffsetMeasure.prod
    ((bernoulliMeasure (1 : ℝ) 0 (losUnitInterval a b r H ha)).prod (swerlingRCSMeasure σBar))

/-- Defining equation for `detectionProductMeasure`. -/
theorem detectionProductMeasure_def (a b r H σBar : ℝ) (ha : 0 ≤ a) :
    detectionProductMeasure a b r H σBar ha =
      uniformOffsetMeasure.prod
        ((bernoulliMeasure (1 : ℝ) 0 (losUnitInterval a b r H ha)).prod
          (swerlingRCSMeasure σBar)) := (rfl)

/-- For $\bar{\sigma} > 0$, `detectionProductMeasure` is a probability measure. -/
theorem isProbabilityMeasure_detectionProductMeasure (a b r H : ℝ) {σBar : ℝ}
    (ha : 0 ≤ a) (hσ : 0 < σBar) :
    IsProbabilityMeasure (detectionProductMeasure a b r H σBar ha) := by
  have : IsProbabilityMeasure (swerlingRCSMeasure σBar) :=
    isProbabilityMeasure_swerlingRCSMeasure hσ
  rw [detectionProductMeasure_def]
  infer_instance

/-- Mutual independence under `detectionProductMeasure` of the azimuthal offset $\phi = \omega.1$,
LoS indicator $I_{\mathrm{LoS}} = \omega.2.1$, and Swerling I RCS $\sigma = \omega.2.2$. -/
theorem iIndepFun_detectionProductMeasure (a b r H : ℝ) {σBar : ℝ}
    (ha : 0 ≤ a) (hσ : 0 < σBar) :
    iIndepFun (ι := Fin 3)
      ![fun ω : ℝ × ℝ × ℝ ↦ ω.1, fun ω : ℝ × ℝ × ℝ ↦ ω.2.1, fun ω : ℝ × ℝ × ℝ ↦ ω.2.2]
      (detectionProductMeasure a b r H σBar ha) := by
  let P := detectionProductMeasure a b r H σBar ha
  have : IsProbabilityMeasure P := isProbabilityMeasure_detectionProductMeasure a b r H ha hσ
  let μ₀ : Measure ℝ := uniformOffsetMeasure
  let μ₁ : Measure ℝ := bernoulliMeasure (1 : ℝ) 0 (losUnitInterval a b r H ha)
  let μ₂ : Measure ℝ := swerlingRCSMeasure σBar
  have : IsProbabilityMeasure μ₂ := isProbabilityMeasure_swerlingRCSMeasure hσ
  let f : Fin 3 → (ℝ × ℝ × ℝ) → ℝ :=
    ![fun ω ↦ ω.1, fun ω ↦ ω.2.1, fun ω ↦ ω.2.2]
  have hf_meas : ∀ i : Fin 3, Measurable (f i) := by
    intro i
    fin_cases i
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd
  have hpi_meas : Measurable (fun ω (i : Fin 3) ↦ f i ω) := measurable_pi_iff.mpr hf_meas
  have hmap_i (i : Fin 3) : P.map (f i) = ![μ₀, μ₁, μ₂] i := by
    fin_cases i
    · change P.fst = μ₀
      dsimp only [P]
      rw [detectionProductMeasure_def, Measure.fst_prod]
    · change P.map (Prod.fst ∘ Prod.snd) = μ₁
      rw [← Measure.map_map measurable_fst measurable_snd]
      change (P.snd).fst = μ₁
      dsimp only [P]
      rw [detectionProductMeasure_def, Measure.snd_prod, Measure.fst_prod]
    · change P.map (Prod.snd ∘ Prod.snd) = μ₂
      rw [← Measure.map_map measurable_snd measurable_snd]
      change (P.snd).snd = μ₂
      dsimp only [P]
      rw [detectionProductMeasure_def, Measure.snd_prod, Measure.snd_prod]
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hf_meas i).aemeasurable)]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hpre : (fun ω (i : Fin 3) ↦ f i ω) ⁻¹' (pi univ s) = s 0 ×ˢ (s 1 ×ˢ s 2) := by
    ext ⟨x, y, z⟩
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_prod]
    constructor
    · intro h
      exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
  rw [Measure.map_apply hpi_meas (MeasurableSet.univ_pi hs), hpre, Fin.prod_univ_three]
  change P (s 0 ×ˢ (s 1 ×ˢ s 2)) = (P.map (f 0)) (s 0) * (P.map (f 1)) (s 1) * (P.map (f 2)) (s 2)
  rw [hmap_i 0, hmap_i 1, hmap_i 2]
  dsimp only [P]
  rw [detectionProductMeasure_def, Measure.prod_prod, Measure.prod_prod, mul_assoc]
  rfl

/-- On the product probability space carrying mutually independent uniform beam offset $\phi$,
Bernoulli LoS indicator $I_{\mathrm{LoS}}$, and Swerling I RCS $\sigma$, the joint detection
event $\{|\phi| \le \gamma/2 \wedge I_{\mathrm{LoS}} = 1 \wedge \mathrm{SNR}_{\mathrm{s}} \ge
\tau_{\mathrm{s}}\}$ has probability `detectionProb a b H Pt γ lamC σBar α κf N0 τs r`. -/
theorem detectionProb_eq_measureReal_product {a b H Pt γ lamC σBar α κf N0 τs r : ℝ}
    (ha : 0 ≤ a) (hH : 0 < H) (hPt : 0 < Pt) (hγ : 0 < γ) (hγ2π : γ ≤ 2 * Real.pi)
    (hlamC : lamC ≠ 0) (hσ : 0 < σBar)
    (hN0 : 0 < N0) (hτs : 0 ≤ τs) :
    (detectionProductMeasure a b r H σBar ha).real
      {ω : ℝ × ℝ × ℝ | |ω.1| ≤ γ / 2 ∧ ω.2.1 = 1 ∧
        τs ≤ sensingSNR Pt γ 0 lamC α κf N0 (slantDist r H) ω.1 ω.2.2} =
      detectionProb a b H Pt γ lamC σBar α κf N0 τs r := by
  have hd : 0 < slantDist r H := slantDist_pos_of_pos_right r hH
  have : IsProbabilityMeasure (swerlingRCSMeasure σBar) :=
    isProbabilityMeasure_swerlingRCSMeasure hσ
  let P := detectionProductMeasure a b r H σBar ha
  have hind := iIndepFun_detectionProductMeasure a b r H ha hσ
  let f : Fin 3 → (ℝ × ℝ × ℝ) → ℝ :=
    ![fun ω ↦ ω.1, fun ω ↦ ω.2.1, fun ω ↦ ω.2.2]
  let S : Fin 3 → Set ℝ :=
    ![{ϕ : ℝ | |ϕ| ≤ γ / 2}, {(1 : ℝ)},
      Ici (rcsThreshold Pt γ lamC α κf N0 τs (slantDist r H))]
  have hS0 : MeasurableSet (S 0) :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hS1 : MeasurableSet (S 1) := measurableSet_singleton 1
  have hS2 : MeasurableSet (S 2) := measurableSet_Ici
  have hSm : ∀ i : Fin 3, MeasurableSet[MeasurableSpace.comap (f i) inferInstance]
      ((f i) ⁻¹' (S i)) := fun i ↦ by
    fin_cases i
    · exact ⟨S 0, hS0, rfl⟩
    · exact ⟨S 1, hS1, rfl⟩
    · exact ⟨S 2, hS2, rfl⟩
  have hevent :
      {ω : ℝ × ℝ × ℝ | |ω.1| ≤ γ / 2 ∧ ω.2.1 = 1 ∧
        τs ≤ sensingSNR Pt γ 0 lamC α κf N0 (slantDist r H) ω.1 ω.2.2} =
      ⋂ i : Fin 3, (f i) ⁻¹' (S i) := by
    ext ⟨ϕ, l, σ⟩
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, f, S]
    constructor
    · rintro ⟨hϕ, hl, hσ⟩ i
      fin_cases i
      · exact hϕ
      · exact hl
      · have halign : |ϕ - 0| ≤ γ / 2 := by simpa [sub_zero] using hϕ
        exact (le_sensingSNR_iff_rcsThreshold_le hPt hγ hlamC hd hN0 halign).mp hσ
    · intro h
      refine ⟨h 0, h 1, ?_⟩
      have halign : |ϕ - 0| ≤ γ / 2 := by simpa [sub_zero] using (h 0)
      exact (le_sensingSNR_iff_rcsThreshold_le hPt hγ hlamC hd hN0 halign).mpr (h 2)
  have hmeas_eq := hind.meas_iInter hSm
  have hreal : P.real (⋂ i : Fin 3, (f i) ⁻¹' (S i)) =
      ∏ i : Fin 3, P.real ((f i) ⁻¹' (S i)) := by
    rw [measureReal_def, hmeas_eq, ENNReal.toReal_prod]
    rfl
  have hP0 : P.real ((f 0) ⁻¹' (S 0)) = γ / (2 * Real.pi) := by
    have hf0 : f 0 = Prod.fst := rfl
    rw [hf0, measureReal_def, ← Measure.map_apply measurable_fst hS0]
    have hmap : P.map Prod.fst = uniformOffsetMeasure := by
      change P.fst = uniformOffsetMeasure
      dsimp only [P]
      rw [detectionProductMeasure_def, Measure.fst_prod]
    rw [hmap, ← measureReal_def]
    exact uniformOffsetProb_abs_le hγ.le hγ2π
  have hP1 : P.real ((f 1) ⁻¹' (S 1)) = losProb a b r H := by
    have hf1 : f 1 = Prod.fst ∘ Prod.snd := rfl
    rw [hf1, measureReal_def,
      ← Measure.map_apply (measurable_fst.comp measurable_snd) hS1]
    have hmap : P.map (Prod.fst ∘ Prod.snd) =
        bernoulliMeasure (1 : ℝ) 0 (losUnitInterval a b r H ha) := by
      rw [← Measure.map_map measurable_fst measurable_snd]
      change (P.snd).fst = _
      dsimp only [P]
      rw [detectionProductMeasure_def, Measure.snd_prod, Measure.fst_prod]
    rw [hmap, ← measureReal_def]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem _ hS1 rfl zero_ne_one
  have hP2 : P.real ((f 2) ⁻¹' (S 2)) =
      snrCondDetectionProb H Pt γ lamC σBar α κf N0 τs r := by
    have hf2 : f 2 = Prod.snd ∘ Prod.snd := rfl
    rw [hf2, measureReal_def,
      ← Measure.map_apply (measurable_snd.comp measurable_snd) hS2]
    have hmap : P.map (Prod.snd ∘ Prod.snd) = swerlingRCSMeasure σBar := by
      rw [← Measure.map_map measurable_snd measurable_snd]
      change (P.snd).snd = _
      dsimp only [P]
      rw [detectionProductMeasure_def, Measure.snd_prod, Measure.snd_prod]
    rw [hmap, ← measureReal_def]
    exact measureReal_rcsThreshold_le_swerlingRCSMeasure hPt hγ hlamC hσ hd hN0.le hτs
  rw [hevent, hreal, Fin.prod_univ_three, hP0, hP1, hP2, detectionProb_def,
    condDetectionProb_def, mul_assoc]

/-- Factorization of `detectionProb` as the product of the uniform angular alignment probability
$\frac{\gamma}{2\pi}$, the LoS probability $p_{\mathsf{L}}(r, H)$, and the Swerling I RCS survival
probability $\mathbb{P}(\sigma \ge \sigma_{\min}(d(r, H)))$. -/
theorem detectionProb_eq_product {a b H Pt γ lamC σBar α κf N0 τs r : ℝ}
    (hH : 0 < H) (hPt : 0 < Pt) (hγ : 0 < γ) (hγ2π : γ ≤ 2 * Real.pi)
    (hlamC : lamC ≠ 0) (hσ : 0 < σBar) (hN0 : 0 ≤ N0) (hτs : 0 ≤ τs) :
    detectionProb a b H Pt γ lamC σBar α κf N0 τs r =
      uniformOffsetMeasure.real {ϕ : ℝ | |ϕ| ≤ γ / 2} *
        losProb a b r H *
        (swerlingRCSMeasure σBar).real
          (Ici (rcsThreshold Pt γ lamC α κf N0 τs (slantDist r H))) := by
  have hd : 0 < slantDist r H := slantDist_pos_of_pos_right r hH
  rw [uniformOffsetProb_abs_le hγ.le hγ2π,
    measureReal_rcsThreshold_le_swerlingRCSMeasure hPt hγ hlamC hσ hd hN0 hτs,
    detectionProb_def, condDetectionProb_def, mul_assoc]

/-- Expanded exponential formula for `detectionProb`. -/
theorem detectionProb_eq_exp (a b H Pt γ lamC σBar α κf N0 τs r : ℝ) :
    detectionProb a b H Pt γ lamC σBar α κf N0 τs r =
      (γ / (2 * Real.pi)) * losProb a b r H *
        Real.exp (-(τs * (4 * Real.pi) ^ 3 * slantDist r H ^ (2 * α) * N0 *
          Real.exp (2 * κf * slantDist r H)) /
          (Pt * mainLobeGain γ ^ 2 * lamC ^ 2 * σBar)) := by
  rw [detectionProb_def, condDetectionProb_def, snrCondDetectionProb_def, rcsThreshold_def]
  ring_nf

/-- For physical parameters, `snrCondDetectionProb` lies in $(0, 1]$. -/
theorem snrCondDetectionProb_le_one {H Pt γ lamC σBar α κf N0 τs r : ℝ}
    (hPt : 0 < Pt) (hγ : 0 < γ) (hlamC : lamC ≠ 0) (hσ : 0 < σBar)
    (hd : 0 < slantDist r H) (hN0 : 0 ≤ N0) (hτs : 0 ≤ τs) :
    snrCondDetectionProb H Pt γ lamC σBar α κf N0 τs r ≤ 1 := by
  rw [snrCondDetectionProb_def]
  apply Real.exp_le_one_iff.mpr
  have hGs : 0 < mainLobeGain γ := mainLobeGain_pos hγ
  have hlam2 : 0 < lamC ^ 2 := sq_pos_of_ne_zero hlamC
  have hd2α : 0 < slantDist r H ^ (2 * α) := Real.rpow_pos_of_pos hd _
  have hpi : 0 < Real.pi := Real.pi_pos
  have hthresh : 0 ≤ rcsThreshold Pt γ lamC α κf N0 τs (slantDist r H) := by
    rw [rcsThreshold_def]; positivity
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hthresh) hσ.le

/-- Power-independent LoS upper bound: regardless of the transmit power $P_{\mathrm{t}}$, the
conditional detection probability is bounded above by $p_{\mathsf{L}}(r, H)$, and the
unconditional detection probability is bounded above by $\frac{\gamma}{2\pi} p_{\mathsf{L}}(r, H)$.
-/
theorem detectionProb_le_los_ceiling {a b H Pt γ lamC σBar α κf N0 τs r : ℝ}
    (ha : 0 ≤ a) (hH : 0 < H) (hPt : 0 < Pt) (hγ : 0 < γ) (hlamC : lamC ≠ 0) (hσ : 0 < σBar)
    (hN0 : 0 ≤ N0) (hτs : 0 ≤ τs) :
    condDetectionProb a b H Pt γ lamC σBar α κf N0 τs r ≤ losProb a b r H ∧
      detectionProb a b H Pt γ lamC σBar α κf N0 τs r ≤
        (γ / (2 * Real.pi)) * losProb a b r H := by
  have hd : 0 < slantDist r H := slantDist_pos_of_pos_right r hH
  have hlos : 0 ≤ losProb a b r H := (losProb_pos ha b r H).le
  have hsnr : snrCondDetectionProb H Pt γ lamC σBar α κf N0 τs r ≤ 1 :=
    snrCondDetectionProb_le_one hPt hγ hlamC hσ hd hN0 hτs
  have hcond : condDetectionProb a b H Pt γ lamC σBar α κf N0 τs r ≤ losProb a b r H := by
    rw [condDetectionProb_def]
    exact mul_le_of_le_one_right hlos hsnr
  refine ⟨hcond, ?_⟩
  rw [detectionProb_def]
  exact mul_le_mul_of_nonneg_left hcond (by positivity)

/-! ### Theorem 2 & Appendix B: Lambert-$W$ sensing radius and operating regimes -/

/-- Effective SNR capacity constant
$$C = \frac{-\ln(\delta)\, P_{\mathrm{t}} G_{\mathrm{s}}^2(\gamma) \lambda_c^2 \bar{\sigma}}
  {\tau_{\mathrm{s}} (4\pi)^3 N_0}$$
appearing in the power-limited sensing constraint $d^{2\alpha} \exp(2\kappa_f d) \le C$. -/
def snrCapacityConst (Pt γ lamC σBar N0 τs δ : ℝ) : ℝ :=
  (-Real.log δ * Pt * mainLobeGain γ ^ 2 * lamC ^ 2 * σBar) /
    (τs * (4 * Real.pi) ^ 3 * N0)

/-- Defining equation for `snrCapacityConst`. -/
theorem snrCapacityConst_def (Pt γ lamC σBar N0 τs δ : ℝ) :
    snrCapacityConst Pt γ lamC σBar N0 τs δ =
      (-Real.log δ * Pt * mainLobeGain γ ^ 2 * lamC ^ 2 * σBar) /
        (τs * (4 * Real.pi) ^ 3 * N0) := (rfl)

/-- For $\delta \in (0, 1)$ and positive physical parameters, `snrCapacityConst` is strictly
positive. -/
theorem snrCapacityConst_pos {Pt γ lamC σBar N0 τs δ : ℝ}
    (hPt : 0 < Pt) (hγ : 0 < γ) (hlamC : lamC ≠ 0) (hσ : 0 < σBar)
    (hN0 : 0 < N0) (hτs : 0 < τs) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < snrCapacityConst Pt γ lamC σBar N0 τs δ := by
  have hlog : 0 < -Real.log δ := neg_pos.mpr (Real.log_neg hδ0 hδ1)
  have hGs : 0 < mainLobeGain γ := mainLobeGain_pos hγ
  have hlam2 : 0 < lamC ^ 2 := sq_pos_of_ne_zero hlamC
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [snrCapacityConst_def]
  positivity

/-- Critical 3D power-limited sensing distance $d_{\mathrm{s}}$ via principal-branch Lambert $W$:
$$d_{\mathrm{s}} = \frac{\alpha}{\kappa_f}\, \mathrm{W}_0\!\left(\frac{\kappa_f}{\alpha}
  \left(\frac{-\ln(\delta)\, P_{\mathrm{t}} G_{\mathrm{s}}^2(\gamma) \lambda_c^2 \bar{\sigma}}
  {\tau_{\mathrm{s}} (4\pi)^3 N_0}\right)^{\frac{1}{2\alpha}}\right).$$ -/
def criticalSlantDist (Pt γ lamC σBar α κf N0 τs δ : ℝ) : ℝ :=
  (α / κf) * Real.lambertW ((κf / α) * (snrCapacityConst Pt γ lamC σBar N0 τs δ) ^ (1 / (2 * α)))

/-- Defining equation for `criticalSlantDist`. -/
theorem criticalSlantDist_def (Pt γ lamC σBar α κf N0 τs δ : ℝ) :
    criticalSlantDist Pt γ lamC σBar α κf N0 τs δ =
      (α / κf) *
        Real.lambertW ((κf / α) * (snrCapacityConst Pt γ lamC σBar N0 τs δ) ^ (1 / (2 * α))) :=
  (rfl)

/-- Normalized ($\bar{\sigma} = 1$) specialization of the critical 3D sensing distance
`criticalSlantDist`. -/
def criticalSlantDistNorm (Pt γ lamC α κf N0 τs δ : ℝ) : ℝ :=
  criticalSlantDist Pt γ lamC 1 α κf N0 τs δ

/-- Defining equation for `criticalSlantDistNorm`. -/
theorem criticalSlantDistNorm_def (Pt γ lamC α κf N0 τs δ : ℝ) :
    criticalSlantDistNorm Pt γ lamC α κf N0 τs δ =
      (α / κf) * Real.lambertW ((κf / α) *
        ((-Real.log δ * Pt * mainLobeGain γ ^ 2 * lamC ^ 2) /
          (τs * (4 * Real.pi) ^ 3 * N0)) ^ (1 / (2 * α))) := by
  simp [criticalSlantDistNorm, criticalSlantDist_def, snrCapacityConst_def]

/-- For positive physical parameters and $\delta \in (0, 1)$, the critical 3D sensing distance
$d_{\mathrm{s}}$ is strictly positive. -/
theorem criticalSlantDist_pos {Pt γ lamC σBar α κf N0 τs δ : ℝ}
    (hPt : 0 < Pt) (hγ : 0 < γ) (hlamC : lamC ≠ 0) (hσ : 0 < σBar)
    (hα : 0 < α) (hκf : 0 < κf) (hN0 : 0 < N0) (hτs : 0 < τs)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < criticalSlantDist Pt γ lamC σBar α κf N0 τs δ := by
  have hC : 0 < snrCapacityConst Pt γ lamC σBar N0 τs δ :=
    snrCapacityConst_pos hPt hγ hlamC hσ hN0 hτs hδ0 hδ1
  have harg : 0 < (κf / α) * (snrCapacityConst Pt γ lamC σBar N0 τs δ) ^ (1 / (2 * α)) :=
    mul_pos (div_pos hκf hα) (Real.rpow_pos_of_pos hC _)
  rw [criticalSlantDist_def]
  exact mul_pos (div_pos hα hκf) (Real.lambertW_pos harg)

/-- Exact Lambert-$W$ root identity: the critical slant distance $d_{\mathrm{s}}$ satisfies
$d_{\mathrm{s}}^{2\alpha} \exp(2\kappa_f d_{\mathrm{s}}) = C$. -/
theorem criticalSlantDist_rpow_mul_exp {Pt γ lamC σBar α κf N0 τs δ : ℝ}
    (hPt : 0 < Pt) (hγ : 0 < γ) (hlamC : lamC ≠ 0) (hσ : 0 < σBar)
    (hα : 0 < α) (hκf : 0 < κf) (hN0 : 0 < N0) (hτs : 0 < τs)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    criticalSlantDist Pt γ lamC σBar α κf N0 τs δ ^ (2 * α) *
      Real.exp (2 * κf * criticalSlantDist Pt γ lamC σBar α κf N0 τs δ) =
      snrCapacityConst Pt γ lamC σBar N0 τs δ := by
  set C := snrCapacityConst Pt γ lamC σBar N0 τs δ
  have hC : 0 < C := snrCapacityConst_pos hPt hγ hlamC hσ hN0 hτs hδ0 hδ1
  set u := (κf / α) * C ^ (1 / (2 * α))
  have hu : 0 < u := mul_pos (div_pos hκf hα) (Real.rpow_pos_of_pos hC _)
  have hu_ge : -Real.exp (-1) ≤ u := by linarith [Real.exp_pos (-1)]
  set w := Real.lambertW u
  have hw_pos : 0 < w := Real.lambertW_pos hu
  have hwew : w * Real.exp w = u := Real.lambertW_mul_exp hu_ge
  have hds_pos : 0 < (α / κf) * w := mul_pos (div_pos hα hκf) hw_pos
  have h1 : (α / κf) * w * Real.exp (κf / α * ((α / κf) * w)) = C ^ (1 / (2 * α)) := by
    have hcancel : κf / α * ((α / κf) * w) = w := by
      field_simp [hα.ne', hκf.ne']
    rw [hcancel, mul_assoc, hwew]
    dsimp [u]
    field_simp [hα.ne', hκf.ne']
  have h2 := congrArg (fun z : ℝ ↦ z ^ (2 * α)) h1
  rw [← Real.rpow_mul hC.le, one_div_mul_cancel (by positivity), Real.rpow_one] at h2
  rw [Real.mul_rpow hds_pos.le (Real.exp_pos _).le, ← Real.exp_mul] at h2
  have hexp_eq : κf / α * ((α / κf) * w) * (2 * α) = 2 * κf * ((α / κf) * w) := by
    field_simp [hα.ne', hκf.ne']
  rw [hexp_eq] at h2
  exact h2

/-- For $d > 0$ and $\delta \in (0, 1)$, the SNR detection reliability constraint
$\exp(-\sigma_{\min}(d) / \bar{\sigma}) \ge \delta$ holds if and only if $d \le d_{\mathrm{s}}$. -/
theorem exp_neg_rcsThreshold_ge_iff_le_criticalSlantDist
    {Pt γ lamC σBar α κf N0 τs δ d : ℝ}
    (hPt : 0 < Pt) (hγ : 0 < γ) (hlamC : lamC ≠ 0) (hσ : 0 < σBar)
    (hα : 0 < α) (hκf : 0 < κf) (hN0 : 0 < N0) (hτs : 0 < τs)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hd : 0 < d) :
    δ ≤ Real.exp (-rcsThreshold Pt γ lamC α κf N0 τs d / σBar) ↔
      d ≤ criticalSlantDist Pt γ lamC σBar α κf N0 τs δ := by
  set C := snrCapacityConst Pt γ lamC σBar N0 τs δ
  have hC : 0 < C := snrCapacityConst_pos hPt hγ hlamC hσ hN0 hτs hδ0 hδ1
  set ds := criticalSlantDist Pt γ lamC σBar α κf N0 τs δ
  have hds_pos : 0 < ds := criticalSlantDist_pos hPt hγ hlamC hσ hα hκf hN0 hτs hδ0 hδ1
  have hds_eq : ds ^ (2 * α) * Real.exp (2 * κf * ds) = C :=
    criticalSlantDist_rpow_mul_exp hPt hγ hlamC hσ hα hκf hN0 hτs hδ0 hδ1
  have hGs : 0 < mainLobeGain γ := mainLobeGain_pos hγ
  have hnum_pos : 0 < Pt * mainLobeGain γ ^ 2 * lamC ^ 2 * σBar :=
    mul_pos (mul_pos (mul_pos hPt (sq_pos_of_pos hGs)) (sq_pos_of_ne_zero hlamC)) hσ
  have hden_pos : 0 < τs * (4 * Real.pi) ^ 3 * N0 := by
    have := Real.pi_pos; positivity
  have hstep1 :
      δ ≤ Real.exp (-rcsThreshold Pt γ lamC α κf N0 τs d / σBar) ↔
        d ^ (2 * α) * Real.exp (2 * κf * d) ≤ C := by
    rw [← Real.log_le_iff_le_exp hδ0, neg_div, le_neg, rcsThreshold_def, div_div,
      div_le_iff₀ hnum_pos]
    dsimp [C, snrCapacityConst]
    rw [le_div_iff₀ hden_pos]
    constructor <;> intro h <;> linarith
  rw [hstep1, ← hds_eq]
  have hmono : StrictMonoOn (fun x : ℝ ↦ x ^ (2 * α) * Real.exp (2 * κf * x)) (Ioi 0) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    have hrpow : x₁ ^ (2 * α) < x₂ ^ (2 * α) :=
      Real.rpow_lt_rpow hx₁.out.le hlt (by positivity)
    have hexp : Real.exp (2 * κf * x₁) < Real.exp (2 * κf * x₂) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    exact mul_lt_mul'' hrpow hexp (Real.rpow_nonneg hx₁.out.le _) (Real.exp_nonneg _)
  exact hmono.le_iff_le hd hds_pos

/-- At horizontal distance $r \ge 0$, `snrCondDetectionProb ≥ δ` if and only if
$d(r, H) \le d_{\mathrm{s}}$. -/
theorem le_snrCondDetectionProb_iff_slantDist_le
    {H Pt γ lamC σBar α κf N0 τs δ r : ℝ}
    (hH : 0 < H) (hPt : 0 < Pt) (hγ : 0 < γ) (hlamC : lamC ≠ 0) (hσ : 0 < σBar)
    (hα : 0 < α) (hκf : 0 < κf) (hN0 : 0 < N0) (hτs : 0 < τs)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ≤ snrCondDetectionProb H Pt γ lamC σBar α κf N0 τs r ↔
      slantDist r H ≤ criticalSlantDist Pt γ lamC σBar α κf N0 τs δ := by
  rw [snrCondDetectionProb_def]
  exact exp_neg_rcsThreshold_ge_iff_le_criticalSlantDist hPt hγ hlamC hσ hα hκf hN0 hτs hδ0 hδ1
    (slantDist_pos_of_pos_right r hH)

/-- For $r \ge 0$ and $0 < H \le d_{\mathrm{s}}$, `snrCondDetectionProb ≥ δ` if and only if
$r \le r_{\mathrm{s}}^{\mathrm{snr}} = \sqrt{d_{\mathrm{s}}^2 - H^2}$. -/
theorem le_snrCondDetectionProb_iff_le_snrSensingRadius
    {H Pt γ lamC σBar α κf N0 τs δ r : ℝ}
    (hH : 0 < H) (hPt : 0 < Pt) (hγ : 0 < γ) (hlamC : lamC ≠ 0) (hσ : 0 < σBar)
    (hα : 0 < α) (hκf : 0 < κf) (hN0 : 0 < N0) (hτs : 0 < τs)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr : 0 ≤ r)
    (hHds : H ≤ criticalSlantDist Pt γ lamC σBar α κf N0 τs δ) :
    δ ≤ snrCondDetectionProb H Pt γ lamC σBar α κf N0 τs r ↔
      r ≤ snrSensingRadius (criticalSlantDist Pt γ lamC σBar α κf N0 τs δ) H := by
  set ds := criticalSlantDist Pt γ lamC σBar α κf N0 τs δ
  have hds_pos : 0 < ds := lt_of_lt_of_le hH hHds
  rw [le_snrCondDetectionProb_iff_slantDist_le hH hPt hγ hlamC hσ hα hκf hN0 hτs hδ0 hδ1,
    slantDist_def, snrSensingRadius_def, Real.sqrt_le_left hds_pos.le,
    Real.le_sqrt hr (sub_nonneg.mpr (sq_le_sq.mpr (by rwa [abs_of_pos hH, abs_of_pos hds_pos])))]
  constructor <;> intro h <;> linarith

/-- For $0 < H \le d_{\mathrm{s}}$, the supremum of horizontal distances $r \ge 0$ satisfying
$\mathrm{P_d^{snr}}(r) \ge \delta$ is $r_{\mathrm{s}}^{\mathrm{snr}} = \sqrt{d_{\mathrm{s}}^2
- H^2}$. -/
theorem reliableSensingDistSup_snrCondDetectionProb
    {H Pt γ lamC σBar α κf N0 τs δ : ℝ}
    (hH : 0 < H) (hPt : 0 < Pt) (hγ : 0 < γ) (hlamC : lamC ≠ 0) (hσ : 0 < σBar)
    (hα : 0 < α) (hκf : 0 < κf) (hN0 : 0 < N0) (hτs : 0 < τs)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hHds : H ≤ criticalSlantDist Pt γ lamC σBar α κf N0 τs δ) :
    reliableSensingDistSup (snrCondDetectionProb H Pt γ lamC σBar α κf N0 τs) δ =
      snrSensingRadius (criticalSlantDist Pt γ lamC σBar α κf N0 τs δ) H := by
  set rs := snrSensingRadius (criticalSlantDist Pt γ lamC σBar α κf N0 τs δ) H
  have hrs_nonneg : 0 ≤ rs := by
    dsimp only [rs]
    rw [snrSensingRadius_def]
    exact Real.sqrt_nonneg _
  have hset : {r : ℝ | 0 ≤ r ∧ δ ≤ snrCondDetectionProb H Pt γ lamC σBar α κf N0 τs r} =
      Icc 0 rs := by
    ext r
    simp only [mem_ofPred_eq, mem_Icc]
    refine and_congr_right fun hr ↦ ?_
    exact le_snrCondDetectionProb_iff_le_snrSensingRadius hH hPt hγ hlamC hσ hα hκf hN0 hτs hδ0 hδ1
      hr hHds
  rw [reliableSensingDistSup_def, hset, csSup_Icc hrs_nonneg]

/-- Upper bound for the smooth sigmoid conditional detection radius: since $p_{\mathsf{L}} \le 1$,
`reliableSensingDistSup (condDetectionProb ...) δ` never exceeds `snrSensingRadius`. -/
theorem reliableSensingDistSup_condDetectionProb_le_snrSensingRadius
    {a b H Pt γ lamC σBar α κf N0 τs δ : ℝ}
    (ha : 0 ≤ a) (hH : 0 < H) (hPt : 0 < Pt) (hγ : 0 < γ) (hlamC : lamC ≠ 0)
    (hσ : 0 < σBar) (hα : 0 < α) (hκf : 0 < κf) (hN0 : 0 < N0) (hτs : 0 < τs)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hHds : H ≤ criticalSlantDist Pt γ lamC σBar α κf N0 τs δ) :
    reliableSensingDistSup (condDetectionProb a b H Pt γ lamC σBar α κf N0 τs) δ ≤
      snrSensingRadius (criticalSlantDist Pt γ lamC σBar α κf N0 τs δ) H := by
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ δ ≤ condDetectionProb a b H Pt γ lamC σBar α κf N0 τs r}
  set rsSnr := snrSensingRadius (criticalSlantDist Pt γ lamC σBar α κf N0 τs δ) H
  rw [reliableSensingDistSup_def]
  change sSup S ≤ rsSnr
  rcases S.eq_empty_or_nonempty with h_empty | h_ne
  · rw [h_empty, Real.sSup_empty]
    dsimp only [rsSnr]
    rw [snrSensingRadius_def]
    exact Real.sqrt_nonneg _
  · refine csSup_le h_ne fun r hr ↦ ?_
    have hlos1 : losProb a b r H ≤ 1 := losProb_le_one ha b r H
    have hcond_le : condDetectionProb a b H Pt γ lamC σBar α κf N0 τs r ≤
        snrCondDetectionProb H Pt γ lamC σBar α κf N0 τs r := by
      rw [condDetectionProb_def]
      exact mul_le_of_le_one_left (snrCondDetectionProb_nonneg _ _ _ _ _ _ _ _ _ _) hlos1
    exact (le_snrCondDetectionProb_iff_le_snrSensingRadius hH hPt hγ hlamC hσ hα hκf hN0 hτs
      hδ0 hδ1 hr.1 hHds).mp (hr.2.trans hcond_le)

/-- Under the step-function blockage model $p_{\mathsf{L}}^{\mathrm{step}}(r, H) =
\mathbbm{1}(r \le r_{\mathrm{L}})$, the maximum reliable horizontal sensing radius is
$$r_{\mathrm{s}} = \sup\{r \ge 0 : \mathrm{P_d^{step}}(r) \ge \delta\} =
  \min(r_{\mathrm{s}}^{\mathrm{snr}}, r_{\mathrm{L}}).$$ -/
theorem reliableSensingDistSup_stepCondDetectionProb
    {a H Pt γ lamC σBar α κf N0 τs δ : ℝ}
    (hH : 0 < H) (hPt : 0 < Pt) (hγ : 0 < γ) (hlamC : lamC ≠ 0) (hσ : 0 < σBar)
    (hα : 0 < α) (hκf : 0 < κf) (hN0 : 0 < N0) (hτs : 0 < τs)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hrL : 0 ≤ blockageRadius a H)
    (hHds : H ≤ criticalSlantDist Pt γ lamC σBar α κf N0 τs δ) :
    reliableSensingDistSup (stepCondDetectionProb a H Pt γ lamC σBar α κf N0 τs) δ =
      maxReliableSensingRadius
        (snrSensingRadius (criticalSlantDist Pt γ lamC σBar α κf N0 τs δ) H)
        (blockageRadius a H) := by
  set rsSnr := snrSensingRadius (criticalSlantDist Pt γ lamC σBar α κf N0 τs δ) H
  set rL := blockageRadius a H
  have hrsSnr_nonneg : 0 ≤ rsSnr := by
    dsimp only [rsSnr]
    rw [snrSensingRadius_def]
    exact Real.sqrt_nonneg _
  have hrs_nonneg : 0 ≤ min rsSnr rL := le_min hrsSnr_nonneg hrL
  have hset : {r : ℝ | 0 ≤ r ∧ δ ≤ stepCondDetectionProb a H Pt γ lamC σBar α κf N0 τs r} =
      Icc 0 (min rsSnr rL) := by
    ext r
    simp only [mem_ofPred_eq, mem_Icc, le_min_iff, stepCondDetectionProb_def]
    refine and_congr_right fun hr ↦ ?_
    by_cases hle : r ≤ blockageRadius a H
    · simp only [hle, ↓reduceIte]
      rw [le_snrCondDetectionProb_iff_le_snrSensingRadius hH hPt hγ hlamC hσ hα hκf hN0 hτs
        hδ0 hδ1 hr hHds]
      exact ⟨fun h ↦ ⟨h, hle⟩, And.left⟩
    · simp only [hle, ↓reduceIte]
      exact ⟨fun h ↦ False.elim (not_le.mpr hδ0 h), fun h ↦ False.elim (hle h.2)⟩
  rw [reliableSensingDistSup_def, maxReliableSensingRadius_def, hset, csSup_Icc hrs_nonneg]

/-- Strict separation between the smooth finite-$b$ sigmoid conditional detection supremum
$\sup\{r \ge 0 : \mathrm{P_d^{cond}}(r) \ge \delta\}$ and the step-limit closed form
$\min(r_{\mathrm{s}}^{\mathrm{snr}}, r_{\mathrm{L}})$ whenever $a \in (0, 90)$, $b \ge 0$,
$1/(1+a) < \delta$, and the system operates in the blockage-dominant regime
$r_{\mathrm{L}} \le r_{\mathrm{s}}^{\mathrm{snr}}$. At $r = r_{\mathrm{L}}$,
$p_{\mathsf{L}}(r_{\mathrm{L}}, H) = 1/(1+a) < \delta$, so continuity and monotonicity place the
smooth supremum strictly below $r_{\mathrm{L}} = \min(r_{\mathrm{s}}^{\mathrm{snr}},
r_{\mathrm{L}})$. -/
theorem reliableSensingDistSup_condDetectionProb_lt_maxReliableSensingRadius
    {a b H Pt γ lamC σBar α κf N0 τs δ : ℝ}
    (ha0 : 0 < a) (ha90 : a < 90) (hb : 0 ≤ b) (hH : 0 < H)
    (hPt : 0 < Pt) (hγ : 0 < γ) (hlamC : lamC ≠ 0) (hσ : 0 < σBar)
    (hα : 0 < α) (hκf : 0 < κf) (hN0 : 0 < N0) (hτs : 0 < τs)
    (hδ_low : 1 / (1 + a) < δ)
    (hdom : blockageRadius a H ≤
      snrSensingRadius (criticalSlantDist Pt γ lamC σBar α κf N0 τs δ) H) :
    reliableSensingDistSup (condDetectionProb a b H Pt γ lamC σBar α κf N0 τs) δ <
        maxReliableSensingRadius
          (snrSensingRadius (criticalSlantDist Pt γ lamC σBar α κf N0 τs δ) H)
          (blockageRadius a H) ∧
      min (reliableSensingDistSup (condDetectionProb a b H Pt γ lamC σBar α κf N0 τs) δ)
          (blockageRadius a H) ≠
        maxReliableSensingRadius
          (snrSensingRadius (criticalSlantDist Pt γ lamC σBar α κf N0 τs δ) H)
          (blockageRadius a H) := by
  let Pcond := condDetectionProb a b H Pt γ lamC σBar α κf N0 τs
  set rL := blockageRadius a H
  set rsSnr := snrSensingRadius (criticalSlantDist Pt γ lamC σBar α κf N0 τs δ) H
  have hpi : 0 < Real.pi := Real.pi_pos
  have hang0 : 0 < Real.pi * a / 180 := by positivity
  have hang_lt : Real.pi * a / 180 < Real.pi / 2 := by
    calc Real.pi * a / 180 < Real.pi * 90 / 180 := by gcongr
      _ = Real.pi / 2 := by ring
  have htan_pos : 0 < Real.tan (Real.pi * a / 180) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hang0 hang_lt
  have hrL_pos : 0 < rL := by dsimp only [rL]; rw [blockageRadius_def]; exact div_pos hH htan_pos
  have hPrL_lt : Pcond rL < δ := by
    dsimp [Pcond]
    rw [condDetectionProb_def, losProb_blockageRadius ha0 ha90 b hH]
    have hsnr_le : snrCondDetectionProb H Pt γ lamC σBar α κf N0 τs rL ≤ 1 :=
      snrCondDetectionProb_le_one hPt hγ hlamC hσ (slantDist_pos_of_pos_right rL hH)
        hN0.le hτs.le
    exact (mul_le_of_le_one_right (by positivity) hsnr_le).trans_lt hδ_low
  have hcont : Continuous Pcond :=
    continuous_condDetectionProb ha0.le b hH Pt γ lamC σBar α κf N0 τs
  have hanti : AntitoneOn Pcond (Ici 0) :=
    antitoneOn_condDetectionProb_Ici ha0.le hb hH hPt hγ hlamC hσ hα.le hκf.le hN0.le hτs.le
  have hev : ∀ᶠ r in 𝓝 rL, Pcond r < δ :=
    (hcont.continuousAt.tendsto).eventually (Iio_mem_nhds hPrL_lt)
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.eventually_nhds_iff.mp hev
  let r₀ : ℝ := max (rL / 2) (rL - ε / 2)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (half_pos hrL_pos) (le_max_left _ _)
  have hr₀_lt : r₀ < rL := max_lt (half_lt_self hrL_pos) (sub_lt_self rL (half_pos hε_pos))
  have hr₀_mem : Pcond r₀ < δ := by
    apply hε_ball
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr₀_lt), neg_sub]
    have h1 : rL - ε / 2 ≤ r₀ := le_max_right _ _
    linarith
  have hsup_le : reliableSensingDistSup Pcond δ ≤ r₀ := by
    let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ δ ≤ Pcond r}
    rw [reliableSensingDistSup_def]
    change sSup S ≤ r₀
    rcases S.eq_empty_or_nonempty with h_empty | h_ne
    · rw [h_empty, Real.sSup_empty]
      exact hr₀_pos.le
    · refine csSup_le h_ne fun r hr ↦ ?_
      by_contra hgt
      push Not at hgt
      have hge := hanti (mem_Ici.mpr hr₀_pos.le) (mem_Ici.mpr hr.1) hgt.le
      linarith [hr.2]
  have hmax_eq : maxReliableSensingRadius rsSnr rL = rL := by
    rw [maxReliableSensingRadius_def, min_eq_right hdom]
  have hlt : reliableSensingDistSup Pcond δ < maxReliableSensingRadius rsSnr rL := by
    rw [hmax_eq]
    exact hsup_le.trans_lt hr₀_lt
  refine ⟨hlt, ?_⟩
  rw [hmax_eq]
  exact ((min_le_left _ _).trans_lt (hlt.trans_eq hmax_eq)).ne

/-- Blockage-dominant vs. SNR-dominant regime dichotomy: in the blockage-dominant regime
($r_{\mathrm{L}} \le r_{\mathrm{s}}^{\mathrm{snr}}$), $r_{\mathrm{s}} = r_{\mathrm{L}}$; in the
SNR-dominant regime ($r_{\mathrm{s}}^{\mathrm{snr}} \le r_{\mathrm{L}}$),
$r_{\mathrm{s}} = r_{\mathrm{s}}^{\mathrm{snr}}$. -/
theorem maxReliableSensingRadius_regime_dichotomy (rsSnr rL : ℝ) :
    (rL ≤ rsSnr → maxReliableSensingRadius rsSnr rL = rL) ∧
      (rsSnr ≤ rL → maxReliableSensingRadius rsSnr rL = rsSnr) := by
  rw [maxReliableSensingRadius_def]
  exact ⟨min_eq_right, min_eq_left⟩

end Papers.arxiv_2606_28940
