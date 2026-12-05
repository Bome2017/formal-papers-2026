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

public import Papers.arxiv_2606_28940.ActivationAnalysis
public import Papers.arxiv_2606_28940.SensingAnalysis

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Measure
import TauCeti.Probability.PointProcess.Poisson.Acceptance
import TauCeti.Probability.PointProcess.Poisson.Construction

/-!
# Aggregate LoS-Only Interference, Two-Stage Thinning, and Shot-Noise Laplace Transform

This module formalizes Section IV (eq. (45), Theorem 4, and Remark 5) and Appendix D of
`arXiv:2606.28940v1` under standard Lean axioms:

1. **Remark 5 two-stage independent thinning**: `effectiveInterfererDensity` and
   `isPoissonRandomMeasure_twoStage_interferingUAVs`, deriving the active UAV Poisson random
   measure of intensity $\lambda_u \mathrm{p_a}\,\mathrm{vol}$ and the beam-aligned interfering
   UAV Poisson random measure of intensity $\lambda_u \mathrm{p_a} \frac{\gamma}{2\pi}\,
   \mathrm{vol}$ from a homogeneous marked UAV Poisson random measure.
2. **Path-loss signal factor & Rayleigh–LoS MGF**: `interfererSignalFactor`,
   `integral_exp_neg_mul_expMeasure_one`, and `los_averaged_rayleigh_laplace`.
3. **Closed-form Laplace transform, improper-integral convergence, strict antitonicity &
   measurability**: `interferenceLaplaceIntegrand`, `interferenceLaplaceTransform`, improper
   integrability (`integrableOn_interfererSignalFactor_mul_id` and
   `integrableOn_interferenceLaplaceIntegrand`) under $\kappa_f > 0$ (arbitrary $\alpha \in
   \mathbb{R}$) or $\kappa_f \ge 0 \wedge \alpha > 2$, `strictAntiOn_interferenceLaplaceTransform`
   on $[0, \infty)$, and `measurable_interferenceLaplaceTransform_uncurry`.
4. **Stochastic shot-noise interference & Theorem 4**: planar circle null-measure invariance
   (`volume_euclidSphere2D_eq_zero`), `interfererResponse`, `ennrealAggregateInterference`,
   `aggregateInterference`, joint measurability `measurable_ennrealAggregateInterference_uncurry`
   on $\Omega \times \mathbb{R}$, exact $\mathbb{R}_{\ge 0}^\infty$ Laplace functional
   `lintegral_expNeg_ennrealAggregateInterference_eq`, real-valued Theorem 4
   `laplace_aggregateInterference_eq`, and canonical inhabitation
   `exists_aggregateInterference_realization`.

## Main declarations

- `Papers.arxiv_2606_28940.effectiveInterfererDensity`,
  `Papers.arxiv_2606_28940.isPoissonRandomMeasure_twoStage_interferingUAVs`
- `Papers.arxiv_2606_28940.interfererSignalFactor`,
  `Papers.arxiv_2606_28940.integral_exp_neg_mul_expMeasure_one`,
  `Papers.arxiv_2606_28940.los_averaged_rayleigh_laplace`
- `Papers.arxiv_2606_28940.interferenceLaplaceIntegrand`,
  `Papers.arxiv_2606_28940.two_pi_mul_effectiveInterfererDensity_mul_one_sub_laplace`,
  `Papers.arxiv_2606_28940.interferenceLaplaceTransform`,
  `Papers.arxiv_2606_28940.integrableOn_interfererSignalFactor_mul_id`,
  `Papers.arxiv_2606_28940.integrableOn_interferenceLaplaceIntegrand`,
  `Papers.arxiv_2606_28940.strictAntiOn_interferenceLaplaceTransform`,
  `Papers.arxiv_2606_28940.measurable_interferenceLaplaceTransform_uncurry`
- `Papers.arxiv_2606_28940.InterfererMark`, `Papers.arxiv_2606_28940.interfererMarkLaw`,
  `Papers.arxiv_2606_28940.volume_euclidSphere2D_eq_zero`,
  `Papers.arxiv_2606_28940.interfererResponse`,
  `Papers.arxiv_2606_28940.ennrealInterfererResponse`,
  `Papers.arxiv_2606_28940.ennrealAggregateInterference`,
  `Papers.arxiv_2606_28940.aggregateInterference`,
  `Papers.arxiv_2606_28940.measurable_ennrealAggregateInterference_uncurry`,
  `Papers.arxiv_2606_28940.lintegral_expNeg_ennrealAggregateInterference_eq`,
  `Papers.arxiv_2606_28940.laplace_aggregateInterference_eq`,
  `Papers.arxiv_2606_28940.exists_aggregateInterference_realization`

## Source correspondence

- `uav_isac_f.tex` (`arXiv:2606.28940v1`):
  Section IV, lines 1024–1050 (eq. (45), Theorem 4, Remark 5) and Appendix D (`\label{proofLT}`,
  lines 1898–1963).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_28940

/-! ### Effective interferer density and two-stage independent Poisson thinning -/

/-- Effective spatial density $\lambda_{\mathrm{eff}} = \lambda_u\, \mathrm{p_a}\,
\frac{\gamma}{2\pi}$ of active UAVs whose directional beam illuminates a target ground point. -/
def effectiveInterfererDensity (γ lamU pa : ℝ) : ℝ :=
  lamU * pa * (γ / (2 * Real.pi))

/-- Defining equation for `effectiveInterfererDensity`. -/
theorem effectiveInterfererDensity_def (γ lamU pa : ℝ) :
    effectiveInterfererDensity γ lamU pa = lamU * pa * (γ / (2 * Real.pi)) := (rfl)

/-- Multiplying `effectiveInterfererDensity` by $2\pi$ yields $\gamma \lambda_u \mathrm{p_a}$. -/
@[simp, grind =]
theorem two_pi_mul_effectiveInterfererDensity (γ lamU pa : ℝ) :
    2 * Real.pi * effectiveInterfererDensity γ lamU pa = γ * lamU * pa := by
  rw [effectiveInterfererDensity_def]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp [hpi]

/-- `effectiveInterfererDensity` is nonnegative for nonnegative
$\gamma, \lambda_u, \mathrm{p_a}$. -/
theorem effectiveInterfererDensity_nonneg {γ lamU pa : ℝ}
    (hγ : 0 ≤ γ) (hlamU : 0 ≤ lamU) (hpa : 0 ≤ pa) :
    0 ≤ effectiveInterfererDensity γ lamU pa := by
  rw [effectiveInterfererDensity_def]
  positivity

private lemma sigmaFinite_ofReal_smul_volume2D (c : ℝ) :
    SigmaFinite (ENNReal.ofReal c • (volume : Measure (ℝ × ℝ))) :=
  ⟨⟨⟨spanningSets volume, fun _ ↦ trivial, fun n ↦ by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top volume n),
    iUnion_spanningSets volume⟩⟩⟩

private lemma unitInterval_volume_preimage_Iic {p : ℝ} (hp1 : p ≤ 1) :
    (volume : Measure (Icc (0 : ℝ) 1)) (Subtype.val ⁻¹' Iic p) = ENNReal.ofReal p := by
  have hmap : (volume : Measure (Icc (0 : ℝ) 1)).map Subtype.val =
      (volume : Measure ℝ).restrict (Icc 0 1) := unitInterval.measurePreserving_coe.map_eq
  rw [← Measure.map_apply measurable_subtype_coe measurableSet_Iic, hmap,
    Measure.restrict_apply measurableSet_Iic]
  have hinter : Iic p ∩ Icc (0 : ℝ) 1 = Icc 0 p := by
    ext u; simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hp1⟩⟩
  rw [hinter, Real.volume_Icc, sub_zero]

private lemma uniformOffsetMeasure_abs_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ2π : γ ≤ 2 * Real.pi) :
    uniformOffsetMeasure {ϕ : ℝ | |ϕ| ≤ γ / 2} = ENNReal.ofReal (γ / (2 * Real.pi)) := by
  rw [← uniformOffsetProb_abs_le hγ0 hγ2π, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Two-stage independent Poisson thinning of a homogeneous marked UAV Poisson random measure on
$\mathbb{R}^2 \times ([0, 1] \times \mathbb{R})$ with ground intensity $\lambda_u\,\mathrm{vol}$
and independent uniform activation and azimuth-offset marks: Stage 1 ($\{u \le \mathrm{p_a}\}$)
produces an active UAV Poisson random measure of spatial intensity $(\lambda_u \mathrm{p_a})\,
\mathrm{vol}$ (preserving independent `uniformOffsetMeasure` marks), and Stage 2
($\{|\phi| \le \gamma/2\}$) produces the interfering UAV Poisson random measure of spatial
intensity `effectiveInterfererDensity γ lamU pa • volume`. -/
theorem isPoissonRandomMeasure_twoStage_interferingUAVs
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M₀ : Ω → Measure ((ℝ × ℝ) × (Icc (0 : ℝ) 1 × ℝ))} {lamU : ℝ≥0} {pa γ : ℝ}
    (hM₀ : TauCeti.Probability.IsPoissonRandomMeasure P M₀
      (((lamU : ℝ≥0∞) • (volume : Measure (ℝ × ℝ))).prod
        ((volume : Measure (Icc (0 : ℝ) 1)).prod uniformOffsetMeasure)))
    (hpa0 : 0 ≤ pa) (hpa1 : pa ≤ 1) (hγ0 : 0 ≤ γ) (hγ2π : γ ≤ 2 * Real.pi) :
    let A₁ : Set ((ℝ × ℝ) × (Icc (0 : ℝ) 1 × ℝ)) := {q | (q.2.1 : ℝ) ≤ pa}
    let A₂ : Set ((ℝ × ℝ) × (Icc (0 : ℝ) 1 × ℝ)) := {q | (q.2.1 : ℝ) ≤ pa ∧ |q.2.2| ≤ γ / 2}
    let ΦuAct : Ω → Measure (ℝ × ℝ) := fun ω ↦ ((M₀ ω).restrict A₁).map Prod.fst
    let ΦuActMarked : Ω → Measure ((ℝ × ℝ) × ℝ) :=
      fun ω ↦ ((M₀ ω).restrict A₁).map (fun q ↦ (q.1, q.2.2))
    let ΦuInt : Ω → Measure (ℝ × ℝ) := fun ω ↦ ((M₀ ω).restrict A₂).map Prod.fst
    TauCeti.Probability.IsPoissonRandomMeasure P ΦuAct
        (ENNReal.ofReal ((lamU : ℝ) * pa) • (volume : Measure (ℝ × ℝ))) ∧
      TauCeti.Probability.IsPoissonRandomMeasure P ΦuActMarked
        ((ENNReal.ofReal ((lamU : ℝ) * pa) • (volume : Measure (ℝ × ℝ))).prod
          uniformOffsetMeasure) ∧
      (∀ ω, (((ΦuActMarked ω).restrict {p : (ℝ × ℝ) × ℝ | |p.2| ≤ γ / 2}).map Prod.fst) =
        ΦuInt ω) ∧
      TauCeti.Probability.IsPoissonRandomMeasure P ΦuInt
        (ENNReal.ofReal (effectiveInterfererDensity γ (lamU : ℝ) pa) •
          (volume : Measure (ℝ × ℝ))) := by
  let Q : Measure (Icc (0 : ℝ) 1 × ℝ) :=
    (volume : Measure (Icc (0 : ℝ) 1)).prod uniformOffsetMeasure
  let A₁ : Set ((ℝ × ℝ) × (Icc (0 : ℝ) 1 × ℝ)) := {q | (q.2.1 : ℝ) ≤ pa}
  let A₂ : Set ((ℝ × ℝ) × (Icc (0 : ℝ) 1 × ℝ)) := {q | (q.2.1 : ℝ) ≤ pa ∧ |q.2.2| ≤ γ / 2}
  have hA₁ : MeasurableSet A₁ :=
    measurableSet_le (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))
      measurable_const
  have hA₂ : MeasurableSet A₂ :=
    hA₁.inter (measurableSet_le (continuous_abs.measurable.comp
      (measurable_snd.comp measurable_snd)) measurable_const)
  have hproj : Measurable (fun q : (ℝ × ℝ) × (Icc (0 : ℝ) 1 × ℝ) ↦ (q.1, q.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hlam : (lamU : ℝ≥0∞) = ENNReal.ofReal (lamU : ℝ) := ENNReal.ofReal_coe_nnreal.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsec (y : ℝ × ℝ) : Q (Prod.mk y ⁻¹' A₁) = ENNReal.ofReal pa := by
      have hpre : Prod.mk y ⁻¹' A₁ = (Subtype.val ⁻¹' Iic pa) ×ˢ univ := by ext ⟨u, ϕ⟩; simp [A₁]
      rw [hpre, Measure.prod_prod, unitInterval_volume_preimage_Iic hpa1, measure_univ, mul_one]
    have hdens : (((lamU : ℝ≥0∞) • (volume : Measure (ℝ × ℝ))).withDensity
        fun y ↦ Q (Prod.mk y ⁻¹' A₁)) =
        ENNReal.ofReal ((lamU : ℝ) * pa) • (volume : Measure (ℝ × ℝ)) := by
      simp_rw [hsec]
      rw [withDensity_const, smul_smul, hlam, ← ENNReal.ofReal_mul hpa0, mul_comm]
    have hacc := hM₀.acceptance hA₁
    rwa [hdens] at hacc
  · have : SigmaFinite (ENNReal.ofReal ((lamU : ℝ) * pa) • (volume : Measure (ℝ × ℝ))) :=
      sigmaFinite_ofReal_smul_volume2D _
    have hIntEq : ((((lamU : ℝ≥0∞) • (volume : Measure (ℝ × ℝ))).prod Q).restrict A₁).map
        (fun q ↦ (q.1, q.2.2)) =
        (ENNReal.ofReal ((lamU : ℝ) * pa) • (volume : Measure (ℝ × ℝ))).prod
          uniformOffsetMeasure := by
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      have hpre : (fun q : (ℝ × ℝ) × (Icc (0 : ℝ) 1 × ℝ) ↦ (q.1, q.2.2)) ⁻¹' (s ×ˢ t) ∩ A₁ =
          s ×ˢ ((Subtype.val ⁻¹' Iic pa) ×ˢ t) := by
        ext ⟨y, u, ϕ⟩; simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Iic, A₁]; tauto
      rw [Measure.map_apply hproj (hs.prod ht), Measure.restrict_apply (hproj (hs.prod ht)),
        hpre, Measure.prod_prod, Measure.prod_prod, unitInterval_volume_preimage_Iic hpa1,
        smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hlam,
        ENNReal.ofReal_mul (NNReal.coe_nonneg lamU)]
      ring
    have hm1 := (hM₀.restrict hA₁).map hproj
    rwa [hIntEq] at hm1
  · intro ω
    have hB : MeasurableSet {p : (ℝ × ℝ) × ℝ | |p.2| ≤ γ / 2} :=
      measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const
    ext s hs
    rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs),
      Measure.map_apply hproj ((measurable_fst hs).inter hB),
      Measure.restrict_apply (hproj ((measurable_fst hs).inter hB)),
      Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs)]
    congr 1
    ext ⟨y, u, ϕ⟩
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    tauto
  · have hsec (y : ℝ × ℝ) :
        Q (Prod.mk y ⁻¹' A₂) = ENNReal.ofReal (pa * (γ / (2 * Real.pi))) := by
      have hpre : Prod.mk y ⁻¹' A₂ =
          (Subtype.val ⁻¹' Iic pa) ×ˢ {ϕ : ℝ | |ϕ| ≤ γ / 2} := by ext ⟨u, ϕ⟩; simp [A₂]
      rw [hpre, Measure.prod_prod, unitInterval_volume_preimage_Iic hpa1,
        uniformOffsetMeasure_abs_le hγ0 hγ2π, ← ENNReal.ofReal_mul hpa0]
    have hdens : (((lamU : ℝ≥0∞) • (volume : Measure (ℝ × ℝ))).withDensity
        fun y ↦ Q (Prod.mk y ⁻¹' A₂)) =
        ENNReal.ofReal (effectiveInterfererDensity γ (lamU : ℝ) pa) •
          (volume : Measure (ℝ × ℝ)) := by
      simp_rw [hsec]
      rw [withDensity_const, smul_smul, hlam,
        ← ENNReal.ofReal_mul (mul_nonneg hpa0 (by positivity)), effectiveInterfererDensity_def]
      congr 2; ring
    have hacc := hM₀.acceptance hA₂
    rwa [hdens] at hacc

/-! ### Deterministic path-loss signal factor and Rayleigh–LoS moment-generating average -/

/-- Deterministic path-loss-weighted received power
$P_{\mathrm{t}} G_{\mathbf{y}} d(x, H)^{-\alpha} e^{-\kappa_f d(x, H)}$ from an aligned
interfering UAV at horizontal distance $x$ and altitude $H$. -/
def interfererSignalFactor (Pt Gy α κf H x : ℝ) : ℝ :=
  Pt * Gy * slantDist x H ^ (-α) * Real.exp (-κf * slantDist x H)

/-- Defining equation for `interfererSignalFactor`. -/
theorem interfererSignalFactor_def (Pt Gy α κf H x : ℝ) :
    interfererSignalFactor Pt Gy α κf H x =
      Pt * Gy * slantDist x H ^ (-α) * Real.exp (-κf * slantDist x H) := (rfl)

/-- `interfererSignalFactor` is nonnegative whenever $P_{\mathrm{t}}, G_{\mathbf{y}} \ge 0$. -/
theorem interfererSignalFactor_nonneg {Pt Gy : ℝ} (hPt : 0 ≤ Pt) (hGy : 0 ≤ Gy)
    (α κf H x : ℝ) :
    0 ≤ interfererSignalFactor Pt Gy α κf H x := by
  rw [interfererSignalFactor_def]
  have hd : 0 ≤ slantDist x H ^ (-α) := Real.rpow_nonneg (slantDist_nonneg x H) _
  positivity

/-- `interfererSignalFactor` is strictly positive whenever
$P_{\mathrm{t}}, G_{\mathbf{y}}, H > 0$. -/
theorem interfererSignalFactor_pos {Pt Gy H : ℝ} (hPt : 0 < Pt) (hGy : 0 < Gy) (hH : 0 < H)
    (α κf x : ℝ) :
    0 < interfererSignalFactor Pt Gy α κf H x := by
  rw [interfererSignalFactor_def]
  have hd : 0 < slantDist x H := slantDist_pos_of_pos_right x hH
  have hdα : 0 < slantDist x H ^ (-α) := Real.rpow_pos_of_pos hd _
  positivity

/-- Laplace transform of unit-mean exponential Rayleigh fading power $h \sim \mathrm{Exp}(1)$:
for $c \ge 0$, $\int h, \exp(-c h)\,\mathrm{d}(\mathrm{expMeasure}\,1) = \frac{1}{1 + c}$. -/
theorem integral_exp_neg_mul_expMeasure_one {c : ℝ} (hc : 0 ≤ c) :
    ∫ h : ℝ, Real.exp (-c * h) ∂expMeasure 1 = 1 / (1 + c) := by
  have hlt : -c < 1 := by linarith
  have hmgf := TauCeti.Probability.mgf_id_expMeasure (r := 1) (t := -c) one_pos hlt
  simpa [ProbabilityTheory.mgf, sub_neg_eq_add] using hmgf

/-- Averaging $\exp(-s P_{\mathrm{t}} G_{\mathbf{y}} h\, d(x, H)^{-\alpha} e^{-\kappa_f d(x, H)}
\mathbbm{1}(\mathrm{LoS}))$ over $h \sim \mathrm{Exp}(1)$ and a Bernoulli line-of-sight indicator
of probability $p_{\mathsf{L}}(x, H)$ yields
$1 - p_{\mathsf{L}}(x, H) \frac{s\,\mathrm{interfererSignalFactor}}{1 +
s\,\mathrm{interfererSignalFactor}}$. -/
theorem los_averaged_rayleigh_laplace (a b H Pt Gy α κf s x : ℝ)
    (hc : 0 ≤ s * interfererSignalFactor Pt Gy α κf H x) :
    (1 - losProb a b x H) * 1 +
      losProb a b x H *
        (∫ h : ℝ, Real.exp (-(s * interfererSignalFactor Pt Gy α κf H x) * h) ∂expMeasure 1) =
      1 - losProb a b x H *
        ((s * interfererSignalFactor Pt Gy α κf H x) /
          (1 + s * interfererSignalFactor Pt Gy α κf H x)) := by
  set c := s * interfererSignalFactor Pt Gy α κf H x
  rw [integral_exp_neg_mul_expMeasure_one hc]
  have hden : 1 + c ≠ 0 := by linarith
  field_simp [hden]
  ring

/-! ### Closed-form Laplace integrand, improper-integral safeguards, and strict antitonicity -/

/-- Radial integrand of the aggregate LoS-only interference Laplace transform exponent:
$$\frac{s P_{\mathrm{t}} G_{\mathbf{y}} d(x, H)^{-\alpha} e^{-\kappa_f d(x, H)}\,
p_{\mathsf{L}}(x, H)\, x}{1 + s P_{\mathrm{t}} G_{\mathbf{y}} d(x, H)^{-\alpha}
e^{-\kappa_f d(x, H)}}.$$ -/
def interferenceLaplaceIntegrand (a b H Pt Gy α κf s x : ℝ) : ℝ :=
  ((s * Pt * Gy * slantDist x H ^ (-α) * Real.exp (-κf * slantDist x H)) *
    losProb a b x H * x) /
    (1 + s * Pt * Gy * slantDist x H ^ (-α) * Real.exp (-κf * slantDist x H))

/-- Defining equation for `interferenceLaplaceIntegrand`. -/
theorem interferenceLaplaceIntegrand_def (a b H Pt Gy α κf s x : ℝ) :
    interferenceLaplaceIntegrand a b H Pt Gy α κf s x =
      ((s * Pt * Gy * slantDist x H ^ (-α) * Real.exp (-κf * slantDist x H)) *
        losProb a b x H * x) /
        (1 + s * Pt * Gy * slantDist x H ^ (-α) * Real.exp (-κf * slantDist x H)) := (rfl)

/-- Multiplying `effectiveInterfererDensity`, the polar Jacobian $2\pi x$, and the complement of
the Rayleigh–LoS Laplace average yields $(\gamma \lambda_u \mathrm{p_a})$ times
`interferenceLaplaceIntegrand`. -/
theorem two_pi_mul_effectiveInterfererDensity_mul_one_sub_laplace
    (a b H γ lamU pa Pt Gy α κf s x : ℝ) :
    effectiveInterfererDensity γ lamU pa * (2 * Real.pi * x) *
      (1 - (1 - losProb a b x H *
        ((s * interfererSignalFactor Pt Gy α κf H x) /
          (1 + s * interfererSignalFactor Pt Gy α κf H x)))) =
      (γ * lamU * pa) * interferenceLaplaceIntegrand a b H Pt Gy α κf s x := by
  have h2π : effectiveInterfererDensity γ lamU pa * (2 * Real.pi * x) = (γ * lamU * pa) * x := by
    calc effectiveInterfererDensity γ lamU pa * (2 * Real.pi * x)
        = (2 * Real.pi * effectiveInterfererDensity γ lamU pa) * x := by ring
      _ = (γ * lamU * pa) * x := by rw [two_pi_mul_effectiveInterfererDensity]
  rw [h2π, interferenceLaplaceIntegrand_def, interfererSignalFactor_def]
  ring

/-- Closed-form Laplace transform $\mathcal{L}_{I_k}(s)$ of aggregate LoS-only interference outside
the guard radius $r_k$:
$$\mathcal{L}_{I_k}(s) = \exp\!\left(-\gamma \lambda_u \mathrm{p_a} \int_{r_k}^\infty
  \mathrm{interferenceLaplaceIntegrand}(x)\,\mathrm{d}x\right).$$ -/
def interferenceLaplaceTransform (a b H γ lamU pa Pt Gy α κf rk s : ℝ) : ℝ :=
  Real.exp (-(γ * lamU * pa) * ∫ x in Ici rk, interferenceLaplaceIntegrand a b H Pt Gy α κf s x)

/-- Defining equation for `interferenceLaplaceTransform`. -/
theorem interferenceLaplaceTransform_def (a b H γ lamU pa Pt Gy α κf rk s : ℝ) :
    interferenceLaplaceTransform a b H γ lamU pa Pt Gy α κf rk s =
      Real.exp
        (-(γ * lamU * pa) * ∫ x in Ici rk, interferenceLaplaceIntegrand a b H Pt Gy α κf s x) :=
  (rfl)

/-- At $s = 0$, the interference Laplace transform evaluates to $1$. -/
@[simp, grind =]
theorem interferenceLaplaceTransform_zero (a b H γ lamU pa Pt Gy α κf rk : ℝ) :
    interferenceLaplaceTransform a b H γ lamU pa Pt Gy α κf rk 0 = 1 := by
  simp [interferenceLaplaceTransform_def, interferenceLaplaceIntegrand_def]

/-- When the UAV spatial density vanishes ($\lambda_u = 0$), the interference Laplace transform is
identically $1$. -/
@[simp]
theorem interferenceLaplaceTransform_zero_density (a b H γ pa Pt Gy α κf rk s : ℝ) :
    interferenceLaplaceTransform a b H γ 0 pa Pt Gy α κf rk s = 1 := by
  simp [interferenceLaplaceTransform_def]

/-- For nonnegative physical parameters, `interferenceLaplaceTransform` lies in $(0, 1]$. -/
theorem interferenceLaplaceTransform_mem_Ioc
    {a b H γ lamU pa Pt Gy α κf rk s : ℝ}
    (ha : 0 ≤ a) (hH : 0 < H) (hγ : 0 ≤ γ) (hlamU : 0 ≤ lamU) (hpa : 0 ≤ pa)
    (hPt : 0 ≤ Pt) (hGy : 0 ≤ Gy) (hrk : 0 ≤ rk) (hs : 0 ≤ s) :
    0 < interferenceLaplaceTransform a b H γ lamU pa Pt Gy α κf rk s ∧
      interferenceLaplaceTransform a b H γ lamU pa Pt Gy α κf rk s ≤ 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [interferenceLaplaceTransform_def, Real.exp_le_one_iff]
  have hint_nonneg : 0 ≤ ∫ x in Ici rk, interferenceLaplaceIntegrand a b H Pt Gy α κf s x := by
    refine setIntegral_nonneg measurableSet_Ici fun x hx ↦ ?_
    rw [interferenceLaplaceIntegrand_def]
    have hx0 : 0 ≤ x := hrk.trans hx
    have hd : 0 < slantDist x H := slantDist_pos_of_pos_right x hH
    have hdα : 0 ≤ slantDist x H ^ (-α) := (Real.rpow_pos_of_pos hd _).le
    have hexp : 0 ≤ Real.exp (-κf * slantDist x H) := (Real.exp_pos _).le
    have hlos : 0 ≤ losProb a b x H := (losProb_pos ha b x H).le
    positivity
  have hcoeff : 0 ≤ γ * lamU * pa := mul_nonneg (mul_nonneg hγ hlamU) hpa
  linarith [mul_nonneg hcoeff hint_nonneg]

private lemma measurable_losProb_dist (a b H : ℝ) :
    Measurable fun x : ℝ ↦ losProb a b x H :=
  measurable_losProb a b H

private lemma measurable_interfererSignalFactor_dist (Pt Gy α κf H : ℝ) :
    Measurable fun x : ℝ ↦ interfererSignalFactor Pt Gy α κf H x := by
  simp only [interfererSignalFactor_def]
  have hc := (continuous_slantDist H).measurable
  exact (measurable_const.mul (hc.pow_const (-α))).mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul hc))

private lemma slantDist_le_add {x H : ℝ} (hx : 0 ≤ x) (hH : 0 ≤ H) :
    slantDist x H ≤ x + H := by
  rw [slantDist_def]; exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩

/-- Improper integrability of $x \mapsto \mathrm{interfererSignalFactor}(x)\,
p_{\mathsf{L}}(x, H)\, x$ on $[r_k, \infty)$ under $a \ge 0$, $H > 0$,
$P_{\mathrm{t}}, G_{\mathbf{y}}, r_k \ge 0$, and either $\kappa_f > 0$ (arbitrary
$\alpha \in \mathbb{R}$) or $\kappa_f \ge 0 \wedge \alpha > 2$. -/
theorem integrableOn_interfererSignalFactor_mul_id
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H Pt Gy α κf rk : ℝ}
    (hH : 0 < H) (hPt : 0 ≤ Pt) (hGy : 0 ≤ Gy) (hrk : 0 ≤ rk)
    (hdecay : 0 < κf ∨ (0 ≤ κf ∧ 2 < α)) :
    IntegrableOn
      (fun x : ℝ ↦ interfererSignalFactor Pt Gy α κf H x * losProb a b x H * x)
      (Ici rk) volume := by
  refine IntegrableOn.mono_set ?_ (Ici_subset_Ici.mpr hrk)
  let R : ℝ := max 1 H
  have hR1 : 1 ≤ R := le_max_left 1 H
  have hRH : H ≤ R := le_max_right 1 H
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR1
  have hsplit : Ici (0 : ℝ) = Icc 0 R ∪ Ioi R := by
    ext x; simp only [mem_Ici, mem_union, mem_Icc, mem_Ioi]
    exact ⟨fun hx ↦ (le_or_gt x R).imp (fun h ↦ ⟨hx, h⟩) id,
      fun h ↦ h.elim And.left (fun hx ↦ (hR0.trans hx).le)⟩
  rw [hsplit]
  have hm : Measurable fun x : ℝ ↦
      interfererSignalFactor Pt Gy α κf H x * losProb a b x H * x :=
    ((measurable_interfererSignalFactor_dist Pt Gy α κf H).mul
      (measurable_losProb_dist a b H)).mul measurable_id
  have hκf_nn : 0 ≤ κf := hdecay.elim le_of_lt And.left
  refine IntegrableOn.union ?_ ?_
  · let M : ℝ := Pt * Gy * max (H ^ (-α)) ((2 * R) ^ (-α)) * R
    refine Integrable.mono' (g := fun _ ↦ M) (integrableOn_const (by simp))
      hm.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ ?_)
    have hx0 : 0 ≤ x := hx.1
    have hxR : x ≤ R := hx.2
    have hsig_nn := interfererSignalFactor_nonneg hPt hGy α κf H x
    have hlos_nn := (losProb_pos ha b x H).le
    have hlos_le := losProb_le_one ha b x H
    have hfx_nn : 0 ≤ interfererSignalFactor Pt Gy α κf H x * losProb a b x H * x :=
      mul_nonneg (mul_nonneg hsig_nn hlos_nn) hx0
    rw [Real.norm_eq_abs, abs_of_nonneg hfx_nn, interfererSignalFactor_def]
    have hd_lo : H ≤ slantDist x H := le_slantDist_right x H
    have hd_hi : slantDist x H ≤ 2 * R := by
      calc slantDist x H ≤ x + H := slantDist_le_add hx0 hH.le
        _ ≤ R + R := add_le_add hxR hRH
        _ = 2 * R := by ring
    have hrpow_le : slantDist x H ^ (-α) ≤ max (H ^ (-α)) ((2 * R) ^ (-α)) := by
      rcases le_or_gt 0 (-α) with hα | hα
      · exact (Real.rpow_le_rpow (slantDist_nonneg x H) hd_hi hα).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hH hd_lo hα.le).trans (le_max_left _ _)
    have hexp_le : Real.exp (-κf * slantDist x H) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [slantDist_nonneg x H])
    calc Pt * Gy * slantDist x H ^ (-α) * Real.exp (-κf * slantDist x H) * losProb a b x H * x
        ≤ Pt * Gy * max (H ^ (-α)) ((2 * R) ^ (-α)) * 1 * 1 * R := by gcongr
      _ = M := by ring
  · rcases hdecay with hκf_pos | ⟨_, hα2⟩
    · let p : ℝ := max 0 (-α)
      let C : ℝ := max 1 ((2 : ℝ) ^ (-α))
      have hp0 : 0 ≤ p := le_max_left 0 (-α)
      have hC0 : 0 ≤ C := le_trans zero_le_one (le_max_left 1 _)
      have hint_base : IntegrableOn
          (fun x : ℝ ↦ (Pt * Gy * C) * (x ^ (p + 1) * Real.exp (-κf * x))) (Ioi R) volume := by
        have hg := integrableOn_rpow_mul_exp_neg_mul_rpow
          (p := 1) (s := p + 1) (b := κf) (by linarith) one_pos hκf_pos
        have hg' : IntegrableOn (fun x : ℝ ↦ x ^ (p + 1) * Real.exp (-κf * x)) (Ioi 0) volume :=
          hg.congr_fun (fun x _ ↦ by dsimp only; rw [Real.rpow_one]) measurableSet_Ioi
        exact (hg'.mono_set (Ioi_subset_Ioi hR0.le)).const_mul (Pt * Gy * C)
      refine Integrable.mono' hint_base hm.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
      have hx_gt1 : 1 < x := lt_of_le_of_lt hR1 hx
      have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
      have hlos_nn := (losProb_pos ha b x H).le
      have hlos_le := losProb_le_one ha b x H
      have hfx_nn : 0 ≤ interfererSignalFactor Pt Gy α κf H x * losProb a b x H * x :=
        mul_nonneg (mul_nonneg (interfererSignalFactor_nonneg hPt hGy α κf H x) hlos_nn) hx_pos.le
      rw [Real.norm_eq_abs, abs_of_nonneg hfx_nn, interfererSignalFactor_def]
      have hd_lo : x ≤ slantDist x H := le_slantDist_left x H
      have hd_hi : slantDist x H ≤ 2 * x := by
        calc slantDist x H ≤ x + H := slantDist_le_add hx_pos.le hH.le
          _ ≤ x + x := add_le_add_right (hRH.trans hx.le) x
          _ = 2 * x := by ring
      have hrpow_le : slantDist x H ^ (-α) ≤ C * x ^ p := by
        rcases le_or_gt 0 (-α) with hα | hα
        · rw [show p = -α from max_eq_right hα]
          calc slantDist x H ^ (-α) ≤ (2 * x) ^ (-α) :=
                Real.rpow_le_rpow (slantDist_nonneg x H) hd_hi hα
            _ = (2 : ℝ) ^ (-α) * x ^ (-α) := Real.mul_rpow zero_le_two hx_pos.le
            _ ≤ C * x ^ (-α) :=
                mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.rpow_nonneg hx_pos.le _)
        · rw [show p = 0 from max_eq_left hα.le, Real.rpow_zero, mul_one]
          calc slantDist x H ^ (-α) ≤ 1 ^ (-α) :=
                Real.rpow_le_rpow_of_nonpos zero_lt_one (le_trans hx_gt1.le hd_lo) hα.le
            _ = 1 := Real.one_rpow _
            _ ≤ C := le_max_left 1 _
      have hexp_le : Real.exp (-κf * slantDist x H) ≤ Real.exp (-κf * x) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hx_pow : x ^ p * x = x ^ (p + 1) := by
        calc x ^ p * x = x ^ p * x ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = x ^ (p + 1) := (Real.rpow_add hx_pos p 1).symm
      calc Pt * Gy * slantDist x H ^ (-α) * Real.exp (-κf * slantDist x H) * losProb a b x H * x
          ≤ Pt * Gy * (C * x ^ p) * Real.exp (-κf * x) * 1 * x := by gcongr
        _ = (Pt * Gy * C) * ((x ^ p * x) * Real.exp (-κf * x)) := by ring
        _ = (Pt * Gy * C) * (x ^ (p + 1) * Real.exp (-κf * x)) := by rw [hx_pow]
    · have hint_base : IntegrableOn (fun x : ℝ ↦ (Pt * Gy) * x ^ (1 - α)) (Ioi R) volume :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : 1 - α < -1) hR0).const_mul (Pt * Gy)
      refine Integrable.mono' hint_base hm.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
      have hx_pos : 0 < x := lt_trans hR0 hx
      have hlos_nn := (losProb_pos ha b x H).le
      have hlos_le := losProb_le_one ha b x H
      have hfx_nn : 0 ≤ interfererSignalFactor Pt Gy α κf H x * losProb a b x H * x :=
        mul_nonneg (mul_nonneg (interfererSignalFactor_nonneg hPt hGy α κf H x) hlos_nn) hx_pos.le
      rw [Real.norm_eq_abs, abs_of_nonneg hfx_nn, interfererSignalFactor_def]
      have hrpow_le : slantDist x H ^ (-α) ≤ x ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hx_pos (le_slantDist_left x H) (by linarith)
      have hexp_le : Real.exp (-κf * slantDist x H) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [slantDist_nonneg x H])
      have hx_pow : x ^ (-α) * x = x ^ (1 - α) := by
        calc x ^ (-α) * x = x ^ (-α) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = x ^ (-α + 1) := (Real.rpow_add hx_pos (-α) 1).symm
          _ = x ^ (1 - α) := by ring_nf
      calc Pt * Gy * slantDist x H ^ (-α) * Real.exp (-κf * slantDist x H) * losProb a b x H * x
          ≤ Pt * Gy * x ^ (-α) * 1 * 1 * x := by gcongr
        _ = (Pt * Gy) * (x ^ (-α) * x) := by ring
        _ = (Pt * Gy) * x ^ (1 - α) := by rw [hx_pow]

/-- Improper integrability of `interferenceLaplaceIntegrand` on $[r_k, \infty)$ for $s \ge 0$
whenever either $\kappa_f > 0$ (arbitrary $\alpha \in \mathbb{R}$) or $\kappa_f \ge 0 \wedge
\alpha > 2$. -/
theorem integrableOn_interferenceLaplaceIntegrand
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H Pt Gy α κf rk s : ℝ}
    (hH : 0 < H) (hPt : 0 ≤ Pt) (hGy : 0 ≤ Gy) (hrk : 0 ≤ rk) (hs : 0 ≤ s)
    (hdecay : 0 < κf ∨ (0 ≤ κf ∧ 2 < α)) :
    IntegrableOn (interferenceLaplaceIntegrand a b H Pt Gy α κf s) (Ici rk) volume := by
  have hdom := (integrableOn_interfererSignalFactor_mul_id ha b hH hPt hGy hrk hdecay).const_mul s
  have hm : Measurable (interferenceLaplaceIntegrand a b H Pt Gy α κf s) := by
    have hsig := measurable_interfererSignalFactor_dist Pt Gy α κf H
    have hlos := measurable_losProb_dist a b H
    have heq : interferenceLaplaceIntegrand a b H Pt Gy α κf s = fun x ↦
        ((s * interfererSignalFactor Pt Gy α κf H x) * losProb a b x H * x) /
          (1 + s * interfererSignalFactor Pt Gy α κf H x) := by
      ext x; simp [interferenceLaplaceIntegrand_def, interfererSignalFactor_def, mul_assoc]
    rw [heq]
    exact (((measurable_const.mul hsig).mul hlos).mul measurable_id).div
      (measurable_const.add (measurable_const.mul hsig))
  refine Integrable.mono' hdom hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ici fun x hx ↦ ?_)
  have hx0 : 0 ≤ x := hrk.trans hx
  have hsig_nn := interfererSignalFactor_nonneg hPt hGy α κf H x
  have hnum_nn : 0 ≤ (s * interfererSignalFactor Pt Gy α κf H x) * losProb a b x H * x :=
    mul_nonneg (mul_nonneg (mul_nonneg hs hsig_nn) (losProb_pos ha b x H).le) hx0
  have hden_ge : 1 ≤ 1 + s * interfererSignalFactor Pt Gy α κf H x := by
    linarith [mul_nonneg hs hsig_nn]
  have hval_eq : interferenceLaplaceIntegrand a b H Pt Gy α κf s x =
      ((s * interfererSignalFactor Pt Gy α κf H x) * losProb a b x H * x) /
        (1 + s * interfererSignalFactor Pt Gy α κf H x) := by
    simp [interferenceLaplaceIntegrand_def, interfererSignalFactor_def, mul_assoc]
  rw [hval_eq, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nn (by linarith))]
  calc ((s * interfererSignalFactor Pt Gy α κf H x) * losProb a b x H * x) /
        (1 + s * interfererSignalFactor Pt Gy α κf H x)
      ≤ ((s * interfererSignalFactor Pt Gy α κf H x) * losProb a b x H * x) / 1 :=
        div_le_div_of_nonneg_left hnum_nn zero_lt_one hden_ge
    _ = s * (interfererSignalFactor Pt Gy α κf H x * losProb a b x H * x) := by ring

/-- Strict antitonicity of $s \mapsto \mathcal{L}_{I_k}(s)$ on $[0, \infty)$ under strictly
positive system parameters and improper-integral decay ($\kappa_f > 0$ or $\kappa_f \ge 0 \wedge
\alpha > 2$). -/
theorem strictAntiOn_interferenceLaplaceTransform
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H γ lamU pa Pt Gy α κf rk : ℝ}
    (hH : 0 < H) (hγ : 0 < γ) (hlamU : 0 < lamU) (hpa : 0 < pa)
    (hPt : 0 < Pt) (hGy : 0 < Gy) (hrk : 0 ≤ rk)
    (hdecay : 0 < κf ∨ (0 ≤ κf ∧ 2 < α)) :
    StrictAntiOn (interferenceLaplaceTransform a b H γ lamU pa Pt Gy α κf rk) (Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  rw [interferenceLaplaceTransform_def, interferenceLaplaceTransform_def, Real.exp_lt_exp]
  have hcoeff : 0 < γ * lamU * pa := mul_pos (mul_pos hγ hlamU) hpa
  have hg₁ := integrableOn_interferenceLaplaceIntegrand ha b hH hPt.le hGy.le hrk hs₁ hdecay
  have hg₂ := integrableOn_interferenceLaplaceIntegrand ha b hH hPt.le hGy.le hrk hs₂ hdecay
  have hdiff_int : IntegrableOn
      (fun x ↦ interferenceLaplaceIntegrand a b H Pt Gy α κf s₂ x -
        interferenceLaplaceIntegrand a b H Pt Gy α κf s₁ x) (Ici rk) volume := hg₂.sub hg₁
  have hdiff_nn : ∀ x ∈ Ici rk,
      0 ≤ interferenceLaplaceIntegrand a b H Pt Gy α κf s₂ x -
        interferenceLaplaceIntegrand a b H Pt Gy α κf s₁ x := by
    intro x hx
    have hx0 : 0 ≤ x := hrk.trans hx
    set f := interfererSignalFactor Pt Gy α κf H x
    have hf : 0 < f := interfererSignalFactor_pos hPt hGy hH α κf x
    have hw : 0 ≤ losProb a b x H * x := mul_nonneg (losProb_pos ha b x H).le hx0
    have hd₁ : 0 < 1 + s₁ * f := by nlinarith [mem_Ici.mp hs₁]
    have hd₂ : 0 < 1 + s₂ * f := by nlinarith [mem_Ici.mp hs₂]
    have hval (s : ℝ) : interferenceLaplaceIntegrand a b H Pt Gy α κf s x =
        (s * f * (losProb a b x H * x)) / (1 + s * f) := by
      simp [interferenceLaplaceIntegrand_def, f, interfererSignalFactor_def]; ring
    rw [hval s₂, hval s₁, sub_nonneg, div_le_div_iff₀ hd₁ hd₂]
    have hsub : 0 ≤ (s₂ - s₁) * f * (losProb a b x H * x) := by positivity
    linarith
  let K : Set ℝ := Icc (rk + 1) (rk + 2)
  have hK_sub : K ⊆ Ici rk := fun _ hx ↦ le_trans (by linarith) hx.1
  have hK_nonempty : K.Nonempty := ⟨rk + 1, ⟨le_rfl, by linarith⟩⟩
  have hcont_K : ContinuousOn
      (fun x ↦ interferenceLaplaceIntegrand a b H Pt Gy α κf s₂ x -
        interferenceLaplaceIntegrand a b H Pt Gy α κf s₁ x) K := by
    have hlos_cont : ContinuousOn (fun x ↦ losProb a b x H) K :=
      (continuous_losProb ha b hH).continuousOn
    have hsig_cont : Continuous (fun x ↦ interfererSignalFactor Pt Gy α κf H x) := by
      simp only [interfererSignalFactor_def]
      have hc := continuous_slantDist H
      exact (continuous_const.mul
        (Continuous.rpow_const hc fun x ↦ Or.inl (slantDist_pos_of_pos_right x hH).ne')).mul
        (Real.continuous_exp.comp (continuous_const.mul hc))
    have hInt_cont (s : ℝ) (hs : 0 ≤ s) :
        ContinuousOn (interferenceLaplaceIntegrand a b H Pt Gy α κf s) K := by
      have heq : interferenceLaplaceIntegrand a b H Pt Gy α κf s = fun x ↦
          ((s * interfererSignalFactor Pt Gy α κf H x) * losProb a b x H * x) /
            (1 + s * interfererSignalFactor Pt Gy α κf H x) := by
        ext x; simp [interferenceLaplaceIntegrand_def, interfererSignalFactor_def, mul_assoc]
      rw [heq]
      refine (((continuousOn_const.mul hsig_cont.continuousOn).mul hlos_cont).mul
        continuousOn_id).div
        (continuousOn_const.add (continuousOn_const.mul hsig_cont.continuousOn)) fun x _ ↦ ?_
      have hf := interfererSignalFactor_pos hPt hGy hH α κf x
      positivity
    exact (hInt_cont s₂ hs₂).sub (hInt_cont s₁ hs₁)
  obtain ⟨x₀, hx₀K, hx₀_min⟩ := isCompact_Icc.exists_isMinOn hK_nonempty hcont_K
  let δ : ℝ := interferenceLaplaceIntegrand a b H Pt Gy α κf s₂ x₀ -
    interferenceLaplaceIntegrand a b H Pt Gy α κf s₁ x₀
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have hx₀_pos : 0 < x₀ := by linarith [hx₀K.1]
    set f₀ := interfererSignalFactor Pt Gy α κf H x₀
    have hf₀ : 0 < f₀ := interfererSignalFactor_pos hPt hGy hH α κf x₀
    have hw₀ : 0 < losProb a b x₀ H * x₀ := mul_pos (losProb_pos ha b x₀ H) hx₀_pos
    have hd₁ : 0 < 1 + s₁ * f₀ := by nlinarith [mem_Ici.mp hs₁]
    have hd₂ : 0 < 1 + s₂ * f₀ := by nlinarith [mem_Ici.mp hs₂]
    have hval (s : ℝ) : interferenceLaplaceIntegrand a b H Pt Gy α κf s x₀ =
        (s * f₀ * (losProb a b x₀ H * x₀)) / (1 + s * f₀) := by
      simp [interferenceLaplaceIntegrand_def, f₀, interfererSignalFactor_def]; ring
    rw [hval s₂, hval s₁, sub_pos, div_lt_div_iff₀ hd₁ hd₂]
    have hpos : 0 < (s₂ - s₁) * f₀ * (losProb a b x₀ H * x₀) := by positivity
    linarith
  have hK_lb : δ ≤ ∫ x in K,
      (interferenceLaplaceIntegrand a b H Pt Gy α κf s₂ x -
        interferenceLaplaceIntegrand a b H Pt Gy α κf s₁ x) := by
    have hconst : ∫ _ in K, δ = δ := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc,
        show (rk + 2) - (rk + 1) = 1 by ring, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (by simp [K])) (hdiff_int.mono_set hK_sub)
      measurableSet_Icc fun x hx ↦ hx₀_min hx
  have hIci_lb := setIntegral_mono_set hdiff_int
    (ae_restrict_of_forall_mem measurableSet_Ici hdiff_nn) (Filter.Eventually.of_forall hK_sub)
  have hlt_int : ∫ x in Ici rk, interferenceLaplaceIntegrand a b H Pt Gy α κf s₁ x <
      ∫ x in Ici rk, interferenceLaplaceIntegrand a b H Pt Gy α κf s₂ x := by
    linarith [integral_sub hg₂ hg₁]
  nlinarith

/-- Joint Borel measurability of $(r_k, s) \mapsto \mathcal{L}_{I_k}(s)$ on
$\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem measurable_interferenceLaplaceTransform_uncurry (a b H γ lamU pa Pt Gy α κf : ℝ) :
    Measurable fun p : ℝ × ℝ ↦
      interferenceLaplaceTransform a b H γ lamU pa Pt Gy α κf p.1 p.2 := by
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p x ↦
    (Ici p.1).indicator (interferenceLaplaceIntegrand a b H Pt Gy α κf p.2) x
  have hF_meas : Measurable (Function.uncurry F) := by
    have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 ≤ q.2} :=
      measurableSet_le (measurable_fst.comp measurable_fst) measurable_snd
    have h2 : Measurable fun q : (ℝ × ℝ) × ℝ ↦ q.2 := measurable_snd
    have hsig : Measurable fun q : (ℝ × ℝ) × ℝ ↦ interfererSignalFactor Pt Gy α κf H q.2 :=
      (measurable_interfererSignalFactor_dist Pt Gy α κf H).comp h2
    have hlos : Measurable fun q : (ℝ × ℝ) × ℝ ↦ losProb a b q.2 H :=
      (measurable_losProb_dist a b H).comp h2
    have hs : Measurable fun q : (ℝ × ℝ) × ℝ ↦ q.1.2 := measurable_snd.comp measurable_fst
    have hg : Measurable fun q : (ℝ × ℝ) × ℝ ↦
        interferenceLaplaceIntegrand a b H Pt Gy α κf q.1.2 q.2 := by
      have heq : (fun q : (ℝ × ℝ) × ℝ ↦
          interferenceLaplaceIntegrand a b H Pt Gy α κf q.1.2 q.2) = fun q ↦
          ((q.1.2 * interfererSignalFactor Pt Gy α κf H q.2) * losProb a b q.2 H * q.2) /
            (1 + q.1.2 * interfererSignalFactor Pt Gy α κf H q.2) := by
        ext q; simp [interferenceLaplaceIntegrand_def, interfererSignalFactor_def, mul_assoc]
      rw [heq]
      exact (((hs.mul hsig).mul hlos).mul measurable_snd).div
        (measurable_const.add (hs.mul hsig))
    have hind : Function.uncurry F = fun q : (ℝ × ℝ) × ℝ ↦
        if q.1.1 ≤ q.2 then interferenceLaplaceIntegrand a b H Pt Gy α κf q.1.2 q.2 else 0 := by
      ext ⟨⟨rk, s⟩, x⟩; simp [F, indicator_apply]
    rw [hind]
    exact Measurable.ite hset hg measurable_const
  have hint_meas : Measurable fun p : ℝ × ℝ ↦ ∫ x, F p x ∂volume :=
    (hF_meas.stronglyMeasurable.integral_prod_right').measurable
  have heq : (fun p : ℝ × ℝ ↦ interferenceLaplaceTransform a b H γ lamU pa Pt Gy α κf p.1 p.2) =
      fun p ↦ Real.exp (-(γ * lamU * pa) * ∫ x, F p x ∂volume) := by
    ext ⟨rk, s⟩; simp [interferenceLaplaceTransform_def, F, integral_indicator measurableSet_Ici]
  rw [heq]
  exact Real.continuous_exp.measurable.comp (measurable_const.mul hint_meas)

/-- Measurability of $r \mapsto \mathcal{L}_{I_k}(f(r))$ with guard radius $r_k = g(r)$ for
measurable $g, f : \mathbb{R} \to \mathbb{R}$. -/
theorem measurable_interferenceLaplaceTransform_comp (a b H γ lamU pa Pt Gy α κf : ℝ)
    {g f : ℝ → ℝ} (hg : Measurable g) (hf : Measurable f) :
    Measurable fun r : ℝ ↦
      interferenceLaplaceTransform a b H γ lamU pa Pt Gy α κf (g r) (f r) :=
  (measurable_interferenceLaplaceTransform_uncurry a b H γ lamU pa Pt Gy α κf).comp
    (hg.prodMk hf)

/-! ### Guard-disk boundary null-measure invariance and stochastic shot-noise interference -/

/-- For $r_k \ge 0$, $y \notin \mathbf{b}_2(x_k, r_k) \iff r_k < \|y - x_k\|_2$. -/
theorem notMem_closedDisk2D_iff_lt_euclidDist2D {xk : ℝ × ℝ} {rk : ℝ} (hrk : 0 ≤ rk)
    {y : ℝ × ℝ} :
    y ∉ closedDisk2D xk rk ↔ rk < euclidDist2D y xk := by
  rw [mem_closedDisk2D_iff_euclidDist2D hrk, not_le]

private lemma euclidDist2D_polarCoord_symm {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    euclidDist2D (polarCoord.symm p) (0, 0) = p.1 := by
  rw [polarCoord_symm_apply, euclidDist2D_zero]
  have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
    calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
        = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
      _ = p.1 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = p.1 ^ 2 := mul_one _
  rw [hsq, Real.sqrt_sq hp]

private lemma euclidDist2D_add_self_right (y xk : ℝ × ℝ) :
    euclidDist2D (y + xk) xk = euclidDist2D y (0, 0) := by
  simp [euclidDist2D_def]

/-- Every Euclidean circle $\{y \in \mathbb{R}^2 : \|y - x_k\|_2 = r_k\}$ has planar Lebesgue
measure zero, establishing guard-zone boundary invariance. -/
theorem volume_euclidSphere2D_eq_zero (xk : ℝ × ℝ) (rk : ℝ) :
    (volume : Measure (ℝ × ℝ)) {y : ℝ × ℝ | euclidDist2D y xk = rk} = 0 := by
  rcases lt_trichotomy rk 0 with hrk_neg | rfl | hrk_pos
  · have hemp : {y : ℝ × ℝ | euclidDist2D y xk = rk} = ∅ := by
      ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; linarith [euclidDist2D_nonneg y xk]
    simp [hemp]
  · have hsing : {y : ℝ × ℝ | euclidDist2D y xk = 0} = {xk} := by
      ext y; simp only [mem_ofPred_eq, mem_singleton_iff, euclidDist2D_def]
      rw [Real.sqrt_eq_zero (by positivity)]
      exact ⟨fun h ↦ Prod.ext
        (sub_eq_zero.mp (by nlinarith [sq_nonneg (y.1 - xk.1), sq_nonneg (y.2 - xk.2)]))
        (sub_eq_zero.mp (by nlinarith [sq_nonneg (y.1 - xk.1), sq_nonneg (y.2 - xk.2)])),
        fun h ↦ by subst h; simp⟩
    rw [hsing]; exact measure_singleton xk
  · let S₀ : Set (ℝ × ℝ) := {y : ℝ × ℝ | euclidDist2D y (0, 0) = rk}
    have hS₀_meas : MeasurableSet S₀ :=
      measurableSet_eq_fun (measurable_euclidDist2D (0, 0)) measurable_const
    have htrans : (volume : Measure (ℝ × ℝ)) {y : ℝ × ℝ | euclidDist2D y xk = rk} =
        (volume : Measure (ℝ × ℝ)) S₀ := by
      have hpre : (fun y : ℝ × ℝ ↦ y + xk) ⁻¹' {y : ℝ × ℝ | euclidDist2D y xk = rk} = S₀ := by
        ext y; simp only [mem_preimage, mem_ofPred_eq, S₀, euclidDist2D_add_self_right]
      rw [← hpre, measure_preimage_add_right]
    rw [htrans, ← lintegral_indicator_one hS₀_meas, ← lintegral_comp_polarCoord_symm]
    have hcongr : ∀ p ∈ polarCoord.target,
        ENNReal.ofReal p.1 • S₀.indicator 1 (polarCoord.symm p) =
          ({rk} : Set ℝ).indicator (fun r ↦ ENNReal.ofReal r) p.1 := by
      rintro ⟨r, θ⟩ ⟨hr, _⟩
      dsimp only at hr ⊢
      rw [smul_eq_mul, S₀.indicator_apply, ({rk} : Set ℝ).indicator_apply]
      simp only [mem_ofPred_eq, mem_singleton_iff, Pi.one_apply, S₀,
        euclidDist2D_polarCoord_symm (p := (r, θ)) hr.le]
      split_ifs <;> simp
    have hmeas_ind : Measurable fun r : ℝ ↦
        ({rk} : Set ℝ).indicator (fun x ↦ ENNReal.ofReal x) r :=
      ENNReal.measurable_ofReal.indicator (MeasurableSet.singleton rk)
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr, polarCoord_target,
      Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
      lintegral_prod (fun p : ℝ × ℝ ↦ ({rk} : Set ℝ).indicator (fun r ↦ ENNReal.ofReal r) p.1)
        ((hmeas_ind.comp measurable_fst).aemeasurable)]
    have hrad :
        ∫⁻ r in Ioi (0 : ℝ), ({rk} : Set ℝ).indicator (fun x ↦ ENNReal.ofReal x) r = 0 := by
      rw [lintegral_indicator (MeasurableSet.singleton rk),
        Measure.restrict_restrict (MeasurableSet.singleton rk),
        inter_eq_left.mpr (singleton_subset_iff.mpr hrk_pos),
        lintegral_singleton, Real.volume_singleton, mul_zero]
    simp_rw [setLIntegral_const]
    rw [lintegral_mul_const _ hmeas_ind, hrad, zero_mul]

/-- Channel mark space $(h_{\mathbf{y}}, u_{\mathrm{LoS}}) \in \mathbb{R} \times [0, 1]$ carrying
small-scale Rayleigh fading power and a uniform mark for the Bernoulli line-of-sight state. -/
abbrev InterfererMark : Type := ℝ × Icc (0 : ℝ) 1

/-- Independent product probability law $\mathrm{Exp}(1) \otimes \mathrm{Unif}[0, 1]$ on
`InterfererMark`. -/
def interfererMarkLaw : Measure InterfererMark :=
  (expMeasure 1).prod (volume : Measure (Icc (0 : ℝ) 1))

/-- Defining equation for `interfererMarkLaw`. -/
theorem interfererMarkLaw_def :
    interfererMarkLaw = (expMeasure 1).prod (volume : Measure (Icc (0 : ℝ) 1)) := (rfl)

/-- `interfererMarkLaw` is a probability measure on `InterfererMark`. -/
instance instIsProbabilityMeasureInterfererMarkLaw :
    IsProbabilityMeasure interfererMarkLaw := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [interfererMarkLaw_def]; infer_instance

/-- Single-interferer LoS-only received power kernel at target state $p = (x_k, r_k)$ from a
marked interfering UAV $q = (y, (h, u))$. -/
def interfererResponse (a b H Pt Gy α κf : ℝ) (q : (ℝ × ℝ) × InterfererMark)
    (p : (ℝ × ℝ) × ℝ) : ℝ :=
  if p.2 < euclidDist2D q.1 p.1 ∧ (q.2.2 : ℝ) ≤ losProb a b (euclidDist2D q.1 p.1) H ∧ 0 ≤ q.2.1
  then q.2.1 * interfererSignalFactor Pt Gy α κf H (euclidDist2D q.1 p.1)
  else 0

/-- Defining equation for `interfererResponse`. -/
theorem interfererResponse_def (a b H Pt Gy α κf : ℝ) (q : (ℝ × ℝ) × InterfererMark)
    (p : (ℝ × ℝ) × ℝ) :
    interfererResponse a b H Pt Gy α κf q p =
      if p.2 < euclidDist2D q.1 p.1 ∧
          (q.2.2 : ℝ) ≤ losProb a b (euclidDist2D q.1 p.1) H ∧ 0 ≤ q.2.1
      then q.2.1 * interfererSignalFactor Pt Gy α κf H (euclidDist2D q.1 p.1)
      else 0 := (rfl)

/-- Pointwise equivalence between `interfererResponse` and indicator exclusion of the closed guard
disk $\mathbf{b}_2(x_k, r_k)$ when $r_k \ge 0$. -/
theorem interfererResponse_eq_of_closedDisk2D (a b H Pt Gy α κf : ℝ)
    (q : (ℝ × ℝ) × InterfererMark) (xk : ℝ × ℝ) {rk : ℝ} (hrk : 0 ≤ rk) :
    interfererResponse a b H Pt Gy α κf q (xk, rk) =
      (closedDisk2D xk rk)ᶜ.indicator (fun y ↦
        if (q.2.2 : ℝ) ≤ losProb a b (euclidDist2D y xk) H ∧ 0 ≤ q.2.1
        then q.2.1 * interfererSignalFactor Pt Gy α κf H (euclidDist2D y xk)
        else 0) q.1 := by
  classical
  rw [interfererResponse_def, Set.indicator_apply]
  by_cases h : q.1 ∈ (closedDisk2D xk rk)ᶜ
  · have hlt : rk < euclidDist2D q.1 xk := (notMem_closedDisk2D_iff_lt_euclidDist2D hrk).mp h
    simp [h, hlt]
  · have hnlt : ¬ rk < euclidDist2D q.1 xk := fun hlt ↦
      h ((notMem_closedDisk2D_iff_lt_euclidDist2D hrk).mpr hlt)
    simp [h, hnlt]

/-- `interfererResponse` is nonnegative whenever $P_{\mathrm{t}}, G_{\mathbf{y}} \ge 0$. -/
theorem interfererResponse_nonneg {Pt Gy : ℝ} (hPt : 0 ≤ Pt) (hGy : 0 ≤ Gy)
    (a b H α κf : ℝ) (q : (ℝ × ℝ) × InterfererMark) (p : (ℝ × ℝ) × ℝ) :
    0 ≤ interfererResponse a b H Pt Gy α κf q p := by
  rw [interfererResponse_def]
  split_ifs with h
  · exact mul_nonneg h.2.2 (interfererSignalFactor_nonneg hPt hGy α κf H _)
  · exact le_rfl

/-- Extended-nonnegative single-interferer response kernel
`ENNReal.ofReal ∘ interfererResponse`. -/
def ennrealInterfererResponse (a b H Pt Gy α κf : ℝ) (q : (ℝ × ℝ) × InterfererMark)
    (p : (ℝ × ℝ) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (interfererResponse a b H Pt Gy α κf q p)

/-- Defining equation for `ennrealInterfererResponse`. -/
theorem ennrealInterfererResponse_def (a b H Pt Gy α κf : ℝ) (q : (ℝ × ℝ) × InterfererMark)
    (p : (ℝ × ℝ) × ℝ) :
    ennrealInterfererResponse a b H Pt Gy α κf q p =
      ENNReal.ofReal (interfererResponse a b H Pt Gy α κf q p) := (rfl)

/-- Aggregate $\mathbb{R}_{\ge 0}^\infty$-valued LoS-only interference shot noise at
$(x_k, r_k)$. -/
def ennrealAggregateInterference {Ω : Type*}
    (M : Ω → Measure ((ℝ × ℝ) × InterfererMark))
    (a b H Pt Gy α κf : ℝ) (xk : ℝ × ℝ) (rk : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ProbabilityTheory.ennrealShotNoise M (ennrealInterfererResponse a b H Pt Gy α κf) ω (xk, rk)

/-- Defining equation for `ennrealAggregateInterference`. -/
theorem ennrealAggregateInterference_def {Ω : Type*}
    (M : Ω → Measure ((ℝ × ℝ) × InterfererMark))
    (a b H Pt Gy α κf : ℝ) (xk : ℝ × ℝ) (rk : ℝ) (ω : Ω) :
    ennrealAggregateInterference M a b H Pt Gy α κf xk rk ω =
      ProbabilityTheory.ennrealShotNoise M
        (ennrealInterfererResponse a b H Pt Gy α κf) ω (xk, rk) := (rfl)

/-- Aggregate real-valued LoS-only interference shot noise at $(x_k, r_k)$. -/
def aggregateInterference {Ω : Type*}
    (M : Ω → Measure ((ℝ × ℝ) × InterfererMark))
    (a b H Pt Gy α κf : ℝ) (xk : ℝ × ℝ) (rk : ℝ) (ω : Ω) : ℝ :=
  ProbabilityTheory.shotNoise M (interfererResponse a b H Pt Gy α κf) ω (xk, rk)

/-- Defining equation for `aggregateInterference`. -/
theorem aggregateInterference_def {Ω : Type*}
    (M : Ω → Measure ((ℝ × ℝ) × InterfererMark))
    (a b H Pt Gy α κf : ℝ) (xk : ℝ × ℝ) (rk : ℝ) (ω : Ω) :
    aggregateInterference M a b H Pt Gy α κf xk rk ω =
      ProbabilityTheory.shotNoise M (interfererResponse a b H Pt Gy α κf) ω (xk, rk) := (rfl)

private lemma measurable_interfererResponse_slice (a b H Pt Gy α κf : ℝ) (p : (ℝ × ℝ) × ℝ) :
    Measurable fun q : (ℝ × ℝ) × InterfererMark ↦ interfererResponse a b H Pt Gy α κf q p := by
  have hd : Measurable fun q : (ℝ × ℝ) × InterfererMark ↦ euclidDist2D q.1 p.1 :=
    (measurable_euclidDist2D p.1).comp measurable_fst
  have h1 := measurableSet_lt (measurable_const (a := p.2)) hd
  have h2 := measurableSet_le (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd))
    ((measurable_losProb_dist a b H).comp hd)
  have h3 : MeasurableSet {q : (ℝ × ℝ) × InterfererMark | 0 ≤ q.2.1} :=
    measurableSet_le measurable_const (measurable_fst.comp measurable_snd)
  exact Measurable.ite (h1.inter (h2.inter h3))
    ((measurable_fst.comp measurable_snd).mul
      ((measurable_interfererSignalFactor_dist Pt Gy α κf H).comp hd))
    measurable_const

private lemma measurable_ennrealInterfererResponse_slice (a b H Pt Gy α κf : ℝ)
    (p : (ℝ × ℝ) × ℝ) :
    Measurable fun q : (ℝ × ℝ) × InterfererMark ↦
      ennrealInterfererResponse a b H Pt Gy α κf q p :=
  ENNReal.measurable_ofReal.comp (measurable_interfererResponse_slice a b H Pt Gy α κf p)

/-- Joint measurability of $(\omega, r_k) \mapsto \mathrm{ennrealAggregateInterference}$ on
$\Omega \times \mathbb{R}$ for any measurable driving point process $M$ and fixed $x_k \in
\mathbb{R}^2$, proved via monotone dyadic upper approximation of $\{r_k < \|y - x_k\|_2\}$. -/
theorem measurable_ennrealAggregateInterference_uncurry
    {Ω : Type*} [MeasurableSpace Ω] {M : Ω → Measure ((ℝ × ℝ) × InterfererMark)}
    (hM : Measurable M) (a b H Pt Gy α κf : ℝ) (xk : ℝ × ℝ) :
    Measurable fun p : Ω × ℝ ↦
      ennrealAggregateInterference M a b H Pt Gy α κf xk p.2 p.1 := by
  let g : (ℝ × ℝ) × InterfererMark → ℝ≥0∞ := fun q ↦
    if (q.2.2 : ℝ) ≤ losProb a b (euclidDist2D q.1 xk) H ∧ 0 ≤ q.2.1
    then ENNReal.ofReal (q.2.1 * interfererSignalFactor Pt Gy α κf H (euclidDist2D q.1 xk))
    else 0
  have hd : Measurable fun q : (ℝ × ℝ) × InterfererMark ↦ euclidDist2D q.1 xk :=
    (measurable_euclidDist2D xk).comp measurable_fst
  have hg : Measurable g := by
    have h2 := measurableSet_le (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd))
      ((measurable_losProb_dist a b H).comp hd)
    have h3 : MeasurableSet {q : (ℝ × ℝ) × InterfererMark | 0 ≤ q.2.1} :=
      measurableSet_le measurable_const (measurable_fst.comp measurable_snd)
    exact Measurable.ite (h2.inter h3)
      (ENNReal.measurable_ofReal.comp ((measurable_fst.comp measurable_snd).mul
        ((measurable_interfererSignalFactor_dist Pt Gy α κf H).comp hd)))
      measurable_const
  let ψ : ℕ → ℝ → ℝ := fun n r ↦ ((⌊(2 : ℝ) ^ n * r⌋ + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n
  have hψ_gt (n : ℕ) (r : ℝ) : r < ψ n r := by
    rw [lt_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast Int.lt_floor_add_one ((2 : ℝ) ^ n * r)
  have hψ_le (n : ℕ) (r : ℝ) : ψ n r ≤ r + 1 / (2 : ℝ) ^ n := by
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [show r + 1 / (2 : ℝ) ^ n = ((2 : ℝ) ^ n * r + 1) / (2 : ℝ) ^ n by field_simp [h2n.ne']]
    refine div_le_div_of_nonneg_right ?_ h2n.le
    have hfl : (⌊(2 : ℝ) ^ n * r⌋ : ℝ) ≤ (2 : ℝ) ^ n * r := Int.floor_le _
    push_cast; linarith
  have hψ_anti (r : ℝ) : Antitone (fun n : ℕ ↦ ψ n r) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have hlt_2m : (2 : ℝ) ^ (n + 1) * r < ((2 * ⌊(2 : ℝ) ^ n * r⌋ + 2 : ℤ) : ℝ) := by
      have hlt_m : (2 : ℝ) ^ n * r < (⌊(2 : ℝ) ^ n * r⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      rw [pow_succ']; push_cast; linarith
    have hfl_lt : ⌊(2 : ℝ) ^ (n + 1) * r⌋ < 2 * ⌊(2 : ℝ) ^ n * r⌋ + 2 := Int.floor_lt.mpr hlt_2m
    have hle_r : ((⌊(2 : ℝ) ^ (n + 1) * r⌋ + 1 : ℤ) : ℝ) ≤
        2 * ((⌊(2 : ℝ) ^ n * r⌋ + 1 : ℤ) : ℝ) := by
      exact_mod_cast (by omega : ⌊(2 : ℝ) ^ (n + 1) * r⌋ + 1 ≤ 2 * (⌊(2 : ℝ) ^ n * r⌋ + 1))
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    dsimp only [ψ]
    rw [div_le_div_iff₀ (by positivity) h2n]
    calc ((⌊(2 : ℝ) ^ (n + 1) * r⌋ + 1 : ℤ) : ℝ) * (2 : ℝ) ^ n
        ≤ (2 * ((⌊(2 : ℝ) ^ n * r⌋ + 1 : ℤ) : ℝ)) * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hle_r h2n.le
      _ = ((⌊(2 : ℝ) ^ n * r⌋ + 1 : ℤ) : ℝ) * ((2 : ℝ) ^ (n + 1)) := by
          rw [pow_succ']; ring
  let A : ℕ → ℤ → Set ((ℝ × ℝ) × InterfererMark) :=
    fun n k ↦ {q | ((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n ≤ euclidDist2D q.1 xk}
  have hA_meas (n : ℕ) (k : ℤ) : MeasurableSet (A n k) := measurableSet_le measurable_const hd
  have hrep (ω : Ω) (r : ℝ) :
      ennrealAggregateInterference M a b H Pt Gy α κf xk r ω =
        ⨆ n : ℕ, ∫⁻ q, (A n ⌊(2 : ℝ) ^ n * r⌋).indicator g q ∂(M ω) := by
    rw [ennrealAggregateInterference_def, ProbabilityTheory.ennrealShotNoise_def]
    have hmono : Monotone (fun n : ℕ ↦ (A n ⌊(2 : ℝ) ^ n * r⌋).indicator g) := fun _ _ hij q ↦
      indicator_le_indicator_of_subset (fun _ hq' ↦ le_trans (hψ_anti r hij) hq')
        (fun _ ↦ zero_le) q
    rw [← lintegral_iSup (fun n ↦ hg.indicator (hA_meas n _)) hmono]
    refine lintegral_congr fun q ↦ ?_
    by_cases hr : r < euclidDist2D q.1 xk
    · obtain ⟨n, hn⟩ := exists_nat_gt (1 / (euclidDist2D q.1 xk - r))
      have hpos_diff : 0 < euclidDist2D q.1 xk - r := sub_pos.mpr hr
      have hn_pos : 0 < (n : ℝ) := lt_trans (one_div_pos.mpr hpos_diff) hn
      have h2n_gt : 1 / (2 : ℝ) ^ n < euclidDist2D q.1 xk - r := by
        have hlt_pow : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
        exact lt_of_le_of_lt (one_div_le_one_div_of_le hn_pos hlt_pow)
          ((one_div_lt hpos_diff hn_pos).mp hn)
      have hmem_n : q ∈ A n ⌊(2 : ℝ) ^ n * r⌋ := by
        change ψ n r ≤ euclidDist2D q.1 xk; linarith [hψ_le n r]
      have hsup_eq : (⨆ m : ℕ, (A m ⌊(2 : ℝ) ^ m * r⌋).indicator g q) = g q :=
        le_antisymm (iSup_le fun m ↦ indicator_le_self _ _ q)
          (calc g q = (A n ⌊(2 : ℝ) ^ n * r⌋).indicator g q := (indicator_of_mem hmem_n g).symm
            _ ≤ ⨆ m : ℕ, (A m ⌊(2 : ℝ) ^ m * r⌋).indicator g q :=
              le_iSup (fun m : ℕ ↦ (A m ⌊(2 : ℝ) ^ m * r⌋).indicator g q) n)
      rw [hsup_eq, ennrealInterfererResponse_def, interfererResponse_def]
      by_cases hmark : (q.2.2 : ℝ) ≤ losProb a b (euclidDist2D q.1 xk) H ∧ 0 ≤ q.2.1 <;>
        simp [g, hr, hmark]
    · have hnot (m : ℕ) : q ∉ A m ⌊(2 : ℝ) ^ m * r⌋ := fun hm ↦ hr (lt_of_lt_of_le (hψ_gt m r) hm)
      simp [ennrealInterfererResponse_def, interfererResponse_def, hr, hnot]
  have hstep_meas (n : ℕ) : Measurable fun p : Ω × ℝ ↦
      ∫⁻ q, (A n ⌊(2 : ℝ) ^ n * p.2⌋).indicator g q ∂(M p.1) := by
    let Φ : Measure ((ℝ × ℝ) × InterfererMark) × ℤ → ℝ≥0∞ :=
      fun mk ↦ ∫⁻ q, (A n mk.2).indicator g q ∂mk.1
    have hΦ : Measurable Φ := fun S hS ↦ by
      have hpre : Φ ⁻¹' S = ⋃ k : ℤ, ((fun μ ↦ Φ (μ, k)) ⁻¹' S) ×ˢ ({k} : Set ℤ) := by
        ext ⟨μ, k⟩; simp
      rw [hpre]
      exact MeasurableSet.iUnion fun k ↦
        ((Measure.measurable_lintegral (hg.indicator (hA_meas n k))) hS).prod
          (MeasurableSet.singleton k)
    exact hΦ.comp ((hM.comp measurable_fst).prodMk
      (Int.measurable_floor.comp (measurable_const.mul measurable_snd)))
  have hfun_eq : (fun p : Ω × ℝ ↦ ennrealAggregateInterference M a b H Pt Gy α κf xk p.2 p.1) =
      fun p ↦ ⨆ n : ℕ, ∫⁻ q, (A n ⌊(2 : ℝ) ^ n * p.2⌋).indicator g q ∂(M p.1) := by
    ext ⟨ω, r⟩; exact hrep ω r
  rw [hfun_eq]
  exact Measurable.iSup hstep_meas

/-! ### Exact Shot-Noise Laplace Transform (Theorem 4 & Appendix D) -/

private lemma coe_expNeg_ofReal {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.expNeg (ENNReal.ofReal x) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x)) := by
  rw [ENNReal.ofReal, ENNReal.expNeg_coe, Real.coe_toNNReal x hx]
  rfl

private lemma lintegral_radial_polar2D (xk : ℝ × ℝ) {rk : ℝ} (hrk : 0 ≤ rk)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y : ℝ × ℝ, (if rk < euclidDist2D y xk then φ (euclidDist2D y xk) else 0) ∂volume =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ x in Ici rk, ENNReal.ofReal x * φ x ∂volume := by
  let ψ : ℝ → ℝ≥0∞ := fun r ↦ if rk < r then φ r else 0
  have hψ : Measurable ψ :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) hφ measurable_const
  have hmul_meas : Measurable fun r : ℝ ↦ ENNReal.ofReal r * ψ r :=
    ENNReal.measurable_ofReal.mul hψ
  have htrans : (∫⁻ y : ℝ × ℝ, ψ (euclidDist2D y xk) ∂volume) =
      ∫⁻ y : ℝ × ℝ, ψ (euclidDist2D y (0, 0)) ∂volume := by
    rw [← lintegral_add_right_eq_self (fun y ↦ ψ (euclidDist2D y xk)) xk]
    refine lintegral_congr fun y ↦ ?_
    rw [euclidDist2D_add_self_right]
  rw [show (∫⁻ y : ℝ × ℝ, (if rk < euclidDist2D y xk then φ (euclidDist2D y xk) else 0) ∂volume) =
      ∫⁻ y : ℝ × ℝ, ψ (euclidDist2D y xk) ∂volume from rfl,
    htrans, ← lintegral_comp_polarCoord_symm]
  have hcongr : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • ψ (euclidDist2D (polarCoord.symm p) (0, 0)) =
        ENNReal.ofReal p.1 * ψ p.1 := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    dsimp only at hr ⊢
    rw [smul_eq_mul, euclidDist2D_polarCoord_symm (p := (r, θ)) hr.le]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr, polarCoord_target,
    Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
    lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * ψ p.1)
      ((hmul_meas.comp measurable_fst).aemeasurable)]
  have hang (r : ℝ) : (∫⁻ _ : ℝ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * ψ r ∂volume) =
      (ENNReal.ofReal r * ψ r) * ENNReal.ofReal (2 * Real.pi) := by
    rw [setLIntegral_const, Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring]
  simp_rw [hang]
  rw [lintegral_mul_const _ hmul_meas, mul_comm]
  congr 1
  have hIoi_eq : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ψ r ∂volume) =
      ∫⁻ r in Ioi rk, ENNReal.ofReal r * φ r ∂volume := by
    classical
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr : rk < r
    · have hr0 : 0 < r := lt_of_le_of_lt hrk hr
      simp [ψ, hr, hr0]
    · simp [ψ, hr]
  rw [hIoi_eq, setLIntegral_congr Ioi_ae_eq_Ici]

private lemma lintegral_marked_radial_eq
    {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamU pa : ℝ}
    (hγ : 0 ≤ γ) (hlamU : 0 ≤ lamU) (hpa : 0 ≤ pa)
    (xk : ℝ × ℝ) {rk : ℝ} (hrk : 0 ≤ rk)
    {ψ : ℝ → ℝ → ℝ} (hψ : Measurable (Function.uncurry ψ))
    (hψ_nn : ∀ r {h : ℝ}, 0 ≤ h → 0 ≤ ψ r h)
    (hψ_int : ∀ r, Integrable (ψ r) (expMeasure 1)) :
    ∫⁻ q : (ℝ × ℝ) × InterfererMark,
        (if rk < euclidDist2D q.1 xk ∧
            (q.2.2 : ℝ) ≤ losProb a b (euclidDist2D q.1 xk) H ∧ 0 ≤ q.2.1
          then ENNReal.ofReal (ψ (euclidDist2D q.1 xk) q.2.1) else 0)
        ∂((ENNReal.ofReal (effectiveInterfererDensity γ lamU pa) •
          (volume : Measure (ℝ × ℝ))).prod interfererMarkLaw) =
      ENNReal.ofReal (γ * lamU * pa) *
        ∫⁻ x in Ici rk,
          ENNReal.ofReal ((∫ h, ψ x h ∂expMeasure 1) * losProb a b x H * x) ∂volume := by
  have : SigmaFinite (ENNReal.ofReal (effectiveInterfererDensity γ lamU pa) •
      (volume : Measure (ℝ × ℝ))) := sigmaFinite_ofReal_smul_volume2D _
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let K : (ℝ × ℝ) × InterfererMark → ℝ≥0∞ := fun q ↦
    if rk < euclidDist2D q.1 xk ∧ (q.2.2 : ℝ) ≤ losProb a b (euclidDist2D q.1 xk) H ∧ 0 ≤ q.2.1
    then ENNReal.ofReal (ψ (euclidDist2D q.1 xk) q.2.1) else 0
  have hd : Measurable fun q : (ℝ × ℝ) × InterfererMark ↦ euclidDist2D q.1 xk :=
    (measurable_euclidDist2D xk).comp measurable_fst
  have hK : Measurable K := by
    have h1 := measurableSet_lt (measurable_const (a := rk)) hd
    have h2 := measurableSet_le (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd))
      ((measurable_losProb_dist a b H).comp hd)
    have h3 : MeasurableSet {q : (ℝ × ℝ) × InterfererMark | 0 ≤ q.2.1} :=
      measurableSet_le measurable_const (measurable_fst.comp measurable_snd)
    exact Measurable.ite (h1.inter (h2.inter h3))
      (ENNReal.measurable_ofReal.comp (hψ.comp (hd.prodMk (measurable_fst.comp measurable_snd))))
      measurable_const
  change ∫⁻ q, K q ∂_ = _
  rw [lintegral_prod K hK.aemeasurable]
  have hmark (y : ℝ × ℝ) :
      (∫⁻ m : InterfererMark, K (y, m) ∂interfererMarkLaw) =
        if rk < euclidDist2D y xk then
          ENNReal.ofReal ((∫ h, ψ (euclidDist2D y xk) h ∂expMeasure 1) *
            losProb a b (euclidDist2D y xk) H)
        else 0 := by
    set r := euclidDist2D y xk
    by_cases hr : rk < r
    · simp only [hr, ↓reduceIte, interfererMarkLaw_def]
      have hm_f : Measurable (fun m : InterfererMark ↦ K (y, m)) :=
        hK.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ hm_f.aemeasurable]
      have hpL_le : losProb a b r H ≤ 1 := losProb_le_one ha b r H
      have hinner (h : ℝ) :
          (∫⁻ u : Icc (0 : ℝ) 1, K (y, (h, u)) ∂volume) =
            if 0 ≤ h then ENNReal.ofReal (ψ r h) * ENNReal.ofReal (losProb a b r H) else 0 := by
        by_cases hh : 0 ≤ h
        · simp only [hh, ↓reduceIte]
          have hu_congr (u : Icc (0 : ℝ) 1) :
              K (y, (h, u)) = (Subtype.val ⁻¹' Iic (losProb a b r H)).indicator
                (fun _ ↦ ENNReal.ofReal (ψ r h)) u := by
            by_cases hu : (u : ℝ) ≤ losProb a b r H <;> simp [K, r, hr, hu, hh]
          simp_rw [hu_congr]
          rw [lintegral_indicator_const (measurable_subtype_coe measurableSet_Iic),
            unitInterval_volume_preimage_Iic hpL_le]
        · simp [K, hh]
      simp_rw [hinner]
      have hae : (fun h : ℝ ↦
          if 0 ≤ h then ENNReal.ofReal (ψ r h) * ENNReal.ofReal (losProb a b r H)
          else 0) =ᵐ[expMeasure 1]
          fun h ↦ ENNReal.ofReal (ψ r h) * ENNReal.ofReal (losProb a b r H) := by
        filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with h hh
        simp [hh.le]
      have hψr_meas : Measurable (ψ r) := hψ.comp (measurable_const.prodMk measurable_id)
      have hψr_enn : Measurable fun h : ℝ ↦ ENNReal.ofReal (ψ r h) :=
        ENNReal.measurable_ofReal.comp hψr_meas
      have hae_nn : 0 ≤ᵐ[expMeasure 1] ψ r := by
        filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with h hh using hψ_nn r hh.le
      have hint_nn : 0 ≤ ∫ h, ψ r h ∂expMeasure 1 := integral_nonneg_of_ae hae_nn
      rw [lintegral_congr_ae hae, lintegral_mul_const _ hψr_enn,
        ← ofReal_integral_eq_lintegral_ofReal (hψ_int r) hae_nn, ← ENNReal.ofReal_mul hint_nn]
    · simp only [hr, ↓reduceIte]
      have h0 (m : InterfererMark) : K (y, m) = 0 := by simp [K, r, hr]
      simp [h0]
  simp_rw [hmark]
  rw [lintegral_smul_measure, smul_eq_mul]
  have hint_meas : Measurable fun r : ℝ ↦ ∫ h, ψ r h ∂expMeasure 1 :=
    (hψ.stronglyMeasurable.integral_prod_right').measurable
  have hφ_meas : Measurable fun r : ℝ ↦
      ENNReal.ofReal ((∫ h, ψ r h ∂expMeasure 1) * losProb a b r H) :=
    ENNReal.measurable_ofReal.comp (hint_meas.mul (measurable_losProb_dist a b H))
  rw [lintegral_radial_polar2D xk hrk hφ_meas, ← mul_assoc,
    ← ENNReal.ofReal_mul (effectiveInterfererDensity_nonneg hγ hlamU hpa),
    mul_comm (effectiveInterfererDensity γ lamU pa), two_pi_mul_effectiveInterfererDensity]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ici fun x hx ↦ ?_
  rw [← ENNReal.ofReal_mul (hrk.trans hx)]
  congr 1; ring

/-- Exact $\mathbb{R}_{\ge 0}^\infty$ Laplace functional identity for aggregate LoS-only
interference: for any vehicle location $x_k \in \mathbb{R}^2$, guard radius $r_k \ge 0$, and
$s \ge 0$, the expected negative exponential of `ennrealAggregateInterference` reduces via
Tonelli, planar translation invariance, and polar coordinates to
$\mathrm{expNeg}\!\left(\gamma \lambda_u \mathrm{p_a} \int_{r_k}^\infty
\mathrm{interferenceLaplaceIntegrand}(x)\,\mathrm{d}x\right)$. -/
theorem lintegral_expNeg_ennrealAggregateInterference_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ((ℝ × ℝ) × InterfererMark)}
    {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamU pa Pt Gy : ℝ}
    (hγ : 0 ≤ γ) (hlamU : 0 ≤ lamU) (hpa : 0 ≤ pa) (hPt : 0 ≤ Pt) (hGy : 0 ≤ Gy)
    (α κf : ℝ) (xk : ℝ × ℝ) {rk s : ℝ} (hrk : 0 ≤ rk) (hs : 0 ≤ s)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      ((ENNReal.ofReal (effectiveInterfererDensity γ lamU pa) •
        (volume : Measure (ℝ × ℝ))).prod interfererMarkLaw)) :
    ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal s *
        ennrealAggregateInterference M a b H Pt Gy α κf xk rk ω) : ℝ≥0∞) ∂P =
      (ENNReal.expNeg (ENNReal.ofReal (γ * lamU * pa) *
        ∫⁻ x in Ici rk,
          ENNReal.ofReal (interferenceLaplaceIntegrand a b H Pt Gy α κf s x) ∂volume) : ℝ≥0∞) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hslice := measurable_ennrealInterfererResponse_slice a b H Pt Gy α κf (xk, rk)
  simp_rw [ennrealAggregateInterference_def]
  rw [hM.lintegral_expNeg_ennrealShotNoise hslice (ENNReal.ofReal s)]
  congr 1; congr 1
  let ψ : ℝ → ℝ → ℝ := fun r h ↦ 1 - Real.exp (-(s * interfererSignalFactor Pt Gy α κf H r) * h)
  have hψ_meas : Measurable (Function.uncurry ψ) :=
    measurable_const.sub (Real.continuous_exp.measurable.comp
      ((measurable_const.mul ((measurable_interfererSignalFactor_dist Pt Gy α κf H).comp
        measurable_fst)).neg.mul measurable_snd))
  have hψ_nn : ∀ r {h : ℝ}, 0 ≤ h → 0 ≤ ψ r h := fun r h hh ↦ by
    have hc := mul_nonneg hs (interfererSignalFactor_nonneg hPt hGy α κf H r)
    have hle : -(s * interfererSignalFactor Pt Gy α κf H r) * h ≤ 0 := by nlinarith
    linarith [Real.exp_le_one_iff.mpr hle]
  have hψ_int (r : ℝ) : Integrable (ψ r) (expMeasure 1) := by
    have hc := mul_nonneg hs (interfererSignalFactor_nonneg hPt hGy α κf H r)
    exact (integrable_const 1).sub
      ((TauCeti.Probability.integrable_exp_mul_expMeasure_iff one_pos).mpr (by linarith))
  have hK_congr (q : (ℝ × ℝ) × InterfererMark) :
      1 - (ENNReal.expNeg (ENNReal.ofReal s *
          ennrealInterfererResponse a b H Pt Gy α κf q (xk, rk)) : ℝ≥0∞) =
        if rk < euclidDist2D q.1 xk ∧
            (q.2.2 : ℝ) ≤ losProb a b (euclidDist2D q.1 xk) H ∧ 0 ≤ q.2.1
          then ENNReal.ofReal (ψ (euclidDist2D q.1 xk) q.2.1) else 0 := by
    by_cases hcond : rk < euclidDist2D q.1 xk ∧
        (q.2.2 : ℝ) ≤ losProb a b (euclidDist2D q.1 xk) H ∧ 0 ≤ q.2.1
    · rcases hcond with ⟨hr, hu, hh⟩
      have hsig_nn := interfererSignalFactor_nonneg hPt hGy α κf H (euclidDist2D q.1 xk)
      simp only [hr, hu, hh, and_self, ↓reduceIte, ennrealInterfererResponse_def,
        interfererResponse_def, ← ENNReal.ofReal_mul hs,
        coe_expNeg_ofReal (mul_nonneg hs (mul_nonneg hh hsig_nn)),
        ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ (Real.exp_nonneg _), ψ]
      congr 2; ring_nf
    · simp [ennrealInterfererResponse_def, interfererResponse_def, hcond, ENNReal.expNeg_zero]
  simp_rw [hK_congr]
  rw [lintegral_marked_radial_eq ha b H hγ hlamU hpa xk hrk hψ_meas hψ_nn hψ_int]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ici fun x _ ↦ ?_
  set c := s * interfererSignalFactor Pt Gy α κf H x
  have hc : 0 ≤ c := mul_nonneg hs (interfererSignalFactor_nonneg hPt hGy α κf H x)
  have hint_exp : Integrable (fun h : ℝ ↦ Real.exp (-c * h)) (expMeasure 1) :=
    (TauCeti.Probability.integrable_exp_mul_expMeasure_iff one_pos).mpr (by linarith)
  have hψ_eval : ∫ h, ψ x h ∂expMeasure 1 = c / (1 + c) := by
    dsimp only [ψ]
    rw [integral_sub (integrable_const 1) hint_exp, integral_const, probReal_univ, one_smul,
      integral_exp_neg_mul_expMeasure_one hc]
    have hden : 1 + c ≠ 0 := by linarith
    field_simp [hden]; ring
  rw [hψ_eval]
  congr 1
  rw [interferenceLaplaceIntegrand_def]
  dsimp only [c]; rw [interfererSignalFactor_def]; ring

private lemma lintegral_ennrealInterfererResponse_eq
    {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamU pa Pt Gy : ℝ}
    (hγ : 0 ≤ γ) (hlamU : 0 ≤ lamU) (hpa : 0 ≤ pa) (hPt : 0 ≤ Pt) (hGy : 0 ≤ Gy)
    (α κf : ℝ) (xk : ℝ × ℝ) {rk : ℝ} (hrk : 0 ≤ rk) :
    ∫⁻ q, ennrealInterfererResponse a b H Pt Gy α κf q (xk, rk)
      ∂((ENNReal.ofReal (effectiveInterfererDensity γ lamU pa) •
        (volume : Measure (ℝ × ℝ))).prod interfererMarkLaw) =
      ENNReal.ofReal (γ * lamU * pa) *
        ∫⁻ x in Ici rk,
          ENNReal.ofReal
            (interfererSignalFactor Pt Gy α κf H x * losProb a b x H * x) ∂volume := by
  let ψ : ℝ → ℝ → ℝ := fun r h ↦ h * interfererSignalFactor Pt Gy α κf H r
  have hψ_meas : Measurable (Function.uncurry ψ) :=
    measurable_snd.mul ((measurable_interfererSignalFactor_dist Pt Gy α κf H).comp measurable_fst)
  have hψ_nn : ∀ r {h : ℝ}, 0 ≤ h → 0 ≤ ψ r h := fun r _ hh ↦
    mul_nonneg hh (interfererSignalFactor_nonneg hPt hGy α κf H r)
  have hψ_int (r : ℝ) : Integrable (ψ r) (expMeasure 1) := by
    have hid : Integrable (fun h : ℝ ↦ h) (expMeasure 1) := by
      simpa using TauCeti.Probability.integrable_pow_expMeasure one_pos 1
    exact hid.mul_const _
  have hK_congr (q : (ℝ × ℝ) × InterfererMark) :
      ennrealInterfererResponse a b H Pt Gy α κf q (xk, rk) =
        if rk < euclidDist2D q.1 xk ∧
            (q.2.2 : ℝ) ≤ losProb a b (euclidDist2D q.1 xk) H ∧ 0 ≤ q.2.1
          then ENNReal.ofReal (ψ (euclidDist2D q.1 xk) q.2.1) else 0 := by
    by_cases hcond : rk < euclidDist2D q.1 xk ∧
        (q.2.2 : ℝ) ≤ losProb a b (euclidDist2D q.1 xk) H ∧ 0 ≤ q.2.1 <;>
      simp [ennrealInterfererResponse_def, interfererResponse_def, hcond, ψ]
  simp_rw [hK_congr]
  rw [lintegral_marked_radial_eq ha b H hγ hlamU hpa xk hrk hψ_meas hψ_nn hψ_int]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ici fun x _ ↦ ?_
  have hψ_eval : ∫ h, ψ x h ∂expMeasure 1 = interfererSignalFactor Pt Gy α κf H x := by
    dsimp only [ψ]
    rw [integral_mul_const, TauCeti.Probability.integral_id_expMeasure one_pos, inv_one, one_mul]
  rw [hψ_eval]

/-- Real-valued stochastic shot-noise Laplace transform for aggregate LoS-only interference:
under $a \ge 0$, $H > 0$, $\gamma, \lambda_u, \mathrm{p_a}, P_{\mathrm{t}}, G_{\mathbf{y}},
r_k \ge 0$, and improper-integral decay ($\kappa_f > 0$ or $\kappa_f \ge 0 \wedge \alpha > 2$),
`ennrealAggregateInterference` is $P$-almost surely finite, `aggregateInterference` is
$P$-integrable and agrees $P$-almost surely with `(ennrealAggregateInterference).toReal`, and
$\mathbb{E}_P[\exp(-s\, I_k)] = \mathcal{L}_{I_k}(s)$ for all $s \ge 0$. -/
theorem laplace_aggregateInterference_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ((ℝ × ℝ) × InterfererMark)}
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H γ lamU pa Pt Gy α κf : ℝ}
    (hH : 0 < H) (hγ : 0 ≤ γ) (hlamU : 0 ≤ lamU) (hpa : 0 ≤ pa)
    (hPt : 0 ≤ Pt) (hGy : 0 ≤ Gy) (xk : ℝ × ℝ) {rk : ℝ} (hrk : 0 ≤ rk)
    (hdecay : 0 < κf ∨ (0 ≤ κf ∧ 2 < α))
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      ((ENNReal.ofReal (effectiveInterfererDensity γ lamU pa) •
        (volume : Measure (ℝ × ℝ))).prod interfererMarkLaw)) :
    (∀ᵐ ω ∂P, ennrealAggregateInterference M a b H Pt Gy α κf xk rk ω < ∞) ∧
      Integrable (fun ω ↦ aggregateInterference M a b H Pt Gy α κf xk rk ω) P ∧
      ((fun ω ↦ aggregateInterference M a b H Pt Gy α κf xk rk ω) =ᵐ[P]
        fun ω ↦ (ennrealAggregateInterference M a b H Pt Gy α κf xk rk ω).toReal) ∧
      ∀ ⦃s : ℝ⦄, 0 ≤ s →
        ∫ ω, Real.exp (-s * aggregateInterference M a b H Pt Gy α κf xk rk ω) ∂P =
          interferenceLaplaceTransform a b H γ lamU pa Pt Gy α κf rk s := by
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  let Λm := (ENNReal.ofReal (effectiveInterfererDensity γ lamU pa) •
    (volume : Measure (ℝ × ℝ))).prod interfererMarkLaw
  have hm_real := measurable_interfererResponse_slice a b H Pt Gy α κf (xk, rk)
  have hm_enn := measurable_ennrealInterfererResponse_slice a b H Pt Gy α κf (xk, rk)
  have hdom_int := integrableOn_interfererSignalFactor_mul_id ha b hH hPt hGy hrk hdecay
  have hdom_lt_top : ∫⁻ x in Ici rk,
      ENNReal.ofReal
        (interfererSignalFactor Pt Gy α κf H x * losProb a b x H * x) ∂volume < ∞ := by
    have hae_nn : 0 ≤ᵐ[volume.restrict (Ici rk)] fun x : ℝ ↦
        interfererSignalFactor Pt Gy α κf H x * losProb a b x H * x :=
      ae_restrict_of_forall_mem measurableSet_Ici fun x hx ↦
        mul_nonneg (mul_nonneg (interfererSignalFactor_nonneg hPt hGy α κf H x)
          (losProb_pos ha b x H).le) (hrk.trans hx)
    rw [← ofReal_integral_eq_lintegral_ofReal hdom_int hae_nn]
    exact ENNReal.ofReal_lt_top
  have hΛ_lt_top : ∫⁻ q, ennrealInterfererResponse a b H Pt Gy α κf q (xk, rk) ∂Λm < ∞ := by
    rw [lintegral_ennrealInterfererResponse_eq ha b H hγ hlamU hpa hPt hGy α κf xk hrk]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdom_lt_top
  have hint_Λ : Integrable (fun q ↦ interfererResponse a b H Pt Gy α κf q (xk, rk)) Λm := by
    refine ⟨hm_real.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hcongr : (fun q ↦ ENNReal.ofReal ‖interfererResponse a b H Pt Gy α κf q (xk, rk)‖) =
        fun q ↦ ennrealInterfererResponse a b H Pt Gy α κf q (xk, rk) := by
      ext q
      rw [Real.norm_eq_abs, abs_of_nonneg (interfererResponse_nonneg hPt hGy a b H α κf q _),
        ennrealInterfererResponse_def]
    rwa [hcongr]
  have hae_fin : ∀ᵐ ω ∂P, ennrealAggregateInterference M a b H Pt Gy α κf xk rk ω < ∞ := by
    have hmean : ∫⁻ ω, ennrealAggregateInterference M a b H Pt Gy α κf xk rk ω ∂P < ∞ := by
      simp_rw [ennrealAggregateInterference_def]
      rw [hM.lintegral_ennrealShotNoise hm_enn]
      exact hΛ_lt_top
    exact ae_lt_top (ProbabilityTheory.measurable_ennrealShotNoise hM.measurable hm_enn) hmean.ne
  have hint_P : Integrable (fun ω ↦ aggregateInterference M a b H Pt Gy α κf xk rk ω) P :=
    hM.integrable_shotNoise hm_real hint_Λ
  have hae_toReal : (fun ω ↦ aggregateInterference M a b H Pt Gy α κf xk rk ω) =ᵐ[P]
      fun ω ↦ (ennrealAggregateInterference M a b H Pt Gy α κf xk rk ω).toReal := by
    filter_upwards [hM.ae_integrable_shotNoise_slice hm_real hint_Λ] with ω _
    rw [aggregateInterference_def, ProbabilityTheory.shotNoise_def,
      integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun q ↦ interfererResponse_nonneg hPt hGy a b H α κf q _)
        hm_real.aestronglyMeasurable,
      ennrealAggregateInterference_def, ProbabilityTheory.ennrealShotNoise_def]
    simp_rw [ennrealInterfererResponse_def]
  refine ⟨hae_fin, hint_P, hae_toReal, fun s hs ↦ ?_⟩
  have hlap_enn := lintegral_expNeg_ennrealAggregateInterference_eq ha b H hγ hlamU hpa
    hPt hGy α κf xk hrk hs hM
  have hint_lap := integrableOn_interferenceLaplaceIntegrand ha b hH hPt hGy hrk hs hdecay
  have hae_lap_nn : 0 ≤ᵐ[volume.restrict (Ici rk)]
      interferenceLaplaceIntegrand a b H Pt Gy α κf s := by
    refine ae_restrict_of_forall_mem measurableSet_Ici fun x hx ↦ ?_
    rw [interferenceLaplaceIntegrand_def]
    have hx0 : 0 ≤ x := hrk.trans hx
    have hd : 0 < slantDist x H := slantDist_pos_of_pos_right x hH
    have hdα : 0 ≤ slantDist x H ^ (-α) := (Real.rpow_pos_of_pos hd _).le
    have hexp : 0 ≤ Real.exp (-κf * slantDist x H) := (Real.exp_pos _).le
    have hlos : 0 ≤ losProb a b x H := (losProb_pos ha b x H).le
    positivity
  have hint_lap_nn : 0 ≤ ∫ x in Ici rk, interferenceLaplaceIntegrand a b H Pt Gy α κf s x :=
    integral_nonneg_of_ae hae_lap_nn
  have hcoeff_nn : 0 ≤ γ * lamU * pa := mul_nonneg (mul_nonneg hγ hlamU) hpa
  have hrhs_eq : (ENNReal.expNeg (ENNReal.ofReal (γ * lamU * pa) *
      ∫⁻ x in Ici rk,
        ENNReal.ofReal (interferenceLaplaceIntegrand a b H Pt Gy α κf s x) ∂volume) : ℝ≥0∞) =
      ENNReal.ofReal (interferenceLaplaceTransform a b H γ lamU pa Pt Gy α κf rk s) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_lap hae_lap_nn,
      ← ENNReal.ofReal_mul hcoeff_nn, coe_expNeg_ofReal (mul_nonneg hcoeff_nn hint_lap_nn),
      interferenceLaplaceTransform_def, neg_mul]
  have hae_exp : (fun ω ↦ (ENNReal.expNeg (ENNReal.ofReal s *
        ennrealAggregateInterference M a b H Pt Gy α κf xk rk ω) : ℝ≥0∞)) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal
        (Real.exp (-s * aggregateInterference M a b H Pt Gy α κf xk rk ω)) := by
    filter_upwards [hae_fin, hae_toReal] with ω hfin hto
    have hI_nn : 0 ≤ aggregateInterference M a b H Pt Gy α κf xk rk ω := by
      rw [hto]; exact ENNReal.toReal_nonneg
    have h_enn : ennrealAggregateInterference M a b H Pt Gy α κf xk rk ω =
        ENNReal.ofReal (aggregateInterference M a b H Pt Gy α κf xk rk ω) := by
      rw [hto, ENNReal.ofReal_toReal hfin.ne]
    rw [h_enn, ← ENNReal.ofReal_mul hs, coe_expNeg_ofReal (mul_nonneg hs hI_nn), neg_mul]
  have hexp_int : Integrable
      (fun ω ↦ Real.exp (-s * aggregateInterference M a b H Pt Gy α κf xk rk ω)) P := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Real.continuous_exp.comp_aestronglyMeasurable (hint_P.1.const_mul (-s))) ?_
    filter_upwards [hae_toReal] with ω hto
    have hI_nn : 0 ≤ aggregateInterference M a b H Pt Gy α κf xk rk ω := by
      rw [hto]; exact ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith
  have hlhs_eq : ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal s *
        ennrealAggregateInterference M a b H Pt Gy α κf xk rk ω) : ℝ≥0∞) ∂P =
      ENNReal.ofReal
        (∫ ω, Real.exp (-s * aggregateInterference M a b H Pt Gy α κf xk rk ω) ∂P) := by
    rw [lintegral_congr_ae hae_exp,
      ← ofReal_integral_eq_lintegral_ofReal hexp_int
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  rw [hlhs_eq, hrhs_eq] at hlap_enn
  have hlhs_nn : 0 ≤ ∫ ω, Real.exp (-s * aggregateInterference M a b H Pt Gy α κf xk rk ω) ∂P :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hrhs_nn : 0 ≤ interferenceLaplaceTransform a b H γ lamU pa Pt Gy α κf rk s :=
    (interferenceLaplaceTransform_mem_Ioc ha hH hγ hlamU hpa hPt hGy hrk hs).1.le
  have hto := congrArg ENNReal.toReal hlap_enn
  rwa [ENNReal.toReal_ofReal hlhs_nn, ENNReal.toReal_ofReal hrhs_nn] at hto

/-- Canonical non-vacuous stochastic inhabitation of the LoS-only aggregate interference process
via `Measure.poissonLaw` on any nonnegative parameter regime with improper-integral decay
($\kappa_f > 0$ or $\kappa_f \ge 0 \wedge \alpha > 2$). -/
theorem exists_aggregateInterference_realization
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H γ lamU pa Pt Gy α κf : ℝ}
    (hH : 0 < H) (hγ : 0 ≤ γ) (hlamU : 0 ≤ lamU) (hpa : 0 ≤ pa)
    (hPt : 0 ≤ Pt) (hGy : 0 ≤ Gy) (xk : ℝ × ℝ) {rk : ℝ} (hrk : 0 ≤ rk)
    (hdecay : 0 < κf ∨ (0 ≤ κf ∧ 2 < α)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (M : Ω → Measure ((ℝ × ℝ) × InterfererMark)),
      IsProbabilityMeasure P ∧
        TauCeti.Probability.IsPoissonRandomMeasure P M
          ((ENNReal.ofReal (effectiveInterfererDensity γ lamU pa) •
            (volume : Measure (ℝ × ℝ))).prod interfererMarkLaw) ∧
        (∀ᵐ ω ∂P, ennrealAggregateInterference M a b H Pt Gy α κf xk rk ω < ∞) ∧
        Integrable (fun ω ↦ aggregateInterference M a b H Pt Gy α κf xk rk ω) P ∧
        (∀ ⦃s : ℝ⦄, 0 ≤ s →
          ∫ ω, Real.exp (-s * aggregateInterference M a b H Pt Gy α κf xk rk ω) ∂P =
            interferenceLaplaceTransform a b H γ lamU pa Pt Gy α κf rk s) := by
  let Λs : Measure (ℝ × ℝ) :=
    ENNReal.ofReal (effectiveInterfererDensity γ lamU pa) • (volume : Measure (ℝ × ℝ))
  have : SigmaFinite Λs := sigmaFinite_ofReal_smul_volume2D _
  let Λm : Measure ((ℝ × ℝ) × InterfererMark) := Λs.prod interfererMarkLaw
  let P₀ : Measure (Measure ((ℝ × ℝ) × InterfererMark)) := Λm.poissonLaw
  have hP₀ : TauCeti.Probability.IsPoissonRandomMeasure P₀ id Λm :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λm
  obtain ⟨hfin, hint, _, hlap⟩ :=
    laplace_aggregateInterference_eq ha b hH hγ hlamU hpa hPt hGy xk hrk hdecay hP₀
  exact ⟨Measure ((ℝ × ℝ) × InterfererMark), inferInstance, P₀, id,
    inferInstance, hP₀, hfin, hint, hlap⟩

end Papers.arxiv_2606_28940
