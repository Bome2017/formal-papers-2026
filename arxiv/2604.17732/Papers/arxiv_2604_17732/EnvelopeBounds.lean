module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michael Grabchak, "Exact Simulation from Tempered Stable Distributions with Infinite
Variation ($\alpha\ge1$)", arXiv:2604.17732 (v1), https://arxiv.org/abs/2604.17732v1.
Original paper copyright (c) 2026 Michael Grabchak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv_2604_17732/README.md.
-/

public import Papers.arxiv_2604_17732.EnvelopeCalculus
public import Papers.arxiv_2604_17732.HalfNormalMixture
public import Papers.arxiv_2604_17732.StableJointLaw

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bivariate Tempered Stable Envelope Bounds and Rejection Constant

This module formalizes the bivariate tempered stable joint density $g^*(x, \theta)$, the
piecewise stable / shifted-half-normal rejection envelopes of Theorems 1 and 2, the bivariate
mixture proposal density $h(x, \theta)$ and rejection constant $K$ of Corollary 1, the small-$\ell$
divergence $C_1 \to \infty$ as $\ell \to 0^+$, and the numerical aggregation refinement benchmark
from Sections 2, 3, and 5 of Michael Grabchak, *Exact Simulation from Tempered Stable
Distributions with Infinite Variation ($\alpha \ge 1$)*, `arXiv:2604.17732v1`:

1. **Tempered stable joint density and measure**: `tsJointPDFReal` ($g^*(x, \theta) = C e^{x/\ell}
   f^*(x, \theta)$) and `tsJointMeasure` on $\mathbb{R} \times \mathbb{R}$, with first marginal
   `tsLeftMeasure α ℓ 1`.
2. **Envelope parameters and constants**: `modeStar`, `modeSharp`, `modeTheta`, `precisionXi`,
   `envConst1` ($C_1$), and `envConst2` ($C_2$), together with the monotonicity bounds
   $m_\epsilon(\theta) \le m_\epsilon^* \le m_\epsilon^\sharp$ for $\alpha \in (1, 2)$ and
   $m_\epsilon(\theta) \le m_\epsilon^\sharp$ for $\alpha = 1$.
3. **Piecewise rejection envelopes**:
   - On $(-\infty, m_\epsilon^\sharp]$, $g^*(x, \theta) \le C_1 f^*(x, \theta)$.
   - On $[m_\epsilon^\sharp, \infty)$, $g^*(x, \theta)$ is bounded by $C_2$ times the conditional
     shifted half-normal density with mode $m_\epsilon(\theta)$ and precision $\xi_\epsilon(\theta)$
     for both $\alpha \in (1, 2)$ and $\alpha = 1$.
4. **Bivariate mixture proposal and global bound**: `proposalH1PDFReal`, `proposalH2PDFReal`,
   `proposalHPDFReal`, `proposalHMeasure`, `rejectionConstK`, the identification of
   `proposalH2PDFReal` with `halfNormalMixturePDFReal`, and the global pointwise bound
   $g^*(x, \theta) \le K h(x, \theta)$ with $K \ge 1$.
5. **Small-$\ell$ divergence and aggregation benchmark**: $C_1 \to \infty$ as $\ell \to 0^+$, and
   for $(\alpha, \ell, \varepsilon, p_1, p_2) = (3/2, 3/10, 19/20, 1/2, 1/2)$, $K(0.3) > 200$ while
   $2 K(2^{2/3} \cdot 0.3) < 42$.

## Main declarations

- `tsJointPDFReal`, `tsJointPDFReal_def`, `tsJointMeasure`, `tsJointMeasure_def`,
  `tsJointPDFReal_nonneg`, `measurable_tsJointPDFReal`,
  `integral_tsJointPDFReal_snd_of_ne_zero`, `integral_tsJointPDFReal_snd_one`,
  `integrable_tsJointPDFReal`, `integral_tsJointPDFReal`, `isProbabilityMeasure_tsJointMeasure`,
  `tsJointMeasure_map_fst_eq_tsLeftMeasure`.
- `modeStar`, `modeSharp`, `modeTheta`, `precisionXi`, `envConst1`, `envConst2`.
- `modeTheta_pi_div_two_eq_modeStar`, `modeTheta_le_modeStar`, `modeTheta_le_modeSharp`,
  `modeTheta_one_le_modeSharp`.
- `tsJointPDFReal_le_envConst1_mul_stableJointPDFReal`, `tsJointPDFReal_le_halfNormal_of_gt_one`,
  `envConst1_one_eq`, `tsJointPDFReal_one_le_halfNormal`.
- `proposalH1PDFReal`, `proposalH2PDFReal`, `proposalHPDFReal`, `proposalHMeasure`,
  `rejectionConstK`, `proposalH2PDFReal_eq_halfNormalMixturePDFReal`, `integral_proposalH2PDFReal`,
  `integral_proposalHPDFReal`, `isProbabilityMeasure_proposalHMeasure`,
  `tsJointPDFReal_le_rejectionConstK_mul_proposalHPDFReal`, `one_le_rejectionConstK`.
- `tendsto_envConst1_atTop_nhdsGT_zero`, `aggregation_refinement_benchmark`.

## Source correspondence

- `SimInfVar.tex`:
  - Eq. (`\label{eq: temp stable joint pdf}`, lines 142--144 & 274--277): `tsJointPDFReal`,
    `tsJointMeasure`, `tsJointMeasure_map_fst_eq_tsLeftMeasure`.
  - Lemma 1 Part 2 (`\label{lemma: V prop}`, line 182): `modeTheta_pi_div_two_eq_modeStar`,
    `modeTheta_le_modeStar`, `modeTheta_le_modeSharp`.
  - Theorem 1 (`\label{thrm: main}`, lines 147--173 & 224--250): `modeStar`, `modeSharp`,
    `modeTheta`, `precisionXi`, `envConst1`, `envConst2`,
    `tsJointPDFReal_le_envConst1_mul_stableJointPDFReal`,
    `tsJointPDFReal_le_halfNormal_of_gt_one`.
  - Theorem 2 (`\label{thrm: main a1}`, lines 280--306 & 329--338) and Remark 3
    (`\label{remark: alpha1 notation}`, lines 308--310): `modeTheta_one_le_modeSharp`,
    `envConst1_one_eq`, `tsJointPDFReal_one_le_halfNormal`.
  - Corollary 1 (`\label{eq: main bound}`, lines 344--364):
    `proposalH1PDFReal`, `proposalH2PDFReal`, `proposalHPDFReal`, `proposalHMeasure`,
    `rejectionConstK`, `proposalH2PDFReal_eq_halfNormalMixturePDFReal`,
    `tsJointPDFReal_le_rejectionConstK_mul_proposalHPDFReal`, `one_le_rejectionConstK`.
  - Section 5 (`\label{sec: ref}`, lines 496 & 504): `tendsto_envConst1_atTop_nhdsGT_zero`,
    `aggregation_refinement_benchmark`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_17732

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Tempered Stable Joint Density and Measure -/

section TemperedStableJoint

/-- Bivariate joint density $g^*(x, \theta) = C e^{x/\ell} f^*(x, \theta)$ on
$\mathbb{R} \times \mathbb{R}$ for the infinite-variation fully left-skewed tempered stable
distribution ($\alpha \in [1, 2)$, $\ell > 0$), returning $0$ when $\ell \le 0$. -/
def tsJointPDFReal (α ℓ x θ : ℝ) : ℝ :=
  if 0 < ℓ then tsNormConst α ℓ 1 * Real.exp (x / ℓ) * stableJointPDFReal α x θ else 0

/-- Definitional unfolding of `tsJointPDFReal`. -/
theorem tsJointPDFReal_def (α ℓ x θ : ℝ) :
    tsJointPDFReal α ℓ x θ =
      if 0 < ℓ then tsNormConst α ℓ 1 * Real.exp (x / ℓ) * stableJointPDFReal α x θ else 0 := by
  unfold tsJointPDFReal; rfl

/-- Evaluation of `tsJointPDFReal` for positive tempering scale $\ell > 0$. -/
@[simp, grind =]
theorem tsJointPDFReal_of_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (α x θ : ℝ) :
    tsJointPDFReal α ℓ x θ = tsNormConst α ℓ 1 * Real.exp (x / ℓ) * stableJointPDFReal α x θ := by
  rw [tsJointPDFReal_def, ite_eq_left hℓ]

/-- Evaluation of `tsJointPDFReal` for nonpositive tempering scale $\ell \le 0$. -/
@[simp, grind =]
theorem tsJointPDFReal_of_nonpos {ℓ : ℝ} (hℓ : ℓ ≤ 0) (α x θ : ℝ) :
    tsJointPDFReal α ℓ x θ = 0 := by
  rw [tsJointPDFReal_def, ite_eq_right (not_lt.mpr hℓ)]

/-- Bivariate tempered stable probability measure on $\mathbb{R} \times \mathbb{R}$ with product
Lebesgue density `tsJointPDFReal α ℓ`. -/
def tsJointMeasure (α ℓ : ℝ) : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (tsJointPDFReal α ℓ p.1 p.2))

/-- Definitional unfolding of `tsJointMeasure`. -/
theorem tsJointMeasure_def (α ℓ : ℝ) :
    tsJointMeasure α ℓ =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (tsJointPDFReal α ℓ p.1 p.2)) := by
  unfold tsJointMeasure; rfl

/-- Nonnegativity of `tsJointPDFReal` everywhere on $\mathbb{R} \times \mathbb{R}$. -/
theorem tsJointPDFReal_nonneg (α ℓ x θ : ℝ) : 0 ≤ tsJointPDFReal α ℓ x θ := by
  by_cases hℓ : 0 < ℓ
  · rw [tsJointPDFReal_of_pos hℓ]
    exact mul_nonneg (mul_nonneg (tsNormConst_pos α ℓ 1).le (Real.exp_pos _).le)
      (stableJointPDFReal_nonneg α x θ)
  · rw [tsJointPDFReal_of_nonpos (not_lt.mp hℓ)]

/-- Joint Borel measurability of `tsJointPDFReal α ℓ` on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem measurable_tsJointPDFReal (α ℓ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ tsJointPDFReal α ℓ p.1 p.2) := by
  by_cases hℓ : 0 < ℓ
  · have heq : (fun p : ℝ × ℝ ↦ tsJointPDFReal α ℓ p.1 p.2) =
        fun p ↦ tsNormConst α ℓ 1 * Real.exp (p.1 / ℓ) * stableJointPDFReal α p.1 p.2 := by
      funext p; exact tsJointPDFReal_of_pos hℓ α p.1 p.2
    rw [heq]; fun_prop
  · have heq : (fun p : ℝ × ℝ ↦ tsJointPDFReal α ℓ p.1 p.2) = 0 := by
      funext p; exact tsJointPDFReal_of_nonpos (not_lt.mp hℓ) α p.1 p.2
    rw [heq]; exact measurable_const

/-- Integrating `tsJointPDFReal α ℓ x θ` over $\theta$ recovers `tsLeftPDFReal α ℓ 1 x` for
$\alpha \in (1, 2)$, $\ell > 0$, and $x \ne 0$. -/
theorem integral_tsJointPDFReal_snd_of_ne_zero {α ℓ x : ℝ} (hα : α ∈ Ioo 1 2) (hℓ : 0 < ℓ)
    (hx : x ≠ 0) :
    ∫ θ, tsJointPDFReal α ℓ x θ = tsLeftPDFReal α ℓ 1 x := by
  simp_rw [tsJointPDFReal_of_pos hℓ]
  rw [integral_const_mul, integral_stableJointPDFReal_snd_of_ne_zero hα hx,
    tsLeftPDFReal_of_pos hℓ]

/-- Integrating `tsJointPDFReal 1 ℓ x θ` over $\theta$ recovers `tsLeftPDFReal 1 ℓ 1 x` for
$\ell > 0$ and all $x \in \mathbb{R}$. -/
theorem integral_tsJointPDFReal_snd_one {ℓ : ℝ} (hℓ : 0 < ℓ) (x : ℝ) :
    ∫ θ, tsJointPDFReal 1 ℓ x θ = tsLeftPDFReal 1 ℓ 1 x := by
  simp_rw [tsJointPDFReal_of_pos hℓ]
  rw [integral_const_mul, integral_stableJointPDFReal_snd_one x, tsLeftPDFReal_of_pos hℓ]

/-- Product-Lebesgue integrability of `tsJointPDFReal α ℓ` on $\mathbb{R} \times \mathbb{R}$ for
$\alpha \in [1, 2)$ and $\ell > 0$. -/
theorem integrable_tsJointPDFReal {α ℓ : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ) :
    Integrable (fun p : ℝ × ℝ ↦ tsJointPDFReal α ℓ p.1 p.2) := by
  rw [Measure.volume_eq_prod,
    integrable_prod_iff (measurable_tsJointPDFReal α ℓ).aestronglyMeasurable]
  have hst := (integrable_prod_iff (measurable_stableJointPDFReal α).aestronglyMeasurable).mp
    ((Measure.volume_eq_prod (α := ℝ) (β := ℝ)) ▸ integrable_stableJointPDFReal α)
  refine ⟨?_, (integrable_tsLeftPDFReal α ℓ 1).congr ?_⟩
  · filter_upwards [hst.1] with x hx
    simp_rw [tsJointPDFReal_of_pos hℓ]
    exact hx.const_mul _
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    rw [integral_congr_ae (ae_of_all _ fun θ ↦ Real.norm_of_nonneg (tsJointPDFReal_nonneg α ℓ x θ))]
    rcases eq_or_lt_of_le hα.1 with rfl | hgt
    · exact (integral_tsJointPDFReal_snd_one hℓ x).symm
    · exact (integral_tsJointPDFReal_snd_of_ne_zero ⟨hgt, hα.2⟩ hℓ hx).symm

private lemma integrable_tsJointPDFReal_prod {α ℓ : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ) :
    Integrable (fun p : ℝ × ℝ ↦ tsJointPDFReal α ℓ p.1 p.2) (volume.prod volume) :=
  (Measure.volume_eq_prod (α := ℝ) (β := ℝ)) ▸ integrable_tsJointPDFReal hα hℓ

/-- Total integral of `tsJointPDFReal α ℓ` over $\mathbb{R} \times \mathbb{R}$ equals $1$ for
$\alpha \in [1, 2)$ and $\ell > 0$. -/
theorem integral_tsJointPDFReal {α ℓ : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ) :
    ∫ p : ℝ × ℝ, tsJointPDFReal α ℓ p.1 p.2 = 1 := by
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ (integrable_tsJointPDFReal_prod hα hℓ)]
  have hα' : α ∈ Ioo 0 2 := ⟨zero_lt_one.trans_le hα.1, hα.2⟩
  rcases eq_or_lt_of_le hα.1 with rfl | hgt
  · simp_rw [integral_tsJointPDFReal_snd_one hℓ]; exact integral_tsLeftPDFReal hα' hℓ one_pos
  · rw [integral_congr_ae (Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))
      fun x hx ↦ integral_tsJointPDFReal_snd_of_ne_zero ⟨hgt, hα.2⟩ hℓ hx)]
    exact integral_tsLeftPDFReal hα' hℓ one_pos

/-- For $\alpha \in [1, 2)$ and $\ell > 0$, `tsJointMeasure α ℓ` is a probability measure on
$\mathbb{R} \times \mathbb{R}$. -/
theorem isProbabilityMeasure_tsJointMeasure {α ℓ : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ) :
    IsProbabilityMeasure (tsJointMeasure α ℓ) :=
  ⟨by rw [tsJointMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_tsJointPDFReal_prod hα hℓ)
      (ae_of_all _ fun p ↦ tsJointPDFReal_nonneg α ℓ p.1 p.2),
    ← Measure.volume_eq_prod, integral_tsJointPDFReal hα hℓ, ENNReal.ofReal_one]⟩

/-- The first marginal of `tsJointMeasure α ℓ` is `tsLeftMeasure α ℓ 1` for $\alpha \in [1, 2)$
and $\ell > 0$. -/
theorem tsJointMeasure_map_fst_eq_tsLeftMeasure {α ℓ : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ) :
    (tsJointMeasure α ℓ).map Prod.fst = tsLeftMeasure α ℓ 1 := by
  rw [tsJointMeasure_def, tsLeftMeasure_def]
  ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_tsJointPDFReal_prod hα hℓ).integrableOn
      (ae_of_all _ fun p ↦ tsJointPDFReal_nonneg α ℓ p.1 p.2),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_tsLeftPDFReal α ℓ 1).integrableOn
      (ae_of_all _ (tsLeftPDFReal_nonneg α ℓ 1)),
    ← integral_indicator (measurable_fst hs),
    MeasureTheory.integral_prod _ ((integrable_tsJointPDFReal_prod hα hℓ).indicator
      (measurable_fst hs)),
    ← integral_indicator hs]
  congr 1
  simp_rw [show ∀ x : ℝ, (∫ θ, (Prod.fst ⁻¹' s).indicator (fun p ↦ tsJointPDFReal α ℓ p.1 p.2)
      (x, θ)) = s.indicator (fun x ↦ ∫ θ, tsJointPDFReal α ℓ x θ) x from fun x ↦ by
    by_cases hx : x ∈ s <;> simp [hx]]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
  by_cases hxs : x ∈ s
  · simp only [indicator_of_mem hxs]
    rcases eq_or_lt_of_le hα.1 with rfl | hgt
    · exact integral_tsJointPDFReal_snd_one hℓ x
    · exact integral_tsJointPDFReal_snd_of_ne_zero ⟨hgt, hα.2⟩ hℓ hx
  · simp [hxs]

end TemperedStableJoint

/-! ### 2. Envelope Mode, Precision, and Constant Definitions -/

section EnvelopeDefinitions

/-- Right-endpoint mode
$m_\epsilon^* = (\ell \epsilon)^{-(\alpha - 1)} \alpha / |\cos(\pi \alpha / 2)|$ for
$\alpha \in (1, 2)$. -/
def modeStar (α ℓ ε : ℝ) : ℝ :=
  (ℓ * ε) ^ (-(α - 1)) * (α / |Real.cos (Real.pi * α / 2)|)

/-- Definitional unfolding of `modeStar`. -/
theorem modeStar_def (α ℓ ε : ℝ) :
    modeStar α ℓ ε = (ℓ * ε) ^ (-(α - 1)) * (α / |Real.cos (Real.pi * α / 2)|) := by
  unfold modeStar; rfl

/-- Cutoff threshold $m_\epsilon^\sharp$ separating the stable-dominated region
$(-\infty, m_\epsilon^\sharp]$ from the half-normal-dominated region
$[m_\epsilon^\sharp, \infty)$. -/
def modeSharp (α ℓ ε : ℝ) : ℝ :=
  if α = 1 then (2 / Real.pi) * (1 - Real.log (ℓ * ε)) else max (modeStar α ℓ ε) 1

/-- Definitional unfolding of `modeSharp`. -/
theorem modeSharp_def (α ℓ ε : ℝ) :
    modeSharp α ℓ ε =
      if α = 1 then (2 / Real.pi) * (1 - Real.log (ℓ * ε)) else max (modeStar α ℓ ε) 1 := by
  unfold modeSharp; rfl

/-- Angle-dependent half-normal location mode $m_\epsilon(\theta)$. -/
def modeTheta (α ℓ ε θ : ℝ) : ℝ :=
  if α = 1 then (2 / Real.pi) * Real.log (2 / (ε * ℓ * Real.pi * zolotarevV1 θ))
  else ((α - 1) / (ℓ * ε * zolotarevV α θ * α)) ^ (α - 1)

/-- Definitional unfolding of `modeTheta`. -/
theorem modeTheta_def (α ℓ ε θ : ℝ) :
    modeTheta α ℓ ε θ =
      if α = 1 then (2 / Real.pi) * Real.log (2 / (ε * ℓ * Real.pi * zolotarevV1 θ))
      else ((α - 1) / (ℓ * ε * zolotarevV α θ * α)) ^ (α - 1) := by
  unfold modeTheta; rfl

/-- Angle-dependent half-normal precision $\xi_\epsilon(\theta)$. -/
def precisionXi (α ℓ ε θ : ℝ) : ℝ :=
  if α = 1 then Real.pi / (2 * ℓ)
  else (zolotarevV α θ) ^ (α - 1) * ((ε * α) ^ (α - 1) / (α - 1) ^ α) * ℓ ^ (-(2 - α))

/-- Definitional unfolding of `precisionXi`. -/
theorem precisionXi_def (α ℓ ε θ : ℝ) :
    precisionXi α ℓ ε θ =
      if α = 1 then Real.pi / (2 * ℓ)
      else (zolotarevV α θ) ^ (α - 1) * ((ε * α) ^ (α - 1) / (α - 1) ^ α) * ℓ ^ (-(2 - α)) := by
  unfold precisionXi; rfl

/-- First envelope constant $C_1 = C e^{m_\epsilon^\sharp / \ell}$ bounding $g^* / f^*$ on
$(-\infty, m_\epsilon^\sharp]$. -/
def envConst1 (α ℓ ε : ℝ) : ℝ :=
  tsNormConst α ℓ 1 * Real.exp (modeSharp α ℓ ε / ℓ)

/-- Definitional unfolding of `envConst1`. -/
theorem envConst1_def (α ℓ ε : ℝ) :
    envConst1 α ℓ ε = tsNormConst α ℓ 1 * Real.exp (modeSharp α ℓ ε / ℓ) := by
  unfold envConst1; rfl

/-- Second envelope constant $C_2$ bounding $g^*$ against the conditional half-normal mixture
density on $[m_\epsilon^\sharp, \infty)$. -/
def envConst2 (α ℓ ε : ℝ) : ℝ :=
  if α = 1 then
    (Real.pi * Real.sqrt ℓ) / (2 * Real.exp 1 * (1 - ε)) * ε ^ (-(2 / (Real.pi * ℓ)))
  else
    (tsNormConst α ℓ 1) ^ (1 - ε ^ (1 - α)) * Real.sqrt Real.pi *
      ((ε * α) ^ ((1 - α) / 2) / (α - 1) ^ (1 - α / 2)) *
      ((3 - α) / (Real.exp 1 * (1 - ε))) ^ ((3 - α) / 2) *
      ℓ ^ (1 - α / 2) * (2 : ℝ) ^ (-(4 - α) / 2)

/-- Definitional unfolding of `envConst2`. -/
theorem envConst2_def (α ℓ ε : ℝ) :
    envConst2 α ℓ ε =
      if α = 1 then
        (Real.pi * Real.sqrt ℓ) / (2 * Real.exp 1 * (1 - ε)) * ε ^ (-(2 / (Real.pi * ℓ)))
      else
        (tsNormConst α ℓ 1) ^ (1 - ε ^ (1 - α)) * Real.sqrt Real.pi *
          ((ε * α) ^ ((1 - α) / 2) / (α - 1) ^ (1 - α / 2)) *
          ((3 - α) / (Real.exp 1 * (1 - ε))) ^ ((3 - α) / 2) *
          ℓ ^ (1 - α / 2) * (2 : ℝ) ^ (-(4 - α) / 2) := by
  unfold envConst2; rfl

end EnvelopeDefinitions

/-! ### 3. Mode Monotonicity (`\label{lemma: V prop}` Part 2 and `\alpha = 1`) -/

section ModeBounds

private lemma abs_cos_pi_mul_div_two_pos {α : ℝ} (hα : α ∈ Ioo 1 2) :
    0 < |Real.cos (Real.pi * α / 2)| :=
  abs_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt
    (by nlinarith [Real.pi_pos, hα.1]) (by nlinarith [Real.pi_pos, hα.2])).ne

/-- At $\theta = \pi / 2$, `modeTheta α ℓ ε (π / 2)` equals `modeStar α ℓ ε` for
$\alpha \in (1, 2)$, $\ell > 0$, and $\varepsilon > 0$. -/
theorem modeTheta_pi_div_two_eq_modeStar {α ℓ ε : ℝ} (hα : α ∈ Ioo 1 2) (hℓ : 0 < ℓ)
    (hε : 0 < ε) :
    modeTheta α ℓ ε (Real.pi / 2) = modeStar α ℓ ε := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hα1 : 0 < α - 1 := sub_pos.mpr hα.1
  have hc : 0 < |Real.cos (Real.pi * α / 2)| := abs_cos_pi_mul_div_two_pos hα
  set B := α ^ (-α) * |Real.cos (Real.pi * α / 2)|
  have hB : 0 < B := mul_pos (Real.rpow_pos_of_pos hα0 _) hc
  rw [modeTheta_def, ite_eq_right hα.1.ne', zolotarevV_pi_div_two, modeStar_def]
  have hfrac : (α - 1) / (ℓ * ε * ((α - 1) * B ^ (1 / (α - 1))) * α) =
      1 / ((ℓ * ε) * (α * B ^ (1 / (α - 1)))) := by
    field_simp [hα1.ne', hℓ.ne', hε.ne', hα0.ne', (Real.rpow_pos_of_pos hB _).ne']
  rw [hfrac, Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
    Real.mul_rpow (mul_pos hℓ hε).le (by positivity),
    Real.mul_rpow hα0.le (Real.rpow_nonneg hB.le _),
    ← Real.rpow_mul hB.le, one_div_mul_cancel hα1.ne', Real.rpow_one,
    Real.rpow_neg (mul_pos hℓ hε).le]
  have hα_pow : α ^ (α - 1) * α ^ (-α) = α⁻¹ := by
    rw [← Real.rpow_add hα0, show α - 1 + -α = -1 by ring, Real.rpow_neg_one]
  rw [← mul_assoc (α ^ (α - 1)), hα_pow]
  field_simp [(Real.rpow_pos_of_pos (mul_pos hℓ hε) _).ne', hα0.ne', hc.ne']

/-- For $\alpha \in (1, 2)$, $\ell > 0$, $\varepsilon > 0$, and $\theta \in (-\theta_0, \pi / 2]$,
`modeTheta α ℓ ε θ ≤ modeStar α ℓ ε`. -/
theorem modeTheta_le_modeStar {α ℓ ε θ : ℝ} (hα : α ∈ Ioo 1 2) (hℓ : 0 < ℓ) (hε : 0 < ε)
    (hθ : θ ∈ Ioc (-zolotarevTheta0 α) (Real.pi / 2)) :
    modeTheta α ℓ ε θ ≤ modeStar α ℓ ε := by
  rw [← modeTheta_pi_div_two_eq_modeStar hα hℓ hε, modeTheta_def, ite_eq_right hα.1.ne',
    modeTheta_def, ite_eq_right hα.1.ne']
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hα1 : 0 < α - 1 := sub_pos.mpr hα.1
  have hpi_mem : Real.pi / 2 ∈ Ioc (-zolotarevTheta0 α) (Real.pi / 2) :=
    ⟨by linarith [zolotarevTheta0_pos hα, Real.pi_div_two_pos], le_rfl⟩
  have hV_pi : 0 < zolotarevV α (Real.pi / 2) := zolotarevV_pos_of_mem_Ioc_right hα hpi_mem
  have hV_le : zolotarevV α (Real.pi / 2) ≤ zolotarevV α θ := zolotarevV_pi_div_two_le hα hθ
  have hV_pos : 0 < zolotarevV α θ := hV_pi.trans_le hV_le
  refine Real.rpow_le_rpow (div_nonneg hα1.le (by positivity)) ?_ hα1.le
  exact div_le_div_of_nonneg_left hα1.le (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV_le (mul_pos hℓ hε).le) hα0.le)

/-- For $\alpha \in (1, 2)$, $\ell > 0$, $\varepsilon > 0$, and $\theta \in (-\theta_0, \pi / 2]$,
`modeTheta α ℓ ε θ ≤ modeSharp α ℓ ε`. -/
theorem modeTheta_le_modeSharp {α ℓ ε θ : ℝ} (hα : α ∈ Ioo 1 2) (hℓ : 0 < ℓ) (hε : 0 < ε)
    (hθ : θ ∈ Ioc (-zolotarevTheta0 α) (Real.pi / 2)) :
    modeTheta α ℓ ε θ ≤ modeSharp α ℓ ε := by
  rw [modeSharp_def, ite_eq_right hα.1.ne']
  exact (modeTheta_le_modeStar hα hℓ hε hθ).trans (le_max_left _ _)

/-- At $\alpha = 1$, for $\ell > 0$, $\varepsilon > 0$, and $\theta \in (-\pi / 2, \pi / 2]$,
`modeTheta 1 ℓ ε θ ≤ modeSharp 1 ℓ ε`. -/
theorem modeTheta_one_le_modeSharp {ℓ ε θ : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε)
    (hθ : θ ∈ Ioc (-Real.pi / 2) (Real.pi / 2)) :
    modeTheta 1 ℓ ε θ ≤ modeSharp 1 ℓ ε := by
  rw [modeTheta_def, ite_eq_left rfl, modeSharp_def, ite_eq_left rfl]
  have hV_pi : 0 < zolotarevV1 (Real.pi / 2) := by rw [zolotarevV1_pi_div_two]; positivity
  have hV_le : zolotarevV1 (Real.pi / 2) ≤ zolotarevV1 θ := zolotarevV1_pi_div_two_le hθ
  have hV_pos : 0 < zolotarevV1 θ := hV_pi.trans_le hV_le
  have hquot_le : 2 / (ε * ℓ * Real.pi * zolotarevV1 θ) ≤
      2 / (ε * ℓ * Real.pi * zolotarevV1 (Real.pi / 2)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hV_le (by positivity))
  have hlog_le : Real.log (2 / (ε * ℓ * Real.pi * zolotarevV1 θ)) ≤ 1 - Real.log (ℓ * ε) := by
    refine (Real.log_le_log (div_pos (by norm_num) (by positivity)) hquot_le).trans_eq ?_
    rw [zolotarevV1_pi_div_two]
    have hsimp : 2 / (ε * ℓ * Real.pi * (2 / (Real.pi * Real.exp 1))) = Real.exp 1 / (ℓ * ε) := by
      field_simp [hε.ne', hℓ.ne', Real.pi_ne_zero]
    rw [hsimp, Real.log_div (Real.exp_ne_zero 1) (mul_pos hℓ hε).ne', Real.log_exp]
  exact mul_le_mul_of_nonneg_left hlog_le (by positivity)

end ModeBounds

/-! ### 4. Piecewise Rejection Envelopes (Theorems 1 and 2) -/

section MainEnvelopes

/-- **Theorem 1 / Theorem 2 (Part 1)**: For $\ell > 0$ and $x \le m_\epsilon^\sharp$,
$g^*(x, \theta) \le C_1 f^*(x, \theta)$ for all $\alpha, \varepsilon, \theta \in \mathbb{R}$. -/
theorem tsJointPDFReal_le_envConst1_mul_stableJointPDFReal {α ℓ ε x θ : ℝ}
    (hℓ : 0 < ℓ) (hx : x ≤ modeSharp α ℓ ε) :
    tsJointPDFReal α ℓ x θ ≤ envConst1 α ℓ ε * stableJointPDFReal α x θ := by
  rw [tsJointPDFReal_of_pos hℓ, envConst1_def, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (tsNormConst_pos α ℓ 1).le
  refine mul_le_mul_of_nonneg_right ?_ (stableJointPDFReal_nonneg α x θ)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hx hℓ.le)

private lemma envConst2_nonneg_of_gt_one {α ℓ ε : ℝ} (hα : α ∈ Ioo 1 2) (hℓ : 0 < ℓ)
    (hε : ε ∈ Ioo 0 1) : 0 ≤ envConst2 α ℓ ε := by
  rw [envConst2_def, ite_eq_right hα.1.ne']
  have h1 : 0 < 3 - α := by linarith [hα.2]
  have h2 : 0 < 1 - ε := sub_pos.mpr hε.2
  have h3 : 0 < α - 1 := sub_pos.mpr hα.1
  have h4 : 0 < ε * α := mul_pos hε.1 (zero_lt_one.trans hα.1)
  have hC : 0 ≤ tsNormConst α ℓ 1 := (tsNormConst_pos α ℓ 1).le
  positivity

private lemma tsNormConst_mul_mode_bound_of_gt_one {α ℓ ε θ : ℝ} (hα : α ∈ Ioo 1 2) (hℓ : 0 < ℓ)
    (hε : 0 < ε) (hθ : θ ∈ Ioc (-zolotarevTheta0 α) (Real.pi / 2)) :
    tsNormConst α ℓ 1 *
        Real.exp ((1 / ℓ) * modeTheta α ℓ ε θ -
          (ε * zolotarevV α θ) * (modeTheta α ℓ ε θ) ^ (α / (α - 1))) ≤
      (tsNormConst α ℓ 1) ^ (1 - ε ^ (1 - α)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hα1 : 0 < α - 1 := sub_pos.mpr hα.1
  have hc : 0 < |Real.cos (Real.pi * α / 2)| := abs_cos_pi_mul_div_two_pos hα
  have hpi_mem : Real.pi / 2 ∈ Ioc (-zolotarevTheta0 α) (Real.pi / 2) :=
    ⟨by linarith [zolotarevTheta0_pos hα, Real.pi_div_two_pos], le_rfl⟩
  have hV_pi : 0 < zolotarevV α (Real.pi / 2) := zolotarevV_pos_of_mem_Ioc_right hα hpi_mem
  have hV_le : zolotarevV α (Real.pi / 2) ≤ zolotarevV α θ := zolotarevV_pi_div_two_le hα hθ
  have hV : 0 < zolotarevV α θ := hV_pi.trans_le hV_le
  set q := (α - 1) / (ℓ * ε * zolotarevV α θ * α)
  have hq : 0 < q := div_pos hα1 (by positivity)
  have hm_eq : modeTheta α ℓ ε θ = q ^ (α - 1) := by rw [modeTheta_def, ite_eq_right hα.1.ne']
  have hm_pow : (modeTheta α ℓ ε θ) ^ (α / (α - 1)) = q ^ α := by
    rw [hm_eq, ← Real.rpow_mul hq.le]; congr 1; field_simp [hα1.ne']
  have hval : (1 / ℓ) * modeTheta α ℓ ε θ -
      (ε * zolotarevV α θ) * (modeTheta α ℓ ε θ) ^ (α / (α - 1)) =
      (zolotarevV α θ) ^ (1 - α) * ε ^ (1 - α) * (α - 1) ^ (α - 1) * (α * ℓ) ^ (-α) := by
    rw [hm_pow, hm_eq]
    have hq_exp : ∀ s : ℝ, q ^ s =
        (α - 1) ^ s * ℓ ^ (-s) * ε ^ (-s) * (zolotarevV α θ) ^ (-s) * α ^ (-s) := fun s ↦ by
      dsimp only [q]
      rw [Real.div_rpow hα1.le (by positivity), Real.mul_rpow (by positivity) hα0.le,
        Real.mul_rpow (by positivity) hV.le, Real.mul_rpow hℓ.le hε.le,
        div_eq_mul_inv ((α - 1) ^ s), mul_inv, mul_inv, mul_inv,
        ← Real.rpow_neg hℓ.le, ← Real.rpow_neg hε.le, ← Real.rpow_neg hV.le,
        ← Real.rpow_neg hα0.le]
      ring
    have hℓp : ℓ⁻¹ * ((α - 1) ^ (α - 1) * ℓ ^ (-(α - 1)) * ε ^ (-(α - 1)) *
        zolotarevV α θ ^ (-(α - 1)) * α ^ (-(α - 1))) =
        (α - 1) ^ (α - 1) * ℓ ^ (-α) * ε ^ (-(α - 1)) * zolotarevV α θ ^ (-(α - 1)) *
          α ^ (-(α - 1)) := by
      have h0 : ℓ⁻¹ * ℓ ^ (-(α - 1)) = ℓ ^ (-α) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hℓ]; congr 1; ring
      linear_combination
        ((α - 1) ^ (α - 1) * ε ^ (-(α - 1)) * zolotarevV α θ ^ (-(α - 1)) * α ^ (-(α - 1))) * h0
    have hεp : ε * ε ^ (-α) = ε ^ (1 - α) := by
      nth_rw 1 [← Real.rpow_one ε]; rw [← Real.rpow_add hε, ← sub_eq_add_neg]
    have hVp : zolotarevV α θ * (zolotarevV α θ) ^ (-α) = (zolotarevV α θ) ^ (1 - α) := by
      nth_rw 1 [← Real.rpow_one (zolotarevV α θ)]; rw [← Real.rpow_add hV, ← sub_eq_add_neg]
    have hαp : α ^ (1 - α) = α * α ^ (-α) := by
      rw [show (1 : ℝ) - α = 1 + -α by ring, Real.rpow_add hα0, Real.rpow_one]
    rw [hq_exp (α - 1), hq_exp α, Real.mul_rpow hα0.le hℓ.le, one_div, hℓp,
      show (α - 1) ^ α = (α - 1) * (α - 1) ^ (α - 1) by
        nth_rw 2 [show α = 1 + (α - 1) by ring]; rw [Real.rpow_add hα1, Real.rpow_one],
      show -(α - 1) = 1 - α by ring]
    linear_combination
      ((α - 1) ^ (α - 1) * ℓ ^ (-α) * ε ^ (1 - α) * (zolotarevV α θ) ^ (1 - α)) * hαp -
      ((α - 1) * (α - 1) ^ (α - 1) * ℓ ^ (-α) * (ε * ε ^ (-α)) * α ^ (-α)) * hVp -
      ((α - 1) * (α - 1) ^ (α - 1) * ℓ ^ (-α) * (zolotarevV α θ) ^ (1 - α) * α ^ (-α)) * hεp
  have hV_rpow : (zolotarevV α θ) ^ (1 - α) ≤ (zolotarevV α (Real.pi / 2)) ^ (1 - α) :=
    Real.rpow_le_rpow_of_nonpos hV_pi hV_le (by linarith [hα.1])
  have hV_pi_rpow : (zolotarevV α (Real.pi / 2)) ^ (1 - α) *
      ε ^ (1 - α) * (α - 1) ^ (α - 1) * (α * ℓ) ^ (-α) =
      ε ^ (1 - α) / (ℓ ^ α * |Real.cos (Real.pi * α / 2)|) := by
    have hB : 0 ≤ α ^ (-α) * |Real.cos (Real.pi * α / 2)| :=
      mul_nonneg (Real.rpow_nonneg hα0.le _) hc.le
    rw [zolotarevV_pi_div_two, Real.mul_rpow hα1.le (Real.rpow_nonneg hB _),
      ← Real.rpow_mul hB, show 1 / (α - 1) * (1 - α) = -1 by field_simp [hα1.ne']; ring,
      Real.mul_rpow (Real.rpow_nonneg hα0.le _) hc.le,
      ← Real.rpow_mul hα0.le, show -α * (-1 : ℝ) = α by ring,
      Real.rpow_neg_one, Real.mul_rpow hα0.le hℓ.le]
    have h1 : (α - 1) ^ (1 - α) * (α - 1) ^ (α - 1) = 1 := by
      rw [← Real.rpow_add hα1, show 1 - α + (α - 1) = 0 by ring, Real.rpow_zero]
    have h2 : α ^ α * α ^ (-α) = 1 := by
      rw [← Real.rpow_add hα0, add_neg_cancel, Real.rpow_zero]
    rw [div_eq_mul_inv (ε ^ (1 - α)), mul_inv, ← Real.rpow_neg hℓ.le,
      show (α - 1) ^ (1 - α) * (α ^ α * |Real.cos (Real.pi * α / 2)|⁻¹) * ε ^ (1 - α) *
          (α - 1) ^ (α - 1) * (α ^ (-α) * ℓ ^ (-α)) =
        ((α - 1) ^ (1 - α) * (α - 1) ^ (α - 1)) * (α ^ α * α ^ (-α)) *
          (ε ^ (1 - α) * (ℓ ^ (-α) * |Real.cos (Real.pi * α / 2)|⁻¹)) by ring,
      h1, h2]
    ring
  have hexp_le : (1 / ℓ) * modeTheta α ℓ ε θ -
      (ε * zolotarevV α θ) * (modeTheta α ℓ ε θ) ^ (α / (α - 1)) ≤
      ε ^ (1 - α) / (ℓ ^ α * |Real.cos (Real.pi * α / 2)|) := by
    rw [hval, ← hV_pi_rpow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hV_rpow (by positivity)) (by positivity)) (by positivity)
  rw [tsNormConst_eq_exp_neg_abs_cos hα hℓ, ← Real.exp_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  linarith [show -1 / (ℓ ^ α * |Real.cos (Real.pi * α / 2)|) +
      ε ^ (1 - α) / (ℓ ^ α * |Real.cos (Real.pi * α / 2)|) =
      -1 / (ℓ ^ α * |Real.cos (Real.pi * α / 2)|) * (1 - ε ^ (1 - α)) by ring]

private lemma precisionXi_second_deriv_eq {α ℓ ε θ : ℝ} (hα : α ∈ Ioo 1 2) (hℓ : 0 < ℓ)
    (hε : 0 < ε) (hV : 0 < zolotarevV α θ) :
    (ε * zolotarevV α θ) * (α / (α - 1)) * (α / (α - 1) - 1) *
        (modeTheta α ℓ ε θ) ^ (α / (α - 1) - 2) =
      precisionXi α ℓ ε θ := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hα1 : 0 < α - 1 := sub_pos.mpr hα.1
  set V := zolotarevV α θ
  have hp1 : α / (α - 1) - 1 = 1 / (α - 1) := by field_simp [hα1.ne']; ring
  have hp2 : α / (α - 1) - 2 = (2 - α) / (α - 1) := by field_simp [hα1.ne']; ring
  have hq : 0 < (α - 1) / (ℓ * ε * V * α) :=
    div_pos hα1 (mul_pos (mul_pos (mul_pos hℓ hε) hV) hα0)
  rw [hp1, hp2, modeTheta_def, ite_eq_right hα.1.ne', ← Real.rpow_mul hq.le,
    show (α - 1) * ((2 - α) / (α - 1)) = 2 - α by field_simp [hα1.ne'],
    Real.div_rpow hα1.le (mul_pos (mul_pos (mul_pos hℓ hε) hV) hα0).le,
    Real.mul_rpow (mul_pos (mul_pos hℓ hε) hV).le hα0.le,
    Real.mul_rpow (mul_pos hℓ hε).le hV.le, Real.mul_rpow hℓ.le hε.le,
    precisionXi_def, ite_eq_right hα.1.ne', Real.mul_rpow hε.le hα0.le, Real.rpow_neg hℓ.le,
    div_eq_mul_inv ((α - 1) ^ (2 - α)), mul_inv, mul_inv, mul_inv,
    ← Real.rpow_neg hℓ.le, ← Real.rpow_neg hε.le, ← Real.rpow_neg hV.le, ← Real.rpow_neg hα0.le]
  have hV_pow : V * V ^ (-(2 - α)) = V ^ (α - 1) := by
    nth_rw 1 [← Real.rpow_one V]; rw [← Real.rpow_add hV]; congr 1; ring
  have hα_pow : α * α ^ (-(2 - α)) = α ^ (α - 1) := by
    nth_rw 1 [← Real.rpow_one α]; rw [← Real.rpow_add hα0]; congr 1; ring
  have hε_pow : ε * ε ^ (-(2 - α)) = ε ^ (α - 1) := by
    nth_rw 1 [← Real.rpow_one ε]; rw [← Real.rpow_add hε]; congr 1; ring
  have hα1_pow : (α - 1)⁻¹ * (α - 1)⁻¹ * (α - 1) ^ (2 - α) = ((α - 1) ^ α)⁻¹ := by
    nth_rw 1 [← Real.rpow_neg_one (α - 1)]
    nth_rw 1 [← Real.rpow_neg_one (α - 1)]
    rw [← Real.rpow_neg hα1.le, ← Real.rpow_add hα1, ← Real.rpow_add hα1]; congr 1; ring
  rw [div_eq_mul_inv (ε ^ (α - 1) * α ^ (α - 1)), ← hV_pow, ← hε_pow, ← hα_pow, ← hα1_pow]
  ring

private lemma const_id_of_gt_one {α ℓ ε θ : ℝ} (hα : α ∈ Ioo 1 2) (hℓ : 0 < ℓ) (hε : 0 < ε)
    (hV : 0 < zolotarevV α θ) :
    (1 / Real.pi) * (α / (α - 1)) * (zolotarevV α θ) ^ ((α - 1) / 2) *
        (2 : ℝ) ^ (-((3 - α) / 2)) =
      (Real.sqrt Real.pi * ((ε * α) ^ ((1 - α) / 2) / (α - 1) ^ (1 - α / 2)) *
        ℓ ^ (1 - α / 2) * (2 : ℝ) ^ (-(4 - α) / 2)) *
      ((α / Real.pi) * Real.sqrt (2 * precisionXi α ℓ ε θ / Real.pi)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hα1 : 0 < α - 1 := sub_pos.mpr hα.1
  have hεα_pos : 0 < ε * α := mul_pos hε hα0
  set V := zolotarevV α θ
  have hsqrt : Real.sqrt (2 * precisionXi α ℓ ε θ / Real.pi) =
      (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.pi ^ (-(1 : ℝ) / 2) * V ^ ((α - 1) / 2) *
        (ε * α) ^ ((α - 1) / 2) * (α - 1) ^ (-α / 2) * ℓ ^ (-(2 - α) / 2) := by
    rw [Real.sqrt_eq_rpow, precisionXi_def, ite_eq_right hα.1.ne',
      show 2 * (V ^ (α - 1) * ((ε * α) ^ (α - 1) / (α - 1) ^ α) * ℓ ^ (-(2 - α))) / Real.pi =
        2 * Real.pi⁻¹ * V ^ (α - 1) * (ε * α) ^ (α - 1) * ((α - 1) ^ α)⁻¹ * ℓ ^ (-(2 - α)) by
        ring,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hℓ.le _),
      Real.mul_rpow (by positivity) (inv_nonneg.mpr (Real.rpow_nonneg hα1.le _)),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hεα_pos.le _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hV.le _),
      Real.mul_rpow (by norm_num) (inv_nonneg.mpr Real.pi_pos.le),
      Real.inv_rpow Real.pi_pos.le, Real.inv_rpow (Real.rpow_nonneg hα1.le _),
      ← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_neg (Real.rpow_nonneg hα1.le _),
      ← Real.rpow_mul hV.le, ← Real.rpow_mul hεα_pos.le,
      ← Real.rpow_mul hα1.le, ← Real.rpow_mul hℓ.le, neg_div, mul_one_div,
      show α * -(1 / 2 : ℝ) = -α / 2 by ring,
      show -(2 - α) * (1 / 2 : ℝ) = -(2 - α) / 2 by ring]
  rw [hsqrt]
  have hpi : Real.pi ^ ((1 : ℝ) / 2) * Real.pi ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add Real.pi_pos]; norm_num
  have hεα : (ε * α) ^ ((1 - α) / 2) * (ε * α) ^ ((α - 1) / 2) = 1 := by
    rw [← Real.rpow_add hεα_pos, show (1 - α) / 2 + (α - 1) / 2 = 0 by ring, Real.rpow_zero]
  have hα1p : ((α - 1) ^ (1 - α / 2))⁻¹ * (α - 1) ^ (-α / 2) = (α - 1)⁻¹ := by
    rw [← Real.rpow_neg hα1.le, ← Real.rpow_add hα1, ← Real.rpow_neg_one]; congr 1; ring
  have hℓp : ℓ ^ (1 - α / 2) * ℓ ^ (-(2 - α) / 2) = 1 := by
    rw [← Real.rpow_add hℓ, show 1 - α / 2 + -(2 - α) / 2 = 0 by ring, Real.rpow_zero]
  have h2p : (2 : ℝ) ^ (-(4 - α) / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2) = (2 : ℝ) ^ (-((3 - α) / 2)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  rw [Real.sqrt_eq_rpow, div_eq_mul_inv ((ε * α) ^ ((1 - α) / 2))]
  have hmain : (1 / Real.pi) * (α / (α - 1)) * V ^ ((α - 1) / 2) * (2 : ℝ) ^ (-((3 - α) / 2)) =
      (α / Real.pi) * V ^ ((α - 1) / 2) *
        (Real.pi ^ ((1 : ℝ) / 2) * Real.pi ^ (-(1 : ℝ) / 2)) *
        ((ε * α) ^ ((1 - α) / 2) * (ε * α) ^ ((α - 1) / 2)) *
        (((α - 1) ^ (1 - α / 2))⁻¹ * (α - 1) ^ (-α / 2)) *
        (ℓ ^ (1 - α / 2) * ℓ ^ (-(2 - α) / 2)) *
        ((2 : ℝ) ^ (-(4 - α) / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2)) := by
    rw [hpi, hεα, hα1p, hℓp, h2p]; ring
  rw [hmain]; ring

/-- **Theorem 1 (Part 2)**: For $\alpha \in (1, 2)$, $\ell > 0$, $\varepsilon \in (0, 1)$,
$x \ge m_\epsilon^\sharp$, and $\theta \in (-\theta_0, \pi / 2]$, $g^*(x, \theta)$ is bounded by
$C_2$ times the conditional shifted half-normal density with location $m_\epsilon(\theta)$ and
precision $\xi_\epsilon(\theta)$. -/
theorem tsJointPDFReal_le_halfNormal_of_gt_one {α ℓ ε x θ : ℝ} (hα : α ∈ Ioo 1 2) (hℓ : 0 < ℓ)
    (hε : ε ∈ Ioo 0 1) (hx : modeSharp α ℓ ε ≤ x)
    (hθ : θ ∈ Ioc (-zolotarevTheta0 α) (Real.pi / 2)) :
    tsJointPDFReal α ℓ x θ ≤
      envConst2 α ℓ ε *
        ((α / Real.pi) *
          Real.exp (-precisionXi α ℓ ε θ * (x - modeTheta α ℓ ε θ) ^ 2 / 2) *
          Real.sqrt (2 * precisionXi α ℓ ε θ / Real.pi)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hα1 : 0 < α - 1 := sub_pos.mpr hα.1
  have h3α : 0 < 3 - α := by linarith [hα.2]
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have hV : 0 < zolotarevV α θ := zolotarevV_pos_of_mem_Ioc_right hα hθ
  have hξ_pos : 0 < precisionXi α ℓ ε θ := by
    rw [precisionXi_def, ite_eq_right hα.1.ne']
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hV _)
      (div_pos (Real.rpow_pos_of_pos (mul_pos hε.1 hα0) _) (Real.rpow_pos_of_pos hα1 _)))
      (Real.rpow_pos_of_pos hℓ _)
  have hC2_nn : 0 ≤ envConst2 α ℓ ε := envConst2_nonneg_of_gt_one hα hℓ hε
  rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt
  · have hst0 : stableJointPDFReal α x (Real.pi / 2) = 0 := by
      rw [stableJointPDFReal_def, ite_eq_left hα, ite_eq_right (fun h ↦ lt_irrefl _ h.2.2),
        ite_eq_right (fun h ↦ by linarith [zolotarevTheta0_pos hα, Real.pi_div_two_pos, h.2.2])]
    rw [tsJointPDFReal_of_pos hℓ, hst0, mul_zero]; exact mul_nonneg hC2_nn (by positivity)
  · have hx1 : 1 ≤ x := by
      rw [modeSharp_def, ite_eq_right hα.1.ne'] at hx; exact (le_max_right _ _).trans hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    have hxm : modeTheta α ℓ ε θ ≤ x := (modeTheta_le_modeSharp hα hℓ hε.1 hθ).trans hx
    rw [tsJointPDFReal_of_pos hℓ, stableJointPDFReal_def, ite_eq_left hα,
      ite_eq_left ⟨hx0, hθ.1, hθ_lt⟩, abs_of_pos hx0]
    set V := zolotarevV α θ
    set m := modeTheta α ℓ ε θ
    set ξ := precisionXi α ℓ ε θ
    have hp : 2 < α / (α - 1) := by rw [lt_div_iff₀ hα1]; linarith [hα.2]
    have hm_eq : m = powerTiltMode (1 / ℓ) (ε * V) (α / (α - 1)) := by
      dsimp only [m]
      rw [modeTheta_def, ite_eq_right hα.1.ne', powerTiltMode_def,
        show 1 / (α / (α - 1) - 1) = α - 1 by field_simp [hα1.ne']; ring,
        show (1 / ℓ) / ((ε * V) * (α / (α - 1))) = (α - 1) / (ℓ * ε * V * α) by
          field_simp [hℓ.ne', hε.1.ne', hV.ne', hα0.ne', hα1.ne']]
    have htaylor := powerTilt_le_quadratic hp (one_div_pos.mpr hℓ) (mul_pos hε.1 hV) (hm_eq ▸ hxm)
    rw [← hm_eq, precisionXi_second_deriv_eq hα hℓ hε.1 hV] at htaylor
    have hexp_quad : tsNormConst α ℓ 1 * Real.exp (x / ℓ - (ε * V) * x ^ (α / (α - 1))) ≤
        (tsNormConst α ℓ 1) ^ (1 - ε ^ (1 - α)) * Real.exp (-ξ * (x - m) ^ 2 / 2) := by
      have hexp_eq : Real.exp (((1 / ℓ) * m - (ε * V) * m ^ (α / (α - 1))) - ξ / 2 * (x - m) ^ 2) =
          Real.exp ((1 / ℓ) * m - (ε * V) * m ^ (α / (α - 1))) *
            Real.exp (-ξ * (x - m) ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring
      rw [show x / ℓ - (ε * V) * x ^ (α / (α - 1)) =
          (1 / ℓ) * x - (ε * V) * x ^ (α / (α - 1)) by ring]
      calc
        tsNormConst α ℓ 1 * Real.exp ((1 / ℓ) * x - (ε * V) * x ^ (α / (α - 1)))
          ≤ tsNormConst α ℓ 1 *
              Real.exp (((1 / ℓ) * m - (ε * V) * m ^ (α / (α - 1))) - ξ / 2 * (x - m) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htaylor) (tsNormConst_pos α ℓ 1).le
        _ = (tsNormConst α ℓ 1 * Real.exp ((1 / ℓ) * m - (ε * V) * m ^ (α / (α - 1)))) *
              Real.exp (-ξ * (x - m) ^ 2 / 2) := by rw [hexp_eq]; ring
        _ ≤ (tsNormConst α ℓ 1) ^ (1 - ε ^ (1 - α)) * Real.exp (-ξ * (x - m) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right (tsNormConst_mul_mode_bound_of_gt_one hα hℓ hε.1 hθ)
              (Real.exp_pos _).le
    have hgamma : x ^ (1 / (α - 1)) * V ^ ((3 - α) / 2) *
        Real.exp (-(1 - ε) * (x ^ (α / (α - 1)) * V)) ≤
        ((3 - α) / (Real.exp 1 * (1 - ε))) ^ ((3 - α) / 2) * (2 : ℝ) ^ (-((3 - α) / 2)) := by
      have hx_pow : x ^ (1 / (α - 1)) =
          x ^ (α / 2 - 1) * (x ^ (α / (α - 1))) ^ ((3 - α) / 2) := by
        rw [← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]; congr 1; field_simp [hα1.ne']; ring
      have hterm : x ^ (1 / (α - 1)) * V ^ ((3 - α) / 2) ≤
          (x ^ (α / (α - 1)) * V) ^ ((3 - α) / 2) := by
        rw [hx_pow, Real.mul_rpow (Real.rpow_nonneg hx0.le _) hV.le, mul_assoc]
        have h1 : x ^ (α / 2 - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith [hα.2])
        calc
          x ^ (α / 2 - 1) * ((x ^ (α / (α - 1))) ^ ((3 - α) / 2) * V ^ ((3 - α) / 2))
            ≤ 1 * ((x ^ (α / (α - 1))) ^ ((3 - α) / 2) * V ^ ((3 - α) / 2)) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = _ := one_mul _
      calc
        x ^ (1 / (α - 1)) * V ^ ((3 - α) / 2) * Real.exp (-(1 - ε) * (x ^ (α / (α - 1)) * V))
          ≤ (x ^ (α / (α - 1)) * V) ^ ((3 - α) / 2) *
              Real.exp (-(1 - ε) * (x ^ (α / (α - 1)) * V)) :=
            mul_le_mul_of_nonneg_right hterm (Real.exp_pos _).le
        _ ≤ (((3 - α) / 2) / (1 - ε)) ^ ((3 - α) / 2) * Real.exp (-((3 - α) / 2)) :=
            rpow_mul_exp_neg_mul_le (mul_nonneg (Real.rpow_nonneg hx0.le _) hV.le)
              (half_pos h3α) h1ε
        _ = ((3 - α) / (Real.exp 1 * (1 - ε))) ^ ((3 - α) / 2) * (2 : ℝ) ^ (-((3 - α) / 2)) := by
          rw [show ((3 - α) / 2) / (1 - ε) = ((3 - α) / (1 - ε)) * 2⁻¹ by ring,
            Real.mul_rpow (by positivity) (by positivity),
            Real.div_rpow h3α.le h1ε.le, Real.div_rpow h3α.le (by positivity),
            Real.mul_rpow (Real.exp_pos 1).le h1ε.le, ← Real.exp_mul, one_mul,
            ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            show (-1 : ℝ) * ((3 - α) / 2) = -((3 - α) / 2) by ring,
            Real.exp_neg,
            div_eq_mul_inv ((3 - α) ^ ((3 - α) / 2))
              (Real.exp ((3 - α) / 2) * (1 - ε) ^ ((3 - α) / 2)),
            mul_inv]
          ring
    have hV_split : V = V ^ ((α - 1) / 2) * V ^ ((3 - α) / 2) := by
      rw [← Real.rpow_add hV, show (α - 1) / 2 + (3 - α) / 2 = 1 by ring, Real.rpow_one]
    have hexp_split : Real.exp (x / ℓ) * Real.exp (-x ^ (α / (α - 1)) * V) =
        Real.exp (-(1 - ε) * (x ^ (α / (α - 1)) * V)) *
          Real.exp (x / ℓ - (ε * V) * x ^ (α / (α - 1))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hprod_bound := mul_le_mul hgamma hexp_quad
      (mul_nonneg (tsNormConst_pos α ℓ 1).le (Real.exp_pos _).le) (by positivity)
    rw [envConst2_def, ite_eq_right hα.1.ne']
    have h_lhs_eq : tsNormConst α ℓ 1 * Real.exp (x / ℓ) *
        ((1 / Real.pi) * (α / (α - 1)) * x ^ (1 / (α - 1)) * V *
          Real.exp (-x ^ (α / (α - 1)) * V)) =
        ((1 / Real.pi) * (α / (α - 1)) * V ^ ((α - 1) / 2)) *
          ((x ^ (1 / (α - 1)) * V ^ ((3 - α) / 2) *
              Real.exp (-(1 - ε) * (x ^ (α / (α - 1)) * V))) *
            (tsNormConst α ℓ 1 * Real.exp (x / ℓ - (ε * V) * x ^ (α / (α - 1))))) := by
      nth_rw 1 [hV_split]
      have h1 : tsNormConst α ℓ 1 * Real.exp (x / ℓ) *
          ((1 / Real.pi) * (α / (α - 1)) * x ^ (1 / (α - 1)) *
            (V ^ ((α - 1) / 2) * V ^ ((3 - α) / 2)) * Real.exp (-x ^ (α / (α - 1)) * V)) =
          ((1 / Real.pi) * (α / (α - 1)) * V ^ ((α - 1) / 2)) *
            (x ^ (1 / (α - 1)) * V ^ ((3 - α) / 2) * (tsNormConst α ℓ 1 *
              (Real.exp (x / ℓ) * Real.exp (-x ^ (α / (α - 1)) * V)))) := by ring
      rw [h1, hexp_split]; ring
    have h_rhs_eq : ((1 / Real.pi) * (α / (α - 1)) * V ^ ((α - 1) / 2)) *
        ((((3 - α) / (Real.exp 1 * (1 - ε))) ^ ((3 - α) / 2) * (2 : ℝ) ^ (-((3 - α) / 2))) *
          ((tsNormConst α ℓ 1) ^ (1 - ε ^ (1 - α)) * Real.exp (-ξ * (x - m) ^ 2 / 2))) =
        (tsNormConst α ℓ 1) ^ (1 - ε ^ (1 - α)) * Real.sqrt Real.pi *
          ((ε * α) ^ ((1 - α) / 2) / (α - 1) ^ (1 - α / 2)) *
          ((3 - α) / (Real.exp 1 * (1 - ε))) ^ ((3 - α) / 2) *
          ℓ ^ (1 - α / 2) * (2 : ℝ) ^ (-(4 - α) / 2) *
          ((α / Real.pi) * Real.exp (-ξ * (x - m) ^ 2 / 2) * Real.sqrt (2 * ξ / Real.pi)) := by
      have h2 : ((1 / Real.pi) * (α / (α - 1)) * V ^ ((α - 1) / 2)) *
          ((((3 - α) / (Real.exp 1 * (1 - ε))) ^ ((3 - α) / 2) * (2 : ℝ) ^ (-((3 - α) / 2))) *
            ((tsNormConst α ℓ 1) ^ (1 - ε ^ (1 - α)) * Real.exp (-ξ * (x - m) ^ 2 / 2))) =
          ((1 / Real.pi) * (α / (α - 1)) * V ^ ((α - 1) / 2) * (2 : ℝ) ^ (-((3 - α) / 2))) *
            (((3 - α) / (Real.exp 1 * (1 - ε))) ^ ((3 - α) / 2) *
              (tsNormConst α ℓ 1) ^ (1 - ε ^ (1 - α)) * Real.exp (-ξ * (x - m) ^ 2 / 2)) := by
        ring
      rw [h2, const_id_of_gt_one hα hℓ hε.1 hV]; ring
    rw [h_lhs_eq, ← h_rhs_eq]
    exact mul_le_mul_of_nonneg_left hprod_bound (by positivity)

/-- Explicit exponential form of $C_1$ at $\alpha = 1$:
$C_1 = \exp((2 / (\pi \ell)) (1 - \log \varepsilon))$. -/
theorem envConst1_one_eq {ℓ ε : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) :
    envConst1 1 ℓ ε = Real.exp ((2 / (Real.pi * ℓ)) * (1 - Real.log ε)) := by
  rw [envConst1_def, tsNormConst_one, modeSharp_def, ite_eq_left rfl, ← Real.exp_add,
    Real.log_mul hℓ.ne' hε.ne']
  congr 1; field_simp [hℓ.ne', Real.pi_ne_zero]; ring

/-- **Theorem 2 (Part 2)**: At $\alpha = 1$, for $\ell > 0$, $\varepsilon \in (0, 1)$,
$x \ge m_\epsilon^\sharp$, and $\theta \in (-\pi / 2, \pi / 2]$, $g^*(x, \theta)$ is bounded by
$C_2$ times the conditional shifted half-normal density with location $m_\epsilon(\theta)$ and
precision $\xi = \pi / (2 \ell)$. -/
theorem tsJointPDFReal_one_le_halfNormal {ℓ ε x θ : ℝ} (hℓ : 0 < ℓ) (hε : ε ∈ Ioo 0 1)
    (hx : modeSharp 1 ℓ ε ≤ x) (hθ : θ ∈ Ioc (-Real.pi / 2) (Real.pi / 2)) :
    tsJointPDFReal 1 ℓ x θ ≤
      envConst2 1 ℓ ε *
        ((1 / Real.pi) *
          Real.exp (-precisionXi 1 ℓ ε θ * (x - modeTheta 1 ℓ ε θ) ^ 2 / 2) *
          Real.sqrt (2 * precisionXi 1 ℓ ε θ / Real.pi)) := by
  have hε0 : 0 < ε := hε.1
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have hξ_pos : 0 < precisionXi 1 ℓ ε θ := by rw [precisionXi_def, ite_eq_left rfl]; positivity
  have hC2_nn : 0 ≤ envConst2 1 ℓ ε := by
    rw [envConst2_def, ite_eq_left rfl]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hε0.le _)
  rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt
  · have h1n : (1 : ℝ) ∉ Ioo 1 2 := by norm_num
    have hst0 : stableJointPDFReal 1 x (Real.pi / 2) = 0 := by
      rw [stableJointPDFReal_def, ite_eq_right h1n, ite_eq_left rfl,
        ite_eq_right (fun h ↦ lt_irrefl _ h.2)]
    rw [tsJointPDFReal_of_pos hℓ, hst0, mul_zero]; exact mul_nonneg hC2_nn (by positivity)
  · have h1n : (1 : ℝ) ∉ Ioo 1 2 := by norm_num
    have hV : 0 < zolotarevV1 θ := zolotarevV1_pos hθ
    have hxm : modeTheta 1 ℓ ε θ ≤ x := (modeTheta_one_le_modeSharp hℓ hε0 hθ).trans hx
    rw [tsJointPDFReal_of_pos hℓ, stableJointPDFReal_def, ite_eq_right h1n, ite_eq_left rfl,
      ite_eq_left ⟨hθ.1, hθ_lt⟩]
    set V := zolotarevV1 θ
    set m := modeTheta 1 ℓ ε θ
    set ξ := precisionXi 1 ℓ ε θ
    have hgamma : Real.exp (Real.pi * x / 2) * V *
        Real.exp (-(1 - ε) * (Real.exp (Real.pi * x / 2) * V)) ≤
        1 / (Real.exp 1 * (1 - ε)) := by
      have hg := rpow_mul_exp_neg_mul_le (t := Real.exp (Real.pi * x / 2) * V)
        (mul_nonneg (Real.exp_pos _).le hV.le) zero_lt_one h1ε
      rw [Real.rpow_one, Real.rpow_one, Real.exp_neg] at hg
      refine hg.trans_eq ?_; field_simp [h1ε.ne', Real.exp_ne_zero 1]
    have hm_eq : m = expTiltMode (1 / ℓ) (Real.pi / 2) (ε * V) := by
      dsimp only [m]
      rw [modeTheta_def, ite_eq_left rfl, expTiltMode_def,
        show (1 : ℝ) / (Real.pi / 2) = 2 / Real.pi by field_simp [Real.pi_ne_zero],
        show (1 / ℓ) / ((Real.pi / 2) * (ε * V)) = 2 / (ε * ℓ * Real.pi * V) by
          field_simp [hℓ.ne', Real.pi_ne_zero, hε0.ne', hV.ne']]
    have hexp_tilt := expTilt_le_explicit_quadratic (one_div_pos.mpr hℓ) Real.pi_div_two_pos
      (mul_pos hε0 hV) (hm_eq ▸ hxm)
    rw [← hm_eq] at hexp_tilt
    have hV_pi : 2 / (Real.pi * Real.exp 1) ≤ V := by
      rw [← zolotarevV1_pi_div_two]; exact zolotarevV1_pi_div_two_le hθ
    have hlog_le : Real.log ((1 / ℓ) / ((Real.pi / 2) * (ε * V))) - 1 ≤
        -(Real.log ℓ + Real.log ε) := by
      have hquot : (1 / ℓ) / ((Real.pi / 2) * (ε * V)) ≤ Real.exp 1 / (ℓ * ε) := by
        rw [show (1 / ℓ) / ((Real.pi / 2) * (ε * V)) = 2 / (ε * ℓ * Real.pi * V) by
              field_simp [hℓ.ne', Real.pi_ne_zero, hε0.ne', hV.ne'],
            show Real.exp 1 / (ℓ * ε) = 2 / (ε * ℓ * Real.pi * (2 / (Real.pi * Real.exp 1))) by
              field_simp [hℓ.ne', hε0.ne', Real.pi_ne_zero]]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left hV_pi (by positivity))
      refine (sub_le_sub_right
        (Real.log_le_log (div_pos (one_div_pos.mpr hℓ) (mul_pos Real.pi_div_two_pos
          (mul_pos hε0 hV))) hquot) 1).trans_eq ?_
      rw [Real.log_div (Real.exp_ne_zero 1) (mul_pos hℓ hε0).ne', Real.log_exp,
        Real.log_mul hℓ.ne' hε0.ne']
      ring
    have hexp_quad : tsNormConst 1 ℓ 1 *
        Real.exp (x / ℓ - (ε * V) * Real.exp (Real.pi * x / 2)) ≤
        ε ^ (-(2 / (Real.pi * ℓ))) * Real.exp (-ξ * (x - m) ^ 2 / 2) := by
      have hquad2 : x / ℓ - (ε * V) * Real.exp (Real.pi * x / 2) ≤
          (2 / (Real.pi * ℓ)) * (-(Real.log ℓ + Real.log ε)) - ξ * (x - m) ^ 2 / 2 := by
        rw [show Real.pi * x / 2 = (Real.pi / 2) * x by ring,
          show x / ℓ - (ε * V) * Real.exp ((Real.pi / 2) * x) =
            (1 / ℓ) * x - (ε * V) * Real.exp ((Real.pi / 2) * x) by ring]
        refine hexp_tilt.trans ?_
        have hmul := sub_le_sub_right
          (mul_le_mul_of_nonneg_left hlog_le
            (div_nonneg (one_div_nonneg.mpr hℓ.le) Real.pi_div_two_pos.le))
          ((1 / ℓ) * (Real.pi / 2) / 2 * (x - m) ^ 2)
        refine hmul.trans_eq ?_
        dsimp only [ξ]; rw [precisionXi_def, ite_eq_left rfl]; field_simp [hℓ.ne', Real.pi_ne_zero]
      rw [tsNormConst_one, ← Real.exp_add, Real.rpow_def_of_pos hε0, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hcancel : 1 * (2 / (ℓ * Real.pi)) * Real.log ℓ +
          (2 / (Real.pi * ℓ)) * (-(Real.log ℓ + Real.log ε)) =
          Real.log ε * -(2 / (Real.pi * ℓ)) := by field_simp [hℓ.ne', Real.pi_ne_zero]; ring
      dsimp only [ξ] at hquad2 ⊢; rw [precisionXi_def, ite_eq_left rfl] at hquad2 ⊢
      linarith [hquad2, hcancel]
    have hsqrt : Real.sqrt (2 * ξ / Real.pi) = 1 / Real.sqrt ℓ := by
      have h1 : 2 * ξ / Real.pi = 1 / ℓ := by
        dsimp only [ξ]; rw [precisionXi_def, ite_eq_left rfl]; field_simp [hℓ.ne', Real.pi_ne_zero]
      rw [h1, Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hexp_split : Real.exp (x / ℓ) * Real.exp (-Real.exp (Real.pi * x / 2) * V) =
        Real.exp (-(1 - ε) * (Real.exp (Real.pi * x / 2) * V)) *
          Real.exp (x / ℓ - (ε * V) * Real.exp (Real.pi * x / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hprod_bound := mul_le_mul hgamma hexp_quad
      (mul_nonneg (tsNormConst_pos 1 ℓ 1).le (Real.exp_pos _).le) (by positivity)
    rw [envConst2_def, ite_eq_left rfl, hsqrt]
    have h_lhs : tsNormConst 1 ℓ 1 * Real.exp (x / ℓ) *
        ((1 / 2) * Real.exp (Real.pi * x / 2) * V * Real.exp (-Real.exp (Real.pi * x / 2) * V)) =
        (1 / 2) * ((Real.exp (Real.pi * x / 2) * V *
            Real.exp (-(1 - ε) * (Real.exp (Real.pi * x / 2) * V))) *
          (tsNormConst 1 ℓ 1 * Real.exp (x / ℓ - (ε * V) * Real.exp (Real.pi * x / 2)))) := by
      have h1 : tsNormConst 1 ℓ 1 * Real.exp (x / ℓ) *
          ((1 / 2) * Real.exp (Real.pi * x / 2) * V * Real.exp (-Real.exp (Real.pi * x / 2) * V)) =
          (1 / 2) * (Real.exp (Real.pi * x / 2) * V * (tsNormConst 1 ℓ 1 *
            (Real.exp (x / ℓ) * Real.exp (-Real.exp (Real.pi * x / 2) * V)))) := by ring
      rw [h1, hexp_split]; ring
    rw [h_lhs]
    refine (mul_le_mul_of_nonneg_left hprod_bound (by norm_num)).trans_eq ?_
    field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hℓ).ne']

end MainEnvelopes

/-! ### 5. Bivariate Mixture Proposal and Global Rejection Bound (Corollary 1) -/

section BivariateProposal

/-- First mixture component density $h_1(x, \theta) = f^*(x, \theta)$ of the bivariate proposal
distribution. -/
def proposalH1PDFReal (α x θ : ℝ) : ℝ :=
  stableJointPDFReal α x θ

/-- Definitional unfolding of `proposalH1PDFReal`. -/
theorem proposalH1PDFReal_def (α x θ : ℝ) :
    proposalH1PDFReal α x θ = stableJointPDFReal α x θ := by
  unfold proposalH1PDFReal; rfl

/-- Evaluation of `proposalH1PDFReal`. -/
@[simp, grind =]
theorem proposalH1PDFReal_apply (α x θ : ℝ) :
    proposalH1PDFReal α x θ = stableJointPDFReal α x θ := by
  unfold proposalH1PDFReal; rfl

/-- Second mixture component density $h_2(x, \theta)$ on $\mathbb{R} \times \mathbb{R}$,
supported on $\theta \in (-\theta_0, \pi / 2)$ and $x > m_\epsilon(\theta)$ for
$\alpha \in [1, 2)$. -/
def proposalH2PDFReal (α ℓ ε x θ : ℝ) : ℝ :=
  if α ∈ Ico 1 2 then
    if θ ∈ Ioo (-zolotarevTheta0 α) (Real.pi / 2) ∧ modeTheta α ℓ ε θ < x then
      (α / Real.pi) *
        Real.exp (-precisionXi α ℓ ε θ * (x - modeTheta α ℓ ε θ) ^ 2 / 2) *
        Real.sqrt (2 * precisionXi α ℓ ε θ / Real.pi)
    else 0
  else 0

/-- Definitional unfolding of `proposalH2PDFReal`. -/
theorem proposalH2PDFReal_def (α ℓ ε x θ : ℝ) :
    proposalH2PDFReal α ℓ ε x θ =
      if α ∈ Ico 1 2 then
        if θ ∈ Ioo (-zolotarevTheta0 α) (Real.pi / 2) ∧ modeTheta α ℓ ε θ < x then
          (α / Real.pi) *
            Real.exp (-precisionXi α ℓ ε θ * (x - modeTheta α ℓ ε θ) ^ 2 / 2) *
            Real.sqrt (2 * precisionXi α ℓ ε θ / Real.pi)
        else 0
      else 0 := by
  unfold proposalH2PDFReal; rfl

/-- Bivariate proposal mixture density $h(x, \theta) = p_1 h_1(x, \theta) + p_2 h_2(x, \theta)$. -/
def proposalHPDFReal (α ℓ ε p₁ p₂ x θ : ℝ) : ℝ :=
  p₁ * proposalH1PDFReal α x θ + p₂ * proposalH2PDFReal α ℓ ε x θ

/-- Definitional unfolding of `proposalHPDFReal`. -/
theorem proposalHPDFReal_def (α ℓ ε p₁ p₂ x θ : ℝ) :
    proposalHPDFReal α ℓ ε p₁ p₂ x θ =
      p₁ * proposalH1PDFReal α x θ + p₂ * proposalH2PDFReal α ℓ ε x θ := by
  unfold proposalHPDFReal; rfl

/-- Bivariate proposal probability measure on $\mathbb{R} \times \mathbb{R}$ with Lebesgue density
`proposalHPDFReal α ℓ ε p₁ p₂`. -/
def proposalHMeasure (α ℓ ε p₁ p₂ : ℝ) : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity
    (fun p ↦ ENNReal.ofReal (proposalHPDFReal α ℓ ε p₁ p₂ p.1 p.2))

/-- Definitional unfolding of `proposalHMeasure`. -/
theorem proposalHMeasure_def (α ℓ ε p₁ p₂ : ℝ) :
    proposalHMeasure α ℓ ε p₁ p₂ =
      (volume.prod volume).withDensity
        (fun p ↦ ENNReal.ofReal (proposalHPDFReal α ℓ ε p₁ p₂ p.1 p.2)) := by
  unfold proposalHMeasure; rfl

/-- Overall rejection sampling constant $K = \max\{C_1 / p_1, C_2 / p_2\}$ (`Corollary 1`). -/
def rejectionConstK (α ℓ ε p₁ p₂ : ℝ) : ℝ :=
  max (envConst1 α ℓ ε / p₁) (envConst2 α ℓ ε / p₂)

/-- Definitional unfolding of `rejectionConstK`. -/
theorem rejectionConstK_def (α ℓ ε p₁ p₂ : ℝ) :
    rejectionConstK α ℓ ε p₁ p₂ = max (envConst1 α ℓ ε / p₁) (envConst2 α ℓ ε / p₂) := by
  unfold rejectionConstK; rfl

private lemma precisionXi_pos_of_mem {α ℓ ε θ : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ) (hε : 0 < ε)
    (hθ : θ ∈ Ioc (-zolotarevTheta0 α) (Real.pi / 2)) :
    0 < precisionXi α ℓ ε θ := by
  rcases eq_or_lt_of_le hα.1 with rfl | hgt
  · rw [precisionXi_def, ite_eq_left rfl]; positivity
  · rw [precisionXi_def, ite_eq_right hgt.ne']
    have hα1 : 0 < α - 1 := sub_pos.mpr hgt
    have hα0 : 0 < α := zero_lt_one.trans hgt
    have hV : 0 < zolotarevV α θ := zolotarevV_pos_of_mem_Ioc_right ⟨hgt, hα.2⟩ hθ
    positivity

/-- Away from the null boundary $\theta = \pi / 2$, `proposalH2PDFReal α ℓ ε x θ` agrees
pointwise with the conditional shifted half-normal mixture density `halfNormalMixturePDFReal`. -/
theorem proposalH2PDFReal_eq_halfNormalMixturePDFReal {α ℓ ε x θ : ℝ} (hα : α ∈ Ico 1 2)
    (hℓ : 0 < ℓ) (hε : ε ∈ Ioo 0 1) (hθ : θ ≠ Real.pi / 2) :
    proposalH2PDFReal α ℓ ε x θ =
      halfNormalMixturePDFReal (-zolotarevTheta0 α) (Real.pi / 2)
        (modeTheta α ℓ ε) (fun θ ↦ 1 / Real.sqrt (precisionXi α ℓ ε θ)) x θ := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα.1
  have hlen : (Real.pi / 2 - -zolotarevTheta0 α)⁻¹ = α / Real.pi := by
    rw [zolotarevTheta0_def]; field_simp [hα0.ne', Real.pi_ne_zero]; ring
  rw [proposalH2PDFReal_def, ite_eq_left hα, halfNormalMixturePDFReal_def]
  by_cases hθ_ioc : θ ∈ Ioc (-zolotarevTheta0 α) (Real.pi / 2)
  · have hξ : 0 < precisionXi α ℓ ε θ := precisionXi_pos_of_mem hα hℓ hε.1 hθ_ioc
    have hσ : 0 < 1 / Real.sqrt (precisionXi α ℓ ε θ) := one_div_pos.mpr (Real.sqrt_pos.mpr hξ)
    have hσ_sq : (1 / Real.sqrt (precisionXi α ℓ ε θ)) ^ 2 = (precisionXi α ℓ ε θ)⁻¹ := by
      rw [div_pow, one_pow, Real.sq_sqrt hξ.le, inv_eq_one_div]
    rw [ite_eq_left hθ_ioc, hlen]
    by_cases hx : modeTheta α ℓ ε θ < x
    · rw [ite_eq_left ⟨⟨hθ_ioc.1, lt_of_le_of_ne hθ_ioc.2 hθ⟩, hx⟩,
        shiftedHalfNormalPDFReal_of_pos hσ hx, hσ_sq,
        show 2 / (Real.pi * (precisionXi α ℓ ε θ)⁻¹) = 2 * precisionXi α ℓ ε θ / Real.pi by
          field_simp [Real.pi_ne_zero, hξ.ne'],
        show -(x - modeTheta α ℓ ε θ) ^ 2 / (2 * (precisionXi α ℓ ε θ)⁻¹) =
          -precisionXi α ℓ ε θ * (x - modeTheta α ℓ ε θ) ^ 2 / 2 by field_simp [hξ.ne']]
      ring
    · rw [ite_eq_right (fun h ↦ hx h.2), shiftedHalfNormalPDFReal_of_le (not_lt.mp hx), mul_zero]
  · rw [ite_eq_right (fun h ↦ hθ_ioc ⟨h.1.1, h.1.2.le⟩), ite_eq_right hθ_ioc]

/-- Nonnegativity of `proposalH2PDFReal` everywhere on $\mathbb{R} \times \mathbb{R}$. -/
theorem proposalH2PDFReal_nonneg (α ℓ ε x θ : ℝ) : 0 ≤ proposalH2PDFReal α ℓ ε x θ := by
  rw [proposalH2PDFReal_def]
  split_ifs with hα hcond
  · have hα0 : 0 < α := zero_lt_one.trans_le hα.1; positivity
  · exact le_rfl
  · exact le_rfl

private lemma measurable_zolotarevV (α : ℝ) : Measurable (zolotarevV α) := by
  rw [show zolotarevV α = _ from funext (zolotarevV_def α)]
  exact Measurable.ite (measurableSet_singleton _) measurable_const (by fun_prop)

private lemma measurable_modeTheta (α ℓ ε : ℝ) : Measurable (modeTheta α ℓ ε) := by
  have hV := measurable_zolotarevV α
  have hV1 : Measurable zolotarevV1 := by
    rw [show zolotarevV1 = _ from funext fun θ ↦ by rw [zolotarevV1_def, Real.tan_eq_sin_div_cos]]
    exact Measurable.ite (measurableSet_singleton _) measurable_const (by fun_prop)
  by_cases hα : α = 1
  · rw [show modeTheta α ℓ ε = _ from funext fun θ ↦ by rw [hα, modeTheta_def, ite_eq_left rfl]]
    fun_prop
  · rw [show modeTheta α ℓ ε = _ from funext fun θ ↦ by rw [modeTheta_def, ite_eq_right hα]]
    fun_prop

private lemma measurable_precisionXi (α ℓ ε : ℝ) : Measurable (precisionXi α ℓ ε) := by
  have hV := measurable_zolotarevV α
  by_cases hα : α = 1
  · rw [show precisionXi α ℓ ε = _ from
      funext fun θ ↦ by rw [hα, precisionXi_def, ite_eq_left rfl]]
    exact measurable_const
  · rw [show precisionXi α ℓ ε = _ from funext fun θ ↦ by rw [precisionXi_def, ite_eq_right hα]]
    fun_prop

/-- Joint Borel measurability of `proposalH2PDFReal α ℓ ε` on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem measurable_proposalH2PDFReal (α ℓ ε : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ proposalH2PDFReal α ℓ ε p.1 p.2) := by
  have hμ := measurable_modeTheta α ℓ ε
  have hξ := measurable_precisionXi α ℓ ε
  by_cases hα : α ∈ Ico 1 2
  · rw [show (fun p : ℝ × ℝ ↦ proposalH2PDFReal α ℓ ε p.1 p.2) = _ from
      funext fun p ↦ by rw [proposalH2PDFReal_def, ite_eq_left hα]]
    exact Measurable.ite ((measurableSet_Ioo.preimage measurable_snd).inter
      (measurableSet_lt (hμ.comp measurable_snd) measurable_fst)) (by fun_prop) measurable_const
  · rw [show (fun p : ℝ × ℝ ↦ proposalH2PDFReal α ℓ ε p.1 p.2) = _ from
      funext fun p ↦ by rw [proposalH2PDFReal_def, ite_eq_right hα]]
    exact measurable_const

private lemma proposalH2PDFReal_ae_eq_halfNormalMixture {α ℓ ε : ℝ} (hα : α ∈ Ico 1 2)
    (hℓ : 0 < ℓ) (hε : ε ∈ Ioo 0 1) :
    (fun p : ℝ × ℝ ↦ proposalH2PDFReal α ℓ ε p.1 p.2) =ᵐ[volume.prod volume]
      fun p : ℝ × ℝ ↦ halfNormalMixturePDFReal (-zolotarevTheta0 α) (Real.pi / 2)
        (modeTheta α ℓ ε) (fun θ ↦ 1 / Real.sqrt (precisionXi α ℓ ε θ)) p.1 p.2 := by
  have hnull : (volume.prod volume) {p : ℝ × ℝ | p.2 = Real.pi / 2} = 0 := by
    rw [show {p : ℝ × ℝ | p.2 = Real.pi / 2} = univ ×ˢ {Real.pi / 2} by ext p; simp,
      Measure.prod_prod, measure_singleton, mul_zero]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
  exact proposalH2PDFReal_eq_halfNormalMixturePDFReal hα hℓ hε hp

private lemma zolotarevTheta0_pos_of_Ico {α : ℝ} (hα : α ∈ Ico 1 2) : 0 < zolotarevTheta0 α := by
  rcases eq_or_lt_of_le hα.1 with rfl | hgt
  · rw [zolotarevTheta0_one]; exact Real.pi_div_two_pos
  · exact zolotarevTheta0_pos ⟨hgt, hα.2⟩

/-- Product-Lebesgue integrability of `proposalH2PDFReal α ℓ ε` on $\mathbb{R} \times \mathbb{R}$
for $\alpha \in [1, 2)$, $\ell > 0$, and $\varepsilon \in (0, 1)$. -/
theorem integrable_proposalH2PDFReal {α ℓ ε : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ)
    (hε : ε ∈ Ioo 0 1) :
    Integrable (fun p : ℝ × ℝ ↦ proposalH2PDFReal α ℓ ε p.1 p.2) := by
  have hab : -zolotarevTheta0 α < Real.pi / 2 := by
    linarith [zolotarevTheta0_pos_of_Ico hα, Real.pi_div_two_pos]
  rw [Measure.volume_eq_prod]
  exact (integrable_halfNormalMixturePDFReal hab (measurable_modeTheta α ℓ ε)
    (measurable_const.div (measurable_precisionXi α ℓ ε).sqrt)
    (fun θ hθ ↦ one_div_pos.mpr (Real.sqrt_pos.mpr (precisionXi_pos_of_mem hα hℓ hε.1 hθ)))).congr
    (proposalH2PDFReal_ae_eq_halfNormalMixture hα hℓ hε).symm

/-- Total integral of `proposalH2PDFReal α ℓ ε` over $\mathbb{R} \times \mathbb{R}$ equals $1$
for $\alpha \in [1, 2)$, $\ell > 0$, and $\varepsilon \in (0, 1)$. -/
theorem integral_proposalH2PDFReal {α ℓ ε : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ)
    (hε : ε ∈ Ioo 0 1) :
    ∫ p : ℝ × ℝ, proposalH2PDFReal α ℓ ε p.1 p.2 = 1 := by
  have hab : -zolotarevTheta0 α < Real.pi / 2 := by
    linarith [zolotarevTheta0_pos_of_Ico hα, Real.pi_div_two_pos]
  rw [Measure.volume_eq_prod,
    integral_congr_ae (proposalH2PDFReal_ae_eq_halfNormalMixture hα hℓ hε),
    ← Measure.volume_eq_prod]
  exact integral_halfNormalMixturePDFReal hab (measurable_modeTheta α ℓ ε)
    (measurable_const.div (measurable_precisionXi α ℓ ε).sqrt)
    (fun θ hθ ↦ one_div_pos.mpr (Real.sqrt_pos.mpr (precisionXi_pos_of_mem hα hℓ hε.1 hθ)))

/-- Nonnegativity of `proposalHPDFReal` when $p_1, p_2 \ge 0$. -/
theorem proposalHPDFReal_nonneg {α ℓ ε p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (x θ : ℝ) :
    0 ≤ proposalHPDFReal α ℓ ε p₁ p₂ x θ := by
  rw [proposalHPDFReal_def, proposalH1PDFReal_apply]
  exact add_nonneg (mul_nonneg hp₁ (stableJointPDFReal_nonneg α x θ))
    (mul_nonneg hp₂ (proposalH2PDFReal_nonneg α ℓ ε x θ))

private lemma proposalHPDFReal_fn_eq (α ℓ ε p₁ p₂ : ℝ) :
    (fun p : ℝ × ℝ ↦ proposalHPDFReal α ℓ ε p₁ p₂ p.1 p.2) =
      fun p ↦ p₁ * stableJointPDFReal α p.1 p.2 + p₂ * proposalH2PDFReal α ℓ ε p.1 p.2 := by
  funext p; rw [proposalHPDFReal_def, proposalH1PDFReal_apply]

/-- Joint Borel measurability of `proposalHPDFReal α ℓ ε p₁ p₂` on
$\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem measurable_proposalHPDFReal (α ℓ ε p₁ p₂ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ proposalHPDFReal α ℓ ε p₁ p₂ p.1 p.2) := by
  rw [proposalHPDFReal_fn_eq]; fun_prop

/-- Product-Lebesgue integrability of `proposalHPDFReal α ℓ ε p₁ p₂` on
$\mathbb{R} \times \mathbb{R}$ for $\alpha \in [1, 2)$, $\ell > 0$, and $\varepsilon \in (0, 1)$. -/
theorem integrable_proposalHPDFReal {α ℓ ε : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ)
    (hε : ε ∈ Ioo 0 1) (p₁ p₂ : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ proposalHPDFReal α ℓ ε p₁ p₂ p.1 p.2) := by
  rw [proposalHPDFReal_fn_eq]
  exact ((integrable_stableJointPDFReal α).const_mul p₁).add
    ((integrable_proposalH2PDFReal hα hℓ hε).const_mul p₂)

private lemma integrable_proposalHPDFReal_prod {α ℓ ε : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ)
    (hε : ε ∈ Ioo 0 1) (p₁ p₂ : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ proposalHPDFReal α ℓ ε p₁ p₂ p.1 p.2) (volume.prod volume) :=
  (Measure.volume_eq_prod (α := ℝ) (β := ℝ)) ▸ integrable_proposalHPDFReal hα hℓ hε p₁ p₂

/-- Total integral of `proposalHPDFReal α ℓ ε p₁ p₂` over $\mathbb{R} \times \mathbb{R}$ equals $1$
for $\alpha \in [1, 2)$, $\ell > 0$, $\varepsilon \in (0, 1)$, and $p_1 + p_2 = 1$. -/
theorem integral_proposalHPDFReal {α ℓ ε p₁ p₂ : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ)
    (hε : ε ∈ Ioo 0 1) (hp : p₁ + p₂ = 1) :
    ∫ p : ℝ × ℝ, proposalHPDFReal α ℓ ε p₁ p₂ p.1 p.2 = 1 := by
  rw [proposalHPDFReal_fn_eq, integral_add ((integrable_stableJointPDFReal α).const_mul p₁)
      ((integrable_proposalH2PDFReal hα hℓ hε).const_mul p₂),
    integral_const_mul, integral_const_mul,
    integral_stableJointPDFReal hα, integral_proposalH2PDFReal hα hℓ hε]
  linarith

/-- For $\alpha \in [1, 2)$, $\ell > 0$, $\varepsilon \in (0, 1)$, $p_1, p_2 \ge 0$, and
$p_1 + p_2 = 1$, `proposalHMeasure α ℓ ε p₁ p₂` is a probability measure on
$\mathbb{R} \times \mathbb{R}$. -/
theorem isProbabilityMeasure_proposalHMeasure {α ℓ ε p₁ p₂ : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ)
    (hε : ε ∈ Ioo 0 1) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ = 1) :
    IsProbabilityMeasure (proposalHMeasure α ℓ ε p₁ p₂) :=
  ⟨by rw [proposalHMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_proposalHPDFReal_prod hα hℓ hε p₁ p₂)
      (ae_of_all _ fun p ↦ proposalHPDFReal_nonneg hp₁ hp₂ p.1 p.2),
    ← Measure.volume_eq_prod, integral_proposalHPDFReal hα hℓ hε hp, ENNReal.ofReal_one]⟩

/-- **Corollary 1**: For $\alpha \in [1, 2)$, $\ell > 0$, $\varepsilon \in (0, 1)$, and
$p_1, p_2 > 0$, $g^*(x, \theta) \le K h(x, \theta)$ everywhere on $\mathbb{R} \times \mathbb{R}$. -/
theorem tsJointPDFReal_le_rejectionConstK_mul_proposalHPDFReal {α ℓ ε p₁ p₂ x θ : ℝ}
    (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ) (hε : ε ∈ Ioo 0 1) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    tsJointPDFReal α ℓ x θ ≤
      rejectionConstK α ℓ ε p₁ p₂ * proposalHPDFReal α ℓ ε p₁ p₂ x θ := by
  set K := rejectionConstK α ℓ ε p₁ p₂
  have hK1 : envConst1 α ℓ ε ≤ K * p₁ := (div_le_iff₀ hp₁).mp (le_max_left _ _)
  have hK2 : envConst2 α ℓ ε ≤ K * p₂ := (div_le_iff₀ hp₂).mp (le_max_right _ _)
  have hK_nn : 0 ≤ K :=
    (div_pos (by rw [envConst1_def]; exact mul_pos (tsNormConst_pos _ _ _) (Real.exp_pos _))
      hp₁).le.trans (le_max_left _ _)
  by_cases hx : x ≤ modeSharp α ℓ ε
  · have h2 : 0 ≤ K * (p₂ * proposalH2PDFReal α ℓ ε x θ) :=
      mul_nonneg hK_nn (mul_nonneg hp₂.le (proposalH2PDFReal_nonneg α ℓ ε x θ))
    have h1 := mul_le_mul_of_nonneg_right hK1 (stableJointPDFReal_nonneg α x θ)
    have h0 := tsJointPDFReal_le_envConst1_mul_stableJointPDFReal (θ := θ) hℓ hx
    rw [proposalHPDFReal_def, proposalH1PDFReal_apply]; linarith
  · have hx_ge : modeSharp α ℓ ε ≤ x := le_of_not_ge hx
    by_cases hθ : θ ∈ Ioo (-zolotarevTheta0 α) (Real.pi / 2)
    · have hxm : modeTheta α ℓ ε θ < x := by
        rcases eq_or_lt_of_le hα.1 with rfl | hgt
        · rw [zolotarevTheta0_one, ← neg_div] at hθ
          exact (modeTheta_one_le_modeSharp hℓ hε.1 ⟨hθ.1, hθ.2.le⟩).trans_lt (not_le.mp hx)
        · exact (modeTheta_le_modeSharp ⟨hgt, hα.2⟩ hℓ hε.1 ⟨hθ.1, hθ.2.le⟩).trans_lt (not_le.mp hx)
      have hh2 : proposalH2PDFReal α ℓ ε x θ =
          (α / Real.pi) * Real.exp (-precisionXi α ℓ ε θ * (x - modeTheta α ℓ ε θ) ^ 2 / 2) *
            Real.sqrt (2 * precisionXi α ℓ ε θ / Real.pi) := by
        rw [proposalH2PDFReal_def, ite_eq_left hα, ite_eq_left ⟨hθ, hxm⟩]
      have hbound2 : tsJointPDFReal α ℓ x θ ≤ envConst2 α ℓ ε * proposalH2PDFReal α ℓ ε x θ := by
        rw [hh2]
        rcases eq_or_lt_of_le hα.1 with rfl | hgt
        · rw [zolotarevTheta0_one, ← neg_div] at hθ
          exact tsJointPDFReal_one_le_halfNormal hℓ hε hx_ge ⟨hθ.1, hθ.2.le⟩
        · exact tsJointPDFReal_le_halfNormal_of_gt_one ⟨hgt, hα.2⟩ hℓ hε hx_ge ⟨hθ.1, hθ.2.le⟩
      have h1 : 0 ≤ K * (p₁ * proposalH1PDFReal α x θ) :=
        mul_nonneg hK_nn (mul_nonneg hp₁.le (stableJointPDFReal_nonneg α x θ))
      have h2 := mul_le_mul_of_nonneg_right hK2 (proposalH2PDFReal_nonneg α ℓ ε x θ)
      rw [proposalHPDFReal_def]; linarith
    · have hg0 : tsJointPDFReal α ℓ x θ = 0 := by
        rw [tsJointPDFReal_of_pos hℓ]
        rcases eq_or_lt_of_le hα.1 with rfl | hgt
        · have hθ' : θ ∉ Ioo (-Real.pi / 2) (Real.pi / 2) := by
            rwa [zolotarevTheta0_one, ← neg_div] at hθ
          have h1n : (1 : ℝ) ∉ Ioo 1 2 := by norm_num
          rw [stableJointPDFReal_def, ite_eq_right h1n, ite_eq_left rfl, ite_eq_right hθ', mul_zero]
        · have hx1 : 1 ≤ x := by
            rw [modeSharp_def, ite_eq_right hgt.ne'] at hx_ge; exact (le_max_right _ _).trans hx_ge
          have hα' : α ∈ Ioo 1 2 := ⟨hgt, hα.2⟩
          rw [stableJointPDFReal_def, ite_eq_left hα', ite_eq_right (fun h ↦ hθ h.2),
            ite_eq_right (fun h ↦ not_lt.mpr (zero_lt_one.trans_le hx1).le h.1), mul_zero]
      rw [hg0]; exact mul_nonneg hK_nn (proposalHPDFReal_nonneg hp₁.le hp₂.le x θ)

/-- The rejection constant $K$ automatically satisfies $K \ge 1$. -/
theorem one_le_rejectionConstK {α ℓ ε p₁ p₂ : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ)
    (hε : ε ∈ Ioo 0 1) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1) :
    1 ≤ rejectionConstK α ℓ ε p₁ p₂ :=
  one_le_of_density_envelope (integrable_tsJointPDFReal_prod hα hℓ)
    (integrable_proposalHPDFReal_prod hα hℓ hε p₁ p₂)
    (integral_tsJointPDFReal hα hℓ) (integral_proposalHPDFReal hα hℓ hε hp)
    (fun p ↦ tsJointPDFReal_le_rejectionConstK_mul_proposalHPDFReal hα hℓ hε hp₁ hp₂
      (x := p.1) (θ := p.2))

end BivariateProposal

/-! ### 6. Small-`ℓ` Divergence and Aggregation Refinement Benchmark (Section 5) -/

section RefinementBenchmark

/-- **Section 5 small-$\ell$ divergence**: For $\alpha \in [1, 2)$ and $\varepsilon \in (0, 1)$,
the envelope constant $C_1(\ell)$ diverges to $+\infty$ as $\ell \to 0^+$. -/
theorem tendsto_envConst1_atTop_nhdsGT_zero {α ε : ℝ} (hα : α ∈ Ico 1 2) (hε : ε ∈ Ioo 0 1) :
    Tendsto (fun ℓ ↦ envConst1 α ℓ ε) (𝓝[>] 0) atTop := by
  rcases eq_or_lt_of_le hα.1 with rfl | hgt
  · have hlog : 0 < 1 - Real.log ε := by linarith [Real.log_neg hε.1 hε.2]
    refine (Real.tendsto_exp_atTop.comp
      (tendsto_const_nhds.pos_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero :
        Tendsto (fun ℓ : ℝ ↦ (2 / Real.pi) * (1 - Real.log ε) * ℓ⁻¹) (𝓝[>] 0) atTop)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ℓ (hℓ : 0 < ℓ)
    rw [envConst1_one_eq hℓ hε.1]
    exact congrArg Real.exp
      (by rw [div_eq_mul_inv (2 : ℝ) (Real.pi * ℓ), div_eq_mul_inv (2 : ℝ) Real.pi, mul_inv]; ring)
  · have hα' : α ∈ Ioo 1 2 := ⟨hgt, hα.2⟩
    have hα0 : 0 < α := zero_lt_one.trans hgt
    have hα1 : 0 < α - 1 := sub_pos.mpr hgt
    have hc : 0 < |Real.cos (Real.pi * α / 2)| := abs_cos_pi_mul_div_two_pos hα'
    have hε_gt_one : 1 < ε ^ (-(α - 1)) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg hε.1 hε.2 (neg_lt_zero.mpr hα1)
    have hM : 0 < (ε ^ (-(α - 1)) * α - 1) / |Real.cos (Real.pi * α / 2)| :=
      div_pos (by nlinarith) hc
    have hpow0 : Tendsto (fun ℓ : ℝ ↦ ℓ ^ α) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa [Real.zero_rpow hα0.ne'] using
          ((continuous_id.rpow_const fun _ ↦ Or.inr hα0.le).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ℓ (hℓ : 0 < ℓ); exact Real.rpow_pos_of_pos hℓ α
    refine tendsto_atTop_mono' _ ?_ (Real.tendsto_exp_atTop.comp
      (tendsto_const_nhds.pos_mul_atTop hM (tendsto_inv_nhdsGT_zero.comp hpow0)))
    filter_upwards [self_mem_nhdsWithin] with ℓ (hℓ : 0 < ℓ)
    rw [envConst1_def, tsNormConst_eq_exp_neg_abs_cos hα' hℓ, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hle_sharp : modeStar α ℓ ε ≤ modeSharp α ℓ ε := by
      rw [modeSharp_def, ite_eq_right hgt.ne']; exact le_max_left _ _
    have hsplit : modeStar α ℓ ε / ℓ =
        (ε ^ (-(α - 1)) * α) / |Real.cos (Real.pi * α / 2)| * (ℓ ^ α)⁻¹ := by
      rw [modeStar_def, Real.mul_rpow hℓ.le hε.1.le,
        show ℓ ^ (-(α - 1)) * ε ^ (-(α - 1)) * (α / |Real.cos (Real.pi * α / 2)|) / ℓ =
          (ε ^ (-(α - 1)) * α) / |Real.cos (Real.pi * α / 2)| * (ℓ ^ (-(α - 1)) * ℓ⁻¹) by ring,
        ← Real.rpow_neg_one, ← Real.rpow_add hℓ, show -(α - 1) + -1 = -α by ring,
        Real.rpow_neg hℓ.le]
    calc
      ((ε ^ (-(α - 1)) * α - 1) / |Real.cos (Real.pi * α / 2)|) * (ℓ ^ α)⁻¹
        = -1 / (ℓ ^ α * |Real.cos (Real.pi * α / 2)|) + modeStar α ℓ ε / ℓ := by rw [hsplit]; ring
      _ ≤ -1 / (ℓ ^ α * |Real.cos (Real.pi * α / 2)|) + modeSharp α ℓ ε / ℓ := by gcongr

private lemma abs_cos_three_pi_div_four :
    |Real.cos (Real.pi * (3 / 2 : ℝ) / 2)| = 1 / Real.sqrt 2 := by
  rw [show Real.pi * (3 / 2 : ℝ) / 2 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, abs_neg,
    Real.cos_pi_div_four, abs_of_pos (div_pos (Real.sqrt_pos.mpr zero_lt_two) zero_lt_two)]
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; exact Real.sq_sqrt zero_le_two

private lemma modeStar_three_halves {ℓ : ℝ} (hℓ : 0 < ℓ) :
    modeStar (3 / 2) ℓ (19 / 20) = 3 * Real.sqrt 10 / (Real.sqrt 19 * Real.sqrt ℓ) := by
  rw [modeStar_def, abs_cos_three_pi_div_four,
    show -((3 / 2 : ℝ) - 1) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow, Real.sqrt_mul hℓ.le, Real.sqrt_div (by norm_num),
    show Real.sqrt 20 = 2 * Real.sqrt 5 by
      rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]]
  have h25 : Real.sqrt 2 * Real.sqrt 5 = Real.sqrt 10 := by
    rw [← Real.sqrt_mul zero_le_two]; norm_num
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne',
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 19)).ne', (Real.sqrt_pos.mpr hℓ).ne']
  linear_combination h25

private lemma envConst1_three_halves_eq {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hm : 1 ≤ modeStar (3 / 2) ℓ (19 / 20)) :
    envConst1 (3 / 2) ℓ (19 / 20) =
      Real.exp ((3 * Real.sqrt 10 - Real.sqrt 38) / (Real.sqrt 19 * ℓ ^ (3 / 2 : ℝ))) := by
  have hα : (3 / 2 : ℝ) ∈ Ioo 1 2 := by norm_num
  rw [envConst1_def, tsNormConst_eq_exp_neg_abs_cos hα hℓ, modeSharp_def,
    ite_eq_right (by norm_num), max_eq_left hm, modeStar_three_halves hℓ,
    abs_cos_three_pi_div_four, ← Real.exp_add]
  congr 1
  have hℓ_pow : ℓ ^ (3 / 2 : ℝ) = ℓ * Real.sqrt ℓ := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hℓ, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have h2_19 : Real.sqrt 2 * Real.sqrt 19 = Real.sqrt 38 := by
    rw [← Real.sqrt_mul zero_le_two]; norm_num
  rw [hℓ_pow]
  field_simp [hℓ.ne', (Real.sqrt_pos.mpr hℓ).ne',
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 19)).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
  rw [h2_19]; ring

private lemma sqrt_benchmark_bounds :
    ((31622 / 10000 : ℝ) < Real.sqrt 10 ∧ Real.sqrt 10 < 31623 / 10000) ∧
      ((61644 / 10000 : ℝ) < Real.sqrt 38 ∧ Real.sqrt 38 < 61645 / 10000) ∧
      ((23874 / 1000 : ℝ) < Real.sqrt 570 ∧ Real.sqrt 570 < 23875 / 1000) := by
  refine ⟨⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩,
    ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩,
    ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩⟩

private lemma exp_231_div_50_gt_100 : (100 : ℝ) < Real.exp (231 / 50) := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 231 / 250) 8
  have hsum_gt : (2519 / 1000 : ℝ) < ∑ i ∈ Finset.range 8, (231 / 250 : ℝ) ^ i / i.factorial := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h5 : (100 : ℝ) < (Real.exp (231 / 250)) ^ 5 :=
    (by norm_num : (100 : ℝ) < (2519 / 1000 : ℝ) ^ 5).trans
      (pow_lt_pow_left₀ (hsum_gt.trans_le hsum) (by norm_num) (by norm_num))
  rwa [← Real.exp_nat_mul, show (5 : ℕ) * (231 / 250 : ℝ) = 231 / 50 by norm_num] at h5

private lemma exp_2321_div_1000_lt : Real.exp (2321 / 1000) < 21 / 2 := by
  set y := Real.exp (2321 / 256000)
  have hy : y < 100916 / 100000 := by
    have h := Real.add_one_le_exp (-(2321 / 256000 : ℝ))
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h; linarith
  have hstep : ∀ {k : ℕ} {b c : ℝ}, y ^ k < b → b ^ 2 < c → y ^ (2 * k) < c := by
    intro k b c hk hbc; rw [mul_comm, pow_mul]
    exact (pow_lt_pow_left₀ hk (by positivity) (by norm_num)).trans hbc
  have h16 := hstep (hstep (hstep (hstep (k := 1) (by simpa using hy)
    (by norm_num : (100916 / 100000 : ℝ) ^ 2 < 101841 / 100000))
    (by norm_num : (101841 / 100000 : ℝ) ^ 2 < 103716 / 100000))
    (by norm_num : (103716 / 100000 : ℝ) ^ 2 < 107571 / 100000))
    (by norm_num : (107571 / 100000 : ℝ) ^ 2 < 115716 / 100000)
  have h256 := hstep (hstep (hstep (hstep h16
    (by norm_num : (115716 / 100000 : ℝ) ^ 2 < 133902 / 100000))
    (by norm_num : (133902 / 100000 : ℝ) ^ 2 < 179298 / 100000))
    (by norm_num : (179298 / 100000 : ℝ) ^ 2 < 32148 / 10000))
    (by norm_num : (32148 / 10000 : ℝ) ^ 2 < 21 / 2)
  dsimp only [y] at h256
  rwa [← Real.exp_nat_mul, show (256 : ℕ) * (2321 / 256000 : ℝ) = 2321 / 1000 by norm_num] at h256

private lemma denom_three_tenths_eq :
    Real.sqrt 19 * (3 / 10 : ℝ) ^ (3 / 2 : ℝ) = (3 / 100) * Real.sqrt 570 := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 10),
    Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num)]
  have h19_3 : Real.sqrt 19 * Real.sqrt 3 = Real.sqrt 57 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h57_10 : Real.sqrt 57 * Real.sqrt 10 = Real.sqrt 570 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h10 : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 10)).ne']
  rw [h19_3, ← h57_10,
    show 10 * Real.sqrt 10 * (Real.sqrt 57 * Real.sqrt 10) =
      10 * Real.sqrt 57 * (Real.sqrt 10 * Real.sqrt 10) by ring, h10]; ring

private lemma benchmark_direct_gt_200 :
    (200 : ℝ) < rejectionConstK (3 / 2) (3 / 10) (19 / 20) (1 / 2) (1 / 2) := by
  have hℓ : (0 : ℝ) < 3 / 10 := by norm_num
  have hm_gt1 : (1 : ℝ) ≤ modeStar (3 / 2) (3 / 10) (19 / 20) := by
    rw [modeStar_three_halves hℓ, le_div_iff₀ (by positivity), one_mul]
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 19),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10), Real.sq_sqrt hℓ.le]; norm_num
  have hc1 := envConst1_three_halves_eq hℓ hm_gt1
  rw [denom_three_tenths_eq] at hc1
  obtain ⟨⟨h10_lo, _⟩, ⟨_, h38_hi⟩, ⟨_, h570_hi⟩⟩ := sqrt_benchmark_bounds
  have h100 : (100 : ℝ) < envConst1 (3 / 2) (3 / 10) (19 / 20) := by
    rw [hc1]; exact exp_231_div_50_gt_100.trans
      (Real.exp_lt_exp.mpr (by rw [lt_div_iff₀ (by positivity)]; nlinarith))
  rw [rejectionConstK_def]; exact lt_sup_of_lt_left (by linarith)

private lemma benchmark_agg_lt_42 :
    2 * rejectionConstK (3 / 2) ((2 : ℝ) ^ ((2 : ℝ) / 3) * (3 / 10)) (19 / 20) (1 / 2) (1 / 2) <
      42 := by
  have hα : (3 / 2 : ℝ) ∈ Ioo 1 2 := by norm_num
  set ℓ₂ : ℝ := (2 : ℝ) ^ ((2 : ℝ) / 3) * (3 / 10)
  have hℓ₂ : 0 < ℓ₂ := by positivity
  have hℓ₂_pow : ℓ₂ ^ (3 / 2 : ℝ) = 2 * (3 / 10 : ℝ) ^ (3 / 2 : ℝ) := by
    dsimp only [ℓ₂]
    rw [Real.mul_rpow (by positivity) (by norm_num), ← Real.rpow_mul zero_le_two,
      show ((2 : ℝ) / 3) * (3 / 2) = 1 by norm_num, Real.rpow_one]
  have hm_gt1 : (1 : ℝ) ≤ modeStar (3 / 2) ℓ₂ (19 / 20) := by
    rw [modeStar_three_halves hℓ₂, le_div_iff₀ (by positivity), one_mul]
    have h2_lt : (2 : ℝ) ^ ((2 : ℝ) / 3) < 5 / 3 := by
      refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        show ((2 : ℝ) / 3) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    have hℓ₂_lt : ℓ₂ < 1 / 2 := by dsimp only [ℓ₂]; linarith
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 19),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10), Real.sq_sqrt hℓ₂.le]; nlinarith
  have hc1 := envConst1_three_halves_eq hℓ₂ hm_gt1
  rw [hℓ₂_pow, ← mul_assoc (Real.sqrt 19), mul_comm (Real.sqrt 19) 2, mul_assoc 2,
    denom_three_tenths_eq] at hc1
  obtain ⟨⟨_, h10_hi⟩, ⟨h38_lo, _⟩, ⟨h570_lo, _⟩⟩ := sqrt_benchmark_bounds
  have hc1_lt : envConst1 (3 / 2) ℓ₂ (19 / 20) < 21 / 2 := by
    rw [hc1]
    exact (Real.exp_lt_exp.mpr (by rw [div_lt_iff₀ (by positivity)]; nlinarith)).trans
      exp_2321_div_1000_lt
  have hc2_lt : envConst2 (3 / 2) ℓ₂ (19 / 20) < 21 / 2 := by
    rw [envConst2_def, ite_eq_right (by norm_num), tsNormConst_eq_exp_neg_abs_cos hα hℓ₂,
      abs_cos_three_pi_div_four, hℓ₂_pow, ← Real.exp_mul]
    have h1 : Real.exp (-1 / (2 * (3 / 10 : ℝ) ^ (3 / 2 : ℝ) * (1 / Real.sqrt 2)) *
        (1 - (19 / 20 : ℝ) ^ (1 - (3 / 2 : ℝ)))) ≤ 6 / 5 := by
      have hsq2019 : (19 / 20 : ℝ) ^ (1 - (3 / 2 : ℝ)) = Real.sqrt (20 / 19) := by
        rw [show (1 : ℝ) - 3 / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
          ← Real.inv_rpow (by norm_num), inv_div, ← Real.sqrt_eq_rpow]
      have hbase_gt : (23 / 100 : ℝ) < 2 * (3 / 10 : ℝ) ^ (3 / 2 : ℝ) * (1 / Real.sqrt 2) := by
        rw [show 2 * (3 / 10 : ℝ) ^ (3 / 2 : ℝ) * (1 / Real.sqrt 2) =
            (3 / 5) * Real.sqrt (3 / 20) by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
            Real.rpow_one, ← Real.sqrt_eq_rpow, one_div, ← Real.sqrt_inv,
            ← mul_assoc (2 : ℝ) (3 / 10), mul_assoc (2 * (3 / 10)),
            ← Real.sqrt_mul (by norm_num)]; norm_num]
        linarith [(Real.lt_sqrt (by norm_num)).mpr (by norm_num : (387 / 1000 : ℝ) ^ 2 < 3 / 20)]
      have hexp_arg : -1 / (2 * (3 / 10 : ℝ) ^ (3 / 2 : ℝ) * (1 / Real.sqrt 2)) *
          (1 - (19 / 20 : ℝ) ^ (1 - (3 / 2 : ℝ))) ≤ 1 / 6 := by
        rw [hsq2019, neg_div]
        have hsq2019_lt : Real.sqrt (20 / 19) < 103 / 100 :=
          (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
        have hpos1 : 0 < 1 / (2 * (3 / 10 : ℝ) ^ (3 / 2 : ℝ) * (1 / Real.sqrt 2)) := by positivity
        have hcoeff : 1 / (2 * (3 / 10 : ℝ) ^ (3 / 2 : ℝ) * (1 / Real.sqrt 2)) < 100 / 23 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hpos2 : 0 ≤ Real.sqrt (20 / 19) - 1 := by
          linarith [Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 20 / 19)]
        nlinarith
      refine (Real.exp_le_exp.mpr hexp_arg).trans ?_
      have h := Real.add_one_le_exp (-(1 / 6 : ℝ))
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h; linarith
    have h2 : Real.sqrt Real.pi < 2 :=
      (Real.sqrt_lt' (by norm_num)).mpr (Real.pi_lt_four.trans_le (by norm_num))
    have h3 : ((19 / 20 : ℝ) * (3 / 2)) ^ ((1 - (3 / 2 : ℝ)) / 2) /
        ((3 / 2 : ℝ) - 1) ^ (1 - (3 / 2 : ℝ) / 2) < 6 / 5 := by
      rw [show ((19 / 20 : ℝ) * (3 / 2)) ^ ((1 - (3 / 2 : ℝ)) / 2) /
            ((3 / 2 : ℝ) - 1) ^ (1 - (3 / 2 : ℝ) / 2) = (80 / 57 : ℝ) ^ ((1 : ℝ) / 4) by
          rw [show (19 / 20 : ℝ) * (3 / 2) = 57 / 40 by norm_num,
            show (1 - (3 / 2 : ℝ)) / 2 = -((1 : ℝ) / 4) by norm_num,
            show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
            show 1 - (3 / 2 : ℝ) / 2 = (1 : ℝ) / 4 by norm_num,
            Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), inv_div,
            div_eq_mul_inv, ← Real.inv_rpow (by norm_num), inv_div,
            ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num]
      refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h4 : ((3 - (3 / 2 : ℝ)) / (Real.exp 1 * (1 - 19 / 20))) ^ ((3 - (3 / 2 : ℝ)) / 2) <
        8 := by
      have hbase : (3 - (3 / 2 : ℝ)) / (Real.exp 1 * (1 - 19 / 20)) ≤ 15 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [Real.add_one_le_exp (1 : ℝ)]
      rw [show (3 - (3 / 2 : ℝ)) / 2 = (3 : ℝ) / 4 by norm_num]
      refine (Real.rpow_le_rpow (by positivity) hbase (by norm_num)).trans_lt ?_
      refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h5 : ℓ₂ ^ (1 - (3 / 2 : ℝ) / 2) < 9 / 10 := by
      rw [show 1 - (3 / 2 : ℝ) / 2 = (1 : ℝ) / 4 by norm_num]
      refine lt_of_pow_lt_pow_left₀ 12 (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ₂.le,
        show (1 / 4 : ℝ) * (12 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      dsimp only [ℓ₂]
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        show ((2 : ℝ) / 3) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    have h6 : (2 : ℝ) ^ (-(4 - (3 / 2 : ℝ)) / 2) < 1 / 2 := by
      rw [show -(4 - (3 / 2 : ℝ)) / 2 = -((5 : ℝ) / 4) by norm_num]
      exact (Real.rpow_lt_rpow_of_exponent_lt one_lt_two
        (by norm_num : -((5 : ℝ) / 4) < -1)).trans_eq (by rw [Real.rpow_neg_one]; norm_num)
    have h123456 := mul_lt_mul'' (mul_lt_mul'' (mul_lt_mul'' (mul_lt_mul''
      ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_lt
        (mul_lt_mul_of_pos_left h2 (by norm_num)))
      h3 (by positivity) (by positivity)) h4 (by positivity) (by positivity))
      h5 (by positivity) (by positivity)) h6 (by positivity) (by positivity)
    linarith
  rw [rejectionConstK_def]
  have hmax := max_lt (div_lt_div_of_pos_right hc1_lt (by norm_num : (0 : ℝ) < 1 / 2))
    (div_lt_div_of_pos_right hc2_lt (by norm_num : (0 : ℝ) < 1 / 2))
  linarith

/-- **Section 5 aggregation refinement benchmark**: For $\mathrm{TS}_-(3/2, 3/10, 1)$ with
$\varepsilon = 19/20$ and $p_1 = p_2 = 1/2$, the direct rejection constant satisfies
$K(3/10) > 200$, whereas two-fold aggregation ($m = 2$, scaled tempering parameter
$2^{2/3} \cdot 3/10$) reduces the expected proposal count per output sample to
$2 K(2^{2/3} \cdot 3/10) < 42$. -/
theorem aggregation_refinement_benchmark :
    (200 : ℝ) < rejectionConstK (3 / 2) (3 / 10) (19 / 20) (1 / 2) (1 / 2) ∧
      2 * rejectionConstK (3 / 2) ((2 : ℝ) ^ ((2 : ℝ) / 3) * (3 / 10)) (19 / 20) (1 / 2) (1 / 2) <
        42 :=
  ⟨benchmark_direct_gt_200, benchmark_agg_lt_42⟩

end RefinementBenchmark

end Papers.arxiv_2604_17732

end
