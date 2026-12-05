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

public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.Probability.Distributions.Stable.PDF

import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Stable.ExponentialDomain
import TauCeti.Probability.Distributions.Stable.Laplace
import TauCeti.Probability.Distributions.Stable.LaplaceIntegral
import TauCeti.Probability.Moments.Determinacy
import TauCeti.Probability.Moments.Tilted

/-!
# Tempered Stable Distributions and Moment Generating Functions

This module formalizes the probability measures, real densities, exponential-moment domains,
and Laplace and moment-generating transforms of the fully left-skewed $\alpha$-stable and
tempered stable laws from Section 2 (Equations (1)--(3) and Remark 2) of Michael Grabchak,
*Exact Simulation from Tempered Stable Distributions with Infinite Variation ($\alpha \ge 1$)*,
`arXiv:2604.17732v1`. The companion module `Papers.arxiv_2604_17732.TemperedStableClosure`
formalizes the support dichotomy, Brix rejection bound contrast, affine scaling and convolution
closure, i.i.d. aggregation, and right-skewed and multivariate extensions.

We build the fully left-skewed $\alpha$-stable law and density in Nolan's Parametrization 1
(`leftStableMeasure`, `leftStablePDFReal`) directly from `TauCeti.Probability.stableMeasure` and
`TauCeti.Probability.stablePDFReal` via the $S_0$-location shift `leftStableS0Location`. The
fully left-skewed tempered stable distribution $\mathrm{TS}_-(\alpha, \ell, \sigma)$
(`tsLeftMeasure`, `tsLeftPDFReal`, with normalizing constant `tsNormConst`) is then defined by
exponentially tempering the left-skewed stable density and identified with the exponential tilt
`(leftStableMeasure α σ).tilted ((1 / ℓ) * ·)`.

## Main declarations

- `leftStableS0Location`, `leftStableMeasure`, `leftStablePDFReal`: Nolan Parametrization 1
  fully left-skewed $\alpha$-stable law and continuous density on $\mathbb{R}$.
- `mgf_leftStableMeasure`, `integral_exp_mul_leftStablePDFReal_of_ne_one`,
  `integral_exp_mul_leftStablePDFReal_one`: one-sided exponential transform of the fully
  left-skewed $\alpha$-stable law and density on $[0, \infty)$.
- `measure_eq_of_mgf_eq_on_Ioi`: one-sided exponential-transform determinacy for finite measures
  on $\mathbb{R}$ whose exponential moments converge on $(0, \infty)$.
- `tsNormConst`, `tsLeftPDFReal`, `tsLeftMeasure`, `tsLeftMeasure_eq_tilted`: normalizing
  constant, continuous density, probability measure, and exponential-tilt characterization of
  $\mathrm{TS}_-(\alpha, \ell, \sigma)$.
- `mgf_tsLeftMeasure`, `integral_exp_mul_tsLeftPDFReal_of_ne_one`,
  `integral_exp_mul_tsLeftPDFReal_one`: moment-generating function of
  $\mathrm{TS}_-(\alpha, \ell, \sigma)$ on $[-1/\ell, \infty)$.

## Source correspondence

- `SimInfVar.tex` (Section 2):
  - Eq. (1): `mgf_leftStableMeasure_of_ne_one`,
    `mgf_leftStableMeasure_one`, `mgf_leftStableMeasure`,
    `integral_exp_mul_leftStablePDFReal_of_ne_one`, `integral_exp_mul_leftStablePDFReal_one`.
  - Eq. (2) and normalizing constant $C$: `tsNormConst`, `tsLeftPDFReal`,
    `tsLeftMeasure`, `tsNormConst_eq_exp_neg_abs_cos`, `tsNormConst_lt_one_of_one_lt`,
    `tsNormConst_one_eq_rpow`.
  - Eq. (3): `mgf_tsLeftMeasure_of_ne_one`, `mgf_tsLeftMeasure_one`,
    `mgf_tsLeftMeasure`, `integral_exp_mul_tsLeftPDFReal_of_ne_one`,
    `integral_exp_mul_tsLeftPDFReal_one`.
  - Remark 2 (lines 106--108): `stableS1Location_leftStableS0Location`,
    `zero_notMem_interior_integrableExpSet_leftStableMeasure`, `measure_eq_of_mgf_eq_on_Ioi`,
    `zero_mem_interior_integrableExpSet_tsLeftMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_17732

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Nolan Parametrization 1 fully left-skewed $\alpha$-stable law and density -/

section LeftStable

/-- The $S_0$-location parameter that places a scalar stable law of skewness $\beta = -1$ and
scale $\sigma > 0$ at $S_1$-location $\delta = 0$ in Nolan's Parametrization 1. -/
def leftStableS0Location (α σ : ℝ) : ℝ :=
  if α = 1 then -(2 / Real.pi) * σ * Real.log σ else -σ * Real.tan (Real.pi * α / 2)

theorem leftStableS0Location_def (α σ : ℝ) :
    leftStableS0Location α σ =
      if α = 1 then -(2 / Real.pi) * σ * Real.log σ else -σ * Real.tan (Real.pi * α / 2) := rfl

@[simp, grind =] theorem leftStableS0Location_one (σ : ℝ) :
    leftStableS0Location 1 σ = -(2 / Real.pi) * σ * Real.log σ := by
  simp [leftStableS0Location_def]

@[simp, grind =] theorem leftStableS0Location_of_ne_one {α : ℝ} (hα : α ≠ 1) (σ : ℝ) :
    leftStableS0Location α σ = -σ * Real.tan (Real.pi * α / 2) := by
  simp [leftStableS0Location_def, hα]

/-- Under positive scale $\sigma > 0$, the $S_0$-location `leftStableS0Location α σ` yields
zero $S_1$-location (`TauCeti.Probability.stableS1Location = 0`). -/
@[simp, grind =] theorem stableS1Location_leftStableS0Location {α σ : ℝ} (hσ : 0 < σ) :
    TauCeti.Probability.stableS1Location α (-1) σ.toNNReal (leftStableS0Location α σ) = 0 := by
  rcases eq_or_ne α 1 with rfl | hα
  · rw [TauCeti.Probability.stableS1Location_one, leftStableS0Location_one,
      Real.coe_toNNReal _ hσ.le]; ring
  · rw [TauCeti.Probability.stableS1Location_of_ne_one hα, leftStableS0Location_of_ne_one hα,
      Real.coe_toNNReal _ hσ.le]; ring

/-- The fully left-skewed $\alpha$-stable distribution ($\beta = -1$, scale $\sigma > 0$, and
Parametrization 1 location $\delta = 0$) for $\alpha \in (0, 2)$ and $\sigma > 0$, returning the
zero measure outside the valid parameter domain. -/
def leftStableMeasure (α σ : ℝ) : Measure ℝ :=
  if 0 < α ∧ α < 2 ∧ 0 < σ then
    TauCeti.Probability.stableMeasure α (-1) σ.toNNReal (leftStableS0Location α σ)
  else 0

theorem leftStableMeasure_def (α σ : ℝ) :
    leftStableMeasure α σ =
      if 0 < α ∧ α < 2 ∧ 0 < σ then
        TauCeti.Probability.stableMeasure α (-1) σ.toNNReal (leftStableS0Location α σ)
      else 0 := rfl

@[simp, grind =] theorem leftStableMeasure_of_valid {α σ : ℝ} (hα : α ∈ Ioo 0 2) (hσ : 0 < σ) :
    leftStableMeasure α σ =
      TauCeti.Probability.stableMeasure α (-1) σ.toNNReal (leftStableS0Location α σ) := by
  rw [leftStableMeasure_def, ite_eq_left ⟨hα.1, hα.2, hσ⟩]

@[simp, grind =] theorem leftStableMeasure_of_invalid {α σ : ℝ} (h : α ≤ 0 ∨ 2 ≤ α ∨ σ ≤ 0) :
    leftStableMeasure α σ = 0 := by
  rw [leftStableMeasure_def, ite_eq_right]
  rintro ⟨hα0, hα2, hσ⟩
  rcases h with h | h | h <;> linarith

theorem leftStableMeasure_of_not_valid {α σ : ℝ} (h : ¬(0 < α ∧ α < 2 ∧ 0 < σ)) :
    leftStableMeasure α σ = 0 := by
  rw [leftStableMeasure_def, ite_eq_right h]

/-- The real continuous density $f$ of the fully left-skewed $\alpha$-stable distribution in
Nolan's Parametrization 1 for $\alpha \in (0, 2)$ and $\sigma > 0$, vanishing outside the valid
parameter domain. -/
def leftStablePDFReal (α σ x : ℝ) : ℝ :=
  if 0 < α ∧ α < 2 ∧ 0 < σ then
    TauCeti.Probability.stablePDFReal α (-1) σ.toNNReal (leftStableS0Location α σ) x
  else 0

theorem leftStablePDFReal_def (α σ x : ℝ) :
    leftStablePDFReal α σ x =
      if 0 < α ∧ α < 2 ∧ 0 < σ then
        TauCeti.Probability.stablePDFReal α (-1) σ.toNNReal (leftStableS0Location α σ) x
      else 0 := rfl

@[simp, grind =] theorem leftStablePDFReal_of_valid {α σ : ℝ} (hα : α ∈ Ioo 0 2) (hσ : 0 < σ)
    (x : ℝ) :
    leftStablePDFReal α σ x =
      TauCeti.Probability.stablePDFReal α (-1) σ.toNNReal (leftStableS0Location α σ) x := by
  rw [leftStablePDFReal_def, ite_eq_left ⟨hα.1, hα.2, hσ⟩]

@[simp, grind =] theorem leftStablePDFReal_of_invalid {α σ : ℝ} (h : α ≤ 0 ∨ 2 ≤ α ∨ σ ≤ 0)
    (x : ℝ) : leftStablePDFReal α σ x = 0 := by
  rw [leftStablePDFReal_def, ite_eq_right]
  rintro ⟨hα0, hα2, hσ⟩
  rcases h with h | h | h <;> linarith

theorem leftStablePDFReal_of_not_valid {α σ : ℝ} (h : ¬(0 < α ∧ α < 2 ∧ 0 < σ)) (x : ℝ) :
    leftStablePDFReal α σ x = 0 := by
  rw [leftStablePDFReal_def, ite_eq_right h]

/-- For $\alpha \in (0, 2)$ and $\sigma > 0$, `leftStableMeasure α σ` is a probability measure. -/
theorem isProbabilityMeasure_leftStableMeasure {α σ : ℝ} (hα : α ∈ Ioo 0 2) (hσ : 0 < σ) :
    IsProbabilityMeasure (leftStableMeasure α σ) := by
  rw [leftStableMeasure_of_valid hα hσ]
  exact TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨hα.1, hα.2.le⟩ (by simp)
    σ.toNNReal (leftStableS0Location α σ)

/-- `leftStableMeasure α σ` is finite for all real parameters $\alpha, \sigma$. -/
instance instIsFiniteMeasureLeftStableMeasure (α σ : ℝ) :
    IsFiniteMeasure (leftStableMeasure α σ) := by
  by_cases h : 0 < α ∧ α < 2 ∧ 0 < σ
  · have := isProbabilityMeasure_leftStableMeasure ⟨h.1, h.2.1⟩ h.2.2
    infer_instance
  · rw [leftStableMeasure_of_not_valid h]
    infer_instance

/-- The fully left-skewed stable density is everywhere nonnegative. -/
theorem leftStablePDFReal_nonneg (α σ x : ℝ) : 0 ≤ leftStablePDFReal α σ x := by
  rw [leftStablePDFReal_def]
  split_ifs
  · exact TauCeti.Probability.stablePDFReal_nonneg _ _ _ _ _
  · exact le_rfl

/-- The fully left-skewed stable density is continuous on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_leftStablePDFReal (α σ : ℝ) :
    Continuous (leftStablePDFReal α σ) := by
  by_cases h : 0 < α ∧ α < 2 ∧ 0 < σ
  · have heq : leftStablePDFReal α σ =
        TauCeti.Probability.stablePDFReal α (-1) σ.toNNReal (leftStableS0Location α σ) := by
      ext x; exact leftStablePDFReal_of_valid ⟨h.1, h.2.1⟩ h.2.2 x
    rw [heq]
    exact TauCeti.Probability.continuous_stablePDFReal _ _ _ _
  · have heq : leftStablePDFReal α σ = 0 := by
      ext x; exact leftStablePDFReal_of_not_valid h x
    rw [heq]
    exact continuous_const

@[fun_prop] theorem measurable_leftStablePDFReal (α σ : ℝ) :
    Measurable (leftStablePDFReal α σ) :=
  (continuous_leftStablePDFReal α σ).measurable

/-- `leftStableMeasure α σ` has Lebesgue density `leftStablePDFReal α σ` for all parameters. -/
theorem leftStableMeasure_eq_withDensity (α σ : ℝ) :
    leftStableMeasure α σ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (leftStablePDFReal α σ x)) := by
  by_cases h : 0 < α ∧ α < 2 ∧ 0 < σ
  · have hα : α ∈ Ioo 0 2 := ⟨h.1, h.2.1⟩
    have hσ : 0 < σ := h.2.2
    rw [leftStableMeasure_of_valid hα hσ,
      TauCeti.Probability.stableMeasure_eq_withDensity_ofReal α (-1)
        (Real.toNNReal_pos.mpr hσ) (leftStableS0Location α σ)]
    congr with x
    rw [leftStablePDFReal_of_valid hα hσ x]
  · rw [leftStableMeasure_of_not_valid h]
    have hzero : (fun x ↦ ENNReal.ofReal (leftStablePDFReal α σ x)) = 0 := by
      ext x; simp [leftStablePDFReal_of_not_valid h x]
    rw [hzero, withDensity_zero]

/-- `leftStablePDFReal α σ` is Lebesgue integrable on $\mathbb{R}$ for all parameters. -/
theorem integrable_leftStablePDFReal (α σ : ℝ) : Integrable (leftStablePDFReal α σ) :=
  TauCeti.Probability.integrable_of_eq_withDensity (leftStableMeasure_eq_withDensity α σ)
    (measurable_leftStablePDFReal α σ).aemeasurable
    (ae_of_all _ (leftStablePDFReal_nonneg α σ))

/-- For valid parameters, `leftStablePDFReal α σ` integrates to $1$ over $\mathbb{R}$. -/
theorem integral_leftStablePDFReal {α σ : ℝ} (hα : α ∈ Ioo 0 2) (hσ : 0 < σ) :
    ∫ x, leftStablePDFReal α σ x = 1 := by
  have := isProbabilityMeasure_leftStableMeasure hα hσ
  have h1 : ∫ x, (1 : ℝ) ∂leftStableMeasure α σ = 1 := by simp
  rw [leftStableMeasure_eq_withDensity,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_leftStablePDFReal α σ).aemeasurable
      (ae_of_all _ (leftStablePDFReal_nonneg α σ))] at h1
  simpa using h1

/-- For $\alpha \in (0, 2)$ and $\sigma > 0$, the exponential-integrability domain of
`leftStableMeasure α σ` is the closed half-line $[0, \infty)$. -/
theorem integrableExpSet_leftStableMeasure {α σ : ℝ} (hα : α ∈ Ioo 0 2) (hσ : 0 < σ) :
    integrableExpSet id (leftStableMeasure α σ) = Ici 0 := by
  have hs0 : σ.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hσ).ne'
  rw [leftStableMeasure_of_valid hα hσ,
    TauCeti.Probability.integrableExpSet_id_stableMeasure ⟨hα.1, hα.2.le⟩ (by simp),
    ite_eq_right (by simp [hs0, hα.2.ne]), ite_eq_right (by norm_num), ite_eq_left rfl]

/-- The exponential transform of `leftStableMeasure α σ` does not converge on any open interval
containing $0$: $0$ lies on the boundary of `integrableExpSet id (leftStableMeasure α σ)`. -/
theorem zero_notMem_interior_integrableExpSet_leftStableMeasure {α σ : ℝ}
    (hα : α ∈ Ioo 0 2) (hσ : 0 < σ) :
    (0 : ℝ) ∉ interior (integrableExpSet id (leftStableMeasure α σ)) := by
  rw [integrableExpSet_leftStableMeasure hα hσ, interior_Ici]
  simp

/-- Pointwise exponential weight against `leftStablePDFReal α σ` is Lebesgue integrable if and
only if $z \ge 0$. -/
theorem integrable_exp_mul_leftStablePDFReal_iff {α σ : ℝ} (hα : α ∈ Ioo 0 2) (hσ : 0 < σ)
    (z : ℝ) :
    Integrable (fun x ↦ Real.exp (z * x) * leftStablePDFReal α σ x) ↔ 0 ≤ z := by
  have hmem : z ∈ integrableExpSet id (leftStableMeasure α σ) ↔ 0 ≤ z := by
    rw [integrableExpSet_leftStableMeasure hα hσ, mem_Ici]
  simp only [integrableExpSet, mem_ofPred_eq, id_eq] at hmem
  rw [leftStableMeasure_eq_withDensity,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_leftStablePDFReal α σ).aemeasurable
      (ae_of_all _ (leftStablePDFReal_nonneg α σ))] at hmem
  simpa only [smul_eq_mul, mul_comm (leftStablePDFReal α σ _)] using hmem

private lemma integral_exp_mul_leftStablePDFReal_eq_mgf (α σ z : ℝ) :
    (∫ x, Real.exp (z * x) * leftStablePDFReal α σ x) = mgf id (leftStableMeasure α σ) z := by
  rw [mgf, leftStableMeasure_eq_withDensity,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_leftStablePDFReal α σ).aemeasurable
      (ae_of_all _ (leftStablePDFReal_nonneg α σ))]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [id_eq, mul_comm])

private lemma cos_pi_mul_div_two_neg_of_one_lt {α : ℝ} (hα : α ∈ Ioo 1 2) :
    Real.cos (Real.pi * α / 2) < 0 :=
  Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos, hα.1])
    (by nlinarith [Real.pi_pos, hα.2])

/-- One-sided exponential transform of `leftStableMeasure α σ` for $\alpha \in (0, 2)$,
$\alpha \ne 1$, $\sigma > 0$, and $z \ge 0$:
$\mathbb{E}[e^{z X}] = \exp(-\sigma^\alpha z^\alpha / \cos(\pi \alpha / 2))$. -/
theorem mgf_leftStableMeasure_of_ne_one {α σ z : ℝ} (hα : α ∈ Ioo 0 2) (hα1 : α ≠ 1)
    (hσ : 0 < σ) (hz : 0 ≤ z) :
    mgf id (leftStableMeasure α σ) z =
      Real.exp (-σ ^ α * z ^ α / Real.cos (Real.pi * α / 2)) := by
  have hz' : (-1 : ℝ) * z ≤ 0 := by linarith
  have hsz : (-1 : ℝ) * ((σ.toNNReal : ℝ) * z) ≤ 0 := by
    rw [Real.coe_toNNReal _ hσ.le]; nlinarith
  rw [leftStableMeasure_of_valid hα hσ,
    TauCeti.Probability.mgf_id_stableMeasure_eq_exp_integral hα (by simp) _ _ hz',
    TauCeti.Probability.integral_exp_mul_sub_one_sub_mul_sin_stableLevyMeasure_of_ne_one
      hα hα1 (by simp) hsz,
    leftStableS0Location_of_ne_one hα1, Real.coe_toNNReal _ hσ.le,
    abs_of_nonneg (mul_nonneg hσ.le hz), Real.mul_rpow hσ.le hz]
  congr 1; ring

/-- Density-integral form of the exponential transform of `leftStablePDFReal α σ` for
$\alpha \in (0, 2)$, $\alpha \ne 1$, $\sigma > 0$, and $z \ge 0$. -/
theorem integral_exp_mul_leftStablePDFReal_of_ne_one {α σ z : ℝ} (hα : α ∈ Ioo 0 2)
    (hα1 : α ≠ 1) (hσ : 0 < σ) (hz : 0 ≤ z) :
    (∫ x, Real.exp (z * x) * leftStablePDFReal α σ x) =
      Real.exp (-σ ^ α * z ^ α / Real.cos (Real.pi * α / 2)) := by
  rw [integral_exp_mul_leftStablePDFReal_eq_mgf, mgf_leftStableMeasure_of_ne_one hα hα1 hσ hz]

/-- One-sided exponential transform of `leftStableMeasure 1 σ` for $\sigma > 0$ and $z \ge 0$:
$\mathbb{E}[e^{z X}] = \exp(\sigma (2 / \pi) z \log z)$. -/
theorem mgf_leftStableMeasure_one {σ z : ℝ} (hσ : 0 < σ) (hz : 0 ≤ z) :
    mgf id (leftStableMeasure 1 σ) z = Real.exp (σ * (2 / Real.pi) * z * Real.log z) := by
  have h1 : (1 : ℝ) ∈ Ioo 0 2 := by norm_num
  have hz' : (-1 : ℝ) * z ≤ 0 := by linarith
  have hsz : (-1 : ℝ) * ((σ.toNNReal : ℝ) * z) ≤ 0 := by
    rw [Real.coe_toNNReal _ hσ.le]; nlinarith
  rw [leftStableMeasure_of_valid h1 hσ,
    TauCeti.Probability.mgf_id_stableMeasure_eq_exp_integral h1 (by simp) _ _ hz',
    TauCeti.Probability.integral_exp_mul_sub_one_sub_mul_sin_stableLevyMeasure_one
      (by simp) hsz,
    leftStableS0Location_one, Real.coe_toNNReal _ hσ.le]
  rcases hz.eq_or_lt with rfl | hz_pos
  · simp
  · rw [abs_of_pos (mul_pos hσ hz_pos), Real.log_mul hσ.ne' hz_pos.ne']
    congr 1; ring

/-- Density-integral form of the exponential transform of `leftStablePDFReal 1 σ` for
$\sigma > 0$ and $z \ge 0$. -/
theorem integral_exp_mul_leftStablePDFReal_one {σ z : ℝ} (hσ : 0 < σ) (hz : 0 ≤ z) :
    (∫ x, Real.exp (z * x) * leftStablePDFReal 1 σ x) =
      Real.exp (σ * (2 / Real.pi) * z * Real.log z) := by
  rw [integral_exp_mul_leftStablePDFReal_eq_mgf, mgf_leftStableMeasure_one hσ hz]

/-- Unified one-sided exponential transform of `leftStableMeasure α σ` across all
$\alpha \in (0, 2)$, $\sigma > 0$, and $z \ge 0$. -/
theorem mgf_leftStableMeasure {α σ z : ℝ} (hα : α ∈ Ioo 0 2) (hσ : 0 < σ) (hz : 0 ≤ z) :
    mgf id (leftStableMeasure α σ) z =
      if α = 1 then Real.exp (σ * (2 / Real.pi) * z * Real.log z)
      else Real.exp (-σ ^ α * z ^ α / Real.cos (Real.pi * α / 2)) := by
  split_ifs with hα1
  · subst hα1; exact mgf_leftStableMeasure_one hσ hz
  · exact mgf_leftStableMeasure_of_ne_one hα hα1 hσ hz

/-- **One-sided exponential-transform determinacy.** Two finite measures $\mu, \nu$ on
$\mathbb{R}$ whose exponential moments are finite on $(0, \infty)$ and agree for all $z > 0$
are equal, even when neither moment-generating function converges on an open interval around
$0$. -/
theorem measure_eq_of_mgf_eq_on_Ioi {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Ioi (0 : ℝ) ⊆ integrableExpSet id μ)
    (hν : Ioi (0 : ℝ) ⊆ integrableExpSet id ν)
    (heq : ∀ z > 0, mgf id μ z = mgf id ν z) : μ = ν := by
  have hintμ : Integrable (fun x ↦ Real.exp (1 * id x)) μ :=
    integrable_of_mem_integrableExpSet (hμ one_pos)
  have hintν : Integrable (fun x ↦ Real.exp (1 * id x)) ν :=
    integrable_of_mem_integrableExpSet (hν one_pos)
  have heq1 : mgf id μ 1 = mgf id ν 1 := heq 1 one_pos
  rcases eq_or_ne μ 0 with rfl | hμ0
  · symm
    by_contra hν0
    have hpos : 0 < mgf id ν 1 := mgf_pos' hν0 hintν
    rw [← heq1, mgf_zero_measure] at hpos
    exact lt_irrefl 0 hpos
  have hν0 : ν ≠ 0 := by
    intro h0
    have hpos : 0 < mgf id μ 1 := mgf_pos' hμ0 hintμ
    rw [heq1, h0, mgf_zero_measure] at hpos
    exact lt_irrefl 0 hpos
  have : NeZero μ := ⟨hμ0⟩
  have : NeZero ν := ⟨hν0⟩
  have hdom : (0 : ℝ) ∈ interior (integrableExpSet id (μ.tilted (1 * ·))) := by
    rw [show (1 * · : ℝ → ℝ) = (fun x ↦ 1 * id x) from rfl,
      TauCeti.integrableExpSet_tilted_mul (X := id) hintμ]
    refine mem_interior.mpr ⟨Ioo (-1 / 2) (1 / 2), ?_, isOpen_Ioo, by norm_num⟩
    intro t ht
    exact hμ (by simp only [mem_Ioi]; linarith [ht.1])
  have htilt_eq : μ.tilted (1 * ·) = ν.tilted (1 * ·) := by
    refine TauCeti.Measure.ext_of_mgf hdom ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    rw [show (1 * · : ℝ → ℝ) = (fun x ↦ 1 * id x) from rfl,
      TauCeti.mgf_tilted_mul id, TauCeti.mgf_tilted_mul id, heq (1 + t) ht1, heq1]
  have hZpos : 0 < ∫ x, Real.exp (1 * x) ∂μ := integral_exp_pos hintμ
  have hZeq : (∫ x, Real.exp (1 * x) ∂μ) = ∫ x, Real.exp (1 * x) ∂ν := by
    simpa [mgf] using heq1
  ext s hs
  have hrec : ∀ ρ : Measure ℝ, (∫ x, Real.exp (1 * x) ∂ρ) ≠ 0 →
      ρ.real s = (∫ x, Real.exp (1 * x) ∂ρ) * ∫ x in s, Real.exp (-x) ∂(ρ.tilted (1 * ·)) := by
    intro ρ hZρ
    rw [setIntegral_tilted' (1 * ·) (fun x ↦ Real.exp (-x)) hs]
    have hcongr : ∀ x : ℝ,
        (Real.exp (1 * x) / ∫ y, Real.exp (1 * y) ∂ρ) • Real.exp (-x) =
          (∫ y, Real.exp (1 * y) ∂ρ)⁻¹ := by
      intro x
      rw [smul_eq_mul, one_mul, div_mul_eq_mul_div, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_div]
    simp_rw [hcongr]
    rw [setIntegral_const, smul_eq_mul, mul_comm (ρ.real s), ← mul_assoc,
      mul_inv_cancel₀ hZρ, one_mul]
  have hreal : μ.real s = ν.real s := by
    rw [hrec μ hZpos.ne', hrec ν (hZeq ▸ hZpos.ne'), hZeq, htilt_eq]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ s) (measure_ne_top ν s)).mp hreal

end LeftStable

/-! ### Fully left-skewed tempered stable distribution $\mathrm{TS}_-(\alpha, \ell, \sigma)$ -/

section TemperedStableLeft

private lemma neg_one_div_lt_zero {ℓ : ℝ} (hℓ : 0 < ℓ) : -1 / ℓ < 0 := by
  rw [neg_div]
  exact neg_lt_zero.mpr (one_div_pos.mpr hℓ)

private lemma nonneg_add_one_div_of_le {ℓ z : ℝ} (hz : -1 / ℓ ≤ z) : 0 ≤ 1 / ℓ + z := by
  rw [neg_div] at hz
  linarith

/-- Normalizing constant $C$ of the fully left-skewed tempered stable density
$g(x) = C e^{x / \ell} f(x)$. -/
def tsNormConst (α ℓ σ : ℝ) : ℝ :=
  if α = 1 then Real.exp (σ * (2 / (ℓ * Real.pi)) * Real.log ℓ)
  else Real.exp (σ ^ α / (ℓ ^ α * Real.cos (Real.pi * α / 2)))

theorem tsNormConst_def (α ℓ σ : ℝ) :
    tsNormConst α ℓ σ =
      if α = 1 then Real.exp (σ * (2 / (ℓ * Real.pi)) * Real.log ℓ)
      else Real.exp (σ ^ α / (ℓ ^ α * Real.cos (Real.pi * α / 2))) := rfl

@[simp, grind =] theorem tsNormConst_one (ℓ σ : ℝ) :
    tsNormConst 1 ℓ σ = Real.exp (σ * (2 / (ℓ * Real.pi)) * Real.log ℓ) := by
  simp [tsNormConst_def]

@[simp, grind =] theorem tsNormConst_of_ne_one {α : ℝ} (hα : α ≠ 1) (ℓ σ : ℝ) :
    tsNormConst α ℓ σ = Real.exp (σ ^ α / (ℓ ^ α * Real.cos (Real.pi * α / 2))) := by
  simp [tsNormConst_def, hα]

/-- The normalizing constant `tsNormConst α ℓ σ` is strictly positive for all real arguments. -/
theorem tsNormConst_pos (α ℓ σ : ℝ) : 0 < tsNormConst α ℓ σ := by
  rw [tsNormConst_def]; split_ifs <;> exact Real.exp_pos _

/-- For $\alpha \in (1, 2)$ and $\ell > 0$ at unit scale $\sigma = 1$,
$C = \exp(-1 / (\ell^\alpha |\cos(\pi \alpha / 2)|))$. -/
theorem tsNormConst_eq_exp_neg_abs_cos {α ℓ : ℝ} (hα : α ∈ Ioo 1 2) (hℓ : 0 < ℓ) :
    tsNormConst α ℓ 1 = Real.exp (-1 / (ℓ ^ α * |Real.cos (Real.pi * α / 2)|)) := by
  have hcos : Real.cos (Real.pi * α / 2) < 0 := cos_pi_mul_div_two_neg_of_one_lt hα
  have hℓpos : 0 < ℓ ^ α := Real.rpow_pos_of_pos hℓ α
  rw [tsNormConst_of_ne_one hα.1.ne', Real.one_rpow, abs_of_neg hcos]
  congr 1
  field_simp [hℓpos.ne', hcos.ne]

/-- For $\alpha \in (1, 2)$ and $\ell > 0$ at unit scale $\sigma = 1$, the normalizing constant
satisfies $C < 1$. -/
theorem tsNormConst_lt_one_of_one_lt {α ℓ : ℝ} (hα : α ∈ Ioo 1 2) (hℓ : 0 < ℓ) :
    tsNormConst α ℓ 1 < 1 := by
  rw [tsNormConst_eq_exp_neg_abs_cos hα hℓ, Real.exp_lt_one_iff]
  have hcos : Real.cos (Real.pi * α / 2) < 0 := cos_pi_mul_div_two_neg_of_one_lt hα
  have hden : 0 < ℓ ^ α * |Real.cos (Real.pi * α / 2)| :=
    mul_pos (Real.rpow_pos_of_pos hℓ α) (abs_pos.mpr hcos.ne)
  exact div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hden

/-- At $\alpha = 1$, $\sigma = 1$, and $\ell > 0$, the normalizing constant equals
$\ell^{2 / (\ell \pi)}$. -/
theorem tsNormConst_one_eq_rpow {ℓ : ℝ} (hℓ : 0 < ℓ) :
    tsNormConst 1 ℓ 1 = ℓ ^ (2 / (ℓ * Real.pi)) := by
  rw [tsNormConst_one, Real.rpow_def_of_pos hℓ]; congr 1; ring

private lemma tsNormConst_eq_inv_mgf_leftStableMeasure {α ℓ σ : ℝ}
    (hα : α ∈ Ioo 0 2) (hℓ : 0 < ℓ) (hσ : 0 < σ) :
    tsNormConst α ℓ σ = (mgf id (leftStableMeasure α σ) (1 / ℓ))⁻¹ := by
  have hinv : 0 ≤ 1 / ℓ := (one_div_pos.mpr hℓ).le
  rcases eq_or_ne α 1 with rfl | hα1
  · rw [tsNormConst_one, mgf_leftStableMeasure_one hσ hinv, ← Real.exp_neg, one_div,
      Real.log_inv]
    congr 1; ring
  · rw [tsNormConst_of_ne_one hα1, mgf_leftStableMeasure_of_ne_one hα hα1 hσ hinv,
      ← Real.exp_neg, one_div, Real.inv_rpow hℓ.le]
    congr 1; ring

/-- Real continuous density $g(x) = C e^{x / \ell} f(x)$ of the fully left-skewed tempered
stable distribution $\mathrm{TS}_-(\alpha, \ell, \sigma)$ for $\ell > 0$, returning $0$ when
$\ell \le 0$. -/
def tsLeftPDFReal (α ℓ σ x : ℝ) : ℝ :=
  if 0 < ℓ then tsNormConst α ℓ σ * Real.exp (x / ℓ) * leftStablePDFReal α σ x else 0

theorem tsLeftPDFReal_def (α ℓ σ x : ℝ) :
    tsLeftPDFReal α ℓ σ x =
      if 0 < ℓ then tsNormConst α ℓ σ * Real.exp (x / ℓ) * leftStablePDFReal α σ x else 0 := rfl

@[simp, grind =] theorem tsLeftPDFReal_of_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (α σ x : ℝ) :
    tsLeftPDFReal α ℓ σ x = tsNormConst α ℓ σ * Real.exp (x / ℓ) * leftStablePDFReal α σ x := by
  rw [tsLeftPDFReal_def, ite_eq_left hℓ]

@[simp, grind =] theorem tsLeftPDFReal_of_nonpos {ℓ : ℝ} (hℓ : ℓ ≤ 0) (α σ x : ℝ) :
    tsLeftPDFReal α ℓ σ x = 0 := by
  rw [tsLeftPDFReal_def, ite_eq_right (not_lt.mpr hℓ)]

/-- Probability measure of the fully left-skewed tempered stable distribution
$\mathrm{TS}_-(\alpha, \ell, \sigma)$ on $\mathbb{R}$, defined as Lebesgue measure weighted by
`tsLeftPDFReal α ℓ σ`. -/
def tsLeftMeasure (α ℓ σ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (tsLeftPDFReal α ℓ σ x))

theorem tsLeftMeasure_def (α ℓ σ : ℝ) :
    tsLeftMeasure α ℓ σ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (tsLeftPDFReal α ℓ σ x)) := rfl

/-- The tempered stable density `tsLeftPDFReal` is everywhere nonnegative. -/
theorem tsLeftPDFReal_nonneg (α ℓ σ x : ℝ) : 0 ≤ tsLeftPDFReal α ℓ σ x := by
  rw [tsLeftPDFReal_def]
  split_ifs
  · exact mul_nonneg (mul_nonneg (tsNormConst_pos α ℓ σ).le (Real.exp_nonneg _))
      (leftStablePDFReal_nonneg α σ x)
  · exact le_rfl

/-- `tsLeftPDFReal α ℓ σ` is continuous on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_tsLeftPDFReal (α ℓ σ : ℝ) :
    Continuous (tsLeftPDFReal α ℓ σ) := by
  by_cases hℓ : 0 < ℓ
  · have heq : tsLeftPDFReal α ℓ σ =
        fun x ↦ tsNormConst α ℓ σ * Real.exp (x / ℓ) * leftStablePDFReal α σ x := by
      ext x; exact tsLeftPDFReal_of_pos hℓ α σ x
    rw [heq]; fun_prop
  · have heq : tsLeftPDFReal α ℓ σ = 0 := by
      ext x; exact tsLeftPDFReal_of_nonpos (not_lt.mp hℓ) α σ x
    rw [heq]; exact continuous_const

@[fun_prop] theorem measurable_tsLeftPDFReal (α ℓ σ : ℝ) :
    Measurable (tsLeftPDFReal α ℓ σ) :=
  (continuous_tsLeftPDFReal α ℓ σ).measurable

/-- **Exponential-tilt representation.** For $\alpha \in (0, 2)$, $\ell > 0$, and $\sigma > 0$,
`tsLeftMeasure α ℓ σ` is the Esscher exponential tilt of `leftStableMeasure α σ` at rate
$1 / \ell$. -/
theorem tsLeftMeasure_eq_tilted {α ℓ σ : ℝ} (hα : α ∈ Ioo 0 2) (hℓ : 0 < ℓ) (hσ : 0 < σ) :
    tsLeftMeasure α ℓ σ = (leftStableMeasure α σ).tilted ((1 / ℓ) * ·) := by
  have hZ : (∫ y, Real.exp ((1 / ℓ) * y) ∂leftStableMeasure α σ) =
      mgf id (leftStableMeasure α σ) (1 / ℓ) := by simp [mgf]
  rw [leftStableMeasure_eq_withDensity α σ,
    TauCeti.tilted_withDensity
      (measurable_leftStablePDFReal α σ).ennreal_ofReal.aemeasurable (by fun_prop),
    ← leftStableMeasure_eq_withDensity α σ, hZ, tsLeftMeasure_def]
  congr with x
  rw [← ENNReal.ofReal_mul (leftStablePDFReal_nonneg α σ x), tsLeftPDFReal_of_pos hℓ,
    tsNormConst_eq_inv_mgf_leftStableMeasure hα hℓ hσ]
  congr 1
  rw [one_div_mul_eq_div, div_eq_mul_inv]; ring

/-- For $\alpha \in (0, 2)$, $\ell > 0$, and $\sigma > 0$, `tsLeftMeasure α ℓ σ` is a
probability measure. -/
theorem isProbabilityMeasure_tsLeftMeasure {α ℓ σ : ℝ} (hα : α ∈ Ioo 0 2) (hℓ : 0 < ℓ)
    (hσ : 0 < σ) : IsProbabilityMeasure (tsLeftMeasure α ℓ σ) := by
  have := isProbabilityMeasure_leftStableMeasure hα hσ
  have hint : Integrable (fun x ↦ Real.exp ((1 / ℓ) * x)) (leftStableMeasure α σ) := by
    have hmem : 1 / ℓ ∈ integrableExpSet id (leftStableMeasure α σ) := by
      rw [integrableExpSet_leftStableMeasure hα hσ, mem_Ici]
      exact (one_div_pos.mpr hℓ).le
    simpa only [integrableExpSet, mem_ofPred_eq, id_eq] using hmem
  rw [tsLeftMeasure_eq_tilted hα hℓ hσ]
  exact isProbabilityMeasure_tilted hint

private lemma tsLeftMeasure_of_not_valid {α ℓ σ : ℝ}
    (h : ¬(0 < α ∧ α < 2 ∧ 0 < ℓ ∧ 0 < σ)) : tsLeftMeasure α ℓ σ = 0 := by
  rw [tsLeftMeasure_def]
  have hzero : (fun x ↦ ENNReal.ofReal (tsLeftPDFReal α ℓ σ x)) = 0 := by
    ext x
    by_cases hℓ : 0 < ℓ
    · have hst : ¬(0 < α ∧ α < 2 ∧ 0 < σ) := fun h' ↦ h ⟨h'.1, h'.2.1, hℓ, h'.2.2⟩
      simp [tsLeftPDFReal_of_pos hℓ, leftStablePDFReal_of_not_valid hst]
    · simp [tsLeftPDFReal_of_nonpos (not_lt.mp hℓ)]
  rw [hzero, withDensity_zero]

/-- `tsLeftMeasure α ℓ σ` is a finite measure for all real parameters. -/
instance instIsFiniteMeasureTsLeftMeasure (α ℓ σ : ℝ) :
    IsFiniteMeasure (tsLeftMeasure α ℓ σ) := by
  by_cases h : 0 < α ∧ α < 2 ∧ 0 < ℓ ∧ 0 < σ
  · have := isProbabilityMeasure_tsLeftMeasure ⟨h.1, h.2.1⟩ h.2.2.1 h.2.2.2
    infer_instance
  · rw [tsLeftMeasure_of_not_valid h]
    infer_instance

/-- `tsLeftPDFReal α ℓ σ` is Lebesgue integrable on $\mathbb{R}$ for all real parameters. -/
theorem integrable_tsLeftPDFReal (α ℓ σ : ℝ) : Integrable (tsLeftPDFReal α ℓ σ) :=
  TauCeti.Probability.integrable_of_eq_withDensity (tsLeftMeasure_def α ℓ σ)
    (measurable_tsLeftPDFReal α ℓ σ).aemeasurable
    (ae_of_all _ (tsLeftPDFReal_nonneg α ℓ σ))

/-- For $\alpha \in (0, 2)$, $\ell > 0$, and $\sigma > 0$, the density `tsLeftPDFReal α ℓ σ`
integrates to $1$ over $\mathbb{R}$. -/
theorem integral_tsLeftPDFReal {α ℓ σ : ℝ} (hα : α ∈ Ioo 0 2) (hℓ : 0 < ℓ) (hσ : 0 < σ) :
    ∫ x, tsLeftPDFReal α ℓ σ x = 1 := by
  have := isProbabilityMeasure_tsLeftMeasure hα hℓ hσ
  have h1 : ∫ x, (1 : ℝ) ∂tsLeftMeasure α ℓ σ = 1 := by simp
  rw [tsLeftMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_tsLeftPDFReal α ℓ σ).aemeasurable
      (ae_of_all _ (tsLeftPDFReal_nonneg α ℓ σ))] at h1
  simpa using h1

/-- For $\alpha \in (0, 2)$, $\ell > 0$, and $\sigma > 0$, the exponential-integrability domain
of `tsLeftMeasure α ℓ σ` is $[-1 / \ell, \infty)$. -/
@[simp] theorem integrableExpSet_tsLeftMeasure {α ℓ σ : ℝ} (hα : α ∈ Ioo 0 2) (hℓ : 0 < ℓ)
    (hσ : 0 < σ) :
    integrableExpSet id (tsLeftMeasure α ℓ σ) = Ici (-1 / ℓ) := by
  have hint : Integrable (fun x ↦ Real.exp ((1 / ℓ) * id x)) (leftStableMeasure α σ) := by
    have hmem : 1 / ℓ ∈ integrableExpSet id (leftStableMeasure α σ) := by
      rw [integrableExpSet_leftStableMeasure hα hσ, mem_Ici]
      exact (one_div_pos.mpr hℓ).le
    simpa only [integrableExpSet, mem_ofPred_eq] using hmem
  rw [tsLeftMeasure_eq_tilted hα hℓ hσ,
    show ((1 / ℓ) * · : ℝ → ℝ) = (fun x ↦ (1 / ℓ) * id x) from rfl,
    TauCeti.integrableExpSet_tilted_mul (X := id) hint, integrableExpSet_leftStableMeasure hα hσ]
  ext z
  simp only [mem_preimage, mem_Ici, neg_div]
  constructor <;> intro hz <;> linarith

/-- Unlike the untempered stable law, `tsLeftMeasure α ℓ σ` has $0$ in the interior of its
exponential-integrability domain, so its exponential transform is a genuine moment-generating
function around the origin. -/
theorem zero_mem_interior_integrableExpSet_tsLeftMeasure {α ℓ σ : ℝ} (hα : α ∈ Ioo 0 2)
    (hℓ : 0 < ℓ) (hσ : 0 < σ) :
    (0 : ℝ) ∈ interior (integrableExpSet id (tsLeftMeasure α ℓ σ)) := by
  rw [integrableExpSet_tsLeftMeasure hα hℓ hσ, interior_Ici, mem_Ioi]
  exact neg_one_div_lt_zero hℓ

/-- Pointwise exponential weight against `tsLeftPDFReal α ℓ σ` is Lebesgue integrable if and
only if $z \ge -1 / \ell$. -/
theorem integrable_exp_mul_tsLeftPDFReal_iff {α ℓ σ : ℝ} (hα : α ∈ Ioo 0 2) (hℓ : 0 < ℓ)
    (hσ : 0 < σ) (z : ℝ) :
    Integrable (fun x ↦ Real.exp (z * x) * tsLeftPDFReal α ℓ σ x) ↔ -1 / ℓ ≤ z := by
  have hmem : z ∈ integrableExpSet id (tsLeftMeasure α ℓ σ) ↔ -1 / ℓ ≤ z := by
    rw [integrableExpSet_tsLeftMeasure hα hℓ hσ, mem_Ici]
  simp only [integrableExpSet, mem_ofPred_eq, id_eq] at hmem
  rw [tsLeftMeasure_def,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_tsLeftPDFReal α ℓ σ).aemeasurable
      (ae_of_all _ (tsLeftPDFReal_nonneg α ℓ σ))] at hmem
  simpa only [smul_eq_mul, mul_comm (tsLeftPDFReal α ℓ σ _)] using hmem

private lemma integral_exp_mul_tsLeftPDFReal_eq_mgf (α ℓ σ z : ℝ) :
    (∫ x, Real.exp (z * x) * tsLeftPDFReal α ℓ σ x) = mgf id (tsLeftMeasure α ℓ σ) z := by
  rw [mgf, tsLeftMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_tsLeftPDFReal α ℓ σ).aemeasurable
      (ae_of_all _ (tsLeftPDFReal_nonneg α ℓ σ))]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [id_eq, mul_comm])

/-- Moment-generating function of $\mathrm{TS}_-(\alpha, \ell, \sigma)$ for
$\alpha \in (0, 2)$, $\alpha \ne 1$, $\ell > 0$, $\sigma > 0$, and $z \ge -1 / \ell$. -/
theorem mgf_tsLeftMeasure_of_ne_one {α ℓ σ z : ℝ} (hα : α ∈ Ioo 0 2) (hα1 : α ≠ 1)
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hz : -1 / ℓ ≤ z) :
    mgf id (tsLeftMeasure α ℓ σ) z =
      Real.exp ((σ ^ α / Real.cos (Real.pi * α / 2)) * (ℓ ^ (-α) - (z + 1 / ℓ) ^ α)) := by
  have hz' : 0 ≤ 1 / ℓ + z := nonneg_add_one_div_of_le hz
  rw [tsLeftMeasure_eq_tilted hα hℓ hσ,
    show ((1 / ℓ) * · : ℝ → ℝ) = (fun x ↦ (1 / ℓ) * id x) from rfl,
    TauCeti.mgf_tilted_mul id, div_eq_mul_inv,
    ← tsNormConst_eq_inv_mgf_leftStableMeasure hα hℓ hσ, tsNormConst_of_ne_one hα1,
    mgf_leftStableMeasure_of_ne_one hα hα1 hσ hz', mul_comm, ← Real.exp_add,
    Real.rpow_neg hℓ.le, add_comm (1 / ℓ) z]
  congr 1; ring

/-- Moment-generating function of $\mathrm{TS}_-(1, \ell, \sigma)$ for $\ell > 0$, $\sigma > 0$,
and $z \ge -1 / \ell$. -/
theorem mgf_tsLeftMeasure_one {ℓ σ z : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ) (hz : -1 / ℓ ≤ z) :
    mgf id (tsLeftMeasure 1 ℓ σ) z =
      Real.exp (σ * (2 / Real.pi) *
        (ℓ⁻¹ * Real.log ℓ + (z + 1 / ℓ) * Real.log (z + 1 / ℓ))) := by
  have h1 : (1 : ℝ) ∈ Ioo 0 2 := by norm_num
  have hz' : 0 ≤ 1 / ℓ + z := nonneg_add_one_div_of_le hz
  rw [tsLeftMeasure_eq_tilted h1 hℓ hσ,
    show ((1 / ℓ) * · : ℝ → ℝ) = (fun x ↦ (1 / ℓ) * id x) from rfl,
    TauCeti.mgf_tilted_mul id, div_eq_mul_inv,
    ← tsNormConst_eq_inv_mgf_leftStableMeasure h1 hℓ hσ, tsNormConst_one,
    mgf_leftStableMeasure_one hσ hz', mul_comm, ← Real.exp_add, add_comm (1 / ℓ) z]
  congr 1
  field_simp [hℓ.ne', Real.pi_ne_zero]

/-- Unified moment-generating function of $\mathrm{TS}_-(\alpha, \ell, \sigma)$ for all
$\alpha \in (0, 2)$, $\ell > 0$, $\sigma > 0$, and $z \ge -1 / \ell$. -/
theorem mgf_tsLeftMeasure {α ℓ σ z : ℝ} (hα : α ∈ Ioo 0 2) (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hz : -1 / ℓ ≤ z) :
    mgf id (tsLeftMeasure α ℓ σ) z =
      if α = 1 then
        Real.exp (σ * (2 / Real.pi) *
          (ℓ⁻¹ * Real.log ℓ + (z + 1 / ℓ) * Real.log (z + 1 / ℓ)))
      else
        Real.exp ((σ ^ α / Real.cos (Real.pi * α / 2)) * (ℓ ^ (-α) - (z + 1 / ℓ) ^ α)) := by
  split_ifs with hα1
  · subst hα1; exact mgf_tsLeftMeasure_one hℓ hσ hz
  · exact mgf_tsLeftMeasure_of_ne_one hα hα1 hℓ hσ hz

/-- Density-integral form of the moment-generating function of `tsLeftPDFReal α ℓ σ` for
$\alpha \in (0, 2)$, $\alpha \ne 1$, $\ell > 0$, $\sigma > 0$, and $z \ge -1 / \ell$. -/
theorem integral_exp_mul_tsLeftPDFReal_of_ne_one {α ℓ σ z : ℝ} (hα : α ∈ Ioo 0 2)
    (hα1 : α ≠ 1) (hℓ : 0 < ℓ) (hσ : 0 < σ) (hz : -1 / ℓ ≤ z) :
    (∫ x, Real.exp (z * x) * tsLeftPDFReal α ℓ σ x) =
      Real.exp ((σ ^ α / Real.cos (Real.pi * α / 2)) * (ℓ ^ (-α) - (z + 1 / ℓ) ^ α)) := by
  rw [integral_exp_mul_tsLeftPDFReal_eq_mgf, mgf_tsLeftMeasure_of_ne_one hα hα1 hℓ hσ hz]

/-- Density-integral form of the moment-generating function of `tsLeftPDFReal 1 ℓ σ` for
$\ell > 0$, $\sigma > 0$, and $z \ge -1 / \ell$. -/
theorem integral_exp_mul_tsLeftPDFReal_one {ℓ σ z : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hz : -1 / ℓ ≤ z) :
    (∫ x, Real.exp (z * x) * tsLeftPDFReal 1 ℓ σ x) =
      Real.exp (σ * (2 / Real.pi) *
        (ℓ⁻¹ * Real.log ℓ + (z + 1 / ℓ) * Real.log (z + 1 / ℓ))) := by
  rw [integral_exp_mul_tsLeftPDFReal_eq_mgf, mgf_tsLeftMeasure_one hℓ hσ hz]

end TemperedStableLeft

end Papers.arxiv_2604_17732
