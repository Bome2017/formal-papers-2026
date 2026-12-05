module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abu Safyan Ali, Elisa Calzola, Giacomo
   Dimarco, Lorenzo Pareschi, Thomas Rey, "How opinions shape epidemics: a graphon-based kinetic
   approach", arXiv:2605.14139 (v1), https://arxiv.org/abs/2605.14139. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graphon-Based Opinion Dynamics and Grazing-Collision Fokker--Planck Limit

Formalization of the binary opinion formation model, interaction kernels, weak Boltzmann collision
operator, quasi-invariant grazing-collision limit, and mean-field Fokker--Planck operator with
zero-flux boundary conditions from Abu Safyan Ali, Elisa Calzola, Giacomo Dimarco, Lorenzo
Pareschi, and Thomas Rey, *How opinions shape epidemics: a graphon-based kinetic approach*
(`arXiv:2605.14139v1`, Section 2.4, Section 4.1, and Appendix first-moment calculation), under
standard Lean axioms.

## Main declarations

* `opinionPost1`, `opinionPost2`: post-interaction opinions for binary compromise-diffusion rules.
* `lambdaSup`, `diffusionMarginInf`, `opinionPost_mem_Icc_pointwise`, `opinionPost_mem_Icc`:
  pointwise and uniform sufficient conditions preserving the opinion interval `[-1, 1]`.
* `opinionPost_sum_eq`, `integral_opinionPost_sum_eq`, `opinionPost_energy_dissipation`:
  conservation of mean opinion under symmetric interaction kernels and deterministic energy
  dissipation.
* `boundedConfidenceKernel`, `networkExpKernel`, `networkPowerKernel`,
  `coupledOpinionNetworkKernel`, `influenceRatio`, `influenceRatio_denom_pos`, `kernelP1`,
  `kernelP2`, `kernelP3`: opinion-based, network-based, and coupled graphon-opinion interaction
  kernels with strictly positive denominator guards and `[0, 1]` range bounds.
* `weakOpinionCollision`, `weakOpinionCollision_indep_w_eq_zero`,
  `weakOpinionCollision_first_moment_const`: repaired single-compartment weak Boltzmann collision
  operator, mass conservation, and constant-kernel first-moment identity.
* `integral_opinionPost1_sub`, `integral_opinionPost1_sub_sq`, `tendsto_grazingOpinionLimit`:
  first and second jump moments under quasi-invariant scaling and convergence of the rescaled
  Boltzmann difference quotient to the Fokker--Planck generator.
* `fpDrift`, `fpDiff`, `opinionFPFlux`, `opinionFPOp`, `integral_opinionFPOp_eq_zero`,
  `integral_mul_opinionFPOp_eq`, `integral_mul_opinionFPOp_weak`: nonlocal graphon Fokker--Planck
  operator, mass conservation, first-moment identity, and `C^2` weak duality under zero-flux
  boundary conditions at `w = ± 1`.
* `opinionDynamics_witness`: concrete non-vacuity instantiation for `D x w = 1 - w ^ 2` and
  `D_sqrt x w = √(1 - w ^ 2)`.

## Source correspondence

* Binary interaction rules: Section 2.4 (`\eqref{binaryinteraction}`).
* Bounds preservation: Section 2.4 (`\eqref{prop_1}`--`\eqref{prop_2}`).
* Interaction kernels: Section 2.4 (`\eqref{bounded_confidence}`, `\eqref{graphon_cases}`,
  `\eqref{opinion_network}`) and Section 4.1 (`\eqref{eq:kernels}`).
* Weak Boltzmann formulation: Section 2.4 (`\eqref{collisionoperater1}`--`\eqref{weekform}`).
* Quasi-invariant scaling and Fokker--Planck operator: Section 2.4
  (`\eqref{eq:scaling}`--`\eqref{collisionoperater3}`) and Appendix first-moment derivation.

## Formalization Notes

In `arXiv:2605.14139v1`, Section 2.4 (`\eqref{prop_1}`--`\eqref{prop_2}`, lines 612--630)
defines `\lambda^*` in the bounds-preservation proposition using a minimum over `w, w_* \in [-1, 1]`
and `x, y \in [0, 1]` rather than a supremum, and defines `d` via a minimum that does not exist
for `D(x, w) = \sqrt{1 - w^2}`. Because bounding `1 - \alpha_{\mathcal{JH}} P(w, w_*, x, y)` from
below requires an upper bound on `\alpha_{\mathcal{JH}} P`, `lambdaSup` uses `sSup`,
`diffusionMarginInf` uses `sInf` with the nonzero-denominator guard `D x w ≠ 0`, and
`opinionPost_mem_Icc` additionally generalizes the strict positivity hypotheses `0 < P`,
`0 < \alpha_{\mathcal{JH}}` in `\eqref{prop_1}` to `0 ≤ P`, `0 ≤ \alpha`. Furthermore,
`\eqref{weekform}` writes a two-agent symmetrized bracket for cross-compartment interactions
`\mathcal Q_{\mathcal J}(f_{\mathcal J}, f_{\mathcal H})` even when `\mathcal J \neq \mathcal H`;
`weakOpinionCollision` formalizes the single-agent weak operator consistent with
`\eqref{eq:taylor}`--`\eqref{eq:FP_operator}`.
-/

@[expose] public section

namespace Papers.arxiv_2605_14139

open Set MeasureTheory Filter
open scoped Topology Interval

/-! ### Section 1: Binary Opinion Interaction -/

/-- Post-interaction opinion of the first agent in a binary interaction with compromise parameter
`α`, interaction kernel `P`, and local diffusion `D`. -/
def opinionPost1 (α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (w wStar x y ζHJ : ℝ) : ℝ :=
  w + α * P w wStar x y * (wStar - w) + ζHJ * D x w

/-- Post-interaction opinion of the second agent in a binary interaction with compromise parameter
`α`, interaction kernel `P`, and local diffusion `D`. -/
def opinionPost2 (α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (w wStar x y ζJH : ℝ) : ℝ :=
  wStar + α * P wStar w y x * (w - wStar) + ζJH * D y wStar

@[simp]
theorem opinionPost1_def (α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (w wStar x y ζHJ : ℝ) :
    opinionPost1 α P D w wStar x y ζHJ =
      w + α * P w wStar x y * (wStar - w) + ζHJ * D x w := rfl

@[simp]
theorem opinionPost2_def (α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (w wStar x y ζJH : ℝ) :
    opinionPost2 α P D w wStar x y ζJH =
      wStar + α * P wStar w y x * (w - wStar) + ζJH * D y wStar := rfl

/-! ### Section 2: Bounds Preservation -/

/-- Uniform upper bound `sup_{w, w_* ∈ [-1, 1], x, y ∈ [0, 1]} α * P(w, w_*, x, y)` used in the
repaired bounds-preservation condition. -/
noncomputable def lambdaSup (α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ :=
  sSup {r | ∃ w ∈ Icc (-1 : ℝ) 1, ∃ wStar ∈ Icc (-1 : ℝ) 1,
    ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, r = α * P w wStar x y}

/-- Uniform diffusion margin `inf_{x ∈ [0, 1], w ∈ [-1, 1], D(x, w) ≠ 0} (1 - |w|) / |D(x, w)|`
controlling admissible stochastic fluctuations on `[-1, 1]`. -/
noncomputable def diffusionMarginInf (D : ℝ → ℝ → ℝ) : ℝ :=
  sInf {r | ∃ x ∈ Icc (0 : ℝ) 1, ∃ w ∈ Icc (-1 : ℝ) 1,
    D x w ≠ 0 ∧ r = (1 - |w|) / |D x w|}

theorem lambdaSup_def (α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) :
    lambdaSup α P = sSup {r | ∃ w ∈ Icc (-1 : ℝ) 1, ∃ wStar ∈ Icc (-1 : ℝ) 1,
      ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, r = α * P w wStar x y} := rfl

theorem diffusionMarginInf_def (D : ℝ → ℝ → ℝ) :
    diffusionMarginInf D = sInf {r | ∃ x ∈ Icc (0 : ℝ) 1, ∃ w ∈ Icc (-1 : ℝ) 1,
      D x w ≠ 0 ∧ r = (1 - |w|) / |D x w|} := rfl

/-- Pointwise bounds preservation for the first agent's post-interaction opinion. -/
theorem opinionPost_mem_Icc_pointwise (α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (w wStar x y ζHJ : ℝ) (hw : w ∈ Icc (-1 : ℝ) 1) (hwStar : wStar ∈ Icc (-1 : ℝ) 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hP0 : 0 ≤ P w wStar x y) (hP1 : P w wStar x y ≤ 1)
    (hζ : |ζHJ| * |D x w| ≤ (1 - α * P w wStar x y) * (1 - |w|)) :
    opinionPost1 α P D w wStar x y ζHJ ∈ Icc (-1 : ℝ) 1 := by
  set p : ℝ := α * P w wStar x y
  have hp0 : 0 ≤ p := mul_nonneg hα0 hP0
  have hp1 : p ≤ 1 := by nlinarith
  have hp_sub : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hw_abs : |w| ≤ 1 := abs_le.mpr hw
  have h_post : opinionPost1 α P D w wStar x y ζHJ =
      (1 - p) * w + p * wStar + ζHJ * D x w := by
    simp only [opinionPost1_def, p]
    ring
  have h_noise : |ζHJ * D x w| ≤ (1 - p) * (1 - |w|) := by
    simpa [abs_mul, p] using hζ
  have h_upper : opinionPost1 α P D w wStar x y ζHJ ≤ 1 := by
    rw [h_post]
    have h1 : (1 - p) * w ≤ (1 - p) * |w| := mul_le_mul_of_nonneg_left (le_abs_self w) hp_sub
    have h2 : p * wStar ≤ p * 1 := mul_le_mul_of_nonneg_left hwStar.2 hp0
    have h3 : ζHJ * D x w ≤ (1 - p) * (1 - |w|) := (le_abs_self _).trans h_noise
    linarith
  have h_lower : -1 ≤ opinionPost1 α P D w wStar x y ζHJ := by
    rw [h_post]
    have h1 : (1 - p) * (-|w|) ≤ (1 - p) * w :=
      mul_le_mul_of_nonneg_left (neg_abs_le w) hp_sub
    have h2 : p * (-1) ≤ p * wStar := mul_le_mul_of_nonneg_left hwStar.1 hp0
    have h3 : -((1 - p) * (1 - |w|)) ≤ ζHJ * D x w :=
      neg_le_of_abs_le h_noise
    linarith
  exact ⟨h_lower, h_upper⟩

/-- Pointwise bounds preservation for the second agent's post-interaction opinion. -/
theorem opinionPost2_mem_Icc_pointwise (α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (w wStar x y ζJH : ℝ) (hw : w ∈ Icc (-1 : ℝ) 1) (hwStar : wStar ∈ Icc (-1 : ℝ) 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hP0 : 0 ≤ P wStar w y x) (hP1 : P wStar w y x ≤ 1)
    (hζ : |ζJH| * |D y wStar| ≤ (1 - α * P wStar w y x) * (1 - |wStar|)) :
    opinionPost2 α P D w wStar x y ζJH ∈ Icc (-1 : ℝ) 1 :=
  opinionPost_mem_Icc_pointwise α P D wStar w y x ζJH hwStar hw hα0 hα1 hP0 hP1 hζ

private lemma opinionPost1_mem_Icc_of_uniform (α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ)
    (D : ℝ → ℝ → ℝ) (w wStar x y ζHJ : ℝ) (hw : w ∈ Icc (-1 : ℝ) 1)
    (hwStar : wStar ∈ Icc (-1 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (hP : ∀ u ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1,
      ∀ x' ∈ Icc (0 : ℝ) 1, ∀ y' ∈ Icc (0 : ℝ) 1, 0 ≤ P u v x' y' ∧ P u v x' y' ≤ 1)
    (hζ : D x w ≠ 0 → |ζHJ| ≤ (1 - lambdaSup α P) * diffusionMarginInf D) :
    opinionPost1 α P D w wStar x y ζHJ ∈ Icc (-1 : ℝ) 1 := by
  have hP_xy := hP w hw wStar hwStar x hx y hy
  refine opinionPost_mem_Icc_pointwise α P D w wStar x y ζHJ hw hwStar hα0 hα1 hP_xy.1 hP_xy.2 ?_
  by_cases hD : D x w = 0
  · simp only [hD, abs_zero, mul_zero]
    have hp1 : α * P w wStar x y ≤ 1 := by nlinarith [hP_xy.1, hP_xy.2]
    have hw_abs : 0 ≤ 1 - |w| := sub_nonneg.mpr (abs_le.mpr hw)
    exact mul_nonneg (sub_nonneg.mpr hp1) hw_abs
  · have hζ_le : |ζHJ| ≤ (1 - lambdaSup α P) * diffusionMarginInf D := hζ hD
    let S_lam : Set ℝ := {r | ∃ u ∈ Icc (-1 : ℝ) 1, ∃ v ∈ Icc (-1 : ℝ) 1,
      ∃ x' ∈ Icc (0 : ℝ) 1, ∃ y' ∈ Icc (0 : ℝ) 1, r = α * P u v x' y'}
    have hS_lam_mem : α * P w wStar x y ∈ S_lam :=
      ⟨w, hw, wStar, hwStar, x, hx, y, hy, rfl⟩
    have hS_lam_bdd : BddAbove S_lam := by
      refine ⟨1, ?_⟩
      rintro r ⟨u, hu, v, hv, x', hx', y', hy', rfl⟩
      have hP_uv := hP u hu v hv x' hx' y' hy'
      nlinarith
    have hp_le_sup : α * P w wStar x y ≤ lambdaSup α P := le_csSup hS_lam_bdd hS_lam_mem
    have hsup_le_one : lambdaSup α P ≤ 1 := csSup_le ⟨_, hS_lam_mem⟩ fun r hr ↦ by
      rcases hr with ⟨u, hu, v, hv, x', hx', y', hy', rfl⟩
      have hP_uv := hP u hu v hv x' hx' y' hy'
      nlinarith
    have h1_sub_sup : 0 ≤ 1 - lambdaSup α P := sub_nonneg.mpr hsup_le_one
    have h1_sub_le : 1 - lambdaSup α P ≤ 1 - α * P w wStar x y := sub_le_sub_left hp_le_sup 1
    let S_D : Set ℝ := {r | ∃ x' ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (-1 : ℝ) 1,
      D x' u ≠ 0 ∧ r = (1 - |u|) / |D x' u|}
    have hSD_mem : (1 - |w|) / |D x w| ∈ S_D := ⟨x, hx, w, hw, hD, rfl⟩
    have hSD_bdd : BddBelow S_D := by
      refine ⟨0, ?_⟩
      rintro r ⟨x', _, u, hu, _, rfl⟩
      exact div_nonneg (sub_nonneg.mpr (abs_le.mpr hu)) (abs_nonneg _)
    have hinf_nonneg : 0 ≤ diffusionMarginInf D := le_csInf ⟨_, hSD_mem⟩ fun r hr ↦ by
      rcases hr with ⟨x', _, u, hu, _, rfl⟩
      exact div_nonneg (sub_nonneg.mpr (abs_le.mpr hu)) (abs_nonneg _)
    have hinf_le : diffusionMarginInf D ≤ (1 - |w|) / |D x w| := csInf_le hSD_bdd hSD_mem
    have hD_pos : 0 < |D x w| := abs_pos.mpr hD
    calc
      |ζHJ| * |D x w|
          ≤ ((1 - lambdaSup α P) * diffusionMarginInf D) * |D x w| :=
        mul_le_mul_of_nonneg_right hζ_le hD_pos.le
      _ ≤ ((1 - α * P w wStar x y) * ((1 - |w|) / |D x w|)) * |D x w| := by
        refine mul_le_mul_of_nonneg_right ?_ hD_pos.le
        have h1p : 0 ≤ 1 - α * P w wStar x y :=
          sub_nonneg.mpr (by nlinarith [hP_xy.1, hP_xy.2])
        exact mul_le_mul h1_sub_le hinf_le hinf_nonneg h1p
      _ = (1 - α * P w wStar x y) * (1 - |w|) := by
        rw [mul_assoc, div_mul_cancel₀ _ hD_pos.ne']

/-- Uniform bounds preservation for both post-interaction opinions on `[-1, 1]` under the repaired
supremum-infimum condition. -/
theorem opinionPost_mem_Icc (α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (w wStar x y ζHJ ζJH : ℝ) (hw : w ∈ Icc (-1 : ℝ) 1) (hwStar : wStar ∈ Icc (-1 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (hP : ∀ u ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1,
      ∀ x' ∈ Icc (0 : ℝ) 1, ∀ y' ∈ Icc (0 : ℝ) 1, 0 ≤ P u v x' y' ∧ P u v x' y' ≤ 1)
    (hζHJ : D x w ≠ 0 → |ζHJ| ≤ (1 - lambdaSup α P) * diffusionMarginInf D)
    (hζJH : D y wStar ≠ 0 → |ζJH| ≤ (1 - lambdaSup α P) * diffusionMarginInf D) :
    opinionPost1 α P D w wStar x y ζHJ ∈ Icc (-1 : ℝ) 1 ∧
      opinionPost2 α P D w wStar x y ζJH ∈ Icc (-1 : ℝ) 1 :=
  ⟨opinionPost1_mem_Icc_of_uniform α P D w wStar x y ζHJ hw hwStar hx hy hα0 hα1 hP hζHJ,
    opinionPost1_mem_Icc_of_uniform α P D wStar w y x ζJH hwStar hw hy hx hα0 hα1 hP hζJH⟩

/-! ### Section 3: Mean-Opinion Conservation and Energy Dissipation -/

/-- Deterministic conservation of total opinion in a binary interaction when `P` is symmetric. -/
theorem opinionPost_sum_eq (α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (w wStar x y : ℝ) (hP : P w wStar x y = P wStar w y x) :
    opinionPost1 α P D w wStar x y 0 + opinionPost2 α P D w wStar x y 0 = w + wStar := by
  simp only [opinionPost1_def, opinionPost2_def, zero_mul, add_zero, hP]
  ring

/-- Conservation of expected total opinion for centered stochastic fluctuations when `P` is
symmetric. -/
theorem integral_opinionPost_sum_eq {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω)
    [IsProbabilityMeasure Pmeas] (α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (w wStar x y : ℝ) (ζHJ ζJH : Ω → ℝ) (hP : P w wStar x y = P wStar w y x)
    (hInt1 : Integrable ζHJ Pmeas) (hInt2 : Integrable ζJH Pmeas)
    (hMean1 : ∫ ω, ζHJ ω ∂Pmeas = 0) (hMean2 : ∫ ω, ζJH ω ∂Pmeas = 0) :
    ∫ ω, (opinionPost1 α P D w wStar x y (ζHJ ω) +
      opinionPost2 α P D w wStar x y (ζJH ω)) ∂Pmeas = w + wStar := by
  have h_eq : (fun ω ↦ opinionPost1 α P D w wStar x y (ζHJ ω) +
      opinionPost2 α P D w wStar x y (ζJH ω)) =
      fun ω ↦ (w + wStar) + (ζHJ ω * D x w + ζJH ω * D y wStar) := by
    ext ω
    simp only [opinionPost1_def, opinionPost2_def, hP]
    ring
  rw [h_eq]
  have hIntConst : Integrable (fun _ : Ω ↦ w + wStar) Pmeas := integrable_const _
  have hIntNoise : Integrable (fun ω ↦ ζHJ ω * D x w + ζJH ω * D y wStar) Pmeas :=
    (hInt1.mul_const _).add (hInt2.mul_const _)
  rw [integral_add hIntConst hIntNoise, integral_const, probReal_univ, one_smul,
    integral_add (hInt1.mul_const _) (hInt2.mul_const _), integral_mul_const, integral_mul_const,
    hMean1, hMean2, zero_mul, zero_mul, add_zero, add_zero]

/-- Exact algebraic identity for deterministic binary opinion energy change under symmetric `P`. -/
theorem opinionPost_energy_eq (α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (w wStar x y : ℝ) (hP : P w wStar x y = P wStar w y x) :
    opinionPost1 α P D w wStar x y 0 ^ 2 + opinionPost2 α P D w wStar x y 0 ^ 2 =
      w ^ 2 + wStar ^ 2 -
        2 * (α * P w wStar x y) * (1 - α * P w wStar x y) * (w - wStar) ^ 2 := by
  simp only [opinionPost1_def, opinionPost2_def, zero_mul, add_zero, hP]
  ring

/-- Deterministic energy identity and dissipation inequality for symmetric interaction kernels. -/
theorem opinionPost_energy_dissipation (α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (w wStar x y : ℝ) (hP : P w wStar x y = P wStar w y x)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hP0 : 0 ≤ P w wStar x y) (hP1 : P w wStar x y ≤ 1) :
    opinionPost1 α P D w wStar x y 0 ^ 2 + opinionPost2 α P D w wStar x y 0 ^ 2 =
      w ^ 2 + wStar ^ 2 -
        2 * (α * P w wStar x y) * (1 - α * P w wStar x y) * (w - wStar) ^ 2 ∧
    opinionPost1 α P D w wStar x y 0 ^ 2 + opinionPost2 α P D w wStar x y 0 ^ 2 ≤
      w ^ 2 + wStar ^ 2 := by
  have heq := opinionPost_energy_eq α P D w wStar x y hP
  refine ⟨heq, ?_⟩
  rw [heq]
  have hp0 : 0 ≤ α * P w wStar x y := mul_nonneg hα0 hP0
  have hp1 : α * P w wStar x y ≤ 1 := by nlinarith
  have hdiss : 0 ≤ 2 * (α * P w wStar x y) * (1 - α * P w wStar x y) * (w - wStar) ^ 2 := by
    positivity
  linarith

/-! ### Section 4: Graphon and Opinion Interaction Kernels -/

/-- Bounded-confidence interaction kernel `χ(|w - w_*| ≤ Δ)`. -/
noncomputable def boundedConfidenceKernel (Δ w wStar : ℝ) : ℝ :=
  if |w - wStar| ≤ Δ then 1 else 0

/-- Exponential network-based interaction kernel `exp(-γ * d_i(x) / d_i(y))`. -/
noncomputable def networkExpKernel (γ : ℝ) (di : ℝ → ℝ) (x y : ℝ) : ℝ :=
  Real.exp (-γ * (di x / di y))

/-- Power-law network-based interaction kernel `(1 + d_i(x) / d_i(y)) ^ (-γ)`. -/
noncomputable def networkPowerKernel (γ : ℝ) (di : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (1 + di x / di y) ^ (-γ)

/-- Coupled opinion--network interaction kernel `χ(|w - w_*| ≤ Δ(x, y)) * B(x, y)`. -/
noncomputable def coupledOpinionNetworkKernel (Δ : ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ)
    (w wStar x y : ℝ) : ℝ :=
  if |w - wStar| ≤ Δ x y then B x y else 0

/-- Normalized connectivity influence ratio `d_o(y)^α / (d_i(x)^α + d_o(y)^α)`. -/
noncomputable def influenceRatio (α : ℝ) (di do_ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (do_ y) ^ α / ((di x) ^ α + (do_ y) ^ α)

/-- First coupled kernel `P_1(w, w_*, x, y) = χ(|w - w_*| < 1) * H(x, y)`. -/
noncomputable def kernelP1 (α : ℝ) (di do_ : ℝ → ℝ) (w wStar x y : ℝ) : ℝ :=
  if |w - wStar| < 1 then influenceRatio α di do_ x y else 0

/-- Second coupled kernel `P_2(w, w_*, x, y) = χ(|w - w_*| < (3 / 2) * H(x, y))`. -/
noncomputable def kernelP2 (α : ℝ) (di do_ : ℝ → ℝ) (w wStar x y : ℝ) : ℝ :=
  if |w - wStar| < (3 / 2 : ℝ) * influenceRatio α di do_ x y then 1 else 0

/-- Third coupled kernel `P_3(w, w_*, x, y) = χ(|w - w_*| < (3 / 2) * H(x, y)) * H(x, y)`. -/
noncomputable def kernelP3 (α : ℝ) (di do_ : ℝ → ℝ) (w wStar x y : ℝ) : ℝ :=
  if |w - wStar| < (3 / 2 : ℝ) * influenceRatio α di do_ x y then
    influenceRatio α di do_ x y
  else 0

@[simp]
theorem boundedConfidenceKernel_def (Δ w wStar : ℝ) :
    boundedConfidenceKernel Δ w wStar = if |w - wStar| ≤ Δ then 1 else 0 := rfl

@[simp]
theorem networkExpKernel_def (γ : ℝ) (di : ℝ → ℝ) (x y : ℝ) :
    networkExpKernel γ di x y = Real.exp (-γ * (di x / di y)) := rfl

@[simp]
theorem networkPowerKernel_def (γ : ℝ) (di : ℝ → ℝ) (x y : ℝ) :
    networkPowerKernel γ di x y = (1 + di x / di y) ^ (-γ) := rfl

@[simp]
theorem coupledOpinionNetworkKernel_def (Δ : ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ) (w wStar x y : ℝ) :
    coupledOpinionNetworkKernel Δ B w wStar x y =
      if |w - wStar| ≤ Δ x y then B x y else 0 := rfl

@[simp]
theorem influenceRatio_def (α : ℝ) (di do_ : ℝ → ℝ) (x y : ℝ) :
    influenceRatio α di do_ x y = (do_ y) ^ α / ((di x) ^ α + (do_ y) ^ α) := rfl

@[simp]
theorem kernelP1_def (α : ℝ) (di do_ : ℝ → ℝ) (w wStar x y : ℝ) :
    kernelP1 α di do_ w wStar x y =
      if |w - wStar| < 1 then influenceRatio α di do_ x y else 0 := rfl

@[simp]
theorem kernelP2_def (α : ℝ) (di do_ : ℝ → ℝ) (w wStar x y : ℝ) :
    kernelP2 α di do_ w wStar x y =
      if |w - wStar| < (3 / 2 : ℝ) * influenceRatio α di do_ x y then 1 else 0 := rfl

@[simp]
theorem kernelP3_def (α : ℝ) (di do_ : ℝ → ℝ) (w wStar x y : ℝ) :
    kernelP3 α di do_ w wStar x y =
      if |w - wStar| < (3 / 2 : ℝ) * influenceRatio α di do_ x y then
        influenceRatio α di do_ x y
      else 0 := rfl

/-- The bounded-confidence kernel takes values in `[0, 1]`. -/
theorem boundedConfidenceKernel_mem_Icc (Δ w wStar : ℝ) :
    boundedConfidenceKernel Δ w wStar ∈ Icc (0 : ℝ) 1 := by
  rw [boundedConfidenceKernel_def]
  split_ifs <;> norm_num

/-- The exponential network kernel takes values in `[0, 1]` for `γ ≥ 0`, nonnegative `di x`, and
strictly positive `di y`. -/
theorem networkExpKernel_mem_Icc (γ : ℝ) (di : ℝ → ℝ) (x y : ℝ)
    (hγ : 0 ≤ γ) (hx : 0 ≤ di x) (hy : 0 < di y) :
    networkExpKernel γ di x y ∈ Icc (0 : ℝ) 1 := by
  rw [networkExpKernel_def]
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
  have hq : 0 ≤ di x / di y := div_nonneg hx hy.le
  nlinarith

/-- The power-law network kernel takes values in `[0, 1]` for `γ ≥ 0`, nonnegative `di x`, and
strictly positive `di y`. -/
theorem networkPowerKernel_mem_Icc (γ : ℝ) (di : ℝ → ℝ) (x y : ℝ)
    (hγ : 0 ≤ γ) (hx : 0 ≤ di x) (hy : 0 < di y) :
    networkPowerKernel γ di x y ∈ Icc (0 : ℝ) 1 := by
  rw [networkPowerKernel_def]
  have hq : 0 ≤ di x / di y := div_nonneg hx hy.le
  have hbase : 1 ≤ 1 + di x / di y := by linarith
  refine ⟨(Real.rpow_pos_of_pos (by linarith) (-γ)).le, ?_⟩
  exact Real.rpow_le_one_of_one_le_of_nonpos hbase (neg_nonpos.mpr hγ)

/-- The coupled opinion--network kernel takes values in `[0, 1]` whenever `B(x, y) ∈ [0, 1]`. -/
theorem coupledOpinionNetworkKernel_mem_Icc (Δ : ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ)
    (w wStar x y : ℝ) (hB : B x y ∈ Icc (0 : ℝ) 1) :
    coupledOpinionNetworkKernel Δ B w wStar x y ∈ Icc (0 : ℝ) 1 := by
  rw [coupledOpinionNetworkKernel_def]
  split_ifs
  · exact hB
  · norm_num

/-- For positive in-degree `di x` and nonnegative out-degree `do_ y`, the denominator
`(di x) ^ α + (do_ y) ^ α` of `influenceRatio` is strictly positive. -/
theorem influenceRatio_denom_pos (α : ℝ) (di do_ : ℝ → ℝ) (x y : ℝ)
    (hx : 0 < di x) (hy : 0 ≤ do_ y) :
    0 < (di x) ^ α + (do_ y) ^ α :=
  add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hx α) (Real.rpow_nonneg hy α)

/-- The connectivity influence ratio takes values in `[0, 1]` for nonnegative degrees and strictly
positive denominator `(di x) ^ α + (do_ y) ^ α`. -/
theorem influenceRatio_mem_Icc (α : ℝ) (di do_ : ℝ → ℝ) (x y : ℝ)
    (hx : 0 ≤ di x) (hy : 0 ≤ do_ y) (hpos : 0 < (di x) ^ α + (do_ y) ^ α) :
    influenceRatio α di do_ x y ∈ Icc (0 : ℝ) 1 := by
  rw [influenceRatio_def]
  have ha : 0 ≤ (di x) ^ α := Real.rpow_nonneg hx α
  have hb : 0 ≤ (do_ y) ^ α := Real.rpow_nonneg hy α
  exact ⟨div_nonneg hb hpos.le, (div_le_one hpos).mpr (le_add_of_nonneg_left ha)⟩

/-- The coupled kernel `P_1` takes values in `[0, 1]` for nonnegative degrees and strictly
positive denominator `(di x) ^ α + (do_ y) ^ α`. -/
theorem kernelP1_mem_Icc (α : ℝ) (di do_ : ℝ → ℝ) (w wStar x y : ℝ)
    (hx : 0 ≤ di x) (hy : 0 ≤ do_ y) (hpos : 0 < (di x) ^ α + (do_ y) ^ α) :
    kernelP1 α di do_ w wStar x y ∈ Icc (0 : ℝ) 1 := by
  rw [kernelP1_def]
  split_ifs
  · exact influenceRatio_mem_Icc α di do_ x y hx hy hpos
  · norm_num

/-- The coupled kernel `P_2` takes values in `[0, 1]`. -/
theorem kernelP2_mem_Icc (α : ℝ) (di do_ : ℝ → ℝ) (w wStar x y : ℝ) :
    kernelP2 α di do_ w wStar x y ∈ Icc (0 : ℝ) 1 := by
  rw [kernelP2_def]
  split_ifs <;> norm_num

/-- The coupled kernel `P_3` takes values in `[0, 1]` for nonnegative degrees and strictly
positive denominator `(di x) ^ α + (do_ y) ^ α`. -/
theorem kernelP3_mem_Icc (α : ℝ) (di do_ : ℝ → ℝ) (w wStar x y : ℝ)
    (hx : 0 ≤ di x) (hy : 0 ≤ do_ y) (hpos : 0 < (di x) ^ α + (do_ y) ^ α) :
    kernelP3 α di do_ w wStar x y ∈ Icc (0 : ℝ) 1 := by
  rw [kernelP3_def]
  split_ifs
  · exact influenceRatio_mem_Icc α di do_ x y hx hy hpos
  · norm_num

/-- Factorization `P_3(w, w_*, x, y) = P_2(w, w_*, x, y) * H(x, y)`. -/
theorem kernelP3_eq_kernelP2_mul_influenceRatio (α : ℝ) (di do_ : ℝ → ℝ) (w wStar x y : ℝ) :
    kernelP3 α di do_ w wStar x y =
      kernelP2 α di do_ w wStar x y * influenceRatio α di do_ x y := by
  rw [kernelP3_def, kernelP2_def]
  split_ifs <;> simp

/-! ### Section 5: Weak Boltzmann Operator and Quasi-Invariant Grazing-Collision Limit -/

/-- Repaired weak Boltzmann collision operator evaluating a smooth test observable `φ(x, w)`
against the single-compartment opinion increment of `fJ` induced by interactions with `fH`. -/
noncomputable def weakOpinionCollision {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω)
    (B : ℝ → ℝ → ℝ) (α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (ζ : Ω → ℝ) (fJ fH φ : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1,
    ∫ w in Icc (-1 : ℝ) 1, ∫ wStar in Icc (-1 : ℝ) 1,
      B x y * (∫ ω, (φ x (opinionPost1 α P D w wStar x y (ζ ω)) - φ x w) ∂Pmeas) *
        fJ x w * fH y wStar

/-- Unfolded integral formula for `weakOpinionCollision`. -/
theorem weakOpinionCollision_def {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω)
    (B : ℝ → ℝ → ℝ) (α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (ζ : Ω → ℝ) (fJ fH φ : ℝ → ℝ → ℝ) :
    weakOpinionCollision Pmeas B α P D ζ fJ fH φ =
      ∫ x in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1,
        ∫ w in Icc (-1 : ℝ) 1, ∫ wStar in Icc (-1 : ℝ) 1,
          B x y * (∫ ω, (φ x (opinionPost1 α P D w wStar x y (ζ ω)) - φ x w) ∂Pmeas) *
            fJ x w * fH y wStar := rfl

/-- Mass conservation for the weak Boltzmann collision operator: when the observable depends
only on network position `x`, the weak collision integral vanishes. -/
theorem weakOpinionCollision_indep_w_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (Pmeas : Measure Ω) (B : ℝ → ℝ → ℝ) (α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ)
    (D : ℝ → ℝ → ℝ) (ζ : Ω → ℝ) (fJ fH : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) :
    weakOpinionCollision Pmeas B α P D ζ fJ fH (fun x _ ↦ ψ x) = 0 := by
  rw [weakOpinionCollision_def]
  simp only [sub_self, integral_zero, mul_zero, zero_mul]

/-- Expected opinion increment under the quasi-invariant scaling `α ↦ ε * α`. -/
theorem integral_opinionPost1_sub {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω)
    [IsProbabilityMeasure Pmeas] (ε α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (w wStar x y : ℝ) (ζ : Ω → ℝ) (hInt : Integrable ζ Pmeas)
    (hMean : ∫ ω, ζ ω ∂Pmeas = 0) :
    ∫ ω, (opinionPost1 (ε * α) P D w wStar x y (ζ ω) - w) ∂Pmeas =
      ε * α * P w wStar x y * (wStar - w) := by
  have h_eq : (fun ω ↦ opinionPost1 (ε * α) P D w wStar x y (ζ ω) - w) =
      fun ω ↦ ε * α * P w wStar x y * (wStar - w) + ζ ω * D x w := by
    ext ω
    simp only [opinionPost1_def]
    ring
  rw [h_eq, integral_add (integrable_const _) (hInt.mul_const _), integral_const,
    probReal_univ, one_smul, integral_mul_const, hMean, zero_mul, add_zero]

private lemma integrableOn_snd_mul_of_Icc_prod {f : ℝ → ℝ → ℝ}
    (hf : IntegrableOn (fun q : ℝ × ℝ ↦ f q.1 q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) volume) :
    IntegrableOn (fun q : ℝ × ℝ ↦ q.2 * f q.1 q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) volume := by
  have hS : MeasurableSet (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  refine hf.abs.mono' (continuous_snd.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hS] with q hq
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hq.2)

private lemma slice_integrableOn_and_setIntegral_Icc_prod {F : ℝ × ℝ → ℝ}
    (hF : IntegrableOn F (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) volume) :
    (∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
      IntegrableOn (fun w ↦ F (x, w)) (Icc (-1 : ℝ) 1) volume) ∧
    IntegrableOn (fun x ↦ ∫ w in Icc (-1 : ℝ) 1, F (x, w)) (Icc (0 : ℝ) 1) volume ∧
    (∫ x in Icc (0 : ℝ) 1, ∫ w in Icc (-1 : ℝ) 1, F (x, w)) =
      ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F q := by
  have hF_prod : IntegrableOn F (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hF
  have hF_rest : Integrable F
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hF_prod
  refine ⟨((integrable_prod_iff hF_rest.aestronglyMeasurable).mp hF_rest).1,
    hF_rest.integral_prod_left, ?_⟩
  rw [Measure.volume_eq_prod]
  exact (setIntegral_prod F hF_prod).symm

/-- First opinion moment of the weak Boltzmann collision operator for constant graphon
`B ≡ Bbar`, constant interaction kernel `P ≡ 1`, and centered noise `ζ`: evaluating against
`φ(x, w) = w` yields `α * Bbar * (ρ_J * m_1(f_H) - ρ_H * m_1(f_J))`. -/
theorem weakOpinionCollision_first_moment_const {Ω : Type*} [MeasurableSpace Ω]
    (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas] (Bbar α : ℝ) (D : ℝ → ℝ → ℝ)
    (ζ : Ω → ℝ) (fJ fH : ℝ → ℝ → ℝ) (hIntζ : Integrable ζ Pmeas)
    (hMeanζ : ∫ ω, ζ ω ∂Pmeas = 0)
    (hfJ : IntegrableOn (fun q : ℝ × ℝ ↦ fJ q.1 q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) volume)
    (hfH : IntegrableOn (fun q : ℝ × ℝ ↦ fH q.1 q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) volume) :
    weakOpinionCollision Pmeas (fun _ _ ↦ Bbar) α (fun _ _ _ _ ↦ 1) D ζ fJ fH
      (fun _ w ↦ w) =
    α * Bbar *
      ((∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, fJ q.1 q.2) *
        (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.2 * fH q.1 q.2) -
      (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, fH q.1 q.2) *
        (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.2 * fJ q.1 q.2)) := by
  obtain ⟨hFJ_ae, hRJ_int, hRJ_eq⟩ := slice_integrableOn_and_setIntegral_Icc_prod hfJ
  obtain ⟨hMJ_ae, hMJ_int, hMJ_eq⟩ :=
    slice_integrableOn_and_setIntegral_Icc_prod (integrableOn_snd_mul_of_Icc_prod hfJ)
  obtain ⟨hFH_ae, hRH_int, hRH_eq⟩ := slice_integrableOn_and_setIntegral_Icc_prod hfH
  obtain ⟨hMH_ae, hMH_int, hMH_eq⟩ :=
    slice_integrableOn_and_setIntegral_Icc_prod (integrableOn_snd_mul_of_Icc_prod hfH)
  set RJ : ℝ → ℝ := fun x ↦ ∫ w in Icc (-1 : ℝ) 1, fJ x w
  set MJ : ℝ → ℝ := fun x ↦ ∫ w in Icc (-1 : ℝ) 1, w * fJ x w
  set RH : ℝ → ℝ := fun y ↦ ∫ wStar in Icc (-1 : ℝ) 1, fH y wStar
  set MH : ℝ → ℝ := fun y ↦ ∫ wStar in Icc (-1 : ℝ) 1, wStar * fH y wStar
  rw [weakOpinionCollision_def]
  have h_exp : ∀ x y w wStar : ℝ,
      ∫ ω, (opinionPost1 α (fun _ _ _ _ ↦ 1) D w wStar x y (ζ ω) - w) ∂Pmeas =
        α * (wStar - w) := by
    intro x y w wStar
    have h := integral_opinionPost1_sub Pmeas 1 α (fun _ _ _ _ ↦ 1) D w wStar x y ζ hIntζ hMeanζ
    simpa only [one_mul, mul_one] using h
  simp_rw [h_exp]
  have h_outer : ∫ x in Icc (0 : ℝ) 1,
      (∫ y in Icc (0 : ℝ) 1, ∫ w in Icc (-1 : ℝ) 1, ∫ wStar in Icc (-1 : ℝ) 1,
        Bbar * (α * (wStar - w)) * fJ x w * fH y wStar) =
      ∫ x in Icc (0 : ℝ) 1,
        (α * Bbar * (∫ y in Icc (0 : ℝ) 1, MH y) * RJ x -
          α * Bbar * (∫ y in Icc (0 : ℝ) 1, RH y) * MJ x) := by
    refine integral_congr_ae ?_
    filter_upwards [hFJ_ae, hMJ_ae] with x hx_fJ hx_mJ
    have h_inner_y : ∫ y in Icc (0 : ℝ) 1,
        (∫ w in Icc (-1 : ℝ) 1, ∫ wStar in Icc (-1 : ℝ) 1,
          Bbar * (α * (wStar - w)) * fJ x w * fH y wStar) =
        ∫ y in Icc (0 : ℝ) 1, (α * Bbar * RJ x * MH y - α * Bbar * MJ x * RH y) := by
      refine integral_congr_ae ?_
      filter_upwards [hFH_ae, hMH_ae] with y hy_fH hy_mH
      have h_wStar : ∀ w : ℝ,
          ∫ wStar in Icc (-1 : ℝ) 1, Bbar * (α * (wStar - w)) * fJ x w * fH y wStar =
            (α * Bbar * MH y) * fJ x w - (α * Bbar * RH y) * (w * fJ x w) := by
        intro w
        have h_alg : (fun wStar : ℝ ↦ Bbar * (α * (wStar - w)) * fJ x w * fH y wStar) =
            fun wStar ↦ (α * Bbar * fJ x w) * (wStar * fH y wStar) -
              (α * Bbar * (w * fJ x w)) * fH y wStar := by
          ext wStar
          ring
        rw [h_alg, integral_sub (hy_mH.const_mul _) (hy_fH.const_mul _),
          integral_const_mul, integral_const_mul]
        simp only [MH, RH]
        ring
      simp_rw [h_wStar]
      rw [integral_sub (hx_fJ.const_mul _) (hx_mJ.const_mul _),
        integral_const_mul, integral_const_mul]
      simp only [RJ, MJ]
      ring
    rw [h_inner_y, integral_sub (hMH_int.const_mul _) (hRH_int.const_mul _),
      integral_const_mul, integral_const_mul]
    ring
  rw [h_outer, integral_sub (hRJ_int.const_mul _) (hMJ_int.const_mul _),
    integral_const_mul, integral_const_mul]
  simp only [RJ, MJ, RH, MH, hRJ_eq, hMJ_eq, hRH_eq, hMH_eq]
  ring

/-- Expected squared opinion increment under the quasi-invariant scaling `α ↦ ε * α` and
`Var(ζ) = ε * σ^2`. -/
theorem integral_opinionPost1_sub_sq {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω)
    [IsProbabilityMeasure Pmeas] (ε α σ : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (w wStar x y : ℝ) (ζ : Ω → ℝ) (hInt1 : Integrable ζ Pmeas)
    (hInt2 : Integrable (fun ω ↦ (ζ ω) ^ 2) Pmeas) (hMean : ∫ ω, ζ ω ∂Pmeas = 0)
    (hVar : ∫ ω, (ζ ω) ^ 2 ∂Pmeas = ε * σ ^ 2) :
    ∫ ω, (opinionPost1 (ε * α) P D w wStar x y (ζ ω) - w) ^ 2 ∂Pmeas =
      ε * (σ ^ 2 * D x w ^ 2 + ε * α ^ 2 * P w wStar x y ^ 2 * (wStar - w) ^ 2) := by
  set a : ℝ := ε * α * P w wStar x y * (wStar - w)
  set b : ℝ := D x w
  have h_eq : (fun ω ↦ (opinionPost1 (ε * α) P D w wStar x y (ζ ω) - w) ^ 2) =
      fun ω ↦ (a ^ 2 + 2 * a * b * ζ ω) + b ^ 2 * (ζ ω) ^ 2 := by
    ext ω
    simp only [opinionPost1_def, a, b]
    ring
  rw [h_eq]
  have hIntA : Integrable (fun ω ↦ a ^ 2 + 2 * a * b * ζ ω) Pmeas :=
    (integrable_const _).add (hInt1.const_mul _)
  have hIntB : Integrable (fun ω ↦ b ^ 2 * (ζ ω) ^ 2) Pmeas := hInt2.const_mul _
  rw [integral_add hIntA hIntB, integral_add (integrable_const _) (hInt1.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, hMean, mul_zero,
    add_zero, integral_const_mul, hVar]
  simp only [a, b]
  ring

private lemma taylor_cubic_bound {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) {M : ℝ}
    (hM : ∀ u : ℝ, |iteratedDeriv 3 φ u| ≤ M) (w h : ℝ) :
    |φ (w + h) - φ w - h * deriv φ w - (1 / 2 : ℝ) * h ^ 2 * deriv (deriv φ) w| ≤
      M * |h| ^ 3 / 6 := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hw_ne : w ≠ w + h := fun heq ↦ hh (by linarith)
  obtain ⟨c, _, hc⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hw_ne hφ.contDiffOn
  have hu : UniqueDiffOn ℝ (uIcc w (w + h)) := uniqueDiffOn_uIcc hw_ne
  have h_eval : taylorWithinEval φ 2 (uIcc w (w + h)) w (w + h) =
      φ w + h * deriv φ w + (1 / 2 : ℝ) * h ^ 2 * deriv (deriv φ) w := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    have h0 : iteratedDerivWithin 0 φ (uIcc w (w + h)) w = φ w := by
      simp
    have h1 : iteratedDerivWithin 1 φ (uIcc w (w + h)) w = deriv φ w := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (hφ.contDiffAt.of_le (by norm_num))
        left_mem_uIcc, iteratedDeriv_one]
    have h2 : iteratedDerivWithin 2 φ (uIcc w (w + h)) w = deriv (deriv φ) w := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (hφ.contDiffAt.of_le (by norm_num))
        left_mem_uIcc, iteratedDeriv_succ, iteratedDeriv_one]
    rw [h0, h1, h2]
    norm_num [Nat.factorial]
  rw [h_eval] at hc
  have h_rem : φ (w + h) - φ w - h * deriv φ w - (1 / 2 : ℝ) * h ^ 2 * deriv (deriv φ) w =
      iteratedDeriv 3 φ c * h ^ 3 / 6 := by
    have hc' : φ (w + h) - (φ w + h * deriv φ w + (1 / 2 : ℝ) * h ^ 2 * deriv (deriv φ) w) =
        iteratedDeriv 3 φ c * h ^ 3 / 6 := by
      convert hc using 2
      · ring
      · norm_num [Nat.factorial]
    linarith
  rw [h_rem, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hM c) (by positivity)) (by norm_num)

private lemma abs_add_cube_le (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ 3 ≤ 4 * (u ^ 3 + v ^ 3) := by
  have hsq : 0 ≤ (u - v) ^ 2 := sq_nonneg (u - v)
  have hprod : 0 ≤ (u + v) * (u - v) ^ 2 := mul_nonneg (add_nonneg hu hv) hsq
  linarith

/-- Quasi-invariant grazing-collision limit: for a `C^3` observable `φ` with bounded third
derivative and rescaled centered jump variables `ζ ε` with second moment `ε * σ^2` and third
moment `O(ε^(3/2))`, the rescaled Boltzmann difference quotient converges as `ε → 0⁺` to the
Fokker--Planck generator applied to `φ`. -/
theorem tendsto_grazingOpinionLimit {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω)
    [IsProbabilityMeasure Pmeas] (φ : ℝ → ℝ) (hφ : ContDiff ℝ 3 φ)
    (hM : ∃ M : ℝ, ∀ u : ℝ, |iteratedDeriv 3 φ u| ≤ M)
    (α σ C : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ) (w wStar x y : ℝ) (ζ : ℝ → Ω → ℝ)
    (hInt1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (ζ ε) Pmeas)
    (hInt2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (fun ω ↦ (ζ ε ω) ^ 2) Pmeas)
    (hInt3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (fun ω ↦ |ζ ε ω| ^ 3) Pmeas)
    (hMean : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ ω, ζ ε ω ∂Pmeas = 0)
    (hVar : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ ω, (ζ ε ω) ^ 2 ∂Pmeas = ε * σ ^ 2)
    (hMom3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ ω, |ζ ε ω| ^ 3 ∂Pmeas ≤ C * ε ^ (3 / 2 : ℝ)) :
    Tendsto (fun ε ↦ (∫ ω, (φ (opinionPost1 (ε * α) P D w wStar x y (ζ ε ω)) - φ w) ∂Pmeas) / ε)
      (𝓝[>] (0 : ℝ))
      (𝓝 (α * P w wStar x y * (wStar - w) * deriv φ w +
        (σ ^ 2 / 2) * D x w ^ 2 * deriv (deriv φ) w)) := by
  obtain ⟨M_raw, hM_raw⟩ := hM
  set M : ℝ := max M_raw 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM_bound : ∀ u : ℝ, |iteratedDeriv 3 φ u| ≤ M := fun u ↦ (hM_raw u).trans (le_max_left _ _)
  set a : ℝ := α * P w wStar x y * (wStar - w)
  set b : ℝ := D x w
  set L : ℝ := a * deriv φ w + (σ ^ 2 / 2) * b ^ 2 * deriv (deriv φ) w
  let rem : ℝ → ℝ := fun ε ↦
    (∫ ω, (φ (opinionPost1 (ε * α) P D w wStar x y (ζ ε ω)) - φ w) ∂Pmeas) / ε -
      (L + ε * ((1 / 2 : ℝ) * a ^ 2 * deriv (deriv φ) w))
  have h_decomp : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ ω, (φ (opinionPost1 (ε * α) P D w wStar x y (ζ ε ω)) - φ w) ∂Pmeas) / ε =
        (L + ε * ((1 / 2 : ℝ) * a ^ 2 * deriv (deriv φ) w)) + rem ε := by
    refine Eventually.of_forall fun ε ↦ by simp [rem]
  have h_rem_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖rem ε‖ ≤ (2 * M / 3) * |a| ^ 3 * ε ^ 2 + (2 * M / 3) * |b| ^ 3 * C * Real.sqrt ε := by
    have hPos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 : ℝ) < ε := self_mem_nhdsWithin
    filter_upwards [hPos, hInt1, hInt2, hInt3, hMean, hVar, hMom3] with
      ε hε hI1 hI2 hI3 hMn hVr hM3
    let Δ : Ω → ℝ := fun ω ↦ opinionPost1 (ε * α) P D w wStar x y (ζ ε ω) - w
    let R : Ω → ℝ := fun ω ↦
      φ (w + Δ ω) - φ w - Δ ω * deriv φ w - (1 / 2 : ℝ) * (Δ ω) ^ 2 * deriv (deriv φ) w
    have hΔ_eq : ∀ ω, Δ ω = ε * a + b * ζ ε ω := fun ω ↦ by
      simp only [Δ, opinionPost1_def, a, b]
      ring
    have hPost_eq : ∀ ω, opinionPost1 (ε * α) P D w wStar x y (ζ ε ω) = w + Δ ω := fun ω ↦ by
      simp only [Δ]
      ring
    have hIntΔ : Integrable Δ Pmeas := by
      have h_fn : Δ = fun ω ↦ ε * a + ζ ε ω * b := by
        ext ω
        rw [hΔ_eq ω]
        ring
      rw [h_fn]
      exact (integrable_const _).add (hI1.mul_const _)
    have hIntΔ2 : Integrable (fun ω ↦ (Δ ω) ^ 2) Pmeas := by
      have h_fn : (fun ω ↦ (Δ ω) ^ 2) =
          fun ω ↦ ((ε * a) ^ 2 + 2 * (ε * a) * b * ζ ε ω) + b ^ 2 * (ζ ε ω) ^ 2 := by
        ext ω
        rw [hΔ_eq ω]
        ring
      rw [h_fn]
      exact ((integrable_const _).add (hI1.const_mul _)).add (hI2.const_mul _)
    have hIntΔ3 : Integrable (fun ω ↦ |Δ ω| ^ 3) Pmeas := by
      have h_dom : Integrable (fun ω ↦ 4 * |ε * a| ^ 3 + 4 * |b| ^ 3 * |ζ ε ω| ^ 3) Pmeas :=
        (integrable_const _).add (hI3.const_mul _)
      refine h_dom.mono' (hIntΔ.aestronglyMeasurable.norm.pow 3) (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hΔ_eq ω]
      have h1 : |ε * a + b * ζ ε ω| ^ 3 ≤ (|ε * a| + |b| * |ζ ε ω|) ^ 3 := by
        gcongr
        simpa [abs_mul] using abs_add_le (ε * a) (b * ζ ε ω)
      have h2 := abs_add_cube_le |ε * a| (|b| * |ζ ε ω|) (abs_nonneg _) (by positivity)
      have h3 : (|b| * |ζ ε ω|) ^ 3 = |b| ^ 3 * |ζ ε ω| ^ 3 := by ring
      linarith
    have hIntR : Integrable R Pmeas := by
      refine (hIntΔ3.const_mul (M / 6)).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
      · have h_meas_φ : AEStronglyMeasurable (fun ω ↦ φ (w + Δ ω)) Pmeas :=
          hφ.continuous.comp_aestronglyMeasurable
            (aestronglyMeasurable_const.add hIntΔ.aestronglyMeasurable)
        have h_meas_lin : AEStronglyMeasurable
            (fun ω ↦ Δ ω * deriv φ w + (1 / 2 : ℝ) * (Δ ω) ^ 2 * deriv (deriv φ) w) Pmeas :=
          (hIntΔ.aestronglyMeasurable.mul_const _).add
            ((hIntΔ2.aestronglyMeasurable.const_mul _).mul_const _)
        have hR_eq : R = fun ω ↦ (φ (w + Δ ω) - φ w) -
            (Δ ω * deriv φ w + (1 / 2 : ℝ) * (Δ ω) ^ 2 * deriv (deriv φ) w) := by
          ext ω
          simp only [R]
          ring
        rw [hR_eq]
        exact (h_meas_φ.sub aestronglyMeasurable_const).sub h_meas_lin
      · rw [Real.norm_eq_abs]
        exact (taylor_cubic_bound hφ hM_bound w (Δ ω)).trans_eq (by ring)
    have h_int_split :
        (∫ ω, (φ (opinionPost1 (ε * α) P D w wStar x y (ζ ε ω)) - φ w) ∂Pmeas) / ε =
          (L + ε * ((1 / 2 : ℝ) * a ^ 2 * deriv (deriv φ) w)) + (∫ ω, R ω ∂Pmeas) / ε := by
      have h_fn : (fun ω ↦ φ (opinionPost1 (ε * α) P D w wStar x y (ζ ε ω)) - φ w) =
          fun ω ↦ (Δ ω * deriv φ w + (1 / 2 : ℝ) * (Δ ω) ^ 2 * deriv (deriv φ) w) + R ω := by
        ext ω
        rw [hPost_eq ω]
        simp only [R]
        ring
      have hIntLin : Integrable
          (fun ω ↦ Δ ω * deriv φ w + (1 / 2 : ℝ) * (Δ ω) ^ 2 * deriv (deriv φ) w) Pmeas :=
        (hIntΔ.mul_const _).add ((hIntΔ2.const_mul _).mul_const _)
      rw [h_fn, integral_add hIntLin hIntR,
        integral_add (hIntΔ.mul_const _) ((hIntΔ2.const_mul _).mul_const _),
        integral_mul_const, integral_mul_const, integral_const_mul]
      have hI1' := integral_opinionPost1_sub Pmeas ε α P D w wStar x y (ζ ε) hI1 hMn
      have hI2' := integral_opinionPost1_sub_sq Pmeas ε α σ P D w wStar x y (ζ ε) hI1 hI2 hMn hVr
      change ((∫ ω, Δ ω ∂Pmeas) * deriv φ w +
        (1 / 2 : ℝ) * (∫ ω, (Δ ω) ^ 2 ∂Pmeas) * deriv (deriv φ) w + ∫ ω, R ω ∂Pmeas) / ε = _
      rw [hI1', hI2']
      simp only [L, a, b]
      field_simp [hε.ne']
      ring
    have h_rem_eq : rem ε = (∫ ω, R ω ∂Pmeas) / ε := by
      simp only [rem, h_int_split]
      ring
    rw [h_rem_eq, Real.norm_eq_abs, abs_div, abs_of_pos hε]
    have h_abs_int : |∫ ω, R ω ∂Pmeas| ≤ ∫ ω, |R ω| ∂Pmeas := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm R
    have h_int_R_le : ∫ ω, |R ω| ∂Pmeas ≤
        (M / 6) * (4 * ε ^ 3 * |a| ^ 3 + 4 * |b| ^ 3 * (C * ε ^ (3 / 2 : ℝ))) := by
      have h_pt : ∀ ω, |R ω| ≤
          (M / 6) * (4 * ε ^ 3 * |a| ^ 3 + 4 * |b| ^ 3 * |ζ ε ω| ^ 3) := by
        intro ω
        have htc := taylor_cubic_bound hφ hM_bound w (Δ ω)
        have h1 : |Δ ω| ^ 3 ≤ (|ε * a| + |b| * |ζ ε ω|) ^ 3 := by
          rw [hΔ_eq ω]
          gcongr
          simpa [abs_mul] using abs_add_le (ε * a) (b * ζ ε ω)
        have h2 := abs_add_cube_le |ε * a| (|b| * |ζ ε ω|) (abs_nonneg _) (by positivity)
        have h3 : |ε * a| ^ 3 = ε ^ 3 * |a| ^ 3 := by
          rw [abs_mul, abs_of_pos hε]
          ring
        have h4 : (|b| * |ζ ε ω|) ^ 3 = |b| ^ 3 * |ζ ε ω| ^ 3 := by ring
        have h5 : |Δ ω| ^ 3 ≤ 4 * ε ^ 3 * |a| ^ 3 + 4 * |b| ^ 3 * |ζ ε ω| ^ 3 := by linarith
        calc
          |R ω| ≤ M * |Δ ω| ^ 3 / 6 := htc
          _ = (M / 6) * |Δ ω| ^ 3 := by ring
          _ ≤ (M / 6) * (4 * ε ^ 3 * |a| ^ 3 + 4 * |b| ^ 3 * |ζ ε ω| ^ 3) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
      have h_dom_int : Integrable
          (fun ω ↦ (M / 6) * (4 * ε ^ 3 * |a| ^ 3 + 4 * |b| ^ 3 * |ζ ε ω| ^ 3)) Pmeas :=
        ((integrable_const _).add (hI3.const_mul _)).const_mul _
      calc
        ∫ ω, |R ω| ∂Pmeas
            ≤ ∫ ω, (M / 6) * (4 * ε ^ 3 * |a| ^ 3 + 4 * |b| ^ 3 * |ζ ε ω| ^ 3) ∂Pmeas :=
          integral_mono hIntR.abs h_dom_int h_pt
        _ = (M / 6) * (4 * ε ^ 3 * |a| ^ 3 + 4 * |b| ^ 3 * ∫ ω, |ζ ε ω| ^ 3 ∂Pmeas) := by
          rw [integral_const_mul, integral_add (integrable_const _) (hI3.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul]
        _ ≤ (M / 6) * (4 * ε ^ 3 * |a| ^ 3 + 4 * |b| ^ 3 * (C * ε ^ (3 / 2 : ℝ))) := by
          gcongr
    have h_rpow : ε ^ (3 / 2 : ℝ) = ε * Real.sqrt ε := by
      have h_add : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
      rw [h_add, Real.rpow_add hε, Real.rpow_one, ← Real.sqrt_eq_rpow]
    calc
      |∫ ω, R ω ∂Pmeas| / ε
          ≤ ((M / 6) * (4 * ε ^ 3 * |a| ^ 3 + 4 * |b| ^ 3 * (C * ε ^ (3 / 2 : ℝ)))) / ε :=
        div_le_div_of_nonneg_right (h_abs_int.trans h_int_R_le) hε.le
      _ = (2 * M / 3) * |a| ^ 3 * ε ^ 2 + (2 * M / 3) * |b| ^ 3 * C * Real.sqrt ε := by
        rw [h_rpow]
        field_simp [hε.ne']
        ring
  have h_rem_tendsto : Tendsto rem (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h_bound_tendsto :
        Tendsto (fun ε : ℝ ↦ (2 * M / 3) * |a| ^ 3 * ε ^ 2 +
          (2 * M / 3) * |b| ^ 3 * C * Real.sqrt ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ ↦ (2 * M / 3) * |a| ^ 3 * ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun ε : ℝ ↦ (2 * M / 3) * |a| ^ 3 * ε ^ 2) := by fun_prop
        simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
      have h2 : Tendsto (fun ε : ℝ ↦ (2 * M / 3) * |b| ^ 3 * C * Real.sqrt ε)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun ε : ℝ ↦ (2 * M / 3) * |b| ^ 3 * C * Real.sqrt ε) := by fun_prop
        simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
      simpa using h1.add h2
    exact squeeze_zero_norm' h_rem_bound h_bound_tendsto
  have h_main_tendsto :
      Tendsto (fun ε : ℝ ↦ L + ε * ((1 / 2 : ℝ) * a ^ 2 * deriv (deriv φ) w))
        (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    have hc : Continuous (fun ε : ℝ ↦ L + ε * ((1 / 2 : ℝ) * a ^ 2 * deriv (deriv φ) w)) := by
      fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
  have h_sum_tendsto :
      Tendsto (fun ε : ℝ ↦ (L + ε * ((1 / 2 : ℝ) * a ^ 2 * deriv (deriv φ) w)) + rem ε)
        (𝓝[>] (0 : ℝ)) (𝓝 (L + 0)) := h_main_tendsto.add h_rem_tendsto
  rw [add_zero] at h_sum_tendsto
  exact h_sum_tendsto.congr' (h_decomp.mono fun _ h ↦ h.symm)

/-! ### Section 6: Mean-Field Fokker--Planck Operator and Zero-Flux Moments -/

/-- Nonlocal graphon drift coefficient `P[f_H](x, w)` in the mean-field Fokker--Planck operator. -/
noncomputable def fpDrift (B : ℝ → ℝ → ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ)
    (fH : ℝ → ℝ → ℝ) (x w : ℝ) : ℝ :=
  ∫ y in Icc (0 : ℝ) 1, ∫ wStar in Icc (-1 : ℝ) 1,
    B x y * P w wStar x y * (wStar - w) * fH y wStar

/-- Nonlocal graphon diffusion intensity `L[f_H](x)` in the mean-field Fokker--Planck operator. -/
noncomputable def fpDiff (B : ℝ → ℝ → ℝ) (fH : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Icc (0 : ℝ) 1, ∫ wStar in Icc (-1 : ℝ) 1, B x y * fH y wStar

/-- Probability flux `J(w) = -α * drift(w) * f(w) + (σ^2 / 2) * ∂_w(diff(w) * D(w)^2 * f(w))`
of the mean-field opinion Fokker--Planck operator. -/
noncomputable def opinionFPFlux (αJH σJH : ℝ) (drift diff D fJ : ℝ → ℝ) (w : ℝ) : ℝ :=
  -αJH * (drift w * fJ w) + (σJH ^ 2 / 2) * deriv (fun u ↦ diff u * D u ^ 2 * fJ u) w

/-- Limiting mean-field Fokker--Planck collision operator `∂_w J(w)`. -/
noncomputable def opinionFPOp (αJH σJH : ℝ) (drift diff D fJ : ℝ → ℝ) (w : ℝ) : ℝ :=
  deriv (opinionFPFlux αJH σJH drift diff D fJ) w

theorem fpDrift_def (B : ℝ → ℝ → ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (fH : ℝ → ℝ → ℝ) (x w : ℝ) :
    fpDrift B P fH x w = ∫ y in Icc (0 : ℝ) 1, ∫ wStar in Icc (-1 : ℝ) 1,
      B x y * P w wStar x y * (wStar - w) * fH y wStar := rfl

theorem fpDiff_def (B : ℝ → ℝ → ℝ) (fH : ℝ → ℝ → ℝ) (x : ℝ) :
    fpDiff B fH x = ∫ y in Icc (0 : ℝ) 1, ∫ wStar in Icc (-1 : ℝ) 1, B x y * fH y wStar := rfl

@[simp]
theorem opinionFPFlux_def (αJH σJH : ℝ) (drift diff D fJ : ℝ → ℝ) (w : ℝ) :
    opinionFPFlux αJH σJH drift diff D fJ w =
      -αJH * (drift w * fJ w) + (σJH ^ 2 / 2) * deriv (fun u ↦ diff u * D u ^ 2 * fJ u) w := rfl

@[simp]
theorem opinionFPOp_def (αJH σJH : ℝ) (drift diff D fJ : ℝ → ℝ) (w : ℝ) :
    opinionFPOp αJH σJH drift diff D fJ w =
      deriv (opinionFPFlux αJH σJH drift diff D fJ) w := rfl

/-- Mass conservation: under zero-flux boundary conditions at `w = ± 1`, the integral of the
Fokker--Planck operator over `[-1, 1]` vanishes. -/
theorem integral_opinionFPOp_eq_zero (αJH σJH : ℝ) (drift diff D fJ : ℝ → ℝ)
    (hCont : ContinuousOn (opinionFPFlux αJH σJH drift diff D fJ) (Icc (-1 : ℝ) 1))
    (hDiff : DifferentiableOn ℝ (opinionFPFlux αJH σJH drift diff D fJ) (Ioo (-1 : ℝ) 1))
    (hInt : IntervalIntegrable (opinionFPOp αJH σJH drift diff D fJ) volume (-1 : ℝ) 1)
    (hFluxNeg : opinionFPFlux αJH σJH drift diff D fJ (-1) = 0)
    (hFluxPos : opinionFPFlux αJH σJH drift diff D fJ 1 = 0) :
    ∫ w in (-1 : ℝ)..1, opinionFPOp αJH σJH drift diff D fJ w = 0 := by
  have h_le : (-1 : ℝ) ≤ 1 := by norm_num
  have hInt' : IntervalIntegrable (deriv (opinionFPFlux αJH σJH drift diff D fJ)) volume (-1) 1 :=
    hInt
  simp_rw [opinionFPOp_def]
  have h_ftc := intervalIntegral.integral_deriv_eq_sub_uIoo
    (f := opinionFPFlux αJH σJH drift diff D fJ) (a := -1) (b := 1)
    (by simpa [uIcc_of_le h_le] using hCont)
    (fun w hw ↦ (hDiff w (by simpa [uIoo_of_le h_le] using hw)).differentiableAt
      (isOpen_Ioo.mem_nhds (by simpa [uIoo_of_le h_le] using hw)))
    hInt'
  rw [h_ftc, hFluxPos, hFluxNeg, sub_zero]

/-- Weak duality for the mean-field Fokker--Planck operator: for any `C^2` test function `φ`,
under zero-flux boundary conditions at `w = ± 1` and vanishing boundary diffusion `D (-1) = 0`,
`D 1 = 0`, integrating `φ(w) * opinionFPOp` over `[-1, 1]` transfers both derivatives onto `φ`. -/
theorem integral_mul_opinionFPOp_weak (αJH σJH : ℝ) (drift diff D fJ φ : ℝ → ℝ)
    (hφ : ContDiff ℝ 2 φ)
    (hFluxCont : ContinuousOn (opinionFPFlux αJH σJH drift diff D fJ) (Icc (-1 : ℝ) 1))
    (hFluxDiff : DifferentiableOn ℝ (opinionFPFlux αJH σJH drift diff D fJ) (Ioo (-1 : ℝ) 1))
    (hOpInt : IntervalIntegrable (opinionFPOp αJH σJH drift diff D fJ) volume (-1 : ℝ) 1)
    (hDiffCont : ContinuousOn (fun u ↦ diff u * D u ^ 2 * fJ u) (Icc (-1 : ℝ) 1))
    (hDiffDiff : DifferentiableOn ℝ (fun u ↦ diff u * D u ^ 2 * fJ u) (Ioo (-1 : ℝ) 1))
    (hDiffDerivInt :
      IntervalIntegrable (deriv (fun u ↦ diff u * D u ^ 2 * fJ u)) volume (-1 : ℝ) 1)
    (hDriftInt : IntervalIntegrable (fun w ↦ drift w * fJ w) volume (-1 : ℝ) 1)
    (hFluxNeg : opinionFPFlux αJH σJH drift diff D fJ (-1) = 0)
    (hFluxPos : opinionFPFlux αJH σJH drift diff D fJ 1 = 0)
    (hDNeg : D (-1) = 0) (hDPos : D 1 = 0) :
    ∫ w in (-1 : ℝ)..1, φ w * opinionFPOp αJH σJH drift diff D fJ w =
      ∫ w in (-1 : ℝ)..1,
        (αJH * drift w * deriv φ w +
          (σJH ^ 2 / 2) * diff w * D w ^ 2 * deriv (deriv φ) w) * fJ w := by
  have h_le : (-1 : ℝ) ≤ 1 := by norm_num
  have hφ2 : ContDiff ℝ ((1 : ℕ∞) + 1) φ := hφ
  obtain ⟨hφ_diff, _, hφ1⟩ := contDiff_succ_iff_deriv.mp hφ2
  have hφ1' : ContDiff ℝ ((0 : ℕ∞) + 1) (deriv φ) := hφ1
  obtain ⟨hdφ_diff, _, hd2φ_c0⟩ := contDiff_succ_iff_deriv.mp hφ1'
  have hdφ_cont : Continuous (deriv φ) := hφ1.continuous
  have hd2φ_cont : Continuous (deriv (deriv φ)) := hd2φ_c0.continuous
  have h_ibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := φ) (u' := deriv φ)
    (v := opinionFPFlux αJH σJH drift diff D fJ)
    (v' := opinionFPOp αJH σJH drift diff D fJ)
    (a := -1) (b := 1)
    hφ.continuous.continuousOn
    (by simpa [uIcc_of_le h_le] using hFluxCont)
    (fun w _ ↦ (hφ_diff w).hasDerivAt)
    (fun w hw ↦ ((hFluxDiff w (by simpa [uIoo_of_le h_le] using hw)).differentiableAt
      (isOpen_Ioo.mem_nhds (by simpa [uIoo_of_le h_le] using hw))).hasDerivAt)
    (hdφ_cont.intervalIntegrable (-1) 1)
    hOpInt
  simp only [hFluxPos, hFluxNeg, mul_zero, sub_self, zero_sub] at h_ibp1
  rw [h_ibp1]
  set g : ℝ → ℝ := fun u ↦ diff u * D u ^ 2 * fJ u
  have h_flux_split : (fun w ↦ deriv φ w * opinionFPFlux αJH σJH drift diff D fJ w) =
      fun w ↦ (-αJH * deriv φ w) * (drift w * fJ w) +
        (σJH ^ 2 / 2) * (deriv φ w * deriv g w) := by
    ext w
    simp only [opinionFPFlux_def, g]
    ring
  have hIntA : IntervalIntegrable (fun w ↦ (-αJH * deriv φ w) * (drift w * fJ w))
      volume (-1 : ℝ) 1 :=
    hDriftInt.continuousOn_mul ((continuous_const.mul hdφ_cont).continuousOn)
  have hIntB0 : IntervalIntegrable (fun w ↦ deriv φ w * deriv g w) volume (-1 : ℝ) 1 :=
    hDiffDerivInt.continuousOn_mul hdφ_cont.continuousOn
  rw [h_flux_split, intervalIntegral.integral_add hIntA (hIntB0.const_mul (σJH ^ 2 / 2)),
    intervalIntegral.integral_const_mul]
  have h_ibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := deriv φ) (u' := deriv (deriv φ))
    (v := g) (v' := deriv g)
    (a := -1) (b := 1)
    hdφ_cont.continuousOn
    (by simpa [uIcc_of_le h_le] using hDiffCont)
    (fun w _ ↦ (hdφ_diff w).hasDerivAt)
    (fun w hw ↦ ((hDiffDiff w (by simpa [uIoo_of_le h_le] using hw)).differentiableAt
      (isOpen_Ioo.mem_nhds (by simpa [uIoo_of_le h_le] using hw))).hasDerivAt)
    (hd2φ_cont.intervalIntegrable (-1) 1)
    hDiffDerivInt
  have hgPos : g 1 = 0 := by simp [g, hDPos]
  have hgNeg : g (-1) = 0 := by simp [g, hDNeg]
  simp only [hgPos, hgNeg, mul_zero, sub_self, zero_sub] at h_ibp2
  rw [h_ibp2]
  have hInt1 : IntervalIntegrable (fun w ↦ (αJH * deriv φ w) * (drift w * fJ w))
      volume (-1 : ℝ) 1 :=
    hDriftInt.continuousOn_mul ((continuous_const.mul hdφ_cont).continuousOn)
  have hInt2 : IntervalIntegrable (fun w ↦ ((σJH ^ 2 / 2) * deriv (deriv φ) w) * g w)
      volume (-1 : ℝ) 1 :=
    (((continuous_const.mul hd2φ_cont).continuousOn).mul hDiffCont).intervalIntegrable_of_Icc h_le
  have h_rhs : ∫ w in (-1 : ℝ)..1,
      (αJH * drift w * deriv φ w +
        (σJH ^ 2 / 2) * diff w * D w ^ 2 * deriv (deriv φ) w) * fJ w =
      (∫ w in (-1 : ℝ)..1, (αJH * deriv φ w) * (drift w * fJ w)) +
        (σJH ^ 2 / 2) * ∫ w in (-1 : ℝ)..1, deriv (deriv φ) w * g w := by
    have h_fn : (fun w ↦ (αJH * drift w * deriv φ w +
          (σJH ^ 2 / 2) * diff w * D w ^ 2 * deriv (deriv φ) w) * fJ w) =
        fun w ↦ (αJH * deriv φ w) * (drift w * fJ w) +
          ((σJH ^ 2 / 2) * deriv (deriv φ) w) * g w := by
      ext w
      simp only [g]
      ring
    rw [h_fn, intervalIntegral.integral_add hInt1 hInt2]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun w _ ↦ by ring
  have h_neg1 : ∫ w in (-1 : ℝ)..1, (-αJH * deriv φ w) * (drift w * fJ w) =
      -∫ w in (-1 : ℝ)..1, (αJH * deriv φ w) * (drift w * fJ w) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun w _ ↦ by ring
  rw [h_rhs, h_neg1]
  ring

/-- First-moment identity: under zero-flux boundary conditions at `w = ± 1` and vanishing
boundary diffusion `D (-1) = 0`, `D 1 = 0`, integrating `w * opinionFPOp` against `w` over
`[-1, 1]` yields `αJH * ∫ w in (-1)..1, drift w * fJ w`. -/
theorem integral_mul_opinionFPOp_eq (αJH σJH : ℝ) (drift diff D fJ : ℝ → ℝ)
    (hFluxCont : ContinuousOn (opinionFPFlux αJH σJH drift diff D fJ) (Icc (-1 : ℝ) 1))
    (hFluxDiff : DifferentiableOn ℝ (opinionFPFlux αJH σJH drift diff D fJ) (Ioo (-1 : ℝ) 1))
    (hOpInt : IntervalIntegrable (opinionFPOp αJH σJH drift diff D fJ) volume (-1 : ℝ) 1)
    (hDiffCont : ContinuousOn (fun u ↦ diff u * D u ^ 2 * fJ u) (Icc (-1 : ℝ) 1))
    (hDiffDiff : DifferentiableOn ℝ (fun u ↦ diff u * D u ^ 2 * fJ u) (Ioo (-1 : ℝ) 1))
    (hDiffDerivInt :
      IntervalIntegrable (deriv (fun u ↦ diff u * D u ^ 2 * fJ u)) volume (-1 : ℝ) 1)
    (hDriftInt : IntervalIntegrable (fun w ↦ drift w * fJ w) volume (-1 : ℝ) 1)
    (hFluxNeg : opinionFPFlux αJH σJH drift diff D fJ (-1) = 0)
    (hFluxPos : opinionFPFlux αJH σJH drift diff D fJ 1 = 0)
    (hDNeg : D (-1) = 0) (hDPos : D 1 = 0) :
    ∫ w in (-1 : ℝ)..1, w * opinionFPOp αJH σJH drift diff D fJ w =
      αJH * ∫ w in (-1 : ℝ)..1, drift w * fJ w := by
  have h := integral_mul_opinionFPOp_weak αJH σJH drift diff D fJ (fun w ↦ w) contDiff_id
    hFluxCont hFluxDiff hOpInt hDiffCont hDiffDiff hDiffDerivInt hDriftInt
    hFluxNeg hFluxPos hDNeg hDPos
  have h_d1 : deriv (fun w : ℝ ↦ w) = fun _ ↦ (1 : ℝ) := by ext w; exact deriv_id w
  simp only [h_d1, deriv_const, mul_one, mul_zero, add_zero] at h
  rw [h, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun w _ ↦ by ring

/-! ### Section 7: Non-Vacuity Witness -/

/-- Non-vacuity witness instantiating the binary interaction rules, kernel bounds, repaired
interval preservation, conservation laws, and zero-flux Fokker--Planck moment identities on
`D x w = 1 - w ^ 2` and `D_sqrt x w = √(1 - w ^ 2)` with concrete parameters. -/
theorem opinionDynamics_witness :
    let D : ℝ → ℝ → ℝ := fun _ w ↦ 1 - w ^ 2
    let D_sqrt : ℝ → ℝ → ℝ := fun _ w ↦ √(1 - w ^ 2)
    let α : ℝ := 1 / 4
    let P : ℝ → ℝ → ℝ → ℝ → ℝ := coupledOpinionNetworkKernel (fun _ _ ↦ 1) (fun _ _ ↦ 1 / 2)
    let drift : ℝ → ℝ := fun w ↦ -w
    let diff : ℝ → ℝ := fun _ ↦ 1
    let fJ : ℝ → ℝ := fun w ↦ (1 - w ^ 2) ^ 2
    (D 0 (-1) = 0 ∧ D 0 1 = 0 ∧ D_sqrt 0 (-1) = 0 ∧ D_sqrt 0 1 = 0) ∧
    (opinionPost1 α P D 0 (1 / 2) (1 / 3) (2 / 3) (1 / 4) ∈ Icc (-1 : ℝ) 1 ∧
      opinionPost2 α P D 0 (1 / 2) (1 / 3) (2 / 3) (-1 / 4) ∈ Icc (-1 : ℝ) 1) ∧
    (opinionPost1 α P D_sqrt 0 (1 / 2) (1 / 3) (2 / 3) (1 / 4) ∈ Icc (-1 : ℝ) 1 ∧
      opinionPost2 α P D_sqrt 0 (1 / 2) (1 / 3) (2 / 3) (-1 / 4) ∈ Icc (-1 : ℝ) 1) ∧
    (opinionPost1 α P D 0 (1 / 2) (1 / 3) (2 / 3) 0 +
      opinionPost2 α P D 0 (1 / 2) (1 / 3) (2 / 3) 0 = 0 + (1 / 2 : ℝ)) ∧
    (opinionPost1 α P D 0 (1 / 2) (1 / 3) (2 / 3) 0 ^ 2 +
      opinionPost2 α P D 0 (1 / 2) (1 / 3) (2 / 3) 0 ^ 2 ≤ 0 ^ 2 + (1 / 2 : ℝ) ^ 2) ∧
    (∫ w in (-1 : ℝ)..1, opinionFPOp (1 / 4) (1 / 10) drift diff (D 0) fJ w = 0) ∧
    (∫ w in (-1 : ℝ)..1, w * opinionFPOp (1 / 4) (1 / 10) drift diff (D 0) fJ w =
      (1 / 4 : ℝ) * ∫ w in (-1 : ℝ)..1, drift w * fJ w) := by
  intro D D_sqrt α P drift diff fJ
  have hBnd : D 0 (-1) = 0 ∧ D 0 1 = 0 ∧ D_sqrt 0 (-1) = 0 ∧ D_sqrt 0 1 = 0 := by simp [D, D_sqrt]
  have hP_range : ∀ u ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1,
      ∀ x' ∈ Icc (0 : ℝ) 1, ∀ y' ∈ Icc (0 : ℝ) 1, 0 ≤ P u v x' y' ∧ P u v x' y' ≤ 1 :=
    fun u _ v _ x' _ y' _ ↦
      coupledOpinionNetworkKernel_mem_Icc (fun _ _ ↦ 1) (fun _ _ ↦ 1 / 2) u v x' y' (by norm_num)
  have hSup_le : lambdaSup α P ≤ 1 / 8 := by
    refine csSup_le ⟨α * P 0 0 0 0, ⟨0, by norm_num, 0, by norm_num, 0, by norm_num, 0,
      by norm_num, rfl⟩⟩ ?_
    rintro r ⟨u, _, v, _, x', _, y', _, rfl⟩
    simp only [P, coupledOpinionNetworkKernel_def, α]; split_ifs <;> norm_num
  have hInf_ge : 1 / 2 ≤ diffusionMarginInf D := by
    refine le_csInf ⟨(1 - |0|) / |D 0 0|, ⟨0, by norm_num, 0, by norm_num, by norm_num [D], rfl⟩⟩ ?_
    rintro r ⟨x', _, u, hu, hDu, rfl⟩
    have hu_abs : |u| ≤ 1 := abs_le.mpr hu
    have hDu_pos : 0 < 1 - u ^ 2 :=
      lt_of_le_of_ne (sub_nonneg.mpr (by nlinarith [hu.1, hu.2])) hDu.symm
    have h_eq : (1 - |u|) / |1 - u ^ 2| = 1 / (1 + |u|) := by
      rw [abs_of_pos hDu_pos]
      have h_fac : 1 - u ^ 2 = (1 - |u|) * (1 + |u|) := by rw [← sq_abs u]; ring
      have h1_sub_pos : 0 < 1 - |u| := by
        by_contra hle; push Not at hle
        have : 1 - |u| = 0 := le_antisymm hle (sub_nonneg.mpr hu_abs)
        rw [this, zero_mul] at h_fac; exact hDu_pos.ne' h_fac
      rw [h_fac, div_mul_eq_div_div, div_self h1_sub_pos.ne']
    simp only [D, h_eq]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hMargin : 1 / 4 ≤ (1 - lambdaSup α P) * diffusionMarginInf D := by
    have h1 : 7 / 8 ≤ 1 - lambdaSup α P := by linarith
    nlinarith
  have hMemD := opinionPost_mem_Icc α P D 0 (1 / 2) (1 / 3) (2 / 3) (1 / 4) (-1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP_range
    (fun _ ↦ by norm_num; exact hMargin) (fun _ ↦ by norm_num; exact hMargin)
  have hMemSqrt : opinionPost1 α P D_sqrt 0 (1 / 2) (1 / 3) (2 / 3) (1 / 4) ∈ Icc (-1 : ℝ) 1 ∧
      opinionPost2 α P D_sqrt 0 (1 / 2) (1 / 3) (2 / 3) (-1 / 4) ∈ Icc (-1 : ℝ) 1 := by
    have hsqrt_le : √3 / 2 ≤ 1 := by
      have h3 : √3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith
    refine ⟨?_, ?_⟩
    · refine opinionPost_mem_Icc_pointwise α P D_sqrt 0 (1 / 2) (1 / 3) (2 / 3) (1 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (hP_range 0 (by norm_num) (1 / 2) (by norm_num) (1 / 3) (by norm_num) (2 / 3)
          (by norm_num)).1
        (hP_range 0 (by norm_num) (1 / 2) (by norm_num) (1 / 3) (by norm_num) (2 / 3)
          (by norm_num)).2 ?_
      simp [D_sqrt, α, P, coupledOpinionNetworkKernel_def]; norm_num
    · refine opinionPost2_mem_Icc_pointwise α P D_sqrt 0 (1 / 2) (1 / 3) (2 / 3) (-1 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (hP_range (1 / 2) (by norm_num) 0 (by norm_num) (2 / 3) (by norm_num) (1 / 3)
          (by norm_num)).1
        (hP_range (1 / 2) (by norm_num) 0 (by norm_num) (2 / 3) (by norm_num) (1 / 3)
          (by norm_num)).2 ?_
      simp only [D_sqrt, α, P, coupledOpinionNetworkKernel_def]; norm_num
      have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [abs_of_nonneg (by positivity), h4]; linarith
  have hP_sym : P 0 (1 / 2) (1 / 3) (2 / 3) = P (1 / 2) 0 (2 / 3) (1 / 3) := by
    simp [P, coupledOpinionNetworkKernel_def]
  have hSum := opinionPost_sum_eq α P D 0 (1 / 2) (1 / 3) (2 / 3) hP_sym
  have hDiss := (opinionPost_energy_dissipation α P D 0 (1 / 2) (1 / 3) (2 / 3) hP_sym
    (by norm_num) (by norm_num)
    (hP_range 0 (by norm_num) (1 / 2) (by norm_num) (1 / 3) (by norm_num) (2 / 3) (by norm_num)).1
    (hP_range 0 (by norm_num) (1 / 2) (by norm_num) (1 / 3) (by norm_num) (2 / 3)
      (by norm_num)).2).2
  have hg_eq : (fun t : ℝ ↦ diff t * D 0 t ^ 2 * fJ t) = fun t ↦ (1 - t ^ 2) ^ 4 := by
    ext t; simp only [diff, D, fJ]; ring
  have hg_deriv : ∀ u : ℝ,
      HasDerivAt (fun t ↦ diff t * D 0 t ^ 2 * fJ t) (-8 * u * (1 - u ^ 2) ^ 3) u := by
    intro u; rw [hg_eq]
    have h_inner : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * u) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id u).fun_pow 2)
    exact (h_inner.fun_pow 4).congr_deriv (by ring)
  have hFlux_eq : opinionFPFlux (1 / 4) (1 / 10) drift diff (D 0) fJ =
      fun u : ℝ ↦ (1 / 4 : ℝ) * u * (1 - u ^ 2) ^ 2 +
        ((1 / 10 : ℝ) ^ 2 / 2) * (-8 * u * (1 - u ^ 2) ^ 3) := by
    ext u; simp only [opinionFPFlux_def, (hg_deriv u).deriv, drift, D, fJ]; ring
  have hFluxCont : ContinuousOn
      (opinionFPFlux (1 / 4) (1 / 10) drift diff (D 0) fJ) (Icc (-1 : ℝ) 1) := by
    rw [hFlux_eq]; fun_prop
  have hFluxDiff : DifferentiableOn ℝ
      (opinionFPFlux (1 / 4) (1 / 10) drift diff (D 0) fJ) (Ioo (-1 : ℝ) 1) := by
    rw [hFlux_eq]; fun_prop
  have hOpInt : IntervalIntegrable
      (opinionFPOp (1 / 4) (1 / 10) drift diff (D 0) fJ) volume (-1 : ℝ) 1 := by
    have hOp_cont : Continuous (opinionFPOp (1 / 4) (1 / 10) drift diff (D 0) fJ) := by
      have hOp_eq : (opinionFPOp (1 / 4) (1 / 10) drift diff (D 0) fJ) =
          deriv (fun u : ℝ ↦ (1 / 4 : ℝ) * u * (1 - u ^ 2) ^ 2 +
            ((1 / 10 : ℝ) ^ 2 / 2) * (-8 * u * (1 - u ^ 2) ^ 3)) := by
        ext u; simp only [opinionFPOp_def, hFlux_eq]
      rw [hOp_eq]
      have h_poly : Continuous (fun u : ℝ ↦
          (1 / 4 : ℝ) * ((1 - u ^ 2) ^ 2 + u * (2 * (1 - u ^ 2) * (-2 * u))) +
          ((1 / 10 : ℝ) ^ 2 / 2) * (-8 * (1 - u ^ 2) ^ 3 +
            (-8 * u) * (3 * (1 - u ^ 2) ^ 2 * (-2 * u)))) := by fun_prop
      refine h_poly.congr fun u ↦ (HasDerivAt.deriv ?_).symm
      have h_sub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * u) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id u).fun_pow 2)
      have h_t1 : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * t * (1 - t ^ 2) ^ 2)
          ((1 / 4 : ℝ) * ((1 - u ^ 2) ^ 2 + u * (2 * (1 - u ^ 2) * (-2 * u)))) u :=
        (((hasDerivAt_id u).const_mul (1 / 4 : ℝ)).fun_mul (h_sub.fun_pow 2)).congr_deriv
          (by simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
      have h_t2 : HasDerivAt (fun t : ℝ ↦ ((1 / 10 : ℝ) ^ 2 / 2) * (-8 * t * (1 - t ^ 2) ^ 3))
          (((1 / 10 : ℝ) ^ 2 / 2) * (-8 * (1 - u ^ 2) ^ 3 +
            (-8 * u) * (3 * (1 - u ^ 2) ^ 2 * (-2 * u)))) u :=
        ((((hasDerivAt_id u).const_mul (-8 : ℝ)).fun_mul (h_sub.fun_pow 3)).const_mul
          ((1 / 10 : ℝ) ^ 2 / 2)).congr_deriv
          (by simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub]; ring)
      exact h_t1.fun_add h_t2
    exact hOp_cont.intervalIntegrable (-1) 1
  have hFluxNeg : opinionFPFlux (1 / 4) (1 / 10) drift diff (D 0) fJ (-1) = 0 := by
    rw [hFlux_eq]; norm_num
  have hFluxPos : opinionFPFlux (1 / 4) (1 / 10) drift diff (D 0) fJ 1 = 0 := by
    rw [hFlux_eq]; norm_num
  have hMass := integral_opinionFPOp_eq_zero (1 / 4) (1 / 10) drift diff (D 0) fJ
    hFluxCont hFluxDiff hOpInt hFluxNeg hFluxPos
  have hDiffCont : ContinuousOn (fun u ↦ diff u * D 0 u ^ 2 * fJ u) (Icc (-1 : ℝ) 1) := by
    rw [hg_eq]; fun_prop
  have hDiffDiff : DifferentiableOn ℝ (fun u ↦ diff u * D 0 u ^ 2 * fJ u) (Ioo (-1 : ℝ) 1) := by
    rw [hg_eq]; fun_prop
  have hDiffDerivInt :
      IntervalIntegrable (deriv (fun u ↦ diff u * D 0 u ^ 2 * fJ u)) volume (-1 : ℝ) 1 := by
    have h_eq : deriv (fun u ↦ diff u * D 0 u ^ 2 * fJ u) =
        fun u ↦ -8 * u * (1 - u ^ 2) ^ 3 := funext fun u ↦ (hg_deriv u).deriv
    rw [h_eq]
    exact (by fun_prop : Continuous fun u : ℝ ↦ -8 * u * (1 - u ^ 2) ^ 3).intervalIntegrable (-1) 1
  have hDriftInt : IntervalIntegrable (fun w ↦ drift w * fJ w) volume (-1 : ℝ) 1 :=
    (by fun_prop : Continuous fun w : ℝ ↦ drift w * fJ w).intervalIntegrable (-1) 1
  have hMom1 := integral_mul_opinionFPOp_eq (1 / 4) (1 / 10) drift diff (D 0) fJ
    hFluxCont hFluxDiff hOpInt hDiffCont hDiffDiff hDiffDerivInt hDriftInt
    hFluxNeg hFluxPos hBnd.1 hBnd.2.1
  exact ⟨hBnd, hMemD, hMemSqrt, hSum, hDiss, hMass, hMom1⟩

end Papers.arxiv_2605_14139
