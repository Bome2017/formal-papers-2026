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

public import Papers.arxiv_2605_14139.ContactDynamics
public import Papers.arxiv_2605_14139.OpinionDynamics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupled Kinetic SEIR Incidence, Phase-Space Observables, and Graphon Bridges

This module formalizes the epidemic transmission kernel, local incidence rate, macroscopic
observables on `D = (0, ∞) × ([0, 1] × [-1, 1])`, contact-equilibrium incidence factorizations,
coupled kinetic SEIR and operator-splitting vector fields, and `GraphonI` drift--diffusion bridges
from Abu Safyan Ali, Elisa Calzola, Giacomo Dimarco, Lorenzo Pareschi, and Thomas Rey,
*"How opinions shape epidemics: a graphon-based kinetic approach"* (`arXiv:2605.14139v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_14139.transmissionKernel`, `Papers.arxiv_2605_14139.localIncidence` —
  opinion- and contact-modulated transmission kernel and local incidence operator.
* `Papers.arxiv_2605_14139.D`, `Papers.arxiv_2605_14139.μD`,
  `Papers.arxiv_2605_14139.macroMass`, `Papers.arxiv_2605_14139.macroOpinionMoment`,
  `Papers.arxiv_2605_14139.macroMeanOpinion`,
  `Papers.arxiv_2605_14139.macroSecondOpinionMoment`,
  `Papers.arxiv_2605_14139.macroContactMoment`, `Papers.arxiv_2605_14139.macroMeanContact`,
  `Papers.arxiv_2605_14139.macroMixedMoment` — macroscopic compartment masses and moments on
  `D = (0, ∞) × ([0, 1] × [-1, 1])`, with contact-equilibrium factorizations and
  `totalIncidence_eq`, `opinionWeightedIncidence_eq`.
* `Papers.arxiv_2605_14139.epidemicStepField`, `Papers.arxiv_2605_14139.opinionStepField`,
  `Papers.arxiv_2605_14139.kineticSEIRField` — operator-splitting and coupled kinetic SEIR
  vector fields, with pointwise total-density conservation `sum_epidemicStepField_eq_zero`.
* `Papers.arxiv_2605_14139.graphonKernelReal`, `Papers.arxiv_2605_14139.graphonFPDrift`,
  `Papers.arxiv_2605_14139.graphonFPDiff`, `Papers.arxiv_2605_14139.graphonMeanConnectivity` —
  real-kernel extension of `GraphonI`, nonlocal graphon Fokker--Planck drift and diffusion bridges,
  and mean network connectivity.

## Source correspondence

* Section 2.3 (`\eqref{eq:SEIR}`--`\eqref{eq:kappa}`, lines 507--545), Section 2.4
  (`\eqref{eq:FP_operator}`, `\eqref{eq:SEIR_updated}`, lines 764--840), and Section 4
  (`\eqref{eq:opinion_step}`--`\eqref{eq:epidemic_step}`, lines 1190--1222):
  `transmissionKernel`, `localIncidence`, `epidemicStepField`, `sum_epidemicStepField_eq_zero`,
  `opinionStepField`, `kineticSEIRField`, `graphonKernelReal`, `graphonFPDrift`, `graphonFPDiff`.
* Remark 1 (lines 843--868) and Appendix (lines 1529--1704): `D`, `μD`, `macroMass`,
  `macroOpinionMoment`, `macroMeanOpinion`, `macroSecondOpinionMoment`, `macroContactMoment`,
  `macroMeanContact`, `macroMixedMoment`, `*_factorized`, `totalIncidence_eq`,
  `totalIncidence_transmissionKernel_eq`, `opinionWeightedIncidence_eq`,
  `opinionWeightedIncidence_transmissionKernel_eq`, and `graphonMeanConnectivity`.

## Formalization Notes

In `arXiv:2605.14139v1`, Section 4 (`\eqref{eq:epidemic_step}`, lines 1207--1222) writes the
operator-splitting susceptible step as
`\partial_t f_S^{\ast\ast} = \mathcal{K}(f_S^{\ast\ast}, f_I^{\ast\ast})(x, w, t)` without a
leading minus sign (and with reversed compartmental arguments relative to `\eqref{eq:SEIR}` and
`\eqref{eq:SEIR_updated}`), which yields
`\sum_{\mathcal J \in \mathcal C} \partial_t f_{\mathcal J}^{\ast\ast} = 2 \mathcal{K} \neq 0`
whenever `\mathcal{K} \neq 0`. `epidemicStepField` restores
`-localIncidence κ (f .I) (f .S) z x w` on compartment `.S` in agreement with `\eqref{eq:SEIR}`
and `\eqref{eq:SEIR_updated}`, ensuring pointwise total-density conservation
`sum_epidemicStepField_eq_zero`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped unitInterval Topology

namespace Papers.arxiv_2605_14139

/-! ### Section 1: Transmission Kernel and Local Incidence Rate -/

/-- Opinion- and contact-modulated epidemic transmission kernel
`\kappa(w, w_*; z, z_*) = (\beta / 4^\eta) (1 - w)^\eta (1 - w_*)^\eta z^\alpha z_*^{\alpha_*}`. -/
noncomputable def transmissionKernel (β η α αStar w wStar z zStar : ℝ) : ℝ :=
  (β / (4 : ℝ) ^ η) * (1 - w) ^ η * (1 - wStar) ^ η * z ^ α * zStar ^ αStar

/-- Unfolding lemma for `transmissionKernel`. -/
theorem transmissionKernel_def (β η α αStar w wStar z zStar : ℝ) :
    transmissionKernel β η α αStar w wStar z zStar =
      (β / (4 : ℝ) ^ η) * (1 - w) ^ η * (1 - wStar) ^ η * z ^ α * zStar ^ αStar :=
  rfl

/-- Nonnegativity of `transmissionKernel` for `0 ≤ β`, `w ≤ 1`, `w_* ≤ 1`, `0 ≤ z`, `0 ≤ z_*`. -/
theorem transmissionKernel_nonneg (β η α αStar w wStar z zStar : ℝ)
    (hβ : 0 ≤ β) (hw : w ≤ 1) (hwStar : wStar ≤ 1) (hz : 0 ≤ z) (hzStar : 0 ≤ zStar) :
    0 ≤ transmissionKernel β η α αStar w wStar z zStar := by
  rw [transmissionKernel_def]
  have h1 : 0 ≤ β / (4 : ℝ) ^ η := div_nonneg hβ (Real.rpow_nonneg (by norm_num) η)
  have h2 : 0 ≤ (1 - w) ^ η := Real.rpow_nonneg (sub_nonneg.mpr hw) η
  have h3 : 0 ≤ (1 - wStar) ^ η := Real.rpow_nonneg (sub_nonneg.mpr hwStar) η
  have h4 : 0 ≤ z ^ α := Real.rpow_nonneg hz α
  have h5 : 0 ≤ zStar ^ αStar := Real.rpow_nonneg hzStar αStar
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4) h5

/-- Full protective adherence by the susceptible individual (`w = 1`, `0 < η`) reduces
`transmissionKernel` to zero. -/
theorem transmissionKernel_one_left (β η α αStar wStar z zStar : ℝ) (hη : 0 < η) :
    transmissionKernel β η α αStar 1 wStar z zStar = 0 := by
  rw [transmissionKernel_def, sub_self, Real.zero_rpow hη.ne', mul_zero, zero_mul, zero_mul,
    zero_mul]

/-- Full protective adherence by the infected individual (`w_* = 1`, `0 < η`) reduces
`transmissionKernel` to zero. -/
theorem transmissionKernel_one_right (β η α αStar w z zStar : ℝ) (hη : 0 < η) :
    transmissionKernel β η α αStar w 1 z zStar = 0 := by
  rw [transmissionKernel_def, sub_self, Real.zero_rpow hη.ne', mul_zero, zero_mul, zero_mul]

/-- Maximum transmission occurs at full non-compliance `w = w_* = -1`, where
`transmissionKernel β η α αStar (-1) (-1) z zStar = β * z ^ α * zStar ^ αStar`. -/
theorem transmissionKernel_neg_one (β η α αStar z zStar : ℝ) :
    transmissionKernel β η α αStar (-1) (-1) z zStar = β * z ^ α * zStar ^ αStar := by
  rw [transmissionKernel_def]
  have hsub : (1 - (-1 : ℝ)) = 2 := by norm_num
  have hfour : (4 : ℝ) ^ η = (2 : ℝ) ^ η * (2 : ℝ) ^ η := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  have h2ne : (2 : ℝ) ^ η ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) η).ne'
  rw [hsub, hfour]
  field_simp [h2ne]

/-- Upper bound `transmissionKernel β η α αStar w wStar z zStar ≤ β * z ^ α * zStar ^ αStar` for
admissible opinions `w, w_* ∈ [-1, 1]` and nonnegative `β, η, z, z_*`. -/
theorem transmissionKernel_le_max (β η α αStar w wStar z zStar : ℝ)
    (hβ : 0 ≤ β) (hη : 0 ≤ η) (hw : w ∈ Icc (-1 : ℝ) 1) (hwStar : wStar ∈ Icc (-1 : ℝ) 1)
    (hz : 0 ≤ z) (hzStar : 0 ≤ zStar) :
    transmissionKernel β η α αStar w wStar z zStar ≤ β * z ^ α * zStar ^ αStar := by
  rw [← transmissionKernel_neg_one β η α αStar z zStar, transmissionKernel_def,
    transmissionKernel_def]
  have h1 : 0 ≤ β / (4 : ℝ) ^ η := div_nonneg hβ (Real.rpow_nonneg (by norm_num) η)
  have hw1 : (1 - w) ^ η ≤ (1 - (-1 : ℝ)) ^ η :=
    Real.rpow_le_rpow (sub_nonneg.mpr hw.2) (by linarith [hw.1]) hη
  have hw2 : (1 - wStar) ^ η ≤ (1 - (-1 : ℝ)) ^ η :=
    Real.rpow_le_rpow (sub_nonneg.mpr hwStar.2) (by linarith [hwStar.1]) hη
  have h2 : 0 ≤ (1 - w) ^ η := Real.rpow_nonneg (sub_nonneg.mpr hw.2) η
  have h3 : 0 ≤ (1 - wStar) ^ η := Real.rpow_nonneg (sub_nonneg.mpr hwStar.2) η
  have h4 : 0 ≤ z ^ α := Real.rpow_nonneg hz α
  have h5 : 0 ≤ zStar ^ αStar := Real.rpow_nonneg hzStar αStar
  have h12 : (β / (4 : ℝ) ^ η) * (1 - w) ^ η ≤ (β / (4 : ℝ) ^ η) * (1 - (-1 : ℝ)) ^ η :=
    mul_le_mul_of_nonneg_left hw1 h1
  have h123 : (β / (4 : ℝ) ^ η) * (1 - w) ^ η * (1 - wStar) ^ η ≤
      (β / (4 : ℝ) ^ η) * (1 - (-1 : ℝ)) ^ η * (1 - (-1 : ℝ)) ^ η :=
    mul_le_mul h12 hw2 h3 (mul_nonneg h1 (Real.rpow_nonneg (by norm_num) η))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h123 h4) h5

/-- Specialization of `transmissionKernel` to the linear exponents `η = 1`, `α = 1`, `α_* = 1`. -/
theorem transmissionKernel_linear (β w wStar z zStar : ℝ) :
    transmissionKernel β 1 1 1 w wStar z zStar =
      (β / 4) * (1 - w) * (1 - wStar) * z * zStar := by
  simp [transmissionKernel_def]

/-- Local disease incidence rate `\mathcal K(f_I, f_S)(z, x, w)`. -/
noncomputable def localIncidence (κ : ℝ → ℝ → ℝ → ℝ → ℝ) (fI fS : ℝ → ℝ → ℝ → ℝ)
    (z x w : ℝ) : ℝ :=
  fS z x w * ∫ zStar in Ioi (0 : ℝ), ∫ xStar in Icc (0 : ℝ) 1, ∫ wStar in Icc (-1 : ℝ) 1,
    κ w wStar z zStar * fI zStar xStar wStar

/-- Unfolding lemma for `localIncidence`. -/
theorem localIncidence_def (κ : ℝ → ℝ → ℝ → ℝ → ℝ) (fI fS : ℝ → ℝ → ℝ → ℝ) (z x w : ℝ) :
    localIncidence κ fI fS z x w =
      fS z x w * ∫ zStar in Ioi (0 : ℝ), ∫ xStar in Icc (0 : ℝ) 1, ∫ wStar in Icc (-1 : ℝ) 1,
        κ w wStar z zStar * fI zStar xStar wStar :=
  rfl

/-- Nonnegativity of `localIncidence` when `f_S ≥ 0`, `\kappa ≥ 0`, and `f_I ≥ 0` on the
integration domain. -/
theorem localIncidence_nonneg (κ : ℝ → ℝ → ℝ → ℝ → ℝ) (fI fS : ℝ → ℝ → ℝ → ℝ)
    (z x w : ℝ) (hfS : 0 ≤ fS z x w)
    (hκ : ∀ zStar ∈ Ioi (0 : ℝ), ∀ xStar ∈ Icc (0 : ℝ) 1, ∀ wStar ∈ Icc (-1 : ℝ) 1,
      0 ≤ κ w wStar z zStar)
    (hfI : ∀ zStar ∈ Ioi (0 : ℝ), ∀ xStar ∈ Icc (0 : ℝ) 1, ∀ wStar ∈ Icc (-1 : ℝ) 1,
      0 ≤ fI zStar xStar wStar) :
    0 ≤ localIncidence κ fI fS z x w := by
  rw [localIncidence_def]
  refine mul_nonneg hfS (setIntegral_nonneg measurableSet_Ioi fun zStar hzStar ↦ ?_)
  refine setIntegral_nonneg measurableSet_Icc fun xStar hxStar ↦ ?_
  refine setIntegral_nonneg measurableSet_Icc fun wStar hwStar ↦ ?_
  exact mul_nonneg (hκ zStar hzStar xStar hxStar wStar hwStar)
    (hfI zStar hzStar xStar hxStar wStar hwStar)

/-! ### Section 2: Macroscopic Observables and Exact Incidence Factorization -/

/-- Phase-space domain `D = (0, ∞) × ([0, 1] × [-1, 1])` for `(z, x, w)`. -/
def D : Set (ℝ × ℝ × ℝ) :=
  Ioi (0 : ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)

/-- Unfolding lemma for `D`. -/
theorem D_def : D = Ioi (0 : ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
  rfl

/-- Product Lebesgue measure restricted to `D = (0, ∞) × ([0, 1] × [-1, 1])`. -/
noncomputable def μD : Measure (ℝ × ℝ × ℝ) :=
  (volume.restrict (Ioi (0 : ℝ))).prod
    ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (-1 : ℝ) 1)))

/-- Unfolding lemma for `μD`. -/
theorem μD_def :
    μD = (volume.restrict (Ioi (0 : ℝ))).prod
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (-1 : ℝ) 1))) :=
  rfl

/-- Restricting the ambient Lebesgue measure on `ℝ × ℝ × ℝ` to `D` agrees with `μD`. -/
theorem volume_restrict_D_eq : (volume : Measure (ℝ × ℝ × ℝ)).restrict D = μD := by
  have h1 : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) :=
    Measure.volume_eq_prod ℝ ℝ
  have h2 : (volume : Measure (ℝ × ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ)) :=
    Measure.volume_eq_prod ℝ (ℝ × ℝ)
  rw [μD_def, Measure.prod_restrict, Measure.prod_restrict, ← h1, ← h2, D_def]

/-- Set integration over `D` coincides with integration against `μD`. -/
theorem setIntegral_D_eq_integral_μD (F : ℝ × ℝ × ℝ → ℝ) :
    ∫ p in D, F p = ∫ p, F p ∂μD := by
  rw [volume_restrict_D_eq]

/-- Total compartment mass `\rho_J = \int_D f_J(z, x, w) dz dx dw`. -/
noncomputable def macroMass (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ p in D, f p.1 p.2.1 p.2.2

/-- Unfolding lemma for `macroMass`. -/
theorem macroMass_def (f : ℝ → ℝ → ℝ → ℝ) :
    macroMass f = ∫ p in D, f p.1 p.2.1 p.2.2 :=
  rfl

/-- First opinion moment `W_J = \int_D w f_J(z, x, w) dz dx dw`. -/
noncomputable def macroOpinionMoment (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ p in D, p.2.2 * f p.1 p.2.1 p.2.2

/-- Unfolding lemma for `macroOpinionMoment`. -/
theorem macroOpinionMoment_def (f : ℝ → ℝ → ℝ → ℝ) :
    macroOpinionMoment f = ∫ p in D, p.2.2 * f p.1 p.2.1 p.2.2 :=
  rfl

/-- Mean opinion `m_J = W_J / \rho_J` of a compartment density `f`. -/
noncomputable def macroMeanOpinion (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  macroOpinionMoment f / macroMass f

/-- Unfolding lemma for `macroMeanOpinion`. -/
theorem macroMeanOpinion_def (f : ℝ → ℝ → ℝ → ℝ) :
    macroMeanOpinion f = macroOpinionMoment f / macroMass f :=
  rfl

/-- Normalized second opinion moment `q_J = (1 / \rho_J) \int_D w^2 f_J(z, x, w) dz dx dw`. -/
noncomputable def macroSecondOpinionMoment (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  (∫ p in D, p.2.2 ^ 2 * f p.1 p.2.1 p.2.2) / macroMass f

/-- Unfolding lemma for `macroSecondOpinionMoment`. -/
theorem macroSecondOpinionMoment_def (f : ℝ → ℝ → ℝ → ℝ) :
    macroSecondOpinionMoment f = (∫ p in D, p.2.2 ^ 2 * f p.1 p.2.1 p.2.2) / macroMass f :=
  rfl

/-- Total physical-contact moment `\int_D z f_J(z, x, w) dz dx dw`. -/
noncomputable def macroContactMoment (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ p in D, p.1 * f p.1 p.2.1 p.2.2

/-- Unfolding lemma for `macroContactMoment`. -/
theorem macroContactMoment_def (f : ℝ → ℝ → ℝ → ℝ) :
    macroContactMoment f = ∫ p in D, p.1 * f p.1 p.2.1 p.2.2 :=
  rfl

/-- Mean physical contact number `m_{J, z} = (1 / \rho_J) \int_D z f_J(z, x, w) dz dx dw`. -/
noncomputable def macroMeanContact (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  macroContactMoment f / macroMass f

/-- Unfolding lemma for `macroMeanContact`. -/
theorem macroMeanContact_def (f : ℝ → ℝ → ℝ → ℝ) :
    macroMeanContact f = macroContactMoment f / macroMass f :=
  rfl

/-- Mixed contact-opinion moment
`m_{J, zw} = (1 / \rho_J) \int_D z w f_J(z, x, w) dz dx dw`. -/
noncomputable def macroMixedMoment (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  (∫ p in D, p.1 * p.2.2 * f p.1 p.2.1 p.2.2) / macroMass f

/-- Unfolding lemma for `macroMixedMoment`. -/
theorem macroMixedMoment_def (f : ℝ → ℝ → ℝ → ℝ) :
    macroMixedMoment f = (∫ p in D, p.1 * p.2.2 * f p.1 p.2.1 p.2.2) / macroMass f :=
  rfl

/-- Product factorization of set integrals on `(0, ∞) × ([0, 1] × [-1, 1])`. -/
theorem setIntegral_Ioi_prod_mul (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ) :
    ∫ p in Ioi (0 : ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1), f p.1 * g p.2.1 p.2.2 =
      (∫ z in Ioi (0 : ℝ), f z) *
        ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, g q.1 q.2 := by
  have hvol : (volume : Measure (ℝ × ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ)) :=
    Measure.volume_eq_prod ℝ (ℝ × ℝ)
  have hprod := setIntegral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (ℝ × ℝ))) f (fun q : ℝ × ℝ ↦ g q.1 q.2)
    (Ioi (0 : ℝ)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  simpa [← hvol] using hprod

/-- Factorization of `macroMass` under `f(z, x, w) = f_z(z) g(x, w)` with
`\int_0^\infty f_z(z) dz = 1`. -/
theorem macroMass_factorized (fz : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (hfz : ∫ z in Ioi (0 : ℝ), fz z = 1) :
    macroMass (fun z x w ↦ fz z * g x w) =
      ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, g q.1 q.2 := by
  rw [macroMass_def, D_def, setIntegral_Ioi_prod_mul fz g, hfz, one_mul]

/-- Factorization of `macroOpinionMoment` under `f(z, x, w) = f_z(z) g(x, w)` with
`\int_0^\infty f_z(z) dz = 1`. -/
theorem macroOpinionMoment_factorized (fz : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (hfz : ∫ z in Ioi (0 : ℝ), fz z = 1) :
    macroOpinionMoment (fun z x w ↦ fz z * g x w) =
      ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.2 * g q.1 q.2 := by
  rw [macroOpinionMoment_def, D_def]
  have hfn : (fun p : ℝ × ℝ × ℝ ↦ p.2.2 * (fz p.1 * g p.2.1 p.2.2)) =
      fun p : ℝ × ℝ × ℝ ↦ fz p.1 * (p.2.2 * g p.2.1 p.2.2) := by
    ext p
    ring
  rw [hfn, setIntegral_Ioi_prod_mul fz (fun x w ↦ w * g x w), hfz, one_mul]

/-- Factorization of `macroMeanOpinion` under `f(z, x, w) = f_z(z) g(x, w)` with
`\int_0^\infty f_z(z) dz = 1`. -/
theorem macroMeanOpinion_factorized (fz : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (hfz : ∫ z in Ioi (0 : ℝ), fz z = 1) :
    macroMeanOpinion (fun z x w ↦ fz z * g x w) =
      (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.2 * g q.1 q.2) /
        ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, g q.1 q.2 := by
  rw [macroMeanOpinion_def, macroOpinionMoment_factorized fz g hfz, macroMass_factorized fz g hfz]

/-- Factorization of `macroSecondOpinionMoment` under `f(z, x, w) = f_z(z) g(x, w)` with
`\int_0^\infty f_z(z) dz = 1`. -/
theorem macroSecondOpinionMoment_factorized (fz : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (hfz : ∫ z in Ioi (0 : ℝ), fz z = 1) :
    macroSecondOpinionMoment (fun z x w ↦ fz z * g x w) =
      (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.2 ^ 2 * g q.1 q.2) /
        ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, g q.1 q.2 := by
  rw [macroSecondOpinionMoment_def, macroMass_factorized fz g hfz, D_def]
  have hfn : (fun p : ℝ × ℝ × ℝ ↦ p.2.2 ^ 2 * (fz p.1 * g p.2.1 p.2.2)) =
      fun p : ℝ × ℝ × ℝ ↦ fz p.1 * (p.2.2 ^ 2 * g p.2.1 p.2.2) := by
    ext p
    ring
  rw [hfn, setIntegral_Ioi_prod_mul fz (fun x w ↦ w ^ 2 * g x w), hfz, one_mul]

/-- Factorization of `macroContactMoment` under `f(z, x, w) = f_z(z) g(x, w)` with
`\int_0^\infty z f_z(z) dz = \bar z`. -/
theorem macroContactMoment_factorized (fz : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (zBar : ℝ)
    (hfz : ∫ z in Ioi (0 : ℝ), z * fz z = zBar) :
    macroContactMoment (fun z x w ↦ fz z * g x w) =
      zBar * ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, g q.1 q.2 := by
  rw [macroContactMoment_def, D_def]
  have hfn : (fun p : ℝ × ℝ × ℝ ↦ p.1 * (fz p.1 * g p.2.1 p.2.2)) =
      fun p : ℝ × ℝ × ℝ ↦ (p.1 * fz p.1) * g p.2.1 p.2.2 := by
    ext p
    ring
  rw [hfn, setIntegral_Ioi_prod_mul (fun z ↦ z * fz z) g, hfz]

/-- Factorization of `macroMeanContact` under `f(z, x, w) = f_z(z) g(x, w)`: the compartment mean
contact number equals `\bar z` whenever `macroMass` is nonzero. -/
theorem macroMeanContact_factorized (fz : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (zBar : ℝ)
    (hfz_mass : ∫ z in Ioi (0 : ℝ), fz z = 1)
    (hfz_mean : ∫ z in Ioi (0 : ℝ), z * fz z = zBar)
    (hmass : macroMass (fun z x w ↦ fz z * g x w) ≠ 0) :
    macroMeanContact (fun z x w ↦ fz z * g x w) = zBar := by
  rw [macroMeanContact_def, macroContactMoment_factorized fz g zBar hfz_mean,
    ← macroMass_factorized fz g hfz_mass, mul_div_cancel_right₀ zBar hmass]

/-- Factorization of `macroMixedMoment` under `f(z, x, w) = f_z(z) g(x, w)` with
`\int_0^\infty f_z(z) dz = 1` and `\int_0^\infty z f_z(z) dz = \bar z`. -/
theorem macroMixedMoment_factorized (fz : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (zBar : ℝ)
    (hfz_mass : ∫ z in Ioi (0 : ℝ), fz z = 1)
    (hfz_mean : ∫ z in Ioi (0 : ℝ), z * fz z = zBar) :
    macroMixedMoment (fun z x w ↦ fz z * g x w) =
      zBar * macroMeanOpinion (fun z x w ↦ fz z * g x w) := by
  rw [macroMixedMoment_def, macroMeanOpinion_factorized fz g hfz_mass,
    macroMass_factorized fz g hfz_mass, D_def]
  have hfn : (fun p : ℝ × ℝ × ℝ ↦ p.1 * p.2.2 * (fz p.1 * g p.2.1 p.2.2)) =
      fun p : ℝ × ℝ × ℝ ↦ (p.1 * fz p.1) * (p.2.2 * g p.2.1 p.2.2) := by
    ext p
    ring
  rw [hfn, setIntegral_Ioi_prod_mul (fun z ↦ z * fz z) (fun x w ↦ w * g x w), hfz_mean,
    mul_div_assoc]

private lemma integrableOn_snd_mul {g : ℝ → ℝ → ℝ}
    (hg : IntegrableOn (fun q : ℝ × ℝ ↦ g q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :
    IntegrableOn (fun q : ℝ × ℝ ↦ q.2 * g q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  refine Integrable.mono hg
    (continuous_snd.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  have hmeas : MeasurableSet (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  filter_upwards [ae_restrict_mem hmeas] with q hq
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hq.2)

private lemma integrableOn_snd_sq_mul {g : ℝ → ℝ → ℝ}
    (hg : IntegrableOn (fun q : ℝ × ℝ ↦ g q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :
    IntegrableOn (fun q : ℝ × ℝ ↦ q.2 ^ 2 * g q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  refine Integrable.mono hg
    ((continuous_snd.pow 2).aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  have hmeas : MeasurableSet (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  filter_upwards [ae_restrict_mem hmeas] with q hq
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg q.2)]
  have hsq : q.2 ^ 2 ≤ 1 := by nlinarith [hq.2.1, hq.2.2]
  exact mul_le_of_le_one_left (abs_nonneg _) hsq

private lemma integrableOn_one_sub_snd_mul {g : ℝ → ℝ → ℝ}
    (hg : IntegrableOn (fun q : ℝ × ℝ ↦ g q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :
    IntegrableOn (fun q : ℝ × ℝ ↦ (1 - q.2) * g q.1 q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  refine Integrable.mono (hg.const_mul 2)
    ((continuous_const.sub continuous_snd).aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  have hmeas : MeasurableSet (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  filter_upwards [ae_restrict_mem hmeas] with q hq
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1w : |1 - q.2| ≤ 2 := abs_le.mpr ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
  exact mul_le_mul_of_nonneg_right h1w (abs_nonneg _)

private lemma integral_one_sub_snd_mul {g : ℝ → ℝ → ℝ}
    (hg : IntegrableOn (fun q : ℝ × ℝ ↦ g q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :
    (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (1 - q.2) * g q.1 q.2) =
      (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, g q.1 q.2) -
        (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.2 * g q.1 q.2) := by
  have hfn : (fun q : ℝ × ℝ ↦ (1 - q.2) * g q.1 q.2) =
      fun q : ℝ × ℝ ↦ g q.1 q.2 - q.2 * g q.1 q.2 := by
    ext q
    ring
  rw [hfn, integral_sub hg (integrableOn_snd_mul hg)]

/-- Pointwise factorization of `localIncidence` under contact equilibrium `f_S = f_z g_S`,
`f_I = f_z g_I`, and linear transmission kernel. -/
theorem localIncidence_factorized_eval
    (κ : ℝ → ℝ → ℝ → ℝ → ℝ) (fS fI : ℝ → ℝ → ℝ → ℝ)
    (fz : ℝ → ℝ) (gS gI : ℝ → ℝ → ℝ) (β zBar : ℝ)
    (hκ : ∀ w wStar z zStar, κ w wStar z zStar = (β / 4) * (1 - w) * (1 - wStar) * z * zStar)
    (hfS : ∀ z x w, fS z x w = fz z * gS x w)
    (hfI : ∀ z x w, fI z x w = fz z * gI x w)
    (hfz_mean : ∫ z in Ioi (0 : ℝ), z * fz z = zBar)
    (hgI_int : IntegrableOn (fun q : ℝ × ℝ ↦ gI q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (z x w : ℝ) :
    localIncidence κ fI fS z x w =
      ((β / 4) * zBar *
        (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (1 - q.2) * gI q.1 q.2)) *
        ((z * fz z) * ((1 - w) * gS x w)) := by
  rw [localIncidence_def, hfS z x w]
  set J_I : ℝ := ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (1 - q.2) * gI q.1 q.2
  have hJ_I : (∫ xStar in Icc (0 : ℝ) 1, ∫ wStar in Icc (-1 : ℝ) 1,
      (1 - wStar) * gI xStar wStar) = J_I := by
    have hvol : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) :=
      Measure.volume_eq_prod ℝ ℝ
    have hg' : IntegrableOn (fun q : ℝ × ℝ ↦ (1 - q.2) * gI q.1 q.2)
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      rw [← hvol]
      exact integrableOn_one_sub_snd_mul hgI_int
    have hprod := setIntegral_prod (fun q : ℝ × ℝ ↦ (1 - q.2) * gI q.1 q.2) hg'
    rw [← hvol] at hprod
    exact hprod.symm
  have hint_inner : (∫ zStar in Ioi (0 : ℝ), ∫ xStar in Icc (0 : ℝ) 1,
      ∫ wStar in Icc (-1 : ℝ) 1, κ w wStar z zStar * fI zStar xStar wStar) =
      ((β / 4) * (1 - w) * z) * zBar * J_I := by
    have h1 : (fun zStar : ℝ ↦ ∫ xStar in Icc (0 : ℝ) 1, ∫ wStar in Icc (-1 : ℝ) 1,
        κ w wStar z zStar * fI zStar xStar wStar) =
        fun zStar : ℝ ↦ (((β / 4) * (1 - w) * z) * (zStar * fz zStar)) * J_I := by
      ext zStar
      have h2 : (fun xStar : ℝ ↦ ∫ wStar in Icc (-1 : ℝ) 1,
          κ w wStar z zStar * fI zStar xStar wStar) =
          fun xStar : ℝ ↦ (((β / 4) * (1 - w) * z) * (zStar * fz zStar)) *
            ∫ wStar in Icc (-1 : ℝ) 1, (1 - wStar) * gI xStar wStar := by
        ext xStar
        have h3 : (fun wStar : ℝ ↦ κ w wStar z zStar * fI zStar xStar wStar) =
            fun wStar : ℝ ↦ (((β / 4) * (1 - w) * z) * (zStar * fz zStar)) *
              ((1 - wStar) * gI xStar wStar) := by
          ext wStar
          rw [hκ w wStar z zStar, hfI zStar xStar wStar]
          ring
        rw [h3, integral_const_mul]
      rw [h2, integral_const_mul, hJ_I]
    rw [h1, integral_mul_const, integral_const_mul, hfz_mean]
  rw [hint_inner]
  ring

/-- Exact factorization of the total macroscopic incidence rate
`\mathcal I = \int_D \mathcal K(f_I, f_S)(z, x, w) dz dx dw
  = \Lambda \rho_S \rho_I (1 - m_S)(1 - m_I)`
under contact equilibrium and linear transmission kernel. -/
theorem totalIncidence_eq
    (κ : ℝ → ℝ → ℝ → ℝ → ℝ) (fS fI : ℝ → ℝ → ℝ → ℝ)
    (fz : ℝ → ℝ) (gS gI : ℝ → ℝ → ℝ) (β zBar Λ : ℝ)
    (hκ : ∀ w wStar z zStar, κ w wStar z zStar = (β / 4) * (1 - w) * (1 - wStar) * z * zStar)
    (hfS : ∀ z x w, fS z x w = fz z * gS x w)
    (hfI : ∀ z x w, fI z x w = fz z * gI x w)
    (hfz_mass : ∫ z in Ioi (0 : ℝ), fz z = 1)
    (hfz_mean : ∫ z in Ioi (0 : ℝ), z * fz z = zBar)
    (hgS_int : IntegrableOn (fun q : ℝ × ℝ ↦ gS q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hgI_int : IntegrableOn (fun q : ℝ × ℝ ↦ gI q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hΛ : Λ = (β / 4) * zBar ^ 2)
    (hmassS : macroMass fS ≠ 0) (hmassI : macroMass fI ≠ 0) :
    ∫ p in D, localIncidence κ fI fS p.1 p.2.1 p.2.2 =
      Λ * macroMass fS * macroMass fI * (1 - macroMeanOpinion fS) * (1 - macroMeanOpinion fI) := by
  have hfS_eq : fS = fun z x w ↦ fz z * gS x w := funext fun z ↦ funext fun x ↦ funext (hfS z x)
  have hfI_eq : fI = fun z x w ↦ fz z * gI x w := funext fun z ↦ funext fun x ↦ funext (hfI z x)
  have hmassI_eq : macroMass fI = ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, gI q.1 q.2 := by
    rw [hfI_eq, macroMass_factorized fz gI hfz_mass]
  have hmom1I_eq : macroOpinionMoment fI =
      ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.2 * gI q.1 q.2 := by
    rw [hfI_eq, macroOpinionMoment_factorized fz gI hfz_mass]
  have hJ_I : (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (1 - q.2) * gI q.1 q.2) =
      macroMass fI * (1 - macroMeanOpinion fI) := by
    rw [integral_one_sub_snd_mul hgI_int, ← hmassI_eq, ← hmom1I_eq, macroMeanOpinion_def]
    field_simp [hmassI]
  have hmassS_eq : macroMass fS = ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, gS q.1 q.2 := by
    rw [hfS_eq, macroMass_factorized fz gS hfz_mass]
  have hmom1S_eq : macroOpinionMoment fS =
      ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.2 * gS q.1 q.2 := by
    rw [hfS_eq, macroOpinionMoment_factorized fz gS hfz_mass]
  have hJ_S : (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (1 - q.2) * gS q.1 q.2) =
      macroMass fS * (1 - macroMeanOpinion fS) := by
    rw [integral_one_sub_snd_mul hgS_int, ← hmassS_eq, ← hmom1S_eq, macroMeanOpinion_def]
    field_simp [hmassS]
  have hfn : (fun p : ℝ × ℝ × ℝ ↦ localIncidence κ fI fS p.1 p.2.1 p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦ ((β / 4) * zBar *
        (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (1 - q.2) * gI q.1 q.2)) *
        ((p.1 * fz p.1) * ((1 - p.2.2) * gS p.2.1 p.2.2)) := by
    ext p
    exact localIncidence_factorized_eval κ fS fI fz gS gI β zBar hκ hfS hfI hfz_mean hgI_int
      p.1 p.2.1 p.2.2
  rw [hfn, integral_const_mul, D_def,
    setIntegral_Ioi_prod_mul (fun z ↦ z * fz z) (fun x w ↦ (1 - w) * gS x w),
    hfz_mean, hJ_I, hJ_S, hΛ]
  ring

/-- Specialization of `totalIncidence_eq` to `transmissionKernel β 1 1 1`. -/
theorem totalIncidence_transmissionKernel_eq
    (fS fI : ℝ → ℝ → ℝ → ℝ) (fz : ℝ → ℝ) (gS gI : ℝ → ℝ → ℝ) (β zBar : ℝ)
    (hfS : ∀ z x w, fS z x w = fz z * gS x w)
    (hfI : ∀ z x w, fI z x w = fz z * gI x w)
    (hfz_mass : ∫ z in Ioi (0 : ℝ), fz z = 1)
    (hfz_mean : ∫ z in Ioi (0 : ℝ), z * fz z = zBar)
    (hgS_int : IntegrableOn (fun q : ℝ × ℝ ↦ gS q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hgI_int : IntegrableOn (fun q : ℝ × ℝ ↦ gI q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hmassS : macroMass fS ≠ 0) (hmassI : macroMass fI ≠ 0) :
    ∫ p in D, localIncidence (transmissionKernel β 1 1 1) fI fS p.1 p.2.1 p.2.2 =
      ((β / 4) * zBar ^ 2) * macroMass fS * macroMass fI *
        (1 - macroMeanOpinion fS) * (1 - macroMeanOpinion fI) :=
  totalIncidence_eq (transmissionKernel β 1 1 1) fS fI fz gS gI β zBar ((β / 4) * zBar ^ 2)
    (transmissionKernel_linear β) hfS hfI hfz_mass hfz_mean hgS_int hgI_int rfl hmassS hmassI

/-- Exact factorization of the opinion-weighted macroscopic incidence rate
`\mathcal I_w = \int_D w \mathcal K(f_I, f_S)(z, x, w) dz dx dw
  = \Lambda \rho_S \rho_I (m_S - q_S)(1 - m_I)`
under contact equilibrium and linear transmission kernel. -/
theorem opinionWeightedIncidence_eq
    (κ : ℝ → ℝ → ℝ → ℝ → ℝ) (fS fI : ℝ → ℝ → ℝ → ℝ)
    (fz : ℝ → ℝ) (gS gI : ℝ → ℝ → ℝ) (β zBar Λ : ℝ)
    (hκ : ∀ w wStar z zStar, κ w wStar z zStar = (β / 4) * (1 - w) * (1 - wStar) * z * zStar)
    (hfS : ∀ z x w, fS z x w = fz z * gS x w)
    (hfI : ∀ z x w, fI z x w = fz z * gI x w)
    (hfz_mass : ∫ z in Ioi (0 : ℝ), fz z = 1)
    (hfz_mean : ∫ z in Ioi (0 : ℝ), z * fz z = zBar)
    (hgS_int : IntegrableOn (fun q : ℝ × ℝ ↦ gS q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hgI_int : IntegrableOn (fun q : ℝ × ℝ ↦ gI q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hΛ : Λ = (β / 4) * zBar ^ 2)
    (hmassS : macroMass fS ≠ 0) (hmassI : macroMass fI ≠ 0) :
    ∫ p in D, p.2.2 * localIncidence κ fI fS p.1 p.2.1 p.2.2 =
      Λ * macroMass fS * macroMass fI *
        (macroMeanOpinion fS - macroSecondOpinionMoment fS) * (1 - macroMeanOpinion fI) := by
  have hfS_eq : fS = fun z x w ↦ fz z * gS x w := funext fun z ↦ funext fun x ↦ funext (hfS z x)
  have hfI_eq : fI = fun z x w ↦ fz z * gI x w := funext fun z ↦ funext fun x ↦ funext (hfI z x)
  have hmassI_eq : macroMass fI = ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, gI q.1 q.2 := by
    rw [hfI_eq, macroMass_factorized fz gI hfz_mass]
  have hmom1I_eq : macroOpinionMoment fI =
      ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.2 * gI q.1 q.2 := by
    rw [hfI_eq, macroOpinionMoment_factorized fz gI hfz_mass]
  have hJ_I : (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (1 - q.2) * gI q.1 q.2) =
      macroMass fI * (1 - macroMeanOpinion fI) := by
    rw [integral_one_sub_snd_mul hgI_int, ← hmassI_eq, ← hmom1I_eq, macroMeanOpinion_def]
    field_simp [hmassI]
  have hmassS_eq : macroMass fS = ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, gS q.1 q.2 := by
    rw [hfS_eq, macroMass_factorized fz gS hfz_mass]
  have hmom1S_eq : macroOpinionMoment fS =
      ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.2 * gS q.1 q.2 := by
    rw [hfS_eq, macroOpinionMoment_factorized fz gS hfz_mass]
  have hmom2S_eq : (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.2 ^ 2 * gS q.1 q.2) =
      macroMass fS * macroSecondOpinionMoment fS := by
    have hsec : macroSecondOpinionMoment fS =
        (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.2 ^ 2 * gS q.1 q.2) / macroMass fS := by
      rw [hfS_eq, macroSecondOpinionMoment_factorized fz gS hfz_mass, ← hmassS_eq, hfS_eq]
    rw [hsec]
    field_simp [hmassS]
  have hJ_Sw : (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.2 * (1 - q.2) * gS q.1 q.2) =
      macroMass fS * (macroMeanOpinion fS - macroSecondOpinionMoment fS) := by
    have hsplit : (fun q : ℝ × ℝ ↦ q.2 * (1 - q.2) * gS q.1 q.2) =
        fun q : ℝ × ℝ ↦ q.2 * gS q.1 q.2 - q.2 ^ 2 * gS q.1 q.2 := by
      ext q
      ring
    rw [hsplit, integral_sub (integrableOn_snd_mul hgS_int) (integrableOn_snd_sq_mul hgS_int),
      ← hmom1S_eq, hmom2S_eq, macroMeanOpinion_def]
    field_simp [hmassS]
  have hfn : (fun p : ℝ × ℝ × ℝ ↦ p.2.2 * localIncidence κ fI fS p.1 p.2.1 p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦ ((β / 4) * zBar *
        (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (1 - q.2) * gI q.1 q.2)) *
        ((p.1 * fz p.1) * (p.2.2 * (1 - p.2.2) * gS p.2.1 p.2.2)) := by
    ext p
    rw [localIncidence_factorized_eval κ fS fI fz gS gI β zBar hκ hfS hfI hfz_mean hgI_int
      p.1 p.2.1 p.2.2]
    ring
  rw [hfn, integral_const_mul, D_def,
    setIntegral_Ioi_prod_mul (fun z ↦ z * fz z) (fun x w ↦ w * (1 - w) * gS x w),
    hfz_mean, hJ_I, hJ_Sw, hΛ]
  ring

/-- Specialization of `opinionWeightedIncidence_eq` to `transmissionKernel β 1 1 1`. -/
theorem opinionWeightedIncidence_transmissionKernel_eq
    (fS fI : ℝ → ℝ → ℝ → ℝ) (fz : ℝ → ℝ) (gS gI : ℝ → ℝ → ℝ) (β zBar : ℝ)
    (hfS : ∀ z x w, fS z x w = fz z * gS x w)
    (hfI : ∀ z x w, fI z x w = fz z * gI x w)
    (hfz_mass : ∫ z in Ioi (0 : ℝ), fz z = 1)
    (hfz_mean : ∫ z in Ioi (0 : ℝ), z * fz z = zBar)
    (hgS_int : IntegrableOn (fun q : ℝ × ℝ ↦ gS q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hgI_int : IntegrableOn (fun q : ℝ × ℝ ↦ gI q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hmassS : macroMass fS ≠ 0) (hmassI : macroMass fI ≠ 0) :
    ∫ p in D, p.2.2 * localIncidence (transmissionKernel β 1 1 1) fI fS p.1 p.2.1 p.2.2 =
      ((β / 4) * zBar ^ 2) * macroMass fS * macroMass fI *
        (macroMeanOpinion fS - macroSecondOpinionMoment fS) * (1 - macroMeanOpinion fI) :=
  opinionWeightedIncidence_eq (transmissionKernel β 1 1 1) fS fI fz gS gI β zBar
    ((β / 4) * zBar ^ 2) (transmissionKernel_linear β) hfS hfI hfz_mass hfz_mean hgS_int hgI_int
    rfl hmassS hmassI

/-! ### Section 3: Coupled Kinetic SEIR Fields and Graphon Drift--Diffusion Bridges -/

/-- Expansion of a sum over the four SEIR compartments `S, E, I, R`. -/
theorem sum_compartment (g : Compartment → ℝ) :
    (∑ J : Compartment, g J) = g .S + g .E + g .I + g .R := by
  have huniv : (Finset.univ : Finset Compartment) = {.S, .E, .I, .R} := rfl
  rw [huniv]
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  ring

/-- Compartmental epidemic transition vector field on `(z, x, w)` phase space, incorporating the
repaired minus sign on susceptible incidence so total density is pointwise conserved. -/
noncomputable def epidemicStepField (κ : ℝ → ℝ → ℝ → ℝ → ℝ) (σE γ : ℝ)
    (f : Compartment → ℝ → ℝ → ℝ → ℝ) (J : Compartment) (z x w : ℝ) : ℝ :=
  match J with
  | .S => -localIncidence κ (f .I) (f .S) z x w
  | .E => localIncidence κ (f .I) (f .S) z x w - σE * f .E z x w
  | .I => σE * f .E z x w - γ * f .I z x w
  | .R => γ * f .I z x w

/-- Unfolding lemma for `epidemicStepField`. -/
theorem epidemicStepField_def (κ : ℝ → ℝ → ℝ → ℝ → ℝ) (σE γ : ℝ)
    (f : Compartment → ℝ → ℝ → ℝ → ℝ) (J : Compartment) (z x w : ℝ) :
    epidemicStepField κ σE γ f J z x w =
      match J with
      | .S => -localIncidence κ (f .I) (f .S) z x w
      | .E => localIncidence κ (f .I) (f .S) z x w - σE * f .E z x w
      | .I => σE * f .E z x w - γ * f .I z x w
      | .R => γ * f .I z x w :=
  rfl

/-- Evaluation of `epidemicStepField` on the susceptible compartment `S`. -/
@[simp]
theorem epidemicStepField_S (κ : ℝ → ℝ → ℝ → ℝ → ℝ) (σE γ : ℝ)
    (f : Compartment → ℝ → ℝ → ℝ → ℝ) (z x w : ℝ) :
    epidemicStepField κ σE γ f .S z x w = -localIncidence κ (f .I) (f .S) z x w :=
  rfl

/-- Evaluation of `epidemicStepField` on the exposed compartment `E`. -/
@[simp]
theorem epidemicStepField_E (κ : ℝ → ℝ → ℝ → ℝ → ℝ) (σE γ : ℝ)
    (f : Compartment → ℝ → ℝ → ℝ → ℝ) (z x w : ℝ) :
    epidemicStepField κ σE γ f .E z x w =
      localIncidence κ (f .I) (f .S) z x w - σE * f .E z x w :=
  rfl

/-- Evaluation of `epidemicStepField` on the infected compartment `I`. -/
@[simp]
theorem epidemicStepField_I (κ : ℝ → ℝ → ℝ → ℝ → ℝ) (σE γ : ℝ)
    (f : Compartment → ℝ → ℝ → ℝ → ℝ) (z x w : ℝ) :
    epidemicStepField κ σE γ f .I z x w = σE * f .E z x w - γ * f .I z x w :=
  rfl

/-- Evaluation of `epidemicStepField` on the recovered compartment `R`. -/
@[simp]
theorem epidemicStepField_R (κ : ℝ → ℝ → ℝ → ℝ → ℝ) (σE γ : ℝ)
    (f : Compartment → ℝ → ℝ → ℝ → ℝ) (z x w : ℝ) :
    epidemicStepField κ σE γ f .R z x w = γ * f .I z x w :=
  rfl

/-- Pointwise conservation of total density across compartments under `epidemicStepField`. -/
theorem sum_epidemicStepField_eq_zero (κ : ℝ → ℝ → ℝ → ℝ → ℝ) (σE γ : ℝ)
    (f : Compartment → ℝ → ℝ → ℝ → ℝ) (z x w : ℝ) :
    (∑ J : Compartment, epidemicStepField κ σE γ f J z x w) = 0 := by
  rw [sum_compartment]
  simp only [epidemicStepField_S, epidemicStepField_E, epidemicStepField_I, epidemicStepField_R]
  ring

/-- Compartmental opinion-consensus evolution vector field `(1 / τ) * ∑ H, Q J H z x w` on
`(z, x, w)` phase space. -/
noncomputable def opinionStepField (τ : ℝ)
    (Q : Compartment → Compartment → ℝ → ℝ → ℝ → ℝ)
    (J : Compartment) (z x w : ℝ) : ℝ :=
  (1 / τ) * ∑ H : Compartment, Q J H z x w

/-- Unfolding lemma for `opinionStepField`. -/
theorem opinionStepField_def (τ : ℝ)
    (Q : Compartment → Compartment → ℝ → ℝ → ℝ → ℝ)
    (J : Compartment) (z x w : ℝ) :
    opinionStepField τ Q J z x w = (1 / τ) * ∑ H : Compartment, Q J H z x w :=
  rfl

/-- Full coupled kinetic SEIR--opinion evolution vector field combining compartmental disease
transitions `epidemicStepField` with social opinion interactions `opinionStepField`. -/
noncomputable def kineticSEIRField (κ : ℝ → ℝ → ℝ → ℝ → ℝ) (σE γ τ : ℝ)
    (Q : Compartment → Compartment → ℝ → ℝ → ℝ → ℝ)
    (f : Compartment → ℝ → ℝ → ℝ → ℝ) (J : Compartment) (z x w : ℝ) : ℝ :=
  epidemicStepField κ σE γ f J z x w + opinionStepField τ Q J z x w

/-- Unfolding lemma for `kineticSEIRField`. -/
theorem kineticSEIRField_def (κ : ℝ → ℝ → ℝ → ℝ → ℝ) (σE γ τ : ℝ)
    (Q : Compartment → Compartment → ℝ → ℝ → ℝ → ℝ)
    (f : Compartment → ℝ → ℝ → ℝ → ℝ) (J : Compartment) (z x w : ℝ) :
    kineticSEIRField κ σE γ τ Q f J z x w =
      epidemicStepField κ σE γ f J z x w + opinionStepField τ Q J z x w :=
  rfl

/-- Evaluation of `kineticSEIRField` on the susceptible compartment `S`. -/
@[simp]
theorem kineticSEIRField_S (κ : ℝ → ℝ → ℝ → ℝ → ℝ) (σE γ τ : ℝ)
    (Q : Compartment → Compartment → ℝ → ℝ → ℝ → ℝ)
    (f : Compartment → ℝ → ℝ → ℝ → ℝ) (z x w : ℝ) :
    kineticSEIRField κ σE γ τ Q f .S z x w =
      -localIncidence κ (f .I) (f .S) z x w + (1 / τ) * ∑ H : Compartment, Q .S H z x w :=
  rfl

/-- Evaluation of `kineticSEIRField` on the exposed compartment `E`. -/
@[simp]
theorem kineticSEIRField_E (κ : ℝ → ℝ → ℝ → ℝ → ℝ) (σE γ τ : ℝ)
    (Q : Compartment → Compartment → ℝ → ℝ → ℝ → ℝ)
    (f : Compartment → ℝ → ℝ → ℝ → ℝ) (z x w : ℝ) :
    kineticSEIRField κ σE γ τ Q f .E z x w =
      localIncidence κ (f .I) (f .S) z x w - σE * f .E z x w +
        (1 / τ) * ∑ H : Compartment, Q .E H z x w :=
  rfl

/-- Evaluation of `kineticSEIRField` on the infected compartment `I`. -/
@[simp]
theorem kineticSEIRField_I (κ : ℝ → ℝ → ℝ → ℝ → ℝ) (σE γ τ : ℝ)
    (Q : Compartment → Compartment → ℝ → ℝ → ℝ → ℝ)
    (f : Compartment → ℝ → ℝ → ℝ → ℝ) (z x w : ℝ) :
    kineticSEIRField κ σE γ τ Q f .I z x w =
      σE * f .E z x w - γ * f .I z x w + (1 / τ) * ∑ H : Compartment, Q .I H z x w :=
  rfl

/-- Evaluation of `kineticSEIRField` on the recovered compartment `R`. -/
@[simp]
theorem kineticSEIRField_R (κ : ℝ → ℝ → ℝ → ℝ → ℝ) (σE γ τ : ℝ)
    (Q : Compartment → Compartment → ℝ → ℝ → ℝ → ℝ)
    (f : Compartment → ℝ → ℝ → ℝ → ℝ) (z x w : ℝ) :
    kineticSEIRField κ σE γ τ Q f .R z x w =
      γ * f .I z x w + (1 / τ) * ∑ H : Compartment, Q .R H z x w :=
  rfl

/-- Zero-extended real-valued kernel on `ℝ × ℝ` associated with a unit-interval graphon
`B : GraphonI`. -/
noncomputable def graphonKernelReal (B : GraphonI) (x y : ℝ) : ℝ :=
  if hx : x ∈ Icc (0 : ℝ) 1 then
    if hy : y ∈ Icc (0 : ℝ) 1 then B ⟨x, hx⟩ ⟨y, hy⟩ else 0
  else 0

/-- Unfolding lemma for `graphonKernelReal`. -/
theorem graphonKernelReal_def (B : GraphonI) (x y : ℝ) :
    graphonKernelReal B x y =
      if hx : x ∈ Icc (0 : ℝ) 1 then
        if hy : y ∈ Icc (0 : ℝ) 1 then B ⟨x, hx⟩ ⟨y, hy⟩ else 0
      else 0 :=
  rfl

/-- On unit-interval points `x, y : I`, `graphonKernelReal B` agrees with `B x y`. -/
@[simp]
theorem graphonKernelReal_coe (B : GraphonI) (x y : I) :
    graphonKernelReal B x y = B x y := by
  simp [graphonKernelReal_def, x.2, y.2]

/-- Symmetry of the zero-extended graphon kernel `graphonKernelReal B`. -/
theorem graphonKernelReal_symm (B : GraphonI) (x y : ℝ) :
    graphonKernelReal B x y = graphonKernelReal B y x := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> by_cases hy : y ∈ Icc (0 : ℝ) 1 <;>
    simp [graphonKernelReal_def, hx, hy, B.symm]

/-- The zero-extended graphon kernel `graphonKernelReal B` takes values in `[0, 1]`. -/
theorem graphonKernelReal_mem_Icc (B : GraphonI) (x y : ℝ) :
    graphonKernelReal B x y ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> by_cases hy : y ∈ Icc (0 : ℝ) 1 <;>
    simp [graphonKernelReal_def, hx, hy, B.nonneg, B.le_one]

/-- Integrating `graphonKernelReal B x` over `[0, 1]` recovers `inDegree B x`. -/
theorem integral_Icc_graphonKernelReal_eq_inDegree (B : GraphonI) (x : I) :
    (∫ y in Icc (0 : ℝ) 1, graphonKernelReal B x y) = inDegree B x := by
  have hsub := integral_subtype_comap (μ := (volume : Measure ℝ)) (s := Icc (0 : ℝ) 1)
    measurableSet_Icc (fun y : ℝ ↦ graphonKernelReal B x y)
  have hvol : Measure.comap (Subtype.val : I → ℝ) volume = (volume : Measure I) := rfl
  rw [hvol] at hsub
  rw [← hsub, inDegree_def]
  exact integral_congr_ae (ae_of_all _ fun y ↦ graphonKernelReal_coe B x y)

/-- Nonlocal graphon opinion Fokker--Planck drift `P[f_H](x, w)` for a `GraphonI` kernel `B`. -/
noncomputable def graphonFPDrift (B : GraphonI) (P : ℝ → ℝ → ℝ → ℝ → ℝ)
    (fH : ℝ → ℝ → ℝ) (x : I) (w : ℝ) : ℝ :=
  fpDrift (graphonKernelReal B) P fH x w

/-- Unfolding lemma for `graphonFPDrift`. -/
theorem graphonFPDrift_def (B : GraphonI) (P : ℝ → ℝ → ℝ → ℝ → ℝ)
    (fH : ℝ → ℝ → ℝ) (x : I) (w : ℝ) :
    graphonFPDrift B P fH x w = fpDrift (graphonKernelReal B) P fH x w :=
  rfl

/-- Nonlocal graphon opinion Fokker--Planck diffusion intensity `L[f_H](x)` for a `GraphonI`
kernel `B`. -/
noncomputable def graphonFPDiff (B : GraphonI) (fH : ℝ → ℝ → ℝ) (x : I) : ℝ :=
  fpDiff (graphonKernelReal B) fH x

/-- Unfolding lemma for `graphonFPDiff`. -/
theorem graphonFPDiff_def (B : GraphonI) (fH : ℝ → ℝ → ℝ) (x : I) :
    graphonFPDiff B fH x = fpDiff (graphonKernelReal B) fH x :=
  rfl

/-- When `f_H` depends only on opinion `w_*`, `graphonFPDiff B` factors into `inDegree B x` times
the opinion marginal mass. -/
theorem graphonFPDiff_indep_pos (B : GraphonI) (h : ℝ → ℝ) (x : I) :
    graphonFPDiff B (fun _ wStar ↦ h wStar) x =
      inDegree B x * ∫ wStar in Icc (-1 : ℝ) 1, h wStar := by
  rw [graphonFPDiff_def, fpDiff_def]
  have hfn : (fun y : ℝ ↦ ∫ wStar in Icc (-1 : ℝ) 1, graphonKernelReal B x y * h wStar) =
      fun y : ℝ ↦ graphonKernelReal B x y * ∫ wStar in Icc (-1 : ℝ) 1, h wStar := by
    ext y
    exact integral_const_mul (graphonKernelReal B x y) h
  rw [hfn, integral_mul_const, integral_Icc_graphonKernelReal_eq_inDegree]

/-- Mean network connectivity `\overline B = \int_0^1 \int_0^1 B(x, y) dx dy` of a graphon `B`. -/
noncomputable def graphonMeanConnectivity (B : GraphonI) : ℝ :=
  ∫ x : I, ∫ y : I, B x y

/-- Unfolding lemma for `graphonMeanConnectivity`. -/
theorem graphonMeanConnectivity_def (B : GraphonI) :
    graphonMeanConnectivity B = ∫ x : I, ∫ y : I, B x y :=
  rfl

/-- The mean network connectivity of a graphon equals the integral of its in-degree profile. -/
theorem graphonMeanConnectivity_eq_integral_inDegree (B : GraphonI) :
    graphonMeanConnectivity B = ∫ x : I, inDegree B x := by
  rw [graphonMeanConnectivity_def]
  simp_rw [← inDegree_def B]

/-- The mean network connectivity of a graphon is nonnegative. -/
theorem graphonMeanConnectivity_nonneg (B : GraphonI) :
    0 ≤ graphonMeanConnectivity B := by
  rw [graphonMeanConnectivity_eq_integral_inDegree]
  exact integral_nonneg (inDegree_nonneg B)

/-- The mean network connectivity of a graphon is at most `1`. -/
theorem graphonMeanConnectivity_le_one (B : GraphonI) :
    graphonMeanConnectivity B ≤ 1 := by
  rw [graphonMeanConnectivity_eq_integral_inDegree]
  calc
    ∫ x : I, inDegree B x ≤ ∫ _ : I, (1 : ℝ) := by
      refine integral_mono_of_nonneg (ae_of_all _ (inDegree_nonneg B))
        (integrable_const (1 : ℝ)) (ae_of_all _ (inDegree_le_one B))
    _ = 1 := by simp


end Papers.arxiv_2605_14139
