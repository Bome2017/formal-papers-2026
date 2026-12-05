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

public import Papers.arxiv_2605_14139.KineticIncidence
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean-Field Opinion Moments and Kinetic-to-Macroscopic SEIR ODE Closure

This module formalizes the three-dimensional mean-field opinion Fokker--Planck drift, diffusion,
and zero-flux moment identities on `D = (0, ∞) × ([0, 1] × [-1, 1])`, together with the exact
phase-space integration of the coupled kinetic SEIR system and the quotient-rule derivation of the
compartmental mass and mean-opinion ordinary differential equations from Abu Safyan Ali, Elisa
Calzola, Giacomo Dimarco, Lorenzo Pareschi, and Thomas Rey,
*"How opinions shape epidemics: a graphon-based kinetic approach"* (`arXiv:2605.14139v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_14139.meanFieldFPDrift`, `Papers.arxiv_2605_14139.meanFieldFPDiff`,
  `Papers.arxiv_2605_14139.meanFieldOpinionCollision`,
  `Papers.arxiv_2605_14139.integral_D_meanFieldFPOp_eq_zero`,
  `Papers.arxiv_2605_14139.integral_D_mul_meanFieldFPOp_eq` — three-dimensional mean-field
  opinion drift/diffusion identities and zero-flux phase-space moments over `D`.
* `Papers.arxiv_2605_14139.macroOpinionInteraction`,
  `Papers.arxiv_2605_14139.integral_D_kineticSEIRField_eq`,
  `Papers.arxiv_2605_14139.integral_D_mul_kineticSEIRField_eq` — macroscopic opinion interaction
  term and exact zeroth/first opinion-moment phase-space integration of `kineticSEIRField`.
* `Papers.arxiv_2605_14139.hasDerivAt_macroMass_of_kinetic`,
  `Papers.arxiv_2605_14139.hasDerivAt_macroMass_sum`,
  `Papers.arxiv_2605_14139.macroMass_sum_eq_const`,
  `Papers.arxiv_2605_14139.hasDerivAt_macroMeanOpinion` — compartmental mass conservation and
  quotient-rule derivation of the four compartmental mean-opinion ODEs, instantiated on a genuine
  zero-flux equilibrium profile in `macroscopicClosure_witness`.

## Source correspondence

* Appendix (lines 1706--1910): `meanFieldFPDrift`, `meanFieldFPDiff`, `meanFieldFPDrift_eq`,
  `meanFieldFPDiff_eq`, `integral_D_meanFieldFPOp_eq_zero`, `integral_D_mul_meanFieldFPOp_eq`,
  `meanFieldOpinionCollision`, `macroOpinionInteraction`, `macroOpinionInteraction_div`,
  `integral_D_kineticSEIRField_eq`, `integral_D_mul_kineticSEIRField_eq`,
  `hasDerivAt_macroMass_of_kinetic`, `hasDerivAt_macroMass_sum`, `macroMass_sum_eq_const`, and
  `hasDerivAt_macroMeanOpinion_{S,E,I,R}`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2605_14139

private lemma integrableOn_snd_mul {G : ℝ × ℝ → ℝ}
    (hG : IntegrableOn G (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :
    IntegrableOn (fun q : ℝ × ℝ ↦ q.2 * G q) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  refine Integrable.mono hG
    (continuous_snd.aestronglyMeasurable.mul hG.aestronglyMeasurable) ?_
  have hmeas : MeasurableSet (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  filter_upwards [ae_restrict_mem hmeas] with q hq
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hq.2)

private lemma integrableOn_one_sub_snd_mul {G : ℝ × ℝ → ℝ}
    (hG : IntegrableOn G (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :
    IntegrableOn (fun q : ℝ × ℝ ↦ (1 - q.2) * G q)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  refine Integrable.mono (hG.const_mul 2)
    ((continuous_const.sub continuous_snd).aestronglyMeasurable.mul hG.aestronglyMeasurable) ?_
  have hmeas : MeasurableSet (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  filter_upwards [ae_restrict_mem hmeas] with q hq
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1w : |1 - q.2| ≤ 2 := abs_le.mpr ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
  exact mul_le_mul_of_nonneg_right h1w (abs_nonneg _)

/-! ### Section 4: Mean-Field Opinion Moments and Kinetic-to-Macroscopic ODE Closure -/

/-- Mean-field opinion drift coefficient
`\mathcal P[f_H](w) = \overline B \int_D (w_* - w) f_H(z_*, y, w_*) dz_* dy dw_*`
under constant compromise kernel `P ≡ 1` and graphon average `\overline B`. -/
noncomputable def meanFieldFPDrift (Bbar : ℝ) (fH : ℝ → ℝ → ℝ → ℝ) (w : ℝ) : ℝ :=
  Bbar * ∫ p in D, (p.2.2 - w) * fH p.1 p.2.1 p.2.2

/-- Unfolding lemma for `meanFieldFPDrift`. -/
theorem meanFieldFPDrift_def (Bbar : ℝ) (fH : ℝ → ℝ → ℝ → ℝ) (w : ℝ) :
    meanFieldFPDrift Bbar fH w = Bbar * ∫ p in D, (p.2.2 - w) * fH p.1 p.2.1 p.2.2 := by
  rfl

/-- Mean-field opinion diffusion intensity
`\mathcal L[f_H] = \overline B \int_D f_H(z_*, y, w_*) dz_* dy dw_*`
under graphon average `\overline B`. -/
noncomputable def meanFieldFPDiff (Bbar : ℝ) (fH : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  Bbar * ∫ p in D, fH p.1 p.2.1 p.2.2

/-- Unfolding lemma for `meanFieldFPDiff`. -/
theorem meanFieldFPDiff_def (Bbar : ℝ) (fH : ℝ → ℝ → ℝ → ℝ) :
    meanFieldFPDiff Bbar fH = Bbar * ∫ p in D, fH p.1 p.2.1 p.2.2 := by
  rfl

/-- Identification of the mean-field opinion diffusion intensity with `\overline B \rho_H`. -/
theorem meanFieldFPDiff_eq (Bbar : ℝ) (fH : ℝ → ℝ → ℝ → ℝ) :
    meanFieldFPDiff Bbar fH = Bbar * macroMass fH := by
  rw [meanFieldFPDiff_def, macroMass_def]

private lemma integrableOn_Ioi_of_integral_ne_zero {f : ℝ → ℝ}
    (hf : ∫ z in Ioi (0 : ℝ), f z ≠ 0) :
    IntegrableOn f (Ioi (0 : ℝ)) := by
  by_contra h
  exact hf (integral_undef h)

private lemma integrableOn_D_mul {f : ℝ → ℝ} {G : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f (Ioi (0 : ℝ)))
    (hG : IntegrableOn G (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :
    IntegrableOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 * G p.2) D := by
  have hvol : (volume : Measure (ℝ × ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ)) :=
    Measure.volume_eq_prod ℝ (ℝ × ℝ)
  have hprod : Integrable (fun p : ℝ × ℝ × ℝ ↦ f p.1 * G p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod
        (volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) :=
    hf.mul_prod hG
  rw [IntegrableOn, D_def, hvol, ← Measure.prod_restrict]
  exact hprod

private lemma integrableOn_D_opinion_mul {F : ℝ × ℝ × ℝ → ℝ}
    (hF : IntegrableOn F D) :
    IntegrableOn (fun p : ℝ × ℝ × ℝ ↦ p.2.2 * F p) D := by
  have hmeas : MeasurableSet D :=
    measurableSet_Ioi.prod (measurableSet_Icc.prod measurableSet_Icc)
  refine Integrable.mono hF
    ((continuous_snd.comp continuous_snd).aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hmeas] with p hp
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hp.2.2)

/-- Exact evaluation `meanFieldFPDrift Bbar fH w = Bbar * macroMass fH * (macroMeanOpinion fH - w)`
for any integrable compartment density `f_H` on `D` with nonzero mass. -/
theorem meanFieldFPDrift_eq (Bbar : ℝ) (fH : ℝ → ℝ → ℝ → ℝ) (w : ℝ)
    (hfH : IntegrableOn (fun p : ℝ × ℝ × ℝ ↦ fH p.1 p.2.1 p.2.2) D)
    (hmassH : macroMass fH ≠ 0) :
    meanFieldFPDrift Bbar fH w = Bbar * macroMass fH * (macroMeanOpinion fH - w) := by
  rw [meanFieldFPDrift_def]
  have hfn : (fun p : ℝ × ℝ × ℝ ↦ (p.2.2 - w) * fH p.1 p.2.1 p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦ p.2.2 * fH p.1 p.2.1 p.2.2 - w * fH p.1 p.2.1 p.2.2 := by
    ext p
    ring
  rw [hfn, integral_sub (integrableOn_D_opinion_mul hfH) (hfH.const_mul w), integral_const_mul,
    ← macroOpinionMoment_def, ← macroMass_def, macroMeanOpinion_def]
  field_simp [hmassH]

/-- Scaling the target density by a constant scales `opinionFPFlux` linearly. -/
theorem opinionFPFlux_const_mul (αJH σJH c : ℝ) (drift diff D_op fJ : ℝ → ℝ) (w : ℝ) :
    opinionFPFlux αJH σJH drift diff D_op (fun u ↦ c * fJ u) w =
      c * opinionFPFlux αJH σJH drift diff D_op fJ w := by
  rw [opinionFPFlux_def, opinionFPFlux_def]
  have hfn : (fun u ↦ diff u * D_op u ^ 2 * (c * fJ u)) =
      fun u ↦ c * (diff u * D_op u ^ 2 * fJ u) := by
    ext u
    ring
  rw [hfn, deriv_const_mul_field]
  ring

/-- Scaling the target density by a constant scales `opinionFPOp` linearly. -/
theorem opinionFPOp_const_mul (αJH σJH c : ℝ) (drift diff D_op fJ : ℝ → ℝ) (w : ℝ) :
    opinionFPOp αJH σJH drift diff D_op (fun u ↦ c * fJ u) w =
      c * opinionFPOp αJH σJH drift diff D_op fJ w := by
  rw [opinionFPOp_def, opinionFPOp_def]
  have hfn : opinionFPFlux αJH σJH drift diff D_op (fun u ↦ c * fJ u) =
      fun u ↦ c * opinionFPFlux αJH σJH drift diff D_op fJ u := by
    ext u
    exact opinionFPFlux_const_mul αJH σJH c drift diff D_op fJ u
  rw [hfn, deriv_const_mul_field]

private lemma slice_integrableOn_and_setIntegral_Icc_prod {F : ℝ × ℝ → ℝ}
    (hF : IntegrableOn F (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :
    (∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
      IntegrableOn (fun w ↦ F (x, w)) (Icc (-1 : ℝ) 1)) ∧
    (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F q =
      ∫ x in Icc (0 : ℝ) 1, ∫ w in Icc (-1 : ℝ) 1, F (x, w)) := by
  have hvol : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) :=
    Measure.volume_eq_prod ℝ ℝ
  have hF_prod : IntegrableOn F (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (volume.prod volume) := by
    rwa [← hvol]
  have hF_rest : Integrable F
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
    rwa [Measure.prod_restrict]
  refine ⟨((integrable_prod_iff hF_rest.aestronglyMeasurable).mp hF_rest).1, ?_⟩
  have hsp := setIntegral_prod F hF_prod
  rwa [← hvol] at hsp

/-- Under contact factorization `f_J(z, x, w) = f_z(z) g_J(x, w)` and zero-flux boundary
conditions at `w = ±1`, integrating the mean-field opinion Fokker--Planck operator over `D`
vanishes identically. -/
theorem integral_D_meanFieldFPOp_eq_zero
    (αJH σJH Bbar : ℝ) (D_op fz : ℝ → ℝ) (gJ : ℝ → ℝ → ℝ) (fJ fH : ℝ → ℝ → ℝ → ℝ)
    (hfJ : ∀ z x w, fJ z x w = fz z * gJ x w)
    (hOpInt : IntegrableOn (fun q : ℝ × ℝ ↦
      opinionFPOp αJH σJH (meanFieldFPDrift Bbar fH)
        (fun _ ↦ meanFieldFPDiff Bbar fH) D_op (gJ q.1) q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hFluxCont : ∀ x ∈ Icc (0 : ℝ) 1,
      ContinuousOn (opinionFPFlux αJH σJH (meanFieldFPDrift Bbar fH)
        (fun _ ↦ meanFieldFPDiff Bbar fH) D_op (gJ x)) (Icc (-1 : ℝ) 1))
    (hFluxDiff : ∀ x ∈ Icc (0 : ℝ) 1,
      DifferentiableOn ℝ (opinionFPFlux αJH σJH (meanFieldFPDrift Bbar fH)
        (fun _ ↦ meanFieldFPDiff Bbar fH) D_op (gJ x)) (Ioo (-1 : ℝ) 1))
    (hFluxNeg : ∀ x ∈ Icc (0 : ℝ) 1,
      opinionFPFlux αJH σJH (meanFieldFPDrift Bbar fH)
        (fun _ ↦ meanFieldFPDiff Bbar fH) D_op (gJ x) (-1) = 0)
    (hFluxPos : ∀ x ∈ Icc (0 : ℝ) 1,
      opinionFPFlux αJH σJH (meanFieldFPDrift Bbar fH)
        (fun _ ↦ meanFieldFPDiff Bbar fH) D_op (gJ x) 1 = 0) :
    ∫ p in D, opinionFPOp αJH σJH (meanFieldFPDrift Bbar fH)
      (fun _ ↦ meanFieldFPDiff Bbar fH) D_op (fJ p.1 p.2.1) p.2.2 = 0 := by
  set drift : ℝ → ℝ := meanFieldFPDrift Bbar fH
  set diff : ℝ → ℝ := fun _ ↦ meanFieldFPDiff Bbar fH
  have hfn : (fun p : ℝ × ℝ × ℝ ↦ opinionFPOp αJH σJH drift diff D_op (fJ p.1 p.2.1) p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦ fz p.1 * opinionFPOp αJH σJH drift diff D_op (gJ p.2.1) p.2.2 := by
    ext p
    have hfJp : fJ p.1 p.2.1 = fun u ↦ fz p.1 * gJ p.2.1 u := funext (hfJ p.1 p.2.1)
    rw [hfJp, opinionFPOp_const_mul]
  rw [hfn, D_def, setIntegral_Ioi_prod_mul fz
    (fun x w ↦ opinionFPOp αJH σJH drift diff D_op (gJ x) w)]
  obtain ⟨hSlice, hFubini⟩ := slice_integrableOn_and_setIntegral_Icc_prod hOpInt
  rw [hFubini]
  have hx_zero : ∫ x in Icc (0 : ℝ) 1,
      (∫ w in Icc (-1 : ℝ) 1, opinionFPOp αJH σJH drift diff D_op (gJ x) w) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hSlice] with x hx_mem hx_int
    have hle : (-1 : ℝ) ≤ 1 := by norm_num
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    refine integral_opinionFPOp_eq_zero αJH σJH drift diff D_op (gJ x)
      (hFluxCont x hx_mem) (hFluxDiff x hx_mem) ?_ (hFluxNeg x hx_mem) (hFluxPos x hx_mem)
    exact (by rwa [uIcc_of_le hle] : IntegrableOn _ (uIcc (-1 : ℝ) 1)).intervalIntegrable
  rw [hx_zero, mul_zero]

/-- First opinion moment of the mean-field Fokker--Planck operator over `D`: under contact
factorization `f_J(z, x, w) = f_z(z) g_J(x, w)` with `\int_0^\infty f_z(z) dz = 1`, zero-flux
boundary conditions at `w = ±1`, and `D_op (-1) = D_op 1 = 0`, integrating
`w * opinionFPOp ...` over `D` yields `\alpha_{JH} \overline B \rho_J \rho_H (m_H - m_J)`. -/
theorem integral_D_mul_meanFieldFPOp_eq
    (αJH σJH Bbar : ℝ) (D_op fz : ℝ → ℝ) (gJ : ℝ → ℝ → ℝ) (fJ fH : ℝ → ℝ → ℝ → ℝ)
    (hfJ : ∀ z x w, fJ z x w = fz z * gJ x w)
    (hfz_mass : ∫ z in Ioi (0 : ℝ), fz z = 1)
    (hgJ_int : IntegrableOn (fun q : ℝ × ℝ ↦ gJ q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hfH_int : IntegrableOn (fun p : ℝ × ℝ × ℝ ↦ fH p.1 p.2.1 p.2.2) D)
    (hmassJ : macroMass fJ ≠ 0) (hmassH : macroMass fH ≠ 0)
    (hOpInt : IntegrableOn (fun q : ℝ × ℝ ↦
      opinionFPOp αJH σJH (meanFieldFPDrift Bbar fH)
        (fun _ ↦ meanFieldFPDiff Bbar fH) D_op (gJ q.1) q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hFluxCont : ∀ x ∈ Icc (0 : ℝ) 1,
      ContinuousOn (opinionFPFlux αJH σJH (meanFieldFPDrift Bbar fH)
        (fun _ ↦ meanFieldFPDiff Bbar fH) D_op (gJ x)) (Icc (-1 : ℝ) 1))
    (hFluxDiff : ∀ x ∈ Icc (0 : ℝ) 1,
      DifferentiableOn ℝ (opinionFPFlux αJH σJH (meanFieldFPDrift Bbar fH)
        (fun _ ↦ meanFieldFPDiff Bbar fH) D_op (gJ x)) (Ioo (-1 : ℝ) 1))
    (hDiffCont : ∀ x ∈ Icc (0 : ℝ) 1,
      ContinuousOn (fun w ↦ meanFieldFPDiff Bbar fH * D_op w ^ 2 * gJ x w) (Icc (-1 : ℝ) 1))
    (hDiffDiff : ∀ x ∈ Icc (0 : ℝ) 1,
      DifferentiableOn ℝ (fun w ↦ meanFieldFPDiff Bbar fH * D_op w ^ 2 * gJ x w)
        (Ioo (-1 : ℝ) 1))
    (hDiffDerivInt : ∀ x ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (deriv (fun w ↦ meanFieldFPDiff Bbar fH * D_op w ^ 2 * gJ x w))
        volume (-1 : ℝ) 1)
    (hFluxNeg : ∀ x ∈ Icc (0 : ℝ) 1,
      opinionFPFlux αJH σJH (meanFieldFPDrift Bbar fH)
        (fun _ ↦ meanFieldFPDiff Bbar fH) D_op (gJ x) (-1) = 0)
    (hFluxPos : ∀ x ∈ Icc (0 : ℝ) 1,
      opinionFPFlux αJH σJH (meanFieldFPDrift Bbar fH)
        (fun _ ↦ meanFieldFPDiff Bbar fH) D_op (gJ x) 1 = 0)
    (hDNeg : D_op (-1) = 0) (hDPos : D_op 1 = 0) :
    ∫ p in D, p.2.2 * opinionFPOp αJH σJH (meanFieldFPDrift Bbar fH)
      (fun _ ↦ meanFieldFPDiff Bbar fH) D_op (fJ p.1 p.2.1) p.2.2 =
      αJH * Bbar * macroMass fJ * macroMass fH * (macroMeanOpinion fH - macroMeanOpinion fJ) := by
  set drift : ℝ → ℝ := meanFieldFPDrift Bbar fH
  set diff : ℝ → ℝ := fun _ ↦ meanFieldFPDiff Bbar fH
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hdrift_eq : drift = fun w ↦ Bbar * macroMass fH * (macroMeanOpinion fH - w) :=
    funext fun w ↦ meanFieldFPDrift_eq Bbar fH w hfH_int hmassH
  have hdrift_cont : Continuous drift := by
    rw [hdrift_eq]
    fun_prop
  have hfn : (fun p : ℝ × ℝ × ℝ ↦
      p.2.2 * opinionFPOp αJH σJH drift diff D_op (fJ p.1 p.2.1) p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦
        fz p.1 * (p.2.2 * opinionFPOp αJH σJH drift diff D_op (gJ p.2.1) p.2.2) := by
    ext p
    have hfJp : fJ p.1 p.2.1 = fun u ↦ fz p.1 * gJ p.2.1 u := funext (hfJ p.1 p.2.1)
    rw [hfJp, opinionFPOp_const_mul]
    ring
  rw [hfn, D_def, setIntegral_Ioi_prod_mul fz
    (fun x w ↦ w * opinionFPOp αJH σJH drift diff D_op (gJ x) w), hfz_mass, one_mul]
  obtain ⟨hOpSlice, _⟩ := slice_integrableOn_and_setIntegral_Icc_prod hOpInt
  obtain ⟨hgSlice, _⟩ := slice_integrableOn_and_setIntegral_Icc_prod hgJ_int
  obtain ⟨_, hMulFubini⟩ :=
    slice_integrableOn_and_setIntegral_Icc_prod (integrableOn_snd_mul hOpInt)
  let F_drift : ℝ × ℝ → ℝ := fun q ↦ drift q.2 * gJ q.1 q.2
  have hF_drift_eq : F_drift = fun q ↦
      (Bbar * macroMass fH * macroMeanOpinion fH) * gJ q.1 q.2 -
        (Bbar * macroMass fH) * (q.2 * gJ q.1 q.2) := by
    ext q
    simp only [F_drift, hdrift_eq]
    ring
  have hF_drift_int : IntegrableOn F_drift (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    rw [hF_drift_eq]
    exact (hgJ_int.const_mul _).sub ((integrableOn_snd_mul hgJ_int).const_mul _)
  obtain ⟨_, hDriftFubini⟩ := slice_integrableOn_and_setIntegral_Icc_prod hF_drift_int
  rw [hMulFubini]
  have hx_congr : (∫ x in Icc (0 : ℝ) 1,
      ∫ w in Icc (-1 : ℝ) 1, w * opinionFPOp αJH σJH drift diff D_op (gJ x) w) =
      ∫ x in Icc (0 : ℝ) 1, αJH * ∫ w in Icc (-1 : ℝ) 1, drift w * gJ x w := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hOpSlice, hgSlice] with x hx_mem hx_op hx_g
    have hx_op_ivl : IntervalIntegrable (opinionFPOp αJH σJH drift diff D_op (gJ x))
        volume (-1 : ℝ) 1 :=
      (by rw [uIcc_of_le hle]; exact hx_op :
        IntegrableOn _ (uIcc (-1 : ℝ) 1)).intervalIntegrable
    have hx_g_ivl : IntervalIntegrable (gJ x) volume (-1 : ℝ) 1 :=
      (by rw [uIcc_of_le hle]; exact hx_g :
        IntegrableOn _ (uIcc (-1 : ℝ) 1)).intervalIntegrable
    have hx_drift_ivl : IntervalIntegrable (fun w ↦ drift w * gJ x w) volume (-1 : ℝ) 1 :=
      hx_g_ivl.continuousOn_mul hdrift_cont.continuousOn
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    exact integral_mul_opinionFPOp_eq αJH σJH drift diff D_op (gJ x)
      (hFluxCont x hx_mem) (hFluxDiff x hx_mem) hx_op_ivl
      (hDiffCont x hx_mem) (hDiffDiff x hx_mem) (hDiffDerivInt x hx_mem) hx_drift_ivl
      (hFluxNeg x hx_mem) (hFluxPos x hx_mem) hDNeg hDPos
  have hfJ_eq : fJ = fun z x w ↦ fz z * gJ x w := funext fun z ↦ funext fun x ↦ funext (hfJ z x)
  have hmassJ_eq : macroMass fJ = ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, gJ q.1 q.2 := by
    rw [hfJ_eq, macroMass_factorized fz gJ hfz_mass]
  have hmom1J_eq : macroOpinionMoment fJ =
      ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.2 * gJ q.1 q.2 := by
    rw [hfJ_eq, macroOpinionMoment_factorized fz gJ hfz_mass]
  rw [hx_congr, integral_const_mul, ← hDriftFubini, hF_drift_eq,
    integral_sub (hgJ_int.const_mul _) ((integrableOn_snd_mul hgJ_int).const_mul _),
    integral_const_mul, integral_const_mul, ← hmassJ_eq, ← hmom1J_eq,
    macroMeanOpinion_def, macroMeanOpinion_def]
  field_simp [hmassJ, hmassH]

/-- Compartmental mean-field opinion Fokker--Planck collision operator
`\mathcal Q(f_J, f_H)(z, x, w)` under constant compromise kernel and graphon average
`\overline B`. -/
noncomputable def meanFieldOpinionCollision
    (α σ : Compartment → Compartment → ℝ) (Bbar : ℝ) (D_op : ℝ → ℝ)
    (f : Compartment → ℝ → ℝ → ℝ → ℝ) (J H : Compartment) (z x w : ℝ) : ℝ :=
  opinionFPOp (α J H) (σ J H) (meanFieldFPDrift Bbar (f H))
    (fun _ ↦ meanFieldFPDiff Bbar (f H)) D_op (f J z x) w

/-- Unfolding lemma for `meanFieldOpinionCollision`. -/
theorem meanFieldOpinionCollision_def
    (α σ : Compartment → Compartment → ℝ) (Bbar : ℝ) (D_op : ℝ → ℝ)
    (f : Compartment → ℝ → ℝ → ℝ → ℝ) (J H : Compartment) (z x w : ℝ) :
    meanFieldOpinionCollision α σ Bbar D_op f J H z x w =
      opinionFPOp (α J H) (σ J H) (meanFieldFPDrift Bbar (f H))
        (fun _ ↦ meanFieldFPDiff Bbar (f H)) D_op (f J z x) w := by
  rfl

/-- Macroscopic opinion interaction term
`\mathcal G_J = (\overline B / \tau) \sum_{H \in \mathcal C} \alpha_{JH} \rho_J \rho_H
  (m_H - m_J)`. -/
noncomputable def macroOpinionInteraction (Bbar τ : ℝ) (α : Compartment → Compartment → ℝ)
    (ρ m : Compartment → ℝ) (J : Compartment) : ℝ :=
  (Bbar / τ) * ∑ H : Compartment, α J H * ρ J * ρ H * (m H - m J)

/-- Unfolding lemma for `macroOpinionInteraction`. -/
theorem macroOpinionInteraction_def (Bbar τ : ℝ) (α : Compartment → Compartment → ℝ)
    (ρ m : Compartment → ℝ) (J : Compartment) :
    macroOpinionInteraction Bbar τ α ρ m J =
      (Bbar / τ) * ∑ H : Compartment, α J H * ρ J * ρ H * (m H - m J) := by
  rfl

/-- Dividing `macroOpinionInteraction` by `ρ J` when `ρ J ≠ 0` yields the mean-opinion drift
`(\overline B / \tau) \sum_{H \in \mathcal C} \alpha_{JH} \rho_H (m_H - m_J)`. -/
theorem macroOpinionInteraction_div (Bbar τ : ℝ) (α : Compartment → Compartment → ℝ)
    (ρ m : Compartment → ℝ) (J : Compartment) (hρ : ρ J ≠ 0) :
    macroOpinionInteraction Bbar τ α ρ m J / ρ J =
      (Bbar / τ) * ∑ H : Compartment, α J H * ρ H * (m H - m J) := by
  rw [macroOpinionInteraction_def]
  have hsum : (∑ H : Compartment, α J H * ρ J * ρ H * (m H - m J)) =
       ρ J * ∑ H : Compartment, α J H * ρ H * (m H - m J) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    ring
  rw [hsum]
  field_simp [hρ]

private lemma integrableOn_D_meanFieldOpinionCollision
    (α σ : Compartment → Compartment → ℝ) (Bbar : ℝ) (D_op fz : ℝ → ℝ)
    (g : Compartment → ℝ → ℝ → ℝ) (f : Compartment → ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ J z x w, f J z x w = fz z * g J x w)
    (hfz_int : IntegrableOn fz (Ioi (0 : ℝ)))
    (J H : Compartment)
    (hOpInt : IntegrableOn (fun q : ℝ × ℝ ↦
      opinionFPOp (α J H) (σ J H) (meanFieldFPDrift Bbar (f H))
        (fun _ ↦ meanFieldFPDiff Bbar (f H)) D_op (g J q.1) q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :
    IntegrableOn (fun p : ℝ × ℝ × ℝ ↦
      meanFieldOpinionCollision α σ Bbar D_op f J H p.1 p.2.1 p.2.2) D := by
  have hfn : (fun p : ℝ × ℝ × ℝ ↦
      meanFieldOpinionCollision α σ Bbar D_op f J H p.1 p.2.1 p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦ fz p.1 * opinionFPOp (α J H) (σ J H)
        (meanFieldFPDrift Bbar (f H)) (fun _ ↦ meanFieldFPDiff Bbar (f H))
        D_op (g J p.2.1) p.2.2 := by
    ext p
    have hfJp : f J p.1 p.2.1 = fun u ↦ fz p.1 * g J p.2.1 u := funext (hf J p.1 p.2.1)
    rw [meanFieldOpinionCollision_def, hfJp, opinionFPOp_const_mul]
  rw [hfn]
  exact integrableOn_D_mul hfz_int hOpInt

private lemma integrableOn_D_sub {F G : ℝ × ℝ × ℝ → ℝ}
    (hF : IntegrableOn F D) (hG : IntegrableOn G D) :
    IntegrableOn (fun p ↦ F p - G p) D := by
  simp_rw [sub_eq_add_neg]
  exact Integrable.fun_add hF hG.fun_neg

private lemma integrableOn_D_sum_compartment (G : Compartment → ℝ × ℝ × ℝ → ℝ)
    (hG : ∀ H : Compartment, IntegrableOn (G H) D) :
    IntegrableOn (fun p ↦ ∑ H : Compartment, G H p) D := by
  simp_rw [sum_compartment]
  exact Integrable.fun_add (Integrable.fun_add (Integrable.fun_add (hG .S) (hG .E)) (hG .I))
    (hG .R)

private lemma integral_D_sum_compartment (G : Compartment → ℝ × ℝ × ℝ → ℝ)
    (hG : ∀ H : Compartment, IntegrableOn (G H) D) :
    (∫ p in D, ∑ H : Compartment, G H p) = ∑ H : Compartment, ∫ p in D, G H p := by
  simp_rw [sum_compartment]
  have hSE : IntegrableOn (fun p ↦ G .S p + G .E p) D := Integrable.fun_add (hG .S) (hG .E)
  have hSEI : IntegrableOn (fun p ↦ G .S p + G .E p + G .I p) D := Integrable.fun_add hSE (hG .I)
  rw [integral_add hSEI (hG .R), integral_add hSE (hG .I), integral_add (hG .S) (hG .E)]

private lemma integrableOn_D_opinionStepField
    (α σ : Compartment → Compartment → ℝ) (Bbar τ : ℝ) (D_op fz : ℝ → ℝ)
    (g : Compartment → ℝ → ℝ → ℝ) (f : Compartment → ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ J z x w, f J z x w = fz z * g J x w)
    (hfz_int : IntegrableOn fz (Ioi (0 : ℝ)))
    (J : Compartment)
    (hOpInt : ∀ H : Compartment, IntegrableOn (fun q : ℝ × ℝ ↦
      opinionFPOp (α J H) (σ J H) (meanFieldFPDrift Bbar (f H))
        (fun _ ↦ meanFieldFPDiff Bbar (f H)) D_op (g J q.1) q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :
    IntegrableOn (fun p : ℝ × ℝ × ℝ ↦
      opinionStepField τ (meanFieldOpinionCollision α σ Bbar D_op f) J p.1 p.2.1 p.2.2) D := by
  simp_rw [opinionStepField_def]
  have hsum : IntegrableOn (fun p : ℝ × ℝ × ℝ ↦
      ∑ H : Compartment, meanFieldOpinionCollision α σ Bbar D_op f J H p.1 p.2.1 p.2.2) D :=
    integrableOn_D_sum_compartment _ fun H ↦
      integrableOn_D_meanFieldOpinionCollision α σ Bbar D_op fz g f hf hfz_int J H (hOpInt H)
  exact hsum.const_mul (1 / τ)

private lemma integral_D_opinionStepField_eq_zero
    (α σ : Compartment → Compartment → ℝ) (Bbar τ : ℝ) (D_op fz : ℝ → ℝ)
    (g : Compartment → ℝ → ℝ → ℝ) (f : Compartment → ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ J z x w, f J z x w = fz z * g J x w)
    (hfz_int : IntegrableOn fz (Ioi (0 : ℝ)))
    (J : Compartment)
    (hOpInt : ∀ H : Compartment, IntegrableOn (fun q : ℝ × ℝ ↦
      opinionFPOp (α J H) (σ J H) (meanFieldFPDrift Bbar (f H))
        (fun _ ↦ meanFieldFPDiff Bbar (f H)) D_op (g J q.1) q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hFluxCont : ∀ H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      ContinuousOn (opinionFPFlux (α J H) (σ J H) (meanFieldFPDrift Bbar (f H))
        (fun _ ↦ meanFieldFPDiff Bbar (f H)) D_op (g J x)) (Icc (-1 : ℝ) 1))
    (hFluxDiff : ∀ H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      DifferentiableOn ℝ (opinionFPFlux (α J H) (σ J H) (meanFieldFPDrift Bbar (f H))
        (fun _ ↦ meanFieldFPDiff Bbar (f H)) D_op (g J x)) (Ioo (-1 : ℝ) 1))
    (hFluxNeg : ∀ H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      opinionFPFlux (α J H) (σ J H) (meanFieldFPDrift Bbar (f H))
        (fun _ ↦ meanFieldFPDiff Bbar (f H)) D_op (g J x) (-1) = 0)
    (hFluxPos : ∀ H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      opinionFPFlux (α J H) (σ J H) (meanFieldFPDrift Bbar (f H))
        (fun _ ↦ meanFieldFPDiff Bbar (f H)) D_op (g J x) 1 = 0) :
    ∫ p in D, opinionStepField τ (meanFieldOpinionCollision α σ Bbar D_op f)
      J p.1 p.2.1 p.2.2 = 0 := by
  simp_rw [opinionStepField_def]
  rw [integral_const_mul, integral_D_sum_compartment _ fun H ↦
    integrableOn_D_meanFieldOpinionCollision α σ Bbar D_op fz g f hf hfz_int J H (hOpInt H)]
  have hzero : ∀ H ∈ (Finset.univ : Finset Compartment),
      (∫ p in D, meanFieldOpinionCollision α σ Bbar D_op f J H p.1 p.2.1 p.2.2) = 0 := by
    intro H _
    exact integral_D_meanFieldFPOp_eq_zero (α J H) (σ J H) Bbar D_op fz (g J) (f J) (f H)
      (hf J) (hOpInt H) (hFluxCont H) (hFluxDiff H) (hFluxNeg H) (hFluxPos H)
  rw [Finset.sum_eq_zero hzero, mul_zero]

/-- Exact phase-space integration of the coupled kinetic SEIR field over `D`: under contact
equilibrium `f_J(z, x, w) = f_z(z) g_J(x, w)`, linear transmission kernel, and zero-flux
boundary conditions in `w`, the opinion operator contributes zero mass and the compartmental
integrals match the macroscopic SEIR right-hand sides. -/
theorem integral_D_kineticSEIRField_eq
    (α σ : Compartment → Compartment → ℝ) (β zBar Λ σE γ Bbar τ : ℝ)
    (D_op fz : ℝ → ℝ) (g : Compartment → ℝ → ℝ → ℝ) (f : Compartment → ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ J z x w, f J z x w = fz z * g J x w)
    (hfz_mass : ∫ z in Ioi (0 : ℝ), fz z = 1)
    (hfz_mean : ∫ z in Ioi (0 : ℝ), z * fz z = zBar)
    (hzBar : zBar ≠ 0)
    (hg_int : ∀ J : Compartment,
      IntegrableOn (fun q : ℝ × ℝ ↦ g J q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hΛ : Λ = (β / 4) * zBar ^ 2)
    (hmassS : macroMass (f .S) ≠ 0) (hmassI : macroMass (f .I) ≠ 0)
    (hOpInt : ∀ J H : Compartment, IntegrableOn (fun q : ℝ × ℝ ↦
      opinionFPOp (α J H) (σ J H) (meanFieldFPDrift Bbar (f H))
        (fun _ ↦ meanFieldFPDiff Bbar (f H)) D_op (g J q.1) q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hFluxCont : ∀ J H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      ContinuousOn (opinionFPFlux (α J H) (σ J H) (meanFieldFPDrift Bbar (f H))
        (fun _ ↦ meanFieldFPDiff Bbar (f H)) D_op (g J x)) (Icc (-1 : ℝ) 1))
    (hFluxDiff : ∀ J H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      DifferentiableOn ℝ (opinionFPFlux (α J H) (σ J H) (meanFieldFPDrift Bbar (f H))
        (fun _ ↦ meanFieldFPDiff Bbar (f H)) D_op (g J x)) (Ioo (-1 : ℝ) 1))
    (hFluxNeg : ∀ J H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      opinionFPFlux (α J H) (σ J H) (meanFieldFPDrift Bbar (f H))
        (fun _ ↦ meanFieldFPDiff Bbar (f H)) D_op (g J x) (-1) = 0)
    (hFluxPos : ∀ J H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      opinionFPFlux (α J H) (σ J H) (meanFieldFPDrift Bbar (f H))
        (fun _ ↦ meanFieldFPDiff Bbar (f H)) D_op (g J x) 1 = 0) :
    let Q := meanFieldOpinionCollision α σ Bbar D_op f
    (∫ p in D, kineticSEIRField (transmissionKernel β 1 1 1) σE γ τ Q f .S p.1 p.2.1 p.2.2 =
      -Λ * macroMass (f .S) * macroMass (f .I) *
        (1 - macroMeanOpinion (f .S)) * (1 - macroMeanOpinion (f .I))) ∧
    (∫ p in D, kineticSEIRField (transmissionKernel β 1 1 1) σE γ τ Q f .E p.1 p.2.1 p.2.2 =
      Λ * macroMass (f .S) * macroMass (f .I) *
        (1 - macroMeanOpinion (f .S)) * (1 - macroMeanOpinion (f .I)) -
        σE * macroMass (f .E)) ∧
    (∫ p in D, kineticSEIRField (transmissionKernel β 1 1 1) σE γ τ Q f .I p.1 p.2.1 p.2.2 =
      σE * macroMass (f .E) - γ * macroMass (f .I)) ∧
    (∫ p in D, kineticSEIRField (transmissionKernel β 1 1 1) σE γ τ Q f .R p.1 p.2.1 p.2.2 =
      γ * macroMass (f .I)) := by
  intro Q
  have hfz_int : IntegrableOn fz (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_of_integral_ne_zero (by rw [hfz_mass]; exact one_ne_zero)
  have hz_int : IntegrableOn (fun z ↦ z * fz z) (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_of_integral_ne_zero (by rwa [hfz_mean])
  have hf_int : ∀ J : Compartment, IntegrableOn (fun p : ℝ × ℝ × ℝ ↦ f J p.1 p.2.1 p.2.2) D := by
    intro J
    have hfn : (fun p : ℝ × ℝ × ℝ ↦ f J p.1 p.2.1 p.2.2) =
        fun p : ℝ × ℝ × ℝ ↦ fz p.1 * g J p.2.1 p.2.2 := funext fun p ↦ hf J p.1 p.2.1 p.2.2
    rw [hfn]
    exact integrableOn_D_mul hfz_int (hg_int J)
  have hInc_int : IntegrableOn (fun p : ℝ × ℝ × ℝ ↦
      localIncidence (transmissionKernel β 1 1 1) (f .I) (f .S) p.1 p.2.1 p.2.2) D := by
    have hfn : (fun p : ℝ × ℝ × ℝ ↦
        localIncidence (transmissionKernel β 1 1 1) (f .I) (f .S) p.1 p.2.1 p.2.2) =
        fun p : ℝ × ℝ × ℝ ↦ ((β / 4) * zBar *
          (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (1 - q.2) * g .I q.1 q.2)) *
          ((p.1 * fz p.1) * ((1 - p.2.2) * g .S p.2.1 p.2.2)) := by
      ext p
      exact localIncidence_factorized_eval (transmissionKernel β 1 1 1) (f .S) (f .I)
        fz (g .S) (g .I) β zBar (transmissionKernel_linear β) (hf .S) (hf .I) hfz_mean
        (hg_int .I) p.1 p.2.1 p.2.2
    rw [hfn]
    exact (integrableOn_D_mul hz_int (integrableOn_one_sub_snd_mul (hg_int .S))).const_mul _
  have hQ_int : ∀ J : Compartment,
      IntegrableOn (fun p : ℝ × ℝ × ℝ ↦ opinionStepField τ Q J p.1 p.2.1 p.2.2) D :=
    fun J ↦ integrableOn_D_opinionStepField α σ Bbar τ D_op fz g f hf hfz_int J (hOpInt J)
  have hQ_zero : ∀ J : Compartment,
      (∫ p in D, opinionStepField τ Q J p.1 p.2.1 p.2.2) = 0 :=
    fun J ↦ integral_D_opinionStepField_eq_zero α σ Bbar τ D_op fz g f hf hfz_int J
      (hOpInt J) (hFluxCont J) (hFluxDiff J) (hFluxNeg J) (hFluxPos J)
  have hInc_eq := totalIncidence_eq (transmissionKernel β 1 1 1) (f .S) (f .I)
    fz (g .S) (g .I) β zBar Λ (transmissionKernel_linear β) (hf .S) (hf .I)
    hfz_mass hfz_mean (hg_int .S) (hg_int .I) hΛ hmassS hmassI
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [kineticSEIRField_def, epidemicStepField_S]
    rw [integral_add hInc_int.fun_neg (hQ_int .S), integral_neg, hQ_zero .S, add_zero, hInc_eq]
    ring
  · simp_rw [kineticSEIRField_def, epidemicStepField_E]
    rw [integral_add (integrableOn_D_sub hInc_int ((hf_int .E).const_mul σE)) (hQ_int .E),
      integral_sub hInc_int ((hf_int .E).const_mul σE), integral_const_mul,
      hQ_zero .E, add_zero, hInc_eq, ← macroMass_def]
  · simp_rw [kineticSEIRField_def, epidemicStepField_I]
    rw [integral_add (integrableOn_D_sub ((hf_int .E).const_mul σE) ((hf_int .I).const_mul γ))
        (hQ_int .I),
      integral_sub ((hf_int .E).const_mul σE) ((hf_int .I).const_mul γ),
      integral_const_mul, integral_const_mul, hQ_zero .I, add_zero,
      ← macroMass_def, ← macroMass_def]
  · simp_rw [kineticSEIRField_def, epidemicStepField_R]
    rw [integral_add ((hf_int .I).const_mul γ) (hQ_int .R), integral_const_mul,
      hQ_zero .R, add_zero, ← macroMass_def]

/-- Exact opinion-weighted phase-space integration of the coupled kinetic SEIR field over `D`:
multiplying `kineticSEIRField` by `w` and integrating over `D` yields the compartmental first
opinion-moment right-hand sides involving `macroOpinionInteraction` and `q_S`. -/
theorem integral_D_mul_kineticSEIRField_eq
    (α σ : Compartment → Compartment → ℝ) (β zBar Λ σE γ Bbar τ : ℝ)
    (D_op fz : ℝ → ℝ) (g : Compartment → ℝ → ℝ → ℝ) (f : Compartment → ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ J z x w, f J z x w = fz z * g J x w)
    (hfz_mass : ∫ z in Ioi (0 : ℝ), fz z = 1)
    (hfz_mean : ∫ z in Ioi (0 : ℝ), z * fz z = zBar)
    (hzBar : zBar ≠ 0)
    (hg_int : ∀ J : Compartment,
      IntegrableOn (fun q : ℝ × ℝ ↦ g J q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hΛ : Λ = (β / 4) * zBar ^ 2)
    (hmass : ∀ J : Compartment, macroMass (f J) ≠ 0)
    (hOpInt : ∀ J H : Compartment, IntegrableOn (fun q : ℝ × ℝ ↦
      opinionFPOp (α J H) (σ J H) (meanFieldFPDrift Bbar (f H))
        (fun _ ↦ meanFieldFPDiff Bbar (f H)) D_op (g J q.1) q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hFluxCont : ∀ J H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      ContinuousOn (opinionFPFlux (α J H) (σ J H) (meanFieldFPDrift Bbar (f H))
        (fun _ ↦ meanFieldFPDiff Bbar (f H)) D_op (g J x)) (Icc (-1 : ℝ) 1))
    (hFluxDiff : ∀ J H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      DifferentiableOn ℝ (opinionFPFlux (α J H) (σ J H) (meanFieldFPDrift Bbar (f H))
        (fun _ ↦ meanFieldFPDiff Bbar (f H)) D_op (g J x)) (Ioo (-1 : ℝ) 1))
    (hDiffCont : ∀ J H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      ContinuousOn (fun w ↦ meanFieldFPDiff Bbar (f H) * D_op w ^ 2 * g J x w)
        (Icc (-1 : ℝ) 1))
    (hDiffDiff : ∀ J H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      DifferentiableOn ℝ (fun w ↦ meanFieldFPDiff Bbar (f H) * D_op w ^ 2 * g J x w)
        (Ioo (-1 : ℝ) 1))
    (hDiffDerivInt : ∀ J H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (deriv (fun w ↦ meanFieldFPDiff Bbar (f H) * D_op w ^ 2 * g J x w))
        volume (-1 : ℝ) 1)
    (hFluxNeg : ∀ J H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      opinionFPFlux (α J H) (σ J H) (meanFieldFPDrift Bbar (f H))
        (fun _ ↦ meanFieldFPDiff Bbar (f H)) D_op (g J x) (-1) = 0)
    (hFluxPos : ∀ J H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      opinionFPFlux (α J H) (σ J H) (meanFieldFPDrift Bbar (f H))
        (fun _ ↦ meanFieldFPDiff Bbar (f H)) D_op (g J x) 1 = 0)
    (hDNeg : D_op (-1) = 0) (hDPos : D_op 1 = 0) :
    let Q := meanFieldOpinionCollision α σ Bbar D_op f
    let ρ := fun K ↦ macroMass (f K)
    let m := fun K ↦ macroMeanOpinion (f K)
    (∫ p in D, p.2.2 * kineticSEIRField (transmissionKernel β 1 1 1) σE γ τ Q f .S
        p.1 p.2.1 p.2.2 =
      -Λ * ρ .S * ρ .I * (m .S - macroSecondOpinionMoment (f .S)) * (1 - m .I) +
        macroOpinionInteraction Bbar τ α ρ m .S) ∧
    (∫ p in D, p.2.2 * kineticSEIRField (transmissionKernel β 1 1 1) σE γ τ Q f .E
        p.1 p.2.1 p.2.2 =
      Λ * ρ .S * ρ .I * (m .S - macroSecondOpinionMoment (f .S)) * (1 - m .I) -
        σE * macroOpinionMoment (f .E) + macroOpinionInteraction Bbar τ α ρ m .E) ∧
    (∫ p in D, p.2.2 * kineticSEIRField (transmissionKernel β 1 1 1) σE γ τ Q f .I
        p.1 p.2.1 p.2.2 =
      σE * macroOpinionMoment (f .E) - γ * macroOpinionMoment (f .I) +
        macroOpinionInteraction Bbar τ α ρ m .I) ∧
    (∫ p in D, p.2.2 * kineticSEIRField (transmissionKernel β 1 1 1) σE γ τ Q f .R
        p.1 p.2.1 p.2.2 =
      γ * macroOpinionMoment (f .I) + macroOpinionInteraction Bbar τ α ρ m .R) := by
  intro Q ρ m
  have hfz_int : IntegrableOn fz (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_of_integral_ne_zero (by rw [hfz_mass]; exact one_ne_zero)
  have hz_int : IntegrableOn (fun z ↦ z * fz z) (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_of_integral_ne_zero (by rwa [hfz_mean])
  have hf_int : ∀ J : Compartment, IntegrableOn (fun p : ℝ × ℝ × ℝ ↦ f J p.1 p.2.1 p.2.2) D := by
    intro J
    have hfn : (fun p : ℝ × ℝ × ℝ ↦ f J p.1 p.2.1 p.2.2) =
        fun p : ℝ × ℝ × ℝ ↦ fz p.1 * g J p.2.1 p.2.2 := funext fun p ↦ hf J p.1 p.2.1 p.2.2
    rw [hfn]
    exact integrableOn_D_mul hfz_int (hg_int J)
  have hwf_int : ∀ J : Compartment,
      IntegrableOn (fun p : ℝ × ℝ × ℝ ↦ p.2.2 * f J p.1 p.2.1 p.2.2) D :=
    fun J ↦ integrableOn_D_opinion_mul (hf_int J)
  have hInc_int : IntegrableOn (fun p : ℝ × ℝ × ℝ ↦
      localIncidence (transmissionKernel β 1 1 1) (f .I) (f .S) p.1 p.2.1 p.2.2) D := by
    have hfn : (fun p : ℝ × ℝ × ℝ ↦
        localIncidence (transmissionKernel β 1 1 1) (f .I) (f .S) p.1 p.2.1 p.2.2) =
        fun p : ℝ × ℝ × ℝ ↦ ((β / 4) * zBar *
          (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (1 - q.2) * g .I q.1 q.2)) *
          ((p.1 * fz p.1) * ((1 - p.2.2) * g .S p.2.1 p.2.2)) := by
      ext p
      exact localIncidence_factorized_eval (transmissionKernel β 1 1 1) (f .S) (f .I)
        fz (g .S) (g .I) β zBar (transmissionKernel_linear β) (hf .S) (hf .I) hfz_mean
        (hg_int .I) p.1 p.2.1 p.2.2
    rw [hfn]
    exact (integrableOn_D_mul hz_int (integrableOn_one_sub_snd_mul (hg_int .S))).const_mul _
  have hwInc_int : IntegrableOn (fun p : ℝ × ℝ × ℝ ↦
      p.2.2 * localIncidence (transmissionKernel β 1 1 1) (f .I) (f .S) p.1 p.2.1 p.2.2) D :=
    integrableOn_D_opinion_mul hInc_int
  have hwQ_int : ∀ J : Compartment,
      IntegrableOn (fun p : ℝ × ℝ × ℝ ↦ p.2.2 * opinionStepField τ Q J p.1 p.2.1 p.2.2) D :=
    fun J ↦ integrableOn_D_opinion_mul
      (integrableOn_D_opinionStepField α σ Bbar τ D_op fz g f hf hfz_int J (hOpInt J))
  have hwQ_eq : ∀ J : Compartment,
      (∫ p in D, p.2.2 * opinionStepField τ Q J p.1 p.2.1 p.2.2) =
        macroOpinionInteraction Bbar τ α ρ m J := by
    intro J
    have hfn : (fun p : ℝ × ℝ × ℝ ↦ p.2.2 * opinionStepField τ Q J p.1 p.2.1 p.2.2) =
        fun p : ℝ × ℝ × ℝ ↦ (1 / τ) * ∑ H : Compartment,
          p.2.2 * meanFieldOpinionCollision α σ Bbar D_op f J H p.1 p.2.1 p.2.2 := by
      ext p
      dsimp only [Q]
      rw [opinionStepField_def, ← mul_assoc, mul_comm p.2.2 (1 / τ), mul_assoc, Finset.mul_sum]
    rw [hfn, integral_const_mul, integral_D_sum_compartment _ fun H ↦
      integrableOn_D_opinion_mul
        (integrableOn_D_meanFieldOpinionCollision α σ Bbar D_op fz g f hf hfz_int J H
          (hOpInt J H))]
    have hterm : ∀ H : Compartment,
        (∫ p in D, p.2.2 * meanFieldOpinionCollision α σ Bbar D_op f J H p.1 p.2.1 p.2.2) =
          Bbar * (α J H * ρ J * ρ H * (m H - m J)) := by
      intro H
      have hmom := integral_D_mul_meanFieldFPOp_eq (α J H) (σ J H) Bbar D_op fz (g J) (f J) (f H)
        (hf J) hfz_mass (hg_int J) (hf_int H) (hmass J) (hmass H)
        (hOpInt J H) (hFluxCont J H) (hFluxDiff J H)
        (hDiffCont J H) (hDiffDiff J H) (hDiffDerivInt J H)
        (hFluxNeg J H) (hFluxPos J H) hDNeg hDPos
      simpa only [meanFieldOpinionCollision_def, ρ, m] using hmom.trans (by ring)
    simp_rw [hterm, ← Finset.mul_sum, macroOpinionInteraction_def]
    ring
  have hwInc_eq := opinionWeightedIncidence_eq (transmissionKernel β 1 1 1) (f .S) (f .I)
    fz (g .S) (g .I) β zBar Λ (transmissionKernel_linear β) (hf .S) (hf .I)
    hfz_mass hfz_mean (hg_int .S) (hg_int .I) hΛ (hmass .S) (hmass .I)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfn : (fun p : ℝ × ℝ × ℝ ↦
        p.2.2 * kineticSEIRField (transmissionKernel β 1 1 1) σE γ τ Q f .S p.1 p.2.1 p.2.2) =
        fun p : ℝ × ℝ × ℝ ↦
          -(p.2.2 * localIncidence (transmissionKernel β 1 1 1) (f .I) (f .S) p.1 p.2.1 p.2.2) +
            p.2.2 * opinionStepField τ Q .S p.1 p.2.1 p.2.2 := by
      ext p
      rw [kineticSEIRField_def, epidemicStepField_S]
      ring
    rw [hfn, integral_add hwInc_int.fun_neg (hwQ_int .S), integral_neg, hwInc_eq, hwQ_eq .S]
    dsimp only [ρ, m]
    ring
  · have hfn : (fun p : ℝ × ℝ × ℝ ↦
        p.2.2 * kineticSEIRField (transmissionKernel β 1 1 1) σE γ τ Q f .E p.1 p.2.1 p.2.2) =
        fun p : ℝ × ℝ × ℝ ↦
          (p.2.2 * localIncidence (transmissionKernel β 1 1 1) (f .I) (f .S) p.1 p.2.1 p.2.2 -
            σE * (p.2.2 * f .E p.1 p.2.1 p.2.2)) +
            p.2.2 * opinionStepField τ Q .E p.1 p.2.1 p.2.2 := by
      ext p
      rw [kineticSEIRField_def, epidemicStepField_E]
      ring
    rw [hfn, integral_add (integrableOn_D_sub hwInc_int ((hwf_int .E).const_mul σE)) (hwQ_int .E),
      integral_sub hwInc_int ((hwf_int .E).const_mul σE), integral_const_mul,
      hwInc_eq, hwQ_eq .E, ← macroOpinionMoment_def]
  · have hfn : (fun p : ℝ × ℝ × ℝ ↦
        p.2.2 * kineticSEIRField (transmissionKernel β 1 1 1) σE γ τ Q f .I p.1 p.2.1 p.2.2) =
        fun p : ℝ × ℝ × ℝ ↦
          (σE * (p.2.2 * f .E p.1 p.2.1 p.2.2) - γ * (p.2.2 * f .I p.1 p.2.1 p.2.2)) +
            p.2.2 * opinionStepField τ Q .I p.1 p.2.1 p.2.2 := by
      ext p
      rw [kineticSEIRField_def, epidemicStepField_I]
      ring
    rw [hfn,
      integral_add (integrableOn_D_sub ((hwf_int .E).const_mul σE) ((hwf_int .I).const_mul γ))
        (hwQ_int .I),
      integral_sub ((hwf_int .E).const_mul σE) ((hwf_int .I).const_mul γ),
      integral_const_mul, integral_const_mul, hwQ_eq .I,
      ← macroOpinionMoment_def, ← macroOpinionMoment_def]
  · have hfn : (fun p : ℝ × ℝ × ℝ ↦
        p.2.2 * kineticSEIRField (transmissionKernel β 1 1 1) σE γ τ Q f .R p.1 p.2.1 p.2.2) =
        fun p : ℝ × ℝ × ℝ ↦
          γ * (p.2.2 * f .I p.1 p.2.1 p.2.2) +
            p.2.2 * opinionStepField τ Q .R p.1 p.2.1 p.2.2 := by
      ext p
      rw [kineticSEIRField_def, epidemicStepField_R]
      ring
    rw [hfn, integral_add ((hwf_int .I).const_mul γ) (hwQ_int .R), integral_const_mul,
      hwQ_eq .R, ← macroOpinionMoment_def]

/-- Derivation of the four compartmental macroscopic SEIR mass ODEs at time `t` from the coupled
kinetic SEIR evolution under contact equilibrium and zero-flux opinion boundary conditions. -/
theorem hasDerivAt_macroMass_of_kinetic
    (f : ℝ → Compartment → ℝ → ℝ → ℝ → ℝ)
    (α σ : Compartment → Compartment → ℝ) (β zBar Λ σE γ Bbar τ t : ℝ)
    (D_op fz : ℝ → ℝ) (g : Compartment → ℝ → ℝ → ℝ)
    (hf : ∀ J z x w, f t J z x w = fz z * g J x w)
    (hfz_mass : ∫ z in Ioi (0 : ℝ), fz z = 1)
    (hfz_mean : ∫ z in Ioi (0 : ℝ), z * fz z = zBar)
    (hzBar : zBar ≠ 0)
    (hg_int : ∀ J : Compartment,
      IntegrableOn (fun q : ℝ × ℝ ↦ g J q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hΛ : Λ = (β / 4) * zBar ^ 2)
    (hmassS : macroMass (f t .S) ≠ 0) (hmassI : macroMass (f t .I) ≠ 0)
    (hOpInt : ∀ J H : Compartment, IntegrableOn (fun q : ℝ × ℝ ↦
      opinionFPOp (α J H) (σ J H) (meanFieldFPDrift Bbar (f t H))
        (fun _ ↦ meanFieldFPDiff Bbar (f t H)) D_op (g J q.1) q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hFluxCont : ∀ J H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      ContinuousOn (opinionFPFlux (α J H) (σ J H) (meanFieldFPDrift Bbar (f t H))
        (fun _ ↦ meanFieldFPDiff Bbar (f t H)) D_op (g J x)) (Icc (-1 : ℝ) 1))
    (hFluxDiff : ∀ J H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      DifferentiableOn ℝ (opinionFPFlux (α J H) (σ J H) (meanFieldFPDrift Bbar (f t H))
        (fun _ ↦ meanFieldFPDiff Bbar (f t H)) D_op (g J x)) (Ioo (-1 : ℝ) 1))
    (hFluxNeg : ∀ J H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      opinionFPFlux (α J H) (σ J H) (meanFieldFPDrift Bbar (f t H))
        (fun _ ↦ meanFieldFPDiff Bbar (f t H)) D_op (g J x) (-1) = 0)
    (hFluxPos : ∀ J H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      opinionFPFlux (α J H) (σ J H) (meanFieldFPDrift Bbar (f t H))
        (fun _ ↦ meanFieldFPDiff Bbar (f t H)) D_op (g J x) 1 = 0)
    (hdt : ∀ J : Compartment,
      HasDerivAt (fun s ↦ macroMass (f s J))
        (∫ p in D, kineticSEIRField (transmissionKernel β 1 1 1) σE γ τ
          (meanFieldOpinionCollision α σ Bbar D_op (f t)) (f t) J p.1 p.2.1 p.2.2) t) :
    HasDerivAt (fun s ↦ macroMass (f s .S))
      (-Λ * macroMass (f t .S) * macroMass (f t .I) *
        (1 - macroMeanOpinion (f t .S)) * (1 - macroMeanOpinion (f t .I))) t ∧
    HasDerivAt (fun s ↦ macroMass (f s .E))
      (Λ * macroMass (f t .S) * macroMass (f t .I) *
        (1 - macroMeanOpinion (f t .S)) * (1 - macroMeanOpinion (f t .I)) -
        σE * macroMass (f t .E)) t ∧
    HasDerivAt (fun s ↦ macroMass (f s .I))
      (σE * macroMass (f t .E) - γ * macroMass (f t .I)) t ∧
    HasDerivAt (fun s ↦ macroMass (f s .R))
      (γ * macroMass (f t .I)) t := by
  obtain ⟨hS_eq, hE_eq, hI_eq, hR_eq⟩ := integral_D_kineticSEIRField_eq α σ β zBar Λ σE γ Bbar τ
    D_op fz g (f t) hf hfz_mass hfz_mean hzBar hg_int hΛ hmassS hmassI
    hOpInt hFluxCont hFluxDiff hFluxNeg hFluxPos
  exact ⟨(hdt .S).congr_deriv hS_eq, (hdt .E).congr_deriv hE_eq,
    (hdt .I).congr_deriv hI_eq, (hdt .R).congr_deriv hR_eq⟩

/-- Vanishing time derivative of total compartment mass `\sum_{J \in \mathcal C} \rho_J` under
the macroscopic SEIR balance at time `t`. -/
theorem hasDerivAt_macroMass_sum (ρ : Compartment → ℝ → ℝ) (I_inc σE γ t : ℝ)
    (hS : HasDerivAt (ρ .S) (-I_inc) t)
    (hE : HasDerivAt (ρ .E) (I_inc - σE * ρ .E t) t)
    (hI : HasDerivAt (ρ .I) (σE * ρ .E t - γ * ρ .I t) t)
    (hR : HasDerivAt (ρ .R) (γ * ρ .I t) t) :
    HasDerivAt (fun s ↦ ∑ J : Compartment, ρ J s) 0 t := by
  have hfn : (fun s ↦ ∑ J : Compartment, ρ J s) =
      fun s ↦ ρ .S s + ρ .E s + ρ .I s + ρ .R s := by
    ext s
    exact sum_compartment (fun J ↦ ρ J s)
  have hzero : (-I_inc) + (I_inc - σE * ρ .E t) + (σE * ρ .E t - γ * ρ .I t) +
      (γ * ρ .I t) = 0 := by
    ring
  rw [hfn, ← hzero]
  exact ((hS.add hE).add hI).add hR

/-- Conservation of total compartment mass `\sum_{J \in \mathcal C} \rho_J(t) =
\sum_{J \in \mathcal C} \rho_J(0)` on `[0, T]` under the macroscopic SEIR balance. -/
theorem macroMass_sum_eq_const (ρ : Compartment → ℝ → ℝ) (I_inc : ℝ → ℝ) (σE γ T t : ℝ)
    (hT : 0 ≤ T) (ht : t ∈ Icc 0 T)
    (hS : ∀ s ∈ Icc 0 T, HasDerivAt (ρ .S) (-I_inc s) s)
    (hE : ∀ s ∈ Icc 0 T, HasDerivAt (ρ .E) (I_inc s - σE * ρ .E s) s)
    (hI : ∀ s ∈ Icc 0 T, HasDerivAt (ρ .I) (σE * ρ .E s - γ * ρ .I s) s)
    (hR : ∀ s ∈ Icc 0 T, HasDerivAt (ρ .R) (γ * ρ .I s) s) :
    (∑ J : Compartment, ρ J t) = ∑ J : Compartment, ρ J 0 := by
  have hderiv : ∀ s ∈ Icc 0 T, HasDerivAt (fun u ↦ ∑ J : Compartment, ρ J u) 0 s :=
    fun s hs ↦ hasDerivAt_macroMass_sum ρ (I_inc s) σE γ s (hS s hs) (hE s hs) (hI s hs) (hR s hs)
  have hcont : ContinuousOn (fun u ↦ ∑ J : Compartment, ρ J u) (Icc 0 T) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  have hwithin : ∀ s ∈ interior (Icc (0 : ℝ) T),
      HasDerivWithinAt (fun u ↦ ∑ J : Compartment, ρ J u) 0 (interior (Icc (0 : ℝ) T)) s :=
    fun s hs ↦ (hderiv s (interior_subset hs)).hasDerivWithinAt
  have hmono : MonotoneOn (fun u ↦ ∑ J : Compartment, ρ J u) (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hcont hwithin (fun _ _ ↦ le_rfl)
  have hanti : AntitoneOn (fun u ↦ ∑ J : Compartment, ρ J u) (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hcont hwithin (fun _ _ ↦ le_rfl)
  exact le_antisymm (hanti ⟨le_rfl, hT⟩ ht ht.1) (hmono ⟨le_rfl, hT⟩ ht ht.1)

/-- Quotient-rule ODE for the susceptible mean opinion `m_S = W_S / \rho_S`. -/
theorem hasDerivAt_macroMeanOpinion_S
    (ρ W : Compartment → ℝ → ℝ) (α : Compartment → Compartment → ℝ)
    (Λ qS Bbar τ t : ℝ) (hρS : ρ .S t ≠ 0)
    (hρ' : HasDerivAt (ρ .S)
      (-Λ * ρ .S t * ρ .I t * (1 - W .S t / ρ .S t) * (1 - W .I t / ρ .I t)) t)
    (hW' : HasDerivAt (W .S)
      (-Λ * ρ .S t * ρ .I t * (W .S t / ρ .S t - qS) * (1 - W .I t / ρ .I t) +
        macroOpinionInteraction Bbar τ α (fun K ↦ ρ K t) (fun K ↦ W K t / ρ K t) .S) t) :
    let m : Compartment → ℝ → ℝ := fun J s ↦ W J s / ρ J s
    HasDerivAt (m .S)
      (-Λ * ρ .I t * (1 - m .I t) * (m .S t ^ 2 - qS) +
        (Bbar / τ) * ∑ H : Compartment, α .S H * ρ H t * (m H t - m .S t)) t := by
  intro m
  have hdiv := hW'.div hρ' hρS
  have hG : macroOpinionInteraction Bbar τ α (fun K ↦ ρ K t) (fun K ↦ m K t) .S =
      ρ .S t * ((Bbar / τ) * ∑ H : Compartment, α .S H * ρ H t * (m H t - m .S t)) := by
    have hd := macroOpinionInteraction_div Bbar τ α (fun K ↦ ρ K t) (fun K ↦ m K t) .S hρS
    field_simp [hρS] at hd ⊢
    linarith
  refine hdiv.congr_deriv ?_
  change ((-Λ * ρ .S t * ρ .I t * (m .S t - qS) * (1 - m .I t) +
      macroOpinionInteraction Bbar τ α (fun K ↦ ρ K t) (fun K ↦ m K t) .S) * ρ .S t -
      W .S t * (-Λ * ρ .S t * ρ .I t * (1 - m .S t) * (1 - m .I t))) / ρ .S t ^ 2 = _
  have hWS : W .S t = ρ .S t * m .S t := by
    simp only [m]
    exact (mul_div_cancel₀ (W .S t) hρS).symm
  rw [hG, hWS]
  field_simp [hρS]
  ring

/-- Quotient-rule ODE for the exposed mean opinion `m_E = W_E / \rho_E`. -/
theorem hasDerivAt_macroMeanOpinion_E
    (ρ W : Compartment → ℝ → ℝ) (α : Compartment → Compartment → ℝ)
    (Λ σE qS Bbar τ t : ℝ) (hρE : ρ .E t ≠ 0)
    (hρ' : HasDerivAt (ρ .E)
      (Λ * ρ .S t * ρ .I t * (1 - W .S t / ρ .S t) * (1 - W .I t / ρ .I t) -
        σE * ρ .E t) t)
    (hW' : HasDerivAt (W .E)
      (Λ * ρ .S t * ρ .I t * (W .S t / ρ .S t - qS) * (1 - W .I t / ρ .I t) -
        σE * W .E t +
        macroOpinionInteraction Bbar τ α (fun K ↦ ρ K t) (fun K ↦ W K t / ρ K t) .E) t) :
    let m : Compartment → ℝ → ℝ := fun J s ↦ W J s / ρ J s
    HasDerivAt (m .E)
      (Λ * (ρ .S t * ρ .I t / ρ .E t) * (1 - m .I t) *
        (m .S t - qS - m .E t * (1 - m .S t)) +
        (Bbar / τ) * ∑ H : Compartment, α .E H * ρ H t * (m H t - m .E t)) t := by
  intro m
  have hdiv := hW'.div hρ' hρE
  have hG : macroOpinionInteraction Bbar τ α (fun K ↦ ρ K t) (fun K ↦ m K t) .E =
      ρ .E t * ((Bbar / τ) * ∑ H : Compartment, α .E H * ρ H t * (m H t - m .E t)) := by
    have hd := macroOpinionInteraction_div Bbar τ α (fun K ↦ ρ K t) (fun K ↦ m K t) .E hρE
    field_simp [hρE] at hd ⊢
    linarith
  refine hdiv.congr_deriv ?_
  change ((Λ * ρ .S t * ρ .I t * (m .S t - qS) * (1 - m .I t) - σE * W .E t +
      macroOpinionInteraction Bbar τ α (fun K ↦ ρ K t) (fun K ↦ m K t) .E) * ρ .E t -
      W .E t * (Λ * ρ .S t * ρ .I t * (1 - m .S t) * (1 - m .I t) - σE * ρ .E t)) /
      ρ .E t ^ 2 = _
  have hWE : W .E t = ρ .E t * m .E t := by
    simp only [m]
    exact (mul_div_cancel₀ (W .E t) hρE).symm
  rw [hG, hWE]
  field_simp [hρE]
  ring

/-- Quotient-rule ODE for the infected mean opinion `m_I = W_I / \rho_I`. -/
theorem hasDerivAt_macroMeanOpinion_I
    (ρ W : Compartment → ℝ → ℝ) (α : Compartment → Compartment → ℝ)
    (σE γ Bbar τ t : ℝ) (hρE : ρ .E t ≠ 0) (hρI : ρ .I t ≠ 0)
    (hρ' : HasDerivAt (ρ .I) (σE * ρ .E t - γ * ρ .I t) t)
    (hW' : HasDerivAt (W .I)
      (σE * W .E t - γ * W .I t +
        macroOpinionInteraction Bbar τ α (fun K ↦ ρ K t) (fun K ↦ W K t / ρ K t) .I) t) :
    let m : Compartment → ℝ → ℝ := fun J s ↦ W J s / ρ J s
    HasDerivAt (m .I)
      (σE * (ρ .E t / ρ .I t) * (m .E t - m .I t) +
        (Bbar / τ) * ∑ H : Compartment, α .I H * ρ H t * (m H t - m .I t)) t := by
  intro m
  have hdiv := hW'.div hρ' hρI
  have hG : macroOpinionInteraction Bbar τ α (fun K ↦ ρ K t) (fun K ↦ m K t) .I =
      ρ .I t * ((Bbar / τ) * ∑ H : Compartment, α .I H * ρ H t * (m H t - m .I t)) := by
    have hd := macroOpinionInteraction_div Bbar τ α (fun K ↦ ρ K t) (fun K ↦ m K t) .I hρI
    field_simp [hρI] at hd ⊢
    linarith
  refine hdiv.congr_deriv ?_
  change ((σE * W .E t - γ * W .I t +
      macroOpinionInteraction Bbar τ α (fun K ↦ ρ K t) (fun K ↦ m K t) .I) * ρ .I t -
      W .I t * (σE * ρ .E t - γ * ρ .I t)) / ρ .I t ^ 2 = _
  have hWE : W .E t = ρ .E t * m .E t := by
    simp only [m]
    exact (mul_div_cancel₀ (W .E t) hρE).symm
  have hWI : W .I t = ρ .I t * m .I t := by
    simp only [m]
    exact (mul_div_cancel₀ (W .I t) hρI).symm
  rw [hG, hWE, hWI]
  field_simp [hρI]
  ring

/-- Quotient-rule ODE for the recovered mean opinion `m_R = W_R / \rho_R`. -/
theorem hasDerivAt_macroMeanOpinion_R
    (ρ W : Compartment → ℝ → ℝ) (α : Compartment → Compartment → ℝ)
    (γ Bbar τ t : ℝ) (hρI : ρ .I t ≠ 0) (hρR : ρ .R t ≠ 0)
    (hρ' : HasDerivAt (ρ .R) (γ * ρ .I t) t)
    (hW' : HasDerivAt (W .R)
      (γ * W .I t +
        macroOpinionInteraction Bbar τ α (fun K ↦ ρ K t) (fun K ↦ W K t / ρ K t) .R) t) :
    let m : Compartment → ℝ → ℝ := fun J s ↦ W J s / ρ J s
    HasDerivAt (m .R)
      (γ * (ρ .I t / ρ .R t) * (m .I t - m .R t) +
        (Bbar / τ) * ∑ H : Compartment, α .R H * ρ H t * (m H t - m .R t)) t := by
  intro m
  have hdiv := hW'.div hρ' hρR
  have hG : macroOpinionInteraction Bbar τ α (fun K ↦ ρ K t) (fun K ↦ m K t) .R =
      ρ .R t * ((Bbar / τ) * ∑ H : Compartment, α .R H * ρ H t * (m H t - m .R t)) := by
    have hd := macroOpinionInteraction_div Bbar τ α (fun K ↦ ρ K t) (fun K ↦ m K t) .R hρR
    field_simp [hρR] at hd ⊢
    linarith
  refine hdiv.congr_deriv ?_
  change ((γ * W .I t +
      macroOpinionInteraction Bbar τ α (fun K ↦ ρ K t) (fun K ↦ m K t) .R) * ρ .R t -
      W .R t * (γ * ρ .I t)) / ρ .R t ^ 2 = _
  have hWI : W .I t = ρ .I t * m .I t := by
    simp only [m]
    exact (mul_div_cancel₀ (W .I t) hρI).symm
  have hWR : W .R t = ρ .R t * m .R t := by
    simp only [m]
    exact (mul_div_cancel₀ (W .R t) hρR).symm
  rw [hG, hWI, hWR]
  field_simp [hρR]
  ring

/-- Combined four-compartment mean-opinion ODE system when all compartment masses are nonzero at
time `t`. -/
theorem hasDerivAt_macroMeanOpinion
    (ρ W : Compartment → ℝ → ℝ) (α : Compartment → Compartment → ℝ)
    (Λ σE γ qS Bbar τ t : ℝ) (hρ : ∀ J : Compartment, ρ J t ≠ 0)
    (hρS : HasDerivAt (ρ .S)
      (-Λ * ρ .S t * ρ .I t * (1 - W .S t / ρ .S t) * (1 - W .I t / ρ .I t)) t)
    (hρE : HasDerivAt (ρ .E)
      (Λ * ρ .S t * ρ .I t * (1 - W .S t / ρ .S t) * (1 - W .I t / ρ .I t) -
        σE * ρ .E t) t)
    (hρI : HasDerivAt (ρ .I) (σE * ρ .E t - γ * ρ .I t) t)
    (hρR : HasDerivAt (ρ .R) (γ * ρ .I t) t)
    (hWS : HasDerivAt (W .S)
      (-Λ * ρ .S t * ρ .I t * (W .S t / ρ .S t - qS) * (1 - W .I t / ρ .I t) +
        macroOpinionInteraction Bbar τ α (fun K ↦ ρ K t) (fun K ↦ W K t / ρ K t) .S) t)
    (hWE : HasDerivAt (W .E)
      (Λ * ρ .S t * ρ .I t * (W .S t / ρ .S t - qS) * (1 - W .I t / ρ .I t) -
        σE * W .E t +
        macroOpinionInteraction Bbar τ α (fun K ↦ ρ K t) (fun K ↦ W K t / ρ K t) .E) t)
    (hWI : HasDerivAt (W .I)
      (σE * W .E t - γ * W .I t +
        macroOpinionInteraction Bbar τ α (fun K ↦ ρ K t) (fun K ↦ W K t / ρ K t) .I) t)
    (hWR : HasDerivAt (W .R)
      (γ * W .I t +
        macroOpinionInteraction Bbar τ α (fun K ↦ ρ K t) (fun K ↦ W K t / ρ K t) .R) t) :
    let m : Compartment → ℝ → ℝ := fun J s ↦ W J s / ρ J s
    HasDerivAt (m .S)
      (-Λ * ρ .I t * (1 - m .I t) * (m .S t ^ 2 - qS) +
        (Bbar / τ) * ∑ H : Compartment, α .S H * ρ H t * (m H t - m .S t)) t ∧
    HasDerivAt (m .E)
      (Λ * (ρ .S t * ρ .I t / ρ .E t) * (1 - m .I t) *
        (m .S t - qS - m .E t * (1 - m .S t)) +
        (Bbar / τ) * ∑ H : Compartment, α .E H * ρ H t * (m H t - m .E t)) t ∧
    HasDerivAt (m .I)
      (σE * (ρ .E t / ρ .I t) * (m .E t - m .I t) +
        (Bbar / τ) * ∑ H : Compartment, α .I H * ρ H t * (m H t - m .I t)) t ∧
    HasDerivAt (m .R)
      (γ * (ρ .I t / ρ .R t) * (m .I t - m .R t) +
        (Bbar / τ) * ∑ H : Compartment, α .R H * ρ H t * (m H t - m .R t)) t :=
  ⟨hasDerivAt_macroMeanOpinion_S ρ W α Λ qS Bbar τ t (hρ .S) hρS hWS,
   hasDerivAt_macroMeanOpinion_E ρ W α Λ σE qS Bbar τ t (hρ .E) hρE hWE,
   hasDerivAt_macroMeanOpinion_I ρ W α σE γ Bbar τ t (hρ .E) (hρ .I) hρI hWI,
   hasDerivAt_macroMeanOpinion_R ρ W α γ Bbar τ t (hρ .I) (hρ .R) hρR hWR⟩

/-! ### Section 5: Non-Vacuity Witness -/

private theorem setIntegral_Icc_prod_mul (f g : ℝ → ℝ) :
    ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, f q.1 * g q.2 =
      (∫ x in Icc (0 : ℝ) 1, f x) * ∫ w in Icc (-1 : ℝ) 1, g w := by
  have hvol : (volume : Measure (ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure ℝ) :=
    Measure.volume_eq_prod ℝ ℝ
  have hprod := setIntegral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) f g (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 1)
  simpa [← hvol] using hprod

private lemma integrableOn_Icc_prod_snd_of_bound {h : ℝ → ℝ} {C : ℝ}
    (hh : Continuous h) (hC : ∀ w ∈ Icc (-1 : ℝ) 1, |h w| ≤ C) :
    IntegrableOn (fun q : ℝ × ℝ ↦ h q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have hc : IntegrableOn (fun _ : ℝ × ℝ ↦ C) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    integrableOn_const (by rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]; simp)
  have hmeas : MeasurableSet (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  refine Integrable.mono hc (hh.comp continuous_snd).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hmeas] with q hq
  have hC0 : 0 ≤ C := (abs_nonneg (h 0)).trans (hC 0 (by norm_num))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hC0]
  exact hC q.2 hq.2

/-- Non-vacuity witness instantiating `transmissionKernel`, `totalIncidence_transmissionKernel_eq`,
`opinionWeightedIncidence_transmissionKernel_eq`, `meanFieldFPDrift_eq`,
`integral_D_meanFieldFPOp_eq_zero`, and `integral_D_mul_meanFieldFPOp_eq` on a genuine zero-flux
equilibrium configuration (`fz = contactEquilibriumPDF (1025/100) (165/100) 1 1`,
`gS x w = (3/4) * (1 - w^2)`, `gI x w = (1 + w) / 2`, `D_op w = 1 - w^2`). -/
theorem macroscopicClosure_witness :
    let fz : ℝ → ℝ := contactEquilibriumPDF (1025 / 100) (165 / 100) 1 1
    let gS : ℝ → ℝ → ℝ := fun _ w ↦ (3 / 4 : ℝ) * (1 - w ^ 2)
    let gI : ℝ → ℝ → ℝ := fun _ w ↦ (1 + w) / 2
    let fS : ℝ → ℝ → ℝ → ℝ := fun z x w ↦ fz z * gS x w
    let fI : ℝ → ℝ → ℝ → ℝ := fun z x w ↦ fz z * gI x w
    let D_op : ℝ → ℝ := fun w ↦ 1 - w ^ 2
    let β : ℝ := 4 / 10
    let zBar : ℝ := 1025 / 100
    let Bbar : ℝ := 1 / 2
    let αSI : ℝ := 1 / 4
    let σSI : ℝ := 1 / 10
    (0 ≤ transmissionKernel β 1 (7 / 10) (7 / 10) (1 / 2) (-1 / 2) 2 3) ∧
    (transmissionKernel β 1 (7 / 10) (7 / 10) 1 (-1 / 2) 2 3 = 0) ∧
    (macroMass fS = 1 ∧ macroMeanOpinion fS = 0 ∧ macroSecondOpinionMoment fS = 1 / 5) ∧
    (macroMass fI = 1 ∧ macroMeanOpinion fI = 1 / 3) ∧
    (∫ p in D, localIncidence (transmissionKernel β 1 1 1) fI fS p.1 p.2.1 p.2.2 =
      ((β / 4) * zBar ^ 2) * macroMass fS * macroMass fI *
        (1 - macroMeanOpinion fS) * (1 - macroMeanOpinion fI)) ∧
    (∫ p in D, p.2.2 * localIncidence (transmissionKernel β 1 1 1) fI fS p.1 p.2.1 p.2.2 =
      ((β / 4) * zBar ^ 2) * macroMass fS * macroMass fI *
        (macroMeanOpinion fS - macroSecondOpinionMoment fS) * (1 - macroMeanOpinion fI)) ∧
    (∀ w : ℝ, meanFieldFPDrift Bbar fI w = Bbar * macroMass fI * (macroMeanOpinion fI - w)) ∧
    (∫ p in D, opinionFPOp αSI σSI (meanFieldFPDrift Bbar fI)
        (fun _ ↦ meanFieldFPDiff Bbar fI) D_op (fS p.1 p.2.1) p.2.2 = 0) ∧
    (∫ p in D, p.2.2 * opinionFPOp αSI σSI (meanFieldFPDrift Bbar fI)
        (fun _ ↦ meanFieldFPDiff Bbar fI) D_op (fS p.1 p.2.1) p.2.2 =
      αSI * Bbar * macroMass fS * macroMass fI *
        (macroMeanOpinion fI - macroMeanOpinion fS)) := by
  intro fz gS gI fS fI D_op β zBar Bbar αSI σSI
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hwit := empiricalContactWitness_unit
  have hfz_mass : ∫ z in Ioi (0 : ℝ), fz z = 1 := hwit.1
  have hfz_mean : ∫ z in Ioi (0 : ℝ), z * fz z = zBar := hwit.2
  have hfz_int : IntegrableOn fz (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_of_integral_ne_zero (by rw [hfz_mass]; exact one_ne_zero)
  have h1_Icc : (∫ _ in Icc (0 : ℝ) 1, (1 : ℝ)) = 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Icc]
    norm_num
  have hgS_int : IntegrableOn (fun q : ℝ × ℝ ↦ gS q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    integrableOn_Icc_prod_snd_of_bound (h := fun w ↦ (3 / 4 : ℝ) * (1 - w ^ 2)) (C := 1)
      (by fun_prop) fun w hw ↦ abs_le.mpr ⟨by nlinarith [hw.1, hw.2], by nlinarith [hw.1, hw.2]⟩
  have hgI_int : IntegrableOn (fun q : ℝ × ℝ ↦ gI q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    integrableOn_Icc_prod_snd_of_bound (h := fun w ↦ (1 + w) / 2) (C := 1)
      (by fun_prop) fun w hw ↦ abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hfI_D : IntegrableOn (fun p : ℝ × ℝ × ℝ ↦ fI p.1 p.2.1 p.2.2) D :=
    integrableOn_D_mul hfz_int hgI_int
  have hmassS_2d : (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, gS q.1 q.2) = 1 := by
    have hprod := setIntegral_Icc_prod_mul (fun _ : ℝ ↦ (1 : ℝ))
      (fun w : ℝ ↦ (3 / 4 : ℝ) * (1 - w ^ 2))
    have hw_int : (∫ w in Icc (-1 : ℝ) 1, (3 / 4 : ℝ) * (1 - w ^ 2)) = 1 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (intervalIntegrable_const)
          ((Continuous.intervalIntegrable (by fun_prop) (-1) 1)),
        intervalIntegral.integral_const, integral_pow]
      norm_num
    simpa [gS, h1_Icc, hw_int] using hprod
  have hmom1S_2d : (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.2 * gS q.1 q.2) = 0 := by
    have hprod := setIntegral_Icc_prod_mul (fun _ : ℝ ↦ (1 : ℝ))
      (fun w : ℝ ↦ w * ((3 / 4 : ℝ) * (1 - w ^ 2)))
    have hw_int : (∫ w in Icc (-1 : ℝ) 1, w * ((3 / 4 : ℝ) * (1 - w ^ 2))) = 0 := by
      have hfn : (fun w : ℝ ↦ w * ((3 / 4 : ℝ) * (1 - w ^ 2))) =
          fun w : ℝ ↦ (3 / 4 : ℝ) * (w - w ^ 3) := by ext w; ring
      rw [hfn, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable continuous_id' (-1) 1)
          (Continuous.intervalIntegrable (by fun_prop) (-1) 1),
        integral_id, integral_pow]
      norm_num
    simpa [gS, h1_Icc, hw_int] using hprod
  have hmom2S_2d : (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.2 ^ 2 * gS q.1 q.2) = 1 / 5 := by
    have hprod := setIntegral_Icc_prod_mul (fun _ : ℝ ↦ (1 : ℝ))
      (fun w : ℝ ↦ w ^ 2 * ((3 / 4 : ℝ) * (1 - w ^ 2)))
    have hw_int : (∫ w in Icc (-1 : ℝ) 1, w ^ 2 * ((3 / 4 : ℝ) * (1 - w ^ 2))) = 1 / 5 := by
      have hfn : (fun w : ℝ ↦ w ^ 2 * ((3 / 4 : ℝ) * (1 - w ^ 2))) =
          fun w : ℝ ↦ (3 / 4 : ℝ) * (w ^ 2 - w ^ 4) := by ext w; ring
      rw [hfn, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
          (Continuous.intervalIntegrable (by fun_prop) (-1) 1),
        integral_pow, integral_pow]
      norm_num
    simpa [gS, h1_Icc, hw_int] using hprod
  have hmassI_2d : (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, gI q.1 q.2) = 1 := by
    have hprod := setIntegral_Icc_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) (fun w : ℝ ↦ (1 + w) / 2)
    have hw_int : (∫ w in Icc (-1 : ℝ) 1, (1 + w) / 2) = 1 := by
      have hfn : (fun w : ℝ ↦ (1 + w) / 2) = fun w : ℝ ↦ (1 / 2 : ℝ) * (1 + w) := by ext w; ring
      rw [hfn, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const
          (Continuous.intervalIntegrable continuous_id' (-1) 1),
        intervalIntegral.integral_const, integral_id]
      norm_num
    simpa [gI, h1_Icc, hw_int] using hprod
  have hmom1I_2d : (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.2 * gI q.1 q.2) = 1 / 3 := by
    have hprod := setIntegral_Icc_prod_mul (fun _ : ℝ ↦ (1 : ℝ))
      (fun w : ℝ ↦ w * ((1 + w) / 2))
    have hw_int : (∫ w in Icc (-1 : ℝ) 1, w * ((1 + w) / 2)) = 1 / 3 := by
      have hfn : (fun w : ℝ ↦ w * ((1 + w) / 2)) =
          fun w : ℝ ↦ (1 / 2 : ℝ) * (w + w ^ 2) := by ext w; ring
      rw [hfn, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (Continuous.intervalIntegrable continuous_id' (-1) 1)
          (Continuous.intervalIntegrable (by fun_prop) (-1) 1),
        integral_id, integral_pow]
      norm_num
    simpa [gI, h1_Icc, hw_int] using hprod
  have hmassS_eq : macroMass fS = 1 := by
    rw [macroMass_factorized fz gS hfz_mass, hmassS_2d]
  have hmeanS_eq : macroMeanOpinion fS = 0 := by
    rw [macroMeanOpinion_factorized fz gS hfz_mass, hmom1S_2d, zero_div]
  have hmom2S_eq : macroSecondOpinionMoment fS = 1 / 5 := by
    rw [macroSecondOpinionMoment_factorized fz gS hfz_mass, hmom2S_2d, hmassS_2d, div_one]
  have hmassI_eq : macroMass fI = 1 := by
    rw [macroMass_factorized fz gI hfz_mass, hmassI_2d]
  have hmeanI_eq : macroMeanOpinion fI = 1 / 3 := by
    rw [macroMeanOpinion_factorized fz gI hfz_mass, hmom1I_2d, hmassI_2d, div_one]
  have hmassS_ne : macroMass fS ≠ 0 := by rw [hmassS_eq]; norm_num
  have hmassI_ne : macroMass fI ≠ 0 := by rw [hmassI_eq]; norm_num
  have hdrift_all : ∀ w : ℝ,
      meanFieldFPDrift Bbar fI w = Bbar * macroMass fI * (macroMeanOpinion fI - w) :=
    fun w ↦ meanFieldFPDrift_eq Bbar fI w hfI_D hmassI_ne
  have hdiff_val : meanFieldFPDiff Bbar fI = 1 / 2 := by
    rw [meanFieldFPDiff_eq, hmassI_eq]
    norm_num [Bbar]
  have hdrift_val : meanFieldFPDrift Bbar fI = fun u ↦ (1 / 2 : ℝ) * (1 / 3 - u) := by
    ext u
    rw [hdrift_all u, hmassI_eq, hmeanI_eq]
    norm_num [Bbar]
  have hG_eq : ∀ x : ℝ,
      (fun u ↦ meanFieldFPDiff Bbar fI * D_op u ^ 2 * gS x u) =
        fun u ↦ (3 / 8 : ℝ) * (1 - u ^ 2) ^ 3 := by
    intro x; ext u; simp only [hdiff_val, D_op, gS]; ring
  have hG_deriv : ∀ x u : ℝ,
      HasDerivAt (fun t ↦ meanFieldFPDiff Bbar fI * D_op t ^ 2 * gS x t)
        (-(9 / 4 : ℝ) * u * (1 - u ^ 2) ^ 2) u := by
    intro x u
    rw [hG_eq x]
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * u) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id u).fun_pow 2)
    exact ((hsub.fun_pow 3).const_mul (3 / 8 : ℝ)).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub]; ring)
  let fluxPoly : ℝ → ℝ := fun u ↦
    (-(1 / 32 : ℝ) + (3 / 32 : ℝ) * u) * (1 - u ^ 2) - (9 / 800 : ℝ) * u * (1 - u ^ 2) ^ 2
  have hFlux_eq : ∀ x : ℝ,
      opinionFPFlux αSI σSI (meanFieldFPDrift Bbar fI)
        (fun _ ↦ meanFieldFPDiff Bbar fI) D_op (gS x) = fluxPoly := by
    intro x; ext u
    simp only [opinionFPFlux_def, (hG_deriv x u).deriv, hdrift_val, gS, αSI, σSI, fluxPoly]
    ring
  let opPoly : ℝ → ℝ := fun u ↦
    (3 / 32 : ℝ) * (1 - u ^ 2) + (-(1 / 32 : ℝ) + (3 / 32 : ℝ) * u) * (-2 * u) -
      ((9 / 800 : ℝ) * (1 - u ^ 2) ^ 2 + (9 / 800 : ℝ) * u * (2 * (1 - u ^ 2) * (-2 * u)))
  have hFlux_deriv : ∀ u : ℝ, HasDerivAt fluxPoly (opPoly u) u := by
    intro u
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * u) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id u).fun_pow 2)
    have hlin : HasDerivAt (fun t : ℝ ↦ -(1 / 32 : ℝ) + (3 / 32 : ℝ) * t) (3 / 32 : ℝ) u := by
      simpa using (hasDerivAt_const u (-(1 / 32 : ℝ))).fun_add
        ((hasDerivAt_id u).const_mul (3 / 32 : ℝ))
    have ht1 : HasDerivAt (fun t : ℝ ↦ (-(1 / 32 : ℝ) + (3 / 32 : ℝ) * t) * (1 - t ^ 2))
        ((3 / 32 : ℝ) * (1 - u ^ 2) + (-(1 / 32 : ℝ) + (3 / 32 : ℝ) * u) * (-2 * u)) u :=
      hlin.fun_mul hsub
    have ht2 : HasDerivAt (fun t : ℝ ↦ (9 / 800 : ℝ) * t * (1 - t ^ 2) ^ 2)
        ((9 / 800 : ℝ) * (1 - u ^ 2) ^ 2 +
          (9 / 800 : ℝ) * u * (2 * (1 - u ^ 2) * (-2 * u))) u :=
      (((hasDerivAt_id u).const_mul (9 / 800 : ℝ)).fun_mul (hsub.fun_pow 2)).congr_deriv
        (by simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
    exact (ht1.fun_sub ht2).congr_deriv (by simp only [opPoly])
  have hOp_eq : ∀ x u : ℝ,
      opinionFPOp αSI σSI (meanFieldFPDrift Bbar fI)
        (fun _ ↦ meanFieldFPDiff Bbar fI) D_op (gS x) u = opPoly u := by
    intro x u
    rw [opinionFPOp_def, hFlux_eq x, (hFlux_deriv u).deriv]
  have hOpInt : IntegrableOn (fun q : ℝ × ℝ ↦
      opinionFPOp αSI σSI (meanFieldFPDrift Bbar fI)
        (fun _ ↦ meanFieldFPDiff Bbar fI) D_op (gS q.1) q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    have hfn : (fun q : ℝ × ℝ ↦ opinionFPOp αSI σSI (meanFieldFPDrift Bbar fI)
        (fun _ ↦ meanFieldFPDiff Bbar fI) D_op (gS q.1) q.2) = fun q : ℝ × ℝ ↦ opPoly q.2 :=
      funext fun q ↦ hOp_eq q.1 q.2
    rw [hfn]
    refine integrableOn_Icc_prod_snd_of_bound (C := 1) (by fun_prop) fun w hw ↦ ?_
    have hw2 : w ^ 2 ≤ 1 := by nlinarith [hw.1, hw.2]
    have hw3 : -1 ≤ w ^ 3 ∧ w ^ 3 ≤ 1 := ⟨by nlinarith [hw.1, hw.2], by nlinarith [hw.1, hw.2]⟩
    have hw4 : 0 ≤ w ^ 4 ∧ w ^ 4 ≤ 1 := ⟨by positivity, by nlinarith [hw2]⟩
    have hop : opPoly w =
        33 / 400 + (1 / 16) * w - (171 / 800) * w ^ 2 - (9 / 160) * w ^ 4 := by
      simp only [opPoly]; ring
    rw [hop]
    exact abs_le.mpr ⟨by linarith [hw.1, hw.2, sq_nonneg w, hw2, hw4.1, hw4.2],
      by linarith [hw.1, hw.2, sq_nonneg w, hw2, hw4.1, hw4.2]⟩
  have hFluxCont : ∀ x ∈ Icc (0 : ℝ) 1,
      ContinuousOn (opinionFPFlux αSI σSI (meanFieldFPDrift Bbar fI)
        (fun _ ↦ meanFieldFPDiff Bbar fI) D_op (gS x)) (Icc (-1 : ℝ) 1) := by
    intro x _; rw [hFlux_eq x]; fun_prop
  have hFluxDiff : ∀ x ∈ Icc (0 : ℝ) 1,
      DifferentiableOn ℝ (opinionFPFlux αSI σSI (meanFieldFPDrift Bbar fI)
        (fun _ ↦ meanFieldFPDiff Bbar fI) D_op (gS x)) (Ioo (-1 : ℝ) 1) := by
    intro x _; rw [hFlux_eq x]; fun_prop
  have hDiffCont : ∀ x ∈ Icc (0 : ℝ) 1,
      ContinuousOn (fun w ↦ meanFieldFPDiff Bbar fI * D_op w ^ 2 * gS x w) (Icc (-1 : ℝ) 1) := by
    intro x _; rw [hG_eq x]; fun_prop
  have hDiffDiff : ∀ x ∈ Icc (0 : ℝ) 1,
      DifferentiableOn ℝ (fun w ↦ meanFieldFPDiff Bbar fI * D_op w ^ 2 * gS x w)
        (Ioo (-1 : ℝ) 1) := by
    intro x _; rw [hG_eq x]; fun_prop
  have hDiffDerivInt : ∀ x ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (deriv (fun w ↦ meanFieldFPDiff Bbar fI * D_op w ^ 2 * gS x w))
        volume (-1 : ℝ) 1 := by
    intro x _
    have hd_eq : deriv (fun w ↦ meanFieldFPDiff Bbar fI * D_op w ^ 2 * gS x w) =
        fun u ↦ -(9 / 4 : ℝ) * u * (1 - u ^ 2) ^ 2 := funext fun u ↦ (hG_deriv x u).deriv
    rw [hd_eq]
    exact Continuous.intervalIntegrable (by fun_prop) (-1) 1
  have hFluxNeg : ∀ x ∈ Icc (0 : ℝ) 1,
      opinionFPFlux αSI σSI (meanFieldFPDrift Bbar fI)
        (fun _ ↦ meanFieldFPDiff Bbar fI) D_op (gS x) (-1) = 0 := by
    intro x _; rw [hFlux_eq x]; norm_num [fluxPoly]
  have hFluxPos : ∀ x ∈ Icc (0 : ℝ) 1,
      opinionFPFlux αSI σSI (meanFieldFPDrift Bbar fI)
        (fun _ ↦ meanFieldFPDiff Bbar fI) D_op (gS x) 1 = 0 := by
    intro x _; rw [hFlux_eq x]; norm_num [fluxPoly]
  refine ⟨?_, ?_, ⟨hmassS_eq, hmeanS_eq, hmom2S_eq⟩, ⟨hmassI_eq, hmeanI_eq⟩,
    ?_, ?_, hdrift_all, ?_, ?_⟩
  · exact transmissionKernel_nonneg β 1 (7 / 10) (7 / 10) (1 / 2) (-1 / 2) 2 3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact transmissionKernel_one_left β 1 (7 / 10) (7 / 10) (-1 / 2) 2 3 one_pos
  · exact totalIncidence_transmissionKernel_eq fS fI fz gS gI β zBar
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hfz_mass hfz_mean hgS_int hgI_int hmassS_ne hmassI_ne
  · exact opinionWeightedIncidence_transmissionKernel_eq fS fI fz gS gI β zBar
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hfz_mass hfz_mean hgS_int hgI_int hmassS_ne hmassI_ne
  · exact integral_D_meanFieldFPOp_eq_zero αSI σSI Bbar D_op fz gS fS fI
      (fun _ _ _ ↦ rfl) hOpInt hFluxCont hFluxDiff hFluxNeg hFluxPos
  · exact integral_D_mul_meanFieldFPOp_eq αSI σSI Bbar D_op fz gS fS fI
      (fun _ _ _ ↦ rfl) hfz_mass hgS_int hfI_D hmassS_ne hmassI_ne
      hOpInt hFluxCont hFluxDiff hDiffCont hDiffDiff hDiffDerivInt hFluxNeg hFluxPos
      (by norm_num [D_op]) (by norm_num [D_op])

end Papers.arxiv_2605_14139
