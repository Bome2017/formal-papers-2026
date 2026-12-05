module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsu Kokuvi Angélo Passah, Rodrigo C. de
   Lamare, Arsenia Chorti, "Channel Chart Location Privacy Based on Geo-Indistinguishability",
   arXiv:2606.03571 (v1), https://arxiv.org/abs/2606.03571v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2606_03571.Defs
public import Papers.arxiv_2606_03571.PrivacyDefinitions
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# The Planar Laplace Mechanism

This module formalizes the planar Laplace (PL) mechanism on $\mathbb{R}^2$ from Section IV.A of
Passah, de Lamare, and Chorti, *Channel Chart Location Privacy Based on
Geo-Indistinguishability* (`arXiv:2606.03571v1`), under standard Lean axioms:

1. **Planar Laplace mechanism on $\mathbb{R}^2$**: the real- and `ℝ≥0∞`-valued densities
   `planarLaplacePDFReal` and `planarLaplacePDF`, symmetry `planarLaplacePDFReal_symm`, the output
   law `planarLaplaceMeasure`, unit total mass (`lintegral_planarLaplacePDF_eq_one`), probability
   measure instance, $\varepsilon$-chart location indistinguishability and
   $\varepsilon$-geo-indistinguishability under Euclidean distance, and protection-radius
   $\ell = \varepsilon r$ privacy (`planarLaplace_ell_privacy_within_radius`).
2. **Polar coordinate sampling and moments**: equivalence of `planarLaplaceMeasure ε z` with
   the pushforward of $\mathrm{Gamma}(2, \varepsilon) \otimes \mathrm{Uniform}(-\pi, \pi)$ and
   $\mathrm{Gamma}(2, \varepsilon) \otimes \mathrm{Uniform}(0, 2\pi)$ under `polarToChart z`, and
   exact first and second radial moments $\mathbb{E}[\|Z' - z\|_2] = 2/\varepsilon$ and
   $\mathbb{E}[\|Z' - z\|_2^2] = 6/\varepsilon^2$.

## Main declarations

- `planarLaplacePDFReal`, `planarLaplacePDF`, `planarLaplaceMeasure`: planar Laplace density
  and output distribution on `EuclideanSpace ℝ (Fin 2)`.
- `planarLaplacePDFReal_nonneg`, `planarLaplacePDFReal_pos`, `planarLaplacePDFReal_symm`,
  `measurable_planarLaplacePDFReal`, `measurable_planarLaplacePDF`: nonnegativity, strict
  positivity, symmetry, and measurability of the planar Laplace density.
- `lintegral_planarLaplacePDF_eq_one`, `isProbabilityMeasure_planarLaplaceMeasure`:
  normalization of the planar Laplace density.
- `planarLaplace_satisfiesCLI`, `planarLaplace_satisfiesGI`,
  `planarLaplace_ell_privacy_within_radius`: $\varepsilon$-CLI, $\varepsilon$-GI, and
  protection-radius $\ell = \varepsilon r$ privacy guarantees for the planar Laplace mechanism.
- `polarToChart`, `measurable_polarToChart`, `planarLaplaceMeasure_eq_map_polar_Ioo`,
  `planarLaplaceMeasure_eq_map_polar`: polar-coordinate representation of planar Laplace noise.
- `integrable_norm_sub_planarLaplaceMeasure`, `integral_norm_sub_planarLaplaceMeasure`,
  `integrable_norm_sq_sub_planarLaplaceMeasure`, `integral_norm_sq_sub_planarLaplaceMeasure`:
  integrability and exact first and second radial moments $2/\varepsilon$ and $6/\varepsilon^2$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2606.03571v1`):

- Section IV.A.1 (Eq. (15), Planar Laplacian):
  `planarLaplacePDFReal`, `planarLaplacePDF`, `planarLaplaceMeasure`,
  `planarLaplacePDFReal_symm`, `lintegral_planarLaplacePDF_eq_one`,
  `isProbabilityMeasure_planarLaplaceMeasure`, `planarLaplace_satisfiesCLI`,
  `planarLaplace_satisfiesGI`, `planarLaplace_ell_privacy_within_radius`.
- Section IV.A.2 (Drawing a random point of PL noise):
  `polarToChart`, `planarLaplaceMeasure_eq_map_polar_Ioo`, `planarLaplaceMeasure_eq_map_polar`,
  `integral_norm_sub_planarLaplaceMeasure`, `integral_norm_sq_sub_planarLaplaceMeasure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_03571

open MeasureTheory ProbabilityTheory
open scoped ENNReal Real

/-! ### Planar Laplace mechanism on $\mathbb{R}^2$ -/

section PlanarLaplaceMechanism

/-- Real-valued probability density function of the planar Laplace mechanism on
$\mathbb{R}^2$ centered at $z$ with privacy budget $\varepsilon$. -/
noncomputable def planarLaplacePDFReal
    (ε : ℝ) (z z' : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (ε ^ 2 / (2 * Real.pi)) * Real.exp (-ε * ‖z' - z‖)

/-- Definitional unfolding of `planarLaplacePDFReal`. -/
theorem planarLaplacePDFReal_def (ε : ℝ) (z z' : EuclideanSpace ℝ (Fin 2)) :
    planarLaplacePDFReal ε z z' =
      (ε ^ 2 / (2 * Real.pi)) * Real.exp (-ε * ‖z' - z‖) := by rfl

/-- Evaluation formula for `planarLaplacePDFReal`. -/
@[simp, grind =]
theorem planarLaplacePDFReal_apply (ε : ℝ) (z z' : EuclideanSpace ℝ (Fin 2)) :
    planarLaplacePDFReal ε z z' =
      (ε ^ 2 / (2 * Real.pi)) * Real.exp (-ε * ‖z' - z‖) := by rfl

/-- Symmetry of the real-valued planar Laplace density:
$f_\varepsilon(z)(z') = f_\varepsilon(z')(z)$ for all $z, z' \in \mathbb{R}^2$. -/
theorem planarLaplacePDFReal_symm (ε : ℝ) (z z' : EuclideanSpace ℝ (Fin 2)) :
    planarLaplacePDFReal ε z z' = planarLaplacePDFReal ε z' z := by
  rw [planarLaplacePDFReal_def, planarLaplacePDFReal_def, norm_sub_rev]

/-- Extended nonnegative probability density function of the planar Laplace mechanism on
$\mathbb{R}^2$ centered at $z$ with privacy budget $\varepsilon$. -/
noncomputable def planarLaplacePDF
    (ε : ℝ) (z z' : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  ENNReal.ofReal (planarLaplacePDFReal ε z z')

/-- Definitional unfolding of `planarLaplacePDF`. -/
theorem planarLaplacePDF_def (ε : ℝ) (z z' : EuclideanSpace ℝ (Fin 2)) :
    planarLaplacePDF ε z z' = ENNReal.ofReal (planarLaplacePDFReal ε z z') := by rfl

/-- Evaluation formula for `planarLaplacePDF`. -/
@[simp, grind =]
theorem planarLaplacePDF_apply (ε : ℝ) (z z' : EuclideanSpace ℝ (Fin 2)) :
    planarLaplacePDF ε z z' = ENNReal.ofReal (planarLaplacePDFReal ε z z') := by rfl

/-- Output measure of the planar Laplace mechanism on $\mathbb{R}^2$ centered at $z$ with privacy
budget $\varepsilon$. -/
noncomputable def planarLaplaceMeasure
    (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.withDensity (planarLaplacePDF ε z)

/-- Definitional unfolding of `planarLaplaceMeasure`. -/
theorem planarLaplaceMeasure_def (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    planarLaplaceMeasure ε z = volume.withDensity (planarLaplacePDF ε z) := by rfl

/-- Evaluation of `planarLaplaceMeasure` on any set as a set Lebesgue integral. -/
@[simp, grind =]
theorem planarLaplaceMeasure_apply (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2))
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    planarLaplaceMeasure ε z s = ∫⁻ z' in s, planarLaplacePDF ε z z' := by
  rw [planarLaplaceMeasure_def, withDensity_apply']

/-- The real-valued planar Laplace density is everywhere nonnegative. -/
theorem planarLaplacePDFReal_nonneg (ε : ℝ) (z z' : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ planarLaplacePDFReal ε z z' := by
  rw [planarLaplacePDFReal_def]
  positivity

/-- The real-valued planar Laplace density is everywhere strictly positive when
$\varepsilon > 0$. -/
theorem planarLaplacePDFReal_pos {ε : ℝ} (hε : 0 < ε) (z z' : EuclideanSpace ℝ (Fin 2)) :
    0 < planarLaplacePDFReal ε z z' := by
  rw [planarLaplacePDFReal_def]
  positivity

/-- The real-valued planar Laplace density is measurable. -/
@[fun_prop]
theorem measurable_planarLaplacePDFReal (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    Measurable (planarLaplacePDFReal ε z) := by
  have h : planarLaplacePDFReal ε z =
      fun z' ↦ (ε ^ 2 / (2 * Real.pi)) * Real.exp (-ε * ‖z' - z‖) :=
    funext (planarLaplacePDFReal_def ε z)
  rw [h]
  fun_prop

/-- The `ℝ≥0∞`-valued planar Laplace density is measurable. -/
@[fun_prop]
theorem measurable_planarLaplacePDF (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    Measurable (planarLaplacePDF ε z) :=
  (measurable_planarLaplacePDFReal ε z).ennreal_ofReal

end PlanarLaplaceMechanism

/-! ### Polar coordinate sampling and moments of PL noise -/

section PolarSamplingAndMoments

/-- Conversion from polar coordinates $(r, \rho) \in \mathbb{R} \times \mathbb{R}$ centered at
$z \in \mathbb{R}^2$ to chart coordinates $z + (r \cos \rho, r \sin \rho)$. -/
noncomputable def polarToChart (z : EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  z + WithLp.toLp 2 ![p.1 * Real.cos p.2, p.1 * Real.sin p.2]

/-- Definitional unfolding of `polarToChart`. -/
theorem polarToChart_def (z : EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) :
    polarToChart z p = z + WithLp.toLp 2 ![p.1 * Real.cos p.2, p.1 * Real.sin p.2] := by rfl

/-- Evaluation formula for `polarToChart`. -/
@[simp, grind =]
theorem polarToChart_apply (z : EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) :
    polarToChart z p = z + WithLp.toLp 2 ![p.1 * Real.cos p.2, p.1 * Real.sin p.2] := by rfl

/-- Measurability of `polarToChart z`. -/
@[fun_prop]
theorem measurable_polarToChart (z : EuclideanSpace ℝ (Fin 2)) :
    Measurable (polarToChart z) := by
  have h : polarToChart z =
      fun p : ℝ × ℝ ↦ z + WithLp.toLp 2 ![p.1 * Real.cos p.2, p.1 * Real.sin p.2] :=
    funext (polarToChart_def z)
  rw [h]
  fun_prop

private noncomputable abbrev polarIooMeasure (ε : ℝ) : Measure (ℝ × ℝ) :=
  (gammaMeasure 2 ε).prod (TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi)

private lemma isProbabilityMeasure_uniformIoo :
    IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi) :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith [Real.pi_pos])

private lemma isProbabilityMeasure_polarIooMeasure {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (polarIooMeasure ε) := by
  have hprobR : IsProbabilityMeasure (gammaMeasure 2 ε) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) hε
  have hprobΘ := isProbabilityMeasure_uniformIoo
  exact Measure.prod.instIsProbabilityMeasure _ _

private lemma ae_pos_fst_polarIooMeasure {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ p ∂(polarIooMeasure ε), 0 < p.1 := by
  have hprob := isProbabilityMeasure_polarIooMeasure hε
  rw [polarIooMeasure, Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)]
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 2 ε] with r hr
  exact Filter.Eventually.of_forall fun _ ↦ hr

private def euclideanFinTwoEquivProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma volume_preserving_euclideanFinTwoEquivProd :
    MeasurePreserving euclideanFinTwoEquivProd volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

private lemma norm_euclideanFinTwoEquivProd_symm (q : ℝ × ℝ) :
    ‖euclideanFinTwoEquivProd.symm q‖ = √(q.1 ^ 2 + q.2 ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [euclideanFinTwoEquivProd, Fin.sum_univ_two, sq_abs]

private lemma polarToChart_eq (z : EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) :
    polarToChart z p = z + euclideanFinTwoEquivProd.symm (polarCoord.symm p) :=
  rfl

private lemma norm_polarToChart_sub (z : EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) :
    ‖polarToChart z p - z‖ = |p.1| := by
  rw [polarToChart_eq, add_sub_cancel_left, norm_euclideanFinTwoEquivProd_symm,
    polarCoord_symm_apply]
  have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
    calc
      (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
          = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
      _ = p.1 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = p.1 ^ 2 := mul_one _
  rw [hsq, Real.sqrt_sq_eq_abs]

private lemma ofReal_mul_planarLaplacePDF_polar {ε r θ : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r *
        planarLaplacePDF ε 0 (euclideanFinTwoEquivProd.symm (polarCoord.symm (r, θ))) =
      ENNReal.ofReal ((2 * Real.pi)⁻¹) * gammaPDF 2 ε r := by
  have hnorm : ‖euclideanFinTwoEquivProd.symm (polarCoord.symm (r, θ)) - 0‖ = r := by
    rw [sub_zero, norm_euclideanFinTwoEquivProd_symm, polarCoord_symm_apply]
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      calc
        (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
            = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = r ^ 2 := mul_one _
    rw [hsq, Real.sqrt_sq hr.le]
  rw [planarLaplacePDF_def, planarLaplacePDFReal_def, hnorm, ← ENNReal.ofReal_mul hr.le,
    gammaPDF, TauCeti.Probability.gammaPDFReal_of_nonneg hr.le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hG2 : Real.Gamma 2 = 1 := by simp
  have hexp : (2 : ℝ) - 1 = (1 : ℝ) := by norm_num
  have hε2 : ε ^ (2 : ℝ) = ε ^ 2 := by simp
  rw [hG2, hexp, Real.rpow_one, hε2, neg_mul]
  ring

private lemma lintegral_polarToChart_Ioo {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin 2)) {g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ p, g (polarToChart z p) ∂(polarIooMeasure ε) =
      ∫⁻ w, planarLaplacePDF ε z w * g w := by
  have hprob := isProbabilityMeasure_polarIooMeasure hε
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlen : Real.pi - (-Real.pi) = 2 * Real.pi := by ring
  have hmeasG : Measurable (gammaPDF 2 ε) := (measurable_gammaPDFReal 2 ε).ennreal_ofReal
  have hLHS :
      ∫⁻ p, g (polarToChart z p) ∂(polarIooMeasure ε) =
        ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          (ENNReal.ofReal ((2 * Real.pi)⁻¹) * gammaPDF 2 ε r) * g (polarToChart z (r, θ)) := by
    rw [polarIooMeasure, lintegral_prod (fun p : ℝ × ℝ ↦ g (polarToChart z p))
      (hg.comp (measurable_polarToChart z)).aemeasurable]
    have hΘ : ∀ r : ℝ,
        ∫⁻ θ, g (polarToChart z (r, θ))
            ∂(TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi) =
          ENNReal.ofReal ((2 * Real.pi)⁻¹) *
            ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, g (polarToChart z (r, θ)) := by
      intro r
      rw [TauCeti.Probability.uniformMeasure_eq_smul, lintegral_smul_measure, smul_eq_mul, hlen,
        ENNReal.ofReal_inv_of_pos h2pi, setLIntegral_congr Ioo_ae_eq_Ioc.symm]
    simp_rw [hΘ]
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi 2 ε,
      lintegral_withDensity_eq_lintegral_mul₀ hmeasG.aemeasurable (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    simp only [Pi.mul_apply]
    have hmeas_θ : Measurable fun θ : ℝ ↦ g (polarToChart z (r, θ)) :=
      hg.comp ((measurable_polarToChart z).comp (measurable_const.prodMk measurable_id))
    rw [← lintegral_const_mul (ENNReal.ofReal (2 * Real.pi)⁻¹) hmeas_θ,
      ← lintegral_const_mul (gammaPDF 2 ε r) (hmeas_θ.const_mul _)]
    refine lintegral_congr fun θ ↦ ?_
    ring
  have hRHS :
      ∫⁻ w, planarLaplacePDF ε z w * g w =
        ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          (ENNReal.ofReal ((2 * Real.pi)⁻¹) * gammaPDF 2 ε r) * g (polarToChart z (r, θ)) := by
    have htrans :
        ∫⁻ w, planarLaplacePDF ε z w * g w =
          ∫⁻ u, planarLaplacePDF ε 0 u * g (z + u) := by
      rw [← (measurePreserving_add_left volume z).lintegral_comp_emb
        (Homeomorph.addLeft z).measurableEmbedding]
      refine lintegral_congr fun u ↦ ?_
      simp [add_sub_cancel_left]
    rw [htrans, ← volume_preserving_euclideanFinTwoEquivProd.symm.lintegral_comp_emb
      euclideanFinTwoEquivProd.symm.measurableEmbedding, ← lintegral_comp_polarCoord_symm]
    have hcongr :
        ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
            (planarLaplacePDF ε 0 (euclideanFinTwoEquivProd.symm (polarCoord.symm p)) *
              g (z + euclideanFinTwoEquivProd.symm (polarCoord.symm p))) =
          ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
            (ENNReal.ofReal ((2 * Real.pi)⁻¹) * gammaPDF 2 ε p.1) * g (polarToChart z p) := by
      rw [polarCoord_target]
      refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
      change ENNReal.ofReal p.1 *
          (planarLaplacePDF ε 0 (euclideanFinTwoEquivProd.symm (polarCoord.symm (p.1, p.2))) *
            g (z + euclideanFinTwoEquivProd.symm (polarCoord.symm (p.1, p.2)))) =
        (ENNReal.ofReal ((2 * Real.pi)⁻¹) * gammaPDF 2 ε p.1) * g (polarToChart z (p.1, p.2))
      rw [← mul_assoc, ofReal_mul_planarLaplacePDF_polar hp.1, polarToChart_eq]
    have hmeasF : Measurable fun p : ℝ × ℝ ↦
        (ENNReal.ofReal ((2 * Real.pi)⁻¹) * gammaPDF 2 ε p.1) * g (polarToChart z p) :=
      (measurable_const.mul (hmeasG.comp measurable_fst)).mul
        (hg.comp (measurable_polarToChart z))
    rw [hcongr, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ hmeasF.aemeasurable]
  exact hLHS.trans hRHS.symm

/-- For $\varepsilon > 0$ and any $z \in \mathbb{R}^2$, the planar Laplace density integrates to
$1$ over $\mathbb{R}^2$. -/
theorem lintegral_planarLaplacePDF_eq_one {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ∫⁻ z', planarLaplacePDF ε z z' = 1 := by
  have hprob := isProbabilityMeasure_polarIooMeasure hε
  have h := lintegral_polarToChart_Ioo hε z (g := fun _ ↦ 1) measurable_const
  simpa using h.symm

/-- For $\varepsilon > 0$ and any $z \in \mathbb{R}^2$, `planarLaplaceMeasure ε z` is a
probability measure. -/
theorem isProbabilityMeasure_planarLaplaceMeasure {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin 2)) :
    IsProbabilityMeasure (planarLaplaceMeasure ε z) := by
  refine ⟨?_⟩
  rw [planarLaplaceMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_planarLaplacePDF_eq_one hε z]

/-- For $\varepsilon > 0$, the planar Laplace mechanism on $\mathbb{R}^2$ satisfies
$\varepsilon$-chart location indistinguishability with respect to Euclidean distance. -/
theorem planarLaplace_satisfiesCLI {ε : ℝ} (hε : 0 < ε) :
    SatisfiesCLI dist (planarLaplaceMeasure ε) ε := by
  refine satisfiesCLI_of_density_le
    (fun z ↦ planarLaplaceMeasure_def ε z)
    (fun z ↦ isProbabilityMeasure_planarLaplaceMeasure hε z)
    (fun z z' w ↦ ?_)
  rw [planarLaplacePDFReal_def, planarLaplacePDFReal_def]
  have htri : ‖w - z'‖ ≤ dist z z' + ‖w - z‖ := by
    calc
      ‖w - z'‖ = dist w z' := (dist_eq_norm w z').symm
      _ ≤ dist w z + dist z z' := dist_triangle w z z'
      _ = dist z z' + ‖w - z‖ := by rw [add_comm, dist_eq_norm w z]
  have hexp : Real.exp (-ε * ‖w - z‖) ≤ Real.exp (ε * dist z z') * Real.exp (-ε * ‖w - z'‖) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc
    (ε ^ 2 / (2 * Real.pi)) * Real.exp (-ε * ‖w - z‖)
        ≤ (ε ^ 2 / (2 * Real.pi)) * (Real.exp (ε * dist z z') * Real.exp (-ε * ‖w - z'‖)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = Real.exp (ε * dist z z') * ((ε ^ 2 / (2 * Real.pi)) * Real.exp (-ε * ‖w - z'‖)) := by
          ring

/-- For $\varepsilon > 0$, the planar Laplace mechanism on $\mathbb{R}^2$ satisfies
$\varepsilon$-geo-indistinguishability. -/
theorem planarLaplace_satisfiesGI {ε : ℝ} (hε : 0 < ε) :
    SatisfiesGI (planarLaplaceMeasure ε) ε := by
  rw [satisfiesGI_iff]
  exact (satisfiesCLI_iff dist (planarLaplaceMeasure ε) ε).mp (planarLaplace_satisfiesCLI hε)

/-- Within protection radius $r$, the planar Laplace mechanism with privacy budget
$\varepsilon > 0$ satisfies $\ell$-privacy with privacy loss $\ell = \varepsilon r$:
$\Pr[\mathrm{PL}_\varepsilon(z) \in S] \le e^{\varepsilon r}
\Pr[\mathrm{PL}_\varepsilon(z') \in S]$ whenever `dist z z' ≤ r`. -/
theorem planarLaplace_ell_privacy_within_radius {ε r : ℝ} (hε : 0 < ε)
    {z z' : EuclideanSpace ℝ (Fin 2)} (hr : dist z z' ≤ r)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) :
    (planarLaplaceMeasure ε z).real S ≤
      Real.exp (ε * r) * (planarLaplaceMeasure ε z').real S :=
  (planarLaplace_satisfiesGI hε).ell_privacy_within_radius hε.le hr hS

/-- Polar coordinate sampling on $(-\pi, \pi]$: for $\varepsilon > 0$, pushing forward
$\mathrm{Gamma}(2, \varepsilon) \otimes \mathrm{Uniform}(-\pi, \pi)$ along `polarToChart z` yields
`planarLaplaceMeasure ε z`. -/
theorem planarLaplaceMeasure_eq_map_polar_Ioo {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ((gammaMeasure 2 ε).prod (TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi)).map
        (polarToChart z) =
      planarLaplaceMeasure ε z := by
  ext S hS
  rw [Measure.map_apply (measurable_polarToChart z) hS, planarLaplaceMeasure_apply]
  have hind := lintegral_polarToChart_Ioo hε z (g := S.indicator 1)
    (measurable_const.indicator hS)
  have h1 : (fun p : ℝ × ℝ ↦ S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
      (polarToChart z p)) = (polarToChart z ⁻¹' S).indicator 1 := rfl
  have h2 : (fun w : EuclideanSpace ℝ (Fin 2) ↦
      planarLaplacePDF ε z w * S.indicator 1 w) = S.indicator (planarLaplacePDF ε z) := by
    ext w
    by_cases hw : w ∈ S <;> simp [hw]
  rw [polarIooMeasure, h1, h2, lintegral_indicator_one ((measurable_polarToChart z) hS),
    lintegral_indicator hS] at hind
  exact hind

private lemma setLIntegral_Ioc_neg_pi_pi_eq_zero_two_pi {f : ℝ → ℝ≥0∞}
    (hper : ∀ θ, f (θ + 2 * Real.pi) = f θ) :
    ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi, f θ =
      ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), f θ := by
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hdisj1 : Disjoint (Set.Ioc (-Real.pi) 0) (Set.Ioc 0 Real.pi) :=
    Set.disjoint_iff_forall_ne.mpr fun _ hx _ hy _ ↦ by linarith [hx.2, hy.1]
  have hdisj2 : Disjoint (Set.Ioc 0 Real.pi) (Set.Ioc Real.pi (2 * Real.pi)) :=
    Set.disjoint_iff_forall_ne.mpr fun _ hx _ hy _ ↦ by linarith [hx.2, hy.1]
  have hsplit1 :
      ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi, f θ =
        (∫⁻ θ in Set.Ioc (-Real.pi) 0, f θ) + ∫⁻ θ in Set.Ioc 0 Real.pi, f θ := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (by linarith) hpi,
      lintegral_union measurableSet_Ioc hdisj1]
  have hsplit2 :
      ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), f θ =
        (∫⁻ θ in Set.Ioc 0 Real.pi, f θ) + ∫⁻ θ in Set.Ioc Real.pi (2 * Real.pi), f θ := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc hpi (by linarith),
      lintegral_union measurableSet_Ioc hdisj2]
  have hshift :
      ∫⁻ θ in Set.Ioc (-Real.pi) 0, f θ =
        ∫⁻ θ in Set.Ioc Real.pi (2 * Real.pi), f θ := by
    have hpre : (fun θ : ℝ ↦ θ + 2 * Real.pi) ⁻¹' Set.Ioc Real.pi (2 * Real.pi) =
        Set.Ioc (-Real.pi) 0 := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_Ioc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    calc
      ∫⁻ θ in Set.Ioc (-Real.pi) 0, f θ
          = ∫⁻ θ in Set.Ioc (-Real.pi) 0, f (θ + 2 * Real.pi) := by
              simp_rw [hper]
      _ = ∫⁻ θ in (fun θ : ℝ ↦ θ + 2 * Real.pi) ⁻¹' Set.Ioc Real.pi (2 * Real.pi),
            f (θ + 2 * Real.pi) := by
              rw [hpre]
      _ = ∫⁻ θ in Set.Ioc Real.pi (2 * Real.pi), f θ :=
            (measurePreserving_add_right volume (2 * Real.pi)).setLIntegral_comp_preimage_emb
              (Homeomorph.addRight (2 * Real.pi)).measurableEmbedding f
              (Set.Ioc Real.pi (2 * Real.pi))
  rw [hsplit1, hsplit2, hshift, add_comm]

/-- Polar coordinate sampling on $[0, 2\pi)$: for $\varepsilon > 0$, pushing forward
$\mathrm{Gamma}(2, \varepsilon) \otimes \mathrm{Uniform}(0, 2\pi)$ along `polarToChart z` yields
`planarLaplaceMeasure ε z`. -/
theorem planarLaplaceMeasure_eq_map_polar {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ((gammaMeasure 2 ε).prod (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))).map
        (polarToChart z) =
      planarLaplaceMeasure ε z := by
  rw [← planarLaplaceMeasure_eq_map_polar_Ioo hε z]
  have hprob := isProbabilityMeasure_polarIooMeasure hε
  have hprobΘ₁ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by positivity)
  ext S hS
  rw [Measure.map_apply (measurable_polarToChart z) hS,
    Measure.map_apply (measurable_polarToChart z) hS,
    ← lintegral_indicator_one ((measurable_polarToChart z) hS),
    ← lintegral_indicator_one ((measurable_polarToChart z) hS)]
  have hmeas : Measurable
      (fun p : ℝ × ℝ ↦ (polarToChart z ⁻¹' S).indicator (1 : ℝ × ℝ → ℝ≥0∞) p) :=
    measurable_const.indicator ((measurable_polarToChart z) hS)
  rw [lintegral_prod _ hmeas.aemeasurable, lintegral_prod _ hmeas.aemeasurable]
  refine lintegral_congr fun r ↦ ?_
  have hper : ∀ θ : ℝ,
      (polarToChart z ⁻¹' S).indicator (1 : ℝ × ℝ → ℝ≥0∞) (r, θ + 2 * Real.pi) =
        (polarToChart z ⁻¹' S).indicator (1 : ℝ × ℝ → ℝ≥0∞) (r, θ) := by
    intro θ
    have hpt : polarToChart z (r, θ + 2 * Real.pi) = polarToChart z (r, θ) := by
      simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
    by_cases hmem : polarToChart z (r, θ) ∈ S
    · have hmem' : (r, θ + 2 * Real.pi) ∈ polarToChart z ⁻¹' S := by
        rw [Set.mem_preimage, hpt]
        exact hmem
      change (r, θ) ∈ polarToChart z ⁻¹' S at hmem
      rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem]
      rfl
    · have hmem' : (r, θ + 2 * Real.pi) ∉ polarToChart z ⁻¹' S := by
        rw [Set.mem_preimage, hpt]
        exact hmem
      change (r, θ) ∉ polarToChart z ⁻¹' S at hmem
      rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem]
  have hlen1 : (2 * Real.pi : ℝ) - 0 = 2 * Real.pi := sub_zero _
  have hlen2 : Real.pi - (-Real.pi) = 2 * Real.pi := by ring
  rw [TauCeti.Probability.uniformMeasure_eq_smul, TauCeti.Probability.uniformMeasure_eq_smul,
    lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul, hlen1, hlen2,
    setLIntegral_Ioc_neg_pi_pi_eq_zero_two_pi hper]

/-- The Euclidean perturbation distance $z' \mapsto \|z' - z\|_2$ is integrable under the
planar Laplace measure for $\varepsilon > 0$. -/
theorem integrable_norm_sub_planarLaplaceMeasure {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun z' ↦ ‖z' - z‖) (planarLaplaceMeasure ε z) := by
  have hprob := isProbabilityMeasure_polarIooMeasure hε
  rw [← planarLaplaceMeasure_eq_map_polar_Ioo hε z,
    integrable_map_measure (by fun_prop) (measurable_polarToChart z).aemeasurable]
  have hint : Integrable (fun p : ℝ × ℝ ↦ |p.1|) (polarIooMeasure ε) := by
    have h1 : Integrable (fun r : ℝ ↦ r ^ 1) (gammaMeasure 2 ε) :=
      TauCeti.Probability.integrable_pow_gammaMeasure (by norm_num) hε 1
    simpa [Real.norm_eq_abs] using
      (h1.comp_fst (ν := TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi)).norm
  exact hint.congr (Filter.Eventually.of_forall fun p ↦ (norm_polarToChart_sub z p).symm)

/-- Expected Euclidean perturbation distance of the planar Laplace mechanism: for
$\varepsilon > 0$ and any $z \in \mathbb{R}^2$,
$\int \|z' - z\|_2 \, d\mathrm{PL}_\varepsilon(z)(z') = \frac{2}{\varepsilon}$. -/
theorem integral_norm_sub_planarLaplaceMeasure {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ∫ z', ‖z' - z‖ ∂(planarLaplaceMeasure ε z) = 2 / ε := by
  have hprob := isProbabilityMeasure_polarIooMeasure hε
  have hprobΘ := isProbabilityMeasure_uniformIoo
  rw [← planarLaplaceMeasure_eq_map_polar_Ioo hε z,
    integral_map (measurable_polarToChart z).aemeasurable (by fun_prop)]
  have hae : ∀ᵐ p ∂(polarIooMeasure ε), ‖polarToChart z p - z‖ = p.1 := by
    filter_upwards [ae_pos_fst_polarIooMeasure hε] with p hp
    exact (norm_polarToChart_sub z p).trans (abs_of_pos hp)
  rw [integral_congr_ae hae, integral_fun_fst (fun r : ℝ ↦ r), probReal_univ, one_smul]
  exact TauCeti.Probability.integral_id_gammaMeasure (by norm_num) hε

/-- The squared Euclidean perturbation distance $z' \mapsto \|z' - z\|_2^2$ is integrable under
the planar Laplace measure for $\varepsilon > 0$. -/
theorem integrable_norm_sq_sub_planarLaplaceMeasure {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun z' ↦ ‖z' - z‖ ^ 2) (planarLaplaceMeasure ε z) := by
  have hprob := isProbabilityMeasure_polarIooMeasure hε
  rw [← planarLaplaceMeasure_eq_map_polar_Ioo hε z,
    integrable_map_measure (by fun_prop) (measurable_polarToChart z).aemeasurable]
  have heq : (fun p : ℝ × ℝ ↦ ‖polarToChart z p - z‖ ^ 2) = fun p : ℝ × ℝ ↦ p.1 ^ 2 := by
    ext p
    rw [norm_polarToChart_sub z p, sq_abs]
  change Integrable (fun p : ℝ × ℝ ↦ ‖polarToChart z p - z‖ ^ 2) (polarIooMeasure ε)
  rw [heq]
  have h2 := TauCeti.Probability.integrable_pow_gammaMeasure (a := (2 : ℝ)) (r := ε)
    (by norm_num) hε 2
  exact h2.comp_fst (ν := TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi)

/-- Second moment of the Euclidean perturbation distance of the planar Laplace mechanism: for
$\varepsilon > 0$ and any $z \in \mathbb{R}^2$,
$\int \|z' - z\|_2^2 \, d\mathrm{PL}_\varepsilon(z)(z') = \frac{6}{\varepsilon^2}$. -/
theorem integral_norm_sq_sub_planarLaplaceMeasure {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ∫ z', ‖z' - z‖ ^ 2 ∂(planarLaplaceMeasure ε z) = 6 / ε ^ 2 := by
  have hprob := isProbabilityMeasure_polarIooMeasure hε
  have hprobΘ := isProbabilityMeasure_uniformIoo
  rw [← planarLaplaceMeasure_eq_map_polar_Ioo hε z,
    integral_map (measurable_polarToChart z).aemeasurable (by fun_prop)]
  have heq : (fun p : ℝ × ℝ ↦ ‖polarToChart z p - z‖ ^ 2) = fun p : ℝ × ℝ ↦ p.1 ^ 2 := by
    ext p
    rw [norm_polarToChart_sub z p, sq_abs]
  change ∫ p : ℝ × ℝ, ‖polarToChart z p - z‖ ^ 2 ∂(polarIooMeasure ε) = 6 / ε ^ 2
  rw [heq, integral_fun_fst (fun r : ℝ ↦ r ^ 2), probReal_univ, one_smul]
  have hsq := TauCeti.Probability.integral_sq_gammaMeasure (a := (2 : ℝ)) (r := ε)
    (by norm_num) hε
  norm_num at hsq
  exact hsq

end PolarSamplingAndMoments

end Papers.arxiv_2606_03571
