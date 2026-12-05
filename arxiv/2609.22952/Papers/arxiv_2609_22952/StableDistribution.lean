module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomvelo Karabo Sibisi, Sibusiso Sibisi,
   "Representation-free Densities of Ratios and Powers of Stable Variables", arXiv:2609.22952,
   https://arxiv.org/abs/2609.22952. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MainardiWrightMoments

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Positive Stable Distribution, Scaling, and Power Densities

Formalizes Definition 1 (`def:stable`), Remark `rem:stableProperty`, and the density formulas of
Proposition 2 (`prop:stablePowerDensity`, equations `eq:stablePowerDensity` and `eq:MLDensity`)
from Section 2 (`sec:prelim`) of Sibisi and Sibisi, *Representation-free Densities of Ratios and
Powers of Stable Variables* (`arXiv:2609.22952`).

## Main declarations

* `Papers.arxiv_2609_22952.fα`, `Papers.arxiv_2609_22952.stableLaw`: positive stable
  density $f_\alpha(t \mid z)$ and law $S_{\alpha;z}$ backed by
  `ProbabilityTheory.stableSubDensity` and `ProbabilityTheory.stableSubMeasure`.
* `Papers.arxiv_2609_22952.laplace_fα`, `Papers.arxiv_2609_22952.laplace_stableLaw`,
  `Papers.arxiv_2609_22952.fα_scaling`, `Papers.arxiv_2609_22952.mul_fα_eq_fα_one`,
  `Papers.arxiv_2609_22952.fα_eq_rpow_mul_mWright`: Laplace transform, scaling identities, and
  bridge to Mainardi's $M$-Wright function `Real.mWright`.
* `Papers.arxiv_2609_22952.mlLaw`, `Papers.arxiv_2609_22952.stablePowerDensity`,
  `Papers.arxiv_2609_22952.mlDensity`, `Papers.arxiv_2609_22952.stablePowerDensity_eq_fα_one`,
  `Papers.arxiv_2609_22952.mlDensity_eq_fα_one`,
  `Papers.arxiv_2609_22952.mlDensity_eq_mul_mWright`: densities and pushforward laws of
  $S_{\alpha;z}^{-\beta}$ and the Mittag-Leffler variable $M_{\alpha;z} = S_{\alpha;z}^{-\alpha}$.

## Source correspondence

* `Stable_rv_Products_2026.tex`:
  - `def:stable`, `eq:stableLT`, `rem:stableProperty` (L253-269)
  - `prop:stablePowerDensity`, `eq:stablePowerDensity`, `eq:MLDensity` (L352-386)

## Formalization Notes

None in Definition 1 or the density statements of Proposition 2.
-/

public section

namespace Papers.arxiv_2609_22952

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

/-! ### Definition 1 & Scaling (`def:stable`, `rem:stableProperty`) -/

/-- Positive $\alpha$-stable density $f_\alpha(t \mid z)$ for $0 < \alpha < 1$, $z > 0$,
realized via `ProbabilityTheory.stableSubDensity (2 * α) z t`. -/
def fα (α z t : ℝ) : ℝ :=
  ProbabilityTheory.stableSubDensity (2 * α) z t

/-- Definitional unfolding of `fα`. -/
lemma fα_def (α z t : ℝ) :
    fα α z t = ProbabilityTheory.stableSubDensity (2 * α) z t := by rfl

/-- Evaluation lemma for `fα`. -/
@[simp]
lemma fα_apply (α z t : ℝ) :
    fα α z t = ProbabilityTheory.stableSubDensity (2 * α) z t := by rfl

/-- Law of the positive $\alpha$-stable variable $S_{\alpha;z}$ (`0 < α < 1`, `0 < z`). -/
def stableLaw (α z : ℝ) : Measure ℝ :=
  ProbabilityTheory.stableSubMeasure (2 * α) z

/-- Definitional unfolding of `stableLaw`. -/
lemma stableLaw_def (α z : ℝ) :
    stableLaw α z = ProbabilityTheory.stableSubMeasure (2 * α) z := by rfl

/-- Evaluation lemma for `stableLaw`. -/
@[simp]
lemma stableLaw_apply (α z : ℝ) :
    stableLaw α z = ProbabilityTheory.stableSubMeasure (2 * α) z := by rfl

/-- Nonnegativity of `fα`. -/
lemma fα_nonneg (α z t : ℝ) : 0 ≤ fα α z t := by
  rw [fα_apply]
  exact ProbabilityTheory.stableSubDensity_nonneg (2 * α) z t

/-- Strict positivity characterization of `fα` on `(0, ∞)`. -/
lemma fα_pos_iff {α z t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    0 < fα α z t ↔ 0 < t := by
  rw [fα_apply]
  exact ProbabilityTheory.stableSubDensity_pos_iff (by linarith) (by linarith) hz

/-- Vanishing of `fα` on `(-∞, 0]`. -/
lemma fα_of_nonpos {α z t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : t ≤ 0) :
    fα α z t = 0 := by
  rw [fα_apply]
  exact ProbabilityTheory.stableSubDensity_of_nonpos_right (by linarith) (by linarith) z ht

/-- Continuity of `t ↦ fα α z t`. -/
@[fun_prop]
lemma continuous_fα (α z : ℝ) : Continuous (fα α z) :=
  ProbabilityTheory.continuous_stableSubDensity (2 * α) z

/-- Measurability of `t ↦ fα α z t`. -/
@[fun_prop]
lemma measurable_fα (α z : ℝ) : Measurable (fα α z) :=
  ProbabilityTheory.measurable_stableSubDensity (2 * α) z

/-- Joint measurability of `(z, t) ↦ fα α z t`. -/
lemma measurable_uncurry_fα {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Measurable (Function.uncurry (fα α)) := by
  have heq : Function.uncurry (fα α) =
      Function.uncurry (ProbabilityTheory.stableSubDensity (2 * α)) := by
    ext ⟨z, t⟩; exact fα_apply α z t
  rw [heq]
  exact ProbabilityTheory.measurable_uncurry_stableSubDensity (by linarith) (by linarith)

/-- Global Lebesgue integrability of `fα α z`. -/
lemma integrable_fα (α z : ℝ) : Integrable (fα α z) := by
  rw [show fα α z = ProbabilityTheory.stableSubDensity (2 * α) z from funext (fα_apply α z)]
  exact ProbabilityTheory.integrable_stableSubDensity (2 * α) z

/-- Half-line integrability of `fα α z` on `(0, ∞)`. -/
lemma integrableOn_fα (α z : ℝ) : IntegrableOn (fα α z) (Ioi 0) := by
  rw [show fα α z = ProbabilityTheory.stableSubDensity (2 * α) z from funext (fα_apply α z)]
  exact ProbabilityTheory.integrableOn_stableSubDensity (2 * α) z

/-- `stableLaw α z` is a probability measure for `0 < α < 1`. -/
lemma isProbabilityMeasure_stableLaw {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z : ℝ) :
    IsProbabilityMeasure (stableLaw α z) :=
  ProbabilityTheory.isProbabilityMeasure_stableSubMeasure (by linarith) (by linarith) z

/-- `stableLaw α z` gives zero mass to `(-∞, 0)`. -/
lemma stableLaw_Iio_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z : ℝ) :
    stableLaw α z (Iio 0) = 0 :=
  ProbabilityTheory.stableSubMeasure_Iio_zero (by linarith) (by linarith) z

/-- `stableLaw α z` gives zero mass to `(-∞, 0]`. -/
lemma stableLaw_Iic_zero {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    stableLaw α z (Iic 0) = 0 := by
  rw [stableLaw_apply,
    ProbabilityTheory.stableSubMeasure_eq_withDensity (by linarith) (by linarith) hz,
    withDensity_apply _ measurableSet_Iic]
  refine (setLIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ 0) fun t ht ↦ ?_).trans
    lintegral_zero
  rw [ProbabilityTheory.stableSubDensity_of_nonpos_right (by linarith) (by linarith) z ht,
    ENNReal.ofReal_zero]

/-- Lebesgue density representation of `stableLaw α z`. -/
lemma stableLaw_eq_withDensity {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    stableLaw α z = volume.withDensity (fun t ↦ ENNReal.ofReal (fα α z t)) :=
  ProbabilityTheory.stableSubMeasure_eq_withDensity (by linarith) (by linarith) hz

/-- Expectation formula against `stableLaw α z` as an improper integral on `(0, ∞)`. -/
lemma integral_stableLaw_eq {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (g : ℝ → ℝ) :
    ∫ t, g t ∂(stableLaw α z) = ∫ t in Ioi 0, g t * fα α z t :=
  ProbabilityTheory.integral_stableSubMeasure_eq_setIntegral (by linarith) (by linarith) hz g

/-- Unit mass of `fα α z` on `(0, ∞)`. -/
lemma setIntegral_fα_Ioi {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    ∫ t in Ioi 0, fα α z t = 1 := by
  simp only [fα_apply]
  exact ProbabilityTheory.setIntegral_stableSubDensity_Ioi (by linarith) (by linarith) hz

/-- Definition 1 (`def:stable`, `eq:stableLT`): Laplace transform of the positive stable density
$\int_0^\infty e^{-x t} f_\alpha(t \mid z)\,dt = e^{-z x^\alpha}$ for $x \ge 0$. -/
theorem laplace_fα {α z x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hx : 0 ≤ x) :
    ∫ t in Ioi 0, Real.exp (-(x * t)) * fα α z t = Real.exp (-(z * x ^ α)) := by
  simpa [fα_apply, show (2 * α) / 2 = α by ring] using
    ProbabilityTheory.laplace_stableSubDensity (by linarith : 0 < 2 * α)
      (by linarith : 2 * α < 2) hz hx

/-- Definition 1 (`def:stable`, `eq:stableLT`): Laplace transform of `stableLaw α z`. -/
theorem laplace_stableLaw {α z x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hx : 0 ≤ x) :
    ∫ t, Real.exp (-(x * t)) ∂(stableLaw α z) = Real.exp (-(z * x ^ α)) := by
  rw [integral_stableLaw_eq hα0 hα1 hz]
  exact laplace_fα hα0 hα1 hz hx

private lemma continuous_eq_of_withDensity_eq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (h : volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) :
    ∀ x, f x = g x := by
  have hae : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[volume] fun x ↦ ENNReal.ofReal (g x) :=
    (withDensity_eq_iff_of_sigmaFinite hf.measurable.ennreal_ofReal.aemeasurable
      hg.measurable.ennreal_ofReal.aemeasurable).mp h
  have hae_r : f =ᵐ[volume] g := by
    filter_upwards [hae] with x hx
    exact (ENNReal.ofReal_eq_ofReal_iff (hf0 x) (hg0 x)).mp hx
  exact fun x ↦ congrFun (Measure.eq_of_ae_eq hae_r hf hg) x

/-- Remark (`rem:stableProperty`), part 1: scaling relation
$f_\alpha(t \mid z) = f_\alpha(t z^{-1/\alpha} \mid 1)\, z^{-1/\alpha}$. -/
theorem fα_scaling {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (t : ℝ) :
    fα α z t = fα α 1 (t * z ^ (-(1 / α))) * z ^ (-(1 / α)) := by
  set c : ℝ := z ^ (1 / α)
  have hc : 0 < c := Real.rpow_pos_of_pos hz _
  have hcinv : c⁻¹ = z ^ (-(1 / α)) := by
    dsimp [c]; rw [Real.rpow_neg hz.le]
  have hmap := ProbabilityTheory.stableSubMeasure_map_scale
    (by linarith : 0 < 2 * α) (by linarith : 2 * α < 2) hz
  rw [show (2 : ℝ) / (2 * α) = 1 / α by field_simp [hα0.ne']] at hmap
  have h1 : ProbabilityTheory.stableSubMeasure (2 * α) 1 =
      volume.withDensity (fun s ↦ ENNReal.ofReal (fα α 1 s)) :=
    ProbabilityTheory.stableSubMeasure_eq_withDensity (by linarith) (by linarith) one_pos
  have h2 : ProbabilityTheory.stableSubMeasure (2 * α) z =
      volume.withDensity (fun s ↦ ENNReal.ofReal (fα α z s)) :=
    ProbabilityTheory.stableSubMeasure_eq_withDensity (by linarith) (by linarith) hz
  have hm : Measurable (fun s : ℝ ↦ c * s) := measurable_const.mul measurable_id
  have hmap_wd :
      (volume.withDensity fun s ↦ ENNReal.ofReal (fα α 1 s)).map (fun s ↦ c * s) =
        volume.withDensity (fun s ↦ ENNReal.ofReal (fα α 1 (s * c⁻¹) * c⁻¹)) := by
    ext A hA
    rw [Measure.map_apply hm hA, withDensity_apply _ (hm hA), withDensity_apply _ hA]
    have hinv_inj : InjOn (fun s : ℝ ↦ c * s) ((fun s : ℝ ↦ c * s) ⁻¹' A) :=
      fun a _ b _ hab ↦ mul_left_cancel₀ hc.ne' hab
    have him : (fun s : ℝ ↦ c * s) '' ((fun s : ℝ ↦ c * s) ⁻¹' A) = A := by
      ext y; refine ⟨?_, fun hy ↦ ⟨c⁻¹ * y, ?_, ?_⟩⟩
      · rintro ⟨s, hs, rfl⟩; exact hs
      · simpa [mul_inv_cancel_left₀ hc.ne'] using hy
      · simp [mul_inv_cancel_left₀ hc.ne']
    have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul (hm hA)
      (fun s _ ↦ ((hasDerivAt_id' s).const_mul c).hasDerivWithinAt)
      hinv_inj (fun y ↦ ENNReal.ofReal (fα α 1 (y * c⁻¹) * c⁻¹))
    rw [him] at hchg
    rw [hchg]
    refine setLIntegral_congr_fun (hm hA) fun s _ ↦ ?_
    simp only [mul_one, abs_of_pos hc]
    rw [← ENNReal.ofReal_mul hc.le]
    congr 1
    rw [show c * s * c⁻¹ = s by field_simp [hc.ne']]; field_simp [hc.ne']
  rw [h1, h2, hmap_wd] at hmap
  have hcont_r : Continuous (fun s : ℝ ↦ fα α 1 (s * c⁻¹) * c⁻¹) :=
    ((continuous_fα α 1).comp (continuous_id.mul continuous_const)).mul continuous_const
  have hnn_r : ∀ s : ℝ, 0 ≤ fα α 1 (s * c⁻¹) * c⁻¹ :=
    fun s ↦ mul_nonneg (fα_nonneg α 1 _) (inv_nonneg.mpr hc.le)
  have heq := continuous_eq_of_withDensity_eq hcont_r (continuous_fα α z) hnn_r (fα_nonneg α z)
    hmap t
  rw [← hcinv, ← heq]

/-- Remark (`rem:stableProperty`), part 2: $t f_\alpha(t \mid z) = f_\alpha(1 \mid z t^{-\alpha})$
for $t > 0$. -/
theorem mul_fα_eq_fα_one {α z t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (ht : 0 < t) :
    t * fα α z t = fα α (z * t ^ (-α)) 1 := by
  have hzt : 0 < z * t ^ (-α) := mul_pos hz (Real.rpow_pos_of_pos ht _)
  rw [fα_scaling hα0 hα1 hzt 1, fα_scaling hα0 hα1 hz t]
  have hpow : (z * t ^ (-α)) ^ (-(1 / α)) = t * z ^ (-(1 / α)) := by
    rw [Real.mul_rpow hz.le (Real.rpow_nonneg ht.le _),
      ← Real.rpow_mul ht.le, show -α * -(1 / α) = 1 by field_simp [hα0.ne'],
      Real.rpow_one, mul_comm]
  rw [one_mul, hpow]
  ring

/-- Bridge to Mainardi's $M$-Wright function: for $0 < \alpha < 1$, $z > 0$, $t > 0$,
$$f_\alpha(t \mid z) = \alpha z t^{-(\alpha + 1)} M_\alpha(z t^{-\alpha}).$$ -/
theorem fα_eq_rpow_mul_mWright {α z t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (ht : 0 < t) :
    fα α z t = α * z * t ^ (-(α + 1)) * Real.mWright α (z * t ^ (-α)) := by
  have hw : 0 < z * t ^ (-α) := mul_pos hz (Real.rpow_pos_of_pos ht _)
  have hm := Real.mWright_eq_rpow_mul_stableSubDensity hα0 hα1 hw
  have hneg : (z * t ^ (-α)) ^ (-1 / α) = t * z ^ (-(1 / α)) := by
    rw [Real.mul_rpow hz.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le,
      show -α * (-1 / α) = 1 by field_simp [hα0.ne'], Real.rpow_one, neg_div, mul_comm]
  rw [hneg] at hm
  have h1 : fα α 1 (t * z ^ (-(1 / α))) =
      α * (z * t ^ (-α)) ^ (1 + 1 / α) * Real.mWright α (z * t ^ (-α)) := by
    rw [hm]
    have hne : α * (z * t ^ (-α)) ^ (1 + 1 / α) ≠ 0 := by positivity
    rw [fα_apply, mul_inv_cancel_left₀ hne]
  rw [fα_scaling hα0 hα1 hz t, h1]
  have hpow_z : (z * t ^ (-α)) ^ (1 + 1 / α) * z ^ (-(1 / α)) = z * t ^ (-(α + 1)) := by
    rw [Real.mul_rpow hz.le (Real.rpow_nonneg ht.le _),
      ← Real.rpow_mul ht.le, show -α * (1 + 1 / α) = -(α + 1) by field_simp [hα0.ne'],
      mul_assoc, mul_comm (t ^ (-(α + 1))), ← mul_assoc,
      ← Real.rpow_add hz, show 1 + 1 / α + -(1 / α) = 1 by ring, Real.rpow_one]
  calc (α * (z * t ^ (-α)) ^ (1 + 1 / α) * Real.mWright α (z * t ^ (-α))) * z ^ (-(1 / α))
      = α * ((z * t ^ (-α)) ^ (1 + 1 / α) * z ^ (-(1 / α))) * Real.mWright α (z * t ^ (-α)) := by
        ring
    _ = α * z * t ^ (-(α + 1)) * Real.mWright α (z * t ^ (-α)) := by rw [hpow_z]; ring

/-! ### Mittag-Leffler Law and Power Densities (`prop:stablePowerDensity`) -/

/-- Probability law of the Sibisi–Sibisi Mittag-Leffler variable
$M_{\alpha;z} = S_{\alpha;z}^{-\alpha}$. -/
def mlLaw (α z : ℝ) : Measure ℝ :=
  (stableLaw α z).map (fun t ↦ t ^ (-α))

/-- Definitional unfolding of `mlLaw`. -/
lemma mlLaw_def (α z : ℝ) : mlLaw α z = (stableLaw α z).map (fun t ↦ t ^ (-α)) := by rfl

/-- Evaluation lemma for `mlLaw`. -/
@[simp]
lemma mlLaw_apply (α z : ℝ) : mlLaw α z = (stableLaw α z).map (fun t ↦ t ^ (-α)) := by rfl

/-- Lebesgue density of $S_{\alpha;z}^{-\beta}$ ($\beta > 0$):
$\frac{1}{\beta t} f_\alpha(t^{-1/\beta} \mid z)\, t^{-1/\beta}$ for $t > 0$ and $0$ for
$t \le 0$. -/
def stablePowerDensity (α z β t : ℝ) : ℝ :=
  if 0 < t then (β * t)⁻¹ * fα α z (t ^ (-(1 / β))) * t ^ (-(1 / β)) else 0

/-- Definitional unfolding of `stablePowerDensity`. -/
lemma stablePowerDensity_def (α z β t : ℝ) :
    stablePowerDensity α z β t =
      if 0 < t then (β * t)⁻¹ * fα α z (t ^ (-(1 / β))) * t ^ (-(1 / β)) else 0 := by rfl

/-- Evaluation lemma for `stablePowerDensity`. -/
@[simp]
lemma stablePowerDensity_apply (α z β t : ℝ) :
    stablePowerDensity α z β t =
      if 0 < t then (β * t)⁻¹ * fα α z (t ^ (-(1 / β))) * t ^ (-(1 / β)) else 0 := by rfl

/-- Lebesgue density of $M_{\alpha;z} = S_{\alpha;z}^{-\alpha}$. -/
def mlDensity (α z t : ℝ) : ℝ :=
  stablePowerDensity α z α t

/-- Definitional unfolding of `mlDensity`. -/
lemma mlDensity_def (α z t : ℝ) : mlDensity α z t = stablePowerDensity α z α t := by rfl

/-- Evaluation lemma for `mlDensity`. -/
@[simp]
lemma mlDensity_apply (α z t : ℝ) : mlDensity α z t = stablePowerDensity α z α t := by rfl

/-- Nonnegativity of `stablePowerDensity` for `0 < β`. -/
lemma stablePowerDensity_nonneg {α z β : ℝ} (hβ : 0 < β) (t : ℝ) :
    0 ≤ stablePowerDensity α z β t := by
  rw [stablePowerDensity_apply]
  split_ifs with ht
  · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (mul_pos hβ ht).le) (fα_nonneg α z _))
      (Real.rpow_nonneg ht.le _)
  · exact le_rfl

/-- Measurability of `t ↦ stablePowerDensity α z β t`. -/
@[fun_prop]
lemma measurable_stablePowerDensity (α z β : ℝ) : Measurable (stablePowerDensity α z β) := by
  have heq : stablePowerDensity α z β = fun t : ℝ ↦
      if 0 < t then (β * t)⁻¹ * fα α z (t ^ (-(1 / β))) * t ^ (-(1 / β)) else 0 :=
    funext (stablePowerDensity_apply α z β)
  rw [heq]
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact ((measurable_const.mul measurable_id).inv.mul
    ((measurable_fα α z).comp (measurable_id.pow_const _))).mul
    (measurable_id.pow_const _)

/-- Nonnegativity of `mlDensity` for `0 < α`. -/
lemma mlDensity_nonneg {α : ℝ} (hα : 0 < α) (z t : ℝ) : 0 ≤ mlDensity α z t :=
  stablePowerDensity_nonneg hα t

/-- Measurability of `t ↦ mlDensity α z t`. -/
@[fun_prop]
lemma measurable_mlDensity (α z : ℝ) : Measurable (mlDensity α z) := by
  have heq : mlDensity α z = stablePowerDensity α z α := funext (mlDensity_apply α z)
  rw [heq]
  exact measurable_stablePowerDensity α z α

/-- Proposition 2 (`eq:stablePowerDensity`): alternative form
`stablePowerDensity α z β t = (β * t)⁻¹ * fα α (z * t ^ (α / β)) 1` for `t > 0`. -/
theorem stablePowerDensity_eq_fα_one {α z β t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (_hβ : 0 < β) (ht : 0 < t) :
    stablePowerDensity α z β t = (β * t)⁻¹ * fα α (z * t ^ (α / β)) 1 := by
  rw [stablePowerDensity_apply, ite_eq_left ht]
  set u : ℝ := t ^ (-(1 / β))
  have hu : 0 < u := Real.rpow_pos_of_pos ht _
  have hu_pow : u ^ (-α) = t ^ (α / β) := by
    dsimp [u]
    rw [← Real.rpow_mul ht.le]
    congr 1; ring
  have hmul := mul_fα_eq_fα_one hα0 hα1 hz hu
  rw [hu_pow] at hmul
  rw [mul_assoc, mul_comm (fα α z u) u, hmul]

/-- Proposition 2 (`eq:MLDensity`): `mlDensity α z t = (α * t)⁻¹ * fα α (z * t) 1` for `t > 0`. -/
theorem mlDensity_eq_fα_one {α z t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (ht : 0 < t) :
    mlDensity α z t = (α * t)⁻¹ * fα α (z * t) 1 := by
  rw [mlDensity_apply, stablePowerDensity_eq_fα_one hα0 hα1 hz hα0 ht, div_self hα0.ne',
    Real.rpow_one]

/-- Exact formula for `mlDensity` via `Real.mWright`:
`mlDensity α z t = z * Real.mWright α (z * t)` for `t > 0`. -/
theorem mlDensity_eq_mul_mWright {α z t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    (ht : 0 < t) :
    mlDensity α z t = z * Real.mWright α (z * t) := by
  rw [mlDensity_eq_fα_one hα0 hα1 hz ht, fα_eq_rpow_mul_mWright hα0 hα1 (mul_pos hz ht) one_pos]
  simp only [Real.one_rpow, mul_one]
  field_simp [hα0.ne', ht.ne']

/-- Pushforward law of $S_{\alpha;z}^{-\beta}$ equals
`volume.withDensity (ofReal ∘ stablePowerDensity)`. -/
theorem stablePowerLaw_eq_withDensity {α z β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (hβ : 0 < β) :
    (stableLaw α z).map (fun u ↦ u ^ (-β)) =
      volume.withDensity (fun t ↦ ENNReal.ofReal (stablePowerDensity α z β t)) := by
  ext A hA
  have hm : Measurable (fun u : ℝ ↦ u ^ (-β)) := measurable_id.pow_const (-β)
  rw [Measure.map_apply hm hA, stableLaw_eq_withDensity hα0 hα1 hz,
    withDensity_apply _ (hm hA), withDensity_apply _ hA]
  have hsplit_lhs : ∫⁻ u in (fun u : ℝ ↦ u ^ (-β)) ⁻¹' A, ENNReal.ofReal (fα α z u) =
      ∫⁻ u in Ioi (0 : ℝ) ∩ (fun u : ℝ ↦ u ^ (-β)) ⁻¹' A, ENNReal.ofReal (fα α z u) := by
    have hIoi : MeasurableSet (Ioi (0 : ℝ)) := measurableSet_Ioi
    have hadd := lintegral_add_compl (μ := volume.restrict ((fun u : ℝ ↦ u ^ (-β)) ⁻¹' A))
      (fun u ↦ ENNReal.ofReal (fα α z u)) hIoi
    have hzero : ∫⁻ u in (Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (fα α z u)
        ∂(volume.restrict ((fun u : ℝ ↦ u ^ (-β)) ⁻¹' A)) = 0 := by
      rw [Measure.restrict_restrict hIoi.compl]
      refine (setLIntegral_congr_fun (hIoi.compl.inter (hm hA)) (g := fun _ ↦ 0)
        fun u hu ↦ ?_).trans lintegral_zero
      rw [fα_of_nonpos hα0 hα1 (not_lt.mp hu.1), ENNReal.ofReal_zero]
    rw [hzero, add_zero, Measure.restrict_restrict hIoi] at hadd
    exact hadd.symm
  have hsplit_rhs : ∫⁻ t in A, ENNReal.ofReal (stablePowerDensity α z β t) =
      ∫⁻ t in Ioi (0 : ℝ) ∩ A, ENNReal.ofReal (stablePowerDensity α z β t) := by
    have hIoi : MeasurableSet (Ioi (0 : ℝ)) := measurableSet_Ioi
    have hadd := lintegral_add_compl (μ := volume.restrict A)
      (fun t ↦ ENNReal.ofReal (stablePowerDensity α z β t)) hIoi
    have hzero : ∫⁻ t in (Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (stablePowerDensity α z β t)
        ∂(volume.restrict A) = 0 := by
      rw [Measure.restrict_restrict hIoi.compl]
      refine (setLIntegral_congr_fun (hIoi.compl.inter hA) (g := fun _ ↦ 0)
        fun t ht ↦ ?_).trans lintegral_zero
      have hnt : ¬ 0 < t := mt mem_Ioi.mpr ht.1
      rw [stablePowerDensity_apply, ite_eq_right hnt, ENNReal.ofReal_zero]
    rw [hzero, add_zero, Measure.restrict_restrict hIoi] at hadd
    exact hadd.symm
  rw [hsplit_lhs, hsplit_rhs]
  let ψ : ℝ → ℝ := fun t ↦ t ^ (-(1 / β))
  let ψ' : ℝ → ℝ := fun t ↦ -(1 / β) * t ^ (-(1 / β) - 1)
  have hψ_inj : InjOn ψ (Ioi 0 ∩ A) := fun a ha b hb hab ↦ by
    have ha0 : 0 < a := ha.1
    have hb0 : 0 < b := hb.1
    have h1 := congrArg (fun x : ℝ ↦ x ^ (-β)) hab
    dsimp [ψ] at h1
    rw [← Real.rpow_mul ha0.le, ← Real.rpow_mul hb0.le,
      show -(1 / β) * -β = 1 by field_simp [hβ.ne'], Real.rpow_one, Real.rpow_one] at h1
    exact h1
  have hψ_deriv : ∀ t ∈ Ioi (0 : ℝ) ∩ A, HasDerivWithinAt ψ (ψ' t) (Ioi 0 ∩ A) t :=
    fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).hasDerivWithinAt
  have him : ψ '' (Ioi (0 : ℝ) ∩ A) = Ioi (0 : ℝ) ∩ (fun u : ℝ ↦ u ^ (-β)) ⁻¹' A := by
    ext u
    refine ⟨?_, fun hu ↦ ⟨u ^ (-β), ⟨Real.rpow_pos_of_pos hu.1 _, hu.2⟩, ?_⟩⟩
    · rintro ⟨t, ⟨ht, htA⟩, rfl⟩
      refine ⟨Real.rpow_pos_of_pos ht _, ?_⟩
      change (t ^ (-(1 / β))) ^ (-β) ∈ A
      rw [← Real.rpow_mul ht.le, show -(1 / β) * -β = 1 by field_simp [hβ.ne'], Real.rpow_one]
      exact htA
    · dsimp [ψ]
      rw [← Real.rpow_mul hu.1.le, show -β * -(1 / β) = 1 by field_simp [hβ.ne'], Real.rpow_one]
  have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    (measurableSet_Ioi.inter hA) hψ_deriv hψ_inj (fun u ↦ ENNReal.ofReal (fα α z u))
  rw [him] at hchg
  rw [hchg]
  refine setLIntegral_congr_fun (measurableSet_Ioi.inter hA) fun t ht ↦ ?_
  have ht0 : 0 < t := ht.1
  have habs : |ψ' t| = (β * t)⁻¹ * t ^ (-(1 / β)) := by
    dsimp [ψ']
    rw [abs_mul, abs_neg, abs_one_div, abs_of_pos hβ,
      abs_of_pos (Real.rpow_pos_of_pos ht0 _), Real.rpow_sub ht0, Real.rpow_one]
    field_simp [hβ.ne', ht0.ne']
  rw [habs, ← ENNReal.ofReal_mul (by positivity), stablePowerDensity_apply, ite_eq_left ht0]
  congr 1; dsimp [ψ]; ring

/-- Density representation of `mlLaw α z`. -/
theorem mlLaw_eq_withDensity {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    mlLaw α z = volume.withDensity (fun t ↦ ENNReal.ofReal (mlDensity α z t)) := by
  simpa [mlLaw_apply, mlDensity_apply] using stablePowerLaw_eq_withDensity hα0 hα1 hz hα0

/-- `mlLaw α z` is a probability measure for `0 < α < 1` and `z > 0`. -/
theorem isProbabilityMeasure_mlLaw {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (_hz : 0 < z) :
    IsProbabilityMeasure (mlLaw α z) := by
  let _ := isProbabilityMeasure_stableLaw hα0 hα1 z
  rw [mlLaw_apply]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_id.pow_const _).aemeasurable).mpr
    inferInstance

/-- `mlLaw α z` gives zero mass to `(-∞, 0]`. -/
lemma mlLaw_Iic_zero {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    mlLaw α z (Iic 0) = 0 := by
  rw [mlLaw_eq_withDensity hα0 hα1 hz, withDensity_apply _ measurableSet_Iic]
  refine (setLIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ 0) fun t ht ↦ ?_).trans
    lintegral_zero
  rw [mlDensity_apply, stablePowerDensity_apply, ite_eq_right (not_lt.mpr ht), ENNReal.ofReal_zero]

/-- `mlLaw α z` gives zero mass to `(-∞, 0)`. -/
lemma mlLaw_Iio_zero {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    mlLaw α z (Iio 0) = 0 :=
  measure_mono_null Iio_subset_Iic_self (mlLaw_Iic_zero hα0 hα1 hz)

/-- Expectation against `mlLaw α z` as an integral on `(0, ∞)` against `mlDensity α z`. -/
lemma integral_mlLaw_eq {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (g : ℝ → ℝ) :
    ∫ u, g u ∂(mlLaw α z) = ∫ u in Ioi 0, g u * mlDensity α z u := by
  rw [mlLaw_eq_withDensity hα0 hα1 hz,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_mlDensity α z).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_indicator measurableSet_Ioi]
  congr 1; ext u
  by_cases hu : 0 < u
  · rw [Set.indicator_of_mem hu, ENNReal.toReal_ofReal (mlDensity_nonneg hα0 z u),
      smul_eq_mul, mul_comm]
  · rw [Set.indicator_of_notMem hu, mlDensity_apply, stablePowerDensity_apply, ite_eq_right hu,
      ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul]

/-- Expectation against `mlLaw α z` expressed via `Real.mWright`. -/
lemma integral_mlLaw_eq_mWright {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    (g : ℝ → ℝ) :
    ∫ u, g u ∂(mlLaw α z) = ∫ u in Ioi 0, g u * (z * Real.mWright α (z * u)) := by
  rw [integral_mlLaw_eq hα0 hα1 hz]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  rw [mlDensity_eq_mul_mWright hα0 hα1 hz hu]

/-- Integrability of `t ↦ t ^ (-β) * fα α z t` on `(0, ∞)` for `β > 0`. -/
lemma integrableOn_rpow_neg_mul_fα {α z β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    (hβ : 0 < β) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-β) * fα α z t) (Ioi 0) := by
  simp only [fα_apply]
  exact ProbabilityTheory.integrableOn_rpow_neg_mul_stableSubDensity (by linarith) (by linarith) hz
    hβ

end

end Papers.arxiv_2609_22952
