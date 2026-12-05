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

public import Papers.arxiv_2609_22952.GeneralizedGammaConv
public import Papers.arxiv_2609_22952.BesselTransforms
public import Papers.arxiv_2609_22952.BFRYAndErrata
public import Papers.arxiv_2609_22952.RatiosAndLamperti

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.CompletelyMonotone.Composition
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Arcsine.PDF
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# BFRY, Bessel, and Half-Index Generalised Gamma Convolutions

Formalizes Section 4 (`sec:GGC`) and Table 3 (`table:GGCCD`), cases `genBFRYGGC` (Row 3),
`BFRYGGC` (Row 4), and `halfgenBFRYGGC` (Row 5), of Sibisi and Sibisi, *Representation-free
Densities of Ratios and Powers of Stable Variables* (`arXiv:2609.22952`), under standard Lean
axioms, together with formal disproofs and sharp repairs for Case 1 Errata 4 and 5.

## Main declarations

* Row 3 (`genBFRYGGC`) and Erratum 4: `table3_beta_header_ne`, `bfryThorinDensity`,
  `bfryThorinDensity_ne_header_beta`, `bfryExponent`, `integrableOn_thorinWeight_bfryThorinDensity`,
  `stieltjes_bfryThorinDensity`, `hasDerivAt_bfryExponent`,
  `representsThorinBernstein_bfryExponent`, `representsThorinBernstein_mul_bfryExponent`,
  `isThorinBernsteinFunction_bfryExponent`, `genBFRYLaw`, `isProbabilityMeasure_genBFRYLaw`,
  `laplace_genBFRYLaw`, `isGGC_genBFRYLaw`.
* Row 4 (`BFRYGGC`) and Erratum 5: `bfryGGCDensity`, `bfryGGCDensity_ne_paper_omitted_alpha`,
  `integral_bfryGGCDensity_paper_omitted_alpha_ne_one`, `bfryGGCDensity_eq_besselI_half`,
  `laplace_bfryGGCDensity`, `integral_bfryGGCDensity_eq_one`, `tauConvUnitIndicator`,
  `laplace_tauConvUnitIndicator`, `stieltjes_tauConvUnitIndicator`, `isGGC_bfryGGCLaw`.
* Row 5 (`halfgenBFRYGGC`): `besselGGCDensity`, `besselGGCDensity_half_eq_bfryGGCDensity`,
  `bfryIntervalDensity_half_one_eq_betaPDFReal`, `laplace_betaPDFReal_half`,
  `laplace_besselGGCDensity`, `integral_besselGGCDensity_eq_one`, `isGGC_besselGGCLaw`,
  `tendsto_besselGGCDensity_steutel_van_harn`.

## Source correspondence

* `Stable_rv_Products_2026.tex`: Section 4 (`sec:GGC`), Table 3
  Rows 3–5 (`genBFRYGGC`, `BFRYGGC`, `halfgenBFRYGGC`, L980–1021, L1041–1077).
-/

public section

namespace Papers.arxiv_2609_22952

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

/-! ### Row 3 (`genBFRYGGC`): General BFRY GGC and Erratum 4 (`L981`) -/

/-- Case 1 Erratum 4 (Table 3 header L981 vs L990, L994): for $0 < \alpha < 1$ with
$\alpha \ne 1/2$, the header value $\alpha / (1 - \alpha)$ differs from $\beta = (1 - \alpha) /
\alpha$. -/
theorem table3_beta_header_ne {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hhalf : α ≠ 1 / 2) :
    α / (1 - α) ≠ (1 - α) / α := by
  intro h
  rw [div_eq_div_iff (sub_pos.mpr hα1).ne' hα0.ne'] at h
  exact hhalf (by nlinarith)

/-- BFRY Thorin density $\tau_{\mathrm{BFRY}}(u \mid \alpha, \mu) = \mu \cdot
\frac{1}{\beta u (1 - u)} h_{1-\alpha, 1-\alpha}(1 \mid ((1 - u) / u)^\alpha)$ for $u \in (0, 1)$
and $0$ elsewhere, where $\beta = (1 - \alpha) / \alpha$. -/
def bfryThorinDensity (α μ u : ℝ) : ℝ :=
  μ * bfryIntervalDensity α 1 u

/-- Definitional unfolding of `bfryThorinDensity`. -/
lemma bfryThorinDensity_def (α μ u : ℝ) :
    bfryThorinDensity α μ u = μ * bfryIntervalDensity α 1 u := by rfl

/-- Evaluation lemma for `bfryThorinDensity`. -/
@[simp] lemma bfryThorinDensity_apply (α μ u : ℝ) :
    bfryThorinDensity α μ u = μ * bfryIntervalDensity α 1 u := by rfl

/-- Nonnegativity of `bfryThorinDensity` for `0 < α < 1` and `0 ≤ μ`. -/
lemma bfryThorinDensity_nonneg {α μ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) (u : ℝ) :
    0 ≤ bfryThorinDensity α μ u :=
  mul_nonneg hμ (bfryIntervalDensity_nonneg hα0 hα1 1 u)

/-- Measurability of `u ↦ bfryThorinDensity α μ u` for `0 < α < 1`. -/
@[fun_prop] lemma measurable_bfryThorinDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (μ : ℝ) :
    Measurable (bfryThorinDensity α μ) :=
  measurable_const.mul (measurable_bfryIntervalDensity hα0 hα1 1)

/-- Explicit formula (Table 3 Row 3 L990) for `bfryThorinDensity` on `(0, 1)` with
$\beta = (1 - \alpha)/\alpha$. -/
theorem bfryThorinDensity_eq_beta_rep {α μ u : ℝ} (hu : u ∈ Ioo 0 1) :
    bfryThorinDensity α μ u =
      (μ / (((1 - α) / α) * u * (1 - u))) *
        hασ (1 - α) (1 - α) (((1 - u) / u) ^ α) 1 := by
  rw [bfryThorinDensity_apply, bfryIntervalDensity_apply,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hu)), one_mul]
  ring

/-- Simple explicit formula for `bfryThorinDensity` on `(0, 1)`. -/
theorem bfryThorinDensity_eq_simple {α μ u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : u ∈ Ioo 0 1) :
    bfryThorinDensity α μ u = μ * bfryIntervalSimpleDensity α 1 u := by
  rw [bfryThorinDensity_apply, bfryIntervalDensity_eq_simple hα0 hα1 one_pos hu]

/-- Case 1 Erratum 4 consequence: replacing $\beta = (1 - \alpha) / \alpha$ in Table 3 L990 by
the header expression $\alpha / (1 - \alpha)$ from L981 yields a strictly different function for all
$0 < \alpha < 1$, $\alpha \ne 1/2$, $\mu > 0$, and $u \in (0, 1)$. -/
theorem bfryThorinDensity_ne_header_beta {α μ u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hhalf : α ≠ 1 / 2) (hμ : 0 < μ) (hu : u ∈ Ioo 0 1) :
    bfryThorinDensity α μ u ≠
      (μ / ((α / (1 - α)) * u * (1 - u))) *
        hασ (1 - α) (1 - α) (((1 - u) / u) ^ α) 1 := by
  rw [bfryThorinDensity_eq_beta_rep hu]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hw : 0 < ((1 - u) / u) ^ α := Real.rpow_pos_of_pos (div_pos hu1 hu0) α
  have hpos_h : 0 < hασ (1 - α) (1 - α) (((1 - u) / u) ^ α) 1 := by
    rw [hαα_eq_simple h1α (by linarith) hw one_pos]
    simp only [Real.one_rpow, mul_one]
    have hsin : 0 < Real.sin (Real.pi * (1 - α)) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos h1α) (mul_lt_of_lt_one_right Real.pi_pos (by linarith))
    have hq : 0 < (((1 - u) / u) ^ α) ^ 2 +
        2 * (((1 - u) / u) ^ α) * Real.cos (Real.pi * (1 - α)) + 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * (1 - α)),
        sq_nonneg ((((1 - u) / u) ^ α) + Real.cos (Real.pi * (1 - α))), sq_pos_of_pos hsin]
    exact div_pos (mul_pos (div_pos hsin Real.pi_pos) hw) hq
  intro heq
  have hdiv : μ / (((1 - α) / α) * u * (1 - u)) = μ / ((α / (1 - α)) * u * (1 - u)) :=
    mul_right_cancel₀ hpos_h.ne' heq
  have hden : ((1 - α) / α) * u * (1 - u) = (α / (1 - α)) * u * (1 - u) :=
    inv_inj.mp (mul_left_cancel₀ hμ.ne' (by simpa only [div_eq_mul_inv] using hdiv))
  have hβ : (1 - α) / α = α / (1 - α) := by
    have : ((1 - α) / α) * (u * (1 - u)) = (α / (1 - α)) * (u * (1 - u)) := by linarith
    exact mul_right_cancel₀ (mul_pos hu0 hu1).ne' this
  exact table3_beta_header_ne hα0 hα1 hhalf hβ.symm

/-- BFRY Thorin–Bernstein exponent $\psi_{\mathrm{BFRY}}(s) = -\log((1 + s)^\alpha - s^\alpha)
/ (1 - \alpha)$. -/
def bfryExponent (α s : ℝ) : ℝ :=
  -Real.log ((1 + s) ^ α - s ^ α) / (1 - α)

/-- Definitional unfolding of `bfryExponent`. -/
lemma bfryExponent_def (α s : ℝ) :
    bfryExponent α s = -Real.log ((1 + s) ^ α - s ^ α) / (1 - α) := by rfl

/-- Evaluation lemma for `bfryExponent`. -/
@[simp] lemma bfryExponent_apply (α s : ℝ) :
    bfryExponent α s = -Real.log ((1 + s) ^ α - s ^ α) / (1 - α) := by rfl

/-- `bfryExponent α 0 = 0` for `α > 0`. -/
lemma bfryExponent_zero {α : ℝ} (hα0 : 0 < α) : bfryExponent α 0 = 0 := by
  simp [bfryExponent_apply, Real.zero_rpow hα0.ne']

private lemma one_add_rpow_sub_rpow_pos {α s : ℝ} (hα0 : 0 < α) (hs : 0 ≤ s) :
    0 < (1 + s) ^ α - s ^ α :=
  sub_pos.mpr (Real.rpow_lt_rpow hs (by linarith) hα0)

private lemma bfryIntervalDensity_one_le {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hu : u ∈ Ioo 0 1) :
    bfryIntervalDensity α 1 u ≤
      ((Real.sin (Real.pi * α) / (Real.pi * ((1 - α) / α))) /
        (((1 / 2 : ℝ) ^ α * Real.sin (Real.pi * α)) ^ 2)) *
        (u ^ (α - 1) * (1 - u) ^ (α - 1)) := by
  rw [bfryIntervalDensity_eq_simple hα0 hα1 one_pos hu, bfryIntervalSimpleDensity_apply,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hu)]
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  set a : ℝ := u ^ α
  set b : ℝ := (1 - u) ^ α
  set sα : ℝ := Real.sin (Real.pi * α)
  set cα : ℝ := Real.cos (Real.pi * α)
  have hsα : 0 < sα := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0)
    (mul_lt_of_lt_one_right Real.pi_pos hα1)
  have ha2 : u ^ (2 * α) = a ^ 2 := by
    rw [← Real.rpow_natCast a 2, show a = u ^ α by rfl, ← Real.rpow_mul hu0.le]; congr 1; ring
  have hb2 : (1 - u) ^ (2 * α) = b ^ 2 := by
    rw [← Real.rpow_natCast b 2, show b = (1 - u) ^ α by rfl, ← Real.rpow_mul hu1.le]
    congr 1; ring
  have hden_eq1 : u ^ (2 * α) - 2 * 1 * (1 - u) ^ α * u ^ α * cα + 1 ^ 2 * (1 - u) ^ (2 * α) =
      (a - b * cα) ^ 2 + (b * sα) ^ 2 := by
    rw [ha2, hb2]
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * α)
    change sα ^ 2 + cα ^ 2 = 1 at hsc
    nlinarith [sq_nonneg b]
  have hden_eq2 : u ^ (2 * α) - 2 * 1 * (1 - u) ^ α * u ^ α * cα + 1 ^ 2 * (1 - u) ^ (2 * α) =
      (b - a * cα) ^ 2 + (a * sα) ^ 2 := by
    rw [ha2, hb2]
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * α)
    change sα ^ 2 + cα ^ 2 = 1 at hsc
    nlinarith [sq_nonneg a]
  set dmin : ℝ := ((1 / 2 : ℝ) ^ α * sα) ^ 2
  have hdmin_pos : 0 < dmin := sq_pos_of_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) α) hsα)
  have hden_ge : dmin ≤ u ^ (2 * α) - 2 * 1 * (1 - u) ^ α * u ^ α * cα +
      1 ^ 2 * (1 - u) ^ (2 * α) := by
    rcases le_total (1 / 2 : ℝ) u with hge | hle
    · rw [hden_eq2]
      have hhalf_a : (1 / 2 : ℝ) ^ α ≤ a := Real.rpow_le_rpow (by norm_num) hge hα0.le
      have hm : (1 / 2 : ℝ) ^ α * sα ≤ a * sα := mul_le_mul_of_nonneg_right hhalf_a hsα.le
      have hsq : dmin ≤ (a * sα) ^ 2 :=
        sq_le_sq' (by nlinarith [show 0 ≤ (1 / 2 : ℝ) ^ α * sα by positivity]) hm
      linarith [sq_nonneg (b - a * cα)]
    · rw [hden_eq1]
      have hhalf_b : (1 / 2 : ℝ) ^ α ≤ b :=
        Real.rpow_le_rpow (by norm_num) (by linarith) hα0.le
      have hm : (1 / 2 : ℝ) ^ α * sα ≤ b * sα := mul_le_mul_of_nonneg_right hhalf_b hsα.le
      have hsq : dmin ≤ (b * sα) ^ 2 :=
        sq_le_sq' (by nlinarith [show 0 ≤ (1 / 2 : ℝ) ^ α * sα by positivity]) hm
      linarith [sq_nonneg (a - b * cα)]
  have hc0 : 0 ≤ sα / (Real.pi * ((1 - α) / α)) := by
    have := sub_pos.mpr hα1; positivity
  have hnum : 0 ≤ sα / (Real.pi * ((1 - α) / α)) * (1 * (1 - u) ^ (α - 1) * u ^ (α - 1)) := by
    positivity
  calc sα / (Real.pi * ((1 - α) / α)) * (1 * (1 - u) ^ (α - 1) * u ^ (α - 1)) /
        (u ^ (2 * α) - 2 * 1 * (1 - u) ^ α * u ^ α * cα + 1 ^ 2 * (1 - u) ^ (2 * α))
      ≤ sα / (Real.pi * ((1 - α) / α)) * (1 * (1 - u) ^ (α - 1) * u ^ (α - 1)) / dmin :=
        div_le_div_of_nonneg_left hnum hdmin_pos hden_ge
    _ = (sα / (Real.pi * ((1 - α) / α)) / dmin) * (u ^ (α - 1) * (1 - u) ^ (α - 1)) := by ring

/-- Integrability of `log (1 + u⁻¹) * bfryThorinDensity α μ u` on `(0, ∞)` for `0 < α < 1`,
`0 ≤ μ`. -/
lemma integrableOn_thorinWeight_bfryThorinDensity {α μ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hμ : 0 ≤ μ) :
    IntegrableOn (fun u : ℝ ↦ Real.log (1 + u⁻¹) * bfryThorinDensity α μ u) (Ioi 0) := by
  set C₀ : ℝ := (Real.sin (Real.pi * α) / (Real.pi * ((1 - α) / α))) /
    (((1 / 2 : ℝ) ^ α * Real.sin (Real.pi * α)) ^ 2)
  set K : ℝ := μ * (C₀ * (2 / α * 2 ^ (α / 2)))
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ Real.log (1 + u⁻¹) * bfryThorinDensity α μ u) (volume.restrict (Ioi 0)) :=
    ((Real.measurable_log.comp (measurable_const.add measurable_id.inv)).mul
      (measurable_bfryThorinDensity hα0 hα1 μ)).aestronglyMeasurable
  have hdom : IntegrableOn (fun u : ℝ ↦ K * (u ^ (α / 2 - 1) * (1 - u) ^ (α - 1))) (Ioo 0 1) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
      ⟨by linarith, hα0⟩).const_mul K
  have hIoo : IntegrableOn (fun u : ℝ ↦ Real.log (1 + u⁻¹) * bfryThorinDensity α μ u)
      (Ioo 0 1) := by
    refine hdom.mono' (hmeas.mono_measure
      (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have hu_inv : 1 ≤ u⁻¹ := (one_le_inv₀ hu0).mpr hu1.le
    have h1u : 0 < 1 + u⁻¹ := add_pos one_pos (inv_pos.mpr hu0)
    have hlog : Real.log (1 + u⁻¹) ≤ (2 / α) * 2 ^ (α / 2) * u ^ (-α / 2) := by
      have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h1u (α / 2))
      have hmul := mul_le_mul_of_nonneg_left hsub (show 0 ≤ 2 / α by positivity)
      rw [Real.log_rpow h1u, ← mul_assoc, show 2 / α * (α / 2) = 1 by field_simp [hα0.ne'],
        one_mul] at hmul
      have h2u : (1 + u⁻¹) ^ (α / 2) ≤ (2 * u⁻¹) ^ (α / 2) :=
        Real.rpow_le_rpow h1u.le (by linarith) (by positivity)
      rw [Real.mul_rpow zero_le_two (inv_nonneg.mpr hu0.le), Real.inv_rpow hu0.le,
        ← Real.rpow_neg hu0.le, show -(α / 2) = -α / 2 by ring] at h2u
      nlinarith [show 0 ≤ 2 / α by positivity]
    have hnn : 0 ≤ Real.log (1 + u⁻¹) * bfryThorinDensity α μ u :=
      mul_nonneg (Real.log_nonneg (by linarith [inv_nonneg.mpr hu0.le]))
        (bfryThorinDensity_nonneg hα0 hα1 hμ u)
    have hbfry : bfryThorinDensity α μ u ≤ μ * (C₀ * (u ^ (α - 1) * (1 - u) ^ (α - 1))) := by
      rw [bfryThorinDensity_apply]
      exact mul_le_mul_of_nonneg_left (bfryIntervalDensity_one_le hα0 hα1 hu) hμ
    rw [Real.norm_of_nonneg hnn]
    calc Real.log (1 + u⁻¹) * bfryThorinDensity α μ u
        ≤ ((2 / α) * 2 ^ (α / 2) * u ^ (-α / 2)) *
            (μ * (C₀ * (u ^ (α - 1) * (1 - u) ^ (α - 1)))) :=
          mul_le_mul hlog hbfry (bfryThorinDensity_nonneg hα0 hα1 hμ u) (by positivity)
      _ = K * ((u ^ (-α / 2) * u ^ (α - 1)) * (1 - u) ^ (α - 1)) := by dsimp [K]; ring
      _ = K * (u ^ (α / 2 - 1) * (1 - u) ^ (α - 1)) := by
          rw [← Real.rpow_add hu0, show -α / 2 + (α - 1) = α / 2 - 1 by ring]
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine ((integrable_indicator_iff measurableSet_Ioo).mpr hIoo).congr (ae_of_all _ fun u ↦ ?_)
  by_cases hu : u ∈ Ioo 0 1
  · simp [hu, hu.1]
  · rw [Set.indicator_of_notMem hu]
    by_cases hpos : 0 < u
    · rw [Set.indicator_of_mem hpos, bfryThorinDensity_apply, bfryIntervalDensity_apply,
        ite_eq_right hu, mul_zero, mul_zero]
    · rw [Set.indicator_of_notMem hpos]

/-- Stieltjes transform of `bfryThorinDensity α μ` on `(0, ∞)` (Table 3 Row 3 L994). -/
theorem stieltjes_bfryThorinDensity {α μ s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    ∫ u in Ioi 0, (s + u)⁻¹ * bfryThorinDensity α μ u =
      μ * (((1 - α) / α)⁻¹ * (((1 + s) ^ (α - 1) - s ^ (α - 1)) / (s ^ α - (1 + s) ^ α))) := by
  have hcongr : ∫ u in Ioi (0 : ℝ), (s + u)⁻¹ * bfryThorinDensity α μ u =
      μ * ∫ u in Ioo 0 1, (s + u)⁻¹ * bfryIntervalDensity α 1 u := by
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioo]
    congr 1; ext u
    by_cases hu : u ∈ Ioo 0 1
    · simp [hu, hu.1, bfryThorinDensity_apply]; ring
    · rw [Set.indicator_of_notMem hu]
      by_cases hpos : 0 < u
      · rw [Set.indicator_of_mem hpos, bfryThorinDensity_apply, bfryIntervalDensity_apply,
          ite_eq_right hu, mul_zero, mul_zero]
      · rw [Set.indicator_of_notMem hpos]
  rw [hcongr, stieltjes_bfryIntervalDensity_one hα0 hα1 hs]

/-- Derivative of `bfryExponent α` at `s > 0` equals the Row 3 Stieltjes transform. -/
theorem hasDerivAt_bfryExponent {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    HasDerivAt (bfryExponent α)
      (((1 - α) / α)⁻¹ * (((1 + s) ^ (α - 1) - s ^ (α - 1)) / (s ^ α - (1 + s) ^ α))) s := by
  have hw_pos : 0 < (1 + s) ^ α - s ^ α := one_add_rpow_sub_rpow_pos hα0 hs.le
  have hd1 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ α) (α * (1 + s) ^ (α - 1)) s := by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 s := (hasDerivAt_id' s).const_add 1
    exact (h1.rpow_const (Or.inl (by linarith : 1 + s ≠ 0))).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun u : ℝ ↦ u ^ α) (α * s ^ (α - 1)) s :=
    Real.hasDerivAt_rpow_const (p := α) (Or.inl hs.ne')
  have hdlog : HasDerivAt (fun u : ℝ ↦ Real.log ((1 + u) ^ α - u ^ α))
      ((α * (1 + s) ^ (α - 1) - α * s ^ (α - 1)) / ((1 + s) ^ α - s ^ α)) s :=
    (hd1.sub hd2).log hw_pos.ne'
  have hfin := (hdlog.neg).div_const (1 - α)
  refine hfin.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ (bfryExponent_apply α u).symm)
    |>.congr_deriv ?_
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have hsub : s ^ α - (1 + s) ^ α = -((1 + s) ^ α - s ^ α) := by ring
  rw [hsub]
  field_simp [hα0.ne', h1α, hw_pos.ne']

/-- Thorin–Bernstein representation of `bfryExponent α` by `bfryThorinDensity α 1`. -/
theorem representsThorinBernstein_bfryExponent {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    TauCeti.RepresentsThorinBernstein (thorinMeasureOfDensity (bfryThorinDensity α 1)) 0 0
      (bfryExponent α) := by
  have hwt := integrableOn_thorinWeight_bfryThorinDensity hα0 hα1 zero_le_one
  have hmeas := measurable_bfryThorinDensity hα0 hα1 1
  have hnn := bfryThorinDensity_nonneg hα0 hα1 zero_le_one
  refine TauCeti.representsThorinBernstein_iff.mpr ⟨thorinMeasureOfDensity_singleton_zero _,
    integrable_thorinWeight_thorinMeasureOfDensity hmeas hnn hwt, fun s (hs : 0 ≤ s) ↦ ?_⟩
  let g : ℝ → ℝ := ggcExponent (bfryThorinDensity α 1)
  have hrep : TauCeti.RepresentsThorinBernstein
      (thorinMeasureOfDensity (bfryThorinDensity α 1)) 0 0 g :=
    representsThorinBernstein_ggcExponent hmeas hnn hwt
  have hg_cont : ContinuousOn g (Ici 0) := by
    rw [show g = TauCeti.thorinTransform (thorinMeasureOfDensity (bfryThorinDensity α 1)) 0 0 from
      funext (ggcExponent_apply _)]
    exact TauCeti.continuousOn_thorinTransform hrep.measure_singleton_zero hrep.integrable_weight
  have hw_cont : ContinuousOn (fun u : ℝ ↦ (1 + u) ^ α - u ^ α) (Ici 0) :=
    ((continuousOn_const.add continuousOn_id).rpow_const
      fun u (hu : 0 ≤ u) ↦ Or.inl (by dsimp; linarith)).sub
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα0.le)
  have hf_cont : ContinuousOn (bfryExponent α) (Ici 0) := by
    rw [show bfryExponent α = fun u ↦ -Real.log ((1 + u) ^ α - u ^ α) / (1 - α) from
      funext (bfryExponent_apply α)]
    exact ((hw_cont.log fun u (hu : 0 ≤ u) ↦
      (one_add_rpow_sub_rpow_pos hα0 hu).ne').neg).div_const (1 - α)
  have hconst : ∀ u ∈ Ioi (0 : ℝ), bfryExponent α u - g u = bfryExponent α 1 - g 1 := by
    let h : ℝ → ℝ := fun u ↦ bfryExponent α u - g u
    intro u hu
    refine isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi (f := h)
      (fun v (hv : 0 < v) ↦ ?_) (fun v (hv : 0 < v) ↦ ?_) hu one_pos
    · exact ((hasDerivAt_bfryExponent hα0 hα1 hv).sub
        (hasDerivAt_ggcExponent hmeas hnn hwt hv)).differentiableAt.differentiableWithinAt
    · have hdv := (hasDerivAt_bfryExponent hα0 hα1 hv).sub
        (hasDerivAt_ggcExponent hmeas hnn hwt hv)
      rw [stieltjes_bfryThorinDensity hα0 hα1 hv, one_mul] at hdv
      exact (hdv.congr_deriv (sub_self _)).deriv
  have hc0 : bfryExponent α 1 - g 1 = 0 := by
    have hlim : Tendsto (fun u : ℝ ↦ bfryExponent α u - g u) (𝓝[>] 0)
        (𝓝 (bfryExponent α 0 - g 0)) :=
      (hf_cont.sub hg_cont 0 (mem_Ici.mpr le_rfl)).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hlim' : Tendsto (fun u : ℝ ↦ bfryExponent α u - g u) (𝓝[>] 0)
        (𝓝 (bfryExponent α 1 - g 1)) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun u hu ↦ (hconst u hu).symm)
    have heq0 := tendsto_nhds_unique hlim' hlim
    rwa [bfryExponent_zero hα0, hrep.apply_zero, NNReal.coe_zero, sub_self] at heq0
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [bfryExponent_zero hα0, TauCeti.thorinTransform_zero, NNReal.coe_zero]
  · have hdiff := hconst s hs_pos
    rw [hc0] at hdiff
    dsimp [g] at hdiff
    rw [ggcExponent_apply] at hdiff
    exact sub_eq_zero.mp hdiff

/-- Thorin–Bernstein representation of `s ↦ μ * bfryExponent α s` by `bfryThorinDensity α μ`. -/
theorem representsThorinBernstein_mul_bfryExponent {α μ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hμ : 0 ≤ μ) :
    TauCeti.RepresentsThorinBernstein (thorinMeasureOfDensity (bfryThorinDensity α μ)) 0 0
      (fun s : ℝ ↦ μ * bfryExponent α s) := by
  have hwt := integrableOn_thorinWeight_bfryThorinDensity hα0 hα1 hμ
  have hmeas := measurable_bfryThorinDensity hα0 hα1 μ
  have hnn := bfryThorinDensity_nonneg hα0 hα1 hμ
  refine TauCeti.representsThorinBernstein_iff.mpr ⟨thorinMeasureOfDensity_singleton_zero _,
    integrable_thorinWeight_thorinMeasureOfDensity hmeas hnn hwt, fun s (hs : 0 ≤ s) ↦ ?_⟩
  have h1 := (representsThorinBernstein_bfryExponent hα0 hα1).eq_thorinTransform hs
  rw [TauCeti.thorinTransform_apply, NNReal.coe_zero, zero_mul, zero_add, zero_add] at h1 ⊢
  dsimp only
  rw [integral_thorinMeasureOfDensity_eq hmeas hnn
    (Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)), h1,
    integral_thorinMeasureOfDensity_eq (measurable_bfryThorinDensity hα0 hα1 1)
      (bfryThorinDensity_nonneg hα0 hα1 zero_le_one)
      (Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hne : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  simp [hne, bfryThorinDensity_apply]; ring

/-- `bfryExponent α` is a Thorin–Bernstein function for `0 < α < 1`. -/
theorem isThorinBernsteinFunction_bfryExponent {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    TauCeti.IsThorinBernsteinFunction (bfryExponent α) :=
  TauCeti.isThorinBernsteinFunction_iff.mpr
    ⟨0, 0, thorinMeasureOfDensity (bfryThorinDensity α 1),
      representsThorinBernstein_bfryExponent hα0 hα1⟩

/-- `s ↦ μ * bfryExponent α s` is a Thorin–Bernstein function for `0 < α < 1`, `0 ≤ μ`. -/
theorem isThorinBernsteinFunction_mul_bfryExponent {α μ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hμ : 0 ≤ μ) :
    TauCeti.IsThorinBernsteinFunction (fun s : ℝ ↦ μ * bfryExponent α s) :=
  (isThorinBernsteinFunction_bfryExponent hα0 hα1).smul hμ

/-- General BFRY GGC law on `ℝ` with Laplace transform
$((1 + s)^\alpha - s^\alpha)^{\mu/(1-\alpha)}$ (Table 3 Row 3 `genBFRYGGC`, L985). -/
def genBFRYLaw (α μ : ℝ) : Measure ℝ :=
  (TauCeti.bernsteinMeasure
    (fun s : ℝ ↦ if 0 ≤ s then ((1 + s) ^ α - s ^ α) ^ (μ / (1 - α)) else 1)).map
    ((↑) : ℝ≥0 → ℝ)

/-- Definitional unfolding of `genBFRYLaw`. -/
lemma genBFRYLaw_def (α μ : ℝ) :
    genBFRYLaw α μ = (TauCeti.bernsteinMeasure
      (fun s : ℝ ↦ if 0 ≤ s then ((1 + s) ^ α - s ^ α) ^ (μ / (1 - α)) else 1)).map
      ((↑) : ℝ≥0 → ℝ) := by rfl

/-- Evaluation lemma for `genBFRYLaw`. -/
@[simp] lemma genBFRYLaw_apply (α μ : ℝ) :
    genBFRYLaw α μ = (TauCeti.bernsteinMeasure
      (fun s : ℝ ↦ if 0 ≤ s then ((1 + s) ^ α - s ^ α) ^ (μ / (1 - α)) else 1)).map
      ((↑) : ℝ≥0 → ℝ) := by rfl

private lemma exp_neg_mul_bfryExponent_eq {α μ s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 ≤ s) :
    Real.exp (-μ * bfryExponent α s) = ((1 + s) ^ α - s ^ α) ^ (μ / (1 - α)) := by
  have hw := one_add_rpow_sub_rpow_pos hα0 hs
  rw [bfryExponent_apply, Real.rpow_def_of_pos hw]
  congr 1; field_simp [(sub_pos.mpr hα1).ne']

/-- `genBFRYLaw α μ` coincides with `genGGCLaw (bfryThorinDensity α μ) 1` for `0 < α < 1`,
`0 ≤ μ`. -/
theorem genBFRYLaw_eq_genGGCLaw {α μ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) :
    genBFRYLaw α μ = genGGCLaw (bfryThorinDensity α μ) 1 := by
  have hwt := integrableOn_thorinWeight_bfryThorinDensity hα0 hα1 hμ
  have hmeas := measurable_bfryThorinDensity hα0 hα1 μ
  have hnn := bfryThorinDensity_nonneg hα0 hα1 hμ
  have hbf := (representsThorinBernstein_ggcExponent hmeas hnn hwt).isBernsteinFunction
  have hccm := hbf.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul zero_le_one
  have hrep1 := TauCeti.representsLaplace_bernsteinMeasure hccm
  have hrep_bfry := representsThorinBernstein_mul_bfryExponent hα0 hα1 hμ
  have hrep2 : TauCeti.RepresentsLaplace
      (TauCeti.bernsteinMeasure (fun s ↦ Real.exp (-1 * ggcExponent (bfryThorinDensity α μ) s)))
      (fun s : ℝ ↦ if 0 ≤ s then ((1 + s) ^ α - s ^ α) ^ (μ / (1 - α)) else 1) := by
    refine TauCeti.representsLaplace_iff.mpr ⟨hrep1.isFiniteMeasure, fun s (hs : 0 ≤ s) ↦ ?_⟩
    rw [TauCeti.laplaceTransform_bernsteinMeasure hccm hs, ite_eq_left hs,
      ← exp_neg_mul_bfryExponent_eq hα0 hα1 hs]
    have hg_eq : ggcExponent (bfryThorinDensity α μ) s = μ * bfryExponent α s := by
      rw [ggcExponent_apply, ← hrep_bfry.eq_thorinTransform hs]
    rw [hg_eq]; congr 1; ring
  rw [genBFRYLaw_apply, genGGCLaw_apply, ← TauCeti.eq_bernsteinMeasure _ hrep2]

/-- `genBFRYLaw α μ` is a probability measure for `0 < α < 1` and `0 ≤ μ`. -/
theorem isProbabilityMeasure_genBFRYLaw {α μ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) :
    IsProbabilityMeasure (genBFRYLaw α μ) := by
  rw [genBFRYLaw_eq_genGGCLaw hα0 hα1 hμ]
  exact isProbabilityMeasure_genGGCLaw (measurable_bfryThorinDensity hα0 hα1 μ)
    (bfryThorinDensity_nonneg hα0 hα1 hμ) (integrableOn_thorinWeight_bfryThorinDensity hα0 hα1 hμ)
    zero_le_one

/-- Laplace transform of `genBFRYLaw α μ` at `s ≥ 0`:
$\mathbb{E}[e^{-s X}] = ((1 + s)^\alpha - s^\alpha)^{\mu / (1 - \alpha)}$ (Table 3 Row 3). -/
theorem laplace_genBFRYLaw {α μ s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hs : 0 ≤ s) :
    ∫ x, Real.exp (-(s * x)) ∂(genBFRYLaw α μ) = ((1 + s) ^ α - s ^ α) ^ (μ / (1 - α)) := by
  rw [genBFRYLaw_eq_genGGCLaw hα0 hα1 hμ,
    laplace_genGGCLaw (measurable_bfryThorinDensity hα0 hα1 μ)
      (bfryThorinDensity_nonneg hα0 hα1 hμ)
      (integrableOn_thorinWeight_bfryThorinDensity hα0 hα1 hμ) zero_le_one hs]
  have hrep := representsThorinBernstein_mul_bfryExponent hα0 hα1 hμ
  rw [ggcExponent_apply, ← hrep.eq_thorinTransform hs,
    show (-1 : ℝ) * (μ * bfryExponent α s) = -μ * bfryExponent α s by ring]
  exact exp_neg_mul_bfryExponent_eq hα0 hα1 hs

/-- `genBFRYLaw α μ` is a generalized gamma convolution for `0 < α < 1` and `0 ≤ μ`
(Table 3 Row 3 `genBFRYGGC`). -/
theorem isGGC_genBFRYLaw {α μ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) :
    ProbabilityTheory.IsGGC (genBFRYLaw α μ) := by
  rw [genBFRYLaw_eq_genGGCLaw hα0 hα1 hμ]
  exact isGGC_genGGCLaw (measurable_bfryThorinDensity hα0 hα1 μ)
    (bfryThorinDensity_nonneg hα0 hα1 hμ)
    (integrableOn_thorinWeight_bfryThorinDensity hα0 hα1 hμ) zero_le_one

/-! ### Row 4 (`BFRYGGC`): The BFRY Distribution ($\mu = 1 - \alpha$) and Erratum 5 -/

/-- BFRY generalized gamma convolution density (Table 3 Row 4 `BFRYGGC`, L998):
$f_{\mathrm{BFRY}}(x \mid \alpha) = \rho_\alpha(x) \frac{1 - e^{-x}}{x}$ for $x > 0$ (`0` for
$x \le 0$). -/
def bfryGGCDensity (α x : ℝ) : ℝ :=
  if 0 < x then stableCanonicalDensity α x * ((1 - Real.exp (-x)) / x) else 0

/-- Definitional unfolding of `bfryGGCDensity`. -/
lemma bfryGGCDensity_def (α x : ℝ) :
    bfryGGCDensity α x =
      if 0 < x then stableCanonicalDensity α x * ((1 - Real.exp (-x)) / x) else 0 := by rfl

/-- Evaluation lemma for `bfryGGCDensity`. -/
@[simp] lemma bfryGGCDensity_apply (α x : ℝ) :
    bfryGGCDensity α x =
      if 0 < x then stableCanonicalDensity α x * ((1 - Real.exp (-x)) / x) else 0 := by rfl

/-- Nonnegativity of `bfryGGCDensity` for `0 < α < 1`. -/
lemma bfryGGCDensity_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    0 ≤ bfryGGCDensity α x := by
  rw [bfryGGCDensity_apply]; split_ifs with hx
  · have h1 := stableCanonicalDensity_nonneg hα0 hα1 x
    have h2 : 0 ≤ 1 - Real.exp (-x) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    positivity
  · exact le_rfl

/-- Measurability of `x ↦ bfryGGCDensity α x`. -/
@[fun_prop] lemma measurable_bfryGGCDensity (α : ℝ) : Measurable (bfryGGCDensity α) := by
  rw [funext (bfryGGCDensity_apply α)]
  exact Measurable.ite measurableSet_Ioi
    ((measurable_stableCanonicalDensity α).mul
      ((measurable_const.sub (Real.measurable_exp.comp measurable_neg)).div measurable_id))
    measurable_const

/-- Explicit power-function form of `bfryGGCDensity` on `(0, ∞)` (repaired L1044, L1059). -/
theorem bfryGGCDensity_eq_rpow {α x : ℝ} (hx : 0 < x) :
    bfryGGCDensity α x = (α / Real.Gamma (1 - α)) * x ^ (-(α + 1)) * (1 - Real.exp (-x)) := by
  rw [bfryGGCDensity_apply, ite_eq_left hx, stableCanonicalDensity_apply, ite_eq_left hx,
    show -(α + 1) = -α + (-1 : ℝ) by ring, Real.rpow_add hx, Real.rpow_neg_one]
  ring

/-- Case 1 Erratum 5 (Section 4, L1044 and L1059): the paper's display
$x^{-\alpha-1}(1 - e^{-x}) / \Gamma(1 - \alpha)$ omits the leading factor $\alpha$ from
$\rho_\alpha(x) = \alpha x^{-\alpha} / \Gamma(1 - \alpha)$. -/
theorem bfryGGCDensity_ne_paper_omitted_alpha {α x : ℝ} (_hα0 : 0 < α) (hα1 : α < 1)
    (hx : 0 < x) :
    bfryGGCDensity α x ≠ x ^ (-(α + 1)) * (1 - Real.exp (-x)) / Real.Gamma (1 - α) := by
  rw [bfryGGCDensity_eq_rpow hx]
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hexp : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hrp : 0 < x ^ (-(α + 1)) := Real.rpow_pos_of_pos hx _
  intro h
  have hmul : α * (x ^ (-(α + 1)) * (1 - Real.exp (-x)) / Real.Gamma (1 - α)) =
      1 * (x ^ (-(α + 1)) * (1 - Real.exp (-x)) / Real.Gamma (1 - α)) := by
    nlinarith [show (α / Real.Gamma (1 - α)) * x ^ (-(α + 1)) * (1 - Real.exp (-x)) =
      α * (x ^ (-(α + 1)) * (1 - Real.exp (-x)) / Real.Gamma (1 - α)) by ring]
  have hpos : x ^ (-(α + 1)) * (1 - Real.exp (-x)) / Real.Gamma (1 - α) ≠ 0 :=
    (div_pos (mul_pos hrp hexp) hΓ).ne'
  linarith [mul_right_cancel₀ hpos hmul]

/-- Bessel $I_{1/2}$ representation of `bfryGGCDensity` (L1060). -/
theorem bfryGGCDensity_eq_besselI_half {α x : ℝ} (hx : 0 < x) :
    bfryGGCDensity α x =
      stableCanonicalDensity α x * Real.sqrt (Real.pi / x) * Real.exp (-(x / 2)) *
        Real.besselI (1 / 2) (x / 2) := by
  have hsqrt : Real.sqrt (Real.pi * x) / x = Real.sqrt (Real.pi / x) := by
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_div Real.pi_pos.le,
      div_eq_div_iff hx.ne' (Real.sqrt_pos.mpr hx).ne', mul_assoc, Real.mul_self_sqrt hx.le]
  rw [bfryGGCDensity_apply, ite_eq_left hx, one_sub_exp_neg_eq_besselI_half hx,
    show stableCanonicalDensity α x *
        ((Real.sqrt (Real.pi * x) * Real.exp (-(x / 2)) * Real.besselI (1 / 2) (x / 2)) / x) =
      stableCanonicalDensity α x * (Real.sqrt (Real.pi * x) / x) *
        Real.exp (-(x / 2)) * Real.besselI (1 / 2) (x / 2) by ring,
    hsqrt]

private lemma integral_Ioo_exp_neg_mul {x : ℝ} (hx : 0 < x) :
    ∫ u in Ioo (0 : ℝ) 1, Real.exp (-(u * x)) = (1 - Real.exp (-x)) / x := by
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ -(Real.exp (-(u * x)) / x)) (Real.exp (-(u * x))) u := by
    intro u _
    have h1 : HasDerivAt (fun r : ℝ ↦ -(r * x)) (-x) u :=
      (((hasDerivAt_id' u).const_mul (-x)).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by dsimp; ring)).congr_deriv (mul_one (-x))
    exact ((h1.exp.div_const x).neg).congr_deriv (by field_simp [hx.ne'])
  have hint : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-(u * x))) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(u * x))).intervalIntegrable 0 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp; ring

private lemma integrableOn_exp_neg_mul_stableCanonical {α r : ℝ} (hα1 : α < 1) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(r * x)) * stableCanonicalDensity α x) (Ioi 0) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hg : IntegrableOn (fun x : ℝ ↦ Real.exp (-(r * x)) * (r * x) ^ ((1 - α) - 1)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ ↦ Real.exp (-t) * t ^ ((1 - α) - 1)) 0 hr).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent h1α)
  have hpow : IntegrableOn (fun x : ℝ ↦ Real.exp (-(r * x)) * x ^ (-α)) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hg.const_mul (r ^ (-(1 - α - 1))))
      (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    rw [Real.mul_rpow hr.le hx.le, ← mul_assoc, mul_comm (r ^ (-(1 - α - 1))), mul_assoc,
      ← mul_assoc (r ^ (-(1 - α - 1))), ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero,
      one_mul, show (1 - α) - 1 = -α by ring]
  refine IntegrableOn.congr_fun (hpow.const_mul (α / Real.Gamma (1 - α)))
    (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  rw [stableCanonicalDensity_apply, ite_eq_left hx]; ring

/-- Laplace transform of `bfryGGCDensity α` for $s \ge 0$ (Table 3 Row 4 L999):
$\int_0^\infty e^{-s x} f_{\mathrm{BFRY}}(x \mid \alpha)\,dx = (1 + s)^\alpha - s^\alpha$. -/
theorem laplace_bfryGGCDensity {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 ≤ s) :
    ∫ x in Ioi 0, Real.exp (-(s * x)) * bfryGGCDensity α x = (1 + s) ^ α - s ^ α := by
  let F : ℝ → ℝ → ℝ≥0∞ := fun x u ↦
    ENNReal.ofReal (Real.exp (-(s * x)) * stableCanonicalDensity α x * Real.exp (-(u * x)))
  have hF_meas : Measurable (Function.uncurry F) := ENNReal.measurable_ofReal.comp
    (((Real.measurable_exp.comp (measurable_const.mul measurable_fst).neg).mul
      ((measurable_stableCanonicalDensity α).comp measurable_fst)).mul
      (Real.measurable_exp.comp (measurable_snd.mul measurable_fst).neg))
  have hswap : ∫⁻ x in Ioi 0, ∫⁻ u in Ioo 0 1, F x u =
      ∫⁻ u in Ioo 0 1, ∫⁻ x in Ioi 0, F x u :=
    lintegral_lintegral_swap hF_meas.aemeasurable
  have hlhs : ∫⁻ x in Ioi 0, ∫⁻ u in Ioo 0 1, F x u =
      ∫⁻ x in Ioi 0, ENNReal.ofReal (Real.exp (-(s * x)) * bfryGGCDensity α x) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have hm_u : Measurable fun u : ℝ ↦ Real.exp (-(u * x)) :=
      Real.measurable_exp.comp (measurable_id.mul measurable_const).neg
    have hnn_pref : 0 ≤ Real.exp (-(s * x)) * stableCanonicalDensity α x :=
      mul_nonneg (Real.exp_pos _).le (stableCanonicalDensity_nonneg hα0 hα1 x)
    have hpull : ∫⁻ u in Ioo 0 1, F x u =
        ENNReal.ofReal (Real.exp (-(s * x)) * stableCanonicalDensity α x) *
          ∫⁻ u in Ioo 0 1, ENNReal.ofReal (Real.exp (-(u * x))) := by
      rw [← lintegral_const_mul _ hm_u.ennreal_ofReal]
      exact setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
        dsimp [F]; rw [ENNReal.ofReal_mul hnn_pref]
    have hint_u : IntegrableOn (fun u : ℝ ↦ Real.exp (-(u * x))) (Ioo 0 1) :=
      ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(u * x))).intervalIntegrable
        0 1).1.mono_set Ioo_subset_Ioc_self
    rw [hpull, ← ofReal_integral_eq_lintegral_ofReal hint_u
        (ae_of_all _ fun u ↦ (Real.exp_pos _).le),
      integral_Ioo_exp_neg_mul hx, ← ENNReal.ofReal_mul hnn_pref, bfryGGCDensity_apply,
      ite_eq_left hx, mul_assoc]
  have hrhs : ∫⁻ u in Ioo 0 1, ∫⁻ x in Ioi 0, F x u =
      ∫⁻ u in Ioo 0 1, ENNReal.ofReal (α * (s + u) ^ (α - 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun u (hu : u ∈ Ioo 0 1) ↦ ?_
    have hsu : 0 < s + u := add_pos_of_nonneg_of_pos hs hu.1
    have hint_x : IntegrableOn (fun x : ℝ ↦ Real.exp (-((s + u) * x)) *
        (1 * stableCanonicalDensity α x)) (Ioi 0) := by
      simpa only [one_mul] using integrableOn_exp_neg_mul_stableCanonical hα1 hsu
    have hcongr_F : ∫⁻ x in Ioi 0, F x u =
        ∫⁻ x in Ioi 0, ENNReal.ofReal (Real.exp (-((s + u) * x)) *
          (1 * stableCanonicalDensity α x)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        dsimp [F]; congr 1
        rw [one_mul, mul_right_comm, ← Real.exp_add]; congr 2; ring
    rw [hcongr_F, ← ofReal_integral_eq_lintegral_ofReal hint_x
        (ae_of_all _ fun x ↦ mul_nonneg (Real.exp_pos _).le
          (by simpa using stableCanonicalDensity_nonneg hα0 hα1 x)),
      laplace_stableCanonicalDensity hα1 hsu, one_mul]
  have houter_eval : ∫ u in Ioo (0 : ℝ) 1, α * (s + u) ^ (α - 1) = (1 + s) ^ α - s ^ α := by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      simp_rw [zero_add, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1)), sub_add_cancel]
      rw [add_zero, Real.one_rpow, Real.zero_rpow hα0.ne', sub_zero]
      field_simp [hα0.ne']
    · have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun r : ℝ ↦ (s + r) ^ α) (α * (s + u) ^ (α - 1)) u := fun u hu ↦ by
        rw [uIcc_of_le zero_le_one] at hu
        have h1 : HasDerivAt (fun r : ℝ ↦ s + r) 1 u := (hasDerivAt_id' u).const_add s
        exact (h1.rpow_const (Or.inl (by linarith [hu.1] : s + u ≠ 0))).congr_deriv (by ring)
      have hcont : ContinuousOn (fun u : ℝ ↦ α * (s + u) ^ (α - 1)) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
          fun u hu ↦ Or.inl (by dsimp; linarith [hu.1]))
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable,
        add_zero, add_comm s 1]
  have houter_int : IntegrableOn (fun u : ℝ ↦ α * (s + u) ^ (α - 1)) (Ioo 0 1) := by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have hrpow : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1)) (Ioo 0 1) :=
        ((intervalIntegral.intervalIntegrable_rpow'
          (by linarith : (-1 : ℝ) < α - 1) (a := (0 : ℝ)) (b := 1)).1).mono_set
          Ioo_subset_Ioc_self
      exact IntegrableOn.congr_fun (hrpow.const_mul α) (fun u _ ↦ by rw [zero_add])
        measurableSet_Ioo
    · have hcont : ContinuousOn (fun u : ℝ ↦ α * (s + u) ^ (α - 1)) (Icc 0 1) :=
        continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
          fun u hu ↦ Or.inl (by dsimp; linarith [hu.1]))
      exact (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [hlhs, hrhs] at hswap
  have hlhs_lin : ∫⁻ x in Ioi 0, ENNReal.ofReal (Real.exp (-(s * x)) * bfryGGCDensity α x) =
      ENNReal.ofReal ((1 + s) ^ α - s ^ α) := by
    rw [hswap, ← ofReal_integral_eq_lintegral_ofReal houter_int
        (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
          mul_nonneg hα0.le (Real.rpow_nonneg (by linarith [hu.1]) _)),
      houter_eval]
  have hlhs_aesm : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-(s * x)) * bfryGGCDensity α x)
      (volume.restrict (Ioi 0)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
      (measurable_bfryGGCDensity α)).aestronglyMeasurable
  have hlhs_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      fun x : ℝ ↦ Real.exp (-(s * x)) * bfryGGCDensity α x :=
    ae_of_all _ fun x ↦ mul_nonneg (Real.exp_pos _).le (bfryGGCDensity_nonneg hα0 hα1 x)
  rw [integral_eq_lintegral_of_nonneg_ae hlhs_nn hlhs_aesm, hlhs_lin,
    ENNReal.toReal_ofReal (one_add_rpow_sub_rpow_pos hα0 hs).le]

/-- Unit-mass normalization $\int_0^\infty f_{\mathrm{BFRY}}(x \mid \alpha)\,dx = 1$. -/
theorem integral_bfryGGCDensity_eq_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ x in Ioi 0, bfryGGCDensity α x = 1 := by
  have h := laplace_bfryGGCDensity hα0 hα1 le_rfl
  simpa [Real.zero_rpow hα0.ne'] using h

/-- Case 1 Erratum 5 normalization witness: the paper's omitted-$\alpha$ density integrates to
$\alpha^{-1} \ne 1$ on $(0, \infty)$ for every $0 < \alpha < 1$. -/
theorem integral_bfryGGCDensity_paper_omitted_alpha_ne_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ x in Ioi 0, x ^ (-(α + 1)) * (1 - Real.exp (-x)) / Real.Gamma (1 - α) = α⁻¹ ∧
      ∫ x in Ioi 0, x ^ (-(α + 1)) * (1 - Real.exp (-x)) / Real.Gamma (1 - α) ≠ 1 := by
  have hcongr : ∫ x in Ioi (0 : ℝ), x ^ (-(α + 1)) * (1 - Real.exp (-x)) / Real.Gamma (1 - α) =
      α⁻¹ * ∫ x in Ioi 0, bfryGGCDensity α x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [bfryGGCDensity_eq_rpow hx]; field_simp [hα0.ne']
  rw [hcongr, integral_bfryGGCDensity_eq_one hα0 hα1, mul_one]
  exact ⟨rfl, fun h ↦ hα1.ne (inv_eq_one.mp h)⟩

private lemma bfryGGCDensity_lintegral_eq_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫⁻ x : ℝ, ENNReal.ofReal (bfryGGCDensity α x) = 1 := by
  have h0 : ∫⁻ x in (Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (bfryGGCDensity α x) = 0 :=
    (setLIntegral_congr_fun measurableSet_Ioi.compl (g := fun _ ↦ 0) fun x hx ↦ by
      rw [bfryGGCDensity_apply, ite_eq_right (fun h : 0 < x ↦ hx h),
        ENNReal.ofReal_zero]).trans lintegral_zero
  rw [← lintegral_add_compl _ measurableSet_Ioi, h0, add_zero]
  have hint : IntegrableOn (bfryGGCDensity α) (Ioi 0) := by
    have h1 : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (bfryGGCDensity α x) ≠ ⊤ := by
      by_contra htop
      have h := integral_bfryGGCDensity_eq_one hα0 hα1
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (bfryGGCDensity_nonneg hα0 hα1))
        (measurable_bfryGGCDensity α).aestronglyMeasurable, htop, ENNReal.toReal_top] at h
      exact zero_ne_one h
    exact ⟨(measurable_bfryGGCDensity α).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (bfryGGCDensity_nonneg hα0 hα1))).mpr
        (lt_top_iff_ne_top.mpr h1)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (bfryGGCDensity_nonneg hα0 hα1)),
    integral_bfryGGCDensity_eq_one hα0 hα1, ENNReal.ofReal_one]

/-- BFRY law `volume.withDensity (ENNReal.ofReal ∘ bfryGGCDensity α)` is a generalized gamma
convolution (Table 3 Row 4 `BFRYGGC`). -/
theorem isGGC_bfryGGCLaw {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ProbabilityTheory.IsGGC (volume.withDensity fun x ↦ ENNReal.ofReal (bfryGGCDensity α x)) := by
  refine ProbabilityTheory.isGGC_withDensity_of_isThorinBernsteinFunction
    (measurable_bfryGGCDensity α) (bfryGGCDensity_nonneg hα0 hα1)
    (fun x hx ↦ by rw [bfryGGCDensity_apply, ite_eq_right (not_lt.mpr hx.le)])
    (bfryGGCDensity_lintegral_eq_one hα0 hα1) ?_
  refine (isThorinBernsteinFunction_mul_bfryExponent hα0 hα1 (sub_pos.mpr hα1).le).congr
    fun s (hs : 0 ≤ s) ↦ ?_
  have hcongr : ∫ x in Ioi (0 : ℝ), bfryGGCDensity α x * Real.exp (-(s * x)) =
      (1 + s) ^ α - s ^ α := by
    simpa only [mul_comm (bfryGGCDensity α _)] using laplace_bfryGGCDensity hα0 hα1 hs
  dsimp only
  rw [hcongr, bfryExponent_apply]
  field_simp [(sub_pos.mpr hα1).ne']

/-- Table 3 Row 4 L1004: `bfryThorinDensity α (1 - α)` on `(0, 1)` equals
$\frac{\alpha}{u (1 - u)} h_{1-\alpha, 1-\alpha}(1 \mid ((1 - u) / u)^\alpha)$. -/
theorem bfryThorinDensity_one_sub_eq {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : u ∈ Ioo 0 1) :
    bfryThorinDensity α (1 - α) u =
      (α / (u * (1 - u))) * hασ (1 - α) (1 - α) (((1 - u) / u) ^ α) 1 := by
  rw [bfryThorinDensity_eq_beta_rep hu]
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  field_simp [hα0.ne', h1α, hu.1.ne', (sub_pos.mpr hu.2).ne']

/-- Window convolution $\{\tau_\alpha \star \mathbb{1}_{[0, 1]}\}(t) =
\int_0^{\min(t, 1)} \tau_\alpha(t - v)\,dv$ for $t > 0$ (`0` for $t \le 0$; Table 3 Row 4 L997,
L1047–1048). -/
def tauConvUnitIndicator (α t : ℝ) : ℝ :=
  if 0 < t then ∫ v in Ioo 0 (min t 1), stableThorinDensity α (t - v) else 0

/-- Definitional unfolding of `tauConvUnitIndicator`. -/
lemma tauConvUnitIndicator_def (α t : ℝ) :
    tauConvUnitIndicator α t =
      if 0 < t then ∫ v in Ioo 0 (min t 1), stableThorinDensity α (t - v) else 0 := by rfl

/-- Evaluation lemma for `tauConvUnitIndicator`. -/
@[simp] lemma tauConvUnitIndicator_apply (α t : ℝ) :
    tauConvUnitIndicator α t =
      if 0 < t then ∫ v in Ioo 0 (min t 1), stableThorinDensity α (t - v) else 0 := by rfl

/-- Nonnegativity of `tauConvUnitIndicator` for `0 < α < 1`. -/
lemma tauConvUnitIndicator_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    0 ≤ tauConvUnitIndicator α t := by
  rw [tauConvUnitIndicator_apply]; split_ifs
  · exact integral_nonneg fun v ↦ stableThorinDensity_nonneg hα0 hα1 (t - v)
  · exact le_rfl

private lemma integrableOn_stableThorinDensity_sub {α : ℝ} (hα0 : 0 < α) (t : ℝ) :
    IntegrableOn (fun v : ℝ ↦ stableThorinDensity α (t - v)) (Ioo 0 (min t 1)) := by
  let c : ℝ := α * Real.sin (Real.pi * α) / Real.pi
  have h1 : IntervalIntegrable (fun w : ℝ ↦ w ^ (α - 1)) volume (t - min t 1) t :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < α - 1)
  have h2 : IntervalIntegrable (fun v : ℝ ↦ (t - v) ^ (α - 1)) volume 0 (min t 1) := by
    have hcomp := h1.comp_sub_left t
    simpa [sub_sub_cancel] using hcomp.symm
  have hIoo : IntegrableOn (fun v : ℝ ↦ c * (t - v) ^ (α - 1)) (Ioo 0 (min t 1)) :=
    (h2.1.mono_set Ioo_subset_Ioc_self).const_mul c
  refine hIoo.congr_fun (fun v hv ↦ ?_) measurableSet_Ioo
  have htv : 0 < t - v := sub_pos.mpr (lt_of_lt_of_le hv.2 (min_le_left t 1))
  rw [stableThorinDensity_apply, ite_eq_left htv]

private lemma tauConvUnitIndicator_eq_Ioo_one {α t : ℝ} (ht : 0 < t) :
    tauConvUnitIndicator α t =
      ∫ v in Ioo 0 1, if v < t then stableThorinDensity α (t - v) else 0 := by
  rw [tauConvUnitIndicator_apply, ite_eq_left ht, ← integral_indicator measurableSet_Ioo,
    ← integral_indicator measurableSet_Ioo]
  congr 1; ext v
  by_cases hv : v ∈ Ioo (0 : ℝ) 1
  · by_cases hvt : v < t
    · simp [hv.1, hv.2, hvt]
    · simp [hv.1, hv.2, hvt]
  · have hnot : v ∉ Ioo (0 : ℝ) (min t 1) :=
      fun h ↦ hv ⟨h.1, lt_of_lt_of_le h.2 (min_le_right t 1)⟩
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hv]

/-- Measurability of `t ↦ tauConvUnitIndicator α t`. -/
@[fun_prop] lemma measurable_tauConvUnitIndicator (α : ℝ) :
    Measurable (tauConvUnitIndicator α) := by
  have heq : tauConvUnitIndicator α =
      fun t : ℝ ↦ if 0 < t then
        ∫ v in Ioo 0 1, (if v < t then stableThorinDensity α (t - v) else 0) else 0 :=
    funext fun t ↦ by
      by_cases ht : 0 < t
      · rw [tauConvUnitIndicator_eq_Ioo_one ht, ite_eq_left ht]
      · rw [tauConvUnitIndicator_apply, ite_eq_right ht, ite_eq_right ht]
  rw [heq]
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  have hm : Measurable (Function.uncurry fun t v : ℝ ↦
      if v < t then stableThorinDensity α (t - v) else 0) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((measurable_stableThorinDensity α).comp (measurable_fst.sub measurable_snd)) measurable_const
  exact (hm.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioo 0 1))).measurable

/-- Indicator convolution form of `tauConvUnitIndicator` matching
$\{\tau_\alpha \star \mathbb{1}_{[0, 1]}\}(t)$ on `(0, ∞)`. -/
theorem tauConvUnitIndicator_eq_integral_indicator {α t : ℝ} (ht : 0 < t) :
    tauConvUnitIndicator α t =
      ∫ v in Ioo 0 t, stableThorinDensity α (t - v) * (Icc (0 : ℝ) 1).indicator 1 v := by
  rw [tauConvUnitIndicator_apply, ite_eq_left ht, ← integral_indicator measurableSet_Ioo,
    ← integral_indicator measurableSet_Ioo]
  refine (integral_congr_ae ?_).symm
  filter_upwards [ae_iff.mpr (show (volume : Measure ℝ) {v : ℝ | ¬ v ≠ 1} = 0 by simp)] with
    v (hv1 : v ≠ 1)
  by_cases hv : v ∈ Ioo (0 : ℝ) t
  · rw [Set.indicator_of_mem hv]
    by_cases hlt1 : v < 1
    · have hm : v ∈ Ioo (0 : ℝ) (min t 1) := ⟨hv.1, lt_min hv.2 hlt1⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem (show v ∈ Icc (0 : ℝ) 1 from
        ⟨hv.1.le, hlt1.le⟩), Pi.one_apply, mul_one]
    · have hnot : v ∉ Ioo (0 : ℝ) (min t 1) := fun h ↦ hlt1 (lt_of_lt_of_le h.2 (min_le_right t 1))
      have hnot_cc : v ∉ Icc (0 : ℝ) 1 := fun h ↦ hlt1 (lt_of_le_of_ne h.2 hv1)
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot_cc, mul_zero]
  · have hnot : v ∉ Ioo (0 : ℝ) (min t 1) :=
      fun h ↦ hv ⟨h.1, lt_of_lt_of_le h.2 (min_le_left t 1)⟩
    rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hnot]

/-- Explicit value of `tauConvUnitIndicator α t` for `0 < t ≤ 1`:
$(\sin(\pi\alpha) / \pi) t^\alpha$. -/
lemma tauConvUnitIndicator_eq_rpow_of_le_one {α t : ℝ} (hα0 : 0 < α) (ht0 : 0 < t)
    (ht1 : t ≤ 1) :
    tauConvUnitIndicator α t = (Real.sin (Real.pi * α) / Real.pi) * t ^ α := by
  rw [tauConvUnitIndicator_apply, ite_eq_left ht0, min_eq_left ht1]
  have hcongr : ∫ v in Ioo 0 t, stableThorinDensity α (t - v) =
      (α * Real.sin (Real.pi * α) / Real.pi) * ∫ v in Ioo 0 t, (t - v) ^ (α - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    rw [stableThorinDensity_apply, ite_eq_left (sub_pos.mpr hv.2)]
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht0.le,
    intervalIntegral.integral_comp_sub_left (fun w : ℝ ↦ w ^ (α - 1)) t, sub_self, sub_zero,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1)), sub_add_cancel,
    Real.zero_rpow hα0.ne', sub_zero]
  field_simp [hα0.ne', Real.pi_pos.ne']

/-- Laplace transform of `tauConvUnitIndicator α` equals `bfryGGCDensity α x` for $x > 0$
(Table 3 Row 4 L997 -> L998). -/
theorem laplace_tauConvUnitIndicator {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    ∫ t in Ioi 0, Real.exp (-(x * t)) * tauConvUnitIndicator α t = bfryGGCDensity α x := by
  let G : ℝ → ℝ → ℝ≥0∞ := fun t v ↦
    ENNReal.ofReal (if v < t then Real.exp (-(x * t)) * stableThorinDensity α (t - v) else 0)
  have hG_meas : Measurable (Function.uncurry G) := ENNReal.measurable_ofReal.comp
    (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((Real.measurable_exp.comp (measurable_const.mul measurable_fst).neg).mul
        ((measurable_stableThorinDensity α).comp (measurable_fst.sub measurable_snd)))
      measurable_const)
  have hswap : ∫⁻ t in Ioi 0, ∫⁻ v in Ioo 0 1, G t v =
      ∫⁻ v in Ioo 0 1, ∫⁻ t in Ioi 0, G t v :=
    lintegral_lintegral_swap hG_meas.aemeasurable
  have hlhs : ∫⁻ t in Ioi 0, ∫⁻ v in Ioo 0 1, G t v =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (Real.exp (-(x * t)) * tauConvUnitIndicator α t) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    let f : ℝ → ℝ := fun v ↦ if v < t then stableThorinDensity α (t - v) else 0
    have hf_meas : Measurable f :=
      Measurable.ite (measurableSet_lt measurable_id measurable_const)
        ((measurable_stableThorinDensity α).comp (measurable_const.sub measurable_id))
        measurable_const
    have hf_nn : ∀ v, 0 ≤ f v := fun v ↦ by
      dsimp [f]; split_ifs <;> [exact stableThorinDensity_nonneg hα0 hα1 _; exact le_rfl]
    have hf_int : IntegrableOn f (Ioo 0 1) := by
      rw [← integrable_indicator_iff measurableSet_Ioo]
      refine ((integrable_indicator_iff measurableSet_Ioo).mpr
        (integrableOn_stableThorinDensity_sub hα0 t)).congr (ae_of_all _ fun v ↦ ?_)
      by_cases hv : v ∈ Ioo (0 : ℝ) 1
      · by_cases hvt : v < t
        · simp [f, hv.1, hv.2, hvt]
        · simp [f, hv.1, hv.2, hvt]
      · have hnot : v ∉ Ioo (0 : ℝ) (min t 1) :=
          fun h ↦ hv ⟨h.1, lt_of_lt_of_le h.2 (min_le_right t 1)⟩
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hv]
    have hpull : ∫⁻ v in Ioo 0 1, G t v =
        ENNReal.ofReal (Real.exp (-(x * t))) * ∫⁻ v in Ioo 0 1, ENNReal.ofReal (f v) := by
      rw [← lintegral_const_mul _ hf_meas.ennreal_ofReal]
      refine setLIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
      dsimp [G, f]; by_cases hvt : v < t
      · simp [hvt, ENNReal.ofReal_mul (Real.exp_pos _).le]
      · simp [hvt]
    rw [hpull, ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn),
      ← tauConvUnitIndicator_eq_Ioo_one ht, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hrhs : ∫⁻ v in Ioo 0 1, ∫⁻ t in Ioi 0, G t v =
      ENNReal.ofReal (bfryGGCDensity α x) := by
    have hinner (v : ℝ) (hv : v ∈ Ioo 0 1) :
        ∫⁻ t in Ioi 0, G t v =
          ENNReal.ofReal (Real.exp (-(x * v)) * stableCanonicalDensity α x) := by
      have hsub1 : ∫⁻ t in Ioi 0, G t v =
          ∫⁻ t, (Ioi v).indicator
            (fun t ↦ ENNReal.ofReal (Real.exp (-(x * t)) * stableThorinDensity α (t - v))) t := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht0 : 0 < t
        · by_cases hvt : v < t
          · simp [G, ht0, hvt]
          · simp [G, ht0, hvt]
        · have hnot : ¬ v < t := fun h ↦ ht0 (hv.1.trans h)
          simp [ht0, hnot]
      have hshift : ∫⁻ t, (Ioi v).indicator
            (fun t ↦ ENNReal.ofReal (Real.exp (-(x * t)) * stableThorinDensity α (t - v))) t =
          ∫⁻ w in Ioi 0, ENNReal.ofReal (Real.exp (-(x * (v + w))) *
            stableThorinDensity α w) := by
        rw [← lintegral_add_left_eq_self _ v, ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun w ↦ ?_
        by_cases hw : 0 < w
        · simp [hw, show v < v + w by linarith]
        · simp [hw, show ¬ v < v + w by linarith]
      have hst_meas : Measurable fun w : ℝ ↦ Real.exp (-(x * w)) * stableThorinDensity α w :=
        (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul
          (measurable_stableThorinDensity α)
      have hst_int : IntegrableOn (fun w : ℝ ↦ Real.exp (-(x * w)) * stableThorinDensity α w)
          (Ioi 0) := by
        let c : ℝ := α * Real.sin (Real.pi * α) / Real.pi
        have h0 : IntegrableOn (fun w : ℝ ↦ Real.exp (-(x * w)) * w ^ (α - 1)) (Ioi 0) := by
          have hg := (integrableOn_Ioi_comp_mul_left_iff
            (fun r : ℝ ↦ Real.exp (-r) * r ^ (α - 1)) 0 hx).mpr
            (by simpa [mul_zero] using Real.GammaIntegral_convergent hα0)
          refine IntegrableOn.congr_fun (hg.const_mul (x ^ (-(α - 1))))
            (fun w (hw : 0 < w) ↦ ?_) measurableSet_Ioi
          rw [Real.mul_rpow hx.le hw.le, ← mul_assoc, mul_comm (x ^ (-(α - 1))), mul_assoc,
            ← mul_assoc (x ^ (-(α - 1))), ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero,
            one_mul]
        refine IntegrableOn.congr_fun (h0.const_mul c) (fun w (hw : 0 < w) ↦ ?_) measurableSet_Ioi
        rw [stableThorinDensity_apply, ite_eq_left hw]; ring
      have hpull : ∫⁻ w in Ioi 0, ENNReal.ofReal (Real.exp (-(x * (v + w))) *
            stableThorinDensity α w) =
          ENNReal.ofReal (Real.exp (-(x * v))) *
            ∫⁻ w in Ioi 0, ENNReal.ofReal (Real.exp (-(x * w)) * stableThorinDensity α w) := by
        rw [← lintegral_const_mul _ hst_meas.ennreal_ofReal]
        refine setLIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_add, neg_add, Real.exp_add, mul_assoc]
      have hlap1 := laplace_stableThorinDensity hα0 hα1 hx (z := 1)
      simp only [one_mul] at hlap1
      rw [hsub1, hshift, hpull, ← ofReal_integral_eq_lintegral_ofReal hst_int
          (ae_of_all _ fun w ↦ mul_nonneg (Real.exp_pos _).le
            (stableThorinDensity_nonneg hα0 hα1 w)),
        hlap1, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hint_v : IntegrableOn (fun v : ℝ ↦ Real.exp (-(x * v)) * stableCanonicalDensity α x)
        (Ioo 0 1) :=
      ((by fun_prop : Continuous fun v : ℝ ↦ Real.exp (-(x * v)) *
        stableCanonicalDensity α x).intervalIntegrable 0 1).1.mono_set Ioo_subset_Ioc_self
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner,
      ← ofReal_integral_eq_lintegral_ofReal hint_v (ae_of_all _ fun v ↦
        mul_nonneg (Real.exp_pos _).le (stableCanonicalDensity_nonneg hα0 hα1 x)),
      integral_mul_const]
    simp_rw [mul_comm x _]
    rw [integral_Ioo_exp_neg_mul hx, mul_comm _ (stableCanonicalDensity α x)]
    congr 1; rw [bfryGGCDensity_apply, ite_eq_left hx]
  rw [hlhs, hrhs] at hswap
  have hlhs_aesm : AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-(x * t)) * tauConvUnitIndicator α t) (volume.restrict (Ioi 0)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
      (measurable_tauConvUnitIndicator α)).aestronglyMeasurable
  have hlhs_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      fun t : ℝ ↦ Real.exp (-(x * t)) * tauConvUnitIndicator α t :=
    ae_of_all _ fun t ↦ mul_nonneg (Real.exp_pos _).le (tauConvUnitIndicator_nonneg hα0 hα1 t)
  rw [integral_eq_lintegral_of_nonneg_ae hlhs_nn hlhs_aesm, hswap,
    ENNReal.toReal_ofReal (bfryGGCDensity_nonneg hα0 hα1 x)]

/-- Integrability of `log (1 + t⁻¹) * tauConvUnitIndicator α t` on `(0, ∞)` for `0 < α < 1`. -/
lemma integrableOn_thorinWeight_tauConvUnitIndicator {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (fun t : ℝ ↦ Real.log (1 + t⁻¹) * tauConvUnitIndicator α t) (Ioi 0) := by
  let c : ℝ := α * Real.sin (Real.pi * α) / Real.pi
  have hc : 0 ≤ c := by
    have := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0)
      (mul_lt_of_lt_one_right Real.pi_pos hα1)
    positivity
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Real.log (1 + t⁻¹) * tauConvUnitIndicator α t) (volume.restrict (Ioi 0)) :=
    ((Real.measurable_log.comp (measurable_const.add measurable_id.inv)).mul
      (measurable_tauConvUnitIndicator α)).aestronglyMeasurable
  have hIoc1 : IntegrableOn (fun t : ℝ ↦ Real.log (1 + t⁻¹) * tauConvUnitIndicator α t)
      (Ioc 0 1) := by
    let C₁ : ℝ := (Real.sin (Real.pi * α) / Real.pi) * (2 / α * 2 ^ (α / 2))
    have hpow : IntegrableOn (fun t : ℝ ↦ C₁ * t ^ (α / 2)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < α / 2)).1.const_mul C₁
    refine hpow.mono' (hmeas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨ht0, ht1⟩
    have h1t : 0 < 1 + t⁻¹ := add_pos one_pos (inv_pos.mpr ht0)
    have ht_inv : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).mpr ht1
    have hlog : Real.log (1 + t⁻¹) ≤ (2 / α) * 2 ^ (α / 2) * t ^ (-α / 2) := by
      have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h1t (α / 2))
      have hmul := mul_le_mul_of_nonneg_left hsub (show 0 ≤ 2 / α by positivity)
      rw [Real.log_rpow h1t, ← mul_assoc, show 2 / α * (α / 2) = 1 by field_simp [hα0.ne'],
        one_mul] at hmul
      have h2t : (1 + t⁻¹) ^ (α / 2) ≤ (2 * t⁻¹) ^ (α / 2) :=
        Real.rpow_le_rpow h1t.le (by linarith) (by positivity)
      rw [Real.mul_rpow zero_le_two (inv_nonneg.mpr ht0.le), Real.inv_rpow ht0.le,
        ← Real.rpow_neg ht0.le, show -(α / 2) = -α / 2 by ring] at h2t
      nlinarith [show 0 ≤ 2 / α by positivity]
    have hnn : 0 ≤ Real.log (1 + t⁻¹) * tauConvUnitIndicator α t :=
      mul_nonneg (Real.log_nonneg (by linarith [inv_nonneg.mpr ht0.le]))
        (tauConvUnitIndicator_nonneg hα0 hα1 t)
    rw [Real.norm_of_nonneg hnn, tauConvUnitIndicator_eq_rpow_of_le_one hα0 ht0 ht1]
    have hsin : 0 < Real.sin (Real.pi * α) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos hα0) (mul_lt_of_lt_one_right Real.pi_pos hα1)
    calc Real.log (1 + t⁻¹) * ((Real.sin (Real.pi * α) / Real.pi) * t ^ α)
        ≤ ((2 / α) * 2 ^ (α / 2) * t ^ (-α / 2)) *
            ((Real.sin (Real.pi * α) / Real.pi) * t ^ α) :=
          mul_le_mul_of_nonneg_right hlog
            (mul_nonneg (div_nonneg hsin.le Real.pi_pos.le) (Real.rpow_nonneg ht0.le _))
      _ = C₁ * (t ^ (-α / 2) * t ^ α) := by dsimp [C₁]; ring
      _ = C₁ * t ^ (α / 2) := by rw [← Real.rpow_add ht0, show -α / 2 + α = α / 2 by ring]
  have hIoc2 : IntegrableOn (fun t : ℝ ↦ Real.log (1 + t⁻¹) * tauConvUnitIndicator α t)
      (Ioc 1 2) := by
    have hbd : IntegrableOn (fun _ : ℝ ↦ Real.sin (Real.pi * α) / Real.pi) (Ioc 1 2) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    refine hbd.mono' (hmeas.mono_measure (Measure.restrict_mono
      (by intro _ h; exact zero_lt_one.trans h.1 : Ioc (1 : ℝ) 2 ⊆ Ioi 0) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨ht1, _⟩
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hlog : Real.log (1 + t⁻¹) ≤ 1 := by
      have hsub := Real.log_le_sub_one_of_pos (add_pos one_pos (inv_pos.mpr ht0))
      have ht_inv : t⁻¹ ≤ 1 := (inv_le_one₀ ht0).mpr ht1.le
      linarith
    have htau : tauConvUnitIndicator α t ≤ Real.sin (Real.pi * α) / Real.pi := by
      rw [tauConvUnitIndicator_apply, ite_eq_left ht0, min_eq_right ht1.le]
      have h1 : ∫ v in Ioo (0 : ℝ) 1, stableThorinDensity α (t - v) ≤
          ∫ v in Ioo (0 : ℝ) 1, c * (1 - v) ^ (α - 1) := by
        refine setIntegral_mono_on (integrableOn_stableThorinDensity_sub hα0 t |>.congr_set_ae
            (by rw [min_eq_right ht1.le]))
          ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨zero_lt_one, hα0⟩).congr_fun
            (fun v _ ↦ by simp) measurableSet_Ioo |>.const_mul c)
          measurableSet_Ioo fun v hv ↦ ?_
        have h1v : 0 < 1 - v := sub_pos.mpr hv.2
        have htv : 1 - v ≤ t - v := by linarith
        rw [stableThorinDensity_apply, ite_eq_left (lt_of_lt_of_le h1v htv)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos h1v htv (by linarith : α - 1 ≤ 0)) hc
      have h2 : ∫ v in Ioo (0 : ℝ) 1, c * (1 - v) ^ (α - 1) =
          Real.sin (Real.pi * α) / Real.pi := by
        rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_comp_sub_left (fun w : ℝ ↦ w ^ (α - 1)) 1,
          sub_self, sub_zero, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1)),
          sub_add_cancel, Real.one_rpow, Real.zero_rpow hα0.ne', sub_zero]
        dsimp [c]; field_simp [hα0.ne', Real.pi_pos.ne']
      linarith
    have hnn : 0 ≤ Real.log (1 + t⁻¹) * tauConvUnitIndicator α t :=
      mul_nonneg (Real.log_nonneg (by linarith [inv_nonneg.mpr ht0.le]))
        (tauConvUnitIndicator_nonneg hα0 hα1 t)
    rw [Real.norm_of_nonneg hnn]
    exact (mul_le_mul hlog htau (tauConvUnitIndicator_nonneg hα0 hα1 t) zero_le_one).trans_eq
      (one_mul _)
  have hIoi2 : IntegrableOn (fun t : ℝ ↦ Real.log (1 + t⁻¹) * tauConvUnitIndicator α t)
      (Ioi 2) := by
    let C₂ : ℝ := c * (1 / 2 : ℝ) ^ (α - 1)
    have hpow : IntegrableOn (fun t : ℝ ↦ C₂ * t ^ (α - 2)) (Ioi 2) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : α - 2 < -1) zero_lt_two).const_mul C₂
    refine hpow.mono' (hmeas.mono_measure (Measure.restrict_mono
      (Ioi_subset_Ioi zero_le_two) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht2 : 2 < t)
    have ht0 : 0 < t := zero_lt_two.trans ht2
    have hlog : Real.log (1 + t⁻¹) ≤ t⁻¹ := by
      simpa using Real.log_le_sub_one_of_pos (add_pos one_pos (inv_pos.mpr ht0))
    have htau : tauConvUnitIndicator α t ≤ c * (t / 2) ^ (α - 1) := by
      rw [tauConvUnitIndicator_apply, ite_eq_left ht0, min_eq_right (by linarith)]
      have h1 : ∫ v in Ioo (0 : ℝ) 1, stableThorinDensity α (t - v) ≤
          ∫ _ in Ioo (0 : ℝ) 1, c * (t / 2) ^ (α - 1) := by
        refine setIntegral_mono_on ((integrableOn_stableThorinDensity_sub hα0 t).congr_set_ae
            (by rw [min_eq_right (by linarith)]))
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioo fun v hv ↦ ?_
        have ht2_le : t / 2 ≤ t - v := by linarith [hv.2]
        rw [stableThorinDensity_apply, ite_eq_left (by linarith : 0 < t - v)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (half_pos ht0) ht2_le (by linarith : α - 1 ≤ 0)) hc
      simpa [Measure.real, Real.volume_Ioo] using h1
    have hnn : 0 ≤ Real.log (1 + t⁻¹) * tauConvUnitIndicator α t :=
      mul_nonneg (Real.log_nonneg (by linarith [inv_nonneg.mpr ht0.le]))
        (tauConvUnitIndicator_nonneg hα0 hα1 t)
    rw [Real.norm_of_nonneg hnn]
    calc Real.log (1 + t⁻¹) * tauConvUnitIndicator α t
        ≤ t⁻¹ * (c * (t / 2) ^ (α - 1)) :=
          mul_le_mul hlog htau (tauConvUnitIndicator_nonneg hα0 hα1 t) (inv_nonneg.mpr ht0.le)
      _ = c * (t ^ (-1 : ℝ) * (t * (1 / 2)) ^ (α - 1)) := by
          rw [Real.rpow_neg_one, div_eq_mul_inv, ← one_div]; ring
      _ = C₂ * (t ^ (-1 : ℝ) * t ^ (α - 1)) := by
          rw [Real.mul_rpow ht0.le (by norm_num)]; dsimp [C₂]; ring
      _ = C₂ * t ^ (α - 2) := by
          rw [← Real.rpow_add ht0, show (-1 : ℝ) + (α - 1) = α - 2 by ring]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    ← Ioc_union_Ioi_eq_Ioi (one_le_two : (1 : ℝ) ≤ 2)]
  exact hIoc1.union (hIoc2.union hIoi2)

/-- Stieltjes transform of `tauConvUnitIndicator α` on `(0, ∞)` equals `(1 + s)^α - s^α`
(Table 3 Row 4 L997 -> L999). -/
theorem stieltjes_tauConvUnitIndicator {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    ∫ t in Ioi 0, (s + t)⁻¹ * tauConvUnitIndicator α t = (1 + s) ^ α - s ^ α := by
  have hlap := laplace_ggcCanonicalDensity (measurable_tauConvUnitIndicator α)
    (tauConvUnitIndicator_nonneg hα0 hα1)
    (integrableOn_thorinWeight_tauConvUnitIndicator hα0 hα1) hs
  have hcongr : ∫ x in Ioi 0, Real.exp (-(s * x)) *
        ggcCanonicalDensity (tauConvUnitIndicator α) x =
      ∫ x in Ioi 0, Real.exp (-(s * x)) * bfryGGCDensity α x :=
    setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      rw [ggcCanonicalDensity_apply, ite_eq_left hx, laplace_tauConvUnitIndicator hα0 hα1 hx]
  rw [← hlap, hcongr, laplace_bfryGGCDensity hα0 hα1 hs.le]

/-! ### Row 5 (`halfgenBFRYGGC`): Half-Index Bessel GGC ($\alpha = 1/2$, $\mu > 0$) -/

/-- Half-index GGC Bessel density (Table 3 Row 5 `halfgenBFRYGGC`, L1012):
$f(x \mid \mu) = \frac{\mu}{x} e^{-x/2} I_\mu(x/2)$ for $x > 0$ (`0` for $x \le 0$). -/
def besselGGCDensity (μ x : ℝ) : ℝ :=
  if 0 < x then (μ / x) * Real.exp (-(x / 2)) * Real.besselI μ (x / 2) else 0

/-- Definitional unfolding of `besselGGCDensity`. -/
lemma besselGGCDensity_def (μ x : ℝ) :
    besselGGCDensity μ x =
      if 0 < x then (μ / x) * Real.exp (-(x / 2)) * Real.besselI μ (x / 2) else 0 := by rfl

/-- Evaluation lemma for `besselGGCDensity`. -/
@[simp] lemma besselGGCDensity_apply (μ x : ℝ) :
    besselGGCDensity μ x =
      if 0 < x then (μ / x) * Real.exp (-(x / 2)) * Real.besselI μ (x / 2) else 0 := by rfl

/-- Nonnegativity of `besselGGCDensity` for `0 < μ`. -/
lemma besselGGCDensity_nonneg {μ : ℝ} (hμ : 0 < μ) (x : ℝ) : 0 ≤ besselGGCDensity μ x := by
  rw [besselGGCDensity_apply]; split_ifs with hx
  · have := Real.besselI_pos (by linarith : -1 < μ) (half_pos hx)
    positivity
  · exact le_rfl

/-- Measurability of `x ↦ besselGGCDensity μ x`. -/
@[fun_prop] lemma measurable_besselGGCDensity (μ : ℝ) : Measurable (besselGGCDensity μ) := by
  rw [funext (besselGGCDensity_apply μ)]
  exact Measurable.ite measurableSet_Ioi
    (((measurable_const.div measurable_id).mul
      (Real.measurable_exp.comp (measurable_id.div_const 2).neg)).mul
      (Real.measurable_besselI.comp (measurable_const.prodMk (measurable_id.div_const 2))))
    measurable_const

/-- Consistency between Rows 4 and 5 at $\alpha = \mu = 1/2$: `besselGGCDensity (1 / 2) x =
bfryGGCDensity (1 / 2) x`. -/
theorem besselGGCDensity_half_eq_bfryGGCDensity (x : ℝ) :
    besselGGCDensity (1 / 2) x = bfryGGCDensity (1 / 2) x := by
  by_cases hx : 0 < x
  · have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hcoef : ((1 / 2 : ℝ) / Real.sqrt Real.pi) * (Real.sqrt x)⁻¹ *
        (Real.sqrt Real.pi / Real.sqrt x) = (1 / 2 : ℝ) / x := by
      calc ((1 / 2 : ℝ) / Real.sqrt Real.pi) * (Real.sqrt x)⁻¹ *
            (Real.sqrt Real.pi / Real.sqrt x)
          = (1 / 2 : ℝ) * (Real.sqrt Real.pi / Real.sqrt Real.pi) *
              (Real.sqrt x * Real.sqrt x)⁻¹ := by ring
        _ = (1 / 2 : ℝ) * 1 * x⁻¹ := by rw [div_self hpi, hsq]
        _ = (1 / 2 : ℝ) / x := by ring
    rw [bfryGGCDensity_eq_besselI_half hx, besselGGCDensity_apply, ite_eq_left hx,
      stableCanonicalDensity_apply, ite_eq_left hx, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
      Real.Gamma_one_half_eq, Real.sqrt_div Real.pi_pos.le, Real.rpow_neg hx.le,
      ← Real.sqrt_eq_rpow]
    rw [show (1 / 2 / Real.sqrt Real.pi * (Real.sqrt x)⁻¹) *
          (Real.sqrt Real.pi / Real.sqrt x) * Real.exp (-(x / 2)) *
          Real.besselI (1 / 2) (x / 2) =
        ((1 / 2 / Real.sqrt Real.pi) * (Real.sqrt x)⁻¹ * (Real.sqrt Real.pi / Real.sqrt x)) *
          Real.exp (-(x / 2)) * Real.besselI (1 / 2) (x / 2) by ring, hcoef]
  · rw [besselGGCDensity_apply, ite_eq_right hx, bfryGGCDensity_apply, ite_eq_right hx]

/-- At $\alpha = 1/2$, `bfryIntervalDensity (1 / 2) 1` equals `ProbabilityTheory.betaPDFReal (1 / 2)
(1 / 2)` (Bondesson Example 3.2.3, L1018, L1071–1075). -/
theorem bfryIntervalDensity_half_one_eq_betaPDFReal (u : ℝ) :
    bfryIntervalDensity (1 / 2) 1 u = ProbabilityTheory.betaPDFReal (1 / 2) (1 / 2) u := by
  rw [← TauCeti.Probability.arcsinePDFReal_eq_betaPDFReal u]
  by_cases hu : u ∈ Ioo 0 1
  · have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    rw [TauCeti.Probability.arcsinePDFReal_of_mem hu,
      bfryIntervalDensity_eq_simple (by norm_num) (by norm_num) one_pos hu,
      bfryIntervalSimpleDensity_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hu)]
    have hsin : Real.sin (Real.pi * (1 / 2)) = 1 := by rw [mul_one_div, Real.sin_pi_div_two]
    have hcos : Real.cos (Real.pi * (1 / 2)) = 0 := by rw [mul_one_div, Real.cos_pi_div_two]
    have hden : u ^ (2 * (1 / 2 : ℝ)) - 2 * 1 * (1 - u) ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) * 0 +
        1 ^ 2 * (1 - u) ^ (2 * (1 / 2 : ℝ)) = 1 := by
      rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one]; ring
    rw [hsin, hcos, hden, div_one, show ((1 - (1 / 2 : ℝ)) / (1 / 2)) = 1 by norm_num,
      mul_one, one_mul, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hu0.le,
      Real.rpow_neg hu1.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul hu0.le]
    field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr hu0).ne', (Real.sqrt_pos.mpr hu1).ne']
  · rw [TauCeti.Probability.arcsinePDFReal_of_notMem hu, bfryIntervalDensity_apply,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hu h)]

/-- At $\alpha = 1/2$, `bfryThorinDensity (1 / 2) μ u = μ * betaPDFReal (1 / 2) (1 / 2) u`
(Table 3 Row 5 L1018). -/
theorem bfryThorinDensity_half_eq_mul_betaPDFReal (μ u : ℝ) :
    bfryThorinDensity (1 / 2) μ u = μ * ProbabilityTheory.betaPDFReal (1 / 2) (1 / 2) u := by
  rw [bfryThorinDensity_apply, bfryIntervalDensity_half_one_eq_betaPDFReal]

/-- Laplace transform of `betaPDFReal (1 / 2) (1 / 2)` on `(0, 1)` equals
$e^{-x/2} I_0(x/2)$ for $x \ge 0$ (Table 3 Row 5 L1018 -> L1019). -/
theorem laplace_betaPDFReal_half {x : ℝ} (_hx : 0 ≤ x) :
    ∫ u in Ioo 0 1, Real.exp (-(x * u)) * ProbabilityTheory.betaPDFReal (1 / 2) (1 / 2) u =
      Real.exp (-(x / 2)) * Real.besselI 0 (x / 2) := by
  let φ : ℝ → ℝ := fun θ ↦ (1 - Real.cos θ) / 2
  let φ' : ℝ → ℝ := fun θ ↦ Real.sin θ / 2
  have hφ_im : φ '' Ioo 0 Real.pi = Ioo 0 1 := by
    ext u; refine ⟨?_, fun hu ↦ ?_⟩
    · rintro ⟨θ, hθ, rfl⟩
      have h1 : Real.cos θ < 1 := by
        simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨hθ.1.le, hθ.2.le⟩ hθ.1
      have h2 : -1 < Real.cos θ := by
        simpa [Real.cos_pi] using Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩
          ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
      exact ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
    · refine ⟨Real.arccos (1 - 2 * u), ⟨Real.arccos_pos.mpr (by linarith [hu.1]),
        Real.arccos_lt_pi.mpr (by linarith [hu.2])⟩, ?_⟩
      dsimp [φ]; rw [Real.cos_arccos (by linarith [hu.2]) (by linarith [hu.1])]; ring
  have hφ_inj : InjOn φ (Ioo 0 Real.pi) := fun θ₁ h₁ θ₂ h₂ heq ↦ by
    have hcos : Real.cos θ₁ = Real.cos θ₂ := by dsimp [φ] at heq; linarith
    exact Real.strictAntiOn_cos.injOn ⟨h₁.1.le, h₁.2.le⟩ ⟨h₂.1.le, h₂.2.le⟩ hcos
  have hφ_deriv : ∀ θ ∈ Ioo 0 Real.pi, HasDerivWithinAt φ (φ' θ) (Ioo 0 Real.pi) θ := fun θ _ ↦
    (((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)).div_const 2).congr_deriv
      (by simp [φ']) |>.hasDerivWithinAt
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv
    hφ_inj (fun u : ℝ ↦ Real.exp (-(x * u)) * ProbabilityTheory.betaPDFReal (1 / 2) (1 / 2) u)
  rw [hφ_im] at hchg
  have hcongr : ∫ θ in Ioo 0 Real.pi, |φ' θ| • (Real.exp (-(x * φ θ)) *
        ProbabilityTheory.betaPDFReal (1 / 2) (1 / 2) (φ θ)) =
      (Real.pi⁻¹ * Real.exp (-(x / 2))) *
        ∫ θ in Ioo 0 Real.pi, Real.exp ((x / 2) * Real.cos θ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ (hθ : θ ∈ Ioo 0 Real.pi) ↦ ?_
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have h1 : Real.cos θ < 1 := by
      simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hθ.1.le, hθ.2.le⟩ hθ.1
    have h2 : -1 < Real.cos θ := by
      simpa [Real.cos_pi] using Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩
        ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
    have hφ_mem : φ θ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
    have hsq : φ θ * (1 - φ θ) = (Real.sin θ / 2) ^ 2 := by
      dsimp [φ]
      have := Real.sin_sq_add_cos_sq θ
      nlinarith
    have hsqrt : Real.sqrt (φ θ * (1 - φ θ)) = Real.sin θ / 2 := by
      rw [hsq, Real.sqrt_sq (by linarith)]
    rw [← TauCeti.Probability.arcsinePDFReal_eq_betaPDFReal,
      TauCeti.Probability.arcsinePDFReal_of_mem hφ_mem, hsqrt, smul_eq_mul,
      abs_of_pos (half_pos hsin)]
    have hexp : Real.exp (-(x * φ θ)) = Real.exp (-(x / 2)) * Real.exp ((x / 2) * Real.cos θ) := by
      rw [← Real.exp_add]; dsimp [φ]; congr 1; ring
    rw [hexp]; field_simp [Real.pi_pos.ne', hsin.ne']
  have hcos_int : ∫ θ in Ioo 0 Real.pi, Real.exp ((x / 2) * Real.cos θ) =
      Real.pi * Real.besselI 0 (x / 2) := by
    have h0 := Real.integral_exp_mul_cos_mul_cos (x / 2) 0
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at h0
    have hcont : Continuous (fun θ : ℝ ↦ Real.exp (x / 2 * Real.cos θ)) := by fun_prop
    have heven : ∫ θ in -Real.pi..Real.pi, Real.exp (x / 2 * Real.cos θ) =
        2 * ∫ θ in 0..Real.pi, Real.exp (x / 2 * Real.cos θ) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-Real.pi) 0) (hcont.intervalIntegrable 0 Real.pi),
        show (∫ θ in -Real.pi..0, Real.exp (x / 2 * Real.cos θ)) =
            ∫ θ in 0..Real.pi, Real.exp (x / 2 * Real.cos θ) by
          have h := intervalIntegral.integral_comp_neg (fun θ : ℝ ↦ Real.exp (x / 2 * Real.cos θ))
            (a := 0) (b := Real.pi)
          simp only [neg_zero, Real.cos_neg] at h; exact h.symm, two_mul]
    rw [heven] at h0
    have hpi : ∫ θ in 0..Real.pi, Real.exp (x / 2 * Real.cos θ) =
        Real.pi * Real.besselI 0 (x / 2) := by linarith
    simpa [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo] using hpi
  rw [hchg, hcongr, hcos_int]
  field_simp [Real.pi_pos.ne']

/-- Laplace transform of `besselGGCDensity μ` for $\mu > 0$ and $s \ge 0$
(Table 3 Row 5 L1012 -> L1013):
$\int_0^\infty e^{-s x} f(x \mid \mu)\,dx = (\sqrt{1 + s} - \sqrt{s})^{2\mu}$. -/
theorem laplace_besselGGCDensity {μ s : ℝ} (hμ : 0 < μ) (hs : 0 ≤ s) :
    ∫ x in Ioi 0, Real.exp (-(s * x)) * besselGGCDensity μ x =
      (Real.sqrt (1 + s) - Real.sqrt s) ^ (2 * μ) := by
  have hcongr : ∫ x in Ioi 0, Real.exp (-(s * x)) * besselGGCDensity μ x =
      ∫ x in Ioi 0, Real.exp (-(s * x)) *
        ((μ / x) * Real.exp (-(x / 2)) * Real.besselI μ (x / 2)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      rw [besselGGCDensity_apply, ite_eq_left hx]
  exact hcongr.trans (laplace_besselI_mu hμ hs)

/-- Unit-mass normalization $\int_0^\infty besselGGCDensity\ \mu\ x\,dx = 1$ for $\mu > 0$. -/
theorem integral_besselGGCDensity_eq_one {μ : ℝ} (hμ : 0 < μ) :
    ∫ x in Ioi 0, besselGGCDensity μ x = 1 := by
  have h := laplace_besselGGCDensity hμ le_rfl
  simpa using h

private lemma besselGGCDensity_lintegral_eq_one {μ : ℝ} (hμ : 0 < μ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (besselGGCDensity μ x) = 1 := by
  have h0 : ∫⁻ x in (Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (besselGGCDensity μ x) = 0 :=
    (setLIntegral_congr_fun measurableSet_Ioi.compl (g := fun _ ↦ 0) fun x hx ↦ by
      rw [besselGGCDensity_apply,
        ite_eq_right (fun h : 0 < x ↦ hx h), ENNReal.ofReal_zero]).trans lintegral_zero
  rw [← lintegral_add_compl _ measurableSet_Ioi, h0, add_zero]
  have hint : IntegrableOn (besselGGCDensity μ) (Ioi 0) := by
    have h1 : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (besselGGCDensity μ x) ≠ ⊤ := by
      by_contra htop
      have h := integral_besselGGCDensity_eq_one hμ
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (besselGGCDensity_nonneg hμ))
        (measurable_besselGGCDensity μ).aestronglyMeasurable, htop, ENNReal.toReal_top] at h
      exact zero_ne_one h
    exact ⟨(measurable_besselGGCDensity μ).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (besselGGCDensity_nonneg hμ))).mpr
        (lt_top_iff_ne_top.mpr h1)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (besselGGCDensity_nonneg hμ)),
    integral_besselGGCDensity_eq_one hμ, ENNReal.ofReal_one]

/-- Bessel first-passage law `volume.withDensity (ENNReal.ofReal ∘ besselGGCDensity μ)` is a
generalized gamma convolution for $\mu > 0$ (Table 3 Row 5 `halfgenBFRYGGC`, L1071–1072). -/
theorem isGGC_besselGGCLaw {μ : ℝ} (hμ : 0 < μ) :
    ProbabilityTheory.IsGGC (volume.withDensity fun x ↦ ENNReal.ofReal (besselGGCDensity μ x)) := by
  refine ProbabilityTheory.isGGC_withDensity_of_isThorinBernsteinFunction
    (measurable_besselGGCDensity μ) (besselGGCDensity_nonneg hμ)
    (fun x hx ↦ by rw [besselGGCDensity_apply, ite_eq_right (not_lt.mpr hx.le)])
    (besselGGCDensity_lintegral_eq_one hμ) ?_
  refine (isThorinBernsteinFunction_mul_bfryExponent (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hμ.le).congr fun s (hs : 0 ≤ s) ↦ ?_
  have hcongr : ∫ x in Ioi (0 : ℝ), besselGGCDensity μ x * Real.exp (-(s * x)) =
      (Real.sqrt (1 + s) - Real.sqrt s) ^ (2 * μ) := by
    simpa only [mul_comm (besselGGCDensity μ _)] using laplace_besselGGCDensity hμ hs
  have hpos : 0 < Real.sqrt (1 + s) - Real.sqrt s :=
    sub_pos.mpr (Real.sqrt_lt_sqrt hs (by linarith))
  dsimp only
  rw [hcongr, bfryExponent_apply, Real.log_rpow hpos, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  simp only [one_div]
  ring

/-- Steutel–van Harn limit for the Bessel GGC density (Table 3 Row 5 L1016, L1076–1077):
$\lim_{n \to \infty} n x f(x \mid \mu / n) = \mu e^{-x/2} I_0(x/2)$ for $\mu > 0$, $x > 0$. -/
theorem tendsto_besselGGCDensity_steutel_van_harn {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * x * besselGGCDensity (μ / ((n : ℝ) + 1)) x)
      atTop (𝓝 (μ * Real.exp (-(x / 2)) * Real.besselI 0 (x / 2))) := by
  have hrew : ∀ n : ℕ, ((n : ℝ) + 1) * x * besselGGCDensity (μ / ((n : ℝ) + 1)) x =
      (μ * Real.exp (-(x / 2))) * Real.besselI (μ / ((n : ℝ) + 1)) (x / 2) := fun n ↦ by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    rw [besselGGCDensity_apply, ite_eq_left hx]
    field_simp [hn.ne', hx.ne']
  simp_rw [hrew]
  have hlim0 : Tendsto (fun n : ℕ ↦ (μ / ((n : ℝ) + 1), x / 2)) atTop (𝓝 (0, x / 2)) := by
    refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ Real.besselI p.1 p.2) (0, x / 2) :=
    Real.continuousAt_besselI (Or.inl (half_pos hx).ne')
  simpa [mul_assoc] using (hcont.tendsto.comp hlim0).const_mul (μ * Real.exp (-(x / 2)))

end

end Papers.arxiv_2609_22952
