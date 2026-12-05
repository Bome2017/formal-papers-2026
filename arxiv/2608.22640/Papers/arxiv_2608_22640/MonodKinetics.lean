module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Li, Mykhailo Potomkin, "Kinetics of an
   Expanding Bacterial Colony: Continuum Modeling and Analysis", arXiv:2608.22640 (v1),
   https://arxiv.org/abs/2608.22640. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind

import TauCeti.Analysis.SpecialFunctions.BesselI
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Monod Growth Kinetics, Convex Potential, and Modified Bessel Ratio

Analytic foundations for the dimensional and dimensionless Monod nutrient-uptake and cell-growth
kinetics, the associated strictly convex energy potential, quantitative polynomial and Lipschitz
bounds, the modified Bessel ratio `I₁ / I₀`, and the explicit modified-Bessel radial comparison
solution for bacterial colony expansion on agar (`arXiv:2608.22640v1`).

## Main declarations

* **Dimensional Monod growth kinetics**:
  - `dimMonodRate`, `dimMonodRate_def`, `dimMonodRate_zero`, `dimMonodRate_pos`,
    `dimMonodRate_nonneg`, `dimMonodRate_lt_lambdaB`, `dimMonodRate_mul_eq`.
* **Dimensionless Monod growth rate and clamped Lipschitz extension**:
  - `monodRate`, `monodRate_def`, `monodRate_zero`, `monodRate_one`, `monodRate_pos`,
    `monodRate_nonneg`, `monodRate_lt_one`, `abs_monodRate_le_one`.
  - `contDiffOn_monodRate`, `hasDerivAt_monodRate`, `deriv_monodRate`,
    `hasDerivAt_deriv_monodRate`, `monodRate_sub_monodRate`, `strictMonoOn_monodRate`,
    `monotoneOn_monodRate`, `abs_monodRate_sub_le`, `abs_deriv_monodRate_sub_le`.
  - `monodRateClamp`, `monodRateClamp_def`, `monodRateClamp_of_nonneg`, `monodRateClamp_of_nonpos`,
    `continuous_monodRateClamp`, `monodRateClamp_nonneg`, `monodRateClamp_lt_one`,
    `abs_monodRateClamp_sub_le`.
* **Monod convex potential and clamped `C¹` extension**:
  - `monodPotential`, `monodPotential_def`, `monodPotential_zero`, `monodPotential_one`,
    `two_mul_monodPotential_one`.
  - `contDiffOn_monodPotential`, `hasDerivAt_monodPotential`, `deriv_monodPotential`,
    `deriv2_monodPotential`.
  - `strictAntiOn_monodPotential_Ioo`, `strictMonoOn_monodPotential_Ici`, `monodPotential_nonneg`,
    `monodPotential_pos_iff`, `monodPotential_max_zero_le`,
    `monodPotential_sub_monodPotential_sub_monodRate_mul`,
    `monodRate_mul_sub_le_monodPotential_sub`, `strictConvexOn_monodPotential`,
    `strictConvexOn_monodPotential_Ici`, `abs_monodPotential_sub_le`.
  - `monodPotentialClamp`, `monodPotentialClamp_def`, `monodPotentialClamp_of_nonneg`,
    `monodPotentialClamp_of_nonpos`, `monodPotentialClamp_nonneg`,
    `hasDerivAt_monodPotentialClamp`, `convexOn_monodPotentialClamp`,
    `abs_monodPotentialClamp_sub_le`.
  - `tendsto_monodPotential_nhdsWithin_neg_one`, `tendsto_monodPotential_div_atTop`,
    `tendsto_monodPotential_atTop`.
* **Quantitative polynomial and square-root Lipschitz bounds**:
  - `monodPotential_le_self`, `monodPotential_lt_sq_div_two`, `monodPotential_le_sq_div_two`,
    `sq_div_six_lt_monodPotential`, `sq_div_six_le_monodPotential`.
  - `strictAntiOn_monodPotential_div_sq`, `div_sq_mul_sq_lt_monodPotential`,
    `monodPotential_bounds_of_lt`.
  - `monodPotential_le_mul_monodRate`, `mul_monodRate_le_two_mul_monodPotential`,
    `strictAntiOn_mul_monodRate_div_monodPotential`, `sq_div_two_mul_one_add_le_monodPotential`.
  - `hasDerivAt_sqrt_two_mul_monodPotential`, `continuous_sqrt_two_mul_monodPotential_clamp`,
    `abs_sqrt_two_mul_monodPotential_clamp_sub_le`.
* **Modified Bessel ratio `I₁ / I₀` and linear radial comparison solution**:
  - `besselIRatio`, `besselIRatio_def`, `besselIRatio_zero`, `besselI_zero_pos`, `besselI_one_pos`,
    `hasDerivAt_besselI_zero`, `deriv_besselI_zero`, `besselIRatio_pos`, `contDiff_besselIRatio`,
    `contDiffOn_besselIRatio`, `sq_besselI_one_lt_besselI_zero_mul_deriv`,
    `deriv_besselIRatio_pos`, `strictMonoOn_besselIRatio`.
  - `besselRadialSol`, `besselRadialSol_def`, `contDiff_besselRadialSol`,
    `hasDerivAt_besselRadialSol`, `deriv_besselRadialSol_zero`, `besselRadialSol_at_radius`,
    `deriv_besselRadialSol_at_radius`, `le_deriv_besselRadialSol_at_radius`,
    `deriv_mul_deriv_besselRadialSol`.

## Source correspondence

* `li2026bacterial.tex` (`arXiv:2608.22640v1`):
  - Section 2.1 (`\label{lambda}`, lines 677–681 & nondimensionalization lines 811–824):
    `dimMonodRate`, `dimMonodRate_pos`, `dimMonodRate_nonneg`, `dimMonodRate_lt_lambdaB`,
    `dimMonodRate_mul_eq`.
  - Section 2.2 (`\label{nondim-def-lambda}`, line 918; lines 1118, 1136, 1759, 3783):
    `monodRate`, `monodRate_sub_monodRate`, `strictMonoOn_monodRate`, `abs_monodRate_sub_le`,
    `abs_deriv_monodRate_sub_le`, `monodRateClamp`, `abs_monodRateClamp_sub_le`.
  - Section 2.2 (`\label{Fc}`, lines 972–988, 1064, 1093, 2005, 4058):
    `monodPotential`, `two_mul_monodPotential_one`, `contDiffOn_monodPotential`,
    `hasDerivAt_monodPotential`, `deriv2_monodPotential`, `monodPotential_pos_iff`,
    `strictConvexOn_monodPotential`, `abs_monodPotential_sub_le`, `monodPotentialClamp`,
    `hasDerivAt_monodPotentialClamp`, `tendsto_monodPotential_nhdsWithin_neg_one`,
    `tendsto_monodPotential_div_atTop`, `tendsto_monodPotential_atTop`.
  - Sections 3.1 & 3.2 (`\label{eqn_Lambda_estimate}`, lines 2482, 2497, 2515, 2731–2738):
    `monodPotential_le_self`, `monodPotential_lt_sq_div_two`, `sq_div_six_lt_monodPotential`,
    `strictAntiOn_monodPotential_div_sq`, `div_sq_mul_sq_lt_monodPotential`,
    `abs_sqrt_two_mul_monodPotential_clamp_sub_le`.
  - Section 4 (`\label{LLambda}`, lines 3944–3953, 4019–4026,
    4106, 4125–4158):
    `monodPotential_le_mul_monodRate`, `mul_monodRate_le_two_mul_monodPotential`,
    `strictAntiOn_mul_monodRate_div_monodPotential`, `sq_div_two_mul_one_add_le_monodPotential`,
    `besselIRatio`, `sq_besselI_one_lt_besselI_zero_mul_deriv`, `strictMonoOn_besselIRatio`,
    `besselRadialSol`, `deriv_besselRadialSol_at_radius`, `le_deriv_besselRadialSol_at_radius`,
    `deriv_mul_deriv_besselRadialSol`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2608_22640

/-! ### Dimensional Monod growth kinetics -/

/-- Dimensional Monod local cell-mass growth rate `lambdaB * (c / (c + K))` for batch-culture
growth rate `lambdaB`, Monod half-saturation constant `K`, and nutrient concentration `c`. -/
def dimMonodRate (lambdaB K c : ℝ) : ℝ := lambdaB * (c / (c + K))

/-- Unfolds `dimMonodRate` to `lambdaB * (c / (c + K))`. -/
theorem dimMonodRate_def (lambdaB K c : ℝ) :
    dimMonodRate lambdaB K c = lambdaB * (c / (c + K)) := by rfl

/-- At zero nutrient concentration, the dimensional Monod growth rate vanishes. -/
@[simp, grind =]
theorem dimMonodRate_zero (lambdaB K : ℝ) : dimMonodRate lambdaB K 0 = 0 := by
  simp [dimMonodRate_def]

/-- For positive `lambdaB`, `K`, and `c`, the dimensional Monod growth rate is strictly positive. -/
theorem dimMonodRate_pos {lambdaB K c : ℝ} (hlambdaB : 0 < lambdaB) (hK : 0 < K) (hc : 0 < c) :
    0 < dimMonodRate lambdaB K c := by rw [dimMonodRate_def]; positivity

/-- For nonnegative `lambdaB`, positive `K`, and nonnegative `c`, `dimMonodRate lambdaB K c` is
nonnegative. -/
theorem dimMonodRate_nonneg {lambdaB K c : ℝ} (hlambdaB : 0 ≤ lambdaB) (hK : 0 < K) (hc : 0 ≤ c) :
    0 ≤ dimMonodRate lambdaB K c := by rw [dimMonodRate_def]; positivity

/-- For positive `lambdaB` and `K` and nonnegative `c`, `dimMonodRate lambdaB K c` is strictly
bounded above by the batch-culture rate `lambdaB`. -/
theorem dimMonodRate_lt_lambdaB {lambdaB K c : ℝ} (hlambdaB : 0 < lambdaB) (hK : 0 < K)
    (hc : 0 ≤ c) : dimMonodRate lambdaB K c < lambdaB := by
  rw [dimMonodRate_def]
  nlinarith [(div_lt_one (by linarith : 0 < c + K)).mpr (by linarith)]

/-! ### Dimensionless Monod growth rate and clamped Lipschitz extension -/

/-- Dimensionless Monod growth rate `u / (1 + u)`. -/
def monodRate (u : ℝ) : ℝ := u / (1 + u)

/-- Unfolds `monodRate` to `u / (1 + u)`. -/
theorem monodRate_def (u : ℝ) : monodRate u = u / (1 + u) := by rfl

/-- Nondimensionalization identity relating `dimMonodRate` at `c = K * cHat` to `monodRate cHat`
whenever `K ≠ 0`. -/
theorem dimMonodRate_mul_eq (lambdaB : ℝ) {K : ℝ} (hK : K ≠ 0) (cHat : ℝ) :
    dimMonodRate lambdaB K (K * cHat) = lambdaB * monodRate cHat := by
  rw [dimMonodRate_def, monodRate_def, show K * cHat + K = K * (1 + cHat) by ring,
    mul_div_mul_left cHat (1 + cHat) hK]

/-- At `u = 0`, `monodRate 0 = 0`. -/
@[simp, grind =]
theorem monodRate_zero : monodRate 0 = 0 := by simp [monodRate_def]

/-- At the half-saturation point `u = 1`, `monodRate 1 = 1 / 2`. -/
@[simp, grind =]
theorem monodRate_one : monodRate 1 = 1 / 2 := by rw [monodRate_def]; norm_num

/-- For `0 < u`, `monodRate u` is strictly positive. -/
theorem monodRate_pos {u : ℝ} (hu : 0 < u) : 0 < monodRate u := by rw [monodRate_def]; positivity

/-- For `0 ≤ u`, `monodRate u` is nonnegative. -/
theorem monodRate_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ monodRate u := by
  rw [monodRate_def]; positivity

/-- For `-1 < u`, `monodRate u < 1`. -/
theorem monodRate_lt_one {u : ℝ} (hu : -1 < u) : monodRate u < 1 := by
  rw [monodRate_def]; exact (div_lt_one (by linarith)).mpr (by linarith)

/-- For `0 ≤ u`, `|monodRate u| ≤ 1`. -/
theorem abs_monodRate_le_one {u : ℝ} (hu : 0 ≤ u) : |monodRate u| ≤ 1 := by
  rw [abs_of_nonneg (monodRate_nonneg hu)]; exact (monodRate_lt_one (by linarith)).le

/-- `monodRate` is `C^∞`-smooth on `(-1, ∞)`. -/
theorem contDiffOn_monodRate : ContDiffOn ℝ ∞ monodRate (Ioi (-1)) := by
  rw [funext monodRate_def]
  exact contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) fun u hu ↦ by
    linarith [mem_Ioi.mp hu]

/-- For `-1 < u`, `monodRate` has derivative `1 / (1 + u) ^ 2` at `u`. -/
theorem hasDerivAt_monodRate {u : ℝ} (hu : -1 < u) :
    HasDerivAt monodRate (1 / (1 + u) ^ 2) u := by
  have hd := (hasDerivAt_id' u).div ((hasDerivAt_id' u).const_add 1) (by linarith)
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall monodRate_def)).congr_deriv (by ring)

/-- For `-1 < u`, `deriv monodRate u = 1 / (1 + u) ^ 2`. -/
theorem deriv_monodRate {u : ℝ} (hu : -1 < u) : deriv monodRate u = 1 / (1 + u) ^ 2 :=
  (hasDerivAt_monodRate hu).deriv

/-- For `-1 < u`, `deriv monodRate` has derivative `-2 / (1 + u) ^ 3` at `u`. -/
theorem hasDerivAt_deriv_monodRate {u : ℝ} (hu : -1 < u) :
    HasDerivAt (deriv monodRate) (-2 / (1 + u) ^ 3) u := by
  have h1 : 1 + u ≠ 0 := by linarith
  have hev : deriv monodRate =ᶠ[𝓝 u] fun s ↦ 1 / (1 + s) ^ 2 :=
    eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hu) fun s hs ↦ deriv_monodRate hs
  have hd := (hasDerivAt_const u (1 : ℝ)).div (((hasDerivAt_id' u).const_add 1).pow 2)
    (pow_ne_zero 2 h1)
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [Pi.pow_apply]; field_simp [h1]; ring

/-- Exact algebraic difference identity for `monodRate` away from `-1`. -/
theorem monodRate_sub_monodRate {u v : ℝ} (hu : 1 + u ≠ 0) (hv : 1 + v ≠ 0) :
    monodRate u - monodRate v = (u - v) / ((1 + u) * (1 + v)) := by
  rw [monodRate_def, monodRate_def]; field_simp [hu, hv]; ring

/-- `monodRate` is strictly increasing on `(-1, ∞)`. -/
theorem strictMonoOn_monodRate : StrictMonoOn monodRate (Ioi (-1)) := by
  intro u hu v hv huv
  have hu1 : 0 < 1 + u := by linarith [mem_Ioi.mp hu]
  have hv1 : 0 < 1 + v := by linarith [mem_Ioi.mp hv]
  have hsub : 0 < monodRate v - monodRate u := by
    rw [monodRate_sub_monodRate hv1.ne' hu1.ne']
    exact div_pos (sub_pos.mpr huv) (mul_pos hv1 hu1)
  linarith

/-- `monodRate` is monotone nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_monodRate : MonotoneOn monodRate (Ici 0) :=
  (strictMonoOn_monodRate.mono fun _ hu ↦ mem_Ioi.mpr (by linarith [mem_Ici.mp hu])).monotoneOn

/-- `monodRate` is `1`-Lipschitz on `[0, ∞)`. -/
theorem abs_monodRate_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |monodRate u - monodRate v| ≤ |u - v| := by
  have hden : 1 ≤ (1 + u) * (1 + v) := by nlinarith
  rw [monodRate_sub_monodRate (by linarith) (by linarith), abs_div,
    abs_of_pos (by positivity : 0 < (1 + u) * (1 + v))]
  exact div_le_self (abs_nonneg _) hden

/-- The derivative `u ↦ 1 / (1 + u) ^ 2` of `monodRate` is `2`-Lipschitz on `[0, ∞)`. -/
theorem abs_deriv_monodRate_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |1 / (1 + u) ^ 2 - 1 / (1 + v) ^ 2| ≤ 2 * |u - v| := by
  have hu1 : 0 < 1 + u := by linarith
  have hv1 : 0 < 1 + v := by linarith
  have hfrac :
      1 / (1 + u) ^ 2 - 1 / (1 + v) ^ 2 =
        (v - u) * (2 + u + v) / ((1 + u) ^ 2 * (1 + v) ^ 2) := by
    field_simp [hu1.ne', hv1.ne']
    ring
  have hp1 : 1 ≤ (1 + u) * (1 + v) := by nlinarith
  have hp2 : 1 + u + v ≤ (1 + u) * (1 + v) := by nlinarith
  have hprod : (1 + u) ^ 2 * (1 + v) ^ 2 = ((1 + u) * (1 + v)) * ((1 + u) * (1 + v)) := by ring
  have hnum_le : 2 + u + v ≤ 2 * ((1 + u) ^ 2 * (1 + v) ^ 2) := by
    rw [hprod]
    nlinarith
  rw [hfrac, abs_div, abs_mul, abs_sub_comm v u,
    abs_of_pos (by positivity : 0 < 2 + u + v),
    abs_of_pos (by positivity : 0 < (1 + u) ^ 2 * (1 + v) ^ 2), mul_div_assoc]
  have hq : (2 + u + v) / ((1 + u) ^ 2 * (1 + v) ^ 2) ≤ 2 :=
    (div_le_iff₀ (by positivity)).mpr hnum_le
  linarith [mul_le_mul_of_nonneg_left hq (abs_nonneg (u - v))]

private lemma abs_max_zero_sub_le (u v : ℝ) : |max u 0 - max v 0| ≤ |u - v| := by
  rcases le_total u 0 with hu | hu <;> rcases le_total v 0 with hv | hv <;>
    simp only [max_eq_left, max_eq_right, hu, hv, sub_zero, zero_sub, abs_neg] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]

/-- Globally Lipschitz clamped extension `monodRate (max u 0)` of `monodRate` to `ℝ`. -/
def monodRateClamp (u : ℝ) : ℝ := monodRate (max u 0)

/-- Unfolds `monodRateClamp` to `monodRate (max u 0)`. -/
theorem monodRateClamp_def (u : ℝ) : monodRateClamp u = monodRate (max u 0) := by rfl

/-- On `[0, ∞)`, `monodRateClamp` agrees with `monodRate`. -/
@[simp, grind =]
theorem monodRateClamp_of_nonneg {u : ℝ} (hu : 0 ≤ u) : monodRateClamp u = monodRate u := by
  rw [monodRateClamp_def, max_eq_left hu]

/-- On `(-∞, 0]`, `monodRateClamp` vanishes. -/
@[simp, grind =]
theorem monodRateClamp_of_nonpos {u : ℝ} (hu : u ≤ 0) : monodRateClamp u = 0 := by
  rw [monodRateClamp_def, max_eq_right hu, monodRate_zero]

/-- `monodRateClamp` is globally continuous on `ℝ`. -/
theorem continuous_monodRateClamp : Continuous monodRateClamp := by
  rw [show monodRateClamp = fun u ↦ max u 0 / (1 + max u 0) from
    funext fun u ↦ by rw [monodRateClamp_def, monodRate_def]]
  exact (continuous_id.max continuous_const).div
    (continuous_const.add (continuous_id.max continuous_const)) fun u ↦ by
      linarith [le_max_right u 0]

/-- `monodRateClamp u` is nonnegative for every `u : ℝ`. -/
theorem monodRateClamp_nonneg (u : ℝ) : 0 ≤ monodRateClamp u :=
  monodRate_nonneg (le_max_right u 0)

/-- `monodRateClamp u < 1` for every `u : ℝ`. -/
theorem monodRateClamp_lt_one (u : ℝ) : monodRateClamp u < 1 :=
  monodRate_lt_one (by linarith [le_max_right u 0])

/-- `monodRateClamp` is globally `1`-Lipschitz on all of `ℝ`. -/
theorem abs_monodRateClamp_sub_le (u v : ℝ) :
    |monodRateClamp u - monodRateClamp v| ≤ |u - v| :=
  (abs_monodRate_sub_le (le_max_right u 0) (le_max_right v 0)).trans (abs_max_zero_sub_le u v)

/-! ### Monod convex potential -/

/-- Monod energy potential `u - Real.log (1 + u)` associated with `monodRate`. -/
def monodPotential (u : ℝ) : ℝ := u - Real.log (1 + u)

/-- Unfolds `monodPotential` to `u - Real.log (1 + u)`. -/
theorem monodPotential_def (u : ℝ) : monodPotential u = u - Real.log (1 + u) := by rfl

/-- At `u = 0`, `monodPotential 0 = 0`. -/
@[simp, grind =]
theorem monodPotential_zero : monodPotential 0 = 0 := by simp [monodPotential_def]

/-- At `u = 1`, `monodPotential 1 = 1 - Real.log 2`. -/
theorem monodPotential_one : monodPotential 1 = 1 - Real.log 2 := by
  rw [monodPotential_def]; norm_num

/-- Logarithmic form `2 * monodPotential 1 = 2 * Real.log (Real.exp 1 / 2)`. -/
theorem two_mul_monodPotential_one :
    2 * monodPotential 1 = 2 * Real.log (Real.exp 1 / 2) := by
  rw [monodPotential_one, Real.log_div (Real.exp_ne_zero 1) two_ne_zero, Real.log_exp]

/-- `monodPotential` is `C^∞`-smooth on `(-1, ∞)`. -/
theorem contDiffOn_monodPotential : ContDiffOn ℝ ∞ monodPotential (Ioi (-1)) := by
  rw [funext monodPotential_def]
  refine contDiffOn_id.sub (Real.contDiffOn_log.comp (contDiffOn_const.add contDiffOn_id) ?_)
  intro u hu; simp only [mem_compl_iff, mem_singleton_iff]; linarith [mem_Ioi.mp hu]

private lemma continuousOn_monodPotential_Ici : ContinuousOn monodPotential (Ici 0) :=
  contDiffOn_monodPotential.continuousOn.mono fun _ hu ↦ mem_Ioi.mpr (by linarith [mem_Ici.mp hu])

/-- For `-1 < u`, `monodPotential` has derivative `monodRate u` at `u`. -/
theorem hasDerivAt_monodPotential {u : ℝ} (hu : -1 < u) :
    HasDerivAt monodPotential (monodRate u) u := by
  have h1 : 1 + u ≠ 0 := by linarith
  have hd := (hasDerivAt_id' u).sub (((hasDerivAt_id' u).const_add 1).log h1)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall monodPotential_def)).congr_deriv ?_
  rw [monodRate_def]; field_simp [h1]; ring

/-- For `-1 < u`, `deriv monodPotential u = monodRate u`. -/
theorem deriv_monodPotential {u : ℝ} (hu : -1 < u) :
    deriv monodPotential u = monodRate u := (hasDerivAt_monodPotential hu).deriv

/-- For `-1 < u`, the second derivative of `monodPotential` at `u` is `1 / (1 + u) ^ 2`. -/
theorem deriv2_monodPotential {u : ℝ} (hu : -1 < u) :
    deriv (deriv monodPotential) u = 1 / (1 + u) ^ 2 := by
  have hev : deriv monodPotential =ᶠ[𝓝 u] monodRate :=
    eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hu) fun s hs ↦ deriv_monodPotential hs
  exact ((hasDerivAt_monodRate hu).congr_of_eventuallyEq hev).deriv

private lemma strictAntiOn_monodPotential_Ioc : StrictAntiOn monodPotential (Ioc (-1) 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc (-1) 0)
    (contDiffOn_monodPotential.continuousOn.mono Ioc_subset_Ioi_self) fun u hu ↦ ?_
  rw [interior_Ioc] at hu; rw [deriv_monodPotential hu.1, monodRate_def]
  exact div_neg_of_neg_of_pos hu.2 (by linarith [hu.1])

/-- `monodPotential` is strictly decreasing on `(-1, 0)`. -/
theorem strictAntiOn_monodPotential_Ioo : StrictAntiOn monodPotential (Ioo (-1) 0) :=
  strictAntiOn_monodPotential_Ioc.mono Ioo_subset_Ioc_self

/-- `monodPotential` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_monodPotential_Ici : StrictMonoOn monodPotential (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) continuousOn_monodPotential_Ici fun u hu ↦ ?_
  rw [interior_Ici] at hu
  rw [deriv_monodPotential (by linarith [mem_Ioi.mp hu])]
  exact monodRate_pos hu

/-- For `-1 < u`, `monodPotential u` is nonnegative. -/
theorem monodPotential_nonneg {u : ℝ} (hu : -1 < u) : 0 ≤ monodPotential u := by
  rcases le_or_gt 0 u with hu0 | hu0
  · simpa using strictMonoOn_monodPotential_Ici.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu0)
      hu0
  · have hlt : 0 < monodPotential u := by
      simpa using strictAntiOn_monodPotential_Ioc ⟨hu, hu0.le⟩ ⟨by norm_num, le_rfl⟩ hu0
    exact hlt.le

/-- For `-1 < u`, `monodPotential u` is strictly positive if and only if `u ≠ 0`. -/
theorem monodPotential_pos_iff {u : ℝ} (hu : -1 < u) : 0 < monodPotential u ↔ u ≠ 0 := by
  constructor
  · rintro hpos rfl
    simp at hpos
  · intro hne
    rcases hne.lt_or_gt with hu0 | hu0
    · simpa using strictAntiOn_monodPotential_Ioc ⟨hu, hu0.le⟩ ⟨by norm_num, le_rfl⟩ hu0
    · simpa using strictMonoOn_monodPotential_Ici (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu0.le) hu0

/-- Truncating `u > -1` at `0` does not increase `monodPotential`. -/
theorem monodPotential_max_zero_le {u : ℝ} (hu : -1 < u) :
    monodPotential (max u 0) ≤ monodPotential u := by
  rcases le_total 0 u with hu0 | hu0
  · rw [max_eq_left hu0]
  · rw [max_eq_right hu0, monodPotential_zero]
    exact monodPotential_nonneg hu

/-- Exact Bregman-divergence identity for `monodPotential` on `(-1, ∞)`. -/
theorem monodPotential_sub_monodPotential_sub_monodRate_mul {u v : ℝ} (hu : -1 < u)
    (hv : -1 < v) :
    monodPotential v - monodPotential u - monodRate u * (v - u) =
      monodPotential ((v - u) / (1 + u)) := by
  have hu1 : 0 < 1 + u := by linarith
  have hv1 : 0 < 1 + v := by linarith
  have hw : 1 + (v - u) / (1 + u) = (1 + v) / (1 + u) := by
    field_simp [hu1.ne']
    ring
  rw [monodPotential_def v, monodPotential_def u, monodPotential_def ((v - u) / (1 + u)), hw,
    Real.log_div hv1.ne' hu1.ne', monodRate_def]
  field_simp [hu1.ne']
  ring

/-- Supporting-tangent convexity inequality for `monodPotential` on `(-1, ∞)`. -/
theorem monodRate_mul_sub_le_monodPotential_sub {u v : ℝ} (hu : -1 < u) (hv : -1 < v) :
    monodRate u * (v - u) ≤ monodPotential v - monodPotential u := by
  have hu1 : 0 < 1 + u := by linarith
  have hw : -1 < (v - u) / (1 + u) := by
    rw [lt_div_iff₀ hu1]
    linarith
  linarith [monodPotential_sub_monodPotential_sub_monodRate_mul hu hv, monodPotential_nonneg hw]

/-- `monodPotential` is strictly convex on `(-1, ∞)`. -/
theorem strictConvexOn_monodPotential : StrictConvexOn ℝ (Ioi (-1)) monodPotential := by
  refine ⟨convex_Ioi (-1), fun u hu v hv huv a b ha hb hab ↦ ?_⟩
  set m := a * u + b * v
  have hm : -1 < m := mem_Ioi.mp ((convex_Ioi (-1)) hu hv ha.le hb.le hab)
  have hmu : (u - m) / (1 + m) ≠ 0 := by
    have hum : u - m = b * (u - v) := by linear_combination -u * hab
    exact div_ne_zero (by rw [hum]; exact mul_ne_zero hb.ne' (sub_ne_zero.mpr huv)) (by linarith)
  have hmv : (v - m) / (1 + m) ≠ 0 := by
    have hvm : v - m = a * (v - u) := by linear_combination -v * hab
    exact div_ne_zero (by rw [hvm]; exact mul_ne_zero ha.ne' (sub_ne_zero.mpr huv.symm))
      (by linarith)
  have h1 : 0 < monodPotential u - monodPotential m - monodRate m * (u - m) := by
    rw [monodPotential_sub_monodPotential_sub_monodRate_mul hm hu]
    exact (monodPotential_pos_iff (by rw [lt_div_iff₀ (by linarith)]; linarith [mem_Ioi.mp hu])).mpr
      hmu
  have h2 : 0 < monodPotential v - monodPotential m - monodRate m * (v - m) := by
    rw [monodPotential_sub_monodPotential_sub_monodRate_mul hm hv]
    exact (monodPotential_pos_iff (by rw [lt_div_iff₀ (by linarith)]; linarith [mem_Ioi.mp hv])).mpr
      hmv
  have hcomb : a * (u - m) + b * (v - m) = 0 := by
    change a * (u - (a * u + b * v)) + b * (v - (a * u + b * v)) = 0
    linear_combination -(a * u + b * v) * hab
  have hpos : 0 < a * (monodPotential u - monodPotential m - monodRate m * (u - m)) +
      b * (monodPotential v - monodPotential m - monodRate m * (v - m)) :=
    add_pos (mul_pos ha h1) (mul_pos hb h2)
  have hid : a * monodPotential u + b * monodPotential v - monodPotential m =
      (a * (monodPotential u - monodPotential m - monodRate m * (u - m)) +
        b * (monodPotential v - monodPotential m - monodRate m * (v - m))) +
      monodPotential m * (a + b - 1) + monodRate m * (a * (u - m) + b * (v - m)) := by ring
  rw [hab, sub_self, mul_zero, hcomb, mul_zero, add_zero, add_zero] at hid
  change monodPotential m < a * monodPotential u + b * monodPotential v; linarith

/-- `monodPotential` is strictly convex on `[0, ∞)`. -/
theorem strictConvexOn_monodPotential_Ici : StrictConvexOn ℝ (Ici 0) monodPotential :=
  strictConvexOn_monodPotential.subset (fun _ hu ↦ mem_Ioi.mpr (by linarith [mem_Ici.mp hu]))
    (convex_Ici 0)

/-- `monodPotential` is `1`-Lipschitz on `[0, ∞)`. -/
theorem abs_monodPotential_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |monodPotential u - monodPotential v| ≤ |u - v| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hasDerivAt_monodPotential (by linarith [mem_Ici.mp hs])).hasDerivWithinAt)
    (fun s hs ↦ by simpa using abs_monodRate_le_one hs) (convex_Ici 0) hv hu
  simp only [Real.norm_eq_abs, one_mul] at h; exact h

/-- As `u → (-1)⁺`, `monodPotential u → +∞`. -/
theorem tendsto_monodPotential_nhdsWithin_neg_one :
    Tendsto monodPotential (𝓝[>] (-1)) atTop := by
  have hshift : Tendsto (fun u : ℝ ↦ 1 + u) (𝓝[>] (-1)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun u : ℝ ↦ (1 : ℝ) + u) (𝓝 (-1)) (𝓝 ((1 : ℝ) + (-1))) :=
        tendsto_const_nhds.add tendsto_id
      simpa using h0.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun u hu ↦ by
        simp only [mem_compl_iff, mem_singleton_iff]; linarith [mem_Ioi.mp hu]
  have hlog : Tendsto (fun u : ℝ ↦ -Real.log (1 + u)) (𝓝[>] (-1)) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsNE_zero.comp hshift)
  have hid : Tendsto (fun u : ℝ ↦ u) (𝓝[>] (-1)) (𝓝 (-1)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  exact (hid.add_atTop hlog).congr fun u ↦ by rw [monodPotential_def, sub_eq_add_neg]

/-- Asymptotic linear growth rate `monodPotential u / u → 1` as `u → +∞`. -/
theorem tendsto_monodPotential_div_atTop :
    Tendsto (fun u ↦ monodPotential u / u) atTop (𝓝 1) := by
  have hlog1 : Tendsto (fun u : ℝ ↦ Real.log (1 + u) / (1 + u)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa [pow_one, one_mul, add_zero] using
        Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hpow.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  have hrat : Tendsto (fun u : ℝ ↦ 1 / u + 1) atTop (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  have hprod : Tendsto (fun u ↦ 1 - (Real.log (1 + u) / (1 + u)) * (1 / u + 1)) atTop (𝓝 1) :=
    by simpa using tendsto_const_nhds.sub (hlog1.mul hrat)
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [monodPotential_def]; field_simp [hu.ne', (by linarith : 1 + u ≠ 0)]

/-- As `u → +∞`, `monodPotential u → +∞`. -/
theorem tendsto_monodPotential_atTop : Tendsto monodPotential atTop atTop := by
  refine (Tendsto.pos_mul_atTop zero_lt_one tendsto_monodPotential_div_atTop tendsto_id).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  exact div_mul_cancel₀ (monodPotential u) hu.ne'

/-! ### Quantitative polynomial and square-root Lipschitz bounds -/

/-- For `0 ≤ u`, `monodPotential u ≤ u`. -/
theorem monodPotential_le_self {u : ℝ} (hu : 0 ≤ u) : monodPotential u ≤ u := by
  rw [monodPotential_def]; linarith [Real.log_nonneg (by linarith : 1 ≤ 1 + u)]

/-- For `0 < u`, `monodPotential u < u ^ 2 / 2`. -/
theorem monodPotential_lt_sq_div_two {u : ℝ} (hu : 0 < u) : monodPotential u < u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun s ↦ s ^ 2 / 2 - monodPotential s
  have hg_mono : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (((continuousOn_id.pow 2).div_const 2).sub continuousOn_monodPotential_Ici) fun s hs ↦ ?_
    rw [interior_Ici] at hs
    have hs_pos : 0 < s := mem_Ioi.mp hs
    have hs1 : 0 < 1 + s := by linarith
    have hd : HasDerivAt g (s - monodRate s) s :=
      ((((hasDerivAt_id' s).pow 2).div_const 2).congr_deriv (by ring)).sub
        (hasDerivAt_monodPotential (by linarith))
    rw [hd.deriv, monodRate_def, show s - s / (1 + s) = s ^ 2 / (1 + s) by
      field_simp [hs1.ne']; ring]
    positivity
  have h0 : g 0 < g u := hg_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu.le) hu
  change 0 ^ 2 / 2 - monodPotential 0 < u ^ 2 / 2 - monodPotential u at h0
  linarith [monodPotential_zero]

/-- For `0 ≤ u`, `monodPotential u ≤ u ^ 2 / 2`. -/
theorem monodPotential_le_sq_div_two {u : ℝ} (hu : 0 ≤ u) : monodPotential u ≤ u ^ 2 / 2 := by
  rcases hu.eq_or_lt with rfl | hu; · simp
  exact (monodPotential_lt_sq_div_two hu).le

/-- Globally `C¹`, convex, `1`-Lipschitz clamped extension `monodPotential (max u 0)` of
`monodPotential` to all of `ℝ`. -/
def monodPotentialClamp (u : ℝ) : ℝ := monodPotential (max u 0)

/-- Unfolds `monodPotentialClamp` to `monodPotential (max u 0)`. -/
theorem monodPotentialClamp_def (u : ℝ) : monodPotentialClamp u = monodPotential (max u 0) := by
  rfl

/-- On `[0, ∞)`, `monodPotentialClamp` agrees with `monodPotential`. -/
@[simp, grind =]
theorem monodPotentialClamp_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    monodPotentialClamp u = monodPotential u := by
  rw [monodPotentialClamp_def, max_eq_left hu]

/-- On `(-∞, 0]`, `monodPotentialClamp` vanishes. -/
@[simp, grind =]
theorem monodPotentialClamp_of_nonpos {u : ℝ} (hu : u ≤ 0) : monodPotentialClamp u = 0 := by
  rw [monodPotentialClamp_def, max_eq_right hu, monodPotential_zero]

/-- `monodPotentialClamp u` is nonnegative for every `u : ℝ`. -/
theorem monodPotentialClamp_nonneg (u : ℝ) : 0 ≤ monodPotentialClamp u :=
  monodPotential_nonneg (by linarith [le_max_right u 0])

/-- `monodPotentialClamp` is globally differentiable on `ℝ` with derivative `monodRateClamp`. -/
theorem hasDerivAt_monodPotentialClamp (u : ℝ) :
    HasDerivAt monodPotentialClamp (monodRateClamp u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : monodPotentialClamp =ᶠ[𝓝 u] fun _ ↦ 0 :=
      eventuallyEq_of_mem (isOpen_Iio.mem_nhds hu) fun s hs ↦ monodPotentialClamp_of_nonpos hs.le
    rw [monodRateClamp_of_nonpos hu.le]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero, monodRateClamp_of_nonpos le_rfl]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (half_pos hε))] with t ht
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    rw [Real.dist_eq, sub_zero, zero_add, monodPotentialClamp_of_nonpos le_rfl, sub_zero,
      smul_eq_mul]
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [monodPotentialClamp_of_nonpos ht0, mul_zero, abs_zero]
      exact hε
    · rw [abs_of_pos ht0] at ht
      rw [monodPotentialClamp_of_nonneg ht0.le]
      have hle := monodPotential_le_sq_div_two ht0.le
      have hnn := monodPotential_nonneg (by linarith : -1 < t)
      rw [abs_mul, abs_inv, abs_of_pos ht0, abs_of_nonneg hnn]
      calc t⁻¹ * monodPotential t ≤ t⁻¹ * (t ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ht0.le)
        _ = t / 2 := by field_simp [ht0.ne']
        _ < ε := by linarith
  · have hev : monodPotentialClamp =ᶠ[𝓝 u] monodPotential :=
      eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hu) fun s hs ↦
        monodPotentialClamp_of_nonneg (mem_Ioi.mp hs).le
    rw [monodRateClamp_of_nonneg hu.le]
    exact (hasDerivAt_monodPotential (by linarith)).congr_of_eventuallyEq hev

/-- `monodPotentialClamp` is globally `1`-Lipschitz on all of `ℝ`. -/
theorem abs_monodPotentialClamp_sub_le (u v : ℝ) :
    |monodPotentialClamp u - monodPotentialClamp v| ≤ |u - v| :=
  (abs_monodPotential_sub_le (le_max_right u 0) (le_max_right v 0)).trans (abs_max_zero_sub_le u v)

/-- Supporting-tangent convexity inequality for `monodPotentialClamp` on all of `ℝ`. -/
theorem monodRateClamp_mul_sub_le_monodPotentialClamp_sub (u v : ℝ) :
    monodRateClamp u * (v - u) ≤ monodPotentialClamp v - monodPotentialClamp u := by
  rcases le_or_gt u 0 with hu | hu
  · rw [monodRateClamp_of_nonpos hu, zero_mul, monodPotentialClamp_of_nonpos hu, sub_zero]
    exact monodPotentialClamp_nonneg v
  · rw [monodRateClamp_of_nonneg hu.le, monodPotentialClamp_of_nonneg hu.le,
      monodPotentialClamp_def]
    have h1 : monodRate u * (v - u) ≤ monodRate u * (max v 0 - u) :=
      mul_le_mul_of_nonneg_left (by linarith [le_max_left v 0]) (monodRate_nonneg hu.le)
    exact h1.trans (monodRate_mul_sub_le_monodPotential_sub (by linarith)
      (by linarith [le_max_right v 0]))

/-- `monodPotentialClamp` is convex on all of `ℝ`. -/
theorem convexOn_monodPotentialClamp : ConvexOn ℝ univ monodPotentialClamp := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set m := a * u + b * v
  have h1 := monodRateClamp_mul_sub_le_monodPotentialClamp_sub m u
  have h2 := monodRateClamp_mul_sub_le_monodPotentialClamp_sub m v
  have hm1 := mul_le_mul_of_nonneg_left h1 ha
  have hm2 := mul_le_mul_of_nonneg_left h2 hb
  have hcomb : a * (monodRateClamp m * (u - m)) + b * (monodRateClamp m * (v - m)) = 0 := by
    change a * (monodRateClamp m * (u - (a * u + b * v))) +
      b * (monodRateClamp m * (v - (a * u + b * v))) = 0
    linear_combination -monodRateClamp m * (a * u + b * v) * hab
  have hsum : monodPotentialClamp m * (a + b) = monodPotentialClamp m := by rw [hab, mul_one]
  change monodPotentialClamp m ≤ a * monodPotentialClamp u + b * monodPotentialClamp v
  linarith

private lemma strictMonoOn_monodPotential_sub_sq_div_six :
    StrictMonoOn (fun s ↦ monodPotential s - s ^ 2 / 6) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    ((contDiffOn_monodPotential.continuousOn.mono fun s hs ↦
      mem_Ioi.mpr (by linarith [hs.1])).sub ((continuousOn_id.pow 2).div_const 6)) fun s hs ↦ ?_
  rw [interior_Icc] at hs
  have hs1 : 0 < 1 + s := by linarith [hs.1]
  have hd : HasDerivAt (fun t ↦ monodPotential t - t ^ 2 / 6) (monodRate s - s / 3) s :=
    (hasDerivAt_monodPotential (by linarith [hs.1])).sub
      ((((hasDerivAt_id' s).pow 2).div_const 6).congr_deriv (by ring))
  rw [hd.deriv, monodRate_def,
    show s / (1 + s) - s / 3 = s * (2 - s) / (3 * (1 + s)) by field_simp [hs1.ne']; ring]
  exact div_pos (mul_pos hs.1 (by linarith [hs.2])) (by positivity)

/-- For `0 < u < 1`, `u ^ 2 / 6 < monodPotential u`. -/
theorem sq_div_six_lt_monodPotential {u : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) :
    u ^ 2 / 6 < monodPotential u := by
  have h := strictMonoOn_monodPotential_sub_sq_div_six ⟨le_rfl, zero_le_one⟩ ⟨hu₀.le, hu₁.le⟩ hu₀
  change monodPotential 0 - 0 ^ 2 / 6 < monodPotential u - u ^ 2 / 6 at h
  linarith [monodPotential_zero]

/-- For `0 ≤ u ≤ 1`, `u ^ 2 / 6 ≤ monodPotential u`. -/
theorem sq_div_six_le_monodPotential {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    u ^ 2 / 6 ≤ monodPotential u := by
  have h := strictMonoOn_monodPotential_sub_sq_div_six.monotoneOn
    ⟨le_rfl, zero_le_one⟩ ⟨hu₀, hu₁⟩ hu₀
  change monodPotential 0 - 0 ^ 2 / 6 ≤ monodPotential u - u ^ 2 / 6 at h
  linarith [monodPotential_zero]

private lemma mul_monodRate_lt_two_mul_monodPotential {x : ℝ} (hx : 0 < x) :
    x * monodRate x < 2 * monodPotential x := by
  let β : ℝ → ℝ := fun s ↦ 2 * monodPotential s - s * monodRate s
  have hβ_cont : ContinuousOn β (Ici 0) :=
    (continuousOn_monodPotential_Ici.const_mul 2).sub (continuousOn_id.mul
      (contDiffOn_monodRate.continuousOn.mono fun s hs ↦ mem_Ioi.mpr (by linarith [mem_Ici.mp hs])))
  have hβ_mono : StrictMonoOn β (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hβ_cont fun s hs ↦ ?_
    rw [interior_Ici] at hs
    have hs_pos : 0 < s := mem_Ioi.mp hs
    have hs1 : 0 < 1 + s := by linarith
    have hd : HasDerivAt β ((monodRate s) ^ 2) s := by
      have h1 := (hasDerivAt_monodPotential (u := s) (by linarith)).const_mul 2
      have h2 := (hasDerivAt_id' s).mul (hasDerivAt_monodRate (u := s) (by linarith))
      refine (h1.sub h2).congr_deriv ?_
      rw [monodRate_def]; field_simp [hs1.ne']; ring
    rw [hd.deriv]; exact sq_pos_of_pos (monodRate_pos hs_pos)
  have h0 : β 0 < β x := hβ_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx
  change 2 * monodPotential 0 - 0 * monodRate 0 < 2 * monodPotential x - x * monodRate x at h0
  linarith [monodPotential_zero]

/-- The quadratic ratio `s ↦ monodPotential s / s ^ 2` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_monodPotential_div_sq :
    StrictAntiOn (fun s ↦ monodPotential s / s ^ 2) (Ioi 0) := by
  have hcont : ContinuousOn (fun s ↦ monodPotential s / s ^ 2) (Ioi 0) :=
    (contDiffOn_monodPotential.continuousOn.mono fun s hs ↦
      mem_Ioi.mpr (by linarith [mem_Ioi.mp hs])).div (continuousOn_id.pow 2) fun s hs ↦
      pow_ne_zero 2 (mem_Ioi.mp hs).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont fun s hs ↦ ?_
  rw [interior_Ioi] at hs
  have hs_pos : 0 < s := mem_Ioi.mp hs
  have hd : HasDerivAt (fun t ↦ monodPotential t / t ^ 2)
      ((s * monodRate s - 2 * monodPotential s) / s ^ 3) s := by
    have hq := (hasDerivAt_monodPotential (u := s) (by linarith)).div ((hasDerivAt_id' s).pow 2)
      (pow_ne_zero 2 hs_pos.ne')
    refine hq.congr_deriv ?_; dsimp only [Pi.pow_apply]; field_simp [hs_pos.ne']; ring
  rw [hd.deriv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (mul_monodRate_lt_two_mul_monodPotential hs_pos))
    (by positivity)

/-- Lower quadratic comparison `monodPotential c₀ / c₀ ^ 2 * u ^ 2 < monodPotential u` for
`0 < u < c₀`. -/
theorem div_sq_mul_sq_lt_monodPotential {u c₀ : ℝ} (hu : 0 < u) (huc : u < c₀) :
    monodPotential c₀ / c₀ ^ 2 * u ^ 2 < monodPotential u :=
  (lt_div_iff₀ (sq_pos_of_pos hu)).mp (strictAntiOn_monodPotential_div_sq hu (hu.trans huc) huc)

/-- Two-sided quadratic bounds on `monodPotential u` for `0 < u < c₀`. -/
theorem monodPotential_bounds_of_lt {u c₀ : ℝ} (hu : 0 < u) (huc : u < c₀) :
    monodPotential c₀ / c₀ ^ 2 * u ^ 2 < monodPotential u ∧ monodPotential u < u ^ 2 / 2 :=
  ⟨div_sq_mul_sq_lt_monodPotential hu huc, monodPotential_lt_sq_div_two hu⟩

/-- For `0 ≤ x`, `monodPotential x ≤ x * monodRate x`. -/
theorem monodPotential_le_mul_monodRate {x : ℝ} (hx : 0 ≤ x) :
    monodPotential x ≤ x * monodRate x := by
  linarith [monodRate_mul_sub_le_monodPotential_sub (u := x) (v := 0) (by linarith) (by norm_num),
    monodPotential_zero]

/-- For `0 ≤ x`, `x * monodRate x ≤ 2 * monodPotential x`. -/
theorem mul_monodRate_le_two_mul_monodPotential {x : ℝ} (hx : 0 ≤ x) :
    x * monodRate x ≤ 2 * monodPotential x := by
  rcases hx.eq_or_lt with rfl | hx; · simp
  exact (mul_monodRate_lt_two_mul_monodPotential hx).le

private lemma two_mul_lt_two_add_mul_log {x : ℝ} (hx : 0 < x) :
    2 * x < (2 + x) * Real.log (1 + x) := by
  let ψ : ℝ → ℝ := fun s ↦ (2 + s) * Real.log (1 + s) - 2 * s
  have hψ_cont : ContinuousOn ψ (Ici 0) := by
    refine ((continuousOn_const.add continuousOn_id).mul ?_).sub
      (continuousOn_const.mul continuousOn_id)
    exact Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) fun s hs ↦ by
      simp only [mem_compl_iff, mem_singleton_iff]; linarith [mem_Ici.mp hs]
  have hψ_mono : StrictMonoOn ψ (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hψ_cont fun s hs ↦ ?_
    rw [interior_Ici] at hs
    have hs_pos : 0 < s := mem_Ioi.mp hs
    have hs1 : 0 < 1 + s := by linarith
    have hd : HasDerivAt ψ (s * monodRate s - monodPotential s) s := by
      have h1 := ((hasDerivAt_id' s).const_add 2).mul
        (((hasDerivAt_id' s).const_add 1).log hs1.ne')
      refine (h1.sub ((hasDerivAt_id' s).const_mul 2)).congr_deriv ?_
      rw [monodRate_def, monodPotential_def]; field_simp [hs1.ne']; ring
    rw [hd.deriv]
    have hpos : 0 < monodPotential 0 - monodPotential s - monodRate s * (0 - s) := by
      rw [monodPotential_sub_monodPotential_sub_monodRate_mul (by linarith) (by norm_num)]
      exact (monodPotential_pos_iff (by rw [lt_div_iff₀ hs1]; linarith)).mpr
        (div_ne_zero (by linarith) hs1.ne')
    linarith [monodPotential_zero]
  have h0 : ψ 0 < ψ x := hψ_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx
  change (2 + 0) * Real.log (1 + 0) - 2 * 0 < (2 + x) * Real.log (1 + x) - 2 * x at h0
  simpa using h0

/-- The ratio `x ↦ x * monodRate x / monodPotential x` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_mul_monodRate_div_monodPotential :
    StrictAntiOn (fun x ↦ x * monodRate x / monodPotential x) (Ioi 0) := by
  have hP_ne : ∀ x ∈ Ioi (0 : ℝ), monodPotential x ≠ 0 := fun x hx ↦
    ((monodPotential_pos_iff (by linarith [mem_Ioi.mp hx])).mpr (mem_Ioi.mp hx).ne').ne'
  have hcont : ContinuousOn (fun x ↦ x * monodRate x / monodPotential x) (Ioi 0) :=
    (continuousOn_id.mul (contDiffOn_monodRate.continuousOn.mono fun x hx ↦
      mem_Ioi.mpr (by linarith [mem_Ioi.mp hx]))).div
      (contDiffOn_monodPotential.continuousOn.mono fun x hx ↦
        mem_Ioi.mpr (by linarith [mem_Ioi.mp hx])) hP_ne
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  have hx_pos : 0 < x := mem_Ioi.mp hx
  have hx1 : 0 < 1 + x := by linarith
  have hPx : 0 < monodPotential x := (monodPotential_pos_iff (by linarith)).mpr hx_pos.ne'
  have hd : HasDerivAt (fun s ↦ s * monodRate s / monodPotential s)
      (x * (2 * x - (2 + x) * Real.log (1 + x)) / ((1 + x) ^ 2 * (monodPotential x) ^ 2)) x := by
    have hq := ((hasDerivAt_id' x).mul (hasDerivAt_monodRate (u := x) (by linarith))).div
      (hasDerivAt_monodPotential (u := x) (by linarith)) hPx.ne'
    refine hq.congr_deriv ?_; dsimp only [Pi.mul_apply]; rw [monodRate_def, monodPotential_def]
    field_simp [hx1.ne', show x - Real.log (1 + x) ≠ 0 from hPx.ne']; ring
  rw [hd.deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg hx_pos (sub_neg.mpr (two_mul_lt_two_add_mul_log hx_pos)))
    (by positivity)

/-- Lower quadratic comparison `x ^ 2 / (2 * (1 + c₀)) ≤ monodPotential x` for `0 ≤ x ≤ c₀`. -/
theorem sq_div_two_mul_one_add_le_monodPotential {x c₀ : ℝ} (hx : 0 ≤ x) (hxc : x ≤ c₀) :
    x ^ 2 / (2 * (1 + c₀)) ≤ monodPotential x := by
  have hx1 : 0 < 1 + x := by linarith
  have h1 : x ^ 2 / (2 * (1 + c₀)) ≤ x ^ 2 / (2 * (1 + x)) :=
    div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith)
  have h2 : x ^ 2 / (2 * (1 + x)) = x * monodRate x / 2 := by
    rw [monodRate_def]; field_simp [hx1.ne']
  linarith [mul_monodRate_le_two_mul_monodPotential hx]

/-- For `0 < u`, `s ↦ Real.sqrt (2 * monodPotential s)` has derivative
`monodRate u / Real.sqrt (2 * monodPotential u)` at `u`. -/
theorem hasDerivAt_sqrt_two_mul_monodPotential {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun s ↦ Real.sqrt (2 * monodPotential s))
      (monodRate u / Real.sqrt (2 * monodPotential u)) u := by
  have hPu : 0 < monodPotential u := (monodPotential_pos_iff (by linarith)).mpr hu.ne'
  refine (((hasDerivAt_monodPotential (u := u) (by linarith)).const_mul 2).sqrt
    (by positivity)).congr_deriv ?_
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * monodPotential u)).ne']

/-- The clamped energy-velocity map `u ↦ Real.sqrt (2 * monodPotential (max u 0))` is continuous
on all of `ℝ`. -/
theorem continuous_sqrt_two_mul_monodPotential_clamp :
    Continuous (fun u : ℝ ↦ Real.sqrt (2 * monodPotential (max u 0))) :=
  Real.continuous_sqrt.comp (continuous_const.mul
    (contDiffOn_monodPotential.continuousOn.comp_continuous (continuous_id.max continuous_const)
      fun u ↦ mem_Ioi.mpr (by linarith [le_max_right u 0])))

private lemma abs_sqrt_two_mul_monodPotential_sub_le_of_nonneg {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    |Real.sqrt (2 * monodPotential a) - Real.sqrt (2 * monodPotential b)| ≤ |a - b| := by
  wlog! hab : a ≤ b generalizing a b
  · simpa [abs_sub_comm] using this hb ha hab.le
  rcases hab.eq_or_lt with rfl | hab_lt; · simp
  let g : ℝ → ℝ := fun s ↦ Real.sqrt (2 * monodPotential s)
  have hg_cont : ContinuousOn g (Icc a b) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul
      (contDiffOn_monodPotential.continuousOn.mono fun s hs ↦ mem_Ioi.mpr (by linarith [hs.1])))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun s ↦ monodRate s / g s) hab_lt hg_cont
    fun s hs ↦ hasDerivAt_sqrt_two_mul_monodPotential (ha.trans_lt hs.1)
  have hc_pos : 0 < c := ha.trans_lt hc.1
  have hPc : 0 < monodPotential c := (monodPotential_pos_iff (by linarith)).mpr hc_pos.ne'
  have hgc_pos : 0 < g c := Real.sqrt_pos.mpr (by positivity)
  have hrate_sq : (monodRate c) ^ 2 ≤ (g c) ^ 2 := by
    have h1 : (monodRate c) ^ 2 ≤ c * monodRate c := by
      rw [monodRate_def, div_pow, ← mul_div_assoc, ← sq]
      exact div_le_div_of_nonneg_left (sq_nonneg c) (by positivity) (by nlinarith)
    linarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * monodPotential c),
      mul_monodRate_le_two_mul_monodPotential hc_pos.le]
  have hderiv_le : monodRate c / g c ≤ 1 := by
    rw [div_le_one hgc_pos]; nlinarith [monodRate_pos hc_pos]
  have hderiv_nonneg : 0 ≤ monodRate c / g c := div_nonneg (monodRate_nonneg hc_pos.le) hgc_pos.le
  have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
  have hg_diff_nonneg : 0 ≤ g b - g a := by
    simpa [hslope, div_mul_cancel₀ _ hba_pos.ne'] using mul_nonneg hderiv_nonneg hba_pos.le
  have hg_diff_le : g b - g a ≤ b - a := by
    simpa [hslope, div_mul_cancel₀ _ hba_pos.ne'] using
      mul_le_mul_of_nonneg_right hderiv_le hba_pos.le
  rw [abs_sub_comm (g a) (g b), abs_sub_comm a b, abs_of_nonneg hg_diff_nonneg, abs_of_pos hba_pos]
  exact hg_diff_le

/-- The clamped energy-velocity map `u ↦ Real.sqrt (2 * monodPotential (max u 0))` is globally
`1`-Lipschitz on all of `ℝ`. -/
theorem abs_sqrt_two_mul_monodPotential_clamp_sub_le (u v : ℝ) :
    |Real.sqrt (2 * monodPotential (max u 0)) - Real.sqrt (2 * monodPotential (max v 0))| ≤
      |u - v| :=
  (abs_sqrt_two_mul_monodPotential_sub_le_of_nonneg (le_max_right u 0) (le_max_right v 0)).trans
    (abs_max_zero_sub_le u v)

/-! ### Modified Bessel ratio `I₁ / I₀` and linear radial comparison solution -/

/-- Ratio `I₁(x) / I₀(x)` of modified Bessel functions of the first kind. -/
def besselIRatio (x : ℝ) : ℝ := Real.besselI 1 x / Real.besselI 0 x

/-- Unfolds `besselIRatio` to `Real.besselI 1 x / Real.besselI 0 x`. -/
theorem besselIRatio_def (x : ℝ) : besselIRatio x = Real.besselI 1 x / Real.besselI 0 x := by rfl

/-- At `x = 0`, `besselIRatio 0 = 0`. -/
@[simp, grind =]
theorem besselIRatio_zero : besselIRatio 0 = 0 := by simp [besselIRatio_def]

/-- `I₀(x) > 0` for every `x : ℝ`. -/
theorem besselI_zero_pos (x : ℝ) : 0 < Real.besselI 0 x := Real.besselI_zero_left_pos x

/-- For `0 < x`, `I₁(x) > 0`. -/
theorem besselI_one_pos {x : ℝ} (hx : 0 < x) : 0 < Real.besselI 1 x :=
  Real.besselI_pos (by norm_num) hx

/-- `I₀` has derivative `I₁(x)` at every `x : ℝ`. -/
theorem hasDerivAt_besselI_zero (x : ℝ) : HasDerivAt (Real.besselI 0) (Real.besselI 1 x) x := by
  have hd := Real.hasDerivAt_besselI_int 0 x
  rw [Int.cast_zero] at hd
  refine hd.congr_deriv ?_
  have hneg : Real.besselI ((0 : ℝ) - 1) x = Real.besselI 1 x := by
    simpa using Real.besselI_neg_int 1 x
  rw [hneg, zero_add]; ring

/-- `deriv (Real.besselI 0) x = Real.besselI 1 x` for every `x : ℝ`. -/
theorem deriv_besselI_zero (x : ℝ) : deriv (Real.besselI 0) x = Real.besselI 1 x :=
  (hasDerivAt_besselI_zero x).deriv

/-- For `0 < x`, `besselIRatio x > 0`. -/
theorem besselIRatio_pos {x : ℝ} (hx : 0 < x) : 0 < besselIRatio x := by
  rw [besselIRatio_def]; exact div_pos (besselI_one_pos hx) (besselI_zero_pos x)

/-- `besselIRatio` is `C^∞`-smooth on all of `ℝ`. -/
@[fun_prop]
theorem contDiff_besselIRatio : ContDiff ℝ ∞ besselIRatio := by
  rw [show besselIRatio = fun x ↦ Real.besselI (1 : ℤ) x / Real.besselI (0 : ℤ) x from
    funext fun x ↦ by simp [besselIRatio_def]]
  exact (Real.contDiff_besselI_int 1).div (Real.contDiff_besselI_int 0) fun x ↦
    by simpa using (besselI_zero_pos x).ne'

/-- `besselIRatio` is `C^∞`-smooth on `(0, ∞)`. -/
theorem contDiffOn_besselIRatio : ContDiffOn ℝ ∞ besselIRatio (Ioi 0) :=
  contDiff_besselIRatio.contDiffOn

/-- Integral representation of `Iₙ(x)` on `[0, π]` for `n : ℕ`. -/
private theorem besselI_nat_eq_integral_zero_pi (n : ℕ) (x : ℝ) :
    Real.besselI n x =
      (1 / Real.pi) *
        ∫ θ in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos θ) * Real.cos (n * θ) := by
  let f : ℝ → ℝ := fun θ ↦ Real.exp (x * Real.cos θ) * Real.cos (n * θ)
  have hf : Continuous f := by fun_prop
  have heven : ∀ θ : ℝ, f (-θ) = f θ := fun θ ↦ by simp only [f, Real.cos_neg, mul_neg]
  have hleft : (∫ θ in (-Real.pi)..0, f θ) = ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) f
    rw [neg_zero] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun θ _ ↦ heven θ
  have hadj :
      (∫ θ in (-Real.pi)..0, f θ) + ∫ θ in (0 : ℝ)..Real.pi, f θ =
        ∫ θ in (-Real.pi)..Real.pi, f θ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-Real.pi) 0) (hf.intervalIntegrable 0 Real.pi)
  have hfull : (2 : ℝ) * ∫ θ in (0 : ℝ)..Real.pi, f θ = 2 * Real.pi * Real.besselI n x := by
    have h := Real.integral_exp_mul_cos_mul_cos x n
    change (∫ θ in (-Real.pi)..Real.pi, f θ) = 2 * Real.pi * Real.besselI n x at h
    linarith [hadj, hleft, h]
  change Real.besselI n x = (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f θ
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  linarith [hfull]

/-- Strict Turán-type Cauchy–Schwarz inequality `(I₁(x))² < I₀(x) I₁'(x)` for `0 < x`. -/
theorem sq_besselI_one_lt_besselI_zero_mul_deriv {x : ℝ} (hx : 0 < x) :
    (Real.besselI 1 x) ^ 2 < Real.besselI 0 x * deriv (Real.besselI 1) x := by
  have hI0_pos : 0 < Real.besselI 0 x := besselI_zero_pos x
  let t : ℝ := besselIRatio x
  have ht_pos : 0 < t := besselIRatio_pos hx
  let φ : ℝ → ℝ := fun θ ↦ Real.exp (x * Real.cos θ) * (Real.cos θ - t) ^ 2
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_pos_pt : ∃ θ₀ ∈ Icc (0 : ℝ) Real.pi, 0 < φ θ₀ := by
    refine ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    simp only [φ, Real.cos_pi_div_two, mul_zero, Real.exp_zero, one_mul, zero_sub, neg_sq]
    exact sq_pos_of_pos ht_pos
  have hint_pos : 0 < ∫ θ in (0 : ℝ)..Real.pi, φ θ :=
    intervalIntegral.integral_pos Real.pi_pos hφ_cont.continuousOn
      (fun θ _ ↦ by dsimp [φ]; positivity) hφ_pos_pt
  have hI0_int : Real.besselI 0 x =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos θ) := by
    simpa using besselI_nat_eq_integral_zero_pi 0 x
  have hI1_int : Real.besselI 1 x =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos θ) * Real.cos θ := by
    simpa using besselI_nat_eq_integral_zero_pi 1 x
  have hI2_int : Real.besselI 2 x =
      (1 / Real.pi) *
        ∫ θ in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos θ) * Real.cos (2 * θ) := by
    simpa using besselI_nat_eq_integral_zero_pi 2 x
  have hd1 : deriv (Real.besselI 1) x = (Real.besselI 0 x + Real.besselI 2 x) / 2 := by
    have hd := Real.deriv_besselI_int_eq_add_div 1 x; norm_num at hd; exact hd
  have hd1_int : deriv (Real.besselI 1) x =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos θ) * (Real.cos θ) ^ 2 := by
    rw [hd1, hI0_int, hI2_int, ← mul_add, mul_div_assoc, ← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.exp (x * Real.cos θ)).intervalIntegrable 0
        Real.pi)
      ((by fun_prop : Continuous fun θ : ℝ ↦
        Real.exp (x * Real.cos θ) * Real.cos (2 * θ)).intervalIntegrable 0 Real.pi),
      ← intervalIntegral.integral_div]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_; rw [Real.cos_two_mul]; ring
  let g2 : ℝ → ℝ := fun θ ↦ Real.exp (x * Real.cos θ) * (Real.cos θ) ^ 2
  let g1 : ℝ → ℝ := fun θ ↦ 2 * t * (Real.exp (x * Real.cos θ) * Real.cos θ)
  let g0 : ℝ → ℝ := fun θ ↦ t ^ 2 * Real.exp (x * Real.cos θ)
  have hg2 : Continuous g2 := by fun_prop
  have hg1 : Continuous g1 := by fun_prop
  have hg0 : Continuous g0 := by fun_prop
  have hexp_int : (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, φ θ) =
      deriv (Real.besselI 1) x - 2 * t * Real.besselI 1 x + t ^ 2 * Real.besselI 0 x := by
    have hcongr : (∫ θ in (0 : ℝ)..Real.pi, φ θ) =
        ∫ θ in (0 : ℝ)..Real.pi, ((g2 θ - g1 θ) + g0 θ) :=
      intervalIntegral.integral_congr fun θ _ ↦ by dsimp [φ, g2, g1, g0]; ring
    rw [hcongr, intervalIntegral.integral_add
        ((hg2.intervalIntegrable 0 Real.pi).sub (hg1.intervalIntegrable 0 Real.pi))
        (hg0.intervalIntegrable 0 Real.pi),
      intervalIntegral.integral_sub (hg2.intervalIntegrable 0 Real.pi)
        (hg1.intervalIntegrable 0 Real.pi),
      show g1 = fun θ ↦ 2 * t * (Real.exp (x * Real.cos θ) * Real.cos θ) from rfl,
      show g0 = fun θ ↦ t ^ 2 * Real.exp (x * Real.cos θ) from rfl,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hd1_int, hI1_int, hI0_int]
    ring
  have hmul : 0 < Real.besselI 0 x *
      (deriv (Real.besselI 1) x - 2 * t * Real.besselI 1 x + t ^ 2 * Real.besselI 0 x) :=
    mul_pos hI0_pos (by rw [← hexp_int]; exact mul_pos (by positivity) hint_pos)
  have hsimp : Real.besselI 0 x *
      (deriv (Real.besselI 1) x - 2 * t * Real.besselI 1 x + t ^ 2 * Real.besselI 0 x) =
      Real.besselI 0 x * deriv (Real.besselI 1) x - (Real.besselI 1 x) ^ 2 := by
    dsimp [t]; rw [besselIRatio_def]; field_simp [hI0_pos.ne']; ring
  linarith

/-- For `0 < x`, `deriv besselIRatio x > 0`. -/
theorem deriv_besselIRatio_pos {x : ℝ} (hx : 0 < x) : 0 < deriv besselIRatio x := by
  have hd1 : HasDerivAt (Real.besselI 1) (deriv (Real.besselI 1) x) x := by
    have hc := Real.hasDerivAt_besselI_int 1 x; rw [Int.cast_one] at hc
    exact hc.differentiableAt.hasDerivAt
  have hd : HasDerivAt besselIRatio
      ((deriv (Real.besselI 1) x * Real.besselI 0 x - (Real.besselI 1 x) ^ 2) /
        (Real.besselI 0 x) ^ 2) x := by
    have hq := hd1.div (hasDerivAt_besselI_zero x) (besselI_zero_pos x).ne'
    exact (hq.congr_of_eventuallyEq (Eventually.of_forall besselIRatio_def)).congr_deriv (by ring)
  rw [hd.deriv]
  exact div_pos (by linarith [sq_besselI_one_lt_besselI_zero_mul_deriv hx])
    (sq_pos_of_pos (besselI_zero_pos x))

/-- `besselIRatio` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_besselIRatio : StrictMonoOn besselIRatio (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) contDiffOn_besselIRatio.continuousOn fun x hx ↦ ?_
  rw [interior_Ioi] at hx; exact deriv_besselIRatio_pos hx

/-- Explicit modified-Bessel radial comparison solution
`c₀ * I₀(√α r) / I₀(√α R)` to `(r u'(r))' = α r u(r)` with `u'(0) = 0` and `u(R) = c₀`. -/
def besselRadialSol (c₀ α R r : ℝ) : ℝ :=
  c₀ * Real.besselI 0 (Real.sqrt α * r) / Real.besselI 0 (Real.sqrt α * R)

/-- Unfolds `besselRadialSol` to `c₀ * I₀(√α r) / I₀(√α R)`. -/
theorem besselRadialSol_def (c₀ α R r : ℝ) :
    besselRadialSol c₀ α R r =
      c₀ * Real.besselI 0 (Real.sqrt α * r) / Real.besselI 0 (Real.sqrt α * R) := by rfl

/-- `besselRadialSol c₀ α R` is `C^∞`-smooth on all of `ℝ`. -/
@[fun_prop]
theorem contDiff_besselRadialSol (c₀ α R : ℝ) : ContDiff ℝ ∞ (besselRadialSol c₀ α R) := by
  rw [show besselRadialSol c₀ α R = fun r ↦
    c₀ * Real.besselI (0 : ℤ) (Real.sqrt α * r) / Real.besselI 0 (Real.sqrt α * R) from
    funext fun r ↦ by simp [besselRadialSol_def]]
  exact (contDiff_const.mul
    ((Real.contDiff_besselI_int 0).comp (contDiff_const.mul contDiff_id))).div_const _

/-- Derivative of `besselRadialSol c₀ α R` at any radius `r : ℝ`. -/
theorem hasDerivAt_besselRadialSol (c₀ α R r : ℝ) :
    HasDerivAt (besselRadialSol c₀ α R)
      (c₀ * Real.sqrt α * Real.besselI 1 (Real.sqrt α * r) / Real.besselI 0 (Real.sqrt α * R)) r :=
  by
  have hinner : HasDerivAt (fun s ↦ Real.sqrt α * s) (Real.sqrt α) r :=
    ((hasDerivAt_id' r).const_mul (Real.sqrt α)).congr_deriv (by ring)
  have hm := (((hasDerivAt_besselI_zero (Real.sqrt α * r)).comp r hinner).const_mul c₀).div_const
    (Real.besselI 0 (Real.sqrt α * R))
  exact (hm.congr_of_eventuallyEq (Eventually.of_forall (besselRadialSol_def c₀ α R))).congr_deriv
    (by ring)

/-- Symmetry boundary condition `deriv (besselRadialSol c₀ α R) 0 = 0` at the origin. -/
@[simp, grind =]
theorem deriv_besselRadialSol_zero (c₀ α R : ℝ) : deriv (besselRadialSol c₀ α R) 0 = 0 := by
  rw [(hasDerivAt_besselRadialSol c₀ α R 0).deriv]; simp

/-- Dirichlet boundary condition `besselRadialSol c₀ α R R = c₀` at `r = R`. -/
@[simp, grind =]
theorem besselRadialSol_at_radius (c₀ α R : ℝ) : besselRadialSol c₀ α R R = c₀ := by
  rw [besselRadialSol_def]; exact mul_div_cancel_right₀ c₀ (besselI_zero_pos _).ne'

/-- Outer boundary derivative
`deriv (besselRadialSol c₀ α R) R = c₀ * √α * besselIRatio (√α * R)`. -/
theorem deriv_besselRadialSol_at_radius (c₀ α R : ℝ) :
    deriv (besselRadialSol c₀ α R) R = c₀ * Real.sqrt α * besselIRatio (Real.sqrt α * R) := by
  rw [(hasDerivAt_besselRadialSol c₀ α R R).deriv, besselIRatio_def, mul_div_assoc]

/-- Uniform lower bound on `deriv (besselRadialSol c₀ α R) R` for `0 ≤ c₀`, `0 < α`, and
`1 ≤ R`. -/
theorem le_deriv_besselRadialSol_at_radius {c₀ α R : ℝ} (hc₀ : 0 ≤ c₀) (hα : 0 < α)
    (hR : 1 ≤ R) :
    c₀ * Real.sqrt α * besselIRatio (Real.sqrt α) ≤ deriv (besselRadialSol c₀ α R) R := by
  rw [deriv_besselRadialSol_at_radius]
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hmono : besselIRatio (Real.sqrt α) ≤ besselIRatio (Real.sqrt α * R) :=
    strictMonoOn_besselIRatio.monotoneOn hsqrt (mul_pos hsqrt (zero_lt_one.trans_le hR))
      (le_mul_of_one_le_right hsqrt.le hR)
  exact mul_le_mul_of_nonneg_left hmono (by positivity)

/-- Radial modified-Helmholtz ODE `(r u'(r))' = α r u(r)` satisfied by `besselRadialSol c₀ α R`
for `0 < α` and `0 < r`. -/
theorem deriv_mul_deriv_besselRadialSol (c₀ R : ℝ) {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    deriv (fun s ↦ s * deriv (besselRadialSol c₀ α R) s) r =
      α * r * besselRadialSol c₀ α R r := by
  let k : ℝ := Real.sqrt α
  have hkr : k * r ≠ 0 := (mul_pos (Real.sqrt_pos.mpr hα) hr).ne'
  have hd_eq : (fun s ↦ s * deriv (besselRadialSol c₀ α R) s) = fun s ↦
      (c₀ * k / Real.besselI 0 (k * R)) * (s * deriv (Real.besselI 0) (k * s)) := by
    ext s; rw [(hasDerivAt_besselRadialSol c₀ α R s).deriv, deriv_besselI_zero]; ring
  have hd2_bessel : DifferentiableAt ℝ (deriv (Real.besselI 0)) (k * r) := by
    rw [funext deriv_besselI_zero]
    have hc := Real.hasDerivAt_besselI_int 1 (k * r); rw [Int.cast_one] at hc
    exact hc.differentiableAt
  have hinner : HasDerivAt (fun s ↦ k * s) k r :=
    ((hasDerivAt_id' r).const_mul k).congr_deriv (by ring)
  have hprod : HasDerivAt (fun s ↦ s * deriv (Real.besselI 0) (k * s))
      (deriv (Real.besselI 0) (k * r) + r * (deriv (deriv (Real.besselI 0)) (k * r) * k)) r := by
    have hm := (hasDerivAt_id' r).mul (hd2_bessel.hasDerivAt.comp r hinner)
    refine (hm.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp only [Function.comp_apply]; ring
  have hode := Real.sq_mul_deriv_deriv_besselI_int_sub 0 (k * r)
  rw [Int.cast_zero, zero_pow two_ne_zero, add_zero] at hode
  have hode_div : deriv (Real.besselI 0) (k * r) +
      r * (deriv (deriv (Real.besselI 0)) (k * r) * k) = k * r * Real.besselI 0 (k * r) :=
    mul_left_cancel₀ hkr (by linear_combination hode)
  rw [hd_eq, (hprod.const_mul (c₀ * k / Real.besselI 0 (k * R))).deriv, hode_div,
    besselRadialSol_def]
  calc (c₀ * k / Real.besselI 0 (k * R)) * (k * r * Real.besselI 0 (k * r))
      = k ^ 2 * r * (c₀ * Real.besselI 0 (k * r) / Real.besselI 0 (k * R)) := by ring
    _ = α * r * (c₀ * Real.besselI 0 (k * r) / Real.besselI 0 (k * R)) := by
      rw [Real.sq_sqrt hα.le]

end Papers.arxiv_2608_22640

end
