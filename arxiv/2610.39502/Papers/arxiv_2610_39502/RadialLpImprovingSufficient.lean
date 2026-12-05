module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratyay Datta, Aniruddha Deshmukh, Ashisha
   Kumar, "On certain mapping properties of a weighted totally geodesic $k$-plane transform on
   the real hyperbolic space", arXiv:2610.39502, https://arxiv.org/abs/2610.39502v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39502.RadialLpImproving

import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.RieszPotential
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Sufficiency and Sharp `L^p → L^r` Equivalences for Radial `R_α`

Formalizes Theorem 5.3 (`\label{LPImprovingSufficient}`, lines 651–745) of Datta, Deshmukh,
and Kumar (`arXiv:2610.39502v1`) under standard Lean axioms, together with Erratum 2:
- `lpImprovingSufficient_alpha_ge_two`, `lpImprovingIff_alpha_ge_two` (`α ≥ 2`);
- `lpImprovingSufficient_alpha_lt_two_subcritical` (`1 ≤ α < 2`, `1 / p - 1 / r < α / 2`);
- `lpImprovingSufficient_alpha_lt_two_critical` (`1 ≤ α < 2`, `1 < p`, `1 / p - 1 / r = α / 2`);
- `lpImprovingSufficient_alpha_lt_two`, `lpImprovingIff_alpha_lt_two` (sharp Erratum 2 boundary:
  at `1 ≤ α < 2` and `p = 1`, `1 / p - 1 / r = α / 2` fails).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open TauCeti TauCeti.Manifold
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2610_39502

/-! ### 1. One-Dimensional Change-of-Variables and Norm Reduction Helpers -/

private lemma lintegral_Ioi_sqrt_one_add {u : ℝ} (hu : 0 ≤ u) (H : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (Real.sqrt (1 + u)), H t = ENNReal.ofReal (1 / 2) *
      ∫⁻ v in Ioi u, H (Real.sqrt (1 + v)) * ENNReal.ofReal ((1 + v) ^ (-(1 / 2 : ℝ))) := by
  have him : (fun v : ℝ ↦ Real.sqrt (1 + v)) '' Ioi u = Ioi (Real.sqrt (1 + u)) := by
    ext t; simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨v, hv, h⟩ ↦ h ▸ Real.sqrt_lt_sqrt (by linarith) (by linarith), fun ht ↦ ?_⟩
    have hsq : 1 + u < t ^ 2 := (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt ht)).mp ht
    exact ⟨t ^ 2 - 1, by linarith, by
      rw [show 1 + (t ^ 2 - 1) = t ^ 2 by ring, Real.sqrt_sq ((Real.sqrt_nonneg _).trans ht.le)]⟩
  have hder : ∀ v ∈ Ioi u, HasDerivWithinAt (fun y : ℝ ↦ Real.sqrt (1 + y))
      ((1 / 2 : ℝ) * (1 + v) ^ (-(1 / 2 : ℝ))) (Ioi u) v := fun v (hv : u < v) ↦ by
    have h1v : 0 < 1 + v := by linarith
    convert ((hasDerivAt_id' v).const_add (1 : ℝ)).sqrt h1v.ne' |>.hasDerivWithinAt using 1
    rw [Real.sqrt_eq_rpow, Real.rpow_neg h1v.le]; ring
  rw [← him, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi hder
    (fun _ _ _ _ hle ↦ Real.sqrt_le_sqrt (by linarith)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by
    rw [ENNReal.ofReal_mul (by norm_num), mul_assoc, mul_comm (ENNReal.ofReal ((1 + v) ^ _))]

private lemma lintegral_Ioi_zero_eq_lintegral_exp (H : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioi (0 : ℝ), H u = ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) * H (Real.exp x) := by
  rw [show Ioi (0 : ℝ) = Real.exp '' univ by
    ext u; exact ⟨fun hu ↦ ⟨Real.log u, mem_univ _, Real.exp_log hu⟩,
      fun ⟨x, _, hx⟩ ↦ hx ▸ Real.exp_pos x⟩]
  simpa [Measure.restrict_univ] using lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    MeasurableSet.univ (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (fun _ _ _ _ ↦ Real.exp_le_exp.mpr) H

private lemma lintegral_Ioi_exp_eq (x : ℝ) (H : ℝ → ℝ≥0∞) :
    ∫⁻ v in Ioi (Real.exp x), H v =
      ∫⁻ y in Ioi x, ENNReal.ofReal (Real.exp y) * H (Real.exp y) := by
  rw [show Ioi (Real.exp x) = Real.exp '' Ioi x by
    ext v; exact ⟨fun hv ↦ ⟨Real.log v, (Real.lt_log_iff_exp_lt
      ((Real.exp_pos x).trans hv)).mpr hv, Real.exp_log ((Real.exp_pos x).trans hv)⟩,
      fun ⟨y, hy, h⟩ ↦ h ▸ Real.exp_lt_exp.mpr hy⟩]
  exact lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
    (fun y _ ↦ (Real.hasDerivAt_exp y).hasDerivWithinAt) (fun _ _ _ _ ↦ Real.exp_le_exp.mpr) H

private lemma add_rpow_le_two_rpow_mul {r : ℝ} (hr : 0 ≤ r) (a b : ℝ≥0∞) :
    (a + b) ^ r ≤ ENNReal.ofReal (2 ^ r) * (a ^ r + b ^ r) := by
  calc _ ≤ (2 * max a b) ^ r := ENNReal.rpow_le_rpow
        (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)) hr
    _ = ENNReal.ofReal (2 ^ r) * max (a ^ r) (b ^ r) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ENNReal.ofReal_rpow_of_nonneg zero_le_two hr,
          Monotone.map_max fun _ _ h ↦ ENNReal.rpow_le_rpow h hr]
    _ ≤ _ := by gcongr; exact max_le le_self_add le_add_self

private lemma rpow_max_of_Ioo {a b x s : ℝ} (ha : 0 < a) (hlo : a ≤ x) (hhi : x ≤ b) :
    x ^ s ≤ max (a ^ s) (b ^ s) := by
  by_cases hs : 0 ≤ s
  · exact (Real.rpow_le_rpow (ha.trans_le hlo).le hhi hs).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha hlo (le_of_not_ge hs)).trans (le_max_left _ _)

private def radAddProfile {E : Type*} [NormedAddCommGroup E] (m : ℕ) (μ₁ μ₂ p : ℝ)
    (g₀ : ℝ → E) (v : ℝ) : ℝ≥0∞ :=
  ‖g₀ (Real.sqrt (1 + v))‖ₑ * ENNReal.ofReal
    (v ^ ((μ₁ + ((m + 1 : ℕ) : ℝ)) / (2 * p) - 1 / p) * (1 + v) ^ ((μ₂ - 1) / (2 * p)))

private def radAddWeight (m k : ℕ) (α μ₁ μ₂ ν₁ ν₂ p r : ℝ) (u v : ℝ) : ℝ :=
  u ^ ((ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / (2 * r) - 1 / r) *
    (1 + u) ^ ((ν₂ + (k : ℝ) - 1) / (2 * r) - (α - 1) / 2) *
    v ^ (1 / p - (μ₁ + ((m + 1 : ℕ) : ℝ)) / (2 * p)) *
    (1 + v) ^ (-(1 / 2 + (μ₂ - 1) / (2 * p)))

private def radAddKernel (m k : ℕ) (α μ₁ μ₂ ν₁ ν₂ p r : ℝ) (u v : ℝ) : ℝ :=
  (v - u) ^ (α / 2 - 1) * radAddWeight m k α μ₁ μ₂ ν₁ ν₂ p r u v

private lemma radAddProfile_measurable {E : Type*} [NormedAddCommGroup E] (m : ℕ)
    (μ₁ μ₂ p : ℝ) {g₀ : ℝ → E} (hg₀ : StronglyMeasurable g₀) :
    Measurable (radAddProfile m μ₁ μ₂ p g₀) := by
  refine Measurable.mul ?_ (((measurable_id.pow_const _).mul
    ((measurable_const.add measurable_id).pow_const _)).ennreal_ofReal)
  simp only [← ofReal_norm]
  exact (hg₀.norm.measurable.comp
    (Real.continuous_sqrt.comp (continuous_const.add continuous_id)).measurable).ennreal_ofReal

private lemma radAddProfile_lintegral_eq {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} {p : ℝ} (hp : 0 < p) (μ₁ μ₂ : ℝ) {g₀ : ℝ → E} (hg₀ : StronglyMeasurable g₀) :
    (∫⁻ v in Ioi (0 : ℝ), radAddProfile m μ₁ μ₂ p g₀ v ^ p) ^ (1 / p) =
      ENNReal.ofReal ((2 / sphereArea (m + 1)) ^ (1 / p)) *
        weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂ (radialHypOf m g₀) := by
  have hsp : 0 < sphereArea (m + 1) := sphereArea_pos (Nat.le_add_left 1 m)
  rw [weightedELpNormHyp_radialHypOf hp μ₁ μ₂ hg₀]
  have heq : ∫⁻ v in Ioi (0 : ℝ), radAddProfile m μ₁ μ₂ p g₀ v ^ p =
      ENNReal.ofReal 2 * ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (‖g₀ t‖ ^ p) *
        ENNReal.ofReal ((t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂) := by
    have hsub := lintegral_Ioi_sqrt_one_add le_rfl (fun t : ℝ ↦ ENNReal.ofReal (‖g₀ t‖ ^ p) *
      ENNReal.ofReal ((t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂))
    rw [add_zero, Real.sqrt_one] at hsub; rw [hsub, ← mul_assoc, ← ENNReal.ofReal_mul zero_le_two,
      show (2 : ℝ) * (1 / 2) = 1 by ring, ENNReal.ofReal_one, one_mul]
    refine setLIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
    have h1v : 0 < 1 + v := by linarith
    have hsq_nn : 0 ≤ Real.sqrt (1 + v) ^ 2 - 1 := by rw [Real.sq_sqrt h1v.le]; linarith
    have hw_eq : (v ^ ((μ₁ + ((m + 1 : ℕ) : ℝ)) / (2 * p) - 1 / p) *
          (1 + v) ^ ((μ₂ - 1) / (2 * p))) ^ p =
        ((Real.sqrt (1 + v) ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) *
          Real.sqrt (1 + v) ^ μ₂) * (1 + v) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sq_sqrt h1v.le, show 1 + v - 1 = v by ring, Real.mul_rpow
        (Real.rpow_nonneg hv.le _) (Real.rpow_nonneg h1v.le _), ← Real.rpow_mul hv.le,
        ← Real.rpow_mul h1v.le, Real.sqrt_eq_rpow, ← Real.rpow_mul h1v.le, mul_assoc,
        ← Real.rpow_add h1v, show ((μ₁ + ((m + 1 : ℕ) : ℝ)) / (2 * p) - 1 / p) * p =
          (μ₁ + (m : ℝ)) / 2 - 1 / 2 by push_cast; field_simp [hp.ne']; ring,
        show (μ₂ - 1) / (2 * p) * p = 1 / 2 * μ₂ + -(1 / 2 : ℝ) by field_simp [hp.ne']; ring]
    dsimp only [radAddProfile]; rw [← ofReal_norm, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, hw_eq, ENNReal.ofReal_mul (mul_nonneg
        (Real.rpow_nonneg hsq_nn _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)), ← mul_assoc]
  rw [heq, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _
    (by positivity), ENNReal.ofReal_rpow_of_nonneg zero_le_two (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hsp.le (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul
    (by positivity), ← Real.mul_rpow (by positivity) hsp.le,
    show 2 / sphereArea (m + 1) * sphereArea (m + 1) = 2 by field_simp [hsp.ne']]

private lemma radAddKernel_mul_radAddProfile {E : Type*} [NormedAddCommGroup E] (m k : ℕ)
    {α μ₁ μ₂ ν₁ ν₂ p r u v : ℝ} (hu : 0 < u) (hv : u < v) (g₀ : ℝ → E) :
    ENNReal.ofReal (u ^ ((ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / (2 * r) - 1 / r) *
        (1 + u) ^ ((ν₂ + (k : ℝ) - 1) / (2 * r) - (α - 1) / 2)) *
      (‖g₀ (Real.sqrt (1 + v))‖ₑ *
        ENNReal.ofReal ((v - u) ^ (α / 2 - 1) * (1 + v) ^ (-(1 / 2 : ℝ)))) =
      ENNReal.ofReal (radAddKernel m k α μ₁ μ₂ ν₁ ν₂ p r u v) *
        radAddProfile m μ₁ μ₂ p g₀ v := by
  have hv0 := hu.trans hv; have h1v : 0 < 1 + v := by linarith
  let e_v := (μ₁ + ((m + 1 : ℕ) : ℝ)) / (2 * p) - 1 / p; let e_1v := (μ₂ - 1) / (2 * p)
  have hker : radAddKernel m k α μ₁ μ₂ ν₁ ν₂ p r u v * (v ^ e_v * (1 + v) ^ e_1v) =
      u ^ ((ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / (2 * r) - 1 / r) *
        (1 + u) ^ ((ν₂ + (k : ℝ) - 1) / (2 * r) - (α - 1) / 2) *
        ((v - u) ^ (α / 2 - 1) * (1 + v) ^ (-(1 / 2 : ℝ))) := by
    calc _ = u ^ ((ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / (2 * r) - 1 / r) *
            (1 + u) ^ ((ν₂ + (k : ℝ) - 1) / (2 * r) - (α - 1) / 2) * (v - u) ^ (α / 2 - 1) *
            (v ^ (1 / p - (μ₁ + ((m + 1 : ℕ) : ℝ)) / (2 * p)) * v ^ e_v) *
            ((1 + v) ^ (-(1 / 2 + e_1v)) * (1 + v) ^ e_1v) := by
          dsimp only [radAddKernel, radAddWeight, e_v, e_1v]; ring
      _ = _ := by rw [← Real.rpow_add hv0, ← Real.rpow_add h1v]; simp [e_v]; ring
  dsimp only [radAddProfile]
  rw [mul_left_comm (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity), ← hker,
    ENNReal.ofReal_mul (by dsimp only [radAddKernel, radAddWeight]; positivity),
    mul_left_comm ‖g₀ (Real.sqrt (1 + v))‖ₑ]

private lemma radial_transform_le_1d {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) {α μ₁ μ₂ ν₁ ν₂ p r : ℝ}
    (hr : 0 < r) {g₀ : ℝ → E} (hg₀ : StronglyMeasurable g₀) :
    weightedELpNormXiK m k hk (ENNReal.ofReal r) ν₁ ν₂
        (weightedKPlaneTransform hk1 α (radialHypOf m g₀)) ≤
      ENNReal.ofReal ((sphereArea (m - k + 1) / 2) ^ (1 / r) * (sphereArea k / 2)) *
        (∫⁻ u in Ioi (0 : ℝ),
          (∫⁻ v in Ioi u, ENNReal.ofReal (radAddKernel m k α μ₁ μ₂ ν₁ ν₂ p r u v) *
            radAddProfile m μ₁ μ₂ p g₀ v) ^ r) ^ (1 / r) := by
  have hsp_mk1 := sphereArea_pos (Nat.le_add_left 1 (m - k)); have hsp_k := sphereArea_pos hk1
  let F₀ : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (sphereArea k / s ^ (α - 1)) *
    ∫⁻ t in Ioi s, ‖g₀ t‖ₑ * ENNReal.ofReal ((t ^ 2 - s ^ 2) ^ (α / 2 - 1))
  have hg₀_enorm : Measurable (fun t : ℝ ↦ ‖g₀ t‖ₑ) := by
    simp only [← ofReal_norm]; exact hg₀.norm.measurable.ennreal_ofReal
  have hF₀_meas : Measurable F₀ := by
    let K₀ : ℝ × ℝ → ℝ≥0∞ := fun q ↦
      if q.1 < q.2 then ‖g₀ q.2‖ₑ * ENNReal.ofReal ((q.2 ^ 2 - q.1 ^ 2) ^ (α / 2 - 1)) else 0
    rw [show F₀ = fun s ↦ ENNReal.ofReal (sphereArea k / s ^ (α - 1)) * ∫⁻ t, K₀ (s, t) from
      funext fun s ↦ by
        dsimp only [F₀]; congr 1; rw [← lintegral_indicator measurableSet_Ioi]
        exact lintegral_congr fun t ↦ by by_cases h : s < t <;> simp [K₀, h]]
    exact ((measurable_const.div (measurable_id.pow_const _)).ennreal_ofReal).mul
      (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        ((hg₀_enorm.comp measurable_snd).mul ((((measurable_snd.pow_const 2).sub
          (measurable_fst.pow_const 2)).pow_const _).ennreal_ofReal))
        measurable_const).lintegral_prod_right'
  have hsm_T := StronglyMeasurable.weightedKPlaneTransform hk1 α
    (stronglyMeasurable_radialHypOf (m := m) hg₀)
  change eLpNorm (weightedKPlaneTransform hk1 α (radialHypOf m g₀)) (ENNReal.ofReal r)
      (xiKWeightMeasure m k hk ν₁ ν₂) ≤ _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top hsm_T.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le]
  refine (ENNReal.rpow_le_rpow (lintegral_mono fun ξ ↦ ENNReal.rpow_le_rpow
    ((enorm_weightedKPlaneTransform_le_eWeightedKPlaneTransform hk1 α _ ξ).trans_eq (by
      rw [show (fun x ↦ ‖radialHypOf m g₀ x‖ₑ) = radialHypOf m (fun t ↦ ‖g₀ t‖ₑ) from
        funext fun x ↦ by simp only [radialHypOf_apply],
        eWeightedKPlaneTransform_radialHypOf hk1 α hg₀_enorm ξ])) hr.le)
    (by positivity)).trans_eq ?_
  let c₁ := (ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2 - 1; let c₂ := ν₂ + (k : ℝ)
  let a_u := (ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / (2 * r) - 1 / r
  let b_u := (ν₂ + (k : ℝ) - 1) / (2 * r) - (α - 1) / 2
  have hcosh := lintegral_xiKWeightMeasure_cosh hk ν₁ ν₂ (hF₀_meas.pow_const r)
  change (∫⁻ ξ, F₀ (Real.cosh (distOriginXiK ξ)) ^ r ∂xiKWeightMeasure m k hk ν₁ ν₂) = _ at hcosh
  have hsub := lintegral_Ioi_sqrt_one_add le_rfl
    (fun s : ℝ ↦ F₀ s ^ r * ENNReal.ofReal ((s ^ 2 - 1) ^ c₁ * s ^ c₂))
  rw [add_zero, Real.sqrt_one] at hsub; rw [hcosh, hsub]
  have h_u : ∀ u ∈ Ioi (0 : ℝ), (F₀ (Real.sqrt (1 + u)) ^ r * ENNReal.ofReal
        ((Real.sqrt (1 + u) ^ 2 - 1) ^ c₁ * Real.sqrt (1 + u) ^ c₂)) *
        ENNReal.ofReal ((1 + u) ^ (-(1 / 2 : ℝ))) =
      ENNReal.ofReal ((sphereArea k / 2) ^ r) * (∫⁻ v in Ioi u,
        ENNReal.ofReal (radAddKernel m k α μ₁ μ₂ ν₁ ν₂ p r u v) *
          radAddProfile m μ₁ μ₂ p g₀ v) ^ r := fun u (hu : 0 < u) ↦ by
    have h1u : 0 < 1 + u := by linarith
    have hF_eq : F₀ (Real.sqrt (1 + u)) =
        ENNReal.ofReal ((sphereArea k / 2) * (1 + u) ^ (-((α - 1) / 2))) *
          ∫⁻ v in Ioi u, ‖g₀ (Real.sqrt (1 + v))‖ₑ *
            ENNReal.ofReal ((v - u) ^ (α / 2 - 1) * (1 + v) ^ (-(1 / 2 : ℝ))) := by
      dsimp only [F₀]; rw [lintegral_Ioi_sqrt_one_add hu.le, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), show sphereArea k / Real.sqrt (1 + u) ^ (α - 1) *
          (1 / 2) = (sphereArea k / 2) * (1 + u) ^ (-((α - 1) / 2)) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h1u.le, div_eq_mul_inv, ← Real.rpow_neg h1u.le]
          ring_nf]
      congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun v (hv : u < v) ↦ ?_
      have h1v : 0 < 1 + v := by linarith
      rw [Real.sq_sqrt h1v.le, Real.sq_sqrt h1u.le, show 1 + v - (1 + u) = v - u by ring,
        mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (sub_pos.mpr hv).le _)]
    have hw_eq : ENNReal.ofReal ((Real.sqrt (1 + u) ^ 2 - 1) ^ c₁ * Real.sqrt (1 + u) ^ c₂) *
          ENNReal.ofReal ((1 + u) ^ (-(1 / 2 : ℝ))) *
          ENNReal.ofReal (((1 + u) ^ (-((α - 1) / 2))) ^ r) =
        (ENNReal.ofReal (u ^ a_u * (1 + u) ^ b_u)) ^ r := by
      rw [Real.sq_sqrt h1u.le, show 1 + u - 1 = u by ring, Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le, ← Real.rpow_mul h1u.le,
        ← Real.rpow_mul h1u.le, Real.mul_rpow (Real.rpow_nonneg hu.le _)
          (Real.rpow_nonneg h1u.le _), ← Real.rpow_mul hu.le, ← Real.rpow_mul h1u.le,
        mul_assoc _ ((1 + u) ^ _), mul_assoc _ ((1 + u) ^ _), ← Real.rpow_add h1u,
        ← Real.rpow_add h1u]
      rw [show c₁ = a_u * r by dsimp only [c₁, a_u]; field_simp [hr.ne'],
        show 1 / 2 * c₂ + (-(1 / 2 : ℝ) + -((α - 1) / 2) * r) = b_u * r by
          dsimp only [c₂, b_u]; field_simp [hr.ne']; ring]
    rw [hF_eq, ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hr.le,
      ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h1u.le _) hr.le]
    calc _ = ENNReal.ofReal ((sphereArea k / 2) ^ r) *
            ((ENNReal.ofReal (u ^ a_u * (1 + u) ^ b_u)) ^ r *
            (∫⁻ v in Ioi u, ‖g₀ (Real.sqrt (1 + v))‖ₑ *
              ENNReal.ofReal ((v - u) ^ (α / 2 - 1) * (1 + v) ^ (-(1 / 2 : ℝ)))) ^ r) := by
          rw [← hw_eq]; ring
      _ = _ := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hr.le,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 2; exact setLIntegral_congr_fun measurableSet_Ioi fun v (hv : u < v) ↦
            radAddKernel_mul_radAddProfile m k hu hv g₀
  rw [setLIntegral_congr_fun measurableSet_Ioi h_u,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul hsp_mk1.le, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  congr 2; rw [← mul_assoc, Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hr.ne', Real.rpow_one, mul_one_div]

private lemma radialLpImprovingBound_of_1d_estimate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ p r K_u : ℝ} (hp : 0 < p) (hr : 0 < r) (hKu : 0 < K_u)
    (h1d : ∀ {g₀ : ℝ → E}, StronglyMeasurable g₀ →
      (∫⁻ u in Ioi (0 : ℝ), (∫⁻ v in Ioi u,
        ENNReal.ofReal (radAddKernel m k α μ₁ μ₂ ν₁ ν₂ p r u v) *
          radAddProfile m μ₁ μ₂ p g₀ v) ^ r) ^ (1 / r) ≤
        ENNReal.ofReal K_u * (∫⁻ v in Ioi (0 : ℝ), radAddProfile m μ₁ μ₂ p g₀ v ^ p) ^ (1 / p)) :
    RadialLpImprovingBound E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p r := by
  have hsp_mk1 := sphereArea_pos (Nat.le_add_left 1 (m - k))
  have hsp_k := sphereArea_pos hk1; have hsp_m1 := sphereArea_pos (Nat.le_add_left 1 m)
  let C_tot := ((sphereArea (m - k + 1) / 2) ^ (1 / r) * (sphereArea k / 2)) * K_u *
    (2 / sphereArea (m + 1)) ^ (1 / p)
  rw [radialLpImprovingBound_def]; refine ⟨C_tot, by positivity, fun {f} hf_rad hf_mem ↦ ?_⟩
  obtain ⟨f₀, rfl⟩ := (isRadialHyp_def f).mp hf_rad
  obtain ⟨g₀, hg₀_sm, hae_eq, hK_eq⟩ :=
    exists_stronglyMeasurable_radialHyp_profile μ₁ μ₂ hf_mem.aestronglyMeasurable
  rw [show weightedKPlaneTransform hk1 α (radialHypOf m f₀) =
    weightedKPlaneTransform hk1 α (radialHypOf m g₀) from funext (hK_eq k hk1 α)]
  have hbd_out := (radial_transform_le_1d hk1 hk (μ₁ := μ₁) (μ₂ := μ₂) (p := p) hr hg₀_sm).trans
    ((mul_le_mul_right (h1d hg₀_sm) _).trans_eq (by
      rw [radAddProfile_lintegral_eq hp μ₁ μ₂ hg₀_sm,
        show weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂ (radialHypOf m g₀) =
          weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂ (radialHypOf m f₀) from
          eLpNorm_congr_ae hae_eq.symm, ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]))
  exact ⟨hbd_out.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_mem.eLpNorm_lt_top),
    hbd_out⟩

/-! ### 2. Weight Kernel Bound and `SchurTest` Convolution Bound -/

private lemma radAddWeight_exp_id (m k : ℕ) (α μ₁ μ₂ ν₁ ν₂ p r x y : ℝ) :
    Real.exp x ^ (1 / r) * Real.exp y *
        radAddWeight m k α μ₁ μ₂ ν₁ ν₂ p r (Real.exp x) (Real.exp y) =
      (Real.exp x ^ ((ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / (2 * r)) *
        (1 + Real.exp x) ^ ((ν₂ + (k : ℝ) - 1) / (2 * r) - (α - 1) / 2) *
        Real.exp y ^ (α / 2 - (μ₁ + ((m + 1 : ℕ) : ℝ)) / (2 * p)) *
        (1 + Real.exp y) ^ (-(1 / 2 + (μ₂ - 1) / (2 * p)))) *
      Real.exp y ^ (1 - α / 2 + 1 / p) := by
  have hx := Real.exp_pos x; have hy := Real.exp_pos y; dsimp only [radAddWeight]
  let ex := (ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / (2 * r)
  let ey := (μ₁ + ((m + 1 : ℕ) : ℝ)) / (2 * p)
  calc _ = (Real.exp x ^ (1 / r) * Real.exp x ^ (ex - 1 / r)) *
          (1 + Real.exp x) ^ ((ν₂ + (k : ℝ) - 1) / (2 * r) - (α - 1) / 2) *
          (Real.exp y ^ (1 / p - ey) * Real.exp y) *
          (1 + Real.exp y) ^ (-(1 / 2 + (μ₂ - 1) / (2 * p))) := by dsimp only [ex, ey]; ring
    _ = _ := by
        rw [← Real.rpow_add hx, add_sub_cancel, ← Real.rpow_add_one hy.ne',
          show 1 / p - ey + 1 = (α / 2 - ey) + (1 - α / 2 + 1 / p) by ring, Real.rpow_add hy]
        dsimp only [ex, ey]; ring

private lemma exists_eta_weight_kernel_bound (m k : ℕ) {α μ₁ μ₂ ν₁ ν₂ p r : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hp_lt : (α - 1) * p < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1)
    (hcond : RadialLpImprovingCond m k α μ₁ μ₂ ν₁ ν₂ p r) :
    ∃ C₀ η : ℝ, 0 < C₀ ∧ 0 < η ∧ ∀ {u v : ℝ}, 0 < u → u < v →
      u ^ ((ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / (2 * r)) *
        (1 + u) ^ ((ν₂ + (k : ℝ) - 1) / (2 * r) - (α - 1) / 2) *
        v ^ (α / 2 - (μ₁ + ((m + 1 : ℕ) : ℝ)) / (2 * p)) *
        (1 + v) ^ (-(1 / 2 + (μ₂ - 1) / (2 * p))) ≤ C₀ * (u / v) ^ η := by
  rw [radialLpImprovingCond_def] at hcond; obtain ⟨hν₁, hle, _, hsmall⟩ := hcond
  set nR : ℝ := ((m + 1 : ℕ) : ℝ); let c_n := (ν₁ + nR - (k : ℝ)) / (2 * r)
  let A := (ν₂ + (k : ℝ) - 1) / (2 * r) - (α - 1) / 2
  let B_m := 1 / 2 + (μ₂ - 1) / (2 * p); let E_v := α / 2 - (μ₁ + nR) / (2 * p)
  have hc_n : 0 < c_n := div_pos (by linarith) (by positivity)
  have ha : 0 ≤ E_v + c_n := by linarith [show E_v + c_n =
    (α - ((μ₁ + nR) / p - (ν₁ + nR - (k : ℝ)) / r)) / 2 by dsimp only [E_v, c_n]; ring]
  have hb : 0 < B_m - E_v := by linarith [(lt_div_iff₀ hp).mpr hp_lt,
    show B_m - E_v = ((μ₁ + μ₂ + nR - 1) / p - (α - 1)) / 2 by dsimp only [B_m, E_v]; ring]
  have hd : E_v + c_n + A - B_m ≤ 0 := by linarith [(show E_v + c_n + A - B_m =
    (((ν₂ + (k : ℝ) - 1) / r - (μ₂ - 1) / p) - ((μ₁ + nR) / p -
      (ν₁ + nR - (k : ℝ)) / r)) / 2 by dsimp only [E_v, c_n, A, B_m]; ring)]
  let C_B := max ((1 : ℝ) ^ (-B_m)) ((2 : ℝ) ^ (-B_m)); have hCB : 1 ≤ C_B := by simp [C_B]
  let C₀ := max (max (1 : ℝ) (2 ^ (A - B_m))) C_B; have hC₀_pos : 0 < C₀ := by positivity
  have h_rew : ∀ {u v : ℝ}, 0 < u → 0 < v →
      u ^ c_n * (1 + u) ^ A * v ^ E_v * (1 + v) ^ (-B_m) =
        (u / v) ^ c_n * v ^ (E_v + c_n) * (1 + u) ^ A * (1 + v) ^ (-B_m) := fun {u v} hu hv ↦ by
    rw [Real.div_rpow hu.le hv.le, Real.rpow_add hv]
    field_simp [(Real.rpow_pos_of_pos hv c_n).ne']
  have h_le_one : ∀ {u v η : ℝ}, 0 < u → u < v → v ≤ 1 → 0 < η → η ≤ c_n →
      u ^ c_n * (1 + u) ^ A * v ^ E_v * (1 + v) ^ (-B_m) ≤ C₀ * (u / v) ^ η := by
    intro u v η hu huv hv1 _ hη_cn
    have hv0 := hu.trans huv; have h1v : 0 < 1 + v := by linarith
    have hsm : (1 + u) ^ A * (1 + v) ^ (-B_m) ≤ C₀ := by
      by_cases hA : 0 ≤ A
      · have hAB : (1 + v) ^ (A - B_m) ≤ max 1 (2 ^ (A - B_m)) := by
          simpa [Real.one_rpow] using rpow_max_of_Ioo zero_lt_one (by linarith) (by linarith)
            (s := A - B_m)
        exact ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ 1 + u)
          (by linarith : 1 + u ≤ 1 + v) hA) (by positivity)).trans_eq
          (by rw [← Real.rpow_add h1v, sub_eq_add_neg])).trans (hAB.trans (le_max_left _ _))
      · exact ((mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (le_of_not_ge hA))
          (rpow_max_of_Ioo zero_lt_one (by linarith) (by linarith) (s := -B_m))
          (by positivity) zero_le_one).trans_eq (one_mul C_B)).trans (le_max_right _ _)
    refine (le_of_eq (by rw [h_rew hu hv0]; ring)).trans ((mul_le_mul (mul_le_mul
      (Real.rpow_le_rpow_of_exponent_ge (div_pos hu hv0) ((div_le_one hv0).mpr huv.le) hη_cn)
      (Real.rpow_le_one hv0.le hv1 ha) (by positivity) (by positivity)) hsm (by positivity)
      (by positivity)).trans_eq (by ring))
  by_cases hA : 0 ≤ A
  · refine ⟨C₀, c_n, hC₀_pos, hc_n, fun {u v} hu huv ↦ ?_⟩
    rcases le_or_gt v 1 with hv1 | hv1
    · exact h_le_one hu huv hv1 hc_n le_rfl
    · have hv0 := hu.trans huv
      calc _ = (u / v) ^ c_n * v ^ (E_v + c_n) * (1 + u) ^ A * (1 + v) ^ (-B_m) := h_rew hu hv0
        _ ≤ (u / v) ^ c_n * (1 + v) ^ (E_v + c_n) * (1 + v) ^ A * (1 + v) ^ (-B_m) := by
            gcongr; linarith
        _ = (u / v) ^ c_n * (1 + v) ^ (E_v + c_n + A - B_m) := by
            rw [mul_assoc, mul_assoc, ← Real.rpow_add (by linarith),
              ← Real.rpow_add (by linarith), sub_eq_add_neg]; ring_nf
        _ ≤ C₀ * (u / v) ^ c_n := (mul_le_of_le_one_right (by positivity)
            (Real.rpow_le_one_of_one_le_of_nonpos (by linarith : (1 : ℝ) ≤ 1 + v) hd)).trans
            (le_mul_of_one_le_left (by positivity) (hCB.trans (le_max_right _ _)))
  · let η := if 0 < c_n + A then min (c_n + A) (B_m - E_v) else min c_n (B_m - E_v)
    have hη : 0 < η := by dsimp only [η]; split_ifs with h <;> exact lt_min (by assumption) hb
    have hη_cn : η ≤ c_n := by dsimp only [η]; split_ifs <;>
      [exact (min_le_left _ _).trans (by linarith); exact min_le_left _ _]
    have hη_b : η ≤ B_m - E_v := by dsimp only [η]; split_ifs <;> exact min_le_right _ _
    refine ⟨C₀, η, hC₀_pos, hη, fun {u v} hu huv ↦ ?_⟩
    rcases le_or_gt v 1 with hv1 | hv1
    · exact h_le_one hu huv hv1 hη hη_cn
    · have hv0 := hu.trans huv; have hm_pos : 0 < max 1 u := lt_max_of_lt_left zero_lt_one
      have huA : u ^ c_n * (1 + u) ^ A ≤ u ^ η * (max 1 u) ^ (c_n + A - η) := by
        have hus := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu.le (le_max_right 1 u)
          (sub_nonneg.mpr hη_cn)) (Real.rpow_nonneg hu.le η)
        rw [← Real.rpow_add hu, show η + (c_n - η) = c_n by ring] at hus
        exact (mul_le_mul hus (Real.rpow_le_rpow_of_nonpos hm_pos (max_le (by linarith)
          (by linarith)) (lt_of_not_ge hA).le) (by positivity) (by positivity)).trans_eq
          (by rw [mul_assoc, ← Real.rpow_add hm_pos, sub_add_eq_add_sub])
      have h1vB : (1 + v) ^ (-B_m) ≤ C_B * v ^ (-B_m) := by
        rw [show (1 + v) ^ (-B_m) = ((1 + v) / v) ^ (-B_m) * v ^ (-B_m) by
          rw [← Real.mul_rpow (by positivity) hv0.le, div_mul_cancel₀ _ hv0.ne']]
        exact mul_le_mul_of_nonneg_right (rpow_max_of_Ioo zero_lt_one ((one_le_div hv0).mpr
          (by linarith)) ((div_le_iff₀ hv0).mpr (by linarith))) (by positivity)
      have h_tail : (max 1 u) ^ (c_n + A - η) * v ^ (E_v + η - B_m) ≤ 1 := by
        by_cases hcA : 0 < c_n + A
        · have h_mv := Real.rpow_le_rpow hm_pos.le (max_le hv1.le huv.le) (sub_nonneg.mpr
            (show η ≤ c_n + A by simp only [η, hcA, ↓reduceIte]; exact min_le_left _ _))
          exact ((mul_le_mul_of_nonneg_right h_mv (by positivity)).trans_eq
            (by rw [← Real.rpow_add hv0]; congr 1; ring)).trans
            (Real.rpow_le_one_of_one_le_of_nonpos hv1.le hd)
        · exact (mul_le_mul
            (Real.rpow_le_one_of_one_le_of_nonpos (le_max_left _ _) (by linarith))
            (Real.rpow_le_one_of_one_le_of_nonpos hv1.le (by linarith : E_v + η - B_m ≤ 0))
            (by positivity) zero_le_one).trans_eq (mul_one 1)
      have hv_pow : v ^ E_v * v ^ (-B_m) = v ^ (-η) * v ^ (E_v + η - B_m) := by
        rw [← Real.rpow_add hv0, ← Real.rpow_add hv0]; congr 1; ring
      calc _ = (u ^ c_n * (1 + u) ^ A) * v ^ E_v * (1 + v) ^ (-B_m) := by ring
        _ ≤ (u ^ η * (max 1 u) ^ (c_n + A - η)) * v ^ E_v * (C_B * v ^ (-B_m)) := by gcongr
        _ = C_B * (u / v) ^ η * ((max 1 u) ^ (c_n + A - η) * v ^ (E_v + η - B_m)) := by
            rw [Real.div_rpow hu.le hv0.le, div_eq_mul_inv, ← Real.rpow_neg hv0.le]
            linear_combination C_B * u ^ η * (max 1 u) ^ (c_n + A - η) * hv_pow
        _ ≤ C₀ * (u / v) ^ η := (mul_le_mul_of_nonneg_left h_tail (by positivity)).trans (by
            rw [mul_one]; gcongr; exact le_max_right _ _)

private lemma exp_sub_kernel_lintegral_lt_top {γ η q : ℝ} (hη : 0 < η) (hq : 0 < q)
    (hγq : -1 < γ * q) :
    ∫⁻ z in Iio (0 : ℝ),
        ENNReal.ofReal (((1 - Real.exp z) ^ γ * Real.exp (η * z)) ^ q) < ⊤ := by
  rw [show ∫⁻ z in Iio (0 : ℝ), ENNReal.ofReal (((1 - Real.exp z) ^ γ * Real.exp (η * z)) ^ q) =
      ∫⁻ w in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - w) ^ (γ * q) * w ^ (η * q - 1)) by
    rw [show Ioo (0 : ℝ) 1 = Real.exp '' Iio (0 : ℝ) by
      ext w; exact ⟨fun ⟨hw0, hw1⟩ ↦ ⟨Real.log w, Real.log_neg hw0 hw1, Real.exp_log hw0⟩,
        fun ⟨z, hz, h⟩ ↦ h ▸ ⟨Real.exp_pos z, Real.exp_lt_one_iff.mpr hz⟩⟩,
      lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Iio
        (fun z _ ↦ (Real.hasDerivAt_exp z).hasDerivWithinAt) (fun _ _ _ _ ↦ Real.exp_le_exp.mpr)]
    refine setLIntegral_congr_fun measurableSet_Iio fun z (hz : z < 0) ↦ ?_
    have hexp := Real.exp_pos z; have h1 := sub_pos.mpr (Real.exp_lt_one_iff.mpr hz)
    rw [← ENNReal.ofReal_mul hexp.le, Real.mul_rpow (Real.rpow_nonneg h1.le _)
      (Real.exp_pos _).le, ← Real.rpow_mul h1.le, mul_comm η z, Real.exp_mul,
      ← Real.rpow_mul hexp.le, show Real.exp z ^ (η * q) = Real.exp z * Real.exp z ^ (η * q - 1)
        by rw [mul_comm (Real.exp z), ← Real.rpow_add_one hexp.ne']; congr 1; ring]
    congr 1; ring]
  let M₁ := max ((1 / 3 : ℝ) ^ (γ * q)) (1 ^ (γ * q)); have hM₁ : 0 < M₁ := by positivity
  let M₂ := max ((1 / 3 : ℝ) ^ (η * q - 1)) (1 ^ (η * q - 1))
  have hM₂ : 0 < M₂ := lt_max_of_lt_left (by positivity)
  have h1 : ∫⁻ w in Ioo (0 : ℝ) (2 / 3),
      ENNReal.ofReal ((1 - w) ^ (γ * q) * w ^ (η * q - 1)) < ⊤ :=
    (setLIntegral_mono' (g := fun w ↦ ENNReal.ofReal M₁ * ENNReal.ofReal (w ^ (η * q - 1)))
      measurableSet_Ioo fun w hw ↦ by
        rw [← ENNReal.ofReal_mul hM₁.le]; exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (rpow_max_of_Ioo (by norm_num) (by linarith [hw.2])
            (by linarith [hw.1])) (Real.rpow_nonneg hw.1.le _))).trans_lt (by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, TauCeti.lintegral_ofReal_rpow_Ioo
        (by linarith [mul_pos hη hq]) (by norm_num)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have href : ∫⁻ w in Ioo (1 / 3 : ℝ) 1, ENNReal.ofReal ((1 - w) ^ (γ * q)) =
      ∫⁻ t in Ioo (0 : ℝ) (2 / 3), ENNReal.ofReal (t ^ (γ * q)) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    conv_rhs => rw [← lintegral_sub_left_eq_self _ (1 : ℝ)]
    refine lintegral_congr fun w ↦ ?_; by_cases hw : w ∈ Ioo (1 / 3 : ℝ) 1
    · rw [indicator_of_mem hw, indicator_of_mem
        (show 1 - w ∈ Ioo (0 : ℝ) (2 / 3) from ⟨by linarith [hw.2], by linarith [hw.1]⟩)]
    · rw [indicator_of_notMem hw, indicator_of_notMem (show 1 - w ∉ Ioo (0 : ℝ) (2 / 3) from
        fun h ↦ hw ⟨by linarith [h.2], by linarith [h.1]⟩)]
  have h2 : ∫⁻ w in Ioo (1 / 3 : ℝ) 1,
      ENNReal.ofReal ((1 - w) ^ (γ * q) * w ^ (η * q - 1)) < ⊤ :=
    (setLIntegral_mono' (g := fun w ↦ ENNReal.ofReal M₂ * ENNReal.ofReal ((1 - w) ^ (γ * q)))
      measurableSet_Ioo fun w hw ↦ by
        rw [← ENNReal.ofReal_mul hM₂.le]; refine ENNReal.ofReal_le_ofReal ?_; rw [mul_comm M₂]
        exact mul_le_mul_of_nonneg_left (rpow_max_of_Ioo (by norm_num) hw.1.le hw.2.le)
          (Real.rpow_nonneg (by linarith [hw.2]) _)).trans_lt (by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, href,
        TauCeti.lintegral_ofReal_rpow_Ioo hγq (by norm_num)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  exact (lintegral_mono_set fun w hw ↦ (le_or_gt w (1 / 2)).elim
    (fun h ↦ Or.inl ⟨hw.1, by linarith⟩) (fun h ↦ Or.inr ⟨by linarith, hw.2⟩)).trans_lt
    ((lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨h1, h2⟩))

private lemma schurTest_exp_kernel {p r γ η : ℝ} (hp1 : 1 ≤ p) (hpr : p ≤ r)
    (hη : 0 < η) (hγq : -1 < γ * (1 - (1 / p - 1 / r))⁻¹) :
    ∃ K_s : ℝ, 0 < K_s ∧ ∀ {G_mul : ℝ → ℝ≥0∞}, AEMeasurable G_mul volume →
      (∫⁻ x : ℝ, (∫⁻ y in Ioi x,
        ENNReal.ofReal ((1 - Real.exp (x - y)) ^ γ * Real.exp (η * (x - y))) * G_mul y) ^ r) ^
        (1 / r) ≤ ENNReal.ofReal K_s * (∫⁻ y : ℝ, G_mul y ^ p) ^ (1 / p) := by
  have hp_pos := zero_lt_one.trans_le hp1; have hr_pos := hp_pos.trans_le hpr
  set q_ker := (1 - (1 / p - 1 / r))⁻¹
  have hq_pos : 0 < q_ker := inv_pos.mpr (by
    have := div_le_one_of_le₀ hp1 hp_pos.le; have := one_div_pos.mpr hr_pos; linarith)
  let ψ : ℝ → ℝ≥0∞ := fun z ↦
    if z < 0 then ENNReal.ofReal ((1 - Real.exp z) ^ γ * Real.exp (η * z)) else 0
  let A_int :=
    ∫⁻ z in Iio (0 : ℝ), ENNReal.ofReal (((1 - Real.exp z) ^ γ * Real.exp (η * z)) ^ q_ker)
  have hA_lt : A_int < ⊤ := exp_sub_kernel_lintegral_lt_top hη hq_pos hγq
  let K_r := A_int.toReal ^ (r * (1 - p⁻¹)) * A_int.toReal + 1
  refine ⟨K_r ^ (1 / r), Real.rpow_pos_of_pos (by dsimp only [K_r]; positivity) _,
    fun {G_mul} hG_meas ↦ ?_⟩
  let k_op : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ ψ (x - y)
  have hk_meas : AEMeasurable (Function.uncurry k_op) (volume.prod volume) :=
    (Measurable.ite (measurableSet_lt (measurable_fst.sub measurable_snd) measurable_const)
      ((((measurable_const.sub (Real.continuous_exp.measurable.comp
        (measurable_fst.sub measurable_snd))).pow_const γ).mul
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_fst.sub measurable_snd)))).ennreal_ofReal)
      measurable_const).aemeasurable
  have hA_eq : ∫⁻ z : ℝ, ψ z ^ q_ker = A_int := by
    dsimp only [A_int]; rw [← lintegral_indicator measurableSet_Iio]
    refine lintegral_congr fun z ↦ ?_; by_cases hz : z < 0 <;> simp only [ψ, hz, ↓reduceIte]
    · rw [indicator_of_mem hz, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg
        (sub_nonneg.mpr (Real.exp_lt_one_iff.mpr hz).le) _) (Real.exp_pos _).le) hq_pos.le]
    · rw [indicator_of_notMem hz, ENNReal.zero_rpow_of_pos hq_pos]
  have hinv_eq : p⁻¹ + q_ker⁻¹ = 1 + r⁻¹ := by
    dsimp only [q_ker]; rw [inv_inv, one_div, one_div]; ring
  have hsch := TauCeti.lintegral_rpow_lintegral_mul_le_of_inv_add_inv_eq hk_meas hG_meas hp1 hpr
    hinv_eq (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [k_op]; rw [lintegral_sub_left_eq_self (fun z ↦ ψ z ^ q_ker) x, hA_eq])
    (Filter.Eventually.of_forall fun y ↦ by
      dsimp only [k_op]; rw [lintegral_sub_right_eq_self (fun z ↦ ψ z ^ q_ker) y, hA_eq])
  have h_eq (x : ℝ) : (∫⁻ y : ℝ, k_op x y * G_mul y) = ∫⁻ y in Ioi x,
      ENNReal.ofReal ((1 - Real.exp (x - y)) ^ γ * Real.exp (η * (x - y))) * G_mul y := by
    rw [← lintegral_indicator measurableSet_Ioi]
    exact lintegral_congr fun y ↦ by by_cases hxy : x < y <;> simp [k_op, ψ, sub_neg, hxy]
  simp_rw [h_eq] at hsch
  have hA_le : A_int ^ (r * (1 - p⁻¹)) * A_int ≤ ENNReal.ofReal K_r := by
    rw [← ENNReal.ofReal_toReal hA_lt.ne, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
      (mul_nonneg hr_pos.le (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp1))),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [K_r]; linarith)
  refine (ENNReal.rpow_le_rpow (hsch.trans (mul_le_mul_of_nonneg_right hA_le bot_le))
    (by positivity)).trans_eq (by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_rpow_of_nonneg
        (by dsimp only [K_r]; positivity) (by positivity), ← ENNReal.rpow_mul,
        show r / p * (1 / r) = 1 / p by field_simp [hr_pos.ne']])

private lemma radial_exp_schur_bound (m k : ℕ) {α μ₁ μ₂ ν₁ ν₂ p r γ : ℝ}
    (hp1 : 1 ≤ p) (hp_lt : (α - 1) * p < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) (hpr : p ≤ r)
    (hcond : RadialLpImprovingCond m k α μ₁ μ₂ ν₁ ν₂ p r)
    (hγq : -1 < γ * (1 - (1 / p - 1 / r))⁻¹) :
    ∃ K_u : ℝ, 0 < K_u ∧ ∀ {G_add : ℝ → ℝ≥0∞}, Measurable G_add →
      (∫⁻ u in Ioi (0 : ℝ), (∫⁻ v in Ioi u, ENNReal.ofReal ((1 - u / v) ^ γ * v ^ (α / 2 - 1) *
        radAddWeight m k α μ₁ μ₂ ν₁ ν₂ p r u v) * G_add v) ^ r) ^ (1 / r) ≤
        ENNReal.ofReal K_u * (∫⁻ v in Ioi (0 : ℝ), G_add v ^ p) ^ (1 / p) := by
  have hp_pos := zero_lt_one.trans_le hp1; have hr_pos := hp_pos.trans_le hpr
  obtain ⟨C₀, η, hC₀_pos, hη_pos, hker_bd⟩ :=
    exists_eta_weight_kernel_bound m k hp_pos hr_pos hp_lt hcond
  obtain ⟨K_s, hKs_pos, hK_bd⟩ := schurTest_exp_kernel (γ := γ) hp1 hpr hη_pos hγq
  refine ⟨C₀ * K_s, mul_pos hC₀_pos hKs_pos, fun {G_add} hG_add ↦ ?_⟩
  let G_mul : ℝ → ℝ≥0∞ := fun y ↦ G_add (Real.exp y) * ENNReal.ofReal (Real.exp y ^ (1 / p))
  have hG_mul_meas : AEMeasurable G_mul volume :=
    ((hG_add.comp Real.continuous_exp.measurable).mul
      ((Real.continuous_exp.measurable.pow_const (1 / p)).ennreal_ofReal)).aemeasurable
  have hGp : ∫⁻ y : ℝ, G_mul y ^ p = ∫⁻ v in Ioi (0 : ℝ), G_add v ^ p := by
    rw [lintegral_Ioi_zero_eq_lintegral_exp]
    refine lintegral_congr fun y ↦ ?_; dsimp only [G_mul]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ENNReal.ofReal_rpow_of_nonneg
      (Real.rpow_nonneg (Real.exp_pos _).le _) hp_pos.le, ← Real.rpow_mul (Real.exp_pos _).le,
      one_div_mul_cancel hp_pos.ne', Real.rpow_one, mul_comm]
  have h_op : ∫⁻ u in Ioi (0 : ℝ), (∫⁻ v in Ioi u, ENNReal.ofReal ((1 - u / v) ^ γ *
          v ^ (α / 2 - 1) * radAddWeight m k α μ₁ μ₂ ν₁ ν₂ p r u v) * G_add v) ^ r ≤
      (ENNReal.ofReal C₀) ^ r * ∫⁻ x : ℝ, (∫⁻ y in Ioi x,
        ENNReal.ofReal ((1 - Real.exp (x - y)) ^ γ * Real.exp (η * (x - y))) * G_mul y) ^ r := by
    rw [lintegral_Ioi_zero_eq_lintegral_exp, ← lintegral_const_mul' _ _
      (ENNReal.rpow_lt_top_of_nonneg hr_pos.le ENNReal.ofReal_ne_top).ne]
    refine lintegral_mono fun x ↦ ?_; have hx_pos := Real.exp_pos x
    rw [lintegral_Ioi_exp_eq x, show ENNReal.ofReal (Real.exp x) =
        ENNReal.ofReal (Real.exp x ^ (1 / r)) ^ r by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx_pos.le _) hr_pos.le,
        ← Real.rpow_mul hx_pos.le, one_div_mul_cancel hr_pos.ne', Real.rpow_one],
      ← ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le]
    refine ENNReal.rpow_le_rpow ?_ hr_pos.le
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun y (hy : x < y) ↦ ?_
    have hy_pos := Real.exp_pos y
    have h1xy := sub_pos.mpr (Real.exp_lt_one_iff.mpr (sub_neg.mpr hy))
    have hker := hker_bd hx_pos (Real.exp_lt_exp.mpr hy)
    rw [show (Real.exp x / Real.exp y) ^ η = Real.exp (η * (x - y)) by
      rw [← Real.exp_sub, mul_comm η (x - y), Real.exp_mul]] at hker
    have hpt : Real.exp x ^ (1 / r) * Real.exp y * ((1 - Real.exp x / Real.exp y) ^ γ *
          Real.exp y ^ (α / 2 - 1) * radAddWeight m k α μ₁ μ₂ ν₁ ν₂ p r (Real.exp x)
          (Real.exp y)) ≤
        C₀ * ((1 - Real.exp (x - y)) ^ γ * Real.exp (η * (x - y))) * Real.exp y ^ (1 / p) := by
      refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hker
        (by positivity : 0 ≤ Real.exp y ^ (1 - α / 2 + 1 / p) * Real.exp y ^ (α / 2 - 1)))
        (Real.rpow_nonneg h1xy.le γ)).trans_eq (by
          rw [← Real.rpow_add hy_pos, show 1 - α / 2 + 1 / p + (α / 2 - 1) = 1 / p by ring]
          ring))
      rw [← mul_assoc _ (Real.exp y ^ (1 - α / 2 + 1 / p)), ← radAddWeight_exp_id,
        ← Real.exp_sub]; ring
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx_pos.le _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hx_pos.le _) hy_pos.le)]
    exact (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hpt) bot_le).trans_eq (by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC₀_pos.le]
      dsimp only [G_mul]; ring)
  have hK := hK_bd hG_mul_meas; rw [hGp] at hK
  refine ((ENNReal.rpow_le_rpow h_op (by positivity)).trans_eq (by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one])).trans
    ((mul_le_mul_right hK _).trans_eq (by rw [← mul_assoc, ← ENNReal.ofReal_mul hC₀_pos.le]))

/-! ### 3. Sufficiency: Subcritical (`1 / p - 1 / r < α / 2`) and Critical (`1 < p`) -/

private lemma lpImprovingSufficient_of_subcritical {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ p r : ℝ} (hp1 : 1 ≤ p)
    (hp_lt : (α - 1) * p < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) (hpr : p ≤ r)
    (hcond : RadialLpImprovingCond m k α μ₁ μ₂ ν₁ ν₂ p r) (hsub : 1 / p - 1 / r < α / 2) :
    RadialLpImprovingBound E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p r := by
  have hp_pos := zero_lt_one.trans_le hp1; have hr_pos := hp_pos.trans_le hpr
  have hden : 0 < 1 - (1 / p - 1 / r) := by
    have := div_le_one_of_le₀ hp1 hp_pos.le; have := one_div_pos.mpr hr_pos; linarith
  have hγq : -1 < (α / 2 - 1) * (1 - (1 / p - 1 / r))⁻¹ := by
    rw [← div_eq_mul_inv, lt_div_iff₀ hden]; linarith
  obtain ⟨K_u, hKu_pos, hK_bd⟩ :=
    radial_exp_schur_bound m k hp1 hp_lt hpr hcond (γ := α / 2 - 1) hγq
  refine radialLpImprovingBound_of_1d_estimate hk1 hk hp_pos hr_pos hKu_pos fun {g₀} hg₀ ↦
    le_trans (ENNReal.rpow_le_rpow (setLIntegral_mono' measurableSet_Ioi fun u (hu : 0 < u) ↦
      ENNReal.rpow_le_rpow (setLIntegral_mono' measurableSet_Ioi fun v (hv : u < v) ↦ ?_)
        hr_pos.le) (by positivity)) (hK_bd (radAddProfile_measurable m μ₁ μ₂ p hg₀))
  rw [show radAddKernel m k α μ₁ μ₂ ν₁ ν₂ p r u v = (1 - u / v) ^ (α / 2 - 1) * v ^ (α / 2 - 1) *
      radAddWeight m k α μ₁ μ₂ ν₁ ν₂ p r u v by
    have hv0 := hu.trans hv; dsimp only [radAddKernel]
    rw [show v - u = (1 - u / v) * v by field_simp [hv0.ne'],
      Real.mul_rpow (sub_nonneg.mpr ((div_le_one hv0).mpr hv.le)) hv0.le]]

/-- Sufficiency for radial `L^p_{μ₁, μ₂}(ℍ^{m+1}) → L^r_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))` boundedness
when `α ≥ 2`. -/
theorem lpImprovingSufficient_alpha_ge_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ p r : ℝ} (hα : 2 ≤ α)
    (hp1 : 1 ≤ p) (hp_lt : (α - 1) * p < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) (hpr : p ≤ r)
    (hcond : RadialLpImprovingCond m k α μ₁ μ₂ ν₁ ν₂ p r) :
    RadialLpImprovingBound E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p r :=
  lpImprovingSufficient_of_subcritical hk1 hk hp1 hp_lt hpr hcond (by
    have hp_pos := zero_lt_one.trans_le hp1; have hr_pos := hp_pos.trans_le hpr
    have := div_le_one_of_le₀ hp1 hp_pos.le; have := one_div_pos.mpr hr_pos; linarith)

/-- Subcritical sufficiency (`1 / p - 1 / r < α / 2`) for radial
`L^p_{μ₁, μ₂}(ℍ^{m+1}) → L^r_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))` boundedness (including `p = 1`). -/
theorem lpImprovingSufficient_alpha_lt_two_subcritical {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ p r : ℝ}
    (hp1 : 1 ≤ p) (hp_lt : (α - 1) * p < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) (hpr : p ≤ r)
    (hcond : RadialLpImprovingCond m k α μ₁ μ₂ ν₁ ν₂ p r) (hsub : 1 / p - 1 / r < α / 2) :
    RadialLpImprovingBound E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p r :=
  lpImprovingSufficient_of_subcritical hk1 hk hp1 hp_lt hpr hcond hsub

/-- Critical sufficiency (`1 / p - 1 / r = α / 2`, `1 < p`) for radial
`L^p_{μ₁, μ₂}(ℍ^{m+1}) → L^r_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))` boundedness when `1 ≤ α < 2`. -/
theorem lpImprovingSufficient_alpha_lt_two_critical {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ p r : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2)
    (hp1 : 1 < p) (hp_lt : (α - 1) * p < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) (hpr : p ≤ r)
    (hcond : RadialLpImprovingCond m k α μ₁ μ₂ ν₁ ν₂ p r) (hcrit : 1 / p - 1 / r = α / 2) :
    RadialLpImprovingBound E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p r := by
  have hp_pos := zero_lt_one.trans hp1; have hr_pos := hp_pos.trans_le hpr
  obtain ⟨C₀, η, hC₀_pos, hη_pos, hker_bd⟩ :=
    exists_eta_weight_kernel_bound m k hp_pos hr_pos hp_lt hcond
  let p_nn : ℝ≥0 := ⟨p, hp_pos.le⟩; let r_nn : ℝ≥0 := ⟨r, hr_pos.le⟩
  have hpr_nn : (r_nn : ℝ)⁻¹ = (p_nn : ℝ)⁻¹ - (α / 2) / Module.finrank ℝ ℝ := by
    rw [show (r_nn : ℝ) = r from rfl, show (p_nn : ℝ) = p from rfl, Module.finrank_self,
      Nat.cast_one, div_one, ← one_div, ← one_div]; linarith
  obtain ⟨C_R, hCR⟩ := TauCeti.exists_eLpNorm_rieszPotential_le (E := ℝ) (F := ℝ≥0∞)
    volume (by linarith : 0 < α / 2) (by exact_mod_cast hp1 : (1 : ℝ≥0) < p_nn) hpr_nn
  obtain ⟨K_off, hK_off_pos, hK_off_bd⟩ :=
    radial_exp_schur_bound m k hp1.le hp_lt hpr hcond (γ := (0 : ℝ)) (by norm_num)
  let C_near := C₀ * 2 ^ (1 / r); let C_off := 2 ^ (1 - α / 2) * K_off
  refine radialLpImprovingBound_of_1d_estimate hk1 hk
    (K_u := 2 ^ (1 + 1 / r) * (C_near * (C_R : ℝ) + C_off)) hp_pos hr_pos (by positivity)
    fun {g₀} hg₀ ↦ ?_
  let G_add := radAddProfile m μ₁ μ₂ p g₀; let G_ext := (Ioi (0 : ℝ)).indicator G_add
  have hG_add_meas := radAddProfile_measurable m μ₁ μ₂ p hg₀
  let R_op := TauCeti.rieszPotential volume (α / 2) G_ext
  have hR_aem : AEMeasurable R_op volume := TauCeti.aemeasurable_rieszPotential
    (by simpa only [eNorm_eq_self] using (hG_add_meas.indicator measurableSet_Ioi).aemeasurable)
  let T_off : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (2 ^ (1 - α / 2)) * ∫⁻ v in Ioi u,
    ENNReal.ofReal ((1 - u / v) ^ (0 : ℝ) * v ^ (α / 2 - 1) *
      radAddWeight m k α μ₁ μ₂ ν₁ ν₂ p r u v) * G_add v
  have hpt_split : ∀ u ∈ Ioi (0 : ℝ),
      ∫⁻ v in Ioi u, ENNReal.ofReal (radAddKernel m k α μ₁ μ₂ ν₁ ν₂ p r u v) * G_add v ≤
        ENNReal.ofReal C_near * R_op u + T_off u := fun u (hu : 0 < u) ↦ by
    rw [← Ioc_union_Ioi_eq_Ioi (by linarith : u ≤ 2 * u),
      lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    refine add_le_add ?_ ?_
    · dsimp only [R_op]; rw [TauCeti.rieszPotential_def]
      refine le_trans ?_ (mul_le_mul_right (setLIntegral_le_lintegral (Ioc u (2 * u)) _) _)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioc fun v hv ↦ ?_
      have hv0 := hu.trans hv.1; have hsub := sub_pos.mpr hv.1
      have hW_bd : radAddWeight m k α μ₁ μ₂ ν₁ ν₂ p r u v ≤ C_near := by
        have hvu := Real.rpow_le_rpow (div_pos hv0 hu).le ((div_le_iff₀ hu).mpr hv.2)
          (one_div_pos.mpr hr_pos).le
        have hker1 := (hker_bd hu hv.1).trans (mul_le_of_le_one_right hC₀_pos.le
          (Real.rpow_le_one (div_pos hu hv0).le ((div_le_one hv0).mpr hv.1.le) hη_pos.le))
        refine (le_of_eq ?_).trans ((mul_le_mul hvu hker1 (by positivity)
          (by positivity)).trans_eq (by dsimp only [C_near]; ring))
        dsimp only [radAddWeight]; rw [Real.div_rpow hv0.le hu.le, div_eq_mul_inv (v ^ _),
          show u ^ ((ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / (2 * r) - 1 / r) = (u ^ (1 / r))⁻¹ *
            u ^ ((ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / (2 * r)) by
            rw [← Real.rpow_neg hu.le, ← Real.rpow_add hu]; congr 1; ring,
          show v ^ (1 / p - (μ₁ + ((m + 1 : ℕ) : ℝ)) / (2 * p)) = v ^ (1 / r) *
            v ^ (α / 2 - (μ₁ + ((m + 1 : ℕ) : ℝ)) / (2 * p)) by
            rw [← Real.rpow_add hv0]; congr 1; linarith [hcrit]]; ring
      refine (le_of_eq ?_).trans
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hW_bd) bot_le)
      dsimp only [radAddKernel, G_ext]; rw [ENNReal.ofReal_mul (Real.rpow_nonneg hsub.le _),
        Module.finrank_self, Nat.cast_one, Real.eNorm_eq_ofReal_abs, abs_sub_comm,
        abs_of_pos hsub, ENNReal.ofReal_rpow_of_pos hsub, eNorm_eq_self, indicator_of_mem hv0]
      ring
    · refine (setLIntegral_mono' measurableSet_Ioi fun v (hv : 2 * u < v) ↦ ?_).trans (by
        dsimp only [T_off]; rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono_set (Ioi_subset_Ioi (by linarith)))
      have hv0 : 0 < v := by linarith
      have hsub_le : (v - u) ^ (α / 2 - 1) ≤ 2 ^ (1 - α / 2) * v ^ (α / 2 - 1) := by
        refine (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < v / 2)
          (by linarith : v / 2 ≤ v - u) (by linarith)).trans_eq ?_
        rw [div_eq_mul_inv, Real.mul_rpow hv0.le (by positivity), ← Real.rpow_neg_one 2,
          ← Real.rpow_mul zero_le_two, show (-1 : ℝ) * (α / 2 - 1) = 1 - α / 2 by ring, mul_comm]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; gcongr; rw [Real.rpow_zero, one_mul]
      exact (mul_le_mul_of_nonneg_right hsub_le
        (by dsimp only [radAddWeight]; positivity)).trans_eq (mul_assoc _ _ _)
  have h_pull (μ : Measure ℝ) (c : ℝ) (f : ℝ → ℝ≥0∞) :
      (∫⁻ u, (ENNReal.ofReal c * f u) ^ r ∂μ) ^ (1 / r) =
        ENNReal.ofReal c * (∫⁻ u, f u ^ r ∂μ) ^ (1 / r) := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hr_pos.le
      ENNReal.ofReal_ne_top).ne, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one]
  have hG_lp : eLpNorm G_ext (p_nn : ℝ≥0∞) volume =
      (∫⁻ v in Ioi (0 : ℝ), G_add v ^ p) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.coe_ne_zero.mpr
      (show (0 : ℝ≥0) < p_nn from hp_pos).ne') ENNReal.coe_ne_top
      (hG_add_meas.indicator measurableSet_Ioi).aemeasurable.aestronglyMeasurable,
      ENNReal.coe_toReal]; simp only [eNorm_eq_self]; change (∫⁻ v : ℝ, G_ext v ^ p) ^ (1 / p) = _
    rw [← lintegral_indicator measurableSet_Ioi]
    exact congrArg (· ^ (1 / p)) (lintegral_congr fun v ↦ by
      by_cases hv : 0 < v <;> simp [G_ext, hv, hp_pos])
  have heLp_R : (∫⁻ u in Ioi (0 : ℝ), (ENNReal.ofReal C_near * R_op u) ^ r) ^ (1 / r) ≤
      ENNReal.ofReal (C_near * (C_R : ℝ)) * (∫⁻ v in Ioi (0 : ℝ), G_add v ^ p) ^ (1 / p) := by
    have hR_lp : (∫⁻ u : ℝ, R_op u ^ r) ^ (1 / r) = eLpNorm R_op (r_nn : ℝ≥0∞) volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.coe_ne_zero.mpr
        (show (0 : ℝ≥0) < r_nn from hr_pos).ne') ENNReal.coe_ne_top
        hR_aem.aestronglyMeasurable, ENNReal.coe_toReal]; simp_rw [eNorm_eq_self]; rfl
    refine (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)).trans ?_
    rw [h_pull volume C_near R_op, hR_lp]
    exact (mul_le_mul_right (hCR G_ext) _).trans_eq (by
      rw [hG_lp, ← mul_assoc, ENNReal.coe_nnreal_eq C_R, ← ENNReal.ofReal_mul (by positivity)])
  have hT_off_bd : (∫⁻ u in Ioi (0 : ℝ), T_off u ^ r) ^ (1 / r) ≤
      ENNReal.ofReal C_off * (∫⁻ v in Ioi (0 : ℝ), G_add v ^ p) ^ (1 / p) := by
    dsimp only [T_off]; rw [h_pull _ (2 ^ (1 - α / 2))]
    exact (mul_le_mul_right (hK_off_bd hG_add_meas) _).trans_eq
      (by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)])
  refine ((ENNReal.rpow_le_rpow ((setLIntegral_mono' measurableSet_Ioi fun u hu ↦
    (ENNReal.rpow_le_rpow (hpt_split u hu) hr_pos.le).trans (add_rpow_le_two_rpow_mul
      hr_pos.le _ _)).trans_eq (by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left'
      ((hR_aem.const_mul (ENNReal.ofReal C_near)).pow_const r).restrict]))
    (by positivity)).trans_eq (by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← Real.rpow_mul zero_le_two, mul_one_div_cancel hr_pos.ne', Real.rpow_one])).trans
    ((mul_le_mul_right (add_rpow_le_two_rpow_mul (by positivity) _ _) _).trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul zero_le_two, show (2 : ℝ) * 2 ^ (1 / r) = 2 ^ (1 + 1 / r)
    by rw [Real.rpow_add zero_lt_two, Real.rpow_one]]
  exact (mul_le_mul_right (add_le_add heLp_R hT_off_bd) _).trans_eq (by
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)])

/-- Unified sufficiency for radial `L^p_{μ₁, μ₂}(ℍ^{m+1}) → L^r_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))`
boundedness when `1 ≤ α < 2`, under the sharp gap condition
`(if p = 1 then 1 / p - 1 / r < α / 2 else 1 / p - 1 / r ≤ α / 2)`. -/
theorem lpImprovingSufficient_alpha_lt_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ p r : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2)
    (hp1 : 1 ≤ p) (hp_lt : (α - 1) * p < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) (hpr : p ≤ r)
    (hcond : RadialLpImprovingCond m k α μ₁ μ₂ ν₁ ν₂ p r)
    (hgap : if p = 1 then 1 / p - 1 / r < α / 2 else 1 / p - 1 / r ≤ α / 2) :
    RadialLpImprovingBound E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p r := by
  by_cases hp_eq : p = 1
  · subst hp_eq; exact lpImprovingSufficient_alpha_lt_two_subcritical hk1 hk hp1 hp_lt
      hpr hcond (by simpa using hgap)
  · simp only [hp_eq, ↓reduceIte] at hgap
    rcases lt_or_eq_of_le hgap with hsub | hcrit
    · exact lpImprovingSufficient_alpha_lt_two_subcritical hk1 hk hp1 hp_lt hpr
        hcond hsub
    · exact lpImprovingSufficient_alpha_lt_two_critical hk1 hk hα1 hα2
        (lt_of_le_of_ne hp1 (Ne.symm hp_eq)) hp_lt hpr hcond hcrit

/-! ### 4. Sharp `Iff` Equivalences (Theorem 5.3 and Erratum 2) -/

/-- Full equivalence for radial `L^p_{μ₁, μ₂}(ℍ^{m+1}) → L^r_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))` boundedness
when `α ≥ 2`: boundedness holds if and only if `RadialLpImprovingCond` holds. -/
theorem lpImprovingIff_alpha_ge_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ p r : ℝ} (hα : 2 ≤ α)
    (hp1 : 1 ≤ p) (hp_lt : (α - 1) * p < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) (hpr : p ≤ r) :
    RadialLpImprovingBound E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p r ↔
      RadialLpImprovingCond m k α μ₁ μ₂ ν₁ ν₂ p r :=
  ⟨lpImprovingNecessary hk1 hk hp1 hp_lt hpr,
    lpImprovingSufficient_alpha_ge_two hk1 hk hα hp1 hp_lt hpr⟩

/-- Full equivalence for radial `L^p_{μ₁, μ₂}(ℍ^{m+1}) → L^r_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))` boundedness
when `1 ≤ α < 2`: boundedness holds if and only if `RadialLpImprovingCond` holds together with the
sharp gap condition `(if p = 1 then 1 / p - 1 / r < α / 2 else 1 / p - 1 / r ≤ α / 2)`. -/
theorem lpImprovingIff_alpha_lt_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ p r : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2)
    (hp1 : 1 ≤ p) (hp_lt : (α - 1) * p < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) (hpr : p ≤ r) :
    RadialLpImprovingBound E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p r ↔
      RadialLpImprovingCond m k α μ₁ μ₂ ν₁ ν₂ p r ∧
        (if p = 1 then 1 / p - 1 / r < α / 2 else 1 / p - 1 / r ≤ α / 2) :=
  ⟨fun hbd ↦ ⟨lpImprovingNecessary hk1 hk hp1 hp_lt hpr hbd, by
    have hp_pos := zero_lt_one.trans_le hp1
    have hle := one_div_p_sub_one_div_r_le_of_radialLpImprovingBound hk1 hk hp_pos
      (hp_pos.trans_le hpr) hbd
    split_ifs with hp_eq
    · subst hp_eq; exact (lt_or_eq_of_le hle).resolve_right fun heq ↦
        not_radialLpImprovingBound_of_L1_critical hk1 hk hα2 (by simpa using heq) hbd
    · exact hle⟩,
  fun ⟨hcond, hgap⟩ ↦
    lpImprovingSufficient_alpha_lt_two hk1 hk hα1 hα2 hp1 hp_lt hpr hcond hgap⟩

end Papers.arxiv_2610_39502

end
