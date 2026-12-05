module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyuan Yu, Zhi Chang, Shiwei Lan,
   "Probabilistic Geodesic Flow Matching on Location-Scale Families", arXiv:2609.34613 (v1),
   https://arxiv.org/abs/2609.34613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34613.PoincareSemicircle

/-!
# Poincaré Geodesic Regularity, Optimality, and Scale Bounds

This module formalizes the regularity, joint measurability, constant Fisher–Rao speed, global
variational energy optimality, and uniform upper and lower scale bounds for the unified Fisher–Rao
geodesic in Zeyuan Yu, Zhi Chang, and Shiwei Lan, *Probabilistic Geodesic Flow Matching on
Location-Scale Families* (`arXiv:2609.34613v1`), under standard Lean axioms.

## Main declarations

* `poincareGeodesicLoc_self`, `poincareGeodesicLoc_of_ne`, `poincareGeodesicScale_self`,
  `poincareGeodesicScale_of_ne`, `verticalScale_eq_exp`, `hasDerivAt_verticalScale`: branch
  expansions and vertical geometric scale derivative lemmas.
* `poincareGeodesic_endpoints_and_pos`, `poincareGeodesicScale_pos`,
  `poincareGeodesicScale_antitoneOn_of_center_nonpos`, `contDiff_poincareGeodesic`,
  `hasDerivAt_poincareSemicircle`, `measurable_poincareGeodesic_and_deriv`: endpoint values,
  positivity, center-nonpositive monotonicity, `C^n` smoothness, and joint measurability.
* `fisherRaoFlowEnergy_poincareGeodesic`, `fisherRaoFlowEnergy_ge_fisherRaoDist_sq`,
  `poincareGeodesic_minimizes_fisherRaoFlowEnergy`: constant speed and global variational
  optimality across all `C¹` positive-scale curves.
* `poincareGeodesicScale_ge_min`, `poincareGeodesicScale_ge_of_le_one`,
  `poincareGeodesicScale_le`, `poincareGeodesicScale_le_of_norm_le`: uniform lower and upper
  scale bounds along `[0, 1]`.

## Source correspondence

* `pgFM_arXiv.tex` (`arXiv:2609.34613v1`): Section 4 and Appendix A.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_34613

open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped ENNReal RealInnerProductSpace Topology

/-! ### Vector Geodesic Regularity, Constant Speed, and Variational Optimality -/

section GeodesicOptimality

variable {ι : Type*} [Fintype ι]

/-- Diagonal simplification of `poincareGeodesicLoc` when `μ₁ = μ₀`. -/
theorem poincareGeodesicLoc_self (d : ℕ) (q : ℝ)
    (μ₀ : EuclideanSpace ℝ ι) (σ₀ σ₁ t : ℝ) :
    poincareGeodesicLoc d q μ₀ μ₀ σ₀ σ₁ t = μ₀ := by simp

/-- Off-diagonal evaluation of `poincareGeodesicLoc` when `μ₁ ≠ μ₀`. -/
theorem poincareGeodesicLoc_of_ne (d : ℕ) (q : ℝ) {μ₀ μ₁ : EuclideanSpace ℝ ι}
    (hμ : μ₁ ≠ μ₀) (σ₀ σ₁ t : ℝ) :
    poincareGeodesicLoc d q μ₀ μ₁ σ₀ σ₁ t = poincareSemicircleLoc d q μ₀ μ₁ σ₀ σ₁ t := by
  simp [hμ]

/-- Diagonal simplification of `poincareGeodesicScale` when `μ₁ = μ₀`. -/
theorem poincareGeodesicScale_self (d : ℕ) (q : ℝ)
    (μ₀ : EuclideanSpace ℝ ι) (σ₀ σ₁ t : ℝ) :
    poincareGeodesicScale d q μ₀ μ₀ σ₀ σ₁ t = σ₀ ^ (1 - t) * σ₁ ^ t := by simp

/-- Off-diagonal evaluation of `poincareGeodesicScale` when `μ₁ ≠ μ₀`. -/
theorem poincareGeodesicScale_of_ne (d : ℕ) (q : ℝ) {μ₀ μ₁ : EuclideanSpace ℝ ι}
    (hμ : μ₁ ≠ μ₀) (σ₀ σ₁ t : ℝ) :
    poincareGeodesicScale d q μ₀ μ₁ σ₀ σ₁ t = poincareSemicircleScale d q μ₀ μ₁ σ₀ σ₁ t := by
  simp [hμ]

/-- `poincareSemicircleScale` agrees with the 1D `semicircleScale` at `Δ = ‖μ₁ - μ₀‖`. -/
theorem poincareSemicircleScale_eq_semicircleScale (d : ℕ) (q : ℝ)
    (μ₀ μ₁ : EuclideanSpace ℝ ι) (σ₀ σ₁ t : ℝ) :
    poincareSemicircleScale d q μ₀ μ₁ σ₀ σ₁ t = semicircleScale d q ‖μ₁ - μ₀‖ σ₀ σ₁ t := by
  rw [poincareSemicircleScale_apply, semicircleScale_apply]

/-- Exponential representation `σ₀ ^ (1 - t) * σ₁ ^ t = exp (log σ₀ + log (σ₁ / σ₀) * t)` for
positive scales `σ₀, σ₁`. -/
theorem verticalScale_eq_exp {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (t : ℝ) :
    σ₀ ^ (1 - t) * σ₁ ^ t = Real.exp (Real.log σ₀ + Real.log (σ₁ / σ₀) * t) := by
  rw [Real.rpow_def_of_pos hσ₀, Real.rpow_def_of_pos hσ₁, ← Real.exp_add,
    Real.log_div hσ₁.ne' hσ₀.ne']; congr 1; ring

/-- Time derivative of the geometric scale interpolation `t ↦ σ₀ ^ (1 - t) * σ₁ ^ t`. -/
theorem hasDerivAt_verticalScale {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ σ₀ ^ (1 - s) * σ₁ ^ s)
      (Real.log (σ₁ / σ₀) * (σ₀ ^ (1 - t) * σ₁ ^ t)) t := by
  rw [funext (verticalScale_eq_exp hσ₀ hσ₁), verticalScale_eq_exp hσ₀ hσ₁]
  exact ((((hasDerivAt_id t).const_mul (Real.log (σ₁ / σ₀))).const_add
    (Real.log σ₀)).exp).congr_deriv (by simp only [id_eq]; ring)

/-- Boundary values and strict scale positivity of the unified Fisher–Rao geodesic. -/
theorem poincareGeodesic_endpoints_and_pos {d : ℕ} {q : ℝ}
    (μ₀ μ₁ : EuclideanSpace ℝ ι) {σ₀ σ₁ : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    poincareGeodesicLoc d q μ₀ μ₁ σ₀ σ₁ 0 = μ₀ ∧
      poincareGeodesicLoc d q μ₀ μ₁ σ₀ σ₁ 1 = μ₁ ∧
      poincareGeodesicScale d q μ₀ μ₁ σ₀ σ₁ 0 = σ₀ ∧
      poincareGeodesicScale d q μ₀ μ₁ σ₀ σ₁ 1 = σ₁ ∧
      ∀ t : ℝ, 0 < poincareGeodesicScale d q μ₀ μ₁ σ₀ σ₁ t := by
  rcases eq_or_ne μ₀ μ₁ with rfl | hμ0
  · simp only [poincareGeodesicLoc_self, poincareGeodesicScale_self, sub_zero, Real.rpow_one,
      Real.rpow_zero, mul_one, sub_self, one_mul, true_and]
    exact fun t ↦ mul_pos (Real.rpow_pos_of_pos hσ₀ _) (Real.rpow_pos_of_pos hσ₁ _)
  · have hμ : μ₁ ≠ μ₀ := hμ0.symm; have hΔ : ‖μ₁ - μ₀‖ ≠ 0 := norm_sub_eq_zero_iff.not.mpr hμ
    obtain ⟨hx0, hx1, hs0, hs1, hspos, _⟩ :=
      semicircleProj_and_scale_properties hμc hσc hΔ hσ₀ hσ₁
    simp only [poincareGeodesicLoc_of_ne d q hμ, poincareGeodesicScale_of_ne d q hμ,
      poincareSemicircleLoc_apply, poincareSemicircleScale_eq_semicircleScale,
      hx0, hx1, hs0, hs1, zero_smul, add_zero, smul_inv_smul₀ hΔ, add_sub_cancel, true_and]
    exact hspos

/-- Strict positivity of `poincareGeodesicScale d q μ₀ μ₁ σ₀ σ₁ t` for all `t : ℝ`. -/
theorem poincareGeodesicScale_pos {d : ℕ} {q : ℝ} (μ₀ μ₁ : EuclideanSpace ℝ ι) {σ₀ σ₁ : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (t : ℝ) :
    0 < poincareGeodesicScale d q μ₀ μ₁ σ₀ σ₁ t :=
  (poincareGeodesic_endpoints_and_pos μ₀ μ₁ hμc hσc hσ₀ hσ₁).2.2.2.2 t

/-- When `semicircleCenter d q ‖μ₁ - μ₀‖ σ₀ σ₁ ≤ 0` and `μ₁ ≠ μ₀`, `poincareGeodesicScale` is
antitone on `[0, 1]`. -/
theorem poincareGeodesicScale_antitoneOn_of_center_nonpos {d : ℕ} {q : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ ι} {σ₀ σ₁ : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hμ : μ₁ ≠ μ₀) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
    (hc : semicircleCenter d q ‖μ₁ - μ₀‖ σ₀ σ₁ ≤ 0) :
    AntitoneOn (poincareGeodesicScale d q μ₀ μ₁ σ₀ σ₁) (Icc 0 1) := by
  intro s hs t ht hst
  have hΔ : 0 < ‖μ₁ - μ₀‖ := norm_sub_pos_iff.mpr hμ
  have hlam := geodesicAspectRatio_pos hμc hσc
  have hR := semicircleRadius_pos ‖μ₁ - μ₀‖ σ₁ hμc hσc hσ₀
  have hL := semicircleLogSpeed_neg_of_pos hμc hσc hΔ hσ₀ hσ₁
  have ht0 := tan_half_semicircleTheta0_pos ‖μ₁ - μ₀‖ σ₁ hμc hσc hσ₀
  obtain ⟨hcos0, _⟩ := semicircleRadius_mul_cos_sin_theta0 d q ‖μ₁ - μ₀‖ σ₀ σ₁
  have hθ0 := semicircleTheta0_mem_Ioo ‖μ₁ - μ₀‖ σ₁ hμc hσc hσ₀
  have hθ0_le : semicircleTheta0 d q ‖μ₁ - μ₀‖ σ₀ σ₁ ≤ Real.pi / 2 := by
    by_contra hgt
    have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt (lt_of_not_ge hgt)
      (by linarith [hθ0.2, Real.pi_pos])
    nlinarith [mul_neg_of_pos_of_neg hR hneg, hcos0, hc]
  have hmono_ang : ∀ {a b : ℝ}, a ≤ b →
      semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁ b ≤ semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁ a := by
    intro a b hab; rw [semicircleAngle_apply, semicircleAngle_apply]
    exact mul_le_mul_of_nonneg_left (Real.arctan_mono (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [hab, hL])) ht0.le)) two_pos.le
  have hθs_le : semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁ s ≤ Real.pi / 2 :=
    ((hmono_ang hs.1).trans_eq
      (semicircleAngle_endpoints ‖μ₁ - μ₀‖ hμc hσc hσ₀ hσ₁).1).trans hθ0_le
  have hθt_pos := (semicircleAngle_mem_Ioo ‖μ₁ - μ₀‖ σ₁ t hμc hσc hσ₀).1
  rw [poincareGeodesicScale_of_ne d q hμ, poincareGeodesicScale_of_ne d q hμ,
    poincareSemicircleScale_apply, poincareSemicircleScale_apply]
  exact mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [hθt_pos, Real.pi_pos]) hθs_le (hmono_ang hst)) (div_pos hR hlam).le

/-- Smoothness (`C^n` for every `n`) in `t` of `poincareGeodesicLoc` and `poincareGeodesicScale`. -/
theorem contDiff_poincareGeodesic (d : ℕ) (q : ℝ) (μ₀ μ₁ : EuclideanSpace ℝ ι)
    {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) {n : WithTop ℕ∞} :
    ContDiff ℝ n (poincareGeodesicLoc d q μ₀ μ₁ σ₀ σ₁) ∧
      ContDiff ℝ n (poincareGeodesicScale d q μ₀ μ₁ σ₀ σ₁) := by
  have hθ : ContDiff ℝ n (semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁) := by
    rw [semicircleAngle_def]; exact contDiff_const.mul (Real.contDiff_arctan.comp
      (((contDiff_const.mul contDiff_id).exp).mul contDiff_const))
  have hx : ContDiff ℝ n (semicircleProj d q ‖μ₁ - μ₀‖ σ₀ σ₁) := by
    rw [semicircleProj_def]; exact contDiff_const.add (contDiff_const.mul hθ.cos)
  rcases eq_or_ne μ₀ μ₁ with rfl | hμ0
  · rw [show poincareGeodesicLoc d q μ₀ μ₀ σ₀ σ₁ = fun _ ↦ μ₀ from funext fun _ ↦ by simp,
      show poincareGeodesicScale d q μ₀ μ₀ σ₀ σ₁ =
        fun t ↦ Real.exp (Real.log σ₀ + Real.log (σ₁ / σ₀) * t) from
        funext fun t ↦ (poincareGeodesicScale_self d q μ₀ σ₀ σ₁ t).trans
          (verticalScale_eq_exp hσ₀ hσ₁ t)]
    exact ⟨contDiff_const, (contDiff_const.add (contDiff_const.mul contDiff_id)).exp⟩
  · rw [funext (poincareGeodesicLoc_of_ne d q hμ0.symm σ₀ σ₁),
      funext (poincareGeodesicScale_of_ne d q hμ0.symm σ₀ σ₁),
      poincareSemicircleLoc_def, poincareSemicircleScale_def]
    exact ⟨contDiff_const.add (hx.smul contDiff_const), contDiff_const.mul hθ.sin⟩

/-- Time derivatives of `poincareSemicircleLoc` and `poincareSemicircleScale`. -/
theorem hasDerivAt_poincareSemicircle (d : ℕ) (q : ℝ)
    (μ₀ μ₁ : EuclideanSpace ℝ ι) (σ₀ σ₁ t : ℝ) :
    HasDerivAt (poincareSemicircleLoc d q μ₀ μ₁ σ₀ σ₁)
        ((-semicircleRadius d q ‖μ₁ - μ₀‖ σ₀ σ₁ * semicircleLogSpeed d q ‖μ₁ - μ₀‖ σ₀ σ₁ *
          Real.sin (semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁ t) ^ 2) •
          (‖μ₁ - μ₀‖⁻¹ • (μ₁ - μ₀))) t ∧
      HasDerivAt (poincareSemicircleScale d q μ₀ μ₁ σ₀ σ₁)
        ((semicircleRadius d q ‖μ₁ - μ₀‖ σ₀ σ₁ * semicircleLogSpeed d q ‖μ₁ - μ₀‖ σ₀ σ₁ /
          geodesicAspectRatio d q) * Real.sin (semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁ t) *
          Real.cos (semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁ t)) t :=
  ⟨by rw [poincareSemicircleLoc_def]
      simpa using ((hasDerivAt_semicircleProj d q ‖μ₁ - μ₀‖ σ₀ σ₁ t).smul_const
        (‖μ₁ - μ₀‖⁻¹ • (μ₁ - μ₀))).const_add μ₀,
    by rw [funext (poincareSemicircleScale_eq_semicircleScale d q μ₀ μ₁ σ₀ σ₁)]
       exact hasDerivAt_semicircleScale d q ‖μ₁ - μ₀‖ σ₀ σ₁ t⟩

/-- Joint measurability of `poincareGeodesicLoc`, `poincareGeodesicScale`, and their time
derivatives in `(μ₁, t)`. -/
theorem measurable_poincareGeodesic_and_deriv (d : ℕ) (q : ℝ) (μ₀ : EuclideanSpace ℝ ι)
    {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦ poincareGeodesicLoc d q μ₀ p.1 σ₀ σ₁ p.2) ∧
      Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦ poincareGeodesicScale d q μ₀ p.1 σ₀ σ₁ p.2) ∧
      Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦
        deriv (poincareGeodesicLoc d q μ₀ p.1 σ₀ σ₁) p.2) ∧
      Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦
        deriv (poincareGeodesicScale d q μ₀ p.1 σ₀ σ₁) p.2) := by
  have hatan2 : Measurable (fun p : ℝ × ℝ ↦ Real.arctan2 p.1 p.2) := by
    simp_rw [Real.arctan2_def]; fun_prop
  have hΔm : Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦ ‖p.1 - μ₀‖) := by fun_prop
  have hcm : Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦
      semicircleCenter d q ‖p.1 - μ₀‖ σ₀ σ₁) := by simp_rw [semicircleCenter_apply]; fun_prop
  have hRm : Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦
      semicircleRadius d q ‖p.1 - μ₀‖ σ₀ σ₁) := by
    simp_rw [semicircleRadius_apply]; exact ((hcm.pow_const 2).add measurable_const).sqrt
  have hθ0m : Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦
      semicircleTheta0 d q ‖p.1 - μ₀‖ σ₀ σ₁) := by
    simp_rw [semicircleTheta0_apply]; exact hatan2.comp (measurable_const.prodMk hcm.neg)
  have hθ1m : Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦
      semicircleTheta1 d q ‖p.1 - μ₀‖ σ₀ σ₁) := by
    simp_rw [semicircleTheta1_apply]; exact hatan2.comp (measurable_const.prodMk (hΔm.sub hcm))
  have ht0m : Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦
      Real.tan (semicircleTheta0 d q ‖p.1 - μ₀‖ σ₀ σ₁ / 2)) := by
    simp_rw [Real.tan_eq_sin_div_cos]; exact (hθ0m.div_const 2).sin.div (hθ0m.div_const 2).cos
  have ht1m : Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦
      Real.tan (semicircleTheta1 d q ‖p.1 - μ₀‖ σ₀ σ₁ / 2)) := by
    simp_rw [Real.tan_eq_sin_div_cos]; exact (hθ1m.div_const 2).sin.div (hθ1m.div_const 2).cos
  have hLm : Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦
      semicircleLogSpeed d q ‖p.1 - μ₀‖ σ₀ σ₁) := by
    simp_rw [semicircleLogSpeed_apply]; exact (ht1m.div ht0m).log
  have hθm : Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦
      semicircleAngle d q ‖p.1 - μ₀‖ σ₀ σ₁ p.2) := by
    simp_rw [semicircleAngle_apply]
    exact measurable_const.mul (Real.continuous_arctan.measurable.comp
      (((hLm.mul measurable_snd).exp).mul ht0m))
  have hxm : Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦
      semicircleProj d q ‖p.1 - μ₀‖ σ₀ σ₁ p.2) := by
    simp_rw [semicircleProj_apply]; exact hcm.add (hRm.mul hθm.cos)
  have hdiag : MeasurableSet {p : EuclideanSpace ℝ ι × ℝ | p.1 = μ₀} :=
    (isClosed_eq continuous_fst continuous_const).measurableSet
  have hdloc : (fun p : EuclideanSpace ℝ ι × ℝ ↦
      deriv (poincareGeodesicLoc d q μ₀ p.1 σ₀ σ₁) p.2) = fun p ↦ if p.1 = μ₀ then 0 else
        (-semicircleRadius d q ‖p.1 - μ₀‖ σ₀ σ₁ * semicircleLogSpeed d q ‖p.1 - μ₀‖ σ₀ σ₁ *
          Real.sin (semicircleAngle d q ‖p.1 - μ₀‖ σ₀ σ₁ p.2) ^ 2) •
          (‖p.1 - μ₀‖⁻¹ • (p.1 - μ₀)) := by
    funext p; by_cases hp : p.1 = μ₀
    · rw [hp]; simp [show poincareGeodesicLoc d q μ₀ μ₀ σ₀ σ₁ = fun _ ↦ μ₀ from
        funext fun _ ↦ by simp]
    · simp only [hp, ↓reduceIte, funext (poincareGeodesicLoc_of_ne d q hp σ₀ σ₁),
        (hasDerivAt_poincareSemicircle d q μ₀ p.1 σ₀ σ₁ p.2).1.deriv]
  have hdsc : (fun p : EuclideanSpace ℝ ι × ℝ ↦
      deriv (poincareGeodesicScale d q μ₀ p.1 σ₀ σ₁) p.2) = fun p ↦
        if p.1 = μ₀ then Real.log (σ₁ / σ₀) * (σ₀ ^ (1 - p.2) * σ₁ ^ p.2) else
          (semicircleRadius d q ‖p.1 - μ₀‖ σ₀ σ₁ * semicircleLogSpeed d q ‖p.1 - μ₀‖ σ₀ σ₁ /
            geodesicAspectRatio d q) * Real.sin (semicircleAngle d q ‖p.1 - μ₀‖ σ₀ σ₁ p.2) *
            Real.cos (semicircleAngle d q ‖p.1 - μ₀‖ σ₀ σ₁ p.2) := by
    funext p; by_cases hp : p.1 = μ₀
    · rw [hp]; simp only [↓reduceIte, show poincareGeodesicScale d q μ₀ μ₀ σ₀ σ₁ =
        fun s ↦ σ₀ ^ (1 - s) * σ₁ ^ s from funext fun _ ↦ by simp,
        (hasDerivAt_verticalScale hσ₀ hσ₁ p.2).deriv]
    · simp only [hp, ↓reduceIte, funext (poincareGeodesicScale_of_ne d q hp σ₀ σ₁),
        (hasDerivAt_poincareSemicircle d q μ₀ p.1 σ₀ σ₁ p.2).2.deriv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [poincareGeodesicLoc_apply, poincareSemicircleLoc_apply]
    exact Measurable.piecewise hdiag measurable_const
      (measurable_const.add (hxm.smul ((hΔm.inv).smul (measurable_fst.sub measurable_const))))
  · simp_rw [poincareGeodesicScale_apply, poincareSemicircleScale_apply]
    exact Measurable.piecewise hdiag (by fun_prop) ((hRm.div_const _).mul hθm.sin)
  · rw [hdloc]; exact Measurable.piecewise hdiag measurable_const
      ((((hRm.neg.mul hLm).mul (hθm.sin.pow_const 2))).smul
        ((hΔm.inv).smul (measurable_fst.sub measurable_const)))
  · rw [hdsc]; exact Measurable.piecewise hdiag (by fun_prop)
      ((((hRm.mul hLm).div_const _).mul hθm.sin).mul hθm.cos)

/-- For `μ₁ ≠ μ₀`, `√c_σ * |semicircleLogSpeed|` equals `expPowerFisherRaoDist`. -/
theorem sqrt_fisherScaleConst_mul_abs_semicircleLogSpeed {d : ℕ} {q : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ ι} {σ₀ σ₁ : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hμ : μ₁ ≠ μ₀) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    √(expPowerFisherScaleConst d q) * |semicircleLogSpeed d q ‖μ₁ - μ₀‖ σ₀ σ₁| =
      expPowerFisherRaoDist d q μ₀ σ₀ μ₁ σ₁ := by
  rw [abs_semicircleLogSpeed_eq_arcosh hμc hσc (norm_sub_eq_zero_iff.not.mpr hμ) hσ₀ hσ₁,
    expPowerFisherRaoDist_def]

/-- Constant Fisher–Rao speed `c_σ * L ^ 2 = expPowerFisherRaoDist ^ 2` along the semicircle
geodesic (`μ₁ ≠ μ₀`). -/
theorem expPowerFisherNormSq_poincareSemicircle {d : ℕ} {q : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ ι} {σ₀ σ₁ : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hμ : μ₁ ≠ μ₀) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (t : ℝ) :
    expPowerFisherNormSq d q (poincareSemicircleScale d q μ₀ μ₁ σ₀ σ₁ t)
        (deriv (poincareSemicircleLoc d q μ₀ μ₁ σ₀ σ₁) t,
          deriv (poincareSemicircleScale d q μ₀ μ₁ σ₀ σ₁) t) =
      expPowerFisherScaleConst d q * semicircleLogSpeed d q ‖μ₁ - μ₀‖ σ₀ σ₁ ^ 2 ∧
    expPowerFisherScaleConst d q * semicircleLogSpeed d q ‖μ₁ - μ₀‖ σ₀ σ₁ ^ 2 =
      expPowerFisherRaoDist d q μ₀ σ₀ μ₁ σ₁ ^ 2 := by
  have hΔ : ‖μ₁ - μ₀‖ ≠ 0 := norm_sub_eq_zero_iff.not.mpr hμ
  have hlam := geodesicAspectRatio_pos hμc hσc; have hlam2 := geodesicAspectRatio_sq hμc.le hσc.le
  have hR := semicircleRadius_pos ‖μ₁ - μ₀‖ σ₁ hμc hσc hσ₀
  have hθt := semicircleAngle_mem_Ioo ‖μ₁ - μ₀‖ σ₁ t hμc hσc hσ₀
  have hsin_pos : 0 < Real.sin (semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁ t) :=
    Real.sin_pos_of_pos_of_lt_pi hθt.1 hθt.2
  have he_norm : ‖‖μ₁ - μ₀‖⁻¹ • (μ₁ - μ₀)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hΔ]
  obtain ⟨hdμ, hdσ⟩ := hasDerivAt_poincareSemicircle d q μ₀ μ₁ σ₀ σ₁ t
  refine ⟨?_, by rw [← sqrt_fisherScaleConst_mul_abs_semicircleLogSpeed hμc hσc hμ hσ₀ hσ₁,
      mul_pow, Real.sq_sqrt hσc.le, sq_abs]⟩
  rw [hdμ.deriv, hdσ.deriv, expPowerFisherNormSq_def, poincareSemicircleScale_apply,
    norm_smul, he_norm, mul_one, Real.norm_eq_abs, sq_abs]
  set θ := semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁ t
  set R := semicircleRadius d q ‖μ₁ - μ₀‖ σ₀ σ₁
  set L := semicircleLogSpeed d q ‖μ₁ - μ₀‖ σ₀ σ₁
  have hdiv : expPowerFisherScaleConst d q / geodesicAspectRatio d q ^ 2 =
      expPowerFisherLocConst d q := by rw [hlam2]; field_simp [hμc.ne', hσc.ne']
  have h1 : expPowerFisherLocConst d q * ((-R * L * Real.sin θ ^ 2) ^ 2) +
      expPowerFisherScaleConst d q *
        ((R * L / geodesicAspectRatio d q * Real.sin θ * Real.cos θ) ^ 2) =
      expPowerFisherLocConst d q * R ^ 2 * L ^ 2 * Real.sin θ ^ 2 := by
    calc expPowerFisherLocConst d q * ((-R * L * Real.sin θ ^ 2) ^ 2) +
          expPowerFisherScaleConst d q *
            ((R * L / geodesicAspectRatio d q * Real.sin θ * Real.cos θ) ^ 2)
      _ = R ^ 2 * L ^ 2 * Real.sin θ ^ 2 * (expPowerFisherLocConst d q * Real.sin θ ^ 2 +
            (expPowerFisherScaleConst d q / geodesicAspectRatio d q ^ 2) * Real.cos θ ^ 2) := by
          field_simp [hlam.ne']
      _ = expPowerFisherLocConst d q * R ^ 2 * L ^ 2 * Real.sin θ ^ 2 := by
          rw [hdiv]; linear_combination
            expPowerFisherLocConst d q * R ^ 2 * L ^ 2 * Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq θ
  have hden : (R / geodesicAspectRatio d q * Real.sin θ) ^ 2 =
      (expPowerFisherLocConst d q / expPowerFisherScaleConst d q) * R ^ 2 * Real.sin θ ^ 2 := by
    rw [mul_pow, div_pow, hlam2]; field_simp [hμc.ne', hσc.ne']
  rw [h1, hden]; field_simp [hμc.ne', hσc.ne', hR.ne', hsin_pos.ne']

/-- Exact Fisher–Rao energy along the semicircle geodesic (`μ₁ ≠ μ₀`). -/
theorem fisherRaoFlowEnergy_poincareSemicircle {d : ℕ} {q : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ ι} {σ₀ σ₁ : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hμ : μ₁ ≠ μ₀) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    fisherRaoFlowEnergy d q (poincareSemicircleLoc d q μ₀ μ₁ σ₀ σ₁)
        (poincareSemicircleScale d q μ₀ μ₁ σ₀ σ₁) =
      expPowerFisherScaleConst d q * semicircleLogSpeed d q ‖μ₁ - μ₀‖ σ₀ σ₁ ^ 2 ∧
    fisherRaoFlowEnergy d q (poincareSemicircleLoc d q μ₀ μ₁ σ₀ σ₁)
        (poincareSemicircleScale d q μ₀ μ₁ σ₀ σ₁) =
      expPowerFisherRaoDist d q μ₀ σ₀ μ₁ σ₁ ^ 2 := by
  have henergy : fisherRaoFlowEnergy d q (poincareSemicircleLoc d q μ₀ μ₁ σ₀ σ₁)
      (poincareSemicircleScale d q μ₀ μ₁ σ₀ σ₁) =
      expPowerFisherScaleConst d q * semicircleLogSpeed d q ‖μ₁ - μ₀‖ σ₀ σ₁ ^ 2 := by
    rw [fisherRaoFlowEnergy_apply]
    simp_rw [(expPowerFisherNormSq_poincareSemicircle hμc hσc hμ hσ₀ hσ₁ _).1]
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_mul]
  exact ⟨henergy, henergy.trans (expPowerFisherNormSq_poincareSemicircle hμc hσc hμ hσ₀ hσ₁ 0).2⟩

/-- Exact Fisher–Rao energy along the vertical geometric scale geodesic (`μ₁ = μ₀`). -/
theorem fisherRaoFlowEnergy_vertical {d : ℕ} {q : ℝ}
    (μ₀ : EuclideanSpace ℝ ι) {σ₀ σ₁ : ℝ}
    (hσc : 0 < expPowerFisherScaleConst d q) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    fisherRaoFlowEnergy d q (fun _ : ℝ ↦ μ₀) (fun t : ℝ ↦ σ₀ ^ (1 - t) * σ₁ ^ t) =
      expPowerFisherScaleConst d q * Real.log (σ₁ / σ₀) ^ 2 ∧
    fisherRaoFlowEnergy d q (fun _ : ℝ ↦ μ₀) (fun t : ℝ ↦ σ₀ ^ (1 - t) * σ₁ ^ t) =
      expPowerFisherRaoDist d q μ₀ σ₀ μ₀ σ₁ ^ 2 := by
  have hconst : ∀ t : ℝ, expPowerFisherNormSq d q (σ₀ ^ (1 - t) * σ₁ ^ t)
      (deriv (fun _ : ℝ ↦ μ₀) t, deriv (fun s : ℝ ↦ σ₀ ^ (1 - s) * σ₁ ^ s) t) =
      expPowerFisherScaleConst d q * Real.log (σ₁ / σ₀) ^ 2 := fun t ↦ by
    have hpos := mul_pos (Real.rpow_pos_of_pos hσ₀ (1 - t)) (Real.rpow_pos_of_pos hσ₁ t)
    rw [deriv_const, (hasDerivAt_verticalScale hσ₀ hσ₁ t).deriv, expPowerFisherNormSq_def,
      norm_zero]; field_simp [hpos.ne']; ring
  have henergy : fisherRaoFlowEnergy d q (fun _ : ℝ ↦ μ₀) (fun t : ℝ ↦ σ₀ ^ (1 - t) * σ₁ ^ t) =
      expPowerFisherScaleConst d q * Real.log (σ₁ / σ₀) ^ 2 := by
    rw [fisherRaoFlowEnergy_apply]; simp_rw [hconst]
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_mul]
  have hcosh : Real.cosh |Real.log (σ₁ / σ₀)| =
      1 + (expPowerFisherLocConst d q * ‖μ₀ - μ₀‖ ^ 2 +
        expPowerFisherScaleConst d q * |σ₁ - σ₀| ^ 2) /
        (2 * expPowerFisherScaleConst d q * σ₀ * σ₁) := by
    rw [Real.cosh_abs, Real.cosh_eq, Real.exp_neg, Real.exp_log (div_pos hσ₁ hσ₀),
      sub_self, norm_zero, sq_abs]; field_simp [hσc.ne', hσ₀.ne', hσ₁.ne']; ring
  have hdist : expPowerFisherScaleConst d q * Real.log (σ₁ / σ₀) ^ 2 =
      expPowerFisherRaoDist d q μ₀ σ₀ μ₀ σ₁ ^ 2 := by
    rw [expPowerFisherRaoDist_def, ← hcosh, Real.arcosh_cosh (abs_nonneg _), mul_pow,
      Real.sq_sqrt hσc.le, sq_abs]
  exact ⟨henergy, henergy.trans hdist⟩

/-- Unified constant Fisher–Rao speed and exact energy identity for `(poincareGeodesicLoc,
poincareGeodesicScale)` across all endpoints `μ₀, μ₁` (including `μ₁ = μ₀`). -/
theorem fisherRaoFlowEnergy_poincareGeodesic {d : ℕ} {q : ℝ}
    (μ₀ μ₁ : EuclideanSpace ℝ ι) {σ₀ σ₁ : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    (∀ t : ℝ, expPowerFisherNormSq d q (poincareGeodesicScale d q μ₀ μ₁ σ₀ σ₁ t)
        (deriv (poincareGeodesicLoc d q μ₀ μ₁ σ₀ σ₁) t,
          deriv (poincareGeodesicScale d q μ₀ μ₁ σ₀ σ₁) t) =
      expPowerFisherRaoDist d q μ₀ σ₀ μ₁ σ₁ ^ 2) ∧
    fisherRaoFlowEnergy d q (poincareGeodesicLoc d q μ₀ μ₁ σ₀ σ₁)
        (poincareGeodesicScale d q μ₀ μ₁ σ₀ σ₁) =
      expPowerFisherRaoDist d q μ₀ σ₀ μ₁ σ₁ ^ 2 := by
  rcases eq_or_ne μ₀ μ₁ with rfl | hμ0
  · rw [show poincareGeodesicLoc d q μ₀ μ₀ σ₀ σ₁ = fun _ ↦ μ₀ from funext fun _ ↦ by simp,
      show poincareGeodesicScale d q μ₀ μ₀ σ₀ σ₁ = fun t ↦ σ₀ ^ (1 - t) * σ₁ ^ t from
        funext fun _ ↦ by simp]
    refine ⟨fun t ↦ ?_, (fisherRaoFlowEnergy_vertical μ₀ hσc hσ₀ hσ₁).2⟩
    have hpos := mul_pos (Real.rpow_pos_of_pos hσ₀ (1 - t)) (Real.rpow_pos_of_pos hσ₁ t)
    rw [deriv_const, (hasDerivAt_verticalScale hσ₀ hσ₁ t).deriv, expPowerFisherNormSq_def,
      norm_zero, show (expPowerFisherLocConst d q * 0 ^ 2 + expPowerFisherScaleConst d q *
        (Real.log (σ₁ / σ₀) * (σ₀ ^ (1 - t) * σ₁ ^ t)) ^ 2) / (σ₀ ^ (1 - t) * σ₁ ^ t) ^ 2 =
        expPowerFisherScaleConst d q * Real.log (σ₁ / σ₀) ^ 2 by field_simp [hpos.ne']; ring,
      ← (fisherRaoFlowEnergy_vertical μ₀ hσc hσ₀ hσ₁).1,
      (fisherRaoFlowEnergy_vertical μ₀ hσc hσ₀ hσ₁).2]
  · rw [funext (poincareGeodesicLoc_of_ne d q hμ0.symm σ₀ σ₁),
      funext (poincareGeodesicScale_of_ne d q hμ0.symm σ₀ σ₁)]
    exact ⟨fun t ↦ (expPowerFisherNormSq_poincareSemicircle hμc hσc hμ0.symm hσ₀ hσ₁ t).1.trans
        (expPowerFisherNormSq_poincareSemicircle hμc hσc hμ0.symm hσ₀ hσ₁ t).2,
      (fisherRaoFlowEnergy_poincareSemicircle hμc hσc hμ0.symm hσ₀ hσ₁).2⟩

private lemma arcosh_potential_deriv_sq_le {x v : EuclideanSpace ℝ ι} {y w ε : ℝ}
    (hy : 0 < y) (hε : 0 < ε) :
    (((2 * y * ⟪x, v⟫ + (y ^ 2 - ‖x‖ ^ 2 - 1) * w) / (2 * y ^ 2)) /
        √(((‖x‖ ^ 2 + y ^ 2 + 1) / (2 * y) + ε) ^ 2 - 1)) ^ 2 ≤
      (‖v‖ ^ 2 + w ^ 2) / y ^ 2 := by
  have h1 : |2 * y * ⟪x, v⟫ + (y ^ 2 - ‖x‖ ^ 2 - 1) * w| ≤
      2 * y * ‖x‖ * ‖v‖ + |y ^ 2 - ‖x‖ ^ 2 - 1| * |w| := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_two, abs_of_pos hy, mul_assoc]; gcongr; exact abs_real_inner_le_norm _ _
  have h2 : (2 * y * ‖x‖ * ‖v‖ + |y ^ 2 - ‖x‖ ^ 2 - 1| * |w|) ^ 2 ≤
      ((‖x‖ ^ 2 + y ^ 2 + 1) ^ 2 - (2 * y) ^ 2) * (‖v‖ ^ 2 + w ^ 2) := by
    rw [← show (2 * y * ‖x‖) ^ 2 + (y ^ 2 - ‖x‖ ^ 2 - 1) ^ 2 =
      (‖x‖ ^ 2 + y ^ 2 + 1) ^ 2 - (2 * y) ^ 2 by ring]
    nlinarith [sq_nonneg (2 * y * ‖x‖ * |w| - |y ^ 2 - ‖x‖ ^ 2 - 1| * ‖v‖),
      sq_abs (y ^ 2 - ‖x‖ ^ 2 - 1), sq_abs w]
  have hcs := (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) h1 2).trans h2)
  have hF_ge1 : 1 ≤ (‖x‖ ^ 2 + y ^ 2 + 1) / (2 * y) := by
    rw [one_le_div (by linarith)]; nlinarith [sq_nonneg (y - 1), sq_nonneg ‖x‖]
  have hrad : 0 < ((‖x‖ ^ 2 + y ^ 2 + 1) / (2 * y) + ε) ^ 2 - 1 := by nlinarith [hF_ge1, hε]
  rw [div_pow, Real.sq_sqrt hrad.le, div_le_iff₀ hrad]
  have hbase : ((2 * y * ⟪x, v⟫ + (y ^ 2 - ‖x‖ ^ 2 - 1) * w) / (2 * y ^ 2)) ^ 2 ≤
      ((‖v‖ ^ 2 + w ^ 2) / y ^ 2) * (((‖x‖ ^ 2 + y ^ 2 + 1) / (2 * y)) ^ 2 - 1) := by
    rw [div_pow, div_le_iff₀ (pow_pos (by positivity) 2)]
    have halg : ((‖v‖ ^ 2 + w ^ 2) / y ^ 2) * (((‖x‖ ^ 2 + y ^ 2 + 1) / (2 * y)) ^ 2 - 1) *
        (2 * y ^ 2) ^ 2 = ((‖x‖ ^ 2 + y ^ 2 + 1) ^ 2 - (2 * y) ^ 2) * (‖v‖ ^ 2 + w ^ 2) := by
      field_simp [hy.ne']
    rw [halg]; exact hcs
  exact hbase.trans (mul_le_mul_of_nonneg_left (by nlinarith [hF_ge1, hε]) (by positivity))

/-- Global variational energy lower bound: every `C¹` curve `(μ, σ)` on `[0, 1]` with positive
scale and endpoints `(μ₀, σ₀)` and `(μ₁, σ₁)` has Fisher–Rao energy at least
`expPowerFisherRaoDist d q μ₀ σ₀ μ₁ σ₁ ^ 2`. -/
theorem fisherRaoFlowEnergy_ge_fisherRaoDist_sq {d : ℕ} {q : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ ι} {σ₀ σ₁ : ℝ}
    {μ : ℝ → EuclideanSpace ℝ ι} {σ : ℝ → ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hμ_cd : ContDiffOn ℝ 1 μ (Icc 0 1)) (hσ_cd : ContDiffOn ℝ 1 σ (Icc 0 1))
    (hμ0 : μ 0 = μ₀) (hμ1 : μ 1 = μ₁) (hσ0 : σ 0 = σ₀) (hσ1 : σ 1 = σ₁)
    (hσ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < σ t) :
    expPowerFisherRaoDist d q μ₀ σ₀ μ₁ σ₁ ^ 2 ≤ fisherRaoFlowEnergy d q μ σ := by
  have hσ₀ : 0 < σ₀ := hσ0 ▸ hσ_pos 0 ⟨le_rfl, zero_le_one⟩
  have hσ₁ : 0 < σ₁ := hσ1 ▸ hσ_pos 1 ⟨zero_le_one, le_rfl⟩
  set c := geodesicAspectRatio d q; have hc : 0 < c := geodesicAspectRatio_pos hμc hσc
  have hc2 : c ^ 2 = expPowerFisherScaleConst d q / expPowerFisherLocConst d q :=
    geodesicAspectRatio_sq hμc.le hσc.le
  let x : ℝ → EuclideanSpace ℝ ι := fun t ↦ (c * σ₀)⁻¹ • (μ t - μ₀)
  let y : ℝ → ℝ := fun t ↦ σ t / σ₀
  have hx_cd : ContDiffOn ℝ 1 x (Icc 0 1) := (hμ_cd.sub contDiffOn_const).const_smul (c * σ₀)⁻¹
  have hy_cd : ContDiffOn ℝ 1 y (Icc 0 1) := hσ_cd.div_const σ₀
  have hy_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < y t := fun t ht ↦ div_pos (hσ_pos t ht) hσ₀
  let u : ℝ → EuclideanSpace ℝ ι := derivWithin μ (Icc 0 1)
  let w : ℝ → ℝ := derivWithin σ (Icc 0 1)
  let dx : ℝ → EuclideanSpace ℝ ι := fun t ↦ (c * σ₀)⁻¹ • u t
  let dy : ℝ → ℝ := fun t ↦ w t / σ₀
  have hu_c := hμ_cd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hw_c := hσ_cd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hdx_c : ContinuousOn dx (Icc 0 1) := by
    dsimp only [dx]; exact hu_c.const_smul ((c * σ₀)⁻¹ : ℝ)
  have hdy_c : ContinuousOn dy (Icc 0 1) := hw_c.div_const _
  let F : ℝ → ℝ := fun t ↦ (‖x t‖ ^ 2 + y t ^ 2 + 1) / (2 * y t)
  have hF_ge1 : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ F t := fun t ht ↦ by
    rw [show F t = (‖x t‖ ^ 2 + y t ^ 2 + 1) / (2 * y t) from rfl,
      one_le_div (by linarith [hy_pos t ht])]
    nlinarith [sq_nonneg (y t - 1), sq_nonneg ‖x t‖]
  let E_cont : ℝ → ℝ := fun t ↦ expPowerFisherNormSq d q (σ t) (u t, w t)
  have hE_c : ContinuousOn E_cont (Icc 0 1) := by
    simp_rw [E_cont, expPowerFisherNormSq_def]
    exact (((continuousOn_const.mul (hu_c.norm.pow 2)).add
      (continuousOn_const.mul (hw_c.pow 2))).div (hσ_cd.continuousOn.pow 2)
        fun t ht ↦ pow_ne_zero 2 (hσ_pos t ht).ne')
  have henergy_eq : fisherRaoFlowEnergy d q μ σ = ∫ t in (0 : ℝ)..1, E_cont t := by
    rw [fisherRaoFlowEnergy_apply, intervalIntegral.integral_of_le zero_le_one,
      ← restrict_Ioo_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp only [E_cont, u, w, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  have hbound_eps : ∀ {ε : ℝ}, 0 < ε →
      expPowerFisherScaleConst d q * (Real.arcosh (F 1 + ε) - Real.arcosh (1 + ε)) ^ 2 ≤
        ∫ t in (0 : ℝ)..1, E_cont t := fun {ε} hε ↦ by
    have hF_gt1 : ∀ t ∈ Icc (0 : ℝ) 1, 1 < F t + ε := fun t ht ↦ by linarith [hF_ge1 t ht]
    let F' : ℝ → ℝ := fun t ↦
      (2 * y t * ⟪x t, dx t⟫ + (y t ^ 2 - ‖x t‖ ^ 2 - 1) * dy t) / (2 * y t ^ 2)
    let g : ℝ → ℝ := fun t ↦ Real.arcosh (F t + ε)
    let g' : ℝ → ℝ := fun t ↦ F' t / √((F t + ε) ^ 2 - 1)
    have hFc : ContinuousOn (fun t ↦ F t + ε) (Icc 0 1) :=
      (((((hx_cd.continuousOn.norm.pow 2).add (hy_cd.continuousOn.pow 2)).add
        continuousOn_const).div (continuousOn_const.mul hy_cd.continuousOn) fun t ht ↦
          mul_ne_zero two_ne_zero (hy_pos t ht).ne').add continuousOn_const)
    have hg_c : ContinuousOn g (Icc 0 1) :=
      Real.continuousOn_arcosh.comp hFc fun t ht ↦ (hF_gt1 t ht).le
    have hg'_c : ContinuousOn g' (Icc 0 1) :=
      ((((continuousOn_const.mul hy_cd.continuousOn).mul (hx_cd.continuousOn.inner hdx_c)).add
        ((((hy_cd.continuousOn.pow 2).sub (hx_cd.continuousOn.norm.pow 2)).sub
          continuousOn_const).mul hdy_c)).div
        (continuousOn_const.mul (hy_cd.continuousOn.pow 2)) fun t ht ↦
          mul_ne_zero two_ne_zero (pow_ne_zero 2 (hy_pos t ht).ne')).div
        (((hFc.pow 2).sub continuousOn_const).sqrt) fun t ht ↦
          (Real.sqrt_pos.mpr (by nlinarith [hF_gt1 t ht])).ne'
    have hg_d : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
      have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hμ_d : HasDerivAt μ (u t) t :=
        ((hμ_cd.differentiableOn one_ne_zero t htI).differentiableAt hnhds).hasDerivAt.congr_deriv
          (derivWithin_of_mem_nhds hnhds).symm
      have hσ_d : HasDerivAt σ (w t) t :=
        ((hσ_cd.differentiableOn one_ne_zero t htI).differentiableAt hnhds).hasDerivAt.congr_deriv
          (derivWithin_of_mem_nhds hnhds).symm
      have hdx_d : HasDerivAt x (dx t) t := (hμ_d.sub_const μ₀).const_smul (c * σ₀)⁻¹
      have hdy_d : HasDerivAt y (dy t) t := hσ_d.div_const σ₀
      have hnx : HasDerivAt (fun s ↦ ‖x s‖ ^ 2) (2 * ⟪x t, dx t⟫) t := by
        have h := HasDerivAt.inner ℝ hdx_d hdx_d; simp only [real_inner_self_eq_norm_sq] at h
        exact h.congr_deriv (by rw [real_inner_comm (dx t) (x t)]; ring)
      have hy2 : HasDerivAt (fun s ↦ y s ^ 2) (2 * y t * dy t) t :=
        (hdy_d.pow 2).congr_deriv (by ring)
      have hFd : HasDerivAt (fun s ↦ F s + ε) (F' t) t :=
        ((((hnx.fun_add hy2).add_const 1).div (hdy_d.const_mul 2)
          (mul_ne_zero two_ne_zero (hy_pos t htI).ne')).add_const ε).congr_deriv
          (by have hyt := (hy_pos t htI).ne'; dsimp only [F']; field_simp [hyt]; ring)
      simpa only [g, Function.comp_def] using
        ((Real.hasDerivAt_arcosh (hF_gt1 t htI)).comp t hFd).congr_deriv (by dsimp [g']; ring)
    have hpw : ∀ t ∈ Icc (0 : ℝ) 1, expPowerFisherScaleConst d q * g' t ^ 2 ≤ E_cont t := by
      intro t ht
      have hg'_sq : g' t ^ 2 ≤ (‖dx t‖ ^ 2 + dy t ^ 2) / y t ^ 2 :=
        arcosh_potential_deriv_sq_le (hy_pos t ht) hε
      have hnorm_eq : expPowerFisherScaleConst d q * ((‖dx t‖ ^ 2 + dy t ^ 2) / y t ^ 2) =
          E_cont t := by
        have hσt := (hσ_pos t ht).ne'
        dsimp only [E_cont, y, dx, dy]; rw [expPowerFisherNormSq_def, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos hc hσ₀).le), mul_pow, inv_pow, mul_pow, hc2]
        field_simp [hμc.ne', hσc.ne', hσ₀.ne', hσt]
      exact (mul_le_mul_of_nonneg_left hg'_sq hσc.le).trans_eq hnorm_eq
    have hg'_int : IntervalIntegrable g' volume 0 1 :=
      hg'_c.intervalIntegrable_of_Icc zero_le_one
    have hg'2_int : IntervalIntegrable (fun t ↦ g' t ^ 2) volume 0 1 :=
      (hg'_c.pow 2).intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hg_c hg_d hg'_int
    set m := ∫ t in (0 : ℝ)..1, g' t
    have hcs_int : m ^ 2 ≤ ∫ t in (0 : ℝ)..1, g' t ^ 2 := by
      have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (g' t - m) ^ 2 :=
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
      have hexp : (fun t ↦ (g' t - m) ^ 2) = fun t ↦ (g' t ^ 2 - 2 * m * g' t) + m ^ 2 :=
        funext fun _ ↦ by ring
      rw [hexp, intervalIntegral.integral_add (hg'2_int.sub (hg'_int.const_mul _))
        intervalIntegrable_const, intervalIntegral.integral_sub hg'2_int (hg'_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, one_mul] at hnonneg
      linarith
    have hg0 : g 0 = Real.arcosh (1 + ε) := by
      dsimp only [g, F, x, y]; rw [hμ0, hσ0, sub_self, smul_zero, norm_zero, div_self hσ₀.ne']
      norm_num
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      (hg'2_int.const_mul (expPowerFisherScaleConst d q))
      (hE_c.intervalIntegrable_of_Icc zero_le_one) hpw
    rw [intervalIntegral.integral_const_mul] at hmono
    have hm_eq : m = Real.arcosh (F 1 + ε) - Real.arcosh (1 + ε) := by rw [hftc, hg0]
    rw [← hm_eq]; exact (mul_le_mul_of_nonneg_left hcs_int hσc.le).trans hmono
  have hF1 : F 1 = 1 + (expPowerFisherLocConst d q * ‖μ₁ - μ₀‖ ^ 2 +
      expPowerFisherScaleConst d q * |σ₁ - σ₀| ^ 2) /
      (2 * expPowerFisherScaleConst d q * σ₀ * σ₁) := by
    dsimp only [F, x, y]
    rw [hμ1, hσ1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos hc hσ₀).le),
      mul_pow, inv_pow, mul_pow, hc2, sq_abs]
    field_simp [hμc.ne', hσc.ne', hσ₀.ne', hσ₁.ne']; ring
  have hF1_ge : 1 ≤ F 1 := hF_ge1 1 ⟨zero_le_one, le_rfl⟩
  have hcont_lim : ContinuousOn (fun ε : ℝ ↦ expPowerFisherScaleConst d q *
      (Real.arcosh (F 1 + ε) - Real.arcosh (1 + ε)) ^ 2) (Ici 0) :=
    continuousOn_const.mul (((Real.continuousOn_arcosh.comp
      (continuous_const.add continuous_id').continuousOn
        fun ε hε ↦ show 1 ≤ F 1 + ε by linarith [Set.mem_Ici.mp hε]).sub
      (Real.continuousOn_arcosh.comp (continuous_const.add continuous_id').continuousOn
        fun ε hε ↦ show 1 ≤ 1 + ε by linarith [Set.mem_Ici.mp hε])).pow 2)
  have htend : Tendsto (fun ε : ℝ ↦ expPowerFisherScaleConst d q *
      (Real.arcosh (F 1 + ε) - Real.arcosh (1 + ε)) ^ 2) (𝓝[>] 0)
      (𝓝 (expPowerFisherScaleConst d q * (Real.arcosh (F 1) - Real.arcosh 1) ^ 2)) := by
    simpa using (hcont_lim 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  rw [Real.arcosh_zero, sub_zero] at htend
  have hlim := le_of_tendsto htend (eventually_nhdsWithin_of_forall fun _ hε ↦ hbound_eps hε)
  have hdist_sq : expPowerFisherRaoDist d q μ₀ σ₀ μ₁ σ₁ ^ 2 =
      expPowerFisherScaleConst d q * Real.arcosh (F 1) ^ 2 := by
    rw [expPowerFisherRaoDist_def, mul_pow, Real.sq_sqrt hσc.le, hF1]
  rwa [← hdist_sq, ← henergy_eq] at hlim

/-- Global optimality of `(poincareGeodesicLoc, poincareGeodesicScale)`: it is smooth on `[0, 1]`,
has strictly positive scale and exact boundary values, attains `expPowerFisherRaoDist ^ 2`, and
minimizes `fisherRaoFlowEnergy` across all `C¹` positive-scale curves with the same endpoints. -/
theorem poincareGeodesic_minimizes_fisherRaoFlowEnergy {d : ℕ} {q : ℝ}
    (μ₀ μ₁ : EuclideanSpace ℝ ι) {σ₀ σ₁ : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    ContDiffOn ℝ 1 (poincareGeodesicLoc d q μ₀ μ₁ σ₀ σ₁) (Icc 0 1) ∧
      ContDiffOn ℝ 1 (poincareGeodesicScale d q μ₀ μ₁ σ₀ σ₁) (Icc 0 1) ∧
      poincareGeodesicLoc d q μ₀ μ₁ σ₀ σ₁ 0 = μ₀ ∧
      poincareGeodesicLoc d q μ₀ μ₁ σ₀ σ₁ 1 = μ₁ ∧
      poincareGeodesicScale d q μ₀ μ₁ σ₀ σ₁ 0 = σ₀ ∧
      poincareGeodesicScale d q μ₀ μ₁ σ₀ σ₁ 1 = σ₁ ∧
      (∀ t : ℝ, 0 < poincareGeodesicScale d q μ₀ μ₁ σ₀ σ₁ t) ∧
      fisherRaoFlowEnergy d q (poincareGeodesicLoc d q μ₀ μ₁ σ₀ σ₁)
          (poincareGeodesicScale d q μ₀ μ₁ σ₀ σ₁) =
        expPowerFisherRaoDist d q μ₀ σ₀ μ₁ σ₁ ^ 2 ∧
      ∀ (μ : ℝ → EuclideanSpace ℝ ι) (σ : ℝ → ℝ),
        ContDiffOn ℝ 1 μ (Icc 0 1) → ContDiffOn ℝ 1 σ (Icc 0 1) →
        μ 0 = μ₀ → μ 1 = μ₁ → σ 0 = σ₀ → σ 1 = σ₁ →
        (∀ t ∈ Icc (0 : ℝ) 1, 0 < σ t) →
        fisherRaoFlowEnergy d q (poincareGeodesicLoc d q μ₀ μ₁ σ₀ σ₁)
            (poincareGeodesicScale d q μ₀ μ₁ σ₀ σ₁) ≤
          fisherRaoFlowEnergy d q μ σ := by
  obtain ⟨hcd_l, hcd_s⟩ := contDiff_poincareGeodesic d q μ₀ μ₁ hσ₀ hσ₁ (n := 1)
  obtain ⟨hl0, hl1, hs0, hs1, hpos⟩ := poincareGeodesic_endpoints_and_pos μ₀ μ₁ hμc hσc hσ₀ hσ₁
  have hen := (fisherRaoFlowEnergy_poincareGeodesic μ₀ μ₁ hμc hσc hσ₀ hσ₁).2
  refine ⟨hcd_l.contDiffOn, hcd_s.contDiffOn, hl0, hl1, hs0, hs1, hpos, hen,
    fun μ σ hμd hσd h0l h1l h0s h1s hsp ↦ ?_⟩
  rw [hen]; exact fisherRaoFlowEnergy_ge_fisherRaoDist_sq hμc hσc hμd hσd h0l h1l h0s h1s hsp

/-- Lower scale bound along the Fisher–Rao geodesic: for `t ∈ [0, 1]`,
`min σ₀ σ₁ ≤ poincareGeodesicScale d q μ₀ μ₁ σ₀ σ₁ t`. -/
theorem poincareGeodesicScale_ge_min {d : ℕ} {q : ℝ}
    (μ₀ μ₁ : EuclideanSpace ℝ ι) {σ₀ σ₁ t : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (ht : t ∈ Icc (0 : ℝ) 1) :
    min σ₀ σ₁ ≤ poincareGeodesicScale d q μ₀ μ₁ σ₀ σ₁ t := by
  rcases eq_or_ne μ₁ μ₀ with rfl | hμ
  · rw [poincareGeodesicScale_self]
    set m := min σ₀ σ₁
    have hm_pos : 0 < m := lt_min hσ₀ hσ₁
    calc
      m = m ^ ((1 - t) + t) := by rw [sub_add_cancel, Real.rpow_one]
      _ = m ^ (1 - t) * m ^ t := Real.rpow_add hm_pos (1 - t) t
      _ ≤ σ₀ ^ (1 - t) * σ₁ ^ t := mul_le_mul
        (Real.rpow_le_rpow hm_pos.le (min_le_left _ _) (sub_nonneg.mpr ht.2))
        (Real.rpow_le_rpow hm_pos.le (min_le_right _ _) ht.1)
        (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg hσ₀.le _)
  · rw [poincareGeodesicScale_of_ne d q hμ]
    have hΔ : 0 < ‖μ₁ - μ₀‖ := norm_sub_pos_iff.mpr hμ
    have hlam := geodesicAspectRatio_pos hμc hσc
    have hR := semicircleRadius_pos ‖μ₁ - μ₀‖ σ₁ hμc hσc hσ₀
    have hL := semicircleLogSpeed_neg_of_pos hμc hσc hΔ hσ₀ hσ₁
    have ht0 := tan_half_semicircleTheta0_pos ‖μ₁ - μ₀‖ σ₁ hμc hσc hσ₀
    have hmono_ang : ∀ {a b : ℝ}, a ≤ b →
        semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁ b ≤ semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁ a := by
      intro a b hab; rw [semicircleAngle_apply, semicircleAngle_apply]
      exact mul_le_mul_of_nonneg_left (Real.arctan_mono (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [hab, hL])) ht0.le)) two_pos.le
    obtain ⟨hθ0_eq, hθ1_eq⟩ := semicircleAngle_endpoints ‖μ₁ - μ₀‖ hμc hσc hσ₀ hσ₁
    have hθ_le : semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁ t ≤
        semicircleTheta0 d q ‖μ₁ - μ₀‖ σ₀ σ₁ :=
      (hmono_ang ht.1).trans_eq hθ0_eq
    have hθ_ge : semicircleTheta1 d q ‖μ₁ - μ₀‖ σ₀ σ₁ ≤
        semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁ t :=
      hθ1_eq.symm.trans_le (hmono_ang ht.2)
    have hθ0 := semicircleTheta0_mem_Ioo ‖μ₁ - μ₀‖ σ₁ hμc hσc hσ₀
    have hθ1 := semicircleTheta1_mem_Ioo ‖μ₁ - μ₀‖ σ₀ hμc hσc hσ₁
    obtain ⟨_, _, hs0, hs1, _, _⟩ :=
      semicircleProj_and_scale_properties hμc hσc hΔ.ne' hσ₀ hσ₁
    rw [poincareSemicircleScale_apply]
    rcases le_total (semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁ t) (Real.pi / 2) with hle | hge
    · have hsin : Real.sin (semicircleTheta1 d q ‖μ₁ - μ₀‖ σ₀ σ₁) ≤
          Real.sin (semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁ t) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [hθ1.1, Real.pi_pos]) hle hθ_ge
      calc
        min σ₀ σ₁ ≤ σ₁ := min_le_right _ _
        _ = semicircleScale d q ‖μ₁ - μ₀‖ σ₀ σ₁ 1 := hs1.symm
        _ = (semicircleRadius d q ‖μ₁ - μ₀‖ σ₀ σ₁ / geodesicAspectRatio d q) *
              Real.sin (semicircleTheta1 d q ‖μ₁ - μ₀‖ σ₀ σ₁) := by
            rw [semicircleScale_apply, hθ1_eq]
        _ ≤ (semicircleRadius d q ‖μ₁ - μ₀‖ σ₀ σ₁ / geodesicAspectRatio d q) *
              Real.sin (semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁ t) :=
            mul_le_mul_of_nonneg_left hsin (div_pos hR hlam).le
    · have hsin : Real.sin (semicircleTheta0 d q ‖μ₁ - μ₀‖ σ₀ σ₁) ≤
          Real.sin (semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁ t) := by
        rw [← Real.sin_pi_sub (semicircleTheta0 d q ‖μ₁ - μ₀‖ σ₀ σ₁),
          ← Real.sin_pi_sub (semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁ t)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [hθ0.2, Real.pi_pos]) (by linarith) (by linarith [hθ_le])
      calc
        min σ₀ σ₁ ≤ σ₀ := min_le_left _ _
        _ = semicircleScale d q ‖μ₁ - μ₀‖ σ₀ σ₁ 0 := hs0.symm
        _ = (semicircleRadius d q ‖μ₁ - μ₀‖ σ₀ σ₁ / geodesicAspectRatio d q) *
              Real.sin (semicircleTheta0 d q ‖μ₁ - μ₀‖ σ₀ σ₁) := by
            rw [semicircleScale_apply, hθ0_eq]
        _ ≤ (semicircleRadius d q ‖μ₁ - μ₀‖ σ₀ σ₁ / geodesicAspectRatio d q) *
              Real.sin (semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁ t) :=
            mul_le_mul_of_nonneg_left hsin (div_pos hR hlam).le

/-- Specialization of `poincareGeodesicScale_ge_min` to `(μ₀, σ₀) = (0, 1)` and `σ₁ = σ_min ≤ 1`:
`σ_min ≤ poincareGeodesicScale d q 0 x₁ 1 σ_min t` for all `t ∈ [0, 1]`. -/
theorem poincareGeodesicScale_ge_of_le_one {d : ℕ} {q : ℝ}
    (x₁ : EuclideanSpace ℝ ι) {σ_min t : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hσm : 0 < σ_min) (hσm_le : σ_min ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    σ_min ≤ poincareGeodesicScale d q 0 x₁ 1 σ_min t := by
  simpa [min_eq_right hσm_le] using
    poincareGeodesicScale_ge_min 0 x₁ hμc hσc zero_lt_one hσm ht

/-- Sharp upper scale bound along the conditional Fisher–Rao geodesic starting at `(0, 1)` and
ending at `(x₁, σ_min)` with `0 < σ_min ≤ 1`. -/
theorem poincareGeodesicScale_le {d : ℕ} {q : ℝ}
    (x₁ : EuclideanSpace ℝ ι) {σ_min t : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hσm : 0 < σ_min) (hσm_le : σ_min ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    poincareGeodesicScale d q 0 x₁ 1 σ_min t ≤
      √(1 + expPowerFisherLocConst d q * ‖x₁‖ ^ 2 / (4 * expPowerFisherScaleConst d q)) := by
  have hnonneg :
      0 ≤ expPowerFisherLocConst d q * ‖x₁‖ ^ 2 / (4 * expPowerFisherScaleConst d q) :=
    div_nonneg (mul_nonneg hμc.le (sq_nonneg _)) (by positivity)
  have hone_le : (1 : ℝ) ≤
      √(1 + expPowerFisherLocConst d q * ‖x₁‖ ^ 2 / (4 * expPowerFisherScaleConst d q)) :=
    Real.le_sqrt_of_sq_le (by rw [one_pow]; linarith)
  rcases eq_or_ne x₁ 0 with rfl | hx₁_ne
  · rw [poincareGeodesicScale_self, Real.one_rpow, one_mul]
    exact (Real.rpow_le_one hσm.le hσm_le ht.1).trans hone_le
  · have hsub : ‖x₁ - 0‖ = ‖x₁‖ := by rw [sub_zero]
    by_cases hc : semicircleCenter d q ‖x₁ - 0‖ 1 σ_min ≤ 0
    · have hant := poincareGeodesicScale_antitoneOn_of_center_nonpos
        hμc hσc hx₁_ne zero_lt_one hσm hc
      have hle := hant ⟨le_rfl, zero_le_one⟩ ht ht.1
      have h0 : poincareGeodesicScale d q 0 x₁ 1 σ_min 0 = 1 :=
        (poincareGeodesic_endpoints_and_pos 0 x₁ hμc hσc zero_lt_one hσm).2.2.1
      exact (hle.trans_eq h0).trans hone_le
    · have hc_pos : 0 < semicircleCenter d q ‖x₁‖ 1 σ_min := by
        rw [hsub] at hc; exact lt_of_not_ge hc
      have hΔ : 0 < ‖x₁‖ := norm_pos_iff.mpr hx₁_ne
      have hlam := geodesicAspectRatio_pos hμc hσc
      have hlam2 := geodesicAspectRatio_sq hμc.le hσc.le
      have hR := semicircleRadius_pos ‖x₁‖ σ_min hμc hσc zero_lt_one
      have hsc_le : poincareGeodesicScale d q 0 x₁ 1 σ_min t ≤
          semicircleRadius d q ‖x₁‖ 1 σ_min / geodesicAspectRatio d q := by
        rw [poincareGeodesicScale_of_ne d q hx₁_ne, poincareSemicircleScale_apply, hsub]
        exact mul_le_of_le_one_right (div_pos hR hlam).le (Real.sin_le_one _)
      have hc_le : semicircleCenter d q ‖x₁‖ 1 σ_min ≤ ‖x₁‖ / 2 := by
        rw [semicircleCenter_apply]
        have hsq : σ_min ^ 2 - 1 ^ 2 ≤ 0 := by nlinarith
        have hnum : ‖x₁‖ ^ 2 + geodesicAspectRatio d q ^ 2 * (σ_min ^ 2 - 1 ^ 2) ≤
            ‖x₁‖ ^ 2 := by nlinarith [sq_nonneg (geodesicAspectRatio d q)]
        have h1 : (‖x₁‖ ^ 2 + geodesicAspectRatio d q ^ 2 * (σ_min ^ 2 - 1 ^ 2)) /
            (2 * ‖x₁‖) ≤ ‖x₁‖ ^ 2 / (2 * ‖x₁‖) :=
          div_le_div_of_nonneg_right hnum (by positivity)
        have h2 : ‖x₁‖ ^ 2 / (2 * ‖x₁‖) = ‖x₁‖ / 2 := by field_simp [hΔ.ne']
        linarith [h1, h2]
      have hR_div_eq : semicircleRadius d q ‖x₁‖ 1 σ_min / geodesicAspectRatio d q =
          √(1 + semicircleCenter d q ‖x₁‖ 1 σ_min ^ 2 / geodesicAspectRatio d q ^ 2) := by
        rw [← Real.sqrt_sq (div_pos hR hlam).le, div_pow, semicircleRadius_sq, one_pow,
          mul_one, add_div, div_self (pow_ne_zero 2 hlam.ne'), add_comm]
      have hc2_le : semicircleCenter d q ‖x₁‖ 1 σ_min ^ 2 / geodesicAspectRatio d q ^ 2 ≤
          expPowerFisherLocConst d q * ‖x₁‖ ^ 2 / (4 * expPowerFisherScaleConst d q) := by
        have hsq_le : semicircleCenter d q ‖x₁‖ 1 σ_min ^ 2 ≤ (‖x₁‖ / 2) ^ 2 :=
          pow_le_pow_left₀ hc_pos.le hc_le 2
        have hdiv_le : semicircleCenter d q ‖x₁‖ 1 σ_min ^ 2 / geodesicAspectRatio d q ^ 2 ≤
            (‖x₁‖ / 2) ^ 2 / geodesicAspectRatio d q ^ 2 :=
          div_le_div_of_nonneg_right hsq_le (sq_nonneg _)
        have hrhs : (‖x₁‖ / 2) ^ 2 / geodesicAspectRatio d q ^ 2 =
            expPowerFisherLocConst d q * ‖x₁‖ ^ 2 / (4 * expPowerFisherScaleConst d q) := by
          rw [hlam2]; field_simp [hμc.ne', hσc.ne']; ring
        exact hdiv_le.trans_eq hrhs
      exact hsc_le.trans (hR_div_eq ▸ Real.sqrt_le_sqrt (by linarith))

/-- Upper scale bound along the conditional Fisher–Rao geodesic starting at `(0, 1)` and ending
at `(x₁, σ_min)` with `0 < σ_min ≤ 1` and `‖x₁‖ ≤ M`. -/
theorem poincareGeodesicScale_le_of_norm_le {d : ℕ} {q : ℝ}
    (x₁ : EuclideanSpace ℝ ι) {σ_min M t : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hσm : 0 < σ_min) (hσm_le : σ_min ≤ 1) (hx₁ : ‖x₁‖ ≤ M) (ht : t ∈ Icc (0 : ℝ) 1) :
    poincareGeodesicScale d q 0 x₁ 1 σ_min t ≤
      √(1 + expPowerFisherLocConst d q * M ^ 2 / (4 * expPowerFisherScaleConst d q)) := by
  refine (poincareGeodesicScale_le x₁ hμc hσc hσm hσm_le ht).trans ?_
  gcongr

end GeodesicOptimality

end Papers.arxiv_2609_34613

end

end
