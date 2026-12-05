module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "The $L^2$-Norm of the Cauchy
   transform on circular annuli", arXiv:2602.13734, https://arxiv.org/abs/2602.13734, DOI:
   https://doi.org/10.1112/mtk.70114. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13734.Defs
public import PaperLib.Analysis.ODE.Sturm
public import PaperLib.Analysis.SpecialFunctions.BesselZero

import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian
import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Prüfer Phase Theory, Bessel Sturm–Liouville Eigenfunctions, and Disk Limit

This module develops the Sturm–Liouville and Prüfer polar phase theory for the radial Bessel
boundary-value problems arising in David Kalaj, *"The $L^2$-Norm of the Cauchy transform on
circular annuli"* (`arXiv:2602.13734`).

## Main declarations

* `Papers.«arxiv-2602.13734».exists_isPruferSolOn_of_isSturmLiouvilleSolOn`,
  `Papers.«arxiv-2602.13734».prufer_phase_strictMono_of_q_lt`:
  Prüfer polar reconstruction of nontrivial Sturm–Liouville solutions and strict phase comparison.
* `Papers.«arxiv-2602.13734».mixedBesselProfile`,
  `Papers.«arxiv-2602.13734».isSturmLiouvilleSolOn_mixedBesselProfile`,
  `Papers.«arxiv-2602.13734».isSLEigenvalue_pos`,
  `Papers.«arxiv-2602.13734».isSLEigenvalue_sq_iff_besselMixedDet_eq_zero`:
  the Neumann–Dirichlet Bessel profile and exact determinant characterization (`lem:bessel-m`).
* `Papers.«arxiv-2602.13734».kappaFirst_pos`,
  `Papers.«arxiv-2602.13734».besselMixedDet_kappaFirst`,
  `Papers.«arxiv-2602.13734».kappaFirst_le_of_besselMixedDet_eq_zero`,
  `Papers.«arxiv-2602.13734».mixedBesselProfile_kappaFirst_pos`,
  `Papers.«arxiv-2602.13734».isSLEigenfunction_mixedBesselProfile_kappaFirst`,
  `Papers.«arxiv-2602.13734».firstSLEigenvalue_eq_kappaFirst_sq`,
  `Papers.«arxiv-2602.13734».kappaFirst_scale`:
  ground-state properties, eigenvalue identification, and scaling of $\kappa_{m,1}(r, R)$.
* `Papers.«arxiv-2602.13734».dirichletBesselProfile`,
  `Papers.«arxiv-2602.13734».dirichletBesselRoot_pos`,
  `Papers.«arxiv-2602.13734».besselDirichletDet_dirichletBesselRoot`,
  `Papers.«arxiv-2602.13734».besselDirichletDet_pos_of_lt`,
  `Papers.«arxiv-2602.13734».dirichletBesselRoot_le_of_besselDirichletDet_eq_zero`,
  `Papers.«arxiv-2602.13734».dirichletBesselProfile_root_pos`,
  `Papers.«arxiv-2602.13734».dirichletBesselRoot_scale`,
  `Papers.«arxiv-2602.13734».besselJNatZero_lt_kappaFirst_one`,
  `Papers.«arxiv-2602.13734».tendsto_kappaFirst_one_nhdsGT_zero`,
  `Papers.«arxiv-2602.13734».besselJNatZero_lt_dirichletBesselRoot_one`,
  `Papers.«arxiv-2602.13734».tendsto_dirichletBesselRoot_nhdsGT_zero`:
  Dirichlet Bessel ground state $k_1(r, R)$, strict comparisons $j_{0,1} < \kappa_{1,1}(r, 1)$
  and $j_{0,1} < k_1(r, 1)$, and the unit-disk limits
  $\lim_{r \to 0^+} \kappa_{1,1}(r, 1) = j_{0,1}$ and $\lim_{r \to 0^+} k_1(r, 1) = j_{0,1}$.

## Source correspondence

* `main.tex` (`arXiv:2602.13734`):
  - Section 2 (`\label{eq:SL-m}`, `\label{lem:bessel-m}`, `\label{eq:kappa-m}`,
    `\label{rem:graph-scaling}`): `mixedBesselProfile`,
    `isSLEigenvalue_sq_iff_besselMixedDet_eq_zero`, `firstSLEigenvalue_eq_kappaFirst_sq`,
    `kappaFirst_scale`, `besselJNatZero_lt_kappaFirst_one`, `tendsto_kappaFirst_one_nhdsGT_zero`.
  - Section 3 (`\label{eq:k1def}`, `\label{eq:kEqGeneral}`): `dirichletBesselProfile`,
    `dirichletBesselRoot_pos`, `besselDirichletDet_dirichletBesselRoot`,
    `besselDirichletDet_pos_of_lt`, `dirichletBesselProfile_root_pos`,
    `dirichletBesselRoot_scale`, `besselJNatZero_lt_dirichletBesselRoot_one`,
    `tendsto_dirichletBesselRoot_nhdsGT_zero`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology Real ContDiff

namespace Papers.arxiv_2602_13734

/-! ### Part 1: Prüfer Polar Reconstruction & Strict Monotonicity -/

private def pruferPhase (p q u u₁ : ℝ → ℝ) (a b θ₀ t : ℝ) : ℝ :=
  θ₀ + ∫ s in a..t,
    let x := max a (min b s)
    (u₁ x ^ 2 / p x + q x * u x ^ 2) / (u x ^ 2 + u₁ x ^ 2)

private lemma eq_const_on_Icc_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) : f t = f t₀ := by
  have hn := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (C := 0) (fun _ _ ↦ norm_zero.le) ht₀ ht
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hn

private lemma isPruferSolOn_pruferPhase {p q u u₁ : ℝ → ℝ} {a b r₀ θ₀ : ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (h : ODE.IsSturmLiouvilleSolOn p q u u₁ (Icc a b)) (hr₀ : 0 < r₀)
    (hu₀ : u a = r₀ * Real.sin θ₀) (hu₁₀ : u₁ a = r₀ * Real.cos θ₀) :
    let r := fun t ↦ Real.sqrt (u t ^ 2 + u₁ t ^ 2)
    let θ := pruferPhase p q u u₁ a b θ₀
    ODE.IsPruferSolOn p q r θ (Icc a b) ∧ θ a = θ₀ ∧
      (∀ t ∈ Icc a b, u t = r t * Real.sin (θ t) ∧ u₁ t = r t * Real.cos (θ t)) := by
  dsimp only
  set r : ℝ → ℝ := fun t ↦ Real.sqrt (u t ^ 2 + u₁ t ^ 2)
  set g : ℝ → ℝ := fun s ↦ (u₁ s ^ 2 / p s + q s * u s ^ 2) / (u s ^ 2 + u₁ s ^ 2)
  set gExt : ℝ → ℝ := fun s ↦ g (max a (min b s))
  set θ : ℝ → ℝ := pruferPhase p q u u₁ a b θ₀
  have hsum_a : u a ^ 2 + u₁ a ^ 2 = r₀ ^ 2 := by
    rw [hu₀, hu₁₀]; linear_combination r₀ ^ 2 * Real.sin_sq_add_cos_sq θ₀
  have hsq_pos : ∀ t ∈ Icc a b, 0 < u t ^ 2 + u₁ t ^ 2 := fun t ht ↦
    lt_of_le_of_ne (by positivity) fun h0 ↦ by
      have ha0 := ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn hp hq h ht
        (by nlinarith [sq_nonneg (u t), sq_nonneg (u₁ t)])
        (by nlinarith [sq_nonneg (u t), sq_nonneg (u₁ t)]) a (left_mem_Icc.2 hab)
      rw [ha0.1, ha0.2] at hsum_a; nlinarith
  have hr_pos : ∀ t ∈ Icc a b, 0 < r t := fun t ht ↦ Real.sqrt_pos.2 (hsq_pos t ht)
  have hg_cont : ContinuousOn g (Icc a b) :=
    (((h.continuousOn_right.pow 2).div hp fun t ht ↦ h.ne_zero_weight ht).add
      (hq.mul (h.continuousOn_left.pow 2))).div
      ((h.continuousOn_left.pow 2).add (h.continuousOn_right.pow 2)) fun t ht ↦ (hsq_pos t ht).ne'
  have hgExt_cont : Continuous gExt := hg_cont.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    fun s ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hθ_d : ∀ t ∈ Icc a b, HasDerivWithinAt θ (g t) (Icc a b) t := fun t ht ↦ by
    have hd : HasDerivAt (fun x ↦ θ₀ + ∫ s in a..x, gExt s) (gExt t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable a t)
        (hgExt_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hgExt_cont.continuousAt).const_add θ₀
    have hgt : gExt t = g t := by simp only [gExt, min_eq_right ht.2, max_eq_right ht.1]
    exact hgt ▸ hd.hasDerivWithinAt
  have hr_d : ∀ t ∈ Icc a b,
      HasDerivWithinAt r (u t * u₁ t * ((p t)⁻¹ - q t) / r t) (Icc a b) t := fun t ht ↦ by
    have hsq_d : HasDerivWithinAt (fun s ↦ u s ^ 2 + u₁ s ^ 2)
        (2 * u t * (u₁ t / p t) + 2 * u₁ t * -(q t * u t)) (Icc a b) t := by
      convert ((h.hasDerivWithinAt_left ht).pow 2).add ((h.hasDerivWithinAt_right ht).pow 2) using 1
      ring
    refine ((Real.hasDerivAt_sqrt (hsq_pos t ht).ne').comp_hasDerivWithinAt t hsq_d).congr_deriv ?_
    rw [show Real.sqrt (u t ^ 2 + u₁ t ^ 2) = r t from rfl]
    field_simp [(hr_pos t ht).ne', h.ne_zero_weight ht]; ring
  have hur_d : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s ↦ u s / r s) (u₁ t / r t * g t) (Icc a b) t := fun t ht ↦ by
    have hrt2 : r t ^ 2 = u t ^ 2 + u₁ t ^ 2 := Real.sq_sqrt (hsq_pos t ht).le
    refine ((h.hasDerivWithinAt_left ht).div (hr_d t ht) (hr_pos t ht).ne').congr_deriv ?_
    dsimp only [g]; rw [← hrt2]
    have hr2_ne : r t ^ 2 ≠ 0 := pow_ne_zero 2 (hr_pos t ht).ne'
    field_simp [(hr_pos t ht).ne', hr2_ne, h.ne_zero_weight ht]
    linear_combination u₁ t * hrt2
  have hu₁r_d : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s ↦ u₁ s / r s) (-(u t / r t * g t)) (Icc a b) t := fun t ht ↦ by
    have hrt2 : r t ^ 2 = u t ^ 2 + u₁ t ^ 2 := Real.sq_sqrt (hsq_pos t ht).le
    refine ((h.hasDerivWithinAt_right ht).div (hr_d t ht) (hr_pos t ht).ne').congr_deriv ?_
    dsimp only [g]; rw [← hrt2]
    have hr2_ne : r t ^ 2 ≠ 0 := pow_ne_zero 2 (hr_pos t ht).ne'
    field_simp [(hr_pos t ht).ne', hr2_ne, h.ne_zero_weight ht]
    linear_combination -(q t * u t * p t) * hrt2
  set f₁ : ℝ → ℝ := fun s ↦ u s / r s * Real.cos (θ s) - u₁ s / r s * Real.sin (θ s)
  set f₂ : ℝ → ℝ := fun s ↦ u s / r s * Real.sin (θ s) + u₁ s / r s * Real.cos (θ s)
  have hf₁_d : ∀ t ∈ Icc a b, HasDerivWithinAt f₁ 0 (Icc a b) t := fun t ht ↦
    (((hur_d t ht).mul ((Real.hasDerivAt_cos (θ t)).comp_hasDerivWithinAt t (hθ_d t ht))).sub
      ((hu₁r_d t ht).mul ((Real.hasDerivAt_sin (θ t)).comp_hasDerivWithinAt t (hθ_d t ht)))
    ).congr_deriv (by dsimp only [Function.comp_apply]; ring)
  have hf₂_d : ∀ t ∈ Icc a b, HasDerivWithinAt f₂ 0 (Icc a b) t := fun t ht ↦
    (((hur_d t ht).mul ((Real.hasDerivAt_sin (θ t)).comp_hasDerivWithinAt t (hθ_d t ht))).add
      ((hu₁r_d t ht).mul ((Real.hasDerivAt_cos (θ t)).comp_hasDerivWithinAt t (hθ_d t ht)))
    ).congr_deriv (by dsimp only [Function.comp_apply]; ring)
  have hθa : θ a = θ₀ := by simp [θ, pruferPhase]
  have hra : r a = r₀ := by simp only [r, hsum_a, Real.sqrt_sq hr₀.le]
  have hpolar : ∀ t ∈ Icc a b, u t = r t * Real.sin (θ t) ∧ u₁ t = r t * Real.cos (θ t) := by
    intro t ht
    have h1 : f₁ t = 0 := (eq_const_on_Icc_of_hasDerivWithinAt_zero (left_mem_Icc.2 hab) hf₁_d ht
      ).trans (by simp only [f₁, hra, hθa, hu₀, hu₁₀, mul_div_cancel_left₀ _ hr₀.ne']; ring)
    have h2 : f₂ t = 1 := (eq_const_on_Icc_of_hasDerivWithinAt_zero (left_mem_Icc.2 hab) hf₂_d ht
      ).trans (by
        simp only [f₂, hra, hθa, hu₀, hu₁₀, mul_div_cancel_left₀ _ hr₀.ne']
        linear_combination Real.sin_sq_add_cos_sq θ₀)
    have htrig := Real.sin_sq_add_cos_sq (θ t)
    dsimp only [f₁, f₂] at h1 h2
    refine ⟨((div_eq_iff (hr_pos t ht).ne').1 ?_).trans (mul_comm _ _),
      ((div_eq_iff (hr_pos t ht).ne').1 ?_).trans (mul_comm _ _)⟩
    · linear_combination Real.cos (θ t) * h1 + Real.sin (θ t) * h2 - (u t / r t) * htrig
    · linear_combination -Real.sin (θ t) * h1 + Real.cos (θ t) * h2 - (u₁ t / r t) * htrig
  refine ⟨ODE.isPruferSolOn_iff.2 fun t ht ↦ ⟨h.pos_weight ht, hr_pos t ht, ?_, ?_⟩, hθa, hpolar⟩
  · refine (hθ_d t ht).congr_deriv ?_
    obtain ⟨hu_eq, hu₁_eq⟩ := hpolar t ht
    have hsum : (r t * Real.sin (θ t)) ^ 2 + (r t * Real.cos (θ t)) ^ 2 = r t ^ 2 := by
      linear_combination r t ^ 2 * Real.sin_sq_add_cos_sq (θ t)
    dsimp only [g]; rw [hu_eq, hu₁_eq, hsum]; field_simp [(hr_pos t ht).ne']
  · refine (hr_d t ht).congr_deriv ?_
    obtain ⟨hu_eq, hu₁_eq⟩ := hpolar t ht
    rw [hu_eq, hu₁_eq]; field_simp [(hr_pos t ht).ne']

/-- **Prüfer polar reconstruction** on `[a, b]`: every nontrivial Sturm–Liouville solution
`(u, u₁)` with initial polar data `(r₀, θ₀)` admits a Prüfer polar representation `(r, θ)` on
`Icc a b` with `θ a = θ₀`, `r t = √(u t ^ 2 + u₁ t ^ 2)`, `u t = r t * sin (θ t)`, and
`u₁ t = r t * cos (θ t)`. -/
theorem exists_isPruferSolOn_of_isSturmLiouvilleSolOn {p q u u₁ : ℝ → ℝ} {a b r₀ θ₀ : ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (h : ODE.IsSturmLiouvilleSolOn p q u u₁ (Icc a b)) (hr₀ : 0 < r₀)
    (hu₀ : u a = r₀ * Real.sin θ₀) (hu₁₀ : u₁ a = r₀ * Real.cos θ₀) :
    ∃ r θ : ℝ → ℝ, ODE.IsPruferSolOn p q r θ (Icc a b) ∧ θ a = θ₀ ∧
      (∀ t ∈ Icc a b, r t = Real.sqrt (u t ^ 2 + u₁ t ^ 2)) ∧
      (∀ t ∈ Icc a b, u t = r t * Real.sin (θ t) ∧ u₁ t = r t * Real.cos (θ t)) := by
  have hpruf := isPruferSolOn_pruferPhase hab hp hq h hr₀ hu₀ hu₁₀
  exact ⟨fun t ↦ Real.sqrt (u t ^ 2 + u₁ t ^ 2), pruferPhase p q u u₁ a b θ₀,
    hpruf.1, hpruf.2.1, fun _ _ ↦ rfl, hpruf.2.2⟩

private lemma exists_exp_mul_prufer_phase_sub_monotone {p q₁ q₂ r₁ θ₁ r₂ θ₂ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hq₁ : ContinuousOn q₁ (Icc a b))
    (hq₂ : ContinuousOn q₂ (Icc a b)) (hq : ∀ t ∈ Icc a b, q₁ t ≤ q₂ t)
    (h₁ : ODE.IsPruferSolOn p q₁ r₁ θ₁ (Icc a b))
    (h₂ : ODE.IsPruferSolOn p q₂ r₂ θ₂ (Icc a b)) (hinit : θ₁ a ≤ θ₂ a) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ t ∈ Icc a b, ∃ d : ℝ,
        HasDerivWithinAt (fun s ↦ Real.exp (K * s) * (θ₂ s - θ₁ s)) d (Icc a b) t ∧
          Real.exp (K * t) * ((q₂ t - q₁ t) * Real.sin (θ₂ t) ^ 2) ≤ d) ∧
      MonotoneOn (fun s ↦ Real.exp (K * s) * (θ₂ s - θ₁ s)) (Icc a b) := by
  have hle := h₁.phase_le hp hq₂ (fun _ _ ↦ le_rfl) hq h₂ hinit
  have hc_cont : ContinuousOn (fun t ↦ 2 * |q₁ t - (p t)⁻¹|) (Icc a b) := continuousOn_const.mul
    (continuous_abs.comp_continuousOn (hq₁.sub (hp.inv₀ fun t ht ↦ h₁.ne_zero_weight ht)))
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.2 hab⟩ hc_cont
  set K : ℝ := 2 * |q₁ s₀ - (p s₀)⁻¹|
  have hderiv : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s ↦ Real.exp (K * s) * (θ₂ s - θ₁ s))
        (Real.exp (K * t) *
          (((Real.cos (θ₂ t) ^ 2 / p t + q₂ t * Real.sin (θ₂ t) ^ 2) -
            (Real.cos (θ₁ t) ^ 2 / p t + q₁ t * Real.sin (θ₁ t) ^ 2)) +
            K * (θ₂ t - θ₁ t))) (Icc a b) t := fun t ht ↦
    ((((hasDerivAt_id' t).const_mul K).exp).hasDerivWithinAt.mul
      ((h₂.hasDerivWithinAt_phase ht).sub (h₁.hasDerivWithinAt_phase ht))).congr_deriv
        (by dsimp only [Pi.sub_apply]; ring)
  have hbound : ∀ t ∈ Icc a b,
      Real.exp (K * t) * ((q₂ t - q₁ t) * Real.sin (θ₂ t) ^ 2) ≤
        Real.exp (K * t) *
          (((Real.cos (θ₂ t) ^ 2 / p t + q₂ t * Real.sin (θ₂ t) ^ 2) -
            (Real.cos (θ₁ t) ^ 2 / p t + q₁ t * Real.sin (θ₁ t) ^ 2)) +
            K * (θ₂ t - θ₁ t)) := fun t ht ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hnn : 0 ≤ θ₂ t - θ₁ t := sub_nonneg.2 (hle t ht)
    have hdiff : (Real.cos (θ₂ t) ^ 2 / p t + q₂ t * Real.sin (θ₂ t) ^ 2) -
        (Real.cos (θ₁ t) ^ 2 / p t + q₁ t * Real.sin (θ₁ t) ^ 2) =
        (q₂ t - q₁ t) * Real.sin (θ₂ t) ^ 2 +
          (q₁ t - (p t)⁻¹) * (Real.sin (θ₂ t) ^ 2 - Real.sin (θ₁ t) ^ 2) := by
      have hc₁ : Real.cos (θ₁ t) ^ 2 = 1 - Real.sin (θ₁ t) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (θ₁ t)]
      have hc₂ : Real.cos (θ₂ t) ^ 2 = 1 - Real.sin (θ₂ t) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (θ₂ t)]
      rw [hc₁, hc₂, div_eq_mul_inv, div_eq_mul_inv]; ring
    have hsin_lip : |Real.sin (θ₂ t) ^ 2 - Real.sin (θ₁ t) ^ 2| ≤ 2 * (θ₂ t - θ₁ t) := by
      calc |Real.sin (θ₂ t) ^ 2 - Real.sin (θ₁ t) ^ 2|
          = |Real.sin (θ₂ t) + Real.sin (θ₁ t)| * |Real.sin (θ₂ t) - Real.sin (θ₁ t)| := by
              rw [← abs_mul]; ring_nf
        _ ≤ (|Real.sin (θ₂ t)| + |Real.sin (θ₁ t)|) * |θ₂ t - θ₁ t| :=
              mul_le_mul (abs_add_le _ _) (Real.abs_sin_sub_sin_le _ _)
                (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
        _ ≤ (1 + 1) * (θ₂ t - θ₁ t) := by
              rw [abs_of_nonneg hnn]
              exact mul_le_mul_of_nonneg_right
                (add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)) hnn
        _ = 2 * (θ₂ t - θ₁ t) := by ring
    have hprod : |(q₁ t - (p t)⁻¹) * (Real.sin (θ₂ t) ^ 2 - Real.sin (θ₁ t) ^ 2)| ≤
        K * (θ₂ t - θ₁ t) := by
      rw [abs_mul]
      calc |q₁ t - (p t)⁻¹| * |Real.sin (θ₂ t) ^ 2 - Real.sin (θ₁ t) ^ 2|
          ≤ (2 * |q₁ t - (p t)⁻¹|) * (θ₂ t - θ₁ t) := by
              linarith [mul_le_mul_of_nonneg_left hsin_lip (abs_nonneg (q₁ t - (p t)⁻¹))]
        _ ≤ K * (θ₂ t - θ₁ t) := mul_le_mul_of_nonneg_right (hs₀ ht) hnn
    linarith [neg_abs_le ((q₁ t - (p t)⁻¹) * (Real.sin (θ₂ t) ^ 2 - Real.sin (θ₁ t) ^ 2))]
  refine ⟨K, by positivity, fun t ht ↦ ⟨_, hderiv t ht, hbound t ht⟩,
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht ↦ (hderiv t ht).continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_⟩
  have ht' : t ∈ Icc a b := interior_subset ht
  exact (mul_nonneg (Real.exp_pos _).le (mul_nonneg (sub_nonneg.2 (hq t ht')) (sq_nonneg _))).trans
    (hbound t ht')

/-- **Strict Prüfer phase comparison** under strict potential inequality `q₁ < q₂` on `[a, b]`:
if `a < b` and `θ₁ a = θ₂ a`, then `θ₁ b < θ₂ b`. -/
theorem prufer_phase_strictMono_of_q_lt {p q₁ q₂ r₁ θ₁ r₂ θ₂ : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hp : ContinuousOn p (Icc a b)) (hq₁ : ContinuousOn q₁ (Icc a b))
    (hq₂ : ContinuousOn q₂ (Icc a b)) (hq : ∀ t ∈ Icc a b, q₁ t < q₂ t)
    (h₁ : ODE.IsPruferSolOn p q₁ r₁ θ₁ (Icc a b))
    (h₂ : ODE.IsPruferSolOn p q₂ r₂ θ₂ (Icc a b)) (hinit : θ₁ a = θ₂ a) :
    θ₁ b < θ₂ b := by
  obtain ⟨K, _, hd, hmono⟩ := exists_exp_mul_prufer_phase_sub_monotone hab.le hp hq₁ hq₂
    (fun t ht ↦ (hq t ht).le) h₁ h₂ hinit.le
  set Φ : ℝ → ℝ := fun s ↦ Real.exp (K * s) * (θ₂ s - θ₁ s)
  by_contra hnot
  have hΦ_zero : ∀ t ∈ Icc a b, Φ t = 0 := fun t ht ↦
    le_antisymm ((hmono ht (right_mem_Icc.2 hab.le) ht.2).trans
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)))
      ((show Φ a = 0 by simp [Φ, hinit]) ▸ hmono (left_mem_Icc.2 hab.le) ht ht.1)
  have hsin_zero : ∀ t ∈ Ioo a b, Real.sin (θ₂ t) = 0 := fun t ht ↦ by
    obtain ⟨d, hdΦ, hle⟩ := hd t (Ioo_subset_Icc_self ht)
    have hd0 : d = 0 := (hdΦ.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) hΦ_zero))
    rw [hd0] at hle
    exact sq_eq_zero_iff.1 (le_antisymm (nonpos_of_mul_nonpos_right
      (nonpos_of_mul_nonpos_right hle (Real.exp_pos _))
      (sub_pos.2 (hq t (Ioo_subset_Icc_self ht)))) (sq_nonneg _))
  have ht₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  set t₀ : ℝ := (a + b) / 2
  have hph := h₂.hasDerivWithinAt_phase_of_sin_eq_zero (Ioo_subset_Icc_self ht₀)
    (hsin_zero t₀ ht₀)
  have hd1 := (Real.hasDerivAt_sin (θ₂ t₀)).comp t₀ (hph.1.hasDerivAt (Icc_mem_nhds ht₀.1 ht₀.2))
  have hd0 : HasDerivAt (fun s ↦ Real.sin (θ₂ s)) 0 t₀ :=
    (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht₀) hsin_zero)
  have hcos_ne : Real.cos (θ₂ t₀) ≠ 0 := fun hc ↦ by
    have htrig := Real.sin_sq_add_cos_sq (θ₂ t₀)
    rw [hsin_zero t₀ ht₀, hc] at htrig; norm_num at htrig
  exact mul_ne_zero hcos_ne hph.2.ne' (hd1.unique hd0)

private lemma prufer_phase_strictMono_of_init_lt {p q r₁ θ₁ r₂ θ₂ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (h₁ : ODE.IsPruferSolOn p q r₁ θ₁ (Icc a b))
    (h₂ : ODE.IsPruferSolOn p q r₂ θ₂ (Icc a b)) (hinit : θ₁ a < θ₂ a) :
    θ₁ b < θ₂ b := by
  obtain ⟨K, _, _, hmono⟩ := exists_exp_mul_prufer_phase_sub_monotone hab hp hq hq
    (fun _ _ ↦ le_rfl) h₁ h₂ hinit.le
  have hlt := (mul_pos (Real.exp_pos (K * a)) (sub_pos.2 hinit)).trans_le
    (hmono (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab)
  exact sub_pos.1 (pos_of_mul_pos_right hlt (Real.exp_pos _).le)

/-! ### Part 2: Mixed Bessel Profile & `IsSLEigenvalue` Characterization (`lem:bessel-m`) -/

/-- Mixed Neumann–Dirichlet Bessel profile
$F_{m,\kappa}(\rho) = \rho^{-(m-1)}\bigl(J_m(\kappa r) Y_{m-1}(\kappa\rho) -
Y_m(\kappa r) J_{m-1}(\kappa\rho)\bigr)$
solving the Sturm–Liouville ODE (`eq:SL-m`) with $F_{m,\kappa}'(r) = 0$. -/
def mixedBesselProfile (m : ℕ) (r κ ρ : ℝ) : ℝ :=
  ρ ^ (-(m - 1 : ℤ)) *
    (Real.besselJ (m : ℝ) (κ * r) * Real.besselYInt ((m : ℤ) - 1) (κ * ρ) -
      Real.besselYInt (m : ℤ) (κ * r) * Real.besselJ ((m - 1 : ℕ) : ℝ) (κ * ρ))

/-- Unfolding formula for `mixedBesselProfile`. -/
lemma mixedBesselProfile_def (m : ℕ) (r κ ρ : ℝ) :
    mixedBesselProfile m r κ ρ =
      ρ ^ (-(m - 1 : ℤ)) *
        (Real.besselJ (m : ℝ) (κ * r) * Real.besselYInt ((m : ℤ) - 1) (κ * ρ) -
          Real.besselYInt (m : ℤ) (κ * r) * Real.besselJ ((m - 1 : ℕ) : ℝ) (κ * ρ)) := by rfl

/-- Left-endpoint evaluation of `mixedBesselProfile` via Lommel's adjacent-order Wronskian:
`mixedBesselProfile m r κ r = 2 / (π κ r^m)`. -/
theorem mixedBesselProfile_eval_left {m : ℕ} (hm : 1 ≤ m) {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ) :
    mixedBesselProfile m r κ r = 2 / (Real.pi * κ * r ^ m) := by
  rw [mixedBesselProfile_def]
  have hw := Real.besselJ_add_one_mul_besselYInt_sub ((m : ℤ) - 1) (mul_pos hκ hr)
  rw [show ((m : ℤ) - 1) + 1 = (m : ℤ) by omega, Int.cast_natCast,
    show (((m : ℤ) - 1 : ℤ) : ℝ) = ((m - 1 : ℕ) : ℝ) by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, Nat.cast_sub hm, Nat.cast_one]] at hw
  have hdet : Real.besselJ (m : ℝ) (κ * r) * Real.besselYInt ((m : ℤ) - 1) (κ * r) -
      Real.besselYInt (m : ℤ) (κ * r) * Real.besselJ ((m - 1 : ℕ) : ℝ) (κ * r) =
      2 / (Real.pi * (κ * r)) := by linear_combination hw
  have hpow : r ^ (-(m - 1 : ℤ)) = (r ^ (m - 1))⁻¹ := by
    rw [show -((m : ℤ) - 1) = -((m - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  have hrm : r ^ m = r * r ^ (m - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  rw [hdet, hpow, hrm]
  field_simp [Real.pi_ne_zero, hκ.ne', hr.ne', (pow_pos hr (m - 1)).ne']

/-- Right-endpoint evaluation of `mixedBesselProfile` in terms of `besselMixedDet`. -/
theorem mixedBesselProfile_eval_right {m : ℕ} {r R κ : ℝ} :
    mixedBesselProfile m r κ R = R ^ (-(m - 1 : ℤ)) * besselMixedDet m r R κ := by
  rw [mixedBesselProfile_def, besselMixedDet_def]

private lemma contDiffAt_zpow_real {x : ℝ} (hx : x ≠ 0) (k : ℤ) :
    ContDiffAt ℝ ∞ (fun t : ℝ ↦ t ^ k) x := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa only [zpow_natCast, id_eq] using (contDiffAt_id (𝕜 := ℝ)).pow n
  · have h : (fun t : ℝ ↦ t ^ (-(n : ℤ))) = (fun y : ℝ ↦ y ^ n)⁻¹ :=
      funext fun t ↦ by rw [zpow_neg, zpow_natCast]; rfl
    rw [h]
    exact (show ContDiffAt ℝ ∞ (fun y : ℝ ↦ y ^ n) x by
      simpa only [id_eq] using (contDiffAt_id (𝕜 := ℝ)).pow n).inv (pow_ne_zero n hx)

/-- Smoothness (`C^2`) of `mixedBesselProfile m r κ` on `Icc r R` when `0 < r` and `0 < κ`. -/
theorem contDiffOn_mixedBesselProfile {m : ℕ} {r R κ : ℝ} (hr : 0 < r) (hκ : 0 < κ) :
    ContDiffOn ℝ 2 (mixedBesselProfile m r κ) (Icc r R) := by
  refine ContDiffOn.of_le (n := ∞) (fun ρ hρ ↦ ?_) (by norm_num)
  have hρ_pos : 0 < ρ := hr.trans_le hρ.1
  have hlin : ContDiffAt ℝ ∞ (fun t : ℝ ↦ κ * t) ρ := contDiffAt_const.mul contDiffAt_id
  exact ((contDiffAt_zpow_real hρ_pos.ne' _).mul
    ((contDiffAt_const.mul ((Real.contDiffAt_besselYInt _ (mul_pos hκ hρ_pos)).comp ρ hlin)).sub
      (contDiffAt_const.mul
        ((Real.contDiff_besselJ_natCast (m - 1)).contDiffAt.comp ρ hlin)))).contDiffWithinAt

private lemma hasDerivAt_zpow_neg_mul_besselJ {n : ℤ} {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    HasDerivAt (fun t : ℝ ↦ t ^ (-n) * Real.besselJ (n : ℝ) (κ * t))
      (-κ * ρ ^ (-n) * Real.besselJ ((n : ℝ) + 1) (κ * ρ)) ρ := by
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ (-n)) ((-n : ℝ) * ρ ^ (-n - 1)) ρ := by
    simpa using hasDerivAt_zpow (-n) ρ (Or.inl hρ.ne')
  have hJ := (Real.hasDerivAt_besselJ (n : ℝ) (mul_pos hκ hρ)).comp ρ
    (by simpa using (hasDerivAt_id' ρ).const_mul κ)
  refine (hp.mul hJ).congr_deriv ?_
  dsimp only [Function.comp_apply]
  rw [zpow_sub_one₀ hρ.ne']; field_simp [hκ.ne', hρ.ne']; ring

private lemma hasDerivAt_zpow_neg_mul_besselYInt {n : ℤ} {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    HasDerivAt (fun t : ℝ ↦ t ^ (-n) * Real.besselYInt n (κ * t))
      (-κ * ρ ^ (-n) * Real.besselYInt (n + 1) (κ * ρ)) ρ := by
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ (-n)) ((-n : ℝ) * ρ ^ (-n - 1)) ρ := by
    simpa using hasDerivAt_zpow (-n) ρ (Or.inl hρ.ne')
  have hY := (Real.hasDerivAt_besselYInt n (mul_pos hκ hρ)).comp ρ
    (by simpa using (hasDerivAt_id' ρ).const_mul κ)
  refine (hp.mul hY).congr_deriv ?_
  dsimp only [Function.comp_apply]
  rw [zpow_sub_one₀ hρ.ne']; field_simp [hκ.ne', hρ.ne']; ring

private lemma hasDerivAt_pow_mul_besselJ {m : ℕ} (hm : 1 ≤ m) {κ ρ : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) :
    HasDerivAt (fun t : ℝ ↦ t ^ m * Real.besselJ (m : ℝ) (κ * t))
      (κ * ρ ^ m * Real.besselJ ((m - 1 : ℕ) : ℝ) (κ * ρ)) ρ := by
  have hJ_d : HasDerivAt (Real.besselJ (m : ℝ))
      (Real.besselJ ((m - 1 : ℕ) : ℝ) (κ * ρ) -
        (m : ℝ) / (κ * ρ) * Real.besselJ (m : ℝ) (κ * ρ)) (κ * ρ) := by
    refine (Real.hasDerivAt_besselJ_div (m : ℝ) (mul_pos hκ hρ)).congr_deriv ?_
    have hrec := Real.two_mul_self_mul_besselJ (m : ℝ) (κ * ρ)
    rw [show (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hm, Nat.cast_one]] at hrec ⊢
    field_simp [(mul_pos hκ hρ).ne']; linear_combination hrec
  refine ((hasDerivAt_pow m ρ).mul
    (hJ_d.comp ρ (by simpa using (hasDerivAt_id' ρ).const_mul κ))).congr_deriv ?_
  dsimp only [Function.comp_apply]
  have hrm : ρ ^ m = ρ ^ (m - 1) * ρ := by conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  rw [hrm]; field_simp [hκ.ne', hρ.ne']; ring

private lemma hasDerivAt_pow_mul_besselYInt {m : ℕ} (hm : 1 ≤ m) {κ ρ : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) :
    HasDerivAt (fun t : ℝ ↦ t ^ m * Real.besselYInt (m : ℤ) (κ * t))
      (κ * ρ ^ m * Real.besselYInt ((m : ℤ) - 1) (κ * ρ)) ρ := by
  have hY := (Real.hasDerivAt_besselYInt_sub_div (m : ℤ) (mul_pos hκ hρ)).comp ρ
    (by simpa using (hasDerivAt_id' ρ).const_mul κ)
  refine ((hasDerivAt_pow m ρ).mul hY).congr_deriv ?_
  dsimp only [Function.comp_apply]
  have hrm : ρ ^ m = ρ ^ (m - 1) * ρ := by conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  rw [hrm, Int.cast_natCast]; field_simp [hκ.ne', hρ.ne']; ring

private lemma hasDerivAt_mixedBesselProfile {m : ℕ} (hm : 1 ≤ m) {r κ ρ : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) :
    HasDerivAt (mixedBesselProfile m r κ)
      (-κ * ρ ^ (-(m - 1 : ℤ)) *
        (Real.besselJ (m : ℝ) (κ * r) * Real.besselYInt (m : ℤ) (κ * ρ) -
          Real.besselYInt (m : ℤ) (κ * r) * Real.besselJ (m : ℝ) (κ * ρ))) ρ := by
  set n : ℤ := (m : ℤ) - 1
  have hnr : (n : ℝ) = ((m - 1 : ℕ) : ℝ) := by
    dsimp only [n]; rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, Nat.cast_sub hm, Nat.cast_one]
  rw [show mixedBesselProfile m r κ = fun t : ℝ ↦
      Real.besselJ (m : ℝ) (κ * r) * (t ^ (-n) * Real.besselYInt n (κ * t)) -
        Real.besselYInt (m : ℤ) (κ * r) * (t ^ (-n) * Real.besselJ (n : ℝ) (κ * t)) from
    funext fun t ↦ by rw [mixedBesselProfile_def, hnr]; dsimp only [n]; ring]
  refine (((hasDerivAt_zpow_neg_mul_besselYInt (n := n) hκ hρ).const_mul _).sub
    ((hasDerivAt_zpow_neg_mul_besselJ (n := n) hκ hρ).const_mul _)).congr_deriv ?_
  rw [show n + 1 = (m : ℤ) by omega, show (n : ℝ) + 1 = (m : ℝ) by dsimp only [n]; push_cast; ring]
  dsimp only [n]; ring

/-- Homogeneous Neumann boundary condition at the inner radius `r` for `mixedBesselProfile`. -/
theorem hasDerivWithinAt_mixedBesselProfile_left {m : ℕ} (hm : 1 ≤ m) {r R κ : ℝ}
    (hr : 0 < r) (hκ : 0 < κ) :
    HasDerivWithinAt (mixedBesselProfile m r κ) 0 (Icc r R) r :=
  (hasDerivAt_mixedBesselProfile hm hκ hr).hasDerivWithinAt.congr_deriv (by ring)

private lemma mixedBesselProfile_quasiDeriv_eq {m : ℕ} (hm : 1 ≤ m) {r κ ρ : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) :
    ρ ^ (2 * m - 1) * deriv (mixedBesselProfile m r κ) ρ =
      -κ * ρ ^ m *
        (Real.besselJ (m : ℝ) (κ * r) * Real.besselYInt (m : ℤ) (κ * ρ) -
          Real.besselYInt (m : ℤ) (κ * r) * Real.besselJ (m : ℝ) (κ * ρ)) := by
  rw [(hasDerivAt_mixedBesselProfile hm hκ hρ).deriv]
  have hpow : ρ ^ (2 * m - 1) * ρ ^ (-(m - 1 : ℤ)) = ρ ^ m := by
    rw [← zpow_natCast, ← zpow_add₀ hρ.ne',
      show ((2 * m - 1 : ℕ) : ℤ) + -((m : ℤ) - 1) = (m : ℤ) by omega, zpow_natCast]
  linear_combination
    -κ * (Real.besselJ (m : ℝ) (κ * r) * Real.besselYInt (m : ℤ) (κ * ρ) -
      Real.besselYInt (m : ℤ) (κ * r) * Real.besselJ (m : ℝ) (κ * ρ)) * hpow

private lemma hasDerivAt_mixedBesselProfile_quasiDeriv {m : ℕ} (hm : 1 ≤ m) {r κ ρ : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) :
    HasDerivAt (fun t ↦ t ^ (2 * m - 1) * deriv (mixedBesselProfile m r κ) t)
      (-(κ ^ 2 * ρ ^ (2 * m - 1) * mixedBesselProfile m r κ ρ)) ρ := by
  have hev : (fun t ↦ t ^ (2 * m - 1) * deriv (mixedBesselProfile m r κ) t) =ᶠ[𝓝 ρ]
      fun t ↦ -κ * (Real.besselJ (m : ℝ) (κ * r) * (t ^ m * Real.besselYInt (m : ℤ) (κ * t)) -
        Real.besselYInt (m : ℤ) (κ * r) * (t ^ m * Real.besselJ (m : ℝ) (κ * t))) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hρ) fun t ht ↦ by
      dsimp only; rw [mixedBesselProfile_quasiDeriv_eq hm hκ ht]; ring
  have hd := (((hasDerivAt_pow_mul_besselYInt hm hκ hρ).const_mul
    (Real.besselJ (m : ℝ) (κ * r))).sub
    ((hasDerivAt_pow_mul_besselJ hm hκ hρ).const_mul
      (Real.besselYInt (m : ℤ) (κ * r)))).const_mul (-κ)
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [mixedBesselProfile_def]
  have hpow : ρ ^ (2 * m - 1) * ρ ^ (-(m - 1 : ℤ)) = ρ ^ m := by
    rw [← zpow_natCast, ← zpow_add₀ hρ.ne',
      show ((2 * m - 1 : ℕ) : ℤ) + -((m : ℤ) - 1) = (m : ℤ) by omega, zpow_natCast]
  linear_combination
    κ ^ 2 * (Real.besselJ (m : ℝ) (κ * r) * Real.besselYInt ((m : ℤ) - 1) (κ * ρ) -
      Real.besselYInt (m : ℤ) (κ * r) * Real.besselJ ((m - 1 : ℕ) : ℝ) (κ * ρ)) * hpow

/-- `mixedBesselProfile m r κ` solves the weighted Sturm–Liouville system (`eq:SL-m`) on
`Icc r R`. -/
theorem isSturmLiouvilleSolOn_mixedBesselProfile {m : ℕ} (hm : 1 ≤ m) {r R κ : ℝ}
    (hr : 0 < r) (hκ : 0 < κ) :
    ODE.IsSturmLiouvilleSolOn (fun t ↦ t ^ (2 * m - 1)) (fun t ↦ κ ^ 2 * t ^ (2 * m - 1))
      (mixedBesselProfile m r κ)
      (fun t ↦ t ^ (2 * m - 1) * deriv (mixedBesselProfile m r κ) t) (Icc r R) :=
  ODE.isSturmLiouvilleSolOn_iff.2 fun t ht ↦ by
    have ht_pos : 0 < t := hr.trans_le ht.1
    have hw_pos : 0 < t ^ (2 * m - 1) := pow_pos ht_pos _
    refine ⟨hw_pos, ?_, (hasDerivAt_mixedBesselProfile_quasiDeriv hm hκ ht_pos).hasDerivWithinAt⟩
    rw [mul_div_cancel_left₀ _ hw_pos.ne']
    exact ((hasDerivAt_mixedBesselProfile hm hκ ht_pos).congr_deriv
      (hasDerivAt_mixedBesselProfile hm hκ ht_pos).deriv.symm).hasDerivWithinAt

private lemma isSturmLiouvilleSolOn_of_isSLEigenfunction {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {m : ℕ} {μ : ℝ} {F : ℝ → ℝ} (hF : IsSLEigenfunction r R m μ F) :
    let u₁ := fun t ↦ t ^ (2 * m - 1) * derivWithin F (Icc r R) t
    ODE.IsSturmLiouvilleSolOn (fun t ↦ t ^ (2 * m - 1)) (fun t ↦ μ * t ^ (2 * m - 1))
      F u₁ (Icc r R) ∧ u₁ r = 0 ∧ F R = 0 := by
  rcases isSLEigenfunction_iff.1 hF with ⟨hFc2, _, hFr, hFR, hode⟩
  have hud := uniqueDiffOn_Icc hR
  set u₁ : ℝ → ℝ := fun t ↦ t ^ (2 * m - 1) * derivWithin F (Icc r R) t
  have hu₁_c1 : ContDiffOn ℝ 1 u₁ (Icc r R) :=
    (contDiffOn_id.pow (2 * m - 1)).mul (hFc2.derivWithin hud (by norm_num))
  have hu₁_ioo : ∀ t ∈ Ioo r R, derivWithin u₁ (Icc r R) t = -(μ * t ^ (2 * m - 1) * F t) := by
    intro t ht
    have hev : u₁ =ᶠ[𝓝 t] fun s ↦ s ^ (2 * m - 1) * deriv F s :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ by
        simp only [u₁, derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), hev.deriv_eq]; linarith [hode t ht]
  have hu₁_icc : ∀ t ∈ Icc r R, derivWithin u₁ (Icc r R) t = -(μ * t ^ (2 * m - 1) * F t) :=
    EqOn.of_subset_closure hu₁_ioo (hu₁_c1.derivWithin (m := 0) hud (by norm_num)).continuousOn
      ((continuousOn_const.mul (continuousOn_id.pow _)).mul hFc2.continuousOn).neg
      Ioo_subset_Icc_self (closure_Ioo hR.ne).ge
  refine ⟨ODE.isSturmLiouvilleSolOn_iff.2 fun t ht ↦ ?_,
    by simp [u₁, hFr.derivWithin (hud r (left_mem_Icc.2 hR.le))], hFR⟩
  have hw_pos : 0 < t ^ (2 * m - 1) := pow_pos (hr.trans_le ht.1) _
  refine ⟨hw_pos, ?_, ?_⟩
  · simpa only [u₁, mul_div_cancel_left₀ _ hw_pos.ne'] using
      (hFc2.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  · simpa only [hu₁_icc t ht] using (hu₁_c1.differentiableOn (by norm_num) t ht).hasDerivWithinAt

/-- Every eigenvalue of the Sturm–Liouville problem (`eq:SL-m`) on `(r, R)` is strictly positive. -/
theorem isSLEigenvalue_pos {r R : ℝ} (hr : 0 < r) (hR : r < R) {m : ℕ} {μ : ℝ}
    (hμ : IsSLEigenvalue r R m μ) : 0 < μ := by
  obtain ⟨F, hF⟩ := isSLEigenvalue_iff.1 hμ
  obtain ⟨ρ₀, hρ₀, hFρ₀⟩ := (isSLEigenfunction_iff.1 hF).2.1
  obtain ⟨hsl, hu₁r, hFR⟩ := isSturmLiouvilleSolOn_of_isSLEigenfunction hr hR hF
  set u₁ : ℝ → ℝ := fun t ↦ t ^ (2 * m - 1) * derivWithin F (Icc r R) t
  set w : ℝ → ℝ := fun t ↦ t ^ (2 * m - 1)
  have hw_c : ContinuousOn w (Icc r R) := continuousOn_id.pow _
  have hf1_c : ContinuousOn (fun t ↦ u₁ t ^ 2 / w t) (Icc r R) :=
    (hsl.continuousOn_right.pow 2).div hw_c fun t ht ↦ hsl.ne_zero_weight ht
  have hf2_c : ContinuousOn (fun t ↦ w t * F t ^ 2) (Icc r R) :=
    hw_c.mul (hsl.continuousOn_left.pow 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le
    (hsl.continuousOn_left.mul hsl.continuousOn_right)
    (fun t ht ↦ (((hsl.hasDerivWithinAt_left (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).mul ((hsl.hasDerivWithinAt_right (Ioo_subset_Icc_self ht)
      ).hasDerivAt (Icc_mem_nhds ht.1 ht.2))).congr_deriv
        (by dsimp only [Pi.sub_apply, Pi.mul_apply, w]; ring))
    ((hf1_c.sub ((continuousOn_const (c := μ)).mul hf2_c)).intervalIntegrable_of_Icc hR.le)
  rw [Pi.mul_apply, Pi.mul_apply, hFR, zero_mul, hu₁r, mul_zero, sub_self] at hftc
  dsimp only [Pi.sub_apply, Pi.mul_apply] at hftc
  rw [intervalIntegral.integral_sub (hf1_c.intervalIntegrable_of_Icc hR.le)
      ((hf2_c.const_mul μ).intervalIntegrable_of_Icc hR.le),
    intervalIntegral.integral_const_mul] at hftc
  have hI2 : 0 < ∫ t in r..R, w t * F t ^ 2 := intervalIntegral.integral_pos hR hf2_c
    (fun t ht ↦ mul_nonneg (hsl.pos_weight (Ioc_subset_Icc_self ht)).le (sq_nonneg _))
    ⟨ρ₀, Ioo_subset_Icc_self hρ₀,
      mul_pos (hsl.pos_weight (Ioo_subset_Icc_self hρ₀)) (sq_pos_of_ne_zero hFρ₀)⟩
  have hne : ∃ ρ₁ ∈ Ioo r R, u₁ ρ₁ ≠ 0 := by
    by_contra h0; push Not at h0
    have hu₁0 : ∀ t ∈ Icc r R, u₁ t = 0 := EqOn.of_subset_closure h0 hsl.continuousOn_right
      continuousOn_const Ioo_subset_Icc_self (closure_Ioo hR.ne).ge
    have hFρ₀0 := eq_const_on_Icc_of_hasDerivWithinAt_zero (right_mem_Icc.2 hR.le)
      (fun t ht ↦ by simpa only [hu₁0 t ht, zero_div] using hsl.hasDerivWithinAt_left ht)
      (Ioo_subset_Icc_self hρ₀)
    exact hFρ₀ (hFρ₀0.trans hFR)
  obtain ⟨ρ₁, hρ₁, hu₁ρ₁⟩ := hne
  have hI1 : 0 < ∫ t in r..R, u₁ t ^ 2 / w t := intervalIntegral.integral_pos hR hf1_c
    (fun t ht ↦ div_nonneg (sq_nonneg _) (hsl.pos_weight (Ioc_subset_Icc_self ht)).le)
    ⟨ρ₁, Ioo_subset_Icc_self hρ₁,
      div_pos (sq_pos_of_ne_zero hu₁ρ₁) (hsl.pos_weight (Ioo_subset_Icc_self hρ₁))⟩
  nlinarith

/-- **Bessel determinant characterization of Sturm–Liouville eigenvalues (`lem:bessel-m`)**:
for `m ≥ 1`, `0 < r < R`, and `0 < κ`, `κ^2` is an eigenvalue of (`eq:SL-m`) if and only if
`besselMixedDet m r R κ = 0`. -/
theorem isSLEigenvalue_sq_iff_besselMixedDet_eq_zero {m : ℕ} (hm : 1 ≤ m) {r R κ : ℝ}
    (hr : 0 < r) (hR : r < R) (hκ : 0 < κ) :
    IsSLEigenvalue r R m (κ ^ 2) ↔ besselMixedDet m r R κ = 0 := by
  have hp_c : ContinuousOn (fun t : ℝ ↦ t ^ (2 * m - 1)) (Icc r R) := continuousOn_id.pow _
  have hv_sl := isSturmLiouvilleSolOn_mixedBesselProfile hm hr hκ (R := R)
  have hv_r : 0 < mixedBesselProfile m r κ r := by
    rw [mixedBesselProfile_eval_left hm hr hκ]; positivity
  have hv₁_r : r ^ (2 * m - 1) * deriv (mixedBesselProfile m r κ) r = 0 := by
    rw [(hasDerivAt_mixedBesselProfile hm hκ hr).deriv]; ring
  constructor
  · intro hμ
    obtain ⟨F, hF⟩ := isSLEigenvalue_iff.1 hμ
    obtain ⟨ρ₀, hρ₀, hFρ₀⟩ := (isSLEigenfunction_iff.1 hF).2.1
    obtain ⟨hF_sl, hu₁r, hFR⟩ := isSturmLiouvilleSolOn_of_isSLEigenfunction hr hR hF
    set c : ℝ := F r / mixedBesselProfile m r κ r
    have hEq := ODE.eq_on_Icc_of_isSturmLiouvilleSolOn hp_c (continuousOn_const.mul hp_c)
      hF_sl (hv_sl.const_mul c) (left_mem_Icc.2 hR.le)
      (by simp [c, div_mul_cancel₀ _ hv_r.ne']) (by simp [hu₁r, hv₁_r])
    have hc_ne : c ≠ 0 := fun hc0 ↦ hFρ₀ (by simpa [hc0] using (hEq ρ₀ (Ioo_subset_Icc_self hρ₀)).1)
    have hR_eq := (hEq R (right_mem_Icc.2 hR.le)).1
    rw [hFR, mixedBesselProfile_eval_right] at hR_eq
    exact (mul_eq_zero.1 ((mul_eq_zero.1 hR_eq.symm).resolve_left hc_ne)).resolve_left
      (zpow_ne_zero _ (hr.trans hR).ne')
  · intro hdet
    refine isSLEigenvalue_iff.2 ⟨mixedBesselProfile m r κ, isSLEigenfunction_iff.2
      ⟨contDiffOn_mixedBesselProfile hr hκ, ?_,
        hasDerivWithinAt_mixedBesselProfile_left hm hr hκ,
        by rw [mixedBesselProfile_eval_right, hdet, mul_zero], fun ρ hρ ↦ by
          linarith [(hasDerivAt_mixedBesselProfile_quasiDeriv (r := r) hm hκ
            (hr.trans hρ.1)).deriv]⟩⟩
    have htend := ((hv_sl.continuousOn_left r (left_mem_Icc.2 hR.le)).mono
      Ioo_subset_Icc_self).tendsto
    have : (𝓝[Ioo r R] r).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
      rw [closure_Ioo hR.ne]; exact left_mem_Icc.2 hR.le
    obtain ⟨ρ, hpos, hρ⟩ :=
      ((htend.eventually (isOpen_Ioi.mem_nhds hv_r)).and self_mem_nhdsWithin).exists
    exact ⟨ρ, hρ, hpos.ne'⟩

/-! ### Unified Prüfer Ground-State Engine for Parts 3 and 4 -/

private lemma continuousOn_intervalIntegral_of_continuousOn_prod {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) {s : Set ℝ} (hs : IsCompact s)
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (s ×ˢ Icc a b)) :
    ContinuousOn (fun κ ↦ ∫ t in a..b, F κ t) s := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact continuousOn_empty _
  obtain ⟨p₀, _, hp₀⟩ := (hs.prod isCompact_Icc).exists_isMaxOn
    (hne.prod ⟨a, left_mem_Icc.2 hab⟩) (continuous_norm.comp_continuousOn hF)
  refine (MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ ‖F p₀.1 p₀.2‖)
    (fun κ hκ ↦ ((hF.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ ht ↦ ⟨hκ, ht⟩)).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (fun κ hκ ↦ (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦
      hp₀ ⟨hκ, Ioc_subset_Icc_self ht⟩)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht κ hκ ↦
      (hF (κ, t) ⟨hκ, Ioc_subset_Icc_self ht⟩).comp (f := fun x : ℝ ↦ (x, t))
        (continuousWithinAt_id.prodMk continuousWithinAt_const)
        fun _ hx ↦ ⟨hx, Ioc_subset_Icc_self ht⟩)).congr
    fun _ _ ↦ intervalIntegral.integral_of_le hab

private lemma strictMonoOn_prufer_phase_of_q_pos {p q r θ : ℝ → ℝ} {a b : ℝ}
    (h : ODE.IsPruferSolOn p q r θ (Icc a b)) (hq : ∀ t ∈ Icc a b, 0 < q t) :
    StrictMonoOn θ (Icc a b) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) h.continuousOn_phase
    (fun t ht ↦ (h.hasDerivWithinAt_phase (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
  have ht' := interior_subset ht
  have hm : 0 < min (p t)⁻¹ (q t) := lt_min (inv_pos.2 (h.pos_weight ht')) (hq t ht')
  have hge : min (p t)⁻¹ (q t) * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) ≤
      Real.cos (θ t) ^ 2 / p t + q t * Real.sin (θ t) ^ 2 := by
    rw [mul_add, div_eq_inv_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  rw [Real.cos_sq_add_sin_sq, mul_one] at hge
  exact hm.trans_le hge

private lemma isSturmLiouvilleSolOn_const_sin {c w r R θ₀ : ℝ} (hc : 0 < c) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ c) (fun _ ↦ w ^ 2 * c)
      (fun t ↦ Real.sin (w * (t - r) + θ₀))
      (fun t ↦ c * w * Real.cos (w * (t - r) + θ₀)) (Icc r R) :=
  ODE.isSturmLiouvilleSolOn_iff.2 fun t _ ↦ by
    have hl : HasDerivAt (fun s : ℝ ↦ w * (s - r) + θ₀) w t := by
      simpa using (((hasDerivAt_id' t).sub_const r).const_mul w).add_const θ₀
    exact ⟨hc, ((Real.hasDerivAt_sin _).comp t hl).hasDerivWithinAt.congr_deriv
        (by field_simp [hc.ne']),
      (((Real.hasDerivAt_cos _).comp t hl).const_mul (c * w)).hasDerivWithinAt.congr_deriv
        (by ring)⟩

private lemma prufer_ground_state_engine {p : ℝ → ℝ} {u u₁ : ℝ → ℝ → ℝ} {r R θ₀ : ℝ}
    (hR : r < R) (hp : ContinuousOn p (Icc r R)) (hp_pos : ∀ t ∈ Icc r R, 0 < p t)
    (hθ₀ : θ₀ = 0 ∨ θ₀ = Real.pi / 2)
    (hu_cont : ContinuousOn (fun x : ℝ × ℝ ↦ u x.1 x.2) (Ioi 0 ×ˢ Icc r R))
    (hu₁_cont : ContinuousOn (fun x : ℝ × ℝ ↦ u₁ x.1 x.2) (Ioi 0 ×ˢ Icc r R))
    (hsl : ∀ κ > 0, ODE.IsSturmLiouvilleSolOn p (fun t ↦ κ ^ 2 * p t) (u κ) (u₁ κ) (Icc r R))
    (hinit : ∀ κ > 0, ∃ r₀ > 0, u κ r = r₀ * Real.sin θ₀ ∧ u₁ κ r = r₀ * Real.cos θ₀) :
    let Φ := fun κ ↦ pruferPhase p (fun t ↦ κ ^ 2 * p t) (u κ) (u₁ κ) r R θ₀ R
    let κstar := sInf {κ : ℝ | 0 < κ ∧ u κ R = 0}
    StrictMonoOn Φ (Ioi 0) ∧ 0 < κstar ∧ Φ κstar = Real.pi ∧ u κstar R = 0 ∧
      (∀ κ, 0 < κ → κ < κstar → 0 < u κ R) ∧
      (∀ κ, 0 < κ → u κ R = 0 → κstar ≤ κ) ∧ (∀ t ∈ Ioo r R, 0 < u κstar t) := by
  dsimp only
  set Φ : ℝ → ℝ := fun κ ↦ pruferPhase p (fun t ↦ κ ^ 2 * p t) (u κ) (u₁ κ) r R θ₀ R
  have hθ₀_ge : 0 ≤ θ₀ := hθ₀.elim (fun h ↦ h.symm.le) (fun h ↦ h ▸ (half_pos Real.pi_pos).le)
  have hθ₀_lt : θ₀ < Real.pi :=
    hθ₀.elim (fun h ↦ h ▸ Real.pi_pos) (fun h ↦ h ▸ half_lt_self Real.pi_pos)
  have hpruf : ∀ κ > 0,
      let ρ := fun t ↦ Real.sqrt (u κ t ^ 2 + u₁ κ t ^ 2)
      let θ := pruferPhase p (fun t ↦ κ ^ 2 * p t) (u κ) (u₁ κ) r R θ₀
      ODE.IsPruferSolOn p (fun t ↦ κ ^ 2 * p t) ρ θ (Icc r R) ∧ θ r = θ₀ ∧
        (∀ t ∈ Icc r R, u κ t = ρ t * Real.sin (θ t) ∧ u₁ κ t = ρ t * Real.cos (θ t)) := by
    intro κ hκ
    obtain ⟨r₀, hr₀, hu₀, hu₁₀⟩ := hinit κ hκ
    exact isPruferSolOn_pruferPhase hR.le hp (continuousOn_const.mul hp) (hsl κ hκ) hr₀ hu₀ hu₁₀
  have hΦ_mono : StrictMonoOn Φ (Ioi 0) := fun κ₁ hκ₁ κ₂ hκ₂ hlt ↦
    prufer_phase_strictMono_of_q_lt hR hp (continuousOn_const.mul hp) (continuousOn_const.mul hp)
      (fun t ht ↦ mul_lt_mul_of_pos_right (sq_lt_sq' (by linarith [hκ₁.out, hκ₂.out]) hlt)
        (hp_pos t ht))
      (hpruf κ₁ hκ₁).1 (hpruf κ₂ hκ₂).1 ((hpruf κ₁ hκ₁).2.1.trans (hpruf κ₂ hκ₂).2.1.symm)
  have hΦ_cont : ContinuousOn Φ (Ioi 0) := fun κ₀ (hκ₀ : 0 < κ₀) ↦ by
    set s : Set ℝ := Icc (κ₀ / 2) (κ₀ + 1)
    have hs_sub : s ⊆ Ioi 0 := fun κ hκ ↦ (half_pos hκ₀).trans_le hκ.1
    have hsub : s ×ˢ Icc r R ⊆ Ioi 0 ×ˢ Icc r R := prod_mono hs_sub Subset.rfl
    have hp2 : ContinuousOn (fun x : ℝ × ℝ ↦ p x.2) (s ×ˢ Icc r R) :=
      hp.comp continuousOn_snd fun _ hx ↦ hx.2
    have hF_c : ContinuousOn (fun x : ℝ × ℝ ↦
        (u₁ x.1 x.2 ^ 2 / p x.2 + x.1 ^ 2 * p x.2 * u x.1 x.2 ^ 2) /
          (u x.1 x.2 ^ 2 + u₁ x.1 x.2 ^ 2)) (s ×ˢ Icc r R) :=
      ((((hu₁_cont.mono hsub).pow 2).div hp2 fun x hx ↦ (hp_pos x.2 hx.2).ne').add
        (((continuousOn_fst.pow 2).mul hp2).mul ((hu_cont.mono hsub).pow 2))).div
        (((hu_cont.mono hsub).pow 2).add ((hu₁_cont.mono hsub).pow 2)) fun x hx ↦ by
          have h1 := hpruf x.1 (hs_sub hx.1)
          have hsq := h1.1.sq_add_sq_eq_and_pos hx.2
          rw [← (h1.2.2 x.2 hx.2).1, ← (h1.2.2 x.2 hx.2).2] at hsq
          exact (hsq.1.symm ▸ hsq.2).ne'
    have hΦ_s : ContinuousOn Φ s :=
      (continuousOn_const.add
        (continuousOn_intervalIntegral_of_continuousOn_prod
          (F := fun κ t ↦ (u₁ κ t ^ 2 / p t + κ ^ 2 * p t * u κ t ^ 2) / (u κ t ^ 2 + u₁ κ t ^ 2))
          hR.le isCompact_Icc hF_c)).congr
        fun κ _ ↦ congrArg (θ₀ + ·) <| intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hR.le] at ht
          dsimp only; rw [min_eq_right ht.2, max_eq_right ht.1]
    exact (hΦ_s.continuousAt (Icc_mem_nhds (half_lt_self hκ₀) (lt_add_one κ₀))).continuousWithinAt
  obtain ⟨t_min, ht_min, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨r, left_mem_Icc.2 hR.le⟩ hp
  obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨r, left_mem_Icc.2 hR.le⟩ hp
  set p_min := p t_min; set p_max := p t_max
  have hp_min : 0 < p_min := hp_pos t_min ht_min
  have hp_max : 0 < p_max := hp_pos t_max ht_max
  set A := Real.sqrt (p_max / p_min)
  have hA : 0 < A := Real.sqrt_pos.2 (div_pos hp_max hp_min)
  have hA2 : A ^ 2 = p_max / p_min := Real.sq_sqrt (div_pos hp_max hp_min).le
  have hsin_init : ∀ c w : ℝ, 0 < c → 0 < w → ∃ r₀ > 0,
      Real.sin (w * (r - r) + θ₀) = r₀ * Real.sin θ₀ ∧
        c * w * Real.cos (w * (r - r) + θ₀) = r₀ * Real.cos θ₀ := fun c w hc hw ↦
    hθ₀.elim (fun h ↦ ⟨c * w, mul_pos hc hw, by simp [h], by simp [h]⟩)
      (fun h ↦ ⟨1, zero_lt_one, by simp [h], by simp [h]⟩)
  set κ_lo := (Real.pi - θ₀) / (2 * A * (R - r))
  have hκ_lo : 0 < κ_lo := div_pos (sub_pos.2 hθ₀_lt) (by nlinarith [hA, hR])
  have hΦ_lo : Φ κ_lo < Real.pi := by
    set w := κ_lo * A; have hw : 0 < w := mul_pos hκ_lo hA
    obtain ⟨r₀, hr₀, hv₀, hv₁₀⟩ := hsin_init p_min w hp_min hw
    obtain ⟨_, θv, hv_pr, hθvr, _, hv_pol⟩ :=
      exists_isPruferSolOn_of_isSturmLiouvilleSolOn hR.le continuousOn_const continuousOn_const
        (isSturmLiouvilleSolOn_const_sin hp_min) hr₀ hv₀ hv₁₀
    have hθv_lt : θv R < Real.pi := by
      by_contra hge; push Not at hge
      obtain ⟨s, hs, hθvs⟩ := intermediate_value_Icc hR.le hv_pr.continuousOn_phase
        ⟨hθvr.symm ▸ hθ₀_lt.le, hge⟩
      have hsr : r < s := lt_of_le_of_ne hs.1 fun heq ↦ hθ₀_lt.ne (hθvr ▸ heq ▸ hθvs)
      have hw_len : w * (R - r) = (Real.pi - θ₀) / 2 := by
        dsimp only [w, κ_lo]; field_simp [hA.ne', (sub_pos.2 hR).ne']
      have harg_lt : w * (s - r) + θ₀ < Real.pi := by
        linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 r) hw.le]
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [mul_pos hw (sub_pos.2 hsr)])
        harg_lt).ne' (by rw [(hv_pol s hs).1, hθvs, Real.sin_pi, mul_zero])
    exact ((hpruf κ_lo hκ_lo).1.phase_le continuousOn_const continuousOn_const
      (fun _ ht ↦ hmin ht)
      (fun t ht ↦ by
        rw [show w ^ 2 * p_min = κ_lo ^ 2 * p_max by
          dsimp only [w]; rw [mul_pow, hA2]; field_simp [hp_min.ne']]
        exact mul_le_mul_of_nonneg_left (hmax ht) (sq_nonneg _))
      hv_pr ((hpruf κ_lo hκ_lo).2.1.trans hθvr.symm).le R (right_mem_Icc.2 hR.le)).trans_lt hθv_lt
  set κ_hi := 2 * Real.pi * A / (R - r)
  have hκ_hi : 0 < κ_hi := div_pos (by positivity) (sub_pos.2 hR)
  have hΦ_hi : Real.pi < Φ κ_hi := by
    set w' := κ_hi / A; have hw' : 0 < w' := div_pos hκ_hi hA
    obtain ⟨r₀, hr₀, hw₀, hw₁₀⟩ := hsin_init p_max w' hp_max hw'
    obtain ⟨_, θw, hw_pr, hθwr, _, hw_pol⟩ :=
      exists_isPruferSolOn_of_isSturmLiouvilleSolOn hR.le continuousOn_const continuousOn_const
        (isSturmLiouvilleSolOn_const_sin hp_max) hr₀ hw₀ hw₁₀
    have hθw_m := strictMonoOn_prufer_phase_of_q_pos hw_pr fun _ _ ↦ by positivity
    set t_m := r + (Real.pi - θ₀) / w'
    have hw'_len : w' * (R - r) = 2 * Real.pi := by
      dsimp only [w', κ_hi]; field_simp [hA.ne', (sub_pos.2 hR).ne']
    have htm_mem : t_m ∈ Ioo r R :=
      ⟨by linarith [div_pos (sub_pos.2 hθ₀_lt) hw'],
        by have : (Real.pi - θ₀) / w' < R - r := by
             rw [div_lt_iff₀ hw', mul_comm, hw'_len]; linarith [Real.pi_pos]
           linarith⟩
    have hwm0 : Real.sin (w' * (t_m - r) + θ₀) = 0 := by
      rw [show w' * (t_m - r) + θ₀ = Real.pi by
        dsimp only [t_m]; rw [add_sub_cancel_left, mul_div_cancel₀ _ hw'.ne']; ring, Real.sin_pi]
    have hsin_tm : Real.sin (θw t_m) = 0 :=
      (mul_eq_zero.1 ((hw_pol t_m (Ioo_subset_Icc_self htm_mem)).1.symm.trans hwm0)).resolve_left
        (hw_pr.ne_zero_radius (Ioo_subset_Icc_self htm_mem))
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hsin_tm
    have htm_pos : 0 < θw t_m := hθ₀_ge.trans_lt <|
      hθwr ▸ hθw_m (left_mem_Icc.2 hR.le) (Ioo_subset_Icc_self htm_mem) htm_mem.1
    have hk1 : (1 : ℤ) ≤ k := Int.lt_iff_add_one_le.1 (Int.cast_pos.1 <| by
      rw [← hk] at htm_pos; exact pos_of_mul_pos_left htm_pos Real.pi_pos.le)
    have hpi_lt : Real.pi < θw R :=
      (show Real.pi ≤ θw t_m by
        rw [← hk]; exact le_mul_of_one_le_left Real.pi_pos.le (by exact_mod_cast hk1)).trans_lt
        (hθw_m (Ioo_subset_Icc_self htm_mem) (right_mem_Icc.2 hR.le) htm_mem.2)
    exact hpi_lt.trans_le (hw_pr.phase_le hp (continuousOn_const.mul hp) (fun _ ht ↦ hmax ht)
      (fun t ht ↦ by
        rw [show w' ^ 2 * p_max = κ_hi ^ 2 * p_min by
          dsimp only [w']; rw [div_pow, hA2]; field_simp [hp_min.ne', hp_max.ne']]
        exact mul_le_mul_of_nonneg_left (hmin ht) (sq_nonneg _))
      (hpruf κ_hi hκ_hi).1 (hθwr.trans (hpruf κ_hi hκ_hi).2.1.symm).le R (right_mem_Icc.2 hR.le))
  have hlo_le_hi : κ_lo ≤ κ_hi := by
    by_contra hlt; push Not at hlt; linarith [hΦ_mono hκ_hi hκ_lo hlt]
  obtain ⟨κ₀, hκ₀_mem, hΦκ₀⟩ := intermediate_value_Icc hlo_le_hi
    (hΦ_cont.mono fun _ hx ↦ hκ_lo.trans_le hx.1) ⟨hΦ_lo.le, hΦ_hi.le⟩
  have hκ₀_pos : 0 < κ₀ := hκ_lo.trans_le hκ₀_mem.1
  have huκ₀_R : u κ₀ R = 0 := by
    rw [((hpruf κ₀ hκ₀_pos).2.2 R (right_mem_Icc.2 hR.le)).1,
      show pruferPhase p (fun t ↦ κ₀ ^ 2 * p t) (u κ₀) (u₁ κ₀) r R θ₀ R = Φ κ₀ from rfl,
      hΦκ₀, Real.sin_pi, mul_zero]
  have hu_pos_lt : ∀ κ, 0 < κ → κ < κ₀ → 0 < u κ R := fun κ hκ hlt ↦ by
    have h1 := hpruf κ hκ
    have hm := strictMonoOn_prufer_phase_of_q_pos h1.1
      fun t ht ↦ mul_pos (sq_pos_of_pos hκ) (hp_pos t ht)
    have hm_gt : θ₀ < pruferPhase p (fun t ↦ κ ^ 2 * p t) (u κ) (u₁ κ) r R θ₀ R := by
      have hstep := hm (left_mem_Icc.2 hR.le) (right_mem_Icc.2 hR.le) hR
      rwa [h1.2.1] at hstep
    rw [(h1.2.2 R (right_mem_Icc.2 hR.le)).1]
    exact mul_pos (h1.1.pos_radius (right_mem_Icc.2 hR.le))
      (Real.sin_pos_of_pos_of_lt_pi (hθ₀_ge.trans_lt hm_gt) (hΦκ₀ ▸ hΦ_mono hκ hκ₀_pos hlt))
  have hκ₀_le : ∀ κ, 0 < κ → u κ R = 0 → κ₀ ≤ κ := fun κ hκ h0 ↦
    le_of_not_gt fun hlt ↦ (hu_pos_lt κ hκ hlt).ne' h0
  have hsInf_eq : sInf {κ : ℝ | 0 < κ ∧ u κ R = 0} = κ₀ :=
    le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hκ₀_pos, huκ₀_R⟩)
      (le_csInf ⟨κ₀, hκ₀_pos, huκ₀_R⟩ fun κ h ↦ hκ₀_le κ h.1 h.2)
  have huκ₀_ioo : ∀ t ∈ Ioo r R, 0 < u κ₀ t := fun t ht ↦ by
    have h1 := hpruf κ₀ hκ₀_pos
    have hm := strictMonoOn_prufer_phase_of_q_pos h1.1
      fun s hs ↦ mul_pos (sq_pos_of_pos hκ₀_pos) (hp_pos s hs)
    have hm_gt : θ₀ < pruferPhase p (fun t ↦ κ₀ ^ 2 * p t) (u κ₀) (u₁ κ₀) r R θ₀ t := by
      have hstep := hm (left_mem_Icc.2 hR.le) (Ioo_subset_Icc_self ht) ht.1
      rwa [h1.2.1] at hstep
    rw [(h1.2.2 t (Ioo_subset_Icc_self ht)).1]
    exact mul_pos (h1.1.pos_radius (Ioo_subset_Icc_self ht))
      (Real.sin_pos_of_pos_of_lt_pi (hθ₀_ge.trans_lt hm_gt)
        (hΦκ₀ ▸ hm (Ioo_subset_Icc_self ht) (right_mem_Icc.2 hR.le) ht.2))
  rw [hsInf_eq]; exact ⟨hΦ_mono, hκ₀_pos, hΦκ₀, huκ₀_R, hu_pos_lt, hκ₀_le, huκ₀_ioo⟩

/-! ### Part 3: Properties of `kappaFirst m r R` & `firstSLEigenvalue r R m` -/

private lemma continuousOn_besselYInt_Ioi (n : ℤ) : ContinuousOn (Real.besselYInt n) (Ioi 0) :=
  fun _ hx ↦ (Real.contDiffAt_besselYInt n hx).continuousAt.continuousWithinAt

private lemma continuousOn_besselCross {r R : ℝ} (hr : 0 < r) (n₁ n₂ : ℕ) :
    ContinuousOn (fun x : ℝ × ℝ ↦
      Real.besselJ (n₁ : ℝ) (x.1 * r) * Real.besselYInt (n₂ : ℤ) (x.1 * x.2) -
        Real.besselYInt (n₁ : ℤ) (x.1 * r) * Real.besselJ (n₂ : ℝ) (x.1 * x.2))
      (Ioi 0 ×ˢ Icc r R) := by
  have hm : ContinuousOn (fun x : ℝ × ℝ ↦ x.1 * x.2) (Ioi 0 ×ˢ Icc r R) :=
    continuousOn_fst.mul continuousOn_snd
  have hr_c : ContinuousOn (fun x : ℝ × ℝ ↦ x.1 * r) (Ioi 0 ×ˢ Icc r R) :=
    continuousOn_fst.mul continuousOn_const
  exact (((Real.continuous_besselJ_natCast n₁).comp_continuousOn hr_c).mul
    ((continuousOn_besselYInt_Ioi _).comp hm fun _ hx ↦ mul_pos hx.1 (hr.trans_le hx.2.1))).sub
    (((continuousOn_besselYInt_Ioi _).comp hr_c fun _ hx ↦ mul_pos hx.1 hr).mul
      ((Real.continuous_besselJ_natCast n₂).comp_continuousOn hm))

private def mixedQuasiDeriv (m : ℕ) (r κ ρ : ℝ) : ℝ :=
  -κ * ρ ^ m * (Real.besselJ (m : ℝ) (κ * r) * Real.besselYInt (m : ℤ) (κ * ρ) -
    Real.besselYInt (m : ℤ) (κ * r) * Real.besselJ (m : ℝ) (κ * ρ))

private lemma isSturmLiouvilleSolOn_mixedQuasiDeriv {m : ℕ} (hm : 1 ≤ m) {r R κ : ℝ}
    (hr : 0 < r) (hκ : 0 < κ) :
    ODE.IsSturmLiouvilleSolOn (fun t ↦ t ^ (2 * m - 1)) (fun t ↦ κ ^ 2 * t ^ (2 * m - 1))
      (mixedBesselProfile m r κ) (mixedQuasiDeriv m r κ) (Icc r R) := by
  refine ODE.isSturmLiouvilleSolOn_iff.2 fun t ht ↦ ?_
  have h0 := isSturmLiouvilleSolOn_mixedBesselProfile hm hr hκ (R := R)
  have heq : EqOn (fun s ↦ s ^ (2 * m - 1) * deriv (mixedBesselProfile m r κ) s)
      (mixedQuasiDeriv m r κ) (Icc r R) :=
    fun s hs ↦ mixedBesselProfile_quasiDeriv_eq hm hκ (hr.trans_le hs.1)
  exact ⟨h0.pos_weight ht, by rw [← heq ht]; exact h0.hasDerivWithinAt_left ht,
    (h0.hasDerivWithinAt_right ht).congr (fun _ hs ↦ (heq hs).symm) (heq ht).symm⟩

private lemma mixedQuasiDeriv_init {m : ℕ} (hm : 1 ≤ m) {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ) :
    mixedBesselProfile m r κ r = 2 / (Real.pi * κ * r ^ m) * Real.sin (Real.pi / 2) ∧
      mixedQuasiDeriv m r κ r = 2 / (Real.pi * κ * r ^ m) * Real.cos (Real.pi / 2) :=
  ⟨by rw [mixedBesselProfile_eval_left hm hr hκ, Real.sin_pi_div_two, mul_one],
   by rw [Real.cos_pi_div_two, mul_zero, mixedQuasiDeriv]; ring⟩

private lemma mixed_engine_spec {m : ℕ} (hm : 1 ≤ m) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    let Φ := fun κ ↦ pruferPhase (fun t ↦ t ^ (2 * m - 1)) (fun t ↦ κ ^ 2 * t ^ (2 * m - 1))
      (mixedBesselProfile m r κ) (mixedQuasiDeriv m r κ) r R (Real.pi / 2) R
    StrictMonoOn Φ (Ioi 0) ∧ 0 < kappaFirst m r R ∧ Φ (kappaFirst m r R) = Real.pi ∧
      besselMixedDet m r R (kappaFirst m r R) = 0 ∧
      (∀ κ, 0 < κ → κ < kappaFirst m r R → 0 < besselMixedDet m r R κ) ∧
      (∀ κ, 0 < κ → besselMixedDet m r R κ = 0 → kappaFirst m r R ≤ κ) ∧
      (∀ ρ ∈ Ioo r R, 0 < mixedBesselProfile m r (kappaFirst m r R) ρ) := by
  have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have hu_c : ContinuousOn (fun x : ℝ × ℝ ↦ mixedBesselProfile m r x.1 x.2) (Ioi 0 ×ˢ Icc r R) := by
    simp only [mixedBesselProfile_def, ← hm1]
    exact ((continuousOn_snd : ContinuousOn (fun x : ℝ × ℝ ↦ x.2) (Ioi 0 ×ˢ Icc r R)).zpow₀ _
      fun _ hx ↦ Or.inl (hr.trans_le hx.2.1).ne').mul (continuousOn_besselCross hr m (m - 1))
  have hu₁_c : ContinuousOn (fun x : ℝ × ℝ ↦ mixedQuasiDeriv m r x.1 x.2) (Ioi 0 ×ˢ Icc r R) :=
    (continuousOn_fst.neg.mul (continuousOn_snd.pow m)).mul (continuousOn_besselCross hr m m)
  have hp_c : ContinuousOn (fun t : ℝ ↦ t ^ (2 * m - 1)) (Icc r R) := continuousOn_id.pow _
  have heng := prufer_ground_state_engine hR hp_c
    (fun _ ht ↦ pow_pos (hr.trans_le ht.1) _) (Or.inr rfl) hu_c hu₁_c
    (fun _ hκ ↦ isSturmLiouvilleSolOn_mixedQuasiDeriv hm hr hκ)
    (fun κ hκ ↦ ⟨2 / (Real.pi * κ * r ^ m), by positivity, mixedQuasiDeriv_init hm hr hκ⟩)
  have hRpow : 0 < R ^ (-(m - 1 : ℤ)) := zpow_pos (hr.trans hR) _
  rw [show {κ : ℝ | 0 < κ ∧ mixedBesselProfile m r κ R = 0} =
      {κ : ℝ | 0 < κ ∧ besselMixedDet m r R κ = 0} from
    Set.ext fun _ ↦ by
      dsimp only [Set.mem_ofPred_eq]
      rw [mixedBesselProfile_eval_right, mul_eq_zero, or_iff_right hRpow.ne'],
    ← kappaFirst_def] at heng
  refine ⟨heng.1, heng.2.1, heng.2.2.1, ?_, ?_, ?_, heng.2.2.2.2.2.2⟩
  · exact (mul_eq_zero.1
      (by simpa only [mixedBesselProfile_eval_right] using heng.2.2.2.1)).resolve_left hRpow.ne'
  · exact fun κ hκ hlt ↦ pos_of_mul_pos_right
      (by simpa only [mixedBesselProfile_eval_right] using heng.2.2.2.2.1 κ hκ hlt) hRpow.le
  · exact fun κ hκ h0 ↦
      heng.2.2.2.2.2.1 κ hκ (by rw [mixedBesselProfile_eval_right, h0, mul_zero])

/-- Strict positivity of the smallest positive root `kappaFirst m r R` for `m ≥ 1` and
`0 < r < R`. -/
theorem kappaFirst_pos {m : ℕ} (hm : 1 ≤ m) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    0 < kappaFirst m r R := (mixed_engine_spec hm hr hR).2.1

/-- `kappaFirst m r R` satisfies the mixed Bessel determinant equation (`eq:kappa-m`). -/
theorem besselMixedDet_kappaFirst {m : ℕ} (hm : 1 ≤ m) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    besselMixedDet m r R (kappaFirst m r R) = 0 := (mixed_engine_spec hm hr hR).2.2.2.1

/-- Minimality of `kappaFirst m r R` among positive roots of `besselMixedDet m r R`. -/
theorem kappaFirst_le_of_besselMixedDet_eq_zero {m : ℕ} (hm : 1 ≤ m) {r R κ : ℝ}
    (hr : 0 < r) (hR : r < R) (hκ : 0 < κ) (h0 : besselMixedDet m r R κ = 0) :
    kappaFirst m r R ≤ κ := (mixed_engine_spec hm hr hR).2.2.2.2.2.1 κ hκ h0

/-- Strict positivity of the ground-state Bessel profile on `Ico r R`. -/
theorem mixedBesselProfile_kappaFirst_pos {m : ℕ} (hm : 1 ≤ m) {r R : ℝ}
    (hr : 0 < r) (hR : r < R) {ρ : ℝ} (hρ : ρ ∈ Ico r R) :
    0 < mixedBesselProfile m r (kappaFirst m r R) ρ :=
  hρ.1.eq_or_lt.elim (fun h ↦ by
      have hκ := kappaFirst_pos hm hr hR
      rw [← h, mixedBesselProfile_eval_left hm hr hκ]; positivity)
    fun hlt ↦ (mixed_engine_spec hm hr hR).2.2.2.2.2.2 ρ ⟨hlt, hρ.2⟩

/-- The mixed Bessel profile at `kappaFirst m r R` is a classical Sturm–Liouville eigenfunction
for eigenvalue `kappaFirst m r R ^ 2`. -/
theorem isSLEigenfunction_mixedBesselProfile_kappaFirst {m : ℕ} (hm : 1 ≤ m) {r R : ℝ}
    (hr : 0 < r) (hR : r < R) :
    IsSLEigenfunction r R m (kappaFirst m r R ^ 2)
      (mixedBesselProfile m r (kappaFirst m r R)) := by
  have hκ := kappaFirst_pos hm hr hR
  exact isSLEigenfunction_iff.2 ⟨contDiffOn_mixedBesselProfile hr hκ,
    ⟨(r + R) / 2, ⟨by linarith, by linarith⟩,
      (mixedBesselProfile_kappaFirst_pos hm hr hR ⟨by linarith, by linarith⟩).ne'⟩,
    hasDerivWithinAt_mixedBesselProfile_left hm hr hκ,
    by rw [mixedBesselProfile_eval_right, besselMixedDet_kappaFirst hm hr hR, mul_zero],
    fun ρ hρ ↦ by
      linarith [(hasDerivAt_mixedBesselProfile_quasiDeriv (r := r) hm hκ (hr.trans hρ.1)).deriv]⟩

/-- Identification `firstSLEigenvalue r R m = kappaFirst m r R ^ 2` (`lem:bessel-m`). -/
theorem firstSLEigenvalue_eq_kappaFirst_sq {m : ℕ} (hm : 1 ≤ m) {r R : ℝ}
    (hr : 0 < r) (hR : r < R) :
    firstSLEigenvalue r R m = kappaFirst m r R ^ 2 := by
  rw [firstSLEigenvalue_def]
  have hmem : IsSLEigenvalue r R m (kappaFirst m r R ^ 2) :=
    isSLEigenvalue_iff.2 ⟨_, isSLEigenfunction_mixedBesselProfile_kappaFirst hm hr hR⟩
  refine le_antisymm (csInf_le ⟨0, fun _ hμ ↦ (isSLEigenvalue_pos hr hR hμ).le⟩ hmem)
    (le_csInf ⟨_, hmem⟩ fun μ hμ ↦ ?_)
  have hμ_pos := isSLEigenvalue_pos hr hR hμ
  have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ_pos.le
  have hκ_le := kappaFirst_le_of_besselMixedDet_eq_zero hm hr hR (Real.sqrt_pos.2 hμ_pos)
    ((isSLEigenvalue_sq_iff_besselMixedDet_eq_zero hm hr hR (Real.sqrt_pos.2 hμ_pos)).1
      (hsq.symm ▸ hμ))
  exact (pow_le_pow_left₀ (kappaFirst_pos hm hr hR).le hκ_le 2).trans_eq hsq

/-- Scale invariance `kappaFirst m r R = kappaFirst m (r / R) 1 / R` (`rem:graph-scaling`). -/
theorem kappaFirst_scale {m : ℕ} (hm : 1 ≤ m) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    kappaFirst m r R = kappaFirst m (r / R) 1 / R := by
  have hRp : 0 < R := hr.trans hR
  have h1 : 0 < r / R := div_pos hr hRp
  have h2 : r / R < 1 := (div_lt_one hRp).2 hR
  refine le_antisymm (kappaFirst_le_of_besselMixedDet_eq_zero hm hr hR
      (div_pos (kappaFirst_pos hm h1 h2) hRp) (by
        rw [besselMixedDet_scale m r hRp.ne', div_mul_cancel₀ _ hRp.ne']
        exact besselMixedDet_kappaFirst hm h1 h2))
    ((div_le_iff₀ hRp).2 (kappaFirst_le_of_besselMixedDet_eq_zero hm h1 h2
      (mul_pos (kappaFirst_pos hm hr hR) hRp) (by
        rw [← besselMixedDet_scale m r hRp.ne']; exact besselMixedDet_kappaFirst hm hr hR)))

/-! ### Part 4: Dirichlet Bessel Profile, `dirichletBesselRoot r R`, and `r → 0⁺` Disk Limit -/

/-- Radial Dirichlet Bessel profile
$W_k(\rho) = J_0(k r) Y_0(k\rho) - Y_0(k r) J_0(k\rho)$
vanishing at the inner radius $\rho = r$. -/
def dirichletBesselProfile (r k ρ : ℝ) : ℝ :=
  Real.besselJ 0 (k * r) * Real.besselYInt 0 (k * ρ) -
    Real.besselYInt 0 (k * r) * Real.besselJ 0 (k * ρ)

/-- Unfolding formula for `dirichletBesselProfile`. -/
lemma dirichletBesselProfile_def (r k ρ : ℝ) :
    dirichletBesselProfile r k ρ =
      Real.besselJ 0 (k * r) * Real.besselYInt 0 (k * ρ) -
        Real.besselYInt 0 (k * r) * Real.besselJ 0 (k * ρ) := by rfl

/-- Smoothness (`C^2`) of `dirichletBesselProfile r k` on `Icc r R` when `0 < r` and `0 < k`. -/
theorem contDiffOn_dirichletBesselProfile {r R k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    ContDiffOn ℝ 2 (dirichletBesselProfile r k) (Icc r R) := by
  refine ContDiffOn.of_le (n := ∞) (fun ρ hρ ↦ ?_) (by norm_num)
  have hlin : ContDiffAt ℝ ∞ (fun t : ℝ ↦ k * t) ρ := contDiffAt_const.mul contDiffAt_id
  have hJ : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.besselJ 0 (k * t)) ρ := by
    simpa only [Function.comp_def, Nat.cast_zero] using
      (Real.contDiff_besselJ_natCast 0).contDiffAt.comp ρ hlin
  exact ((contDiffAt_const.mul
    ((Real.contDiffAt_besselYInt 0 (mul_pos hk (hr.trans_le hρ.1))).comp ρ hlin)).sub
      (contDiffAt_const.mul hJ)).contDiffWithinAt

private lemma hasDerivAt_dirichletBesselProfile {r k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) :
    HasDerivAt (dirichletBesselProfile r k)
      (-k * (Real.besselJ 0 (k * r) * Real.besselYInt 1 (k * ρ) -
        Real.besselYInt 0 (k * r) * Real.besselJ 1 (k * ρ))) ρ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k ρ := by
    simpa using (hasDerivAt_id' ρ).const_mul k
  have hY := (Real.hasDerivAt_besselYInt_zero (mul_pos hk hρ)).comp ρ hlin
  have hJ0 : HasDerivAt (Real.besselJ 0) (-Real.besselJ 1 (k * ρ)) (k * ρ) := by
    simpa using Real.hasDerivAt_besselJ (0 : ℝ) (mul_pos hk hρ)
  have hJ := hJ0.comp ρ hlin
  exact ((hY.const_mul _).sub (hJ.const_mul _)).congr_deriv (by ring)

private lemma dirichletBesselProfile_quasiDeriv_eq {r k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) :
    ρ * deriv (dirichletBesselProfile r k) ρ =
      -k * ρ * (Real.besselJ 0 (k * r) * Real.besselYInt 1 (k * ρ) -
        Real.besselYInt 0 (k * r) * Real.besselJ 1 (k * ρ)) := by
  rw [(hasDerivAt_dirichletBesselProfile hk hρ).deriv]; ring

private lemma hasDerivAt_dirichletBesselProfile_quasiDeriv {r k ρ : ℝ}
    (hk : 0 < k) (hρ : 0 < ρ) :
    HasDerivAt (fun t ↦ t * deriv (dirichletBesselProfile r k) t)
      (-(k ^ 2 * ρ * dirichletBesselProfile r k ρ)) ρ := by
  have hev : (fun t ↦ t * deriv (dirichletBesselProfile r k) t) =ᶠ[𝓝 ρ]
      fun t ↦ -k * (Real.besselJ 0 (k * r) * (t ^ 1 * Real.besselYInt (1 : ℕ) (k * t)) -
        Real.besselYInt 0 (k * r) * (t ^ 1 * Real.besselJ (1 : ℕ) (k * t))) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hρ) fun t ht ↦ by
      dsimp only; rw [dirichletBesselProfile_quasiDeriv_eq hk ht]; simp; ring
  have hY := (hasDerivAt_pow_mul_besselYInt (m := 1) le_rfl hk hρ).const_mul
    (Real.besselJ 0 (k * r))
  have hJ := (hasDerivAt_pow_mul_besselJ (m := 1) le_rfl hk hρ).const_mul
    (Real.besselYInt 0 (k * r))
  refine (((hY.sub hJ).const_mul (-k)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [dirichletBesselProfile_def]; simp; ring

/-- `dirichletBesselProfile r k` solves the radial $m = 0$ Sturm–Liouville ODE on `Icc r R`. -/
theorem isSturmLiouvilleSolOn_dirichletBesselProfile {r R k : ℝ}
    (hr : 0 < r) (hk : 0 < k) :
    ODE.IsSturmLiouvilleSolOn (fun t ↦ t) (fun t ↦ k ^ 2 * t)
      (dirichletBesselProfile r k)
      (fun t ↦ t * deriv (dirichletBesselProfile r k) t) (Icc r R) :=
  ODE.isSturmLiouvilleSolOn_iff.2 fun t ht ↦ by
    have ht_pos : 0 < t := hr.trans_le ht.1
    refine ⟨ht_pos, ?_, (hasDerivAt_dirichletBesselProfile_quasiDeriv hk ht_pos).hasDerivWithinAt⟩
    rw [mul_div_cancel_left₀ _ ht_pos.ne']
    exact ((hasDerivAt_dirichletBesselProfile hk ht_pos).congr_deriv
      (hasDerivAt_dirichletBesselProfile hk ht_pos).deriv.symm).hasDerivWithinAt

private def dirichletQuasiDeriv (r k ρ : ℝ) : ℝ :=
  -k * ρ * (Real.besselJ 0 (k * r) * Real.besselYInt 1 (k * ρ) -
    Real.besselYInt 0 (k * r) * Real.besselJ 1 (k * ρ))

private lemma isSturmLiouvilleSolOn_dirichletQuasiDeriv {r R k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    ODE.IsSturmLiouvilleSolOn (fun t ↦ t) (fun t ↦ k ^ 2 * t)
      (dirichletBesselProfile r k) (dirichletQuasiDeriv r k) (Icc r R) := by
  refine ODE.isSturmLiouvilleSolOn_iff.2 fun t ht ↦ ?_
  have h0 := isSturmLiouvilleSolOn_dirichletBesselProfile hr hk (R := R)
  have heq : EqOn (fun s ↦ s * deriv (dirichletBesselProfile r k) s)
      (dirichletQuasiDeriv r k) (Icc r R) :=
    fun s hs ↦ dirichletBesselProfile_quasiDeriv_eq hk (hr.trans_le hs.1)
  exact ⟨h0.pos_weight ht, by rw [← heq ht]; exact h0.hasDerivWithinAt_left ht,
    (h0.hasDerivWithinAt_right ht).congr (fun _ hs ↦ (heq hs).symm) (heq ht).symm⟩

private lemma dirichletQuasiDeriv_init {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    dirichletBesselProfile r k r = 2 / Real.pi * Real.sin 0 ∧
      dirichletQuasiDeriv r k r = 2 / Real.pi * Real.cos 0 := by
  refine ⟨by rw [dirichletBesselProfile_def, Real.sin_zero, mul_zero]; ring, ?_⟩
  have hw := Real.besselJ_add_one_mul_besselYInt_sub 0 (mul_pos hk hr)
  simp only [zero_add, Int.cast_one, Int.cast_zero] at hw
  rw [Real.cos_zero, mul_one, dirichletQuasiDeriv]
  rw [show Real.besselJ 0 (k * r) * Real.besselYInt 1 (k * r) -
      Real.besselYInt 0 (k * r) * Real.besselJ 1 (k * r) = -(2 / (Real.pi * (k * r))) by
    linear_combination -hw]
  field_simp [Real.pi_ne_zero, hk.ne', hr.ne']

private lemma dirichlet_engine_spec {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    let Φ := fun k ↦ pruferPhase (fun t ↦ t) (fun t ↦ k ^ 2 * t)
      (dirichletBesselProfile r k) (dirichletQuasiDeriv r k) r R 0 R
    StrictMonoOn Φ (Ioi 0) ∧ 0 < dirichletBesselRoot r R ∧
      Φ (dirichletBesselRoot r R) = Real.pi ∧
      besselDirichletDet r R (dirichletBesselRoot r R) = 0 ∧
      (∀ k, 0 < k → k < dirichletBesselRoot r R → 0 < besselDirichletDet r R k) ∧
      (∀ k, 0 < k → besselDirichletDet r R k = 0 → dirichletBesselRoot r R ≤ k) ∧
      (∀ ρ ∈ Ioo r R, 0 < dirichletBesselProfile r (dirichletBesselRoot r R) ρ) := by
  have hu_c : ContinuousOn (fun x : ℝ × ℝ ↦ dirichletBesselProfile r x.1 x.2)
      (Ioi 0 ×ˢ Icc r R) := by
    simpa only [dirichletBesselProfile_def, Nat.cast_zero] using continuousOn_besselCross hr 0 0
  have hu₁_c : ContinuousOn (fun x : ℝ × ℝ ↦ dirichletQuasiDeriv r x.1 x.2)
      (Ioi 0 ×ˢ Icc r R) :=
    (continuousOn_fst.neg.mul continuousOn_snd).mul
      (by simpa only [Nat.cast_zero, Nat.cast_one] using continuousOn_besselCross hr 0 1)
  have heng := prufer_ground_state_engine hR (continuousOn_id : ContinuousOn (fun t : ℝ ↦ t) _)
    (fun _ ht ↦ hr.trans_le ht.1) (Or.inl rfl) hu_c hu₁_c
    (fun _ hk ↦ isSturmLiouvilleSolOn_dirichletQuasiDeriv hr hk)
    (fun _ hk ↦ ⟨2 / Real.pi, by positivity, dirichletQuasiDeriv_init hr hk⟩)
  have hdet_eq : ∀ k, dirichletBesselProfile r k R = besselDirichletDet r R k := fun k ↦ by
    rw [dirichletBesselProfile_def, besselDirichletDet_def]; ring
  rw [show {k : ℝ | 0 < k ∧ dirichletBesselProfile r k R = 0} =
      {k : ℝ | 0 < k ∧ besselDirichletDet r R k = 0} from
    Set.ext fun _ ↦ by simp [hdet_eq], ← dirichletBesselRoot_def] at heng
  refine ⟨heng.1, heng.2.1, heng.2.2.1, (hdet_eq _).symm.trans heng.2.2.2.1,
    fun k hk hlt ↦ hdet_eq k ▸ heng.2.2.2.2.1 k hk hlt,
    fun k hk h0 ↦ heng.2.2.2.2.2.1 k hk ((hdet_eq k).trans h0), heng.2.2.2.2.2.2⟩

/-- Strict positivity of `dirichletBesselRoot r R` for `0 < r < R`. -/
theorem dirichletBesselRoot_pos {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    0 < dirichletBesselRoot r R := (dirichlet_engine_spec hr hR).2.1

/-- `dirichletBesselRoot r R` satisfies the Dirichlet Bessel determinant equation
(`eq:kEqGeneral`). -/
theorem besselDirichletDet_dirichletBesselRoot {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    besselDirichletDet r R (dirichletBesselRoot r R) = 0 :=
  (dirichlet_engine_spec hr hR).2.2.2.1

/-- Strict positivity of `besselDirichletDet r R k` below the first positive root
`dirichletBesselRoot r R`. -/
theorem besselDirichletDet_pos_of_lt {r R k : ℝ} (hr : 0 < r) (hR : r < R)
    (hk : 0 < k) (hlt : k < dirichletBesselRoot r R) : 0 < besselDirichletDet r R k :=
  (dirichlet_engine_spec hr hR).2.2.2.2.1 k hk hlt

/-- Minimality of `dirichletBesselRoot r R` among positive zeros of `besselDirichletDet r R`. -/
theorem dirichletBesselRoot_le_of_besselDirichletDet_eq_zero {r R k : ℝ}
    (hr : 0 < r) (hR : r < R) (hk : 0 < k) (h0 : besselDirichletDet r R k = 0) :
    dirichletBesselRoot r R ≤ k :=
  (dirichlet_engine_spec hr hR).2.2.2.2.2.1 k hk h0

/-- Strict positivity of the Dirichlet ground-state Bessel profile on `Ioo r R`. -/
theorem dirichletBesselProfile_root_pos {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {ρ : ℝ} (hρ : ρ ∈ Ioo r R) :
    0 < dirichletBesselProfile r (dirichletBesselRoot r R) ρ :=
  (dirichlet_engine_spec hr hR).2.2.2.2.2.2 ρ hρ

/-- Inner-boundary vanishing of `dirichletBesselProfile` at `ρ = r`. -/
theorem dirichletBesselProfile_root_left {r R : ℝ} :
    dirichletBesselProfile r (dirichletBesselRoot r R) r = 0 := by
  rw [dirichletBesselProfile_def]; ring

/-- Outer-boundary vanishing of `dirichletBesselProfile` at `ρ = R`. -/
theorem dirichletBesselProfile_root_right {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    dirichletBesselProfile r (dirichletBesselRoot r R) R = 0 := by
  have h := besselDirichletDet_dirichletBesselRoot hr hR
  rw [besselDirichletDet_def] at h; rw [dirichletBesselProfile_def]; linarith

/-- Scale invariance `dirichletBesselRoot r R = dirichletBesselRoot (r / R) 1 / R`. -/
theorem dirichletBesselRoot_scale {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    dirichletBesselRoot r R = dirichletBesselRoot (r / R) 1 / R := by
  have hRp : 0 < R := hr.trans hR
  have h1 : 0 < r / R := div_pos hr hRp
  have h2 : r / R < 1 := (div_lt_one hRp).2 hR
  refine le_antisymm (dirichletBesselRoot_le_of_besselDirichletDet_eq_zero hr hR
      (div_pos (dirichletBesselRoot_pos h1 h2) hRp) (by
        rw [besselDirichletDet_scale r hRp.ne', div_mul_cancel₀ _ hRp.ne']
        exact besselDirichletDet_dirichletBesselRoot h1 h2))
    ((div_le_iff₀ hRp).2 (dirichletBesselRoot_le_of_besselDirichletDet_eq_zero h1 h2
      (mul_pos (dirichletBesselRoot_pos hr hR) hRp) (by
        rw [← besselDirichletDet_scale r hRp.ne']
        exact besselDirichletDet_dirichletBesselRoot hr hR)))

private lemma besselJ_natCast_pos_of_lt_first_zero (n : ℕ) {x : ℝ}
    (hx : 0 < x) (hlt : x < Real.besselJNatZero n 1) : 0 < Real.besselJ (n : ℝ) x := by
  rw [Real.besselJ_natCast_eq_pow_mul_besselJReduced]
  refine mul_pos (pow_pos (half_pos hx) n) ?_
  by_contra hle; push Not at hle
  have h0 : 0 < Real.besselJReduced n (0 ^ 2) := by
    rw [zero_pow two_ne_zero, Real.besselJReduced_zero]; positivity
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hx.le
    ((Real.contDiff_besselJReduced n).continuous.comp (continuous_pow 2)).continuousOn ⟨hle, h0.le⟩
  dsimp only [Function.comp_apply] at hfc
  rcases hc.1.eq_or_lt with rfl | hc_pos
  · exact h0.ne' hfc
  · have hle1 : Real.besselJNatZero n 1 ≤ c := by
      rw [Real.besselJNatZero_succ, Real.besselJNatZero_zero]
      exact csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩
        ⟨hc_pos, by rw [Real.besselJ_natCast_eq_pow_mul_besselJReduced, hfc, mul_zero]⟩
    linarith [hc.2]

private lemma besselJ_zero_one_prufer_phase_le_pi {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    let j₀₁ := Real.besselJNatZero 0 1
    ∃ r_v θ_v : ℝ → ℝ,
      ODE.IsPruferSolOn (fun t ↦ t) (fun t ↦ j₀₁ ^ 2 * t) r_v θ_v (Icc r 1) ∧
        Real.pi / 2 < θ_v r ∧ θ_v 1 ≤ Real.pi := by
  set j₀₁ := Real.besselJNatZero 0 1
  have hj₀₁ : 0 < j₀₁ := Real.besselJNatZero_pos 0 le_rfl
  have hj₀₁_lt := (Real.besselJNatZero_lt_succ_order_lt_succ 0 le_rfl).1
  set v : ℝ → ℝ := fun t ↦ Real.besselJ 0 (j₀₁ * t)
  set v₁ : ℝ → ℝ := fun t ↦ -j₀₁ * t * Real.besselJ 1 (j₀₁ * t)
  have hv_sl : ODE.IsSturmLiouvilleSolOn (fun t ↦ t) (fun t ↦ j₀₁ ^ 2 * t) v v₁ (Icc r 1) := by
    refine ODE.isSturmLiouvilleSolOn_iff.2 fun t ht ↦ ⟨hr.trans_le ht.1, ?_, ?_⟩
    · exact ((Real.hasDerivAt_besselJ_zero (j₀₁ * t)).comp t
        (by simpa using (hasDerivAt_id' t).const_mul j₀₁)).hasDerivWithinAt.congr_deriv
        (by dsimp only [v₁]; field_simp [(hr.trans_le ht.1).ne'])
    · rw [show v₁ = fun s ↦ -j₀₁ * (s ^ 1 * Real.besselJ ((1 : ℕ) : ℝ) (j₀₁ * s)) from
        funext fun s ↦ by dsimp only [v₁]; simp; ring]
      exact ((hasDerivAt_pow_mul_besselJ (m := 1) le_rfl hj₀₁ (hr.trans_le ht.1)).const_mul
        (-j₀₁)).hasDerivWithinAt.congr_deriv (by dsimp only [v]; simp; ring)
  have hvr_pos : 0 < v r := by
    simpa only [v, Nat.cast_zero] using
      besselJ_natCast_pos_of_lt_first_zero 0 (mul_pos hj₀₁ hr) (by nlinarith)
  have hv₁r_neg : v₁ r < 0 := by
    have hJ1 : 0 < Real.besselJ 1 (j₀₁ * r) := by
      simpa only [Nat.cast_one] using
        besselJ_natCast_pos_of_lt_first_zero 1 (mul_pos hj₀₁ hr) (by nlinarith)
    dsimp only [v₁]; nlinarith [mul_pos hj₀₁ hr]
  set r₀ := Real.sqrt (v r ^ 2 + v₁ r ^ 2)
  have hr₀ : 0 < r₀ := Real.sqrt_pos.2 (by positivity)
  set c₀ := v₁ r / r₀
  have hc₀_neg : c₀ < 0 := div_neg_of_neg_of_pos hv₁r_neg hr₀
  have hc₀_gt : -1 < c₀ := (lt_div_iff₀ hr₀).2 <| by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ v r ^ 2 + v₁ r ^ 2), sq_pos_of_pos hvr_pos]
  set θ₀ := Real.arccos c₀
  have hθ₀_gt : Real.pi / 2 < θ₀ :=
    Real.arccos_zero ▸ Real.arccos_lt_arccos hc₀_gt.le hc₀_neg zero_le_one
  have hθ₀_lt : θ₀ < Real.pi :=
    Real.arccos_neg_one ▸ Real.arccos_lt_arccos le_rfl hc₀_gt (hc₀_neg.le.trans zero_le_one)
  have hv_init : v r = r₀ * Real.sin θ₀ := by
    rw [Real.sin_arccos, show 1 - c₀ ^ 2 = (v r / r₀) ^ 2 by
        have hsq := Real.sq_sqrt (by positivity : 0 ≤ v r ^ 2 + v₁ r ^ 2)
        dsimp only [c₀]; field_simp [hr₀.ne']; linarith,
      Real.sqrt_sq (div_pos hvr_pos hr₀).le, mul_div_cancel₀ _ hr₀.ne']
  have hv₁_init : v₁ r = r₀ * Real.cos θ₀ := by
    rw [Real.cos_arccos hc₀_gt.le (hc₀_neg.le.trans zero_le_one), mul_div_cancel₀ _ hr₀.ne']
  obtain ⟨rv, θv, hv_pr, hθvr, _, hv_pol⟩ := exists_isPruferSolOn_of_isSturmLiouvilleSolOn hr1.le
    continuousOn_id (continuousOn_const.mul continuousOn_id) hv_sl hr₀ hv_init hv₁_init
  refine ⟨rv, θv, hv_pr, hθvr.symm ▸ hθ₀_gt, ?_⟩
  by_contra hgt; push Not at hgt
  obtain ⟨s, hs, hθvs⟩ := intermediate_value_Icc hr1.le hv_pr.continuousOn_phase
    ⟨hθvr.symm ▸ hθ₀_lt.le, hgt.le⟩
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun heq ↦ hgt.ne (heq ▸ hθvs).symm
  have hvs_pos : 0 < v s := by
    simpa only [v, Nat.cast_zero] using
      besselJ_natCast_pos_of_lt_first_zero 0 (mul_pos hj₀₁ (hr.trans_le hs.1)) (by nlinarith)
  exact hvs_pos.ne' (by rw [(hv_pol s hs).1, hθvs, Real.sin_pi, mul_zero])

private lemma root_gt_of_prufer_phase_lt {Φ : ℝ → ℝ} {root j : ℝ}
    (hmono : StrictMonoOn Φ (Ioi 0)) (hroot : 0 < root) (hj : 0 < j)
    (hπ : Φ root = Real.pi) (hΦ_lt : Φ j < Real.pi) : j < root := by
  by_contra hle; push Not at hle
  rcases hle.eq_or_lt with heq | hlt
  · exact hΦ_lt.ne (heq ▸ hπ)
  · linarith [hmono hroot hj hlt]

/-- Strict lower bound `j_{0,1} < κ_{1,1}(r, 1)` for every annulus radius `0 < r < 1`. -/
theorem besselJNatZero_lt_kappaFirst_one {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Real.besselJNatZero 0 1 < kappaFirst 1 r 1 := by
  set j₀₁ := Real.besselJNatZero 0 1
  have hj₀₁ : 0 < j₀₁ := Real.besselJNatZero_pos 0 le_rfl
  obtain ⟨_, θv, hv_pr, hθvr_gt, hθv_le⟩ := besselJ_zero_one_prufer_phase_le_pi hr hr1
  have hq_c : ContinuousOn (fun t : ℝ ↦ j₀₁ ^ 2 * t) (Icc r 1) :=
    continuousOn_const.mul continuousOn_id
  have hmix := mixed_engine_spec (m := 1) le_rfl hr hr1
  obtain ⟨hl, hr0⟩ := mixedQuasiDeriv_init (m := 1) le_rfl hr hj₀₁
  have hsl1 : ODE.IsSturmLiouvilleSolOn (fun t : ℝ ↦ t) (fun t : ℝ ↦ j₀₁ ^ 2 * t)
      (mixedBesselProfile 1 r j₀₁) (mixedQuasiDeriv 1 r j₀₁) (Icc r 1) := by
    have h0 := isSturmLiouvilleSolOn_mixedQuasiDeriv (m := 1) le_rfl hr hj₀₁ (R := 1)
    simpa only [Nat.mul_one, Nat.reduceSub, pow_one] using h0
  have hm_pr := isPruferSolOn_pruferPhase hr1.le continuousOn_id hq_c hsl1
    (r₀ := 2 / (Real.pi * j₀₁ * r ^ 1)) (θ₀ := Real.pi / 2) (by positivity) hl hr0
  have hp_eq : (fun t : ℝ ↦ t ^ (2 * 1 - 1)) = fun t ↦ t := funext fun t ↦ by simp
  have hq_eq : (fun t : ℝ ↦ j₀₁ ^ 2 * t ^ (2 * 1 - 1)) = fun t ↦ j₀₁ ^ 2 * t :=
    funext fun t ↦ by simp
  have hΦ_lt : pruferPhase (fun t ↦ t ^ (2 * 1 - 1)) (fun t ↦ j₀₁ ^ 2 * t ^ (2 * 1 - 1))
      (mixedBesselProfile 1 r j₀₁) (mixedQuasiDeriv 1 r j₀₁) r 1 (Real.pi / 2) 1 < Real.pi := by
    rw [hp_eq, hq_eq]
    exact (prufer_phase_strictMono_of_init_lt hr1.le continuousOn_id hq_c hm_pr.1 hv_pr
      (by rw [hm_pr.2.1]; exact hθvr_gt)).trans_le hθv_le
  exact root_gt_of_prufer_phase_lt hmix.1 hmix.2.1 hj₀₁ hmix.2.2.1 hΦ_lt

/-- Strict lower bound `j_{0,1} < k_1(r, 1)` for every annulus radius `0 < r < 1`. -/
theorem besselJNatZero_lt_dirichletBesselRoot_one {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Real.besselJNatZero 0 1 < dirichletBesselRoot r 1 := by
  set j₀₁ := Real.besselJNatZero 0 1
  have hj₀₁ : 0 < j₀₁ := Real.besselJNatZero_pos 0 le_rfl
  obtain ⟨_, θv, hv_pr, hθvr_gt, hθv_le⟩ := besselJ_zero_one_prufer_phase_le_pi hr hr1
  have hq_c : ContinuousOn (fun t : ℝ ↦ j₀₁ ^ 2 * t) (Icc r 1) :=
    continuousOn_const.mul continuousOn_id
  have hdir := dirichlet_engine_spec hr hr1
  obtain ⟨hl, hr0⟩ := dirichletQuasiDeriv_init hr hj₀₁
  have hd_pr := isPruferSolOn_pruferPhase hr1.le continuousOn_id hq_c
    (isSturmLiouvilleSolOn_dirichletQuasiDeriv hr hj₀₁) (r₀ := 2 / Real.pi) (θ₀ := 0)
    (by positivity) hl hr0
  have hΦ_lt : pruferPhase (fun t ↦ t) (fun t ↦ j₀₁ ^ 2 * t)
      (dirichletBesselProfile r j₀₁) (dirichletQuasiDeriv r j₀₁) r 1 0 1 < Real.pi :=
    (prufer_phase_strictMono_of_init_lt hr1.le continuousOn_id hq_c hd_pr.1 hv_pr
      (by rw [hd_pr.2.1]; exact (half_pos Real.pi_pos).trans hθvr_gt)).trans_le hθv_le
  exact root_gt_of_prufer_phase_lt hdir.1 hdir.2.1 hj₀₁ hdir.2.2.1 hΦ_lt

private lemma besselJ_zero_neg_of_Ioo {κ : ℝ} (hgt : Real.besselJNatZero 0 1 < κ)
    (hlt : κ < Real.besselJNatZero 0 2) : Real.besselJ 0 κ < 0 := by
  set j₀₁ := Real.besselJNatZero 0 1
  have hj₀₁ : 0 < j₀₁ := Real.besselJNatZero_pos 0 le_rfl
  have hJ1 : 0 < Real.besselJ 1 j₀₁ := by
    simpa only [Nat.cast_one] using besselJ_natCast_pos_of_lt_first_zero 1 hj₀₁
      (Real.besselJNatZero_lt_succ_order_lt_succ 0 le_rfl).1
  have hshift : Tendsto (fun x : ℝ ↦ x - j₀₁) (𝓝[>] j₀₁) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using ((tendsto_id : Tendsto id (𝓝 j₀₁) (𝓝 j₀₁)).sub
      (tendsto_const_nhds (x := j₀₁))).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ hx ↦ sub_pos.2 hx⟩
  have hslope : Tendsto (fun x ↦ (Real.besselJ 0 x - Real.besselJ 0 j₀₁) / (x - j₀₁))
      (𝓝[>] j₀₁) (𝓝 (-Real.besselJ 1 j₀₁)) := by
    simpa [Function.comp_def, slope_def_field, inv_mul_eq_div, add_sub_cancel] using
      (Real.hasDerivAt_besselJ_zero j₀₁).tendsto_slope_zero_right.comp hshift
  obtain ⟨x₀, hx₀_neg, hx₀_m⟩ :=
    ((hslope.eventually (isOpen_Iio.mem_nhds (neg_lt_zero.2 hJ1))).and (Ioo_mem_nhdsGT hgt)).exists
  have hJ0_x₀ : Real.besselJ 0 x₀ < 0 := by
    rw [show Real.besselJ 0 j₀₁ = 0 by
      simpa only [Nat.cast_zero] using Real.besselJ_besselJNatZero 0 le_rfl, sub_zero] at hx₀_neg
    exact (div_neg_iff.1 hx₀_neg).elim (fun h ↦ (not_lt.2 (sub_pos.2 hx₀_m.1).le h.2).elim) (·.1)
  by_contra hge; push Not at hge
  have hJ0_c : Continuous (Real.besselJ 0) := by
    simpa only [Nat.cast_zero] using Real.continuous_besselJ_natCast 0
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hx₀_m.2.le hJ0_c.continuousOn ⟨hJ0_x₀.le, hge⟩
  obtain ⟨k, _, rfl⟩ := (Real.besselJ_natCast_eq_zero_iff_exists_besselJNatZero 0
    (hj₀₁.trans (hx₀_m.1.trans_le hc.1))).1 (by simpa using hfc)
  have h1 : 1 < k := (Real.strictMono_besselJNatZero 0).lt_iff_lt.1 (hx₀_m.1.trans_le hc.1)
  have h2 : k < 2 := (Real.strictMono_besselJNatZero 0).lt_iff_lt.1 (hc.2.trans_lt hlt)
  omega

private lemma tendsto_mul_nhdsGT_zero {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun r : ℝ ↦ κ * r) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨by simpa using ((tendsto_const_nhds (x := κ)).mul
    (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)))).mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun _ hr ↦ mul_pos hκ hr⟩

private lemma tendsto_mul_besselMixedDet_one_nhdsGT_zero {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun r : ℝ ↦ (κ * r) * besselMixedDet 1 r 1 κ) (𝓝[>] 0)
      (𝓝 ((2 / Real.pi) * Real.besselJ 0 κ)) := by
  have hJ1c : Continuous (Real.besselJ 1) := by
    simpa only [Nat.cast_one] using Real.continuous_besselJ_natCast 1
  have hcont1 : Continuous (fun x : ℝ ↦ x * Real.besselJ 1 x) := continuous_id.mul hJ1c
  have h1 : Tendsto (fun x : ℝ ↦ x * Real.besselJ 1 x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hcont1.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x : ℝ ↦ x * Real.besselYInt 1 x) (𝓝[>] 0) (𝓝 (-(2 / Real.pi))) := by
    simpa [neg_div] using Real.tendsto_pow_mul_besselYInt_natCast (m := 1) le_rfl
  refine ((((h1.comp (tendsto_mul_nhdsGT_zero hκ)).mul_const (Real.besselYInt 0 κ)).sub
    ((h2.comp (tendsto_mul_nhdsGT_zero hκ)).mul_const (Real.besselJ 0 κ))).congr fun r ↦ by
      simp only [Function.comp_apply, besselMixedDet_one, mul_one]; ring).trans (by simp)

private lemma tendsto_besselYInt_zero_nhdsGT_zero :
    Tendsto (Real.besselYInt 0) (𝓝[>] 0) atBot := by
  have hev : Real.besselYInt 0 =ᶠ[𝓝[>] 0] fun x ↦
      2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant) * Real.besselJ 0 x -
        1 / Real.pi * Real.besselYSeriesNat 0 x := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [Real.besselYInt_zero_order, Real.besselYNat_of_pos 0 hx, Real.besselYSingularNat_zero,
      Nat.cast_zero, mul_zero, sub_zero]
  have hhalf : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    (tendsto_mul_nhdsGT_zero (half_pos zero_lt_one)).congr fun x ↦ by ring
  have hJ0c : Continuous (Real.besselJ 0) := by
    simpa only [Nat.cast_zero] using Real.continuous_besselJ_natCast 0
  have hJ0 : Tendsto (Real.besselJ 0) (𝓝[>] 0) (𝓝 1) := by
    simpa [Real.besselJ_zero_zero] using (hJ0c.tendsto 0).mono_left nhdsWithin_le_nhds
  have hser : Tendsto (Real.besselYSeriesNat 0) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.besselYSeriesNat_at_zero] using
      ((Real.continuous_besselYSeriesNat 0).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [tendsto_congr' hev, Filter.tendsto_atBot]; intro B
  filter_upwards [hJ0.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hser.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)),
    (Real.tendsto_log_nhdsGT_zero.comp hhalf).eventually (eventually_le_atBot
      (Real.pi * min B 0 - Real.eulerMascheroniConstant - 1))] with x hJx hSx hLx
  have hLx' : Real.log (x / 2) ≤ Real.pi * min B 0 - Real.eulerMascheroniConstant - 1 := hLx
  have hl1 : 2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant) ≤
      2 * min B 0 - 2 / Real.pi := by
    calc 2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant)
        ≤ 2 / Real.pi * (Real.pi * min B 0 - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * min B 0 - 2 / Real.pi := by field_simp [Real.pi_ne_zero]
  have hneg : 2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant) ≤ 0 :=
    hl1.trans (by linarith [min_le_right B 0, div_pos zero_lt_two Real.pi_pos])
  have hterm1 := ((mul_le_mul_of_nonpos_left hJx.le hneg).trans
    (mul_le_mul_of_nonneg_right hl1 (by norm_num))).trans_eq (by ring :
    (2 * min B 0 - 2 / Real.pi) * (1 / 2) = min B 0 - 1 / Real.pi)
  have hterm2 := mul_le_mul_of_nonneg_left hSx.le (by positivity : 0 ≤ 1 / Real.pi)
  linarith [min_le_left B 0]

private lemma eventually_besselDirichletDet_one_neg_nhdsGT_zero {κ : ℝ} (hκ : 0 < κ)
    (hJ : Real.besselJ 0 κ < 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, besselDirichletDet r 1 κ < 0 := by
  have hJ0c : Continuous (Real.besselJ 0) := by
    simpa only [Nat.cast_zero] using Real.continuous_besselJ_natCast 0
  have h1 : Tendsto (fun r : ℝ ↦ Real.besselJ 0 (κ * r) * Real.besselYInt 0 κ)
      (𝓝[>] 0) (𝓝 (Real.besselYInt 0 κ)) := by
    simpa [Real.besselJ_zero_zero] using
      (((hJ0c.tendsto 0).mono_left nhdsWithin_le_nhds).comp
        (tendsto_mul_nhdsGT_zero hκ)).mul_const (Real.besselYInt 0 κ)
  set M := Real.besselYInt 0 κ + 1
  filter_upwards [h1.eventually (Iio_mem_nhds (by linarith : Real.besselYInt 0 κ < M)),
    (tendsto_besselYInt_zero_nhdsGT_zero.comp (tendsto_mul_nhdsGT_zero hκ)).eventually
      (eventually_le_atBot ((M + 1) / Real.besselJ 0 κ))] with r hr1 hr2
  rw [besselDirichletDet_def, mul_one]
  have hr2' : M + 1 ≤ Real.besselJ 0 κ * Real.besselYInt 0 (κ * r) := by
    have h := mul_le_mul_of_nonpos_left hr2 hJ.le; rwa [mul_div_cancel₀ _ hJ.ne] at h
  linarith

private lemma tendsto_besselRoot_one_nhdsGT_zero (root : ℝ → ℝ) (det : ℝ → ℝ → ℝ)
    (hgt : ∀ {r : ℝ}, 0 < r → r < 1 → Real.besselJNatZero 0 1 < root r)
    (hpos : ∀ {r : ℝ}, 0 < r → r < 1 → 0 < det r (Real.besselJNatZero 0 1))
    (hcont : ∀ {r : ℝ}, 0 < r → r < 1 → ContinuousOn (det r) (Ioi 0))
    (hle : ∀ {r k : ℝ}, 0 < r → r < 1 → 0 < k → det r k = 0 → root r ≤ k)
    (hneg : ∀ {κ : ℝ}, Real.besselJNatZero 0 1 < κ → κ < Real.besselJNatZero 0 2 →
      Real.besselJ 0 κ < 0 → ∀ᶠ r in 𝓝[>] 0, det r κ < 0) :
    Tendsto root (𝓝[>] 0) (𝓝 (Real.besselJNatZero 0 1)) := by
  set j₀₁ := Real.besselJNatZero 0 1; set j₀₂ := Real.besselJNatZero 0 2
  have hj₀₁ : 0 < j₀₁ := Real.besselJNatZero_pos 0 le_rfl
  have hj_lt : j₀₁ < j₀₂ := Real.strictMono_besselJNatZero 0 (by omega)
  rw [Metric.tendsto_nhds]; intro ε hε
  set δ := min (ε / 2) ((j₀₂ - j₀₁) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.2 hj_lt))
  set κ₁ := j₀₁ + δ
  have hκ₁_gt : j₀₁ < κ₁ := by linarith
  have hκ₁_lt : κ₁ < j₀₂ := by linarith [min_le_right (ε / 2) ((j₀₂ - j₀₁) / 2)]
  filter_upwards [hneg hκ₁_gt hκ₁_lt (besselJ_zero_neg_of_Ioo hκ₁_gt hκ₁_lt),
    Ioo_mem_nhdsGT zero_lt_one] with r hdet_κ₁ ⟨hr0, hr1⟩
  have hlt := hgt hr0 hr1
  obtain ⟨k₀, hk₀, hdet0⟩ := intermediate_value_Icc' hκ₁_gt.le
    ((hcont hr0 hr1).mono fun _ hk ↦ hj₀₁.trans_le hk.1) ⟨hdet_κ₁.le, (hpos hr0 hr1).le⟩
  have hle' : root r ≤ κ₁ := (hle hr0 hr1 (hj₀₁.trans_le hk₀.1) hdet0).trans hk₀.2
  rw [Real.dist_eq, abs_of_pos (sub_pos.2 hlt)]
  linarith [min_le_left (ε / 2) ((j₀₂ - j₀₁) / 2)]

/-- **Unit-disk limit** (`rem:graph-scaling`): as the inner annulus radius `r → 0⁺`,
`kappaFirst 1 r 1 → Real.besselJNatZero 0 1`. -/
theorem tendsto_kappaFirst_one_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ kappaFirst 1 r 1) (𝓝[>] 0) (𝓝 (Real.besselJNatZero 0 1)) :=
  tendsto_besselRoot_one_nhdsGT_zero (fun r ↦ kappaFirst 1 r 1) (fun r ↦ besselMixedDet 1 r 1)
    besselJNatZero_lt_kappaFirst_one
    (fun hr0 hr1 ↦ (mixed_engine_spec (m := 1) le_rfl hr0 hr1).2.2.2.2.1 _
      (Real.besselJNatZero_pos 0 le_rfl) (besselJNatZero_lt_kappaFirst_one hr0 hr1))
    (fun {r} hr0 hr1 ↦ ((continuousOn_besselCross (R := 1) hr0 1 0).comp
      (continuousOn_id.prodMk continuousOn_const) fun _ hκ ↦ ⟨hκ, hr1.le, le_rfl⟩).congr
      fun _ _ ↦ by simp [besselMixedDet_one])
    (fun hr0 hr1 hk h0 ↦ kappaFirst_le_of_besselMixedDet_eq_zero le_rfl hr0 hr1 hk h0)
    fun {κ₁} hκ₁_gt _ hJ0_neg ↦ by
      have hκ₁_pos : 0 < κ₁ := (Real.besselJNatZero_pos 0 le_rfl).trans hκ₁_gt
      filter_upwards [(tendsto_mul_besselMixedDet_one_nhdsGT_zero hκ₁_pos).eventually
        (isOpen_Iio.mem_nhds (mul_neg_of_pos_of_neg (by positivity) hJ0_neg)),
        self_mem_nhdsWithin] with r hr_neg (hr0 : 0 < r)
      exact neg_of_mul_neg_right hr_neg (mul_pos hκ₁_pos hr0).le

/-- **Unit-disk limit for $k_1(r, 1)$**: as the inner annulus radius `r → 0⁺`,
`dirichletBesselRoot r 1 → Real.besselJNatZero 0 1`. -/
theorem tendsto_dirichletBesselRoot_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ dirichletBesselRoot r 1) (𝓝[>] 0) (𝓝 (Real.besselJNatZero 0 1)) :=
  tendsto_besselRoot_one_nhdsGT_zero (fun r ↦ dirichletBesselRoot r 1)
    (fun r ↦ besselDirichletDet r 1) besselJNatZero_lt_dirichletBesselRoot_one
    (fun hr0 hr1 ↦ besselDirichletDet_pos_of_lt hr0 hr1 (Real.besselJNatZero_pos 0 le_rfl)
      (besselJNatZero_lt_dirichletBesselRoot_one hr0 hr1))
    (fun {r} hr0 hr1 ↦ ((continuousOn_besselCross (R := 1) hr0 0 0).comp
      (continuousOn_id.prodMk continuousOn_const) fun _ hκ ↦ ⟨hκ, hr1.le, le_rfl⟩).congr
      fun _ _ ↦ by simp [besselDirichletDet_def]; ring)
    (fun hr0 hr1 hk h0 ↦ dirichletBesselRoot_le_of_besselDirichletDet_eq_zero hr0 hr1 hk h0)
    fun hκ₁_gt _ hJ0_neg ↦ eventually_besselDirichletDet_one_neg_nhdsGT_zero
      ((Real.besselJNatZero_pos 0 le_rfl).trans hκ₁_gt) hJ0_neg

end Papers.arxiv_2602_13734

end
