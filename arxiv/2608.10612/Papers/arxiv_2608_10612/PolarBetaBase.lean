module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2608_10612.PolarBetaHelper

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Group.Integral

/-!
# Euclidean Ball Polar-Beta Integration Base

General `d`-dimensional Euclidean ball polar-Beta integration identity from Section 5.3 of
*Morrey's Derivation of Hydrodynamics from Statistical Mechanics: A Modern Exposition*
(`arXiv:2608.10612`), separated from `Defs`, matrix determinants, and Beta-distribution imports.
Full-space `Space3` and 2D disk corollaries follow in `PolarBetaIntegrals.lean`.

## Main declarations

* `Papers.«arxiv-2608.10612».setIntegral_sub_sq_norm_eq_euclidean`:
  Euclidean ball polar-Beta integral `∫_{B(a, √(R/α))} (R - α ‖v - a‖²)^p` for `p > -1`,
  `p + d / 2 > 0`, `R ≥ 0`, `α > 0`.

## Source correspondence

* `main.tex` (`arXiv:2608.10612`, Section 5.3 `(5.14)`–`(5.16)`,
  lines 1246–1301): `setIntegral_sub_sq_norm_eq_euclidean`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Real Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

private lemma toSphere_real_univ_euclidean {d : ℕ} [NeZero d] :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ =
      2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  have hd : 0 < d := NeZero.pos d
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h1 := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (R := 1)
  have hint_s : ∫ s in Set.Ioo (0 : ℝ) 1,
      s ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) = (d : ℝ)⁻¹ := by
    rw [finrank_euclideanSpace, Fintype.card_fin, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow, Nat.sub_add_cancel hd,
      one_pow, zero_pow hd.ne', sub_zero, Nat.cast_sub hd, Nat.cast_one, sub_add_cancel, one_div]
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) =
      Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    rw [Measure.real_def, EuclideanSpace.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
      Fintype.card_fin, ENNReal.toReal_ofReal (by positivity)]
  rw [hint_s, hball] at h1
  have hsqrt : Real.sqrt Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; congr 1; ring
  have hgam : Real.Gamma ((d : ℝ) / 2 + 1) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_add_one (by positivity)
  have hmul : (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ =
      (d : ℝ) * (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) := by
    calc _ = (d : ℝ) * ((d : ℝ)⁻¹ *
            (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ) := by
          field_simp [hd_ne]
      _ = _ := by rw [h1]
  rw [hmul, hsqrt, hgam]; field_simp [hd_ne]

/-- Polar-Beta integral over a Euclidean ball of radius `√(R / α)` in dimension `d ≥ 1` for any
exponent `p > -1` satisfying `0 < p + d / 2`. -/
theorem setIntegral_sub_sq_norm_eq_euclidean {d : ℕ} [NeZero d] {p R α : ℝ}
    (hp : -1 < p) (hpd : 0 < p + (d : ℝ) / 2) (hR : 0 ≤ R) (hα : 0 < α)
    (a : EuclideanSpace ℝ (Fin d)) :
    ∫ v in Metric.ball a (Real.sqrt (R / α)), (R - α * ‖v - a‖ ^ 2) ^ p =
      (Real.pi / α) ^ ((d : ℝ) / 2) *
        (Real.Gamma (p + 1) / Real.Gamma (p + (d : ℝ) / 2 + 1)) * R ^ (p + (d : ℝ) / 2) := by
  have hd : 0 < d := NeZero.pos d
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · simp [Real.zero_rpow hpd.ne']
  set r₀ : ℝ := Real.sqrt (R / α)
  have hr₀_sq : r₀ ^ 2 = R / α := Real.sq_sqrt (div_pos hR_pos hα).le
  let ϕ : ℝ → ℝ := fun s ↦ (α / R) * s ^ 2
  let g : ℝ → ℝ := fun u ↦ u ^ ((d : ℝ) / 2 - 1) * (1 - u) ^ p
  have him : ϕ '' Set.Ioo 0 r₀ = Set.Ioo 0 1 := by
    ext u; constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨mul_pos (div_pos hα hR_pos) (sq_pos_of_pos hs.1), ?_⟩
      have hs2 : s ^ 2 < R / α := hr₀_sq ▸ pow_lt_pow_left₀ hs.2 hs.1.le (by norm_num : 2 ≠ 0)
      calc (α / R) * s ^ 2 < (α / R) * (R / α) := mul_lt_mul_of_pos_left hs2 (div_pos hα hR_pos)
        _ = 1 := by field_simp [hR_pos.ne', hα.ne']
    · intro hu; have huR : 0 < u * R / α := div_pos (mul_pos hu.1 hR_pos) hα
      refine ⟨Real.sqrt (u * R / α), ⟨Real.sqrt_pos.mpr huR, Real.sqrt_lt_sqrt huR.le
        (by calc u * R / α < 1 * R / α := by gcongr; exact hu.2
          _ = R / α := by ring)⟩, ?_⟩
      dsimp only [ϕ]; rw [Real.sq_sqrt huR.le]; field_simp [hR_pos.ne', hα.ne']
  have hderiv : ∀ s ∈ Set.Ioo 0 r₀, HasDerivWithinAt ϕ (2 * (α / R) * s) (Set.Ioo 0 r₀) s :=
    fun s _ ↦ (((hasDerivAt_pow 2 s).const_mul (α / R)).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : Set.InjOn ϕ (Set.Ioo 0 r₀) := fun s₁ hs₁ s₂ hs₂ h ↦
    (sq_eq_sq₀ hs₁.1.le hs₂.1.le).mp (mul_left_cancel₀ (div_pos hα hR_pos).ne' h)
  have hC_pos : 0 < 2 * (α / R) ^ ((d : ℝ) / 2) * R ^ (-p) := by positivity
  have hscale : ∀ s ∈ Set.Ioo 0 r₀, |2 * (α / R) * s| • g (ϕ s) =
      (2 * (α / R) ^ ((d : ℝ) / 2) * R ^ (-p)) * (s ^ (d - 1) * (R - α * s ^ 2) ^ p) := by
    intro s hs; have hs_pos := hs.1
    have hsub_pos : 0 < R - α * s ^ 2 := by
      have hs2 : s ^ 2 < R / α := hr₀_sq ▸ pow_lt_pow_left₀ hs.2 hs_pos.le (by norm_num : 2 ≠ 0)
      linarith [(lt_div_iff₀' hα).mp hs2]
    have hs_pow : s * s ^ ((d : ℝ) - 2) = s ^ (d - 1) := by
      nth_rw 1 [← Real.rpow_one s]
      rw [← Real.rpow_add hs_pos, show (1 : ℝ) + ((d : ℝ) - 2) = ((d - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub hd, Nat.cast_one]; ring, Real.rpow_natCast]
    have haR : (α / R) * (α / R) ^ ((d : ℝ) / 2 - 1) = (α / R) ^ ((d : ℝ) / 2) := by
      nth_rw 1 [← Real.rpow_one (α / R)]
      rw [← Real.rpow_add (div_pos hα hR_pos)]; congr 1; ring
    rw [smul_eq_mul, abs_of_pos (by positivity)]; dsimp only [g, ϕ]
    rw [show 1 - (α / R) * s ^ 2 = (R - α * s ^ 2) / R by field_simp [hR_pos.ne'],
      Real.mul_rpow (div_pos hα hR_pos).le (sq_nonneg s), Real.div_rpow hsub_pos.le hR_pos.le,
      show ((s ^ 2 : ℝ) ^ ((d : ℝ) / 2 - 1)) = s ^ ((d : ℝ) - 2) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; congr 1; ring,
      div_eq_mul_inv ((R - α * s ^ 2) ^ p) (R ^ p), ← Real.rpow_neg hR_pos.le]
    calc _ = 2 * ((α / R) * (α / R) ^ ((d : ℝ) / 2 - 1)) * R ^ (-p) *
            (s * s ^ ((d : ℝ) - 2) * (R - α * s ^ 2) ^ p) := by ring
      _ = _ := by rw [hs_pow, haR]
  have hg_int : IntegrableOn g (Set.Ioo 0 1) := integrableOn_Ioo_rpow_mul_one_sub_rpow hp
  have hs_int : IntegrableOn (fun s ↦ s ^ (d - 1) * (R - α * s ^ 2) ^ p) (Set.Ioo 0 r₀) := by
    have h0 := (integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo hderiv hinj g).mp (him ▸ hg_int)
    have h1 := ((h0.congr_fun hscale measurableSet_Ioo).const_mul
      (2 * (α / R) ^ ((d : ℝ) / 2) * R ^ (-p))⁻¹)
    exact IntegrableOn.congr_fun h1 (fun s _ ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul]) measurableSet_Ioo
  have h1d_val : ∫ s in Set.Ioo 0 r₀, s ^ (d - 1) * (R - α * s ^ 2) ^ p =
      (1 / 2 : ℝ) * (R / α) ^ ((d : ℝ) / 2) * R ^ p *
        (Real.Gamma ((d : ℝ) / 2) * Real.Gamma (p + 1) / Real.Gamma (p + (d : ℝ) / 2 + 1)) := by
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj g
    have hbeta : ∫ u in Set.Ioo (0 : ℝ) 1, g u =
        Real.Gamma ((d : ℝ) / 2) * Real.Gamma (p + 1) / Real.Gamma ((d : ℝ) / 2 + (p + 1)) :=
      integral_Ioo_rpow_mul_one_sub_rpow_eq_gamma hp
    rw [him, setIntegral_congr_fun measurableSet_Ioo hscale, integral_const_mul, hbeta,
      show (d : ℝ) / 2 + (p + 1) = p + (d : ℝ) / 2 + 1 by ring] at h
    have hRinv : (R ^ (-p))⁻¹ = R ^ p := by rw [Real.rpow_neg hR_pos.le, inv_inv]
    have haRinv : ((α / R) ^ ((d : ℝ) / 2))⁻¹ = (R / α) ^ ((d : ℝ) / 2) := by
      rw [Real.div_rpow hα.le hR_pos.le, Real.div_rpow hR_pos.le hα.le, inv_div]
    calc _ = (2 * (α / R) ^ ((d : ℝ) / 2) * R ^ (-p))⁻¹ *
            ((2 * (α / R) ^ ((d : ℝ) / 2) * R ^ (-p)) *
              ∫ s in Set.Ioo 0 r₀, s ^ (d - 1) * (R - α * s ^ 2) ^ p) := by
          rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul]
      _ = _ := by rw [h, mul_inv, mul_inv, haRinv, hRinv]; ring
  have hball0_int : IntegrableOn (fun v : EuclideanSpace ℝ (Fin d) ↦ (R - α * ‖v‖ ^ 2) ^ p)
      (Metric.ball 0 r₀) := by
    simpa only [sub_zero] using (TauCeti.integrableOn_fun_norm_sub_addHaar (μ := volume)
      (f := fun s ↦ (R - α * s ^ 2) ^ p) (c := (0 : EuclideanSpace ℝ (Fin d))) (r := r₀)).mpr
      (by simpa [finrank_euclideanSpace, Fintype.card_fin] using hs_int)
  have hshift : ∫ v in Metric.ball a r₀, (R - α * ‖v - a‖ ^ 2) ^ p =
      ∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀, (R - α * ‖v‖ ^ 2) ^ p := by
    simpa only [add_sub_cancel_right] using TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add
      (fun v : EuclideanSpace ℝ (Fin d) ↦ (R - α * ‖v - a‖ ^ 2) ^ p) a r₀
  have hcongr : ∫ s in Set.Ioo 0 r₀,
      s ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) •
        ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (R - α * ‖s • (θ : EuclideanSpace ℝ (Fin d))‖ ^ 2) ^ p ∂volume.toSphere =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ *
        ∫ s in Set.Ioo 0 r₀, s ^ (d - 1) * (R - α * s ^ 2) ^ p := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hnorm (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
        ‖s • (θ : EuclideanSpace ℝ (Fin d))‖ = s := by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]
    simp_rw [hnorm, integral_const, smul_eq_mul, Measure.real_def,
      finrank_euclideanSpace, Fintype.card_fin]; ring
  rw [hshift, TauCeti.setIntegral_ball_zero_eq_integral_Ioo hball0_int, hcongr,
    toSphere_real_univ_euclidean, h1d_val, Real.div_rpow hR_pos.le hα.le,
    Real.div_rpow Real.pi_pos.le hα.le]
  have hgam_d : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hR_pow : R ^ ((d : ℝ) / 2) * R ^ p = R ^ (p + (d : ℝ) / 2) := by
    rw [← Real.rpow_add hR_pos]; congr 1; ring
  calc _ = (Real.pi ^ ((d : ℝ) / 2) / α ^ ((d : ℝ) / 2)) *
          (Real.Gamma (p + 1) / Real.Gamma (p + (d : ℝ) / 2 + 1)) *
          (R ^ ((d : ℝ) / 2) * R ^ p) := by field_simp [hgam_d]
    _ = _ := by rw [hR_pow]

end Papers.arxiv_2608_10612
