module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad F. Marashdeh, "A phase transition
   in the directional growth of lamplighter groups", arXiv:2607.21658 (v1),
   https://arxiv.org/abs/2607.21658v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21658.Constants
public import TauCeti.NumberTheory.Pisot.Basic

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Selmer

/-!
# The Classical Lamplighter Group (`r = 1`), Plastic Number, and Siegel's Theorem

Verifies the exact identities and decimal bounds in Example `\label{ex:classical}` and Corollary
`\label{cor:concentration}` for `r = 1`, proves `minpoly ℤ (rho 1) = X ^ 3 - X - 1` and
`TauCeti.IsPisot (rho 1)`, and proves Siegel's 1944 theorem (`∀ {θ : ℝ}, TauCeti.IsPisot θ →
rho 1 ≤ θ`) via the two-step Schur transform and the maximum modulus principle.

## Main declarations

* `Papers.arxiv_2607_21658.minpoly_rho_one`, `Papers.arxiv_2607_21658.isPisot_rho_one`.
* `Papers.arxiv_2607_21658.rho_one_le_of_isPisot`.
* `Papers.arxiv_2607_21658.betaBar_one_eq`,
  `Papers.arxiv_2607_21658.one_sub_betaBar_div_betaBar_one`,
  `Papers.arxiv_2607_21658.gaussian_const_one`, and numerical enclosures for `r = 1`.

## Source correspondence

Corresponds to Corollary `\label{cor:concentration}` (line 111) and Example `\label{ex:classical}`
(lines 139–154) of `arXiv:2607.21658v1`.

## Formalization Notes

None for the results in this module.
-/

public section

open Filter Metric Polynomial Set
open scoped Topology

namespace Papers.arxiv_2607_21658

/-! ### 1. Exact Identities and Numerical Intervals for `r = 1` -/

/-- Tight rational enclosure for `√5`: `√5 ∈ (2.236067, 2.236069)`. -/
theorem sqrt_five_mem_Ioo : Real.sqrt 5 ∈ Ioo (2.236067 : ℝ) 2.236069 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- `ω_1 = φ ∈ (1.618033, 1.618035)`. -/
theorem omega_one_mem_Ioo : omega 1 ∈ Ioo (1.618033 : ℝ) 1.618035 := by
  rw [omega_one_eq_goldenRatio, Real.goldenRatio]
  obtain ⟨h1, h2⟩ := sqrt_five_mem_Ioo
  exact ⟨by linarith, by linarith⟩

private lemma lt_of_cube_sub_lt {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : x ^ 3 - x < y ^ 3 - y) : x < y := by
  have hfac : (y ^ 3 - y) - (x ^ 3 - x) = (y - x) * (y ^ 2 + x * y + x ^ 2 - 1) := by ring
  have hpos : 0 < y ^ 2 + x * y + x ^ 2 - 1 := by nlinarith
  by_contra hle; push Not at hle
  linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hpos.le]

/-- Tight rational enclosure for the plastic number: `ρ_1 ∈ (1.324717, 1.324719)`. -/
theorem rho_one_mem_Ioo : rho 1 ∈ Ioo (1.324717 : ℝ) 1.324719 := by
  have h1 : 1 < rho 1 := one_lt_rho one_pos
  have hcube : rho 1 ^ 3 = rho 1 + 1 := rho_cube one_pos
  refine ⟨lt_of_cube_sub_lt (by norm_num) h1.le ?_, lt_of_cube_sub_lt h1.le (by norm_num) ?_⟩
  · linarith [show (1.324717 : ℝ) ^ 3 - 1.324717 < 1 by norm_num]
  · linarith [show (1 : ℝ) < (1.324719 : ℝ) ^ 3 - 1.324719 by norm_num]

/-- `u_1 = 1 / (1 + ρ_1)`. -/
theorem uCrit_one_eq : uCrit 1 = 1 / (1 + rho 1) := by rw [uCrit_def]

/-- `u_1 ∈ (0.430159, 0.430161)`. -/
theorem uCrit_one_mem_Ioo : uCrit 1 ∈ Ioo (0.430159 : ℝ) 0.430161 := by
  rw [uCrit_one_eq]; obtain ⟨h1, h2⟩ := rho_one_mem_Ioo
  exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
    (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩

/-- `β*_1 = (1 + ρ_1) / (2 + ρ_1)`. -/
theorem betaStar_one_eq : betaStar 1 = (1 + rho 1) / (2 + rho 1) := by
  rw [betaStar_def, uCrit_one_eq]
  have h1 : 1 + rho 1 ≠ 0 := by linarith [rho_pos one_pos]
  have heq : 1 + 1 / (1 + rho 1) = (2 + rho 1) / (1 + rho 1) := by field_simp [h1]; ring
  rw [heq, one_div_div]

/-- `β*_1 ∈ (0.699222, 0.699224)`. -/
theorem betaStar_one_mem_Ioo : betaStar 1 ∈ Ioo (0.699222 : ℝ) 0.699224 := by
  rw [betaStar_one_eq]; obtain ⟨h1, h2⟩ := rho_one_mem_Ioo
  exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
    (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩

/-- `β̄_1 = φ / √5`. -/
theorem betaBar_one_eq : betaBar 1 = Real.goldenRatio / Real.sqrt 5 := by
  rw [betaBar_eq_omega_div one_pos, omega_one_eq_goldenRatio]; congr 1
  rw [← omega_one_eq_goldenRatio, two_mul_omega_sub_one 1]; norm_num

/-- `β̄_1 ∈ (0.723606, 0.723608)`. -/
theorem betaBar_one_mem_Ioo : betaBar 1 ∈ Ioo (0.723606 : ℝ) 0.723608 := by
  rw [betaBar_one_eq, Real.goldenRatio]; obtain ⟨h1, h2⟩ := sqrt_five_mem_Ioo
  exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
    (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩

/-- `(1 - β̄_1) / β̄_1 = φ⁻²`. -/
theorem one_sub_betaBar_div_betaBar_one :
    (1 - betaBar 1) / betaBar 1 = Real.goldenRatio ^ (-2 : ℤ) := by
  rw [one_sub_betaBar_div_betaBar one_pos, uBar_def, omega_one_eq_goldenRatio, zpow_neg, zpow_two]
  rw [one_div, add_comm, ← Real.goldenRatio_sq, pow_two]

/-- `(1 - β̄_1) / β̄_1 ∈ (0.381965, 0.381967)`. -/
theorem one_sub_betaBar_div_betaBar_one_mem_Ioo :
    (1 - betaBar 1) / betaBar 1 ∈ Ioo (0.381965 : ℝ) 0.381967 := by
  rw [one_sub_betaBar_div_betaBar_one, zpow_neg, zpow_two, ← pow_two]
  have hsq : Real.goldenRatio ^ 2 = (3 + Real.sqrt 5) / 2 := by
    rw [Real.goldenRatio_sq, Real.goldenRatio]; ring
  rw [hsq, inv_eq_one_div]; obtain ⟨h1, h2⟩ := sqrt_five_mem_Ioo
  exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
    (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩

/-- Gaussian constant for `r = 1` in Corollary `\label{cor:concentration}`:
`(1 + 4 * 1) ^ (3 / 2) / (2 * 1) = 5 * √5 / 2`. -/
theorem gaussian_const_one :
    (1 + 4 * (1 : ℝ)) ^ ((3 : ℝ) / 2) / (2 * 1) = 5 * Real.sqrt 5 / 2 := by
  have hpow : (5 : ℝ) ^ ((3 : ℝ) / 2) = 5 * Real.sqrt 5 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [show (1 + 4 * (1 : ℝ)) = 5 by norm_num, hpow]; ring

/-! ### 2. Minimal Polynomial and Pisot Property of the Plastic Number `ρ_1` -/

/-- `X ^ 3 - X - 1` is irreducible over `ℚ`. -/
private lemma irreducible_cubic_sub_X_sub_one_rat :
    Irreducible ((X ^ 3 - X - 1 : ℤ[X]).map (algebraMap ℤ ℚ)) := by
  simpa using Polynomial.X_pow_sub_X_sub_one_irreducible_rat (n := 3) (by decide)

/-- The minimal polynomial of `rho 1` over `ℤ` is `X ^ 3 - X - 1`. -/
theorem minpoly_rho_one : minpoly ℤ (rho 1) = X ^ 3 - X - 1 := by
  have hm : (X ^ 3 - X - 1 : ℤ[X]).Monic := by monicity!
  have hae : aeval (rho 1) (X ^ 3 - X - 1 : ℤ[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_one]; linarith [rho_cube one_pos]
  have hint : IsIntegral ℤ (rho 1) := ⟨X ^ 3 - X - 1, hm, hae⟩
  have hrat : aeval (rho 1) ((X ^ 3 - X - 1 : ℤ[X]).map (algebraMap ℤ ℚ)) = 0 := by
    rw [aeval_map_algebraMap, hae]
  have hmin_rat : minpoly ℚ (rho 1) = (X ^ 3 - X - 1 : ℤ[X]).map (algebraMap ℤ ℚ) :=
    (minpoly.eq_of_irreducible_of_monic irreducible_cubic_sub_X_sub_one_rat hrat
      (hm.map _)).symm
  have heq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  rw [hmin_rat] at heq
  exact Polynomial.map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) heq.symm

/-- The plastic number `rho 1` is a Pisot number (`TauCeti.IsPisot (rho 1)`). -/
theorem isPisot_rho_one : TauCeti.IsPisot (rho 1) := by
  have hm : (X ^ 3 - X - 1 : ℤ[X]).Monic := by monicity!
  have hcube : rho 1 ^ 3 = rho 1 + 1 := rho_cube one_pos
  have hae : aeval (rho 1) (X ^ 3 - X - 1 : ℤ[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_one]; linarith
  refine TauCeti.IsPisot.of_monic hm hae (one_lt_rho one_pos) fun z hz hne ↦ ?_
  have hz_eval : z ^ 3 - z - 1 = 0 := by rw [mem_aroots] at hz; simpa [aeval_def] using hz.2
  have hfac : (z - rho 1) * (z ^ 2 + (rho 1 : ℂ) * z + ((rho 1 ^ 2 - 1 : ℝ) : ℂ)) = 0 := by
    have hcubeC : (rho 1 : ℂ) ^ 3 = (rho 1 : ℂ) + 1 := by exact_mod_cast hcube
    push_cast; linear_combination hz_eval - hcubeC
  have hq : z ^ 2 + (rho 1 : ℂ) * z + ((rho 1 ^ 2 - 1 : ℝ) : ℂ) = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  have hre : z.re ^ 2 - z.im ^ 2 + rho 1 * z.re + (rho 1 ^ 2 - 1) = 0 := by
    simpa [pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using
      congr_arg Complex.re hq
  have him : 2 * z.re * z.im + rho 1 * z.im = 0 := by
    have h0 := congr_arg Complex.im hq
    simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, zero_mul, add_zero] at h0
    linarith
  have hρ_low : (1.3 : ℝ) < rho 1 := by linarith [rho_one_mem_Ioo.1]
  have him_ne : z.im ≠ 0 := by
    intro him0; rw [him0] at hre
    have : 4 < 3 * rho 1 ^ 2 := by nlinarith
    linarith [sq_nonneg (z.re + rho 1 / 2)]
  have hx : z.re = -rho 1 / 2 := by
    have : z.im * (2 * z.re + rho 1) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_left him_ne]
  have hlt1 : ‖z‖ ^ 2 < 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hx]
    rw [hx] at hre
    have hprod : rho 1 * (rho 1 ^ 2 - 1) = 1 := by linarith
    have h1 : 1 < rho 1 := one_lt_rho one_pos
    nlinarith
  nlinarith [norm_nonneg z]

/-! ### 3. Siegel's 1944 Smallest-Pisot Theorem via the Two-Step Schur Transform -/

private lemma one_sub_mul_ne_zero {a : ℝ} {w : ℂ} (ha : |a| < 1) (hw : ‖w‖ ≤ 1) :
    1 - (a : ℂ) * w ≠ 0 := by
  intro h0
  have h1 : (1 : ℝ) = ‖(a : ℂ) * w‖ := by rw [sub_eq_zero.mp h0 |>.symm, norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
  nlinarith [abs_nonneg a, norm_nonneg w]

private lemma eq_add_mul_dslope (f : ℂ → ℂ) (z : ℂ) : f z = f 0 + z * dslope f 0 z := by
  have h := sub_smul_dslope f 0 z
  simp only [sub_zero, smul_eq_mul] at h
  linear_combination -h

private lemma eq_zero_of_continuousAt_eq_zero {f g : ℂ → ℂ}
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (hg0 : g 0 = 0)
    (hev : f =ᶠ[𝓝[≠] (0 : ℂ)] g) : f 0 = 0 :=
  tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg0 ▸ hg.tendsto).mono_left nhdsWithin_le_nhds |>.congr' hev.symm)

private lemma mobius_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) {a : ℝ} (ha : |a| < 1) :
    1 - (a : ℂ) * w ≠ 0 ∧ ‖(w - (a : ℂ)) / (1 - (a : ℂ) * w)‖ = 1 := by
  have hden_ne : 1 - (a : ℂ) * w ≠ 0 := one_sub_mul_ne_zero ha hw.le
  refine ⟨hden_ne, ?_⟩
  have hns : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
  have hns_num : Complex.normSq (w - (a : ℂ)) = 1 - 2 * a * w.re + a ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    rw [Complex.normSq_apply] at hns; linarith
  have hns_den : Complex.normSq (1 - (a : ℂ) * w) = 1 - 2 * a * w.re + a ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_sub]
    rw [Complex.normSq_apply] at hns; nlinarith
  have hnorm_eq : ‖w - (a : ℂ)‖ ^ 2 = ‖1 - (a : ℂ) * w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hns_num, hns_den]
  have heq : ‖w - (a : ℂ)‖ = ‖1 - (a : ℂ) * w‖ := by
    nlinarith [norm_nonneg (w - (a : ℂ)), norm_nonneg (1 - (a : ℂ) * w)]
  rw [norm_div, heq, div_self (norm_ne_zero_iff.mpr hden_ne)]

private lemma norm_le_one_of_sphere_eq_one {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hsph : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ = 1) :
    ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1 := by
  have hdiff : DiffContOnCl ℂ f (ball (0 : ℂ) 1) :=
    ⟨(hf.mono ball_subset_closedBall).differentiableOn,
      (hf.mono (by rw [closure_ball 0 one_ne_zero])).continuousOn⟩
  obtain ⟨w, hw, hmax⟩ :=
    Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball (nonempty_ball.mpr zero_lt_one) hdiff
  rw [frontier_ball 0 one_ne_zero] at hw; rw [closure_ball 0 one_ne_zero] at hmax
  exact fun z hz ↦ (hmax hz).out.trans_eq (hsph w hw)

private lemma schur_step {f : ℂ → ℂ} {a : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hbd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hsph : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ = 1) (hf0 : f 0 = a) (ha : |a| < 1) :
    let g := dslope (fun z ↦ (f z - a) / (1 - a * f z)) 0
    AnalyticOnNhd ℂ g (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, ‖g z‖ ≤ 1) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, ‖g z‖ = 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, g z = dslope f 0 z / (1 - (a : ℂ) * f z)) := by
  intro g
  set m : ℂ → ℂ := fun z ↦ (f z - a) / (1 - a * f z)
  have hden : ∀ z ∈ closedBall (0 : ℂ) 1, 1 - (a : ℂ) * f z ≠ 0 := fun z hz ↦
    one_sub_mul_ne_zero ha (hbd z hz)
  have hm_an : AnalyticOnNhd ℂ m (closedBall 0 1) :=
    (hf.sub analyticOnNhd_const).div (analyticOnNhd_const.sub (analyticOnNhd_const.mul hf)) hden
  have hm0 : m 0 = 0 := by simp [m, hf0]
  have hg_an : AnalyticOnNhd ℂ g (closedBall 0 1) := hm_an.dslope 0
  have hgsph : ∀ z ∈ sphere (0 : ℂ) 1, ‖g z‖ = 1 := by
    intro z hz
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hzne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; exact one_ne_zero)
    rw [show g z = dslope m 0 z from rfl, dslope_of_ne _ hzne, slope_def_field, sub_zero, hm0,
      sub_zero, norm_div, (mobius_norm_eq_one (hsph z hz) ha).2, hz1, div_one]
  have hgbd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g z‖ ≤ 1 := norm_le_one_of_sphere_eq_one hg_an hgsph
  have hformula : ∀ z ∈ closedBall (0 : ℂ) 1, g z = dslope f 0 z / (1 - (a : ℂ) * f z) := by
    have heq_ne : ∀ z : ℂ, z ≠ 0 → g z = dslope f 0 z / (1 - (a : ℂ) * f z) := by
      intro z hzne
      have hfz : f z - a = z * dslope f 0 z := by
        have h := eq_add_mul_dslope f z; rw [hf0] at h; linear_combination h
      rw [show g z = dslope m 0 z from rfl, dslope_of_ne _ hzne, slope_def_field, sub_zero, hm0,
        sub_zero]
      simp only [m, hfz]; field_simp [hzne]
    intro z hz
    rcases eq_or_ne z 0 with rfl | hzne
    · have h0m : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
      have hcontR : ContinuousAt (fun w ↦ dslope f 0 w / (1 - (a : ℂ) * f w)) 0 :=
        ((hf 0 h0m).dslope 0).continuousAt.div
          (continuousAt_const.sub (continuousAt_const.mul (hf 0 h0m).continuousAt)) (hden 0 h0m)
      have hev : g =ᶠ[𝓝[≠] (0 : ℂ)] fun w ↦ dslope f 0 w / (1 - (a : ℂ) * f w) :=
        eventually_mem_nhdsWithin.mono fun _ hw ↦ heq_ne _ hw
      exact tendsto_nhds_unique ((hg_an 0 h0m).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        ((hcontR.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
    · exact heq_ne z hzne
  exact ⟨hg_an, hgbd, hgsph, hformula⟩

private lemma norm_multiset_prod_lt_one {s : Multiset ℂ}
    (hs : ∀ w ∈ s, ‖w‖ < 1) (hne : s ≠ 0) : ‖s.prod‖ < 1 := by
  induction s using Multiset.induction with
  | empty => exact absurd rfl hne
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    have ha : ‖a‖ < 1 := hs a (Multiset.mem_cons_self a s)
    rcases eq_or_ne s 0 with rfl | hsne
    · simpa using ha
    · have hs1 := ih (fun w hw ↦ hs w (Multiset.mem_cons_of_mem hw)) hsne
      nlinarith [norm_nonneg a, norm_nonneg s.prod]

private lemma minpoly_setup {θ : ℝ} (hθ : TauCeti.IsPisot θ) (hlt : θ < rho 1) :
    let P := minpoly ℤ θ
    (P.aroots ℂ).Nodup ∧ 3 ≤ P.natDegree ∧ (P.coeff 0 = 1 ∨ P.coeff 0 = -1) := by
  set P := minpoly ℤ θ
  have hint : IsIntegral ℤ θ := hθ.isIntegral
  have h1 : 1 < θ := hθ.one_lt
  have h2 : θ < 2 := hlt.trans (rho_one_mem_Ioo.2.trans (by norm_num))
  have hirr : θ ∉ (algebraMap ℤ ℝ).range := by
    rintro ⟨n, hn⟩; rw [eq_intCast] at hn
    have : (1 : ℤ) < n := by exact_mod_cast (by linarith : (1 : ℝ) < n)
    have : n < 2 := by exact_mod_cast (by linarith : (n : ℝ) < 2)
    omega
  have hge2 : 2 ≤ P.natDegree := (minpoly.two_le_natDegree_iff hint).mpr hirr
  have hmon : P.Monic := minpoly.monic hint
  have hnodup : (P.aroots ℂ).Nodup := by
    have hsep : Separable (minpoly ℚ θ) := (minpoly.irreducible hint.tower_top).separable
    have hq : P.map (algebraMap ℤ ℂ) = (minpoly ℚ θ).map (algebraMap ℚ ℂ) := by
      rw [show P = minpoly ℤ θ from rfl, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint,
        Polynomial.map_map]; rfl
    change (P.map (algebraMap ℤ ℂ)).roots.Nodup; rw [hq]; exact nodup_roots hsep.map
  have hsplit : (P.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  have hP0_eq : ((P.coeff 0 : ℤ) : ℂ) = (-1) ^ P.natDegree * (P.aroots ℂ).prod := by
    have hc := hsplit.coeff_zero_eq_prod_roots_of_monic (hmon.map (algebraMap ℤ ℂ))
    rw [coeff_map, eq_intCast, natDegree_map_eq_of_injective (RingHom.injective_int _)] at hc
    simpa [aroots_def] using hc
  have hθ_mem : (θ : ℂ) ∈ P.aroots ℂ := by
    rw [mem_aroots]; refine ⟨minpoly.ne_zero hint, ?_⟩
    have h0 : eval₂ (Int.castRingHom ℝ) θ P = 0 := by simpa [aeval_def] using minpoly.aeval ℤ θ
    have h1' : aeval (θ : ℂ) P = Complex.ofRealHom (eval₂ (Int.castRingHom ℝ) θ P) := by
      rw [aeval_def, Polynomial.hom_eval₂]; congr 1
    rw [h1', h0, map_zero]
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hθ_mem
  have hs_nodup : (θ : ℂ) ∉ s := by rw [hs, Multiset.nodup_cons] at hnodup; exact hnodup.1
  have hprod_lt : ‖s.prod‖ < 1 := by
    have hs_ne : s ≠ 0 := fun hs0 ↦ by
      have hcard : (P.aroots ℂ).card = P.natDegree := by
        rw [aroots_def, ← hsplit.natDegree_eq_card_roots, Monic.natDegree_map hmon]
      rw [hs, hs0] at hcard; simp at hcard; omega
    exact norm_multiset_prod_lt_one (fun w hw ↦
      hθ.norm_lt_one (hs ▸ Multiset.mem_cons_of_mem hw) fun h ↦ hs_nodup (h ▸ hw)) hs_ne
  have hnorm_c0 : |(P.coeff 0 : ℝ)| < θ := by
    have h1' : |(P.coeff 0 : ℝ)| = ‖((P.coeff 0 : ℤ) : ℂ)‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_intCast]
    rw [h1', hP0_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hs,
      Multiset.prod_cons, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (zero_lt_one.trans h1).le]
    nlinarith [norm_nonneg s.prod]
  have hc0_ne : P.coeff 0 ≠ 0 := by
    have hintQ : IsIntegral ℚ θ := hint.tower_top
    have hq0 := minpoly.coeff_zero_ne_zero hintQ (zero_lt_one.trans h1).ne'
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, coeff_map, eq_intCast,
      Int.cast_ne_zero] at hq0
  have hc0_abs : |P.coeff 0| < 2 := by exact_mod_cast hnorm_c0.trans h2
  have hc0_pm : P.coeff 0 = 1 ∨ P.coeff 0 = -1 := by rw [abs_lt] at hc0_abs; omega
  have hge3 : 3 ≤ P.natDegree := by
    by_contra hlt3; push Not at hlt3
    have hdeg2 : P.natDegree = 2 := by omega
    have hPeq : P = X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
      have hlc : P.coeff 2 = 1 := by rw [← hdeg2]; exact hmon.leadingCoeff
      conv_lhs => rw [P.as_sum_range_C_mul_X_pow, hdeg2]
      simp [Finset.sum_range_succ, hlc]; ring
    have hae : θ ^ 2 + (P.coeff 1 : ℝ) * θ + (P.coeff 0 : ℝ) = 0 := by
      have h0 : aeval θ P = 0 := minpoly.aeval ℤ θ
      rw [hPeq] at h0; simpa [map_add, map_mul, map_pow, aeval_X, aeval_C] using h0
    have hθ_lt : θ < 1.325 := hlt.trans (rho_one_mem_Ioo.2.trans (by norm_num))
    rcases hc0_pm with hc0 | hc0
    · rw [hc0, Int.cast_one] at hae
      have hb : (P.coeff 1 : ℝ) < -2 := by nlinarith [sq_pos_of_pos (sub_pos.mpr h1)]
      have hb_int : P.coeff 1 < -2 := by exact_mod_cast hb
      have : (P.coeff 1 : ℝ) ≤ -3 := by exact_mod_cast (by omega : P.coeff 1 ≤ -3)
      nlinarith
    · rw [hc0, Int.cast_neg, Int.cast_one] at hae
      have hb : (P.coeff 1 : ℝ) < 0 := by nlinarith
      have hb_int : P.coeff 1 < 0 := by exact_mod_cast hb
      have : (P.coeff 1 : ℝ) ≤ -1 := by exact_mod_cast (by omega : P.coeff 1 ≤ -1)
      nlinarith
  exact ⟨hnodup, hge3, hc0_pm⟩

private lemma analyticOnNhd_aeval_real (Q : ℝ[X]) (s : Set ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ aeval z Q) s := by
  have heq : (fun z : ℂ ↦ aeval z Q) =
      ∑ i ∈ Finset.range (Q.natDegree + 1), fun z : ℂ ↦ ((Q.coeff i : ℝ) : ℂ) * z ^ i := by
    ext z; conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
    simp [map_sum, Finset.sum_apply]
  rw [heq]
  exact Finset.analyticOnNhd_sum (𝕜 := ℂ) _ fun i _ ↦
    (analyticOnNhd_const (𝕜 := ℂ)).mul ((analyticOnNhd_id (𝕜 := ℂ)).pow i)

private lemma quotient_properties {θ : ℝ} {ε : ℤ} {Q : ℝ[X]}
    (hθ : TauCeti.IsPisot θ) (hnodup : ((minpoly ℤ θ).aroots ℂ).Nodup)
    (hPQ : (minpoly ℤ θ).map (algebraMap ℤ ℝ) = (X - C θ) * Q) (hε : ε = 1 ∨ ε = -1) :
    let g : ℂ → ℂ := fun z ↦ (ε : ℂ) * aeval z Q / aeval z Q.reverse
    Q.Monic ∧ Q.natDegree + 1 = (minpoly ℤ θ).natDegree ∧
      (∀ α ∈ Q.aroots ℂ, ‖α‖ < 1) ∧ (∀ w : ℂ, aeval w Q.reverse = 0 → 1 < ‖w‖) ∧
      AnalyticOnNhd ℂ g (closedBall 0 1) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, ‖g z‖ = 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, ‖g z‖ ≤ 1) := by
  intro g
  set P := minpoly ℤ θ
  have hP_mon : P.Monic := minpoly.monic hθ.isIntegral
  have hQ_mon : Q.Monic := (monic_X_sub_C θ).of_mul_monic_left (hPQ ▸ hP_mon.map _)
  have hdeg : Q.natDegree + 1 = P.natDegree := by
    have hmul := natDegree_mul (X_sub_C_ne_zero θ) hQ_mon.ne_zero
    rw [← hPQ, natDegree_X_sub_C, hP_mon.natDegree_map, add_comm] at hmul; exact hmul.symm
  have haroots : P.aroots ℂ = (θ : ℂ) ::ₘ Q.aroots ℂ := by
    have hPC : P.map (algebraMap ℤ ℂ) = (X - C (θ : ℂ)) * Q.map (algebraMap ℝ ℂ) := by
      have h1 : P.map (algebraMap ℤ ℂ) = (P.map (algebraMap ℤ ℝ)).map (algebraMap ℝ ℂ) := by
        rw [Polynomial.map_map]; congr 1
      rw [h1, hPQ, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]; rfl
    rw [aroots_def, hPC, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (hQ_mon.map _).ne_zero),
      roots_X_sub_C, aroots_def, Multiset.singleton_add]
  have hQ_roots : ∀ α ∈ Q.aroots ℂ, ‖α‖ < 1 := fun α hα ↦
    hθ.norm_lt_one (haroots ▸ Multiset.mem_cons_of_mem hα) fun heq ↦ by
      rw [haroots, Multiset.nodup_cons] at hnodup; exact hnodup.1 (heq ▸ hα)
  have hQ_rev_gt1 : ∀ w : ℂ, aeval w Q.reverse = 0 → 1 < ‖w‖ := by
    intro w hw
    have hw_ne0 : w ≠ 0 := fun hw0 ↦ by
      rw [hw0] at hw
      have h0 : aeval (0 : ℂ) Q.reverse = 1 := by
        simp [aeval_def, eval₂_at_zero, hQ_mon.leadingCoeff]
      exact one_ne_zero (h0 ▸ hw)
    let hinv : Invertible w⁻¹ := ⟨w, mul_inv_cancel₀ hw_ne0, inv_mul_cancel₀ hw_ne0⟩
    have hw_eval : aeval w⁻¹ Q = 0 := by
      change eval₂ (algebraMap ℝ ℂ) w⁻¹ Q = 0
      rw [← eval₂_reverse_mul_pow (algebraMap ℝ ℂ) w⁻¹ Q]
      change aeval w Q.reverse * (w⁻¹) ^ Q.natDegree = 0; rw [hw, zero_mul]
    have hlt := hQ_roots w⁻¹ (mem_aroots.mpr ⟨hQ_mon.ne_zero, hw_eval⟩)
    rw [norm_inv] at hlt
    by_contra hle; push Not at hle
    linarith [one_le_inv₀ (norm_pos_iff.mpr hw_ne0) |>.mpr hle]
  have hQ_rev_ne0 : ∀ z ∈ closedBall (0 : ℂ) 1, aeval z Q.reverse ≠ 0 := fun z hz h0 ↦
    (hQ_rev_gt1 z h0).not_ge (mem_closedBall_zero_iff.mp hz)
  have hg_an : AnalyticOnNhd ℂ g (closedBall 0 1) :=
    (analyticOnNhd_const.mul (analyticOnNhd_aeval_real Q _)).div
      (analyticOnNhd_aeval_real Q.reverse _) hQ_rev_ne0
  have hgsph : ∀ z ∈ sphere (0 : ℂ) 1, ‖g z‖ = 1 := by
    intro z hz
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hzne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; exact one_ne_zero)
    have hstar : z⁻¹ = star z := inv_eq_of_mul_eq_one_right <| by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1, one_pow,
        Complex.ofReal_one]
    let hinv : Invertible z⁻¹ := ⟨z, mul_inv_cancel₀ hzne, inv_mul_cancel₀ hzne⟩
    have hnorm_eq : ‖aeval z Q.reverse‖ = ‖aeval z Q‖ := by
      have h1_raw : eval₂ (algebraMap ℝ ℂ) z Q.reverse * (z⁻¹) ^ Q.natDegree =
          eval₂ (algebraMap ℝ ℂ) z⁻¹ Q :=
        eval₂_reverse_mul_pow (algebraMap ℝ ℂ) z⁻¹ Q
      have h1 : aeval z Q.reverse * (z⁻¹) ^ Q.natDegree = aeval (starRingEnd ℂ z) Q := by
        calc aeval z Q.reverse * (z⁻¹) ^ Q.natDegree
            = eval₂ (algebraMap ℝ ℂ) z Q.reverse * (z⁻¹) ^ Q.natDegree := by rw [aeval_def]
          _ = eval₂ (algebraMap ℝ ℂ) z⁻¹ Q := h1_raw
          _ = aeval (starRingEnd ℂ z) Q := by rw [← aeval_def, hstar, Complex.star_def]
      have h2 := congr_arg norm h1
      rwa [norm_mul, norm_pow, norm_inv, hz1, inv_one, one_pow, mul_one,
        aeval_conj, Complex.norm_conj] at h2
    have hε1 : ‖(ε : ℂ)‖ = 1 := by rcases hε with rfl | rfl <;> simp
    rw [show g z = (ε : ℂ) * aeval z Q / aeval z Q.reverse from rfl, norm_div, norm_mul, hε1,
      one_mul, ← hnorm_eq,
      div_self (norm_ne_zero_iff.mpr (hQ_rev_ne0 z (sphere_subset_closedBall hz)))]
  exact ⟨hQ_mon, hdeg, hQ_roots, hQ_rev_gt1, hg_an, hgsph,
    norm_le_one_of_sphere_eq_one hg_an hgsph⟩

private lemma reverse_X_sub_C (θ : ℝ) : (X - C θ : ℝ[X]).reverse = 1 - C θ * X := by
  ext n
  rcases lt_trichotomy n 2 with hn | rfl | hn
  · interval_cases n <;> simp [coeff_reverse, revAt, coeff_one]
  · simp [coeff_reverse, revAt, coeff_one, coeff_X]
  · have hdeg1 : (X - C θ : ℝ[X]).natDegree = 1 := natDegree_X_sub_C θ
    have hrev : revAt (X - C θ : ℝ[X]).natDegree n = n := by
      simp [revAt, hdeg1]; omega
    rw [coeff_reverse, hrev, coeff_eq_zero_of_natDegree_lt (by rw [hdeg1]; omega)]
    have hdeg2 : (1 - C θ * X : ℝ[X]).natDegree < n := by
      have h1 : (1 - C θ * X : ℝ[X]).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans
          (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
      omega
    rw [coeff_eq_zero_of_natDegree_lt hdeg2]

private lemma taylor_coeffs_of_quotient {θ : ℝ} {ε : ℤ} {Q : ℝ[X]}
    (hθ1 : 1 < θ) (hP_mon : (minpoly ℤ θ).Monic)
    (hε : ε = 1 ∨ ε = -1) (hP0 : (minpoly ℤ θ).coeff 0 = ε)
    (hPQ : (minpoly ℤ θ).map (algebraMap ℤ ℝ) = (X - C θ) * Q)
    (hQ_rev_ne0 : ∀ z ∈ closedBall (0 : ℂ) 1, aeval z Q.reverse ≠ 0) :
    let P := minpoly ℤ θ
    let u₁ : ℤ := ε * P.coeff 1 - P.reverse.coeff 1
    let u₂ : ℤ := ε * P.coeff 2 - P.reverse.coeff 1 * u₁ - P.reverse.coeff 2
    let g : ℂ → ℂ := fun z ↦ (ε : ℂ) * aeval z Q / aeval z Q.reverse
    let g₀ : ℝ := -θ⁻¹
    let g₁ : ℝ := 1 - (u₁ : ℝ) / θ - θ⁻¹ ^ 2
    let g₂ : ℝ := (g₁ + θ * (u₁ : ℝ) - (u₂ : ℝ)) / θ
    g 0 = (g₀ : ℂ) ∧ dslope g 0 0 = (g₁ : ℂ) ∧ dslope (dslope g 0) 0 0 = (g₂ : ℂ) := by
  intro P u₁ u₂ g g₀ g₁ g₂
  set U : ℤ[X] := 1 + C u₁ * X + C u₂ * X ^ 2
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hU0 : U.coeff 0 = 1 := by
    simp only [U, coeff_add, coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow]; norm_num
  have hU1 : U.coeff 1 = u₁ := by
    simp only [U, coeff_add, coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow]; norm_num
  have hU2 : U.coeff 2 = u₂ := by
    simp only [U, coeff_add, coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow]; norm_num
  have hPr0 : P.reverse.coeff 0 = 1 := by rw [coeff_zero_reverse, hP_mon.leadingCoeff]
  have hdiv : (X ^ 3 : ℤ[X]) ∣ P.reverse * U - C ε * P := by
    rw [X_pow_dvd_iff]; intro d hd
    interval_cases d
    · simp only [coeff_sub, coeff_mul, show Finset.antidiagonal 0 = {(0, 0)} by decide,
        Finset.sum_singleton, hPr0, hU0, coeff_C, ite_true, mul_one]
      rw [show P.coeff 0 = ε from hP0]; exact sub_eq_zero.mpr hε2.symm
    · simp only [coeff_sub, coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
        Finset.sum_insert (by decide : (0, 1) ∉ ({(1, 0)} : Finset (ℕ × ℕ))),
        Finset.sum_singleton, hPr0, hU0, hU1, coeff_C, mul_one, one_mul, u₁]
      norm_num
    · simp only [coeff_sub, coeff_mul,
        show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide,
        Finset.sum_insert (by decide : (0, 2) ∉ ({(1, 1), (2, 0)} : Finset (ℕ × ℕ))),
        Finset.sum_insert (by decide : (1, 1) ∉ ({(2, 0)} : Finset (ℕ × ℕ))),
        Finset.sum_singleton, hPr0, hU0, hU1, hU2, coeff_C, mul_one, one_mul, u₂]
      norm_num
  obtain ⟨R, hR⟩ := hdiv
  have hP_rev_eq : (P.reverse).map (algebraMap ℤ ℝ) = (1 - C θ * X) * Q.reverse := by
    rw [reverse, reverse, ← reflect_map, ← hP_mon.natDegree_map (algebraMap ℤ ℝ)]
    change (P.map (algebraMap ℤ ℝ)).reverse = (1 - C θ * X) * Q.reverse
    rw [hPQ, reverse_mul_of_domain, reverse_X_sub_C]
  have hid : ∀ z ∈ closedBall (0 : ℂ) 1,
      aeval z P.reverse * ((z - θ) * g z - (1 - θ * z) * aeval z U) =
        -(1 - θ * z) * z ^ 3 * aeval z R := by
    intro z hz
    have hPrC : aeval z P.reverse = (1 - θ * z) * aeval z Q.reverse := by
      have h := congr_arg (aeval z) hP_rev_eq
      rw [aeval_map_algebraMap] at h
      simpa [map_mul, map_sub, aeval_X, aeval_C] using h
    have hPC : aeval z P = (z - θ) * aeval z Q := by
      have h := congr_arg (aeval z) hPQ
      rw [aeval_map_algebraMap] at h
      simpa [map_mul, map_sub, aeval_X, aeval_C] using h
    have hRC : aeval z P.reverse * aeval z U - (ε : ℂ) * aeval z P = z ^ 3 * aeval z R := by
      simpa [map_sub, map_mul, map_pow, aeval_C, aeval_X] using congr_arg (aeval z) hR
    calc aeval z P.reverse * ((z - θ) * g z - (1 - θ * z) * aeval z U)
        = (1 - θ * z) * aeval z Q.reverse *
            ((z - θ) * ((ε : ℂ) * aeval z Q / aeval z Q.reverse) -
              (1 - θ * z) * aeval z U) := by rw [hPrC]
      _ = (1 - θ * z) * ((ε : ℂ) * ((z - θ) * aeval z Q) -
            (1 - θ * z) * aeval z Q.reverse * aeval z U) := by field_simp [hQ_rev_ne0 z hz]
      _ = (1 - θ * z) * ((ε : ℂ) * aeval z P - aeval z P.reverse * aeval z U) := by
          rw [hPC, hPrC]
      _ = -(1 - θ * z) * z ^ 3 * aeval z R := by linear_combination -(1 - θ * z) * hRC
  have hθC : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hθ1).ne'
  have hPr0_C : aeval (0 : ℂ) P.reverse = 1 := by simp [aeval_def, eval₂_at_zero, hPr0]
  have hg0 : g 0 = (g₀ : ℂ) := by
    have h0 := hid 0 (mem_closedBall_self zero_le_one)
    have hU0_C : aeval (0 : ℂ) U = 1 := by simp [aeval_def, eval₂_at_zero, hU0]
    rw [hPr0_C, hU0_C, zero_pow three_ne_zero] at h0
    simp only [one_mul, zero_sub, mul_zero, sub_zero, mul_one] at h0
    have htg : -(θ : ℂ) * g 0 = 1 := by linear_combination h0
    rw [eq_comm, Complex.ofReal_neg, Complex.ofReal_inv]
    calc -(θ : ℂ)⁻¹ = -(θ : ℂ)⁻¹ * (-(θ : ℂ) * g 0) := by rw [htg, mul_one]
      _ = g 0 := by field_simp [hθC]
  set d₁ : ℂ → ℂ := dslope g 0
  set d₂ : ℂ → ℂ := dslope d₁ 0
  set d₃ : ℂ → ℂ := dslope d₂ 0
  have hg_an0 : AnalyticAt ℂ g 0 :=
    (analyticAt_const.mul ((analyticOnNhd_aeval_real Q univ) 0 (mem_univ 0))).div
      ((analyticOnNhd_aeval_real Q.reverse univ) 0 (mem_univ 0))
      (hQ_rev_ne0 0 (mem_closedBall_self zero_le_one))
  have hd₃_cont : ContinuousAt d₃ 0 := (((hg_an0.dslope 0).dslope 0).dslope 0).continuousAt
  have hg_exp : ∀ z : ℂ, g z = (g₀ : ℂ) + z * (d₁ 0 + z * (d₂ 0 + z * d₃ z)) := fun z ↦ by
    have h1 : g z = (g₀ : ℂ) + z * d₁ z := by
      simpa [d₁, hg0] using eq_add_mul_dslope g z
    have h2 : d₁ z = d₁ 0 + z * d₂ z := eq_add_mul_dslope d₁ z
    have h3 : d₂ z = d₂ 0 + z * d₃ z := eq_add_mul_dslope d₂ z
    rw [h1, h2, h3]
  set A₁ : ℂ := (g₀ : ℂ) - (θ : ℂ) * d₁ 0 - ((u₁ : ℂ) - θ)
  set A₂ : ℂ := d₁ 0 - (θ : ℂ) * d₂ 0 - ((u₂ : ℂ) - θ * (u₁ : ℂ))
  set D3 : ℂ → ℂ := fun z ↦ (d₂ 0 - θ * d₃ z + θ * (u₂ : ℂ)) + z * d₃ z
  have hfac : ∀ z : ℂ,
      (z - θ) * g z - (1 - θ * z) * aeval z U = z * (A₁ + z * (A₂ + z * D3 z)) := by
    intro z; rw [hg_exp z]
    have hU : aeval z U = 1 + (u₁ : ℂ) * z + (u₂ : ℂ) * z ^ 2 := by
      simp [U, map_add, map_mul, map_pow, aeval_X]
    have hθg0 : (θ : ℂ) * (g₀ : ℂ) = -1 := by
      simp only [g₀, Complex.ofReal_neg, Complex.ofReal_inv]; field_simp [hθC]
    rw [hU]
    calc (z - θ) * ((g₀ : ℂ) + z * (d₁ 0 + z * (d₂ 0 + z * d₃ z))) -
          (1 - θ * z) * (1 + (u₁ : ℂ) * z + (u₂ : ℂ) * z ^ 2)
        = (-(θ : ℂ) * (g₀ : ℂ) - 1) + z * (A₁ + z * (A₂ + z * D3 z)) := by
          simp only [A₁, A₂, D3]; ring
      _ = z * (A₁ + z * (A₂ + z * D3 z)) := by linear_combination -hθg0
  have hcontZ (q : ℤ[X]) : ContinuousAt (fun z : ℂ ↦ aeval z q) 0 := by
    have : (fun z : ℂ ↦ aeval z q) = fun z ↦ aeval z (q.map (algebraMap ℤ ℝ)) := by
      ext z; rw [aeval_map_algebraMap]
    rw [this]; exact ((analyticOnNhd_aeval_real _ univ) 0 (mem_univ 0)).continuousAt
  have hcD3 : ContinuousAt D3 0 :=
    ((continuousAt_const.sub (continuousAt_const.mul hd₃_cont)).add continuousAt_const).add
      (continuousAt_id.mul hd₃_cont)
  have hcb_nhds : closedBall (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := closedBall_mem_nhds 0 one_pos
  have hA₁ : A₁ = 0 := by
    let f1 : ℂ → ℂ := fun z ↦ aeval z P.reverse * (A₁ + z * (A₂ + z * D3 z))
    let r1 : ℂ → ℂ := fun z ↦ -(1 - (θ : ℂ) * z) * z ^ 2 * aeval z R
    have hf1 : ContinuousAt f1 0 :=
      (hcontZ P.reverse).mul (continuousAt_const.add
        (continuousAt_id.mul (continuousAt_const.add (continuousAt_id.mul hcD3))))
    have hr1 : ContinuousAt r1 0 :=
      (((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).neg).mul
        (continuousAt_id.pow 2)).mul (hcontZ R)
    have hf0 := eq_zero_of_continuousAt_eq_zero hf1 hr1 (by simp [r1])
      (by filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds hcb_nhds) self_mem_nhdsWithin]
            with z hz
          have hidz := hid z hz.1; rw [hfac z] at hidz
          exact mul_left_cancel₀ hz.2 (by dsimp only [f1, r1]; linear_combination hidz))
    simpa [f1, hPr0_C] using hf0
  have hg₁ : d₁ 0 = (g₁ : ℂ) := by
    have hsub : (θ : ℂ) * d₁ 0 = (g₀ : ℂ) - ((u₁ : ℂ) - θ) := by linear_combination -hA₁
    have hg₁C : (g₁ : ℂ) = ((g₀ : ℂ) - ((u₁ : ℂ) - θ)) / θ := by
      simp only [g₁, g₀]; push_cast; field_simp [hθC]; ring
    rw [hg₁C]; exact eq_div_of_mul_eq hθC (by linear_combination hsub)
  have hA₂ : A₂ = 0 := by
    let f2 : ℂ → ℂ := fun z ↦ aeval z P.reverse * (A₂ + z * D3 z)
    let r2 : ℂ → ℂ := fun z ↦ -(1 - (θ : ℂ) * z) * z * aeval z R
    have hf2 : ContinuousAt f2 0 :=
      (hcontZ P.reverse).mul (continuousAt_const.add (continuousAt_id.mul hcD3))
    have hr2 : ContinuousAt r2 0 :=
      (((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).neg).mul
        continuousAt_id).mul (hcontZ R)
    have hf0 := eq_zero_of_continuousAt_eq_zero hf2 hr2 (by simp [r2])
      (by filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds hcb_nhds) self_mem_nhdsWithin]
            with z hz
          have hidz := hid z hz.1; rw [hfac z, hA₁, zero_add] at hidz
          exact mul_left_cancel₀ (pow_ne_zero 2 hz.2)
            (by dsimp only [f2, r2]; linear_combination hidz))
    simpa [f2, hPr0_C] using hf0
  have hg₂ : d₂ 0 = (g₂ : ℂ) := by
    have hsub : (θ : ℂ) * d₂ 0 = d₁ 0 - ((u₂ : ℂ) - θ * (u₁ : ℂ)) := by linear_combination -hA₂
    rw [hg₁] at hsub
    have hg₂C : (g₂ : ℂ) = ((g₁ : ℂ) - ((u₂ : ℂ) - θ * (u₁ : ℂ))) / θ := by
      simp only [g₂]; push_cast; ring
    rw [hg₂C]; exact eq_div_of_mul_eq hθC (by linear_combination hsub)
  exact ⟨hg0, hg₁, hg₂⟩

private lemma not_schur_one_const {θ : ℝ} {ε : ℤ} {Q : ℝ[X]} {a₁ : ℝ}
    (hθ1 : 1 < θ) (hQ_mon : Q.Monic) (hQ_deg : 2 ≤ Q.natDegree)
    (hQ_roots : ∀ α ∈ Q.aroots ℂ, ‖α‖ < 1)
    (hQ_rev_gt1 : ∀ w : ℂ, aeval w Q.reverse = 0 → 1 < ‖w‖) (hε : ε = 1 ∨ ε = -1)
    (hg_bd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖(ε : ℂ) * aeval z Q / aeval z Q.reverse‖ ≤ 1)
    (hg1_const : ∀ z ∈ closedBall (0 : ℂ) 1 \ {0},
      (((ε : ℂ) * aeval z Q / aeval z Q.reverse) - ((-θ⁻¹ : ℝ) : ℂ)) /
        (z * (1 - ((-θ⁻¹ : ℝ) : ℂ) * ((ε : ℂ) * aeval z Q / aeval z Q.reverse))) = (a₁ : ℂ)) :
    False := by
  classical
  set g₀ : ℝ := -θ⁻¹
  set Qℂ : ℂ[X] := Q.map (algebraMap ℝ ℂ)
  set L : ℂ[X] := C (ε : ℂ) * Qℂ * (1 + C ((a₁ * g₀ : ℝ) : ℂ) * X)
  set R : ℂ[X] := Qℂ.reverse * (C (g₀ : ℂ) + C (a₁ : ℂ) * X)
  have hQ_rev_map : Qℂ.reverse = Q.reverse.map (algebraMap ℝ ℂ) := by
    rw [reverse, reverse, hQ_mon.natDegree_map, reflect_map]
  have hg0_lt : |g₀| < 1 := by
    simp only [g₀, abs_neg, abs_inv, abs_of_pos (zero_lt_one.trans hθ1)]
    exact inv_lt_one_of_one_lt₀ hθ1
  have heval_eq : ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, eval z L = eval z R := by
    intro z hz
    have hden_rev : aeval z Q.reverse ≠ 0 := fun h0 ↦
      (hQ_rev_gt1 z h0).not_ge (mem_closedBall_zero_iff.mp hz.1)
    have hden_schur := one_sub_mul_ne_zero hg0_lt (hg_bd z hz.1)
    have hzne : z ≠ 0 := hz.2
    have hcon := hg1_const z hz
    rw [div_eq_iff (mul_ne_zero hzne hden_schur)] at hcon
    have hcon' := congr_arg (· * aeval z Q.reverse) hcon
    field_simp [hden_rev] at hcon'
    rw [show eval z L = (ε : ℂ) * aeval z Q * (1 + (a₁ : ℂ) * (g₀ : ℂ) * z) by
        simp [L, Qℂ, aeval_def],
      show eval z R = aeval z Q.reverse * ((g₀ : ℂ) + (a₁ : ℂ) * z) by
        simp [R, hQ_rev_map, aeval_def]]
    linear_combination hcon'
  have hinf : (closedBall (0 : ℂ) 1 \ {0}).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (((n + 2 : ℝ)⁻¹ : ℝ) : ℂ))
      (fun m n hmn ↦ by
        exact_mod_cast (by linarith [inv_injective (Complex.ofReal_injective hmn)] : (m : ℝ) = n))
      fun n ↦ ⟨?_, by
        rw [Set.mem_singleton_iff, Complex.ofReal_eq_zero, inv_eq_zero]
        exact (by positivity : (0 : ℝ) < n + 2).ne'⟩
    have hinv_pos : 0 < (n + 2 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hinv_pos.le,
      inv_le_one_iff₀]
    right; linarith
  have hLR : L = R := Polynomial.eq_of_infinite_eval_eq L R (hinf.mono fun z hz ↦ heval_eq z hz)
  have hε0 : (ε : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hQℂ_mon : Qℂ.Monic := hQ_mon.map _
  have hF1_ne : (1 + C ((a₁ * g₀ : ℝ) : ℂ) * X : ℂ[X]) ≠ 0 := fun h0 ↦ by
    have := congr_arg (fun p : ℂ[X] ↦ p.coeff 0) h0; simp at this
  have hL_ne : L ≠ 0 := mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hε0) hQℂ_mon.ne_zero) hF1_ne
  have hR_ne : R ≠ 0 := hLR ▸ hL_ne
  have hL_roots : L.roots = Qℂ.roots + (1 + C ((a₁ * g₀ : ℝ) : ℂ) * X).roots := by
    simp only [L]; rw [roots_mul hL_ne, roots_C_mul _ hε0]
  have hR_roots : R.roots = Qℂ.reverse.roots + (C (g₀ : ℂ) + C (a₁ : ℂ) * X).roots := by
    simp only [R]; exact roots_mul hR_ne
  have hQ_filt : Qℂ.roots.filter (fun z : ℂ ↦ ‖z‖ < 1) = Qℂ.roots :=
    Multiset.filter_eq_self.mpr fun z hz ↦
      hQ_roots z (by change z ∈ (Q.map (algebraMap ℝ ℂ)).roots at hz; rwa [aroots_def])
  have hQ_card : Qℂ.roots.card = Q.natDegree := by
    rw [← (IsAlgClosed.splits Qℂ).natDegree_eq_card_roots, hQ_mon.natDegree_map]
  have hL_ge : Q.natDegree ≤ (L.roots.filter (fun z : ℂ ↦ ‖z‖ < 1)).card := by
    rw [hL_roots, Multiset.filter_add, Multiset.card_add, hQ_filt, hQ_card]; omega
  have hQrev_filt : Qℂ.reverse.roots.filter (fun z : ℂ ↦ ‖z‖ < 1) = 0 := by
    rw [Multiset.filter_eq_nil]; intro w hw
    rw [mem_roots (left_ne_zero_of_mul hR_ne), IsRoot.def, hQ_rev_map, eval_map] at hw
    exact not_lt.mpr (hQ_rev_gt1 w (by simpa [aeval_def] using hw)).le
  have hF2_deg : (C (g₀ : ℂ) + C (a₁ : ℂ) * X : ℂ[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  have hR_le : (R.roots.filter (fun z : ℂ ↦ ‖z‖ < 1)).card ≤ 1 := by
    rw [hR_roots, Multiset.filter_add, Multiset.card_add, hQrev_filt, Multiset.card_zero,
      zero_add]
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans ((card_roots' _).trans hF2_deg)
  rw [hLR] at hL_ge; omega

/-- **Siegel's Theorem (1944)**: the plastic number `rho 1` is the smallest Pisot number. -/
theorem rho_one_le_of_isPisot {θ : ℝ} (hθ : TauCeti.IsPisot θ) : rho 1 ≤ θ := by
  by_contra hlt; push Not at hlt
  have hθ1 : 1 < θ := hθ.one_lt
  have hθ0 : θ ≠ 0 := (zero_lt_one.trans hθ1).ne'
  set P := minpoly ℤ θ
  obtain ⟨hnodup, hP_deg, hε⟩ := minpoly_setup hθ hlt
  set ε : ℤ := P.coeff 0
  have hPℝ_root : (P.map (algebraMap ℤ ℝ)).IsRoot θ := by
    rw [IsRoot.def, eval_map]; simpa [aeval_def] using minpoly.aeval ℤ θ
  obtain ⟨Q, hPQ⟩ := dvd_iff_isRoot.mpr hPℝ_root
  obtain ⟨hQ_mon, hQ_deg, hQ_roots, hQ_rev_gt1, hg_an, hgsph, hgbd⟩ :=
    quotient_properties hθ hnodup hPQ hε
  have hQ_rev_ne0 : ∀ z ∈ closedBall (0 : ℂ) 1, aeval z Q.reverse ≠ 0 := fun z hz h0 ↦
    (hQ_rev_gt1 z h0).not_ge (mem_closedBall_zero_iff.mp hz)
  obtain ⟨hg0, hg1, hg2⟩ :=
    taylor_coeffs_of_quotient hθ1 (minpoly.monic hθ.isIntegral) hε rfl hPQ hQ_rev_ne0
  set u₁ : ℤ := ε * P.coeff 1 - P.reverse.coeff 1
  set u₂ : ℤ := ε * P.coeff 2 - P.reverse.coeff 1 * u₁ - P.reverse.coeff 2
  set g : ℂ → ℂ := fun z ↦ (ε : ℂ) * aeval z Q / aeval z Q.reverse
  set g₀ : ℝ := -θ⁻¹
  set g₁ : ℝ := 1 - (u₁ : ℝ) / θ - θ⁻¹ ^ 2
  set g₂ : ℝ := (g₁ + θ * (u₁ : ℝ) - (u₂ : ℝ)) / θ
  have hg₀_abs : |g₀| < 1 := by
    simp only [g₀, abs_neg, abs_inv, abs_of_pos (zero_lt_one.trans hθ1)]
    exact inv_lt_one_of_one_lt₀ hθ1
  obtain ⟨hg1_an, hg1_bd, hg1_sph, hg1_form⟩ := schur_step hg_an hgbd hgsph hg0 hg₀_abs
  set g₁Fun : ℂ → ℂ := dslope (fun z ↦ (g z - g₀) / (1 - g₀ * g z)) 0
  have h1_g0sq_pos : 0 < 1 - g₀ ^ 2 := by
    have : |g₀| ^ 2 < 1 := by nlinarith [abs_nonneg g₀]
    linarith [sq_abs g₀]
  set a₁ : ℝ := g₁ / (1 - g₀ ^ 2)
  have hg1Fun_0 : g₁Fun 0 = (a₁ : ℂ) := by
    rw [hg1_form 0 (mem_closedBall_self zero_le_one), hg0, hg1]
    simp only [a₁]; push_cast; ring
  have ha₁_le1 : |a₁| ≤ 1 := by
    have h0 := hg1_bd 0 (mem_closedBall_self zero_le_one)
    rwa [hg1Fun_0, Complex.norm_real, Real.norm_eq_abs] at h0
  have ha₁_ne1 : |a₁| ≠ 1 := by
    intro ha1_eq
    have hmax : IsMaxOn (norm ∘ g₁Fun) (ball (0 : ℂ) 1) 0 := fun z hz ↦ by
      change ‖g₁Fun z‖ ≤ ‖g₁Fun 0‖
      rw [hg1Fun_0, Complex.norm_real, Real.norm_eq_abs, ha1_eq]
      exact hg1_bd z (ball_subset_closedBall hz)
    have hdiff1 : DiffContOnCl ℂ g₁Fun (ball (0 : ℂ) 1) :=
      ⟨(hg1_an.mono ball_subset_closedBall).differentiableOn,
        (hg1_an.mono (by rw [closure_ball 0 one_ne_zero])).continuousOn⟩
    have hconst := Complex.eqOn_closedBall_of_isMaxOn_norm hdiff1 hmax
    refine not_schur_one_const (a₁ := a₁) hθ1 hQ_mon (by omega) hQ_roots hQ_rev_gt1 hε hgbd ?_
    intro z hz
    have hd : dslope g 0 z = (g z - (g₀ : ℂ)) / z := by
      rw [dslope_of_ne _ hz.2, slope_def_field, sub_zero, hg0]
    have hden : 1 - (g₀ : ℂ) * g z ≠ 0 := one_sub_mul_ne_zero hg₀_abs (hgbd z hz.1)
    have hzne : z ≠ 0 := hz.2
    have h1 : (g z - (g₀ : ℂ)) / (z * (1 - (g₀ : ℂ) * g z)) = g₁Fun z := by
      rw [hg1_form z hz.1, hd]; field_simp [hzne, hden]
    rw [h1, hconst hz.1, hg1Fun_0]; rfl
  have ha₁_lt1 : |a₁| < 1 := lt_of_le_of_ne ha₁_le1 ha₁_ne1
  have hu₁_eq : u₁ = 1 := by
    have ha₁_eq : a₁ = 1 - (u₁ : ℝ) / (θ * (1 - g₀ ^ 2)) := by
      have hg1_eq : g₁ = (1 - g₀ ^ 2) - (u₁ : ℝ) / θ := by simp only [g₁, g₀]; ring
      simp only [a₁, hg1_eq]; field_simp [h1_g0sq_pos.ne']
    have hden_pos : 0 < θ * (1 - g₀ ^ 2) := mul_pos (zero_lt_one.trans hθ1) h1_g0sq_pos
    have hu₁_pos : (0 : ℝ) < u₁ :=
      (div_pos_iff_of_pos_right hden_pos).mp (by linarith [(abs_lt.mp ha₁_lt1).2])
    have hu₁_lt : (u₁ : ℝ) < 2 * (θ * (1 - g₀ ^ 2)) :=
      (div_lt_iff₀ hden_pos).mp (by linarith [(abs_lt.mp ha₁_lt1).1])
    have hbound : 2 * (θ * (1 - g₀ ^ 2)) < 2 := by
      have hθ_lt : θ < 1.325 := hlt.trans (rho_one_mem_Ioo.2.trans (by norm_num))
      have hquad : θ ^ 2 - θ - 1 < 0 := by nlinarith
      have heq : 2 * (θ * (1 - g₀ ^ 2)) - 2 = 2 * (θ ^ 2 - θ - 1) / θ := by
        simp only [g₀]; field_simp [hθ0]; ring
      linarith [div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hquad)
        (zero_lt_one.trans hθ1)]
    have : (0 : ℤ) < u₁ := by exact_mod_cast hu₁_pos
    have : u₁ < 2 := by exact_mod_cast hu₁_lt.trans hbound
    omega
  obtain ⟨_, hg2_bd, -, hg2_form⟩ := schur_step hg1_an hg1_bd hg1_sph hg1Fun_0 ha₁_lt1
  set g₂Fun : ℂ → ℂ := dslope (fun z ↦ (g₁Fun z - a₁) / (1 - a₁ * g₁Fun z)) 0
  have hd_g1Fun_0 :
      dslope g₁Fun 0 0 = (((g₂ * (1 - g₀ ^ 2) + g₀ * g₁ ^ 2) / (1 - g₀ ^ 2) ^ 2 : ℝ) : ℂ) := by
    set d₁ : ℂ → ℂ := dslope g 0
    set d₂ : ℂ → ℂ := dslope d₁ 0
    have hden0 : (1 - (g₀ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1_g0sq_pos.ne'
    have hev : dslope g₁Fun 0 =ᶠ[𝓝[≠] (0 : ℂ)]
        fun z ↦ (d₂ z * (1 - (g₀ : ℂ) ^ 2) + (g₀ : ℂ) * (g₁ : ℂ) * d₁ z) /
          ((1 - (g₀ : ℂ) * g z) * (1 - (g₀ : ℂ) ^ 2)) := by
      filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds 0 one_pos))
        self_mem_nhdsWithin] with z hz
      have hdenz := one_sub_mul_ne_zero hg₀_abs (hgbd z hz.1)
      have hgz : g z = (g₀ : ℂ) + z * d₁ z := by rw [← hg0]; exact eq_add_mul_dslope g z
      have hd1z : d₁ z = (g₁ : ℂ) + z * d₂ z := by rw [← hg1]; exact eq_add_mul_dslope d₁ z
      rw [hgz, hd1z] at hdenz
      have hzne : z ≠ 0 := hz.2
      rw [dslope_of_ne _ hzne, slope_def_field, sub_zero, hg1_form z hz.1, hg1Fun_0,
        show (a₁ : ℂ) = (g₁ : ℂ) / (1 - (g₀ : ℂ) ^ 2) by simp [a₁], hgz, hd1z]
      field_simp [hzne, hdenz, hden0]; ring
    have h0m : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
    have hg_an0 : AnalyticAt ℂ g 0 := hg_an 0 h0m
    have hden_mul : (1 - (g₀ : ℂ) * g 0) * (1 - (g₀ : ℂ) ^ 2) ≠ 0 := by
      rw [hg0]; exact mul_ne_zero (by rw [← sq]; exact hden0) hden0
    have hcR : ContinuousAt (fun z : ℂ ↦
          (d₂ z * (1 - (g₀ : ℂ) ^ 2) + (g₀ : ℂ) * (g₁ : ℂ) * d₁ z) /
            ((1 - (g₀ : ℂ) * g z) * (1 - (g₀ : ℂ) ^ 2))) 0 :=
      ((((hg_an0.dslope 0).dslope 0).continuousAt.mul continuousAt_const).add
        (continuousAt_const.mul (hg_an0.dslope 0).continuousAt)).div
        ((continuousAt_const.sub (continuousAt_const.mul hg_an0.continuousAt)).mul
          continuousAt_const) hden_mul
    have hR : Tendsto (fun z : ℂ ↦
          (d₂ z * (1 - (g₀ : ℂ) ^ 2) + (g₀ : ℂ) * (g₁ : ℂ) * d₁ z) /
            ((1 - (g₀ : ℂ) * g z) * (1 - (g₀ : ℂ) ^ 2))) (𝓝[≠] (0 : ℂ))
        (𝓝 (((g₂ * (1 - g₀ ^ 2) + g₀ * g₁ ^ 2) / (1 - g₀ ^ 2) ^ 2 : ℝ) : ℂ)) := by
      convert hcR.tendsto.mono_left nhdsWithin_le_nhds using 2
      simp only [d₁, d₂, hg0, hg1, hg2]; push_cast; ring
    exact tendsto_nhds_unique
      (((hg1_an 0 h0m).dslope 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hR.congr' hev.symm)
  set N : ℝ := g₂ * (1 - g₀ ^ 2) + g₀ * g₁ ^ 2
  set D : ℝ := (1 - g₀ ^ 2) ^ 2 - g₁ ^ 2
  have hD_pos : 0 < D := by
    have h1 : a₁ ^ 2 < 1 := by simpa [sq_abs] using show |a₁| ^ 2 < 1 by nlinarith [abs_nonneg a₁]
    have hDeq : D = (1 - g₀ ^ 2) ^ 2 * (1 - a₁ ^ 2) := by
      simp only [D, a₁]; field_simp [h1_g0sq_pos.ne']
    rw [hDeq]; exact mul_pos (sq_pos_of_pos h1_g0sq_pos) (by linarith)
  have hg2Fun_0 : g₂Fun 0 = ((N / D : ℝ) : ℂ) := by
    rw [hg2_form 0 (mem_closedBall_self zero_le_one), hd_g1Fun_0, hg1Fun_0]
    have hden0 : (1 - (g₀ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1_g0sq_pos.ne'
    have hDeqC : (1 - (g₀ : ℂ) ^ 2) ^ 2 * (1 - (a₁ : ℂ) * (a₁ : ℂ)) = (D : ℂ) := by
      simp only [D, a₁]; push_cast; field_simp [hden0]
    push_cast; rw [div_div, hDeqC]
  have hND_bd : -D ≤ N ∧ N ≤ D := by
    have h0 := hg2_bd 0 (mem_closedBall_self zero_le_one)
    rwa [hg2Fun_0, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos hD_pos, div_le_one hD_pos, abs_le] at h0
  have hu1R : (u₁ : ℝ) = 1 := by exact_mod_cast hu₁_eq
  have hθ4_pos : 0 < θ ^ 4 := pow_pos (zero_lt_one.trans hθ1) 4
  have hD_alg : θ ^ 4 * D = 2 * θ ^ 3 - θ ^ 2 - 2 * θ := by
    simp only [D, g₁, g₀, hu1R]; field_simp [hθ0]; ring
  have hN_alg : θ ^ 4 * N = θ ^ 4 - (u₂ : ℝ) * θ ^ 3 + ((u₂ : ℝ) - 1) * θ - 1 := by
    simp only [N, g₂, g₁, g₀, hu1R]; field_simp [hθ0]; ring
  have hcub : θ ^ 3 - θ - 1 < 0 := by
    have hfac : (rho 1 ^ 3 - rho 1) - (θ ^ 3 - θ) =
        (rho 1 - θ) * (rho 1 ^ 2 + θ * rho 1 + θ ^ 2 - 1) := by ring
    have hpos : 0 < (rho 1 - θ) * (rho 1 ^ 2 + θ * rho 1 + θ ^ 2 - 1) :=
      mul_pos (sub_pos.mpr hlt) (by nlinarith [one_lt_rho one_pos])
    linarith [rho_cube one_pos]
  rcases lt_trichotomy u₂ 1 with hu2_le | hu2_eq | hu2_ge
  · have hu2R : (u₂ : ℝ) ≤ 0 := by exact_mod_cast (show u₂ ≤ 0 by omega)
    have hdiff : θ ^ 4 * (N - D) =
        θ ^ 2 * (θ - 1) ^ 2 + (θ - 1) + (-u₂ : ℝ) * θ * (θ ^ 2 - 1) := by
      linear_combination hN_alg - hD_alg
    have h1 : 0 < θ ^ 2 * (θ - 1) ^ 2 := mul_pos (sq_pos_of_pos (zero_lt_one.trans hθ1))
      (sq_pos_of_pos (by linarith))
    have h2 : 0 ≤ (-u₂ : ℝ) * θ * (θ ^ 2 - 1) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
    have : θ ^ 4 * (N - D) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hθ4_pos.le (by linarith [hND_bd.2])
    linarith
  · rw [hu2_eq, Int.cast_one] at hN_alg
    have hsum : θ ^ 4 * (N + D) = (θ + 1) * (θ ^ 3 - θ - 1) := by
      linear_combination hN_alg + hD_alg
    have hneg : (θ + 1) * (θ ^ 3 - θ - 1) < 0 := mul_neg_of_pos_of_neg (by linarith) hcub
    have : 0 ≤ θ ^ 4 * (N + D) := mul_nonneg hθ4_pos.le (by linarith [hND_bd.1])
    linarith
  · have hu2R : (2 : ℝ) ≤ u₂ := by exact_mod_cast (show 2 ≤ u₂ by omega)
    have hsum : θ ^ 4 * (N + D) =
        (θ + 1) * (θ ^ 3 - θ - 1) - ((u₂ : ℝ) - 1) * θ * (θ ^ 2 - 1) := by
      linear_combination hN_alg + hD_alg
    have hneg1 : (θ + 1) * (θ ^ 3 - θ - 1) < 0 := mul_neg_of_pos_of_neg (by linarith) hcub
    have hpos2 : 0 ≤ ((u₂ : ℝ) - 1) * θ * (θ ^ 2 - 1) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
    have : 0 ≤ θ ^ 4 * (N + D) := mul_nonneg hθ4_pos.le (by linarith [hND_bd.1])
    linarith

end Papers.arxiv_2607_21658
