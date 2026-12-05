module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, "Landau-type
   theorems for $K$-quasiregular harmonic mappings", arXiv:2607.04377,
   https://arxiv.org/abs/2607.04377. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.Bloch
public import Papers.arxiv_2607_04377.ExtremalAndRescaling

import PaperLib.Analysis.Complex.PositiveRealPart
import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
import PaperLib.Analysis.HarmonicMapping.Colonna
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Prior Landau-Type Estimates for Planar and Quasiregular Harmonic Mappings

This module formalizes, under standard Lean axioms, the Section 1 prior Landau-type univalence
and schlicht-disk covering theorems (Theorems A--F and Remark 1.1) from `arXiv:2607.04377`:

1. **Chen--Gauthier--Hengartner (2000) bounded harmonic estimate**: defines `chenGauthierMin` as
   $\inf_{0 < r < 1} (3 - r^2) / (r(1 - r^2))$, proves attainment at $\sqrt{4 - \sqrt{13}} \in
   (0, 1)$, $\mathrm{chenGauthierMin}^2 = (47 + 13\sqrt{13})/2$, $3\sqrt{3} <
   \mathrm{chenGauthierMin}$, $6.85 < \mathrm{chenGauthierMin} < 6.86$, and schlicht covering of
   $\mathbb{D}_{\sigma_0}$ ($\sigma_0 = \rho_0 / 2 = \pi^2 / (32 m M)$).
2. **Grigoryan (2006) and Chen--Gauthier--Hengartner (2000) bounded-stretch estimates**: proves
   univalence on $\mathbb{D}_{\rho_3}$ ($\rho_3 = 1 / (1 + \Lambda)$) and schlicht covering of
   $\mathbb{D}_{\sigma_3}$ ($\sigma_3 = 1 - \Lambda \log(1 + 1 / \Lambda)$), plus the earlier
   $\rho_1 = \pi / (4(1 + \Lambda))$, $\sigma_1 = \pi / (8(1 + \Lambda))$ estimate with $\rho_1 <
   \rho_3$ and $\sigma_1 < \sigma_3$.
3. **Grigoryan (2006) unit-Jacobian bounded harmonic estimate**: proves $|a_n| + |b_n| \le 2M$
   ($n \ge 1$) and univalence / schlicht covering for $\rho_2 = 1 - 2\sqrt{2}M / \sqrt{\pi + 8M^2}$
   and $\sigma_2 = \pi / (4M) + 4M - 4M\sqrt{1 + \pi / (8M^2)}$.
4. **Wang--Zhong (2026) quasiregular estimate and sharpness comparison**: characterizes
   `wangZhongRoot`, proves univalence and schlicht covering in general and Maclaurin-series forms,
   and proves $\rho_4 < 1 / M$, univalence on $\mathbb{D}_{1/M}$, and extremal sharpness.
5. **Liu--Xu (2024) bounded-analytic-part quasiregular estimate**: proves univalence on
   $\mathbb{D}_{\rho_5}$ and schlicht covering of $\mathbb{D}_{\sigma_5}$ via $C = 2$ rescaling,
   plus concrete non-vacuity witnesses for all six theorems.

## Main declarations

* `chenGauthierMin`, `isLeast_chenGauthierMin`, `chenGauthierMin_sq_eq`,
  `three_mul_sqrt_three_lt_chenGauthierMin`, `chenGauthierMin_gt_and_lt`,
  `injOn_and_isSchlichtDisk_chenGauthier_bounded`.
* `injOn_and_isSchlichtDisk_grigoryan_stretch`, `injOn_and_isSchlichtDisk_chenGauthier_stretch`.
* `grigoryanBoundedRadius`, `grigoryanBoundedSchlichtRadius`,
  `grigoryanBoundedRadius_and_schlichtRadius_identities`,
  `norm_taylorCoeffAtZero_add_le_two_mul_of_norm_add_conj_le`,
  `injOn_and_isSchlichtDisk_grigoryan_bounded`.
* `wangZhongRoot`, `wangZhongSchlichtRadius`, `isLeast_wangZhongRoot`,
  `isLeast_wangZhongRoot_ne_one`, `injOn_and_isSchlichtDisk_wangZhong`,
  `injOn_and_isSchlichtDisk_wangZhong_of_hasSum`, `wangZhongRoot_lt_inv_and_sharp`,
  `classicalLandauExtremal_not_injOn_inv`.
* `liuXuRadius`, `liuXuSchlichtRadius`, `liuXuSchlichtRadius_eq_half_boundedStretchSchlichtRadius`,
  `injOn_and_isSchlichtDisk_liuXu`, `nonvacuity_prior_estimates`.

## Source correspondence

In `P17_Allu_Biswas.tex` (Section 1, lines 124--159):
* Theorems A--D: `chenGauthierMin`, `injOn_and_isSchlichtDisk_chenGauthier_bounded`,
  `injOn_and_isSchlichtDisk_chenGauthier_stretch`, `injOn_and_isSchlichtDisk_grigoryan_bounded`,
  `injOn_and_isSchlichtDisk_grigoryan_stretch`.
* Theorem E, eq. (1.1), Remark 1.1, and Theorem F: `isLeast_wangZhongRoot`,
  `injOn_and_isSchlichtDisk_wangZhong_of_hasSum`, `wangZhongRoot_lt_inv_and_sharp`,
  `classicalLandauExtremal_not_injOn_inv`, `injOn_and_isSchlichtDisk_liuXu`.

## Formalization Notes

* **Section 1.1, Remark 1.1 (line 150 of `arXiv:2607.04377`)**: Line 150 writes that sharpness of
  the univalence radius $1 / M$ under $\Lambda_f(z) \le M$ and $\lambda_f(0) = 1$ is witnessed by
  $f_0(z) = Mz(1 - Mz) / (M - z)$ (`Complex.classicalLandauExtremal M`, the classical bounded-value
  Landau extremal) rather than its antiderivative $\int_0^z M\frac{1 - M\zeta}{M - \zeta}\,d\zeta$
  (`boundedStretchExtremal M`, used in Section 3). For every $1 < M$,
  `classicalLandauExtremal_not_injOn_inv` proves that `classicalLandauExtremal M` is neither
  injective on `ball 0 (1 / M)` nor bounded by $\Lambda_{f_0}(z) \le M$ on `ball 0 1`, whereas
  `wangZhongRoot_lt_inv_and_sharp` establishes sharpness of $1 / M$ via `boundedStretchExtremal M`.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_04377

open Complex Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped ComplexConjugate ENNReal NNReal Topology

/-! ### Shared Rescaling and Subdisc-Comparison Helpers -/

section SharedHelpers

private lemma minDirectionalStretch_le_maxDirectionalStretch (f : ℂ → ℂ) (z : ℂ) :
    minDirectionalStretch f z ≤ maxDirectionalStretch f z := by
  rw [minDirectionalStretch_apply, maxDirectionalStretch_apply]
  exact abs_sub_le_iff.mpr ⟨by linarith [norm_nonneg (planarWirtingerDerivBar f z)],
    by linarith [norm_nonneg (planarWirtingerDeriv f z)]⟩

private lemma rescale_harmonicOnNhd {f : ℂ → ℂ} {C : ℝ} (hC : 1 < C)
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0) :
    let P : ℂ → ℂ := fun w ↦ (C : ℂ) * f (w / (C : ℂ))
    HarmonicOnNhd P (ball (0 : ℂ) 1) ∧ P 0 = 0 ∧
      minDirectionalStretch P 0 = minDirectionalStretch f 0 ∧
      ∀ w ∈ ball (0 : ℂ) 1, maxDirectionalStretch P w = maxDirectionalStretch f (w / (C : ℂ)) := by
  intro P
  have hC_pos : 0 < C := by linarith
  have hCc_ne : (C : ℂ) ≠ 0 := ofReal_ne_zero.mpr hC_pos.ne'
  obtain ⟨h, g, hh_an, hg_an, _, hfg⟩ := exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf
  let hP : ℂ → ℂ := fun w ↦ (C : ℂ) * h (w / (C : ℂ))
  let gP : ℂ → ℂ := fun w ↦ (C : ℂ) * g (w / (C : ℂ))
  have hmaps : MapsTo (fun w : ℂ ↦ w / (C : ℂ)) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hC_pos.le,
      div_lt_one hC_pos]
    exact (mem_ball_zero_iff.mp hw).trans hC
  have hdiv_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ w / (C : ℂ)) (ball (0 : ℂ) 1) :=
    fun _ _ ↦ analyticAt_id.div analyticAt_const hCc_ne
  have hhP_an : AnalyticOnNhd ℂ hP (ball 0 1) :=
    analyticOnNhd_const.mul (hh_an.comp hdiv_an hmaps)
  have hgP_an : AnalyticOnNhd ℂ gP (ball 0 1) :=
    analyticOnNhd_const.mul (hg_an.comp hdiv_an hmaps)
  have hP_eq : ∀ w ∈ ball (0 : ℂ) 1, P w = hP w + conj (gP w) := fun w hw ↦ by
    dsimp only [P, hP, gP]; rw [hfg _ (hmaps hw), map_mul, conj_ofReal]; ring
  have hP_harm : HarmonicOnNhd P (ball (0 : ℂ) 1) := fun w hw ↦
    (harmonicAt_congr_nhds (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw)
      fun u hu ↦ (hP_eq u hu).symm)).mp
      (harmonicOnNhd_add_conj_of_analyticOnNhd hhP_an hgP_an w hw)
  have hderiv_hP : ∀ w ∈ ball (0 : ℂ) 1, deriv hP w = deriv h (w / (C : ℂ)) := fun w hw ↦ by
    have hhw :=
      (hh_an.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hmaps hw))).hasDerivAt
    have hcomp : HasDerivAt hP ((C : ℂ) * (deriv h (w / (C : ℂ)) * (1 / (C : ℂ)))) w :=
      (hhw.comp w ((hasDerivAt_id' w).div_const (C : ℂ))).const_mul (C : ℂ)
    rw [hcomp.deriv]; field_simp [hCc_ne]
  have hderiv_gP : ∀ w ∈ ball (0 : ℂ) 1, deriv gP w = deriv g (w / (C : ℂ)) := fun w hw ↦ by
    have hgw :=
      (hg_an.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hmaps hw))).hasDerivAt
    have hcomp : HasDerivAt gP ((C : ℂ) * (deriv g (w / (C : ℂ)) * (1 / (C : ℂ)))) w :=
      (hgw.comp w ((hasDerivAt_id' w).div_const (C : ℂ))).const_mul (C : ℂ)
    rw [hcomp.deriv]; field_simp [hCc_ne]
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  refine ⟨hP_harm, by simp [P, hf0], ?_, fun w hw ↦ ?_⟩
  · rw [minDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hhP_an.differentiableOn
        hgP_an.differentiableOn hP_eq h0_mem,
      minDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hh_an.differentiableOn
        hg_an.differentiableOn hfg h0_mem, hderiv_hP 0 h0_mem, hderiv_gP 0 h0_mem, zero_div]
  · rw [maxDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hhP_an.differentiableOn
        hgP_an.differentiableOn hP_eq hw,
      maxDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hh_an.differentiableOn
        hg_an.differentiableOn hfg (hmaps hw), hderiv_hP w hw, hderiv_gP w hw]

private lemma injOn_and_isSchlichtDisk_of_rescaled_subdisc {f : ℂ → ℂ} {C M_P ρ R : ℝ}
    (hC : 1 < C) (hMP : 1 < M_P) (hρ_pos : 0 < ρ) (hCρ : C * ρ ≤ 1 / M_P)
    (hR_pos : 0 < R) (hR_le : C * R ≤ boundedStretchSphereLowerBound M_P (C * ρ))
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hP_bound : ∀ w ∈ ball (0 : ℂ) 1, maxDirectionalStretch f (w / (C : ℂ)) ≤ M_P) :
    Set.InjOn f (ball (0 : ℂ) ρ) ∧ ball (0 : ℂ) R ⊆ f '' ball (0 : ℂ) ρ ∧ IsSchlichtDisk f 0 R := by
  have hC_pos : 0 < C := by linarith
  have hCc_ne : (C : ℂ) ≠ 0 := ofReal_ne_zero.mpr hC_pos.ne'
  have hMP_pos : 0 < M_P := by linarith
  obtain ⟨hP_harm, hP0, hPlam0_eq, hPmax⟩ := rescale_harmonicOnNhd hC hf hf0
  let P : ℂ → ℂ := fun w ↦ (C : ℂ) * f (w / (C : ℂ))
  have hPlam0 : minDirectionalStretch P 0 = 1 := hPlam0_eq.trans hlam0
  have hP_le : ∀ w ∈ ball (0 : ℂ) 1, maxDirectionalStretch P w ≤ M_P :=
    fun w hw ↦ (hPmax w hw).le.trans (hP_bound w hw)
  have hP_inj_inv := injOn_ball_inv_of_maxDirectionalStretch_le hMP hP_harm hPlam0 hP_le
  have hρ_lt1 : ρ < 1 := by
    have h1 : C * ρ < 1 := hCρ.trans_lt ((div_lt_one hMP_pos).mpr hMP)
    nlinarith
  have hscale_mem : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) ρ → (C : ℂ) * z ∈ ball (0 : ℂ) (1 / M_P) :=
    fun hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC_pos.le]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hC_pos).trans_le hCρ
  have hf_inj : Set.InjOn f (ball (0 : ℂ) ρ) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have hPeq : P ((C : ℂ) * z₁) = P ((C : ℂ) * z₂) := by
      dsimp only [P]; rw [mul_div_cancel_left₀ _ hCc_ne, mul_div_cancel_left₀ _ hCc_ne, heq]
    exact mul_left_cancel₀ hCc_ne (hP_inj_inv (hscale_mem hz₁) (hscale_mem hz₂) hPeq)
  have hsphere : ∀ z ∈ sphere (0 : ℂ) ρ, R ≤ ‖f z - f 0‖ := fun z hz ↦ by
    have hCz_sph : (C : ℂ) * z ∈ sphere (0 : ℂ) (C * ρ) := by
      rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC_pos.le,
        mem_sphere_zero_iff_norm.mp hz]
    have hlb := boundedStretchSphereLowerBound_le_norm_of_maxDirectionalStretch_le hMP hP_harm
      hP0 hPlam0 hP_le (mul_pos hC_pos hρ_pos) hCρ hCz_sph
    have hPz_norm : ‖P ((C : ℂ) * z)‖ = C * ‖f z‖ := by
      dsimp only [P]; rw [mul_div_cancel_left₀ _ hCc_ne, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hC_pos.le]
    rw [hf0, sub_zero]
    exact le_of_mul_le_mul_left (hR_le.trans (hlb.trans_eq hPz_norm)) hC_pos
  have hcont : ContinuousOn f (closedBall (0 : ℂ) ρ) := fun z hz ↦
    (hf z (closedBall_subset_ball hρ_lt1 hz)).1.continuousAt.continuousWithinAt
  have hcov := ball_subset_image_ball_of_continuousOn_of_injOn hρ_pos hcont hf_inj hsphere
  have hsch := isSchlichtDisk_of_continuousOn_of_injOn_subdisc hρ_pos hρ_lt1.le hR_pos hcont
    hf_inj hsphere
  rw [hf0] at hcov hsch
  exact ⟨hf_inj, hcov, hsch⟩

private lemma injOn_and_isSchlichtDisk_of_stretch_subdisc
    {f : ℂ → ℂ} {M ρ σ : ℝ} (hM1 : 1 ≤ M) (hρ_pos : 0 < ρ) (hρ_lt1 : ρ < 1)
    (hρ_inv : ρ ≤ 1 / M) (hσ_pos : 0 < σ)
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ M)
    (hM_eq1 : M = 1 → σ ≤ ρ) (hM_gt1 : 1 < M → σ ≤ boundedStretchSphereLowerBound M ρ) :
    Set.InjOn f (ball (0 : ℂ) ρ) ∧ ball (0 : ℂ) σ ⊆ f '' ball (0 : ℂ) ρ ∧ IsSchlichtDisk f 0 σ := by
  have hcont : ContinuousOn f (closedBall (0 : ℂ) ρ) := fun z hz ↦
    (hf z (closedBall_subset_ball hρ_lt1 hz)).1.continuousAt.continuousWithinAt
  rcases hM1.eq_or_lt with rfl | hM_gt
  · have hinj : Set.InjOn f (ball (0 : ℂ) ρ) :=
      (injOn_and_isSchlichtDisk_of_maxDirectionalStretch_le_one hf hf0 hlam0 hbound).1.mono
        (ball_subset_ball hρ_lt1.le)
    have hsphere : ∀ z ∈ sphere (0 : ℂ) ρ, σ ≤ ‖f z - f 0‖ := fun z hz ↦ by
      have hz_norm : ‖z‖ = ρ := mem_sphere_zero_iff_norm.mp hz
      have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz_norm.trans_lt hρ_lt1)
      have hfz_norm : ‖f z‖ = ρ := by
        rcases rigidity_of_maxDirectionalStretch_le_one hf hf0 hlam0 hbound with
          ⟨θ, hrot⟩ | ⟨θ, hconj⟩
        · rw [hrot z hz_ball, norm_mul, norm_exp_ofReal_mul_I, one_mul, hz_norm]
        · rw [hconj z hz_ball, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_conj, hz_norm]
      rw [hf0, sub_zero, hfz_norm]; exact hM_eq1 rfl
    have hcov := ball_subset_image_ball_of_continuousOn_of_injOn hρ_pos hcont hinj hsphere
    have hsch := isSchlichtDisk_of_continuousOn_of_injOn_subdisc hρ_pos hρ_lt1.le hσ_pos hcont
      hinj hsphere
    rw [hf0] at hcov hsch
    exact ⟨hinj, hcov, hsch⟩
  · have hinj : Set.InjOn f (ball (0 : ℂ) ρ) :=
      (injOn_ball_inv_of_maxDirectionalStretch_le hM_gt hf hlam0 hbound).mono
        (ball_subset_ball hρ_inv)
    have hsphere : ∀ z ∈ sphere (0 : ℂ) ρ, σ ≤ ‖f z - f 0‖ := fun z hz ↦ by
      rw [hf0, sub_zero]
      exact (hM_gt1 hM_gt).trans
        (boundedStretchSphereLowerBound_le_norm_of_maxDirectionalStretch_le hM_gt hf hf0 hlam0
          hbound hρ_pos hρ_inv hz)
    have hcov := ball_subset_image_ball_of_continuousOn_of_injOn hρ_pos hcont hinj hsphere
    have hsch := isSchlichtDisk_of_continuousOn_of_injOn_subdisc hρ_pos hρ_lt1.le hσ_pos hcont
      hinj hsphere
    rw [hf0] at hcov hsch
    exact ⟨hinj, hcov, hsch⟩

private lemma injOn_and_isSchlichtDisk_of_stretch_le_majorant
    {f : ℂ → ℂ} {M α : ℝ} (hM1 : 1 ≤ M) (hMα : M ≤ α)
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ M) :
    let ρ : ℝ := 1 / (1 + α)
    let σ : ℝ := ρ + α * (ρ + Real.log (1 - ρ))
    ρ / 2 ≤ σ ∧ 0 < σ ∧ Set.InjOn f (ball (0 : ℂ) ρ) ∧
      ball (0 : ℂ) σ ⊆ f '' ball (0 : ℂ) ρ ∧ IsSchlichtDisk f 0 σ := by
  intro ρ σ
  have hα_pos : 0 < α := by linarith
  have h1α_pos : 0 < 1 + α := by linarith
  have hρ_pos : 0 < ρ := div_pos one_pos h1α_pos
  have hρ_le_half : ρ ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
  have hρ_lt1 : ρ < 1 := by linarith
  have hρ_inv : ρ ≤ 1 / M := div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
  have hderiv_G : ∀ t ∈ uIcc (0 : ℝ) ρ,
      HasDerivAt (fun u : ℝ ↦ u + α * (u + Real.log (1 - u))) (1 - α * t / (1 - t)) t := by
    intro t ht; rw [uIcc_of_le hρ_pos.le] at ht
    have h1t_pos : 0 < 1 - t := by linarith [ht.2]
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    refine ((hasDerivAt_id t).add
      (((hasDerivAt_id t).add (hlin.log h1t_pos.ne')).const_mul α)).congr_deriv ?_
    field_simp [h1t_pos.ne']; ring
  have hcont_maj : ContinuousOn (fun t : ℝ ↦ 1 - α * t / (1 - t)) (uIcc (0 : ℝ) ρ) := by
    rw [uIcc_of_le hρ_pos.le]
    exact continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.sub continuousOn_id) fun _ ht ↦ by linarith [ht.2])
  have hint_σ : (∫ t in (0 : ℝ)..ρ, (1 - α * t / (1 - t))) = σ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_G hcont_maj.intervalIntegrable]
    simp [σ]
  have hhalf_le_σ : ρ / 2 ≤ σ := by
    have h1αρ : (1 + α) * ρ = 1 := mul_one_div_cancel h1α_pos.ne'
    have hc : Continuous (fun t : ℝ ↦ 1 - (1 + α) * t) := by fun_prop
    have hlin_int : (∫ t in (0 : ℝ)..ρ, (1 - (1 + α) * t)) = ρ / 2 := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) ρ,
          HasDerivAt (fun u : ℝ ↦ u - (1 + α) * u ^ 2 / 2) (1 - (1 + α) * t) t := fun t _ ↦
        ((hasDerivAt_id t).sub (((hasDerivAt_pow 2 t).const_mul (1 + α)).div_const 2)).congr_deriv
          (by simp; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hc.intervalIntegrable (μ := volume) 0 ρ)]
      rw [show ρ - (1 + α) * ρ ^ 2 / 2 - (0 - (1 + α) * 0 ^ 2 / 2) =
        ρ - ((1 + α) * ρ) * ρ / 2 by ring, h1αρ]; ring
    have hm := intervalIntegral.integral_mono_on hρ_pos.le
      (hc.intervalIntegrable (μ := volume) 0 ρ) hcont_maj.intervalIntegrable fun t ht ↦ by
        have h1t : 0 < 1 - t := by linarith [ht.2]
        have h1αt : (1 + α) * t ≤ 1 := (mul_le_mul_of_nonneg_left ht.2 h1α_pos.le).trans_eq h1αρ
        have hdiff : (1 - α * t / (1 - t)) - (1 - (1 + α) * t) =
            t * (1 - (1 + α) * t) / (1 - t) := by field_simp [h1t.ne']; ring
        have hnn : 0 ≤ t * (1 - (1 + α) * t) / (1 - t) :=
          div_nonneg (mul_nonneg ht.1 (by linarith)) h1t.le
        linarith
    rwa [hlin_int, hint_σ] at hm
  have hσ_pos : 0 < σ := (half_pos hρ_pos).trans_le hhalf_le_σ
  obtain ⟨hinj, hcov, hsch⟩ := injOn_and_isSchlichtDisk_of_stretch_subdisc hM1 hρ_pos hρ_lt1
    hρ_inv hσ_pos hf hf0 hlam0 hbound
    (fun _ ↦ by
      rw [← hint_σ]
      have hm := intervalIntegral.integral_mono_on hρ_pos.le hcont_maj.intervalIntegrable
        (intervalIntegrable_const (μ := volume) (c := (1 : ℝ))) fun t ht ↦ by
          have h1t : 0 < 1 - t := by linarith [ht.2]
          have hnn : 0 ≤ α * t / (1 - t) := div_nonneg (mul_nonneg hα_pos.le ht.1) h1t.le
          linarith
      simpa using hm)
    (fun hM_gt ↦ by
      have hM_pos : 0 < M := by linarith
      have h1M_lt1 : 1 / M < 1 := (div_lt_one hM_pos).mpr hM_gt
      rw [← hint_σ, ← integral_eq_boundedStretchSphereLowerBound hM_pos hρ_pos.le
        (hρ_lt1.trans hM_gt)]
      have hcont_rhs : ContinuousOn
          (fun t : ℝ ↦ 1 - M * (1 - (1 / M) ^ 2) * t / (1 - (1 / M) * t)) (uIcc (0 : ℝ) ρ) := by
        rw [uIcc_of_le hρ_pos.le]
        exact continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).div
          (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun t ht ↦ by
            linarith [mul_le_of_le_one_left ht.1 h1M_lt1.le, ht.2])
      refine intervalIntegral.integral_mono_on hρ_pos.le hcont_maj.intervalIntegrable
        hcont_rhs.intervalIntegrable fun t ht ↦ ?_
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have hden_le : 1 - t ≤ 1 - (1 / M) * t := by
        linarith [mul_le_of_le_one_left ht.1 h1M_lt1.le]
      have hnum : M * (1 - (1 / M) ^ 2) * t ≤ α * t :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (1 / M)]) ht.1
      have hq : M * (1 - (1 / M) ^ 2) * t / (1 - (1 / M) * t) ≤ α * t / (1 - t) :=
        div_le_div₀ (mul_nonneg hα_pos.le ht.1) hnum h1t hden_le
      linarith)
  exact ⟨hhalf_le_σ, hσ_pos, hinj, hcov, hsch⟩

end SharedHelpers

/-! ### Section 1: Chen--Gauthier--Hengartner (2000) Bounded Harmonic Estimate (Theorem A) -/

section ChenGauthierBounded

/-- The minimum value $m = \inf_{0 < r < 1} \frac{3 - r^2}{r(1 - r^2)} \approx 6.85099$ appearing
in the Chen--Gauthier--Hengartner (2000) Landau-type theorem for bounded harmonic mappings. -/
@[expose] noncomputable def chenGauthierMin : ℝ :=
  sInf ((fun r : ℝ ↦ (3 - r ^ 2) / (r * (1 - r ^ 2))) '' Ioo 0 1)

/-- Definitional formula for `chenGauthierMin`. -/
lemma chenGauthierMin_def :
    chenGauthierMin = sInf ((fun r : ℝ ↦ (3 - r ^ 2) / (r * (1 - r ^ 2))) '' Ioo 0 1) := rfl

/-- Exact attainment and `IsLeast` characterization of `chenGauthierMin` at the unique minimizer
`r₀ = Real.sqrt (4 - Real.sqrt 13) ∈ Set.Ioo 0 1`. -/
theorem isLeast_chenGauthierMin :
    let r₀ : ℝ := Real.sqrt (4 - Real.sqrt 13)
    r₀ ∈ Ioo (0 : ℝ) 1 ∧ chenGauthierMin = (3 - r₀ ^ 2) / (r₀ * (1 - r₀ ^ 2)) ∧
      IsLeast ((fun r : ℝ ↦ (3 - r ^ 2) / (r * (1 - r ^ 2))) '' Ioo 0 1) chenGauthierMin := by
  intro r₀
  set s : ℝ := Real.sqrt 13
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h4s_pos : 0 < 4 - s := by nlinarith
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr h4s_pos
  have hr₀_sq : r₀ ^ 2 = 4 - s := Real.sq_sqrt h4s_pos.le
  have hr₀_lt1 : r₀ < 1 := (sq_lt_sq₀ hr₀_pos.le zero_le_one).mp (by rw [hr₀_sq]; nlinarith)
  have hr₀_mem : r₀ ∈ Ioo (0 : ℝ) 1 := ⟨hr₀_pos, hr₀_lt1⟩
  have hquartic : r₀ ^ 4 - 8 * r₀ ^ 2 + 3 = 0 := by
    rw [show r₀ ^ 4 = (r₀ ^ 2) ^ 2 by ring, hr₀_sq]; nlinarith [hs_sq]
  let φ : ℝ → ℝ := fun r ↦ (3 - r ^ 2) / (r * (1 - r ^ 2))
  have hmin_le : ∀ r ∈ Ioo (0 : ℝ) 1, φ r₀ ≤ φ r := fun r hr ↦ by
    have hr0 : 0 < r := hr.1
    have hr_den : 0 < r * (1 - r ^ 2) := mul_pos hr0 (by nlinarith [hr.1, hr.2])
    have hr₀_den : 0 < r₀ * (1 - r₀ ^ 2) := mul_pos hr₀_pos (by nlinarith)
    dsimp only [φ]; rw [div_le_div_iff₀ hr₀_den hr_den]
    have hid : (3 - r ^ 2) * (r₀ * (1 - r₀ ^ 2)) - (3 - r₀ ^ 2) * (r * (1 - r ^ 2)) =
        (r - r₀) ^ 2 * ((3 - r₀ ^ 2) * r + r₀ * (5 - r₀ ^ 2)) -
          (r - r₀) * (r₀ ^ 4 - 8 * r₀ ^ 2 + 3) := by ring
    have hlin_nn : 0 ≤ (3 - r₀ ^ 2) * r + r₀ * (5 - r₀ ^ 2) := by
      have : 0 < 3 - r₀ ^ 2 := by nlinarith
      have : 0 < 5 - r₀ ^ 2 := by nlinarith
      positivity
    rw [hquartic, mul_zero, sub_zero] at hid
    linarith [mul_nonneg (sq_nonneg (r - r₀)) hlin_nn]
  have hleast : IsLeast (φ '' Ioo 0 1) (φ r₀) :=
    ⟨⟨r₀, hr₀_mem, rfl⟩, by rintro _ ⟨r, hr, rfl⟩; exact hmin_le r hr⟩
  have heq : chenGauthierMin = φ r₀ := by rw [chenGauthierMin_def]; exact hleast.csInf_eq
  exact ⟨hr₀_mem, heq, heq ▸ hleast⟩

/-- Closed-form square identity `chenGauthierMin ^ 2 = (47 + 13 * Real.sqrt 13) / 2`. -/
theorem chenGauthierMin_sq_eq : chenGauthierMin ^ 2 = (47 + 13 * Real.sqrt 13) / 2 := by
  obtain ⟨hr₀_mem, heq, _⟩ := isLeast_chenGauthierMin
  set s : ℝ := Real.sqrt 13
  set r₀ : ℝ := Real.sqrt (4 - s)
  have hs_sq : s ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hr₀_sq : r₀ ^ 2 = 4 - s := Real.sq_sqrt (by nlinarith [Real.sqrt_nonneg 13])
  have hr₀_den : r₀ * (1 - r₀ ^ 2) ≠ 0 :=
    (mul_pos hr₀_mem.1 (by nlinarith [hr₀_mem.1, hr₀_mem.2])).ne'
  rw [heq, div_pow, div_eq_div_iff (pow_ne_zero 2 hr₀_den) two_ne_zero, mul_pow, hr₀_sq,
    show (1 - (4 - s)) ^ 2 = s ^ 2 - 6 * s + 9 by ring, hs_sq,
    show (4 - s) * (13 - 6 * s + 9) = 6 * s ^ 2 - 46 * s + 88 by ring, hs_sq]
  nlinarith [hs_sq]

/-- Strict lower bound `3 * Real.sqrt 3 < chenGauthierMin` (`3√3 ≈ 5.196 < 6.851`). -/
theorem three_mul_sqrt_three_lt_chenGauthierMin : 3 * Real.sqrt 3 < chenGauthierMin := by
  obtain ⟨hr₀_mem, heq, _⟩ := isLeast_chenGauthierMin
  have hm_pos : 0 < chenGauthierMin := by
    rw [heq]
    exact div_pos (by nlinarith [hr₀_mem.1, hr₀_mem.2])
      (mul_pos hr₀_mem.1 (by nlinarith [hr₀_mem.1, hr₀_mem.2]))
  have hsq3 : (3 * Real.sqrt 3) ^ 2 = 27 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs13_gt3 : 3 < Real.sqrt 13 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num), Real.sqrt_nonneg 13]
  refine (sq_lt_sq₀ (by positivity) hm_pos.le).mp ?_
  rw [hsq3, chenGauthierMin_sq_eq]; linarith

/-- Tight two-sided rational enclosure `685 / 100 < chenGauthierMin ∧ chenGauthierMin < 686 / 100`,
confirming the numerical value $m \approx 6.85$. -/
theorem chenGauthierMin_gt_and_lt :
    685 / 100 < chenGauthierMin ∧ chenGauthierMin < 686 / 100 := by
  have hm_pos : 0 < chenGauthierMin :=
    (by positivity : 0 < 3 * Real.sqrt 3).trans three_mul_sqrt_three_lt_chenGauthierMin
  set s : ℝ := Real.sqrt 13
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg 13
  have hs_sq : s ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hs_gt : 9369 < 2600 * s :=
    (sq_lt_sq₀ (by norm_num) (by positivity)).mp (by rw [mul_pow, hs_sq]; norm_num)
  have hs_lt : 16250 * s < 58899 :=
    (sq_lt_sq₀ (by positivity) (by norm_num)).mp (by rw [mul_pow, hs_sq]; norm_num)
  refine ⟨(sq_lt_sq₀ (by norm_num) hm_pos.le).mp ?_, (sq_lt_sq₀ hm_pos.le (by norm_num)).mp ?_⟩
  · rw [chenGauthierMin_sq_eq]; change (685 / 100 : ℝ) ^ 2 < (47 + 13 * s) / 2; linarith
  · rw [chenGauthierMin_sq_eq]; change (47 + 13 * s) / 2 < (686 / 100 : ℝ) ^ 2; linarith

/-- **Chen--Gauthier--Hengartner (2000) Landau-type theorem for bounded harmonic mappings**:
if `f` is harmonic on `Metric.ball 0 1` with `f 0 = 0`, `planarWirtingerDerivBar f 0 = 0`,
`planarWirtingerDeriv f 0 = 1`, and `‖f z‖ < M` for all `z ∈ Metric.ball 0 1`, then `0 < M`,
`f` is injective on `Metric.ball 0 ρ₀` (`ρ₀ = π ^ 2 / (16 * chenGauthierMin * M)`), and
`f '' Metric.ball 0 ρ₀` contains the schlicht disk `Metric.ball 0 σ₀` of radius
`σ₀ = ρ₀ / 2 = π ^ 2 / (32 * chenGauthierMin * M)`. -/
theorem injOn_and_isSchlichtDisk_chenGauthier_bounded
    {f : ℂ → ℂ} {M : ℝ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hbar0 : planarWirtingerDerivBar f 0 = 0) (hz0 : planarWirtingerDeriv f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < M) :
    let ρ₀ : ℝ := Real.pi ^ 2 / (16 * chenGauthierMin * M)
    let σ₀ : ℝ := ρ₀ / 2
    0 < M ∧ σ₀ = Real.pi ^ 2 / (32 * chenGauthierMin * M) ∧ Set.InjOn f (ball (0 : ℂ) ρ₀) ∧
      ball (0 : ℂ) σ₀ ⊆ f '' ball (0 : ℂ) ρ₀ ∧ IsSchlichtDisk f 0 σ₀ := by
  intro ρ₀ σ₀
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hM_pos : 0 < M := by simpa [hf0] using hbound 0 h0_mem
  have hlam0 : minDirectionalStretch f 0 = 1 := by
    rw [minDirectionalStretch_apply, hz0, hbar0]; norm_num
  have hmax0 : maxDirectionalStretch f 0 = 1 := by
    rw [maxDirectionalStretch_apply, hz0, hbar0]; norm_num
  have hcol : ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) * maxDirectionalStretch f z ≤ 4 * M / Real.pi := fun z hz ↦ by
    rw [maxDirectionalStretch_apply]
    exact one_sub_norm_sq_mul_norm_wirtinger_add_le_four_mul_div_pi hf
      (fun w hw ↦ (hbound w hw).le) hz
  have h4M_ge_pi : 1 ≤ 4 * M / Real.pi := by
    have h0 := hcol 0 h0_mem; rwa [norm_zero, zero_pow two_ne_zero, sub_zero, one_mul, hmax0] at h0
  set C : ℝ := Real.sqrt 3
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by norm_num)
  have hC_gt1 : 1 < C := by
    dsimp only [C]; rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hC_sq : C ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set M_P : ℝ := 6 * M / Real.pi
  have hMP_gt1 : 1 < M_P := by
    have hrel : M_P = (3 / 2) * (4 * M / Real.pi) := by dsimp only [M_P]; ring
    linarith
  have hm_gt : 3 * C < chenGauthierMin := three_mul_sqrt_three_lt_chenGauthierMin
  have hm_pos : 0 < chenGauthierMin := (by positivity : 0 < 3 * C).trans hm_gt
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hρ₀_pos : 0 < ρ₀ := by dsimp only [ρ₀]; positivity
  have hσ₀_pos : 0 < σ₀ := half_pos hρ₀_pos
  have hCρ₀_le : C * ρ₀ ≤ 1 / M_P := by
    have hrew : C * ρ₀ = (Real.pi / (6 * M)) * (3 * C * Real.pi / (8 * chenGauthierMin)) := by
      dsimp only [ρ₀]; field_simp [hm_pos.ne', hM_pos.ne']; ring
    have h1MP : 1 / M_P = Real.pi / (6 * M) := one_div_div _ _
    have hfrac_le : 3 * C * Real.pi / (8 * chenGauthierMin) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_lt_four]
    rw [hrew, h1MP]; exact mul_le_of_le_one_right (by positivity) hfrac_le
  have hP_bound : ∀ w ∈ ball (0 : ℂ) 1, maxDirectionalStretch f (w / (C : ℂ)) ≤ M_P := fun w hw ↦ by
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hdiv_mem : w / (C : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hC_pos.le,
        div_lt_one hC_pos]
      exact hw_lt.trans hC_gt1
    have hden : 2 / 3 ≤ 1 - ‖w / (C : ℂ)‖ ^ 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hC_pos.le, div_pow, hC_sq]
      nlinarith [norm_nonneg w]
    have hc_step := (mul_le_mul_of_nonneg_right hden
      (maxDirectionalStretch_nonneg f (w / (C : ℂ)))).trans (hcol _ hdiv_mem)
    have h64 : M_P = (3 / 2) * (4 * M / Real.pi) := by dsimp only [M_P]; ring
    linarith
  have hR_le : C * σ₀ ≤ boundedStretchSphereLowerBound M_P (C * ρ₀) :=
    (le_of_eq (by dsimp only [σ₀]; ring)).trans
      (half_le_boundedStretchSphereLowerBound hMP_gt1 (by positivity) hCρ₀_le)
  obtain ⟨hinj, hcov, hsch⟩ := injOn_and_isSchlichtDisk_of_rescaled_subdisc hC_gt1 hMP_gt1
    hρ₀_pos hCρ₀_le hσ₀_pos hR_le hf hf0 hlam0 hP_bound
  refine ⟨hM_pos, ?_, hinj, hcov, hsch⟩
  dsimp only [σ₀, ρ₀]; field_simp [hm_pos.ne', hM_pos.ne']; ring

end ChenGauthierBounded

/-! ### Section 2: Bounded-Stretch Estimates of Grigoryan (Theorem D) and CGH (Theorem B) -/

section BoundedStretchPrior

/-- **Grigoryan (2006) Landau-type theorem for harmonic mappings of bounded maximal stretch**:
if `f` is harmonic on `Metric.ball 0 1` with `f 0 = 0`, `minDirectionalStretch f 0 = 1`, and
`maxDirectionalStretch f z ≤ Λ` on `Metric.ball 0 1`, then `1 ≤ Λ`, `0 < σ₃`, `f` is injective on
`Metric.ball 0 ρ₃` (`ρ₃ = 1 / (1 + Λ)`), and `f '' Metric.ball 0 ρ₃` contains the schlicht disk
`Metric.ball 0 σ₃` of radius `σ₃ = 1 - Λ * Real.log (1 + 1 / Λ)`. -/
theorem injOn_and_isSchlichtDisk_grigoryan_stretch
    {f : ℂ → ℂ} {Λ : ℝ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ Λ) :
    let ρ₃ : ℝ := 1 / (1 + Λ)
    let σ₃ : ℝ := 1 - Λ * Real.log (1 + 1 / Λ)
    1 ≤ Λ ∧ 0 < σ₃ ∧ Set.InjOn f (ball (0 : ℂ) ρ₃) ∧
      ball (0 : ℂ) σ₃ ⊆ f '' ball (0 : ℂ) ρ₃ ∧ IsSchlichtDisk f 0 σ₃ := by
  intro ρ₃ σ₃
  have hΛ_ge1 : 1 ≤ Λ := by
    linarith [hbound 0 (mem_ball_self zero_lt_one),
      minDirectionalStretch_le_maxDirectionalStretch f 0]
  have hΛ_pos : 0 < Λ := by linarith
  have h1Λ_pos : 0 < 1 + Λ := by linarith
  obtain ⟨_, hσ_pos, hinj, hcov, hsch⟩ :=
    injOn_and_isSchlichtDisk_of_stretch_le_majorant hΛ_ge1 le_rfl hf hf0 hlam0 hbound
  have hσ_eq : ρ₃ + Λ * (ρ₃ + Real.log (1 - ρ₃)) = σ₃ := by
    rw [show 1 - ρ₃ = (1 + 1 / Λ)⁻¹ by dsimp only [ρ₃]; field_simp [hΛ_pos.ne', h1Λ_pos.ne']; ring,
      Real.log_inv]
    have hlin : ρ₃ + Λ * ρ₃ = 1 := by dsimp only [ρ₃]; field_simp [h1Λ_pos.ne']
    dsimp only [σ₃]; linarith
  rw [hσ_eq] at hσ_pos hcov hsch
  exact ⟨hΛ_ge1, hσ_pos, hinj, hcov, hsch⟩

/-- **Chen--Gauthier--Hengartner (2000) Landau-type theorem for bounded-stretch harmonic mappings**
(together with Grigoryan's strict radius improvements `ρ₁ < 1 / (1 + Λ)` and
`σ₁ < 1 - Λ * Real.log (1 + 1 / Λ)`): under `f 0 = 0`, `minDirectionalStretch f 0 = 1`, and
`maxDirectionalStretch f z ≤ Λ` on `Metric.ball 0 1`, `f` is injective on `Metric.ball 0 ρ₁`
(`ρ₁ = π / (4 * (1 + Λ))`) and `f '' Metric.ball 0 ρ₁` contains the schlicht disk
`Metric.ball 0 σ₁` with `σ₁ = ρ₁ / 2 = π / (8 * (1 + Λ))`. -/
theorem injOn_and_isSchlichtDisk_chenGauthier_stretch {f : ℂ → ℂ} {Λ : ℝ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ Λ) :
    let ρ₁ : ℝ := Real.pi / (4 * (1 + Λ))
    let σ₁ : ℝ := ρ₁ / 2
    1 ≤ Λ ∧ σ₁ = Real.pi / (8 * (1 + Λ)) ∧ ρ₁ < 1 / (1 + Λ) ∧
      σ₁ < 1 - Λ * Real.log (1 + 1 / Λ) ∧ Set.InjOn f (ball (0 : ℂ) ρ₁) ∧
      ball (0 : ℂ) σ₁ ⊆ f '' ball (0 : ℂ) ρ₁ ∧ IsSchlichtDisk f 0 σ₁ := by
  intro ρ₁ σ₁
  have hΛ_ge1 : 1 ≤ Λ := (injOn_and_isSchlichtDisk_grigoryan_stretch hf hf0 hlam0 hbound).1
  have hΛ_pos : 0 < Λ := by linarith
  have h1Λ_pos : 0 < 1 + Λ := by linarith
  have hρ₁_pos : 0 < ρ₁ := by dsimp only [ρ₁]; positivity
  have hσ₁_pos : 0 < σ₁ := half_pos hρ₁_pos
  have hρ₁_lt_ρ₃ : ρ₁ < 1 / (1 + Λ) := by
    dsimp only [ρ₁]; rw [div_lt_div_iff₀ (by positivity) h1Λ_pos]; nlinarith [Real.pi_lt_four]
  have hρ₁_lt1 : ρ₁ < 1 := hρ₁_lt_ρ₃.trans ((div_lt_one h1Λ_pos).mpr (by linarith))
  have hρ₁_inv : ρ₁ ≤ 1 / Λ :=
    hρ₁_lt_ρ₃.le.trans (div_le_div_of_nonneg_left zero_le_one hΛ_pos (by linarith))
  have hσ₁_lt_σ₃ : σ₁ < 1 - Λ * Real.log (1 + 1 / Λ) := by
    obtain ⟨hhalf_le, _, _, _, _⟩ :=
      injOn_and_isSchlichtDisk_of_stretch_le_majorant hΛ_ge1 le_rfl hf hf0 hlam0 hbound
    rw [show 1 - 1 / (1 + Λ) = (1 + 1 / Λ)⁻¹ by field_simp [hΛ_pos.ne', h1Λ_pos.ne']; ring,
      Real.log_inv] at hhalf_le
    have hlin : 1 / (1 + Λ) + Λ * (1 / (1 + Λ)) = 1 := by field_simp [h1Λ_pos.ne']
    dsimp only [σ₁]; linarith
  obtain ⟨hinj, hcov, hsch⟩ := injOn_and_isSchlichtDisk_of_stretch_subdisc hΛ_ge1 hρ₁_pos hρ₁_lt1
    hρ₁_inv hσ₁_pos hf hf0 hlam0 hbound (fun _ ↦ by dsimp only [σ₁]; linarith)
    (fun hΛ_gt ↦ half_le_boundedStretchSphereLowerBound hΛ_gt hρ₁_pos.le hρ₁_inv)
  refine ⟨hΛ_ge1, ?_, hρ₁_lt_ρ₃, hσ₁_lt_σ₃, hinj, hcov, hsch⟩
  dsimp only [σ₁, ρ₁]; field_simp [h1Λ_pos.ne']; ring

end BoundedStretchPrior

/-! ### Section 3: Grigoryan (2006) Unit-Jacobian Bounded Harmonic Estimate (Theorem C) -/

section GrigoryanBounded

/-- Univalence radius $\rho_2(M) = 1 - \frac{2\sqrt{2}\,M}{\sqrt{\pi + 8 M^2}}$ in Grigoryan's
(2006) Landau-type theorem for bounded harmonic mappings with $J_f(0) = 1$. -/
@[expose] noncomputable def grigoryanBoundedRadius (M : ℝ) : ℝ :=
  1 - 2 * Real.sqrt 2 * M / Real.sqrt (Real.pi + 8 * M ^ 2)

/-- Definitional formula for `grigoryanBoundedRadius`. -/
lemma grigoryanBoundedRadius_def (M : ℝ) :
    grigoryanBoundedRadius M = 1 - 2 * Real.sqrt 2 * M / Real.sqrt (Real.pi + 8 * M ^ 2) := rfl

/-- Schlicht-disk radius $\sigma_2(M) = \frac{\pi}{4M} + 4M - 4M\sqrt{1 + \frac{\pi}{8M^2}}$ in
Grigoryan's (2006) Landau-type theorem for bounded harmonic mappings with $J_f(0) = 1$. -/
@[expose] noncomputable def grigoryanBoundedSchlichtRadius (M : ℝ) : ℝ :=
  Real.pi / (4 * M) + 4 * M - 4 * M * Real.sqrt (1 + Real.pi / (8 * M ^ 2))

/-- Definitional formula for `grigoryanBoundedSchlichtRadius`. -/
lemma grigoryanBoundedSchlichtRadius_def (M : ℝ) :
    grigoryanBoundedSchlichtRadius M =
      Real.pi / (4 * M) + 4 * M - 4 * M * Real.sqrt (1 + Real.pi / (8 * M ^ 2)) := rfl

/-- Positivity, `0 < ρ₂ < 1`, tail identity `2 * M * (1 / (1 - ρ₂) ^ 2 - 1) = π / (4 * M)`, and
square formula `σ₂ = 2 * M * (Real.sqrt (1 + π / (8 * M ^ 2)) - 1) ^ 2 > 0` for `0 < M`. -/
theorem grigoryanBoundedRadius_and_schlichtRadius_identities {M : ℝ} (hM : 0 < M) :
    0 < grigoryanBoundedRadius M ∧ grigoryanBoundedRadius M < 1 ∧
      0 < grigoryanBoundedSchlichtRadius M ∧
      grigoryanBoundedSchlichtRadius M =
        2 * M * (Real.sqrt (1 + Real.pi / (8 * M ^ 2)) - 1) ^ 2 ∧
      2 * M * (1 / (1 - grigoryanBoundedRadius M) ^ 2 - 1) = Real.pi / (4 * M) ∧
      (Real.pi / (4 * M)) * grigoryanBoundedRadius M -
          2 * M * (1 / (1 - grigoryanBoundedRadius M) - 1 - grigoryanBoundedRadius M) =
        grigoryanBoundedSchlichtRadius M := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden_arg : 0 < Real.pi + 8 * M ^ 2 := by positivity
  have hquot_pos : 0 < 2 * Real.sqrt 2 * M / Real.sqrt (Real.pi + 8 * M ^ 2) :=
    div_pos (by positivity) (Real.sqrt_pos.mpr hden_arg)
  have hquot_sq : (2 * Real.sqrt 2 * M / Real.sqrt (Real.pi + 8 * M ^ 2)) ^ 2 =
      8 * M ^ 2 / (Real.pi + 8 * M ^ 2) := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hden_arg.le]; ring
  have hquot_lt1 : 2 * Real.sqrt 2 * M / Real.sqrt (Real.pi + 8 * M ^ 2) < 1 :=
    (sq_lt_sq₀ hquot_pos.le zero_le_one).mp
      (by rw [hquot_sq, one_pow, div_lt_one hden_arg]; linarith)
  have hρ_pos : 0 < grigoryanBoundedRadius M := by rw [grigoryanBoundedRadius_def]; linarith
  have hρ_lt1 : grigoryanBoundedRadius M < 1 := by rw [grigoryanBoundedRadius_def]; linarith
  have h1_sub : 1 - grigoryanBoundedRadius M =
      2 * Real.sqrt 2 * M / Real.sqrt (Real.pi + 8 * M ^ 2) := by
    rw [grigoryanBoundedRadius_def]; ring
  set S : ℝ := Real.sqrt (1 + Real.pi / (8 * M ^ 2))
  have hS_arg : 0 < 1 + Real.pi / (8 * M ^ 2) := by positivity
  have hS_sq : S ^ 2 = 1 + Real.pi / (8 * M ^ 2) := Real.sq_sqrt hS_arg.le
  have hS_gt1 : 1 < S := (sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp
    (by rw [hS_sq]; linarith [div_pos hpi (by positivity : 0 < 8 * M ^ 2)])
  have hσ_fac : grigoryanBoundedSchlichtRadius M = 2 * M * (S - 1) ^ 2 := by
    rw [grigoryanBoundedSchlichtRadius_def]
    change Real.pi / (4 * M) + 4 * M - 4 * M * S = 2 * M * (S - 1) ^ 2
    rw [show (S - 1) ^ 2 = S ^ 2 - 2 * S + 1 by ring, hS_sq]; field_simp [hM.ne']; ring
  have hσ_pos : 0 < grigoryanBoundedSchlichtRadius M := by
    rw [hσ_fac]; exact mul_pos (by positivity) (sq_pos_of_pos (by linarith))
  have hinv_sq : 1 / (1 - grigoryanBoundedRadius M) ^ 2 = 1 + Real.pi / (8 * M ^ 2) := by
    rw [h1_sub, hquot_sq]; field_simp [hM.ne', hden_arg.ne']; ring
  have htail_deriv :
      2 * M * (1 / (1 - grigoryanBoundedRadius M) ^ 2 - 1) = Real.pi / (4 * M) := by
    rw [hinv_sq]; field_simp [hM.ne']; ring
  have hinv_eq_S : 1 / (1 - grigoryanBoundedRadius M) = S := by
    have h1_pos : 0 < 1 - grigoryanBoundedRadius M := by linarith
    exact (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      (by rw [div_pow, one_pow, hinv_sq, hS_sq])
  have hρ_eq_S : grigoryanBoundedRadius M = 1 - 1 / S := by
    have : 1 - grigoryanBoundedRadius M = 1 / S := by rw [← hinv_eq_S, one_div_one_div]
    linarith
  have hsphere_id : (Real.pi / (4 * M)) * grigoryanBoundedRadius M -
      2 * M * (1 / (1 - grigoryanBoundedRadius M) - 1 - grigoryanBoundedRadius M) =
        grigoryanBoundedSchlichtRadius M := by
    have hpi4M : Real.pi / (4 * M) = 2 * M * (S ^ 2 - 1) := by
      rw [hS_sq]; field_simp [hM.ne']; ring
    have hS_ne : S ≠ 0 := by linarith
    rw [hpi4M, hinv_eq_S, hρ_eq_S, hσ_fac]; field_simp [hS_ne]; ring
  exact ⟨hρ_pos, hρ_lt1, hσ_pos, hσ_fac, htail_deriv, hsphere_id⟩

/-- **Harmonic Carath\'eodory Maclaurin coefficient inequality**: if `h` and `g` are holomorphic on
`Metric.ball 0 1` with `h 0 + conj (g 0) = 0` and `‖h z + conj (g z)‖ ≤ M` throughout
`Metric.ball 0 1`, then `‖taylorCoeffAtZero h n‖ + ‖taylorCoeffAtZero g n‖ ≤ 2 * M` for `1 ≤ n`. -/
theorem norm_taylorCoeffAtZero_add_le_two_mul_of_norm_add_conj_le {h g : ℂ → ℂ} {M : ℝ} {n : ℕ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (h0 : h 0 + conj (g 0) = 0) (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖h z + conj (g z)‖ ≤ M)
    (hn : 1 ≤ n) : ‖taylorCoeffAtZero h n‖ + ‖taylorCoeffAtZero g n‖ ≤ 2 * M := by
  set a : ℕ → ℂ := taylorCoeffAtZero h
  set b : ℕ → ℂ := taylorCoeffAtZero g
  set θ : ℝ := ((b n).arg - (a n).arg) / 2
  set φ : ℝ := ((a n).arg + (b n).arg) / 2
  set u : ℂ := Complex.exp ((θ : ℂ) * I)
  have hu_norm : ‖u‖ = 1 := norm_exp_ofReal_mul_I θ
  have hu_align : ‖u * a n + conj u * b n‖ = ‖a n‖ + ‖b n‖ := by
    have hexp : ∀ (z : ℂ) (ψ : ℝ),
        Complex.exp ((ψ : ℂ) * I) * z = (‖z‖ : ℂ) * Complex.exp (((ψ + z.arg : ℝ) : ℂ) * I) :=
      fun z ψ ↦ by
        conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
        rw [show Complex.exp ((ψ : ℂ) * I) * ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * I)) =
          (‖z‖ : ℂ) * (Complex.exp ((ψ : ℂ) * I) * Complex.exp ((z.arg : ℂ) * I)) by ring,
          ← Complex.exp_add, ← add_mul, ← ofReal_add]
    have hconj_u : conj u = Complex.exp (((-θ : ℝ) : ℂ) * I) := by
      dsimp only [u]; rw [← exp_conj, map_mul, conj_ofReal, conj_I, ofReal_neg]; ring_nf
    have ha_eq : u * a n = (‖a n‖ : ℂ) * Complex.exp ((φ : ℂ) * I) := by
      simpa [show θ + (a n).arg = φ by dsimp only [θ, φ]; ring] using hexp (a n) θ
    have hb_eq : conj u * b n = (‖b n‖ : ℂ) * Complex.exp ((φ : ℂ) * I) := by
      rw [hconj_u]
      simpa [show -θ + (b n).arg = φ by dsimp only [θ, φ]; ring] using hexp (b n) (-θ)
    rw [ha_eq, hb_eq, ← add_mul, ← ofReal_add, norm_mul, norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  let P : ℂ → ℂ := fun z ↦ (M : ℂ) - (u * h z + conj u * g z)
  have hP_re_eq : ∀ z : ℂ, (P z).re = M - (u * (h z + conj (g z))).re := fun z ↦ by
    dsimp only [P]; rw [sub_re, ofReal_re, add_re, mul_add, add_re]; congr 2
    rw [← conj_re, show conj (conj u * g z) = u * conj (g z) by rw [map_mul, conj_conj]]
  have hP_cara : IsCaratheodoryOnDisc P := by
    rw [isCaratheodoryOnDisc_iff]
    refine ⟨(differentiableOn_const (M : ℂ)).sub ((hh.const_mul u).add (hg.const_mul (conj u))),
      fun z hz ↦ ?_⟩
    rw [hP_re_eq z]
    have hle : (u * (h z + conj (g z))).re ≤ M :=
      (re_le_norm _).trans (by rw [norm_mul, hu_norm, one_mul]; exact hbound z hz)
    linarith
  have hP0_re : (P 0).re = M := by rw [hP_re_eq 0, h0, mul_zero, zero_re, sub_zero]
  have hP_hasSum : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (if k = 0 then (M : ℂ) - (u * a 0 + conj u * b 0)
        else -(u * a k + conj u * b k)) * z ^ k) (P z) := fun z hz ↦ by
    refine ((hasSum_ite_eq (0 : ℕ) (M : ℂ)).sub
      (((hasSum_taylorCoeffAtZero_mul_pow hh hz).mul_left u).add
        ((hasSum_taylorCoeffAtZero_mul_pow hg hz).mul_left (conj u)))).congr_fun fun k ↦ ?_
    by_cases hk0 : k = 0
    · subst hk0; simp [a, b]
    · simp only [hk0, ↓reduceIte]; ring
  have hcoeff : iteratedDeriv n P 0 / (n.factorial : ℂ) = -(u * a n + conj u * b n) := by
    have h1 := taylorCoeffZero_eq_of_hasSum_on_ball hP_hasSum n
    rw [taylorCoeffZero_def] at h1; simpa [Nat.one_le_iff_ne_zero.mp hn] using h1
  have hcara_bound := hP_cara.norm_iteratedDeriv_zero_div_factorial_le hn
  rwa [hcoeff, norm_neg, hu_align, hP0_re] at hcara_bound

private lemma norm_pow_sub_pow_le {z₁ z₂ : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hz₁ : ‖z₁‖ ≤ r) (hz₂ : ‖z₂‖ ≤ r) :
    ∀ m : ℕ, ‖z₁ ^ m - z₂ ^ m‖ ≤ (m : ℝ) * r ^ (m - 1) * ‖z₁ - z₂‖
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
      have ih := norm_pow_sub_pow_le hr hz₁ hz₂ (m + 1)
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hsp : z₁ ^ (m + 2) - z₂ ^ (m + 2) =
          z₁ * (z₁ ^ (m + 1) - z₂ ^ (m + 1)) + (z₁ - z₂) * z₂ ^ (m + 1) := by
        simp only [pow_succ']; ring
      rw [hsp]
      calc
        ‖z₁ * (z₁ ^ (m + 1) - z₂ ^ (m + 1)) + (z₁ - z₂) * z₂ ^ (m + 1)‖
            ≤ ‖z₁‖ * ‖z₁ ^ (m + 1) - z₂ ^ (m + 1)‖ + ‖z₁ - z₂‖ * ‖z₂‖ ^ (m + 1) :=
              (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul, norm_pow])
        _ ≤ r * ((↑(m + 1) : ℝ) * r ^ m * ‖z₁ - z₂‖) + ‖z₁ - z₂‖ * r ^ (m + 1) :=
              add_le_add (mul_le_mul hz₁ ih (norm_nonneg _) hr)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz₂ _)
                  (norm_nonneg _))
        _ = (↑(m + 2) : ℝ) * r ^ (m + 1) * ‖z₁ - z₂‖ := by push_cast; rw [pow_succ']; ring

private lemma norm_of_hasSum_le_of_hasSum {u : ℕ → ℂ} {v : ℕ → ℝ} {S : ℂ} {T : ℝ}
    (hu : HasSum u S) (hv : HasSum v T) (hbound : ∀ n : ℕ, ‖u n‖ ≤ v n) : ‖S‖ ≤ T := by
  have hun := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hv.summable
  rw [← hu.tsum_eq, ← hv.tsum_eq]
  exact (norm_tsum_le_tsum_norm hun).trans (hun.tsum_le_tsum hbound hv.summable)

private lemma grigoryan_bounded_core {f : ℂ → ℂ} {M ρ₂ σ₂ : ℝ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < M)
    (hM_pos : 0 < M) (hlam0_ge : Real.pi / (4 * M) ≤ minDirectionalStretch f 0)
    (hρ₂_pos : 0 < ρ₂) (hρ₂_lt1 : ρ₂ < 1) (hσ₂_pos : 0 < σ₂)
    (htail_deriv : 2 * M * (1 / (1 - ρ₂) ^ 2 - 1) = Real.pi / (4 * M))
    (hsphere_id : (Real.pi / (4 * M)) * ρ₂ - 2 * M * (1 / (1 - ρ₂) - 1 - ρ₂) = σ₂) :
    Set.InjOn f (ball (0 : ℂ) ρ₂) ∧ ball (0 : ℂ) σ₂ ⊆ f '' ball (0 : ℂ) ρ₂ ∧
      IsSchlichtDisk f 0 σ₂ := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  obtain ⟨h, g, hh_an, hg_an, hg0, hfg⟩ := exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf
  have hh : DifferentiableOn ℂ h (ball 0 1) := hh_an.differentiableOn
  have hg : DifferentiableOn ℂ g (ball 0 1) := hg_an.differentiableOn
  have hh0 : h 0 = 0 := by
    have h0 := hfg 0 h0_mem; rw [hf0, hg0, map_zero, add_zero] at h0; exact h0.symm
  set a : ℕ → ℂ := taylorCoeffAtZero h
  set b : ℕ → ℂ := taylorCoeffAtZero g
  have ha0 : a 0 = 0 := by simp [a, hh0]
  have hb0 : b 0 = 0 := by simp [b, hg0]
  have hcoeff_le : ∀ n : ℕ, 1 ≤ n → ‖a n‖ + ‖b n‖ ≤ 2 * M := fun n hn ↦
    norm_taylorCoeffAtZero_add_le_two_mul_of_norm_add_conj_le hh hg
      (by rw [hh0, hg0, map_zero, add_zero])
      (fun z hz ↦ by rw [← hfg z hz]; exact (hbound z hz).le) hn
  let L : ℂ → ℂ := fun w ↦ a 1 * w + conj (b 1 * w)
  have hL_lb : ∀ w : ℂ, (Real.pi / (4 * M)) * ‖w‖ ≤ ‖L w‖ := fun w ↦ by
    have hmin_eq := minDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hh hg hfg h0_mem
    have ha1 : a 1 = deriv h 0 := by simp [a]
    have hb1 : b 1 = deriv g 0 := by simp [b]
    refine (mul_le_mul_of_nonneg_right hlam0_ge (norm_nonneg w)).trans ?_
    rw [hmin_eq, ← ha1, ← hb1]; exact abs_norm_sub_norm_mul_le_norm_add_conj_mul (a 1) (b 1) w
  have hf_tail : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ a (n + 2) * z ^ (n + 2) + conj (b (n + 2) * z ^ (n + 2)))
        (f z - L z) := fun z hz ↦ by
    have hsum_h := hasSum_taylorCoeffAtZero_mul_pow hh hz
    have hsum_gc : HasSum (fun k : ℕ ↦ conj (b k * z ^ k)) (conj (g z)) :=
      conjCLE.toContinuousLinearMap.hasSum (hasSum_taylorCoeffAtZero_mul_pow hg hz)
    have hsum_f : HasSum (fun k : ℕ ↦ a k * z ^ k + conj (b k * z ^ k)) (f z) := by
      rw [hfg z hz]; exact hsum_h.add hsum_gc
    have hshift := (hasSum_nat_add_iff' 2).mpr hsum_f
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hshift; simpa [ha0, hb0, L] using hshift
  have hinj : Set.InjOn f (ball (0 : ℂ) ρ₂) := by
    intro z₁ hz₁ z₂ hz₂ hfz; by_contra hne
    set r : ℝ := max ‖z₁‖ ‖z₂‖
    have hr_nn : 0 ≤ r := le_max_of_le_left (norm_nonneg z₁)
    have hr_lt_ρ₂ : r < ρ₂ := max_lt (mem_ball_zero_iff.mp hz₁) (mem_ball_zero_iff.mp hz₂)
    have hr_lt1 : r < 1 := hr_lt_ρ₂.trans hρ₂_lt1
    have hr_norm_lt1 : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr_nn]
    have hdiff_sum : HasSum (fun n : ℕ ↦ a (n + 2) * (z₁ ^ (n + 2) - z₂ ^ (n + 2)) +
        conj (b (n + 2) * (z₁ ^ (n + 2) - z₂ ^ (n + 2)))) ((f z₁ - L z₁) - (f z₂ - L z₂)) :=
      ((hf_tail z₁ (ball_subset_ball hρ₂_lt1.le hz₁)).sub
        (hf_tail z₂ (ball_subset_ball hρ₂_lt1.le hz₂))).congr_fun fun n ↦ by
        simp only [mul_sub, map_sub]; ring
    have hgeom_deriv : HasSum (fun n : ℕ ↦ 2 * M * ‖z₁ - z₂‖ * ((n + 2 : ℝ) * r ^ (n + 1)))
        (2 * M * ‖z₁ - z₂‖ * (1 / (1 - r) ^ 2 - 1)) := by
      have hch : HasSum (fun k : ℕ ↦ ((k + 1 : ℝ) * r ^ k)) (1 / (1 - r) ^ 2) :=
        (hasSum_choose_mul_geometric_of_norm_lt_one 1 hr_norm_lt1).congr_fun fun k ↦ by
          rw [Nat.choose_one_right]; push_cast; rfl
      have hsh := (hasSum_nat_add_iff' 1).mpr hch; rw [Finset.sum_range_one] at hsh
      have hsh' : HasSum (fun n : ℕ ↦ (n + 2 : ℝ) * r ^ (n + 1)) (1 / (1 - r) ^ 2 - 1) := by
        convert hsh using 1
        · ext n; push_cast; ring
        · norm_num
      exact hsh'.mul_left (2 * M * ‖z₁ - z₂‖)
    have hterm_le : ∀ n : ℕ, ‖a (n + 2) * (z₁ ^ (n + 2) - z₂ ^ (n + 2)) +
        conj (b (n + 2) * (z₁ ^ (n + 2) - z₂ ^ (n + 2)))‖ ≤
          2 * M * ‖z₁ - z₂‖ * ((n + 2 : ℝ) * r ^ (n + 1)) := fun n ↦ by
      have hpow := norm_pow_sub_pow_le hr_nn (le_max_left _ _) (le_max_right _ _) (n + 2)
      calc
        ‖a (n + 2) * (z₁ ^ (n + 2) - z₂ ^ (n + 2)) +
            conj (b (n + 2) * (z₁ ^ (n + 2) - z₂ ^ (n + 2)))‖
            ≤ (‖a (n + 2)‖ + ‖b (n + 2)‖) * ‖z₁ ^ (n + 2) - z₂ ^ (n + 2)‖ :=
              (norm_add_le _ _).trans_eq (by rw [norm_conj, norm_mul, norm_mul, add_mul])
        _ ≤ (2 * M) * ((↑(n + 2) : ℝ) * r ^ (n + 1) * ‖z₁ - z₂‖) :=
              mul_le_mul (hcoeff_le (n + 2) (by omega)) hpow (norm_nonneg _) (by positivity)
        _ = 2 * M * ‖z₁ - z₂‖ * ((n + 2 : ℝ) * r ^ (n + 1)) := by push_cast; ring
    have htail_norm_le := norm_of_hasSum_le_of_hasSum hdiff_sum hgeom_deriv hterm_le
    rw [show (f z₁ - L z₁) - (f z₂ - L z₂) = -L (z₁ - z₂) by
      rw [hfz]; dsimp only [L]; simp only [mul_sub, map_sub]; ring, norm_neg] at htail_norm_le
    have hδ_pos : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have h1ρ_pos : 0 < 1 - ρ₂ := by linarith
    have hsq_lt : (1 - ρ₂) ^ 2 < (1 - r) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) h1ρ_pos.le two_ne_zero
    have hinv_lt : 1 / (1 - r) ^ 2 - 1 < 1 / (1 - ρ₂) ^ 2 - 1 := by
      linarith [one_div_lt_one_div_of_lt (sq_pos_of_pos h1ρ_pos) hsq_lt]
    have hstrict :
        2 * M * ‖z₁ - z₂‖ * (1 / (1 - r) ^ 2 - 1) < (Real.pi / (4 * M)) * ‖z₁ - z₂‖ :=
      (mul_lt_mul_of_pos_left hinv_lt (by positivity)).trans_eq (by rw [← htail_deriv]; ring)
    linarith [hL_lb (z₁ - z₂)]
  have hsphere : ∀ z ∈ sphere (0 : ℂ) ρ₂, σ₂ ≤ ‖f z - f 0‖ := fun z hz ↦ by
    have hz_norm : ‖z‖ = ρ₂ := mem_sphere_zero_iff_norm.mp hz
    have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz_norm.trans_lt hρ₂_lt1)
    have hgeom_tail : HasSum (fun n : ℕ ↦ 2 * M * ρ₂ ^ (n + 2))
        (2 * M * (1 / (1 - ρ₂) - 1 - ρ₂)) := by
      have h1 : HasSum (fun n : ℕ ↦ ρ₂ ^ 2 * ρ₂ ^ n) (ρ₂ ^ 2 * (1 - ρ₂)⁻¹) :=
        (hasSum_geometric_of_lt_one hρ₂_pos.le hρ₂_lt1).mul_left (ρ₂ ^ 2)
      have h2 : HasSum (fun n : ℕ ↦ ρ₂ ^ (n + 2)) (1 / (1 - ρ₂) - 1 - ρ₂) := by
        convert h1 using 1
        · ext n; ring
        · have hne : 1 - ρ₂ ≠ 0 := by linarith
          field_simp [hne]; ring
      exact h2.mul_left (2 * M)
    have hterm_le : ∀ n : ℕ,
        ‖a (n + 2) * z ^ (n + 2) + conj (b (n + 2) * z ^ (n + 2))‖ ≤
          2 * M * ρ₂ ^ (n + 2) := fun n ↦ by
      refine (norm_add_le _ _).trans ?_
      rw [norm_conj, norm_mul, norm_mul, norm_pow, ← add_mul, hz_norm]
      exact mul_le_mul_of_nonneg_right (hcoeff_le (n + 2) (by omega)) (by positivity)
    have htail_le := norm_of_hasSum_le_of_hasSum (hf_tail z hz_ball) hgeom_tail hterm_le
    have hL_ge : (Real.pi / (4 * M)) * ρ₂ ≤ ‖L z‖ := by simpa [hz_norm] using hL_lb z
    have hL_le : ‖L z‖ ≤ ‖f z‖ + ‖f z - L z‖ := by
      simpa using norm_sub_le (f z) (f z - L z)
    rw [hf0, sub_zero]; linarith [hsphere_id]
  have hcont : ContinuousOn f (closedBall (0 : ℂ) ρ₂) := fun z hz ↦
    (hf z (closedBall_subset_ball hρ₂_lt1 hz)).1.continuousAt.continuousWithinAt
  have hcov := ball_subset_image_ball_of_continuousOn_of_injOn hρ₂_pos hcont hinj hsphere
  have hsch := isSchlichtDisk_of_continuousOn_of_injOn_subdisc hρ₂_pos hρ₂_lt1.le hσ₂_pos hcont
    hinj hsphere
  rw [hf0] at hcov hsch
  exact ⟨hinj, hcov, hsch⟩

/-- **Grigoryan (2006) Landau-type theorem under unit Jacobian and bounded modulus**:
if `f` is harmonic on `Metric.ball 0 1` with `f 0 = 0`, `complexJacobian f 0 = 1`, and
`‖f z‖ < M` for all `z ∈ Metric.ball 0 1`, then `π / 4 ≤ M`, `0 < ρ₂`, `ρ₂ < 1`, `0 < σ₂`,
`f` is injective on `Metric.ball 0 ρ₂` (`ρ₂ = grigoryanBoundedRadius M`), and
`f '' Metric.ball 0 ρ₂` contains the schlicht disk `Metric.ball 0 σ₂`
(`σ₂ = grigoryanBoundedSchlichtRadius M`). -/
theorem injOn_and_isSchlichtDisk_grigoryan_bounded {f : ℂ → ℂ} {M : ℝ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hJ0 : complexJacobian f 0 = 1) (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < M) :
    let ρ₂ : ℝ := 1 - 2 * Real.sqrt 2 * M / Real.sqrt (Real.pi + 8 * M ^ 2)
    let σ₂ : ℝ := Real.pi / (4 * M) + 4 * M - 4 * M * Real.sqrt (1 + Real.pi / (8 * M ^ 2))
    Real.pi / 4 ≤ M ∧ 0 < ρ₂ ∧ ρ₂ < 1 ∧ 0 < σ₂ ∧
      Set.InjOn f (ball (0 : ℂ) ρ₂) ∧ ball (0 : ℂ) σ₂ ⊆ f '' ball (0 : ℂ) ρ₂ ∧
      IsSchlichtDisk f 0 σ₂ := by
  intro ρ₂ σ₂
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hmax0_le : maxDirectionalStretch f 0 ≤ 4 * M / Real.pi := by
    have hcol := norm_planarWirtingerDeriv_add_norm_bar_le_four_mul_div_pi hf
      (fun w hw ↦ (hbound w hw).le) h0_mem
    rw [← maxDirectionalStretch_apply] at hcol; simpa using hcol
  have hprod0 : maxDirectionalStretch f 0 * minDirectionalStretch f 0 = 1 := by
    rw [maxDirectionalStretch_mul_minDirectionalStretch_eq_complexJacobian (by linarith), hJ0]
  have hmax0_ge1 : 1 ≤ maxDirectionalStretch f 0 := by
    have hsq : 1 ≤ maxDirectionalStretch f 0 ^ 2 := by
      nlinarith [minDirectionalStretch_le_maxDirectionalStretch f 0,
        minDirectionalStretch_nonneg f 0]
    nlinarith [maxDirectionalStretch_nonneg f 0]
  have hpi4_le_M : Real.pi / 4 ≤ M := by
    have h1 : 1 ≤ 4 * M / Real.pi := hmax0_ge1.trans hmax0_le
    rw [le_div_iff₀ hpi_pos] at h1; linarith
  have hM_pos : 0 < M := by linarith
  have hlam0_ge : Real.pi / (4 * M) ≤ minDirectionalStretch f 0 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ minDirectionalStretch f 0 * (4 * M / Real.pi) := by
      nlinarith [mul_le_mul_of_nonneg_left hmax0_le (minDirectionalStretch_nonneg f 0)]
    exact (one_mul Real.pi).symm.le.trans ((mul_le_mul_of_nonneg_right h1 hpi_pos.le).trans_eq
      (by rw [mul_assoc, div_mul_cancel₀ _ hpi_pos.ne']))
  obtain ⟨hρ₂_pos, hρ₂_lt1, hσ₂_pos, _, htail_deriv, hsphere_id⟩ :=
    grigoryanBoundedRadius_and_schlichtRadius_identities hM_pos
  obtain ⟨hinj, hcov, hsch⟩ := grigoryan_bounded_core hf hf0 hbound hM_pos hlam0_ge
    hρ₂_pos hρ₂_lt1 hσ₂_pos htail_deriv hsphere_id
  exact ⟨hpi4_le_M, hρ₂_pos, hρ₂_lt1, hσ₂_pos, hinj, hcov, hsch⟩

end GrigoryanBounded

/-! ### Section 4: Wang--Zhong (2026) Quasiregular Estimate (Theorem E and Remark 1.1) -/

section WangZhong

/-- The unique positive root
$\rho_4(M, k) = \frac{1}{1 + M(1 + k / \sqrt{k^2 + 1})}$ of
$1 - \frac{Mr}{1 - r}\big(1 + \frac{k}{\sqrt{k^2 + 1}}\big) = 0$ in Wang--Zhong's (2026)
Landau-type theorem. -/
@[expose] noncomputable def wangZhongRoot (M k : ℝ) : ℝ :=
  1 / (1 + M * (1 + k / Real.sqrt (k ^ 2 + 1)))

/-- Definitional formula for `wangZhongRoot`. -/
lemma wangZhongRoot_def (M k : ℝ) :
    wangZhongRoot M k = 1 / (1 + M * (1 + k / Real.sqrt (k ^ 2 + 1))) := rfl

/-- The schlicht-disk radius
$\sigma_4(M, k) = \rho_4 + M(\rho_4 + \log(1 - \rho_4))(1 + k / \sqrt{k^2 + 1})$ in Wang--Zhong's
(2026) Landau-type theorem. -/
@[expose] noncomputable def wangZhongSchlichtRadius (M k : ℝ) : ℝ :=
  wangZhongRoot M k + M * (wangZhongRoot M k + Real.log (1 - wangZhongRoot M k)) *
    (1 + k / Real.sqrt (k ^ 2 + 1))

/-- Definitional formula for `wangZhongSchlichtRadius`. -/
lemma wangZhongSchlichtRadius_def (M k : ℝ) :
    wangZhongSchlichtRadius M k =
      wangZhongRoot M k + M * (wangZhongRoot M k + Real.log (1 - wangZhongRoot M k)) *
        (1 + k / Real.sqrt (k ^ 2 + 1)) := rfl

/-- Singleton and `IsLeast` characterization of `wangZhongRoot M k` in `(0, 1)` for `0 < M` and
`0 ≤ k`. -/
theorem isLeast_wangZhongRoot {M k : ℝ} (hM : 0 < M) (hk : 0 ≤ k) :
    {r : ℝ | 0 < r ∧ r < 1 ∧ 1 - M * r / (1 - r) * (1 + k / Real.sqrt (k ^ 2 + 1)) = 0} =
        {wangZhongRoot M k} ∧
      IsLeast {r : ℝ | 0 < r ∧ r < 1 ∧
        1 - M * r / (1 - r) * (1 + k / Real.sqrt (k ^ 2 + 1)) = 0} (wangZhongRoot M k) := by
  set α : ℝ := M * (1 + k / Real.sqrt (k ^ 2 + 1))
  have hα_pos : 0 < α := mul_pos hM (by positivity)
  have h1α_pos : 0 < 1 + α := by linarith
  have hset :
      {r : ℝ | 0 < r ∧ r < 1 ∧ 1 - M * r / (1 - r) * (1 + k / Real.sqrt (k ^ 2 + 1)) = 0} =
        {wangZhongRoot M k} := by
    ext r; simp only [Set.mem_ofPred_eq, mem_singleton_iff]; constructor
    · rintro ⟨_, hr1, heq⟩
      have h1r_ne : 1 - r ≠ 0 := by linarith
      have heq' : M * r * (1 + k / Real.sqrt (k ^ 2 + 1)) / (1 - r) = 1 := by
        rw [mul_div_right_comm]; linarith
      have hmul : α * r = 1 - r := by
        have h := (div_eq_iff h1r_ne).mp heq'; dsimp only [α]; linarith
      rw [wangZhongRoot_def, eq_div_iff h1α_pos.ne']; change r * (1 + α) = 1; linarith
    · rintro rfl
      have hr0 : 0 < wangZhongRoot M k := by rw [wangZhongRoot_def]; exact div_pos one_pos h1α_pos
      have hr1 : wangZhongRoot M k < 1 := by rw [wangZhongRoot_def, div_lt_one h1α_pos]; linarith
      refine ⟨hr0, hr1, ?_⟩
      rw [wangZhongRoot_def]
      change 1 - M * (1 / (1 + α)) / (1 - 1 / (1 + α)) * (1 + k / Real.sqrt (k ^ 2 + 1)) = 0
      have hsub : 1 - 1 / (1 + α) = α / (1 + α) := by field_simp [h1α_pos.ne']; ring
      have hrew : M * (1 / (1 + α)) / (α / (1 + α)) * (1 + k / Real.sqrt (k ^ 2 + 1)) =
          α * (1 / (1 + α)) / (α / (1 + α)) := by dsimp only [α]; ring
      rw [hsub, hrew]; field_simp [h1α_pos.ne', hα_pos.ne']; ring
  exact ⟨hset, hset ▸ isLeast_singleton⟩

/-- Singleton and `IsLeast` characterization of `wangZhongRoot M k` on the guarded positive domain
`{r : ℝ | 0 < r ∧ r ≠ 1 ∧ 1 - M * r / (1 - r) * (1 + k / √(k^2 + 1)) = 0}` for `0 < M` and
`0 ≤ k`. -/
theorem isLeast_wangZhongRoot_ne_one {M k : ℝ} (hM : 0 < M) (hk : 0 ≤ k) :
    {r : ℝ | 0 < r ∧ r ≠ 1 ∧ 1 - M * r / (1 - r) * (1 + k / Real.sqrt (k ^ 2 + 1)) = 0} =
        {wangZhongRoot M k} ∧
      IsLeast {r : ℝ | 0 < r ∧ r ≠ 1 ∧
        1 - M * r / (1 - r) * (1 + k / Real.sqrt (k ^ 2 + 1)) = 0} (wangZhongRoot M k) := by
  obtain ⟨hset_lt, _⟩ := isLeast_wangZhongRoot hM hk
  have hset :
      {r : ℝ | 0 < r ∧ r ≠ 1 ∧ 1 - M * r / (1 - r) * (1 + k / Real.sqrt (k ^ 2 + 1)) = 0} =
        {wangZhongRoot M k} := by
    rw [← hset_lt]; ext r; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hr0, hr_ne, heq⟩ ↦ ⟨hr0, ?_, heq⟩,
      fun ⟨hr0, hr_lt, heq⟩ ↦ ⟨hr0, hr_lt.ne, heq⟩⟩
    have h1r_ne : 1 - r ≠ 0 := sub_ne_zero.mpr hr_ne.symm
    have hpos_num : 0 < M * r * (1 + k / Real.sqrt (k ^ 2 + 1)) := by positivity
    have hdiv1 : M * r * (1 + k / Real.sqrt (k ^ 2 + 1)) / (1 - r) = 1 := by
      rw [mul_div_right_comm]; linarith
    linarith [(div_eq_iff h1r_ne).mp hdiv1]
  exact ⟨hset, hset ▸ isLeast_singleton⟩

/-- **Wang--Zhong (2026) Landau-type theorem (general holomorphic-decomposition form)**:
if `h` and `g` are holomorphic on `Metric.ball 0 1`, `f = h + conj g` on `Metric.ball 0 1` with
`f 0 = 0`, `k ∈ Set.Ico 0 1`, `‖deriv g z‖ ≤ k * ‖deriv h z‖`, `maxDirectionalStretch f z ≤ M` on
`Metric.ball 0 1`, and `|minDirectionalStretch f 0| = 1`, then `1 ≤ M`, `0 < complexJacobian f 0`,
`0 < wangZhongSchlichtRadius M k`, `f` is injective on `Metric.ball 0 (wangZhongRoot M k)`, and
`f '' Metric.ball 0 (wangZhongRoot M k)` contains the schlicht disk
`Metric.ball 0 (wangZhongSchlichtRadius M k)`. -/
theorem injOn_and_isSchlichtDisk_wangZhong
    {f h g : ℂ → ℂ} {M k : ℝ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) (hf0 : f 0 = 0)
    (hk : k ∈ Ico (0 : ℝ) 1) (hdil : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ M)
    (hlam0 : |minDirectionalStretch f 0| = 1) :
    1 ≤ M ∧ 0 < complexJacobian f 0 ∧ 0 < wangZhongSchlichtRadius M k ∧
      Set.InjOn f (ball (0 : ℂ) (wangZhongRoot M k)) ∧
      ball (0 : ℂ) (wangZhongSchlichtRadius M k) ⊆ f '' ball (0 : ℂ) (wangZhongRoot M k) ∧
      IsSchlichtDisk f 0 (wangZhongSchlichtRadius M k) := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hh_an : AnalyticOnNhd ℂ h (ball 0 1) := hh.analyticOnNhd isOpen_ball
  have hg_an : AnalyticOnNhd ℂ g (ball 0 1) := hg.analyticOnNhd isOpen_ball
  have hf_harm : HarmonicOnNhd f (ball (0 : ℂ) 1) := fun z hz ↦
    (harmonicAt_congr_nhds (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz)
      fun w hw ↦ (hfg w hw).symm)).mp (harmonicOnNhd_add_conj_of_analyticOnNhd hh_an hg_an z hz)
  have hlam0_eq1 : minDirectionalStretch f 0 = 1 := by
    rwa [abs_of_nonneg (minDirectionalStretch_nonneg f 0)] at hlam0
  have hmin0_decomp : |‖deriv h 0‖ - ‖deriv g 0‖| = 1 := by
    rwa [← minDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hh hg hfg h0_mem]
  have hdil0 : ‖deriv g 0‖ ≤ k * ‖deriv h 0‖ := hdil 0 h0_mem
  have hdh0_pos : 0 < ‖deriv h 0‖ := by
    by_contra hle
    have hdh0_zero : ‖deriv h 0‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    have hdg0_zero : ‖deriv g 0‖ = 0 :=
      le_antisymm (by rw [hdh0_zero, mul_zero] at hdil0; exact hdil0) (norm_nonneg _)
    rw [hdh0_zero, hdg0_zero, sub_self, abs_zero] at hmin0_decomp; norm_num at hmin0_decomp
  have hdg_lt_dh : ‖deriv g 0‖ < ‖deriv h 0‖ :=
    hdil0.trans_lt ((mul_lt_mul_of_pos_right hk.2 hdh0_pos).trans_eq (one_mul _))
  have hJ0_pos : 0 < complexJacobian f 0 := by
    rw [complexJacobian_pos_iff_norm_lt,
      planarWirtingerDeriv_eq_of_eqOn_add_conj isOpen_ball hh hg hfg h0_mem,
      planarWirtingerDerivBar_eq_of_eqOn_add_conj isOpen_ball hh hg hfg h0_mem, norm_conj]
    exact hdg_lt_dh
  have hM1 : 1 ≤ M := by
    have hsub1 : ‖deriv h 0‖ - ‖deriv g 0‖ = 1 := by
      rwa [abs_of_pos (sub_pos.mpr hdg_lt_dh)] at hmin0_decomp
    have hmax0 := hbound 0 h0_mem
    rw [maxDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hh hg hfg h0_mem] at hmax0
    linarith [norm_nonneg (deriv g 0)]
  set α : ℝ := M * (1 + k / Real.sqrt (k ^ 2 + 1))
  have hMα : M ≤ α := by
    dsimp only [α]; nlinarith [div_nonneg hk.1 (Real.sqrt_nonneg (k ^ 2 + 1))]
  obtain ⟨_, hσ_pos, hinj, hcov, hsch⟩ :=
    injOn_and_isSchlichtDisk_of_stretch_le_majorant hM1 hMα hf_harm hf0 hlam0_eq1 hbound
  have hroot_eq : 1 / (1 + α) = wangZhongRoot M k := (wangZhongRoot_def M k).symm
  have hσ_eq : 1 / (1 + α) + α * (1 / (1 + α) + Real.log (1 - 1 / (1 + α))) =
      wangZhongSchlichtRadius M k := by
    rw [hroot_eq, wangZhongSchlichtRadius_def]; dsimp only [α]; ring
  rw [hσ_eq] at hσ_pos hcov hsch
  rw [hroot_eq] at hinj hcov
  exact ⟨hM1, hJ0_pos, hσ_pos, hinj, hcov, hsch⟩

private lemma differentiableOn_and_zero_of_hasSum_succ {h : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a (n + 1) * z ^ (n + 1)) (h z)) :
    DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧ h 0 = 0 := by
  let c : ℕ → ℂ := fun k ↦ if k = 0 then 0 else a k
  have hc_sum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ c k * z ^ k) (h z) := fun z hz ↦ by
    refine (hasSum_nat_add_iff' 1).mp ?_
    rw [Finset.sum_range_one]; simpa [c] using ha z hz
  have hh0 : h 0 = 0 :=
    (ha 0 (mem_ball_self zero_lt_one)).unique (by simp)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine le_of_forall_lt fun r hr ↦ ?_
    lift r to ℝ≥0 using hr.ne_top
    have hr_lt1 : (r : ℝ) < 1 := by exact_mod_cast hr
    let s : ℝ≥0 := ⟨((r : ℝ) + 1) / 2, by positivity⟩
    have hs_gt : (r : ℝ≥0∞) < (s : ℝ≥0∞) := by
      exact_mod_cast (show (r : ℝ) < ((r : ℝ) + 1) / 2 by linarith)
    have hs_lt1 : (s : ℝ) < 1 := by change ((r : ℝ) + 1) / 2 < 1; linarith
    have hs_mem : ((s : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg s.coe_nonneg]; exact hs_lt1
    refine hs_gt.trans_le (p.le_radius_of_summable_norm ?_)
    convert (hc_sum _ hs_mem).summable.norm using 1
    ext k; simp [p]
  have han_sum := (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).analyticOnNhd
  have hsub : ball (0 : ℂ) 1 ⊆ Metric.eball (0 : ℂ) p.radius := fun z hz ↦ by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_one.mpr (mem_ball_zero_iff.mp hz)).trans_le hrad
  have heq_on : EqOn h p.sum (ball (0 : ℂ) 1) := fun z hz ↦ by
    have h1 : p.sum z = ∑' k : ℕ, c k * z ^ k :=
      tsum_congr fun k ↦ by simpa [p] using FormalMultilinearSeries.ofScalars_apply_eq c z k
    rw [h1, (hc_sum z hz).tsum_eq]
  exact ⟨(han_sum.differentiableOn.mono hsub).congr heq_on, hh0⟩

/-- **Wang--Zhong (2026) Landau-type theorem (Maclaurin series formulation)**:
exact power-series statement matching $h(z) = \sum_{n=1}^\infty a_n z^n$ and
$g(z) = \sum_{n=1}^\infty b_n z^n$ on `Metric.ball 0 1`. -/
theorem injOn_and_isSchlichtDisk_wangZhong_of_hasSum
    {f h g : ℂ → ℂ} {a b : ℕ → ℂ} {M k : ℝ}
    (ha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a (n + 1) * z ^ (n + 1)) (h z))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ b (n + 1) * z ^ (n + 1)) (g z))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hk : k ∈ Ico (0 : ℝ) 1)
    (hdil : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ M)
    (hlam0 : |minDirectionalStretch f 0| = 1) :
    1 ≤ M ∧ 0 < complexJacobian f 0 ∧ 0 < wangZhongSchlichtRadius M k ∧
      Set.InjOn f (ball (0 : ℂ) (wangZhongRoot M k)) ∧
      ball (0 : ℂ) (wangZhongSchlichtRadius M k) ⊆ f '' ball (0 : ℂ) (wangZhongRoot M k) ∧
      IsSchlichtDisk f 0 (wangZhongSchlichtRadius M k) := by
  obtain ⟨hh, hh0⟩ := differentiableOn_and_zero_of_hasSum_succ ha
  obtain ⟨hg, hg0⟩ := differentiableOn_and_zero_of_hasSum_succ hb
  have hf0 : f 0 = 0 := by rw [hfg 0 (mem_ball_self zero_lt_one), hh0, hg0, map_zero, add_zero]
  exact injOn_and_isSchlichtDisk_wangZhong hh hg hfg hf0 hk hdil hbound hlam0

/-- **Sharpness comparison with Wang--Zhong's univalence radius**:
1. For `0 < M` and `k ∈ Set.Ico 0 1`, `wangZhongRoot M k < 1 / M`.
2. Under `HarmonicOnNhd f (ball 0 1)`, `f 0 = 0`, `minDirectionalStretch f 0 = 1`, and
   `maxDirectionalStretch f z ≤ M` on `Metric.ball 0 1`, `1 ≤ M` and `f` is injective on the
   strictly larger disk `Metric.ball 0 (1 / M)`.
3. For `1 < M`, the univalence radius `1 / M` under `maxDirectionalStretch · ≤ M` (even with
   `g = 0`, so `‖deriv g z‖ ≤ k * ‖deriv h z‖` for every `k ≥ 0`) is sharp, witnessed by
   `boundedStretchExtremal M`. -/
theorem wangZhongRoot_lt_inv_and_sharp :
    (∀ {M k : ℝ}, 0 < M → k ∈ Ico (0 : ℝ) 1 → wangZhongRoot M k < 1 / M) ∧
      (∀ {f : ℂ → ℂ} {M : ℝ},
        HarmonicOnNhd f (ball (0 : ℂ) 1) → f 0 = 0 → minDirectionalStretch f 0 = 1 →
        (∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ M) →
        1 ≤ M ∧ Set.InjOn f (ball (0 : ℂ) (1 / M))) ∧
      (∀ {M r : ℝ}, 1 < M → 1 / M < r →
        HarmonicOnNhd (boundedStretchExtremal M) (ball (0 : ℂ) 1) ∧
          boundedStretchExtremal M 0 = 0 ∧
          minDirectionalStretch (boundedStretchExtremal M) 0 = 1 ∧
          (∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch (boundedStretchExtremal M) z < M) ∧
          ¬ Set.InjOn (boundedStretchExtremal M) (ball (0 : ℂ) r)) := by
  refine ⟨fun {M k} hM hk ↦ ?_, fun {f M} hf hf0 hlam0 hbound ↦ ?_, fun {M r} hM hr ↦ ?_⟩
  · rw [wangZhongRoot_def]
    exact one_div_lt_one_div_of_lt hM
      (by nlinarith [div_nonneg hk.1 (Real.sqrt_nonneg (k ^ 2 + 1))])
  · have hM1 : 1 ≤ M := by
      linarith [hbound 0 (mem_ball_self zero_lt_one),
        minDirectionalStretch_le_maxDirectionalStretch f 0]
    refine ⟨hM1, ?_⟩
    rcases hM1.eq_or_lt with rfl | hM_gt
    · rw [div_one]
      exact (injOn_and_isSchlichtDisk_of_maxDirectionalStretch_le_one hf hf0 hlam0 hbound).1
    · exact injOn_ball_inv_of_maxDirectionalStretch_le hM_gt hf hlam0 hbound
  · exact ⟨harmonicOnNhd_boundedStretchExtremal hM, boundedStretchExtremal_zero M,
      minDirectionalStretch_boundedStretchExtremal_zero hM,
      fun z hz ↦ maxDirectionalStretch_boundedStretchExtremal_lt hM hz,
      not_injOn_ball_boundedStretchExtremal_of_gt hM hr⟩

/-- Properties and bounded-stretch refutation for the classical Landau rational function
`Complex.classicalLandauExtremal M` ($f_0(z) = Mz(1 - Mz)/(M - z)$): for `1 < M`, it is holomorphic
and harmonic on `Metric.ball 0 1` with `f_0(0) = 0`, `deriv f_0 0 = 1`,
`minDirectionalStretch f_0 0 = 1`, and `‖f_0(z)‖ < M` on `Metric.ball 0 1`, yet
`classicalLandauRadius M < 1 / M`, `f_0` is not injective on `Metric.ball 0 (1 / M)`, and its
maximal directional stretch exceeds `M` somewhere on `Metric.ball 0 1`. -/
theorem classicalLandauExtremal_not_injOn_inv {M : ℝ} (hM : 1 < M) :
    DifferentiableOn ℂ (classicalLandauExtremal M) (ball (0 : ℂ) 1) ∧
      HarmonicOnNhd (classicalLandauExtremal M) (ball (0 : ℂ) 1) ∧
      classicalLandauExtremal M 0 = 0 ∧ deriv (classicalLandauExtremal M) 0 = 1 ∧
      minDirectionalStretch (classicalLandauExtremal M) 0 = 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖classicalLandauExtremal M z‖ < M) ∧
      classicalLandauRadius M < 1 / M ∧
      ¬ Set.InjOn (classicalLandauExtremal M) (ball (0 : ℂ) (1 / M)) ∧
      (∃ z ∈ ball (0 : ℂ) 1, M < maxDirectionalStretch (classicalLandauExtremal M) z) := by
  have hsqrt_pos : 0 < Real.sqrt (M ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hrad_lt : classicalLandauRadius M < 1 / M := by
    rw [classicalLandauRadius_def]; exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hdiff : DifferentiableOn ℂ (classicalLandauExtremal M) (ball (0 : ℂ) 1) :=
    differentiableOn_classicalLandauExtremal hM
  have han : AnalyticOnNhd ℂ (classicalLandauExtremal M) (ball (0 : ℂ) 1) :=
    hdiff.analyticOnNhd isOpen_ball
  have hharm : HarmonicOnNhd (classicalLandauExtremal M) (ball (0 : ℂ) 1) := by
    simpa only [map_zero, add_zero] using
      harmonicOnNhd_add_conj_of_analyticOnNhd han (analyticOnNhd_const (v := (0 : ℂ)))
  have hmin0 : minDirectionalStretch (classicalLandauExtremal M) 0 = 1 := by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    rw [minDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hdiff
        (differentiableOn_const (0 : ℂ)) (fun z _ ↦ by simp only [map_zero, add_zero]) h0,
      deriv_classicalLandauExtremal_zero hM, deriv_const]
    norm_num
  have hnot_inj : ¬ Set.InjOn (classicalLandauExtremal M) (ball (0 : ℂ) (1 / M)) :=
    not_injOn_ball_classicalLandauExtremal_of_gt hM hrad_lt
  have hex_gt : ∃ z ∈ ball (0 : ℂ) 1, M < maxDirectionalStretch (classicalLandauExtremal M) z := by
    by_contra! hle
    exact hnot_inj (injOn_ball_inv_of_maxDirectionalStretch_le hM hharm hmin0 hle)
  exact ⟨hdiff, hharm, classicalLandauExtremal_zero M, deriv_classicalLandauExtremal_zero hM,
    hmin0, fun _ hz ↦ norm_classicalLandauExtremal_lt hM hz, hrad_lt, hnot_inj, hex_gt⟩

end WangZhong

/-! ### Section 5: Liu--Xu (2024) Quasiregular Bounded-Analytic-Part Estimate (Theorem F) -/

section LiuXu

/-- Univalence radius $\rho_5(K, M) = \frac{K + 1}{8 K M}$ in Liu--Xu's (2024) Landau-type theorem
for $K$-quasiregular harmonic mappings with $|h(z)| \le M$. -/
@[expose] noncomputable def liuXuRadius (K M : ℝ) : ℝ := (K + 1) / (8 * K * M)

/-- Definitional formula for `liuXuRadius`. -/
lemma liuXuRadius_def (K M : ℝ) : liuXuRadius K M = (K + 1) / (8 * K * M) := rfl

/-- Schlicht-disk radius
$\sigma_5(K, M) = \frac{2KM}{K+1}\left\{1 + \left(\left(\frac{4KM}{K+1}\right)^2 - 1\right)
\log\!\left(1 - \frac{(K+1)^2}{16 K^2 M^2}\right)\right\}$ in Liu--Xu's (2024) Landau-type
theorem. -/
@[expose] noncomputable def liuXuSchlichtRadius (K M : ℝ) : ℝ :=
  (2 * K * M / (K + 1)) *
    (1 + ((4 * K * M / (K + 1)) ^ 2 - 1) * Real.log (1 - (K + 1) ^ 2 / (16 * K ^ 2 * M ^ 2)))

/-- Definitional formula for `liuXuSchlichtRadius`. -/
lemma liuXuSchlichtRadius_def (K M : ℝ) :
    liuXuSchlichtRadius K M =
      (2 * K * M / (K + 1)) * (1 + ((4 * K * M / (K + 1)) ^ 2 - 1) *
        Real.log (1 - (K + 1) ^ 2 / (16 * K ^ 2 * M ^ 2))) := rfl

/-- Exact algebraic identity expressing `liuXuSchlichtRadius K M` as half of
`boundedStretchSchlichtRadius (4 * K * M / (K + 1))`. -/
theorem liuXuSchlichtRadius_eq_half_boundedStretchSchlichtRadius (K M : ℝ) :
    liuXuSchlichtRadius K M = boundedStretchSchlichtRadius (4 * K * M / (K + 1)) / 2 := by
  rw [liuXuSchlichtRadius_def, boundedStretchSchlichtRadius_eq_mul,
    show 1 / (4 * K * M / (K + 1)) ^ 2 = (K + 1) ^ 2 / (16 * K ^ 2 * M ^ 2) by
      rw [div_pow, one_div_div]; ring_nf]
  ring

/-- **Liu--Xu (2024) Landau-type theorem for `K`-quasiregular harmonic mappings with bounded
analytic part**: if `f` is `K`-quasiregular harmonic on `Metric.ball 0 1` with `f 0 = 0`,
`minDirectionalStretch f 0 = 1`, `f = h + conj g` on `Metric.ball 0 1` where `h, g` are
holomorphic on `Metric.ball 0 1`, and `‖h z‖ ≤ M` on `Metric.ball 0 1`, then `1 ≤ M`,
`0 < liuXuRadius K M`, `0 < liuXuSchlichtRadius K M`, `f` is injective on
`Metric.ball 0 (liuXuRadius K M)`, and `f '' Metric.ball 0 (liuXuRadius K M)` contains the
schlicht disk `Metric.ball 0 (liuXuSchlichtRadius K M)`. -/
theorem injOn_and_isSchlichtDisk_liuXu
    {K M : ℝ} {f h g : ℂ → ℂ}
    (hqr : IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ M) :
    1 ≤ M ∧ 0 < liuXuRadius K M ∧ 0 < liuXuSchlichtRadius K M ∧
      Set.InjOn f (ball (0 : ℂ) (liuXuRadius K M)) ∧
      ball (0 : ℂ) (liuXuSchlichtRadius K M) ⊆ f '' ball (0 : ℂ) (liuXuRadius K M) ∧
      IsSchlichtDisk f 0 (liuXuSchlichtRadius K M) := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hK1 : 1 ≤ K := hqr.1
  have hK_pos : 0 < K := by linarith
  have hK1_pos : 0 < K + 1 := by linarith
  have hM1 : 1 ≤ M := by
    have hlam_le := minDirectionalStretch_le_norm_planarWirtingerDeriv hqr.2.1 h0_mem
    rw [hlam0, planarWirtingerDeriv_eq_of_eqOn_add_conj isOpen_ball hh hg hfg h0_mem] at hlam_le
    have hdh0 := norm_deriv_le_div_one_sub_norm_sq_of_norm_le hh hbound h0_mem
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      div_one] at hdh0
    exact hlam_le.trans hdh0
  have hM_pos : 0 < M := by linarith
  set M_P : ℝ := 4 * K * M / (K + 1)
  have hMP_gt1 : 1 < M_P := by dsimp only [M_P]; rw [one_lt_div hK1_pos]; nlinarith
  have hMP_pos : 0 < M_P := by linarith
  have hρ_pos : 0 < liuXuRadius K M := by rw [liuXuRadius_def]; positivity
  have h2ρ_eq : 2 * liuXuRadius K M = 1 / M_P := by
    rw [liuXuRadius_def]; dsimp only [M_P]; field_simp [hK_pos.ne', hM_pos.ne', hK1_pos.ne']; ring
  have hσ_eq : liuXuSchlichtRadius K M = boundedStretchSchlichtRadius M_P / 2 :=
    liuXuSchlichtRadius_eq_half_boundedStretchSchlichtRadius K M
  have hσ_pos : 0 < liuXuSchlichtRadius K M := by
    rw [hσ_eq]; exact half_pos (boundedStretchSchlichtRadius_pos hMP_gt1)
  have hP_bound : ∀ w ∈ ball (0 : ℂ) 1, maxDirectionalStretch f (w / (2 : ℂ)) ≤ M_P :=
    fun w hw ↦ by
      have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have hw2_norm : ‖w / (2 : ℂ)‖ = ‖w‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
      have hw2_mem : w / (2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hw2_norm]; linarith
      have h1_sub : 1 / 2 ≤ 1 - ‖w / (2 : ℂ)‖ ^ 2 := by
        rw [hw2_norm]; nlinarith [norm_nonneg w]
      have hstretch := maxDirectionalStretch_le_of_isQuasiregularHarmonicOn_add_conj isOpen_ball
        hqr hh hg hfg hw2_mem
      have hdh := (norm_deriv_le_div_one_sub_norm_sq_of_norm_le hh hbound hw2_mem).trans
        (div_le_div_of_nonneg_left hM_pos.le (by norm_num) h1_sub)
      have hdh_two : ‖deriv h (w / (2 : ℂ))‖ ≤ 2 * M := by linarith
      exact (hstretch.trans (mul_le_mul_of_nonneg_left hdh_two (by positivity))).trans_eq
        (by dsimp only [M_P]; ring)
  have h2σ_le : 2 * liuXuSchlichtRadius K M ≤
      boundedStretchSphereLowerBound M_P (2 * liuXuRadius K M) := by
    rw [h2ρ_eq, boundedStretchSphereLowerBound_inv_eq hMP_pos.ne', hσ_eq]; linarith
  obtain ⟨hinj, hcov, hsch⟩ := injOn_and_isSchlichtDisk_of_rescaled_subdisc (C := 2)
    (by norm_num) hMP_gt1 hρ_pos h2ρ_eq.le hσ_pos h2σ_le hqr.2.2.1 hf0 hlam0
    (fun w hw ↦ by simpa using hP_bound w hw)
  exact ⟨hM1, hρ_pos, hσ_pos, hinj, hcov, hsch⟩

end LiuXu

/-! ### Section 6: Joint Concrete Non-Vacuity Witnesses -/

section NonVacuity

private lemma affine_harmonic_stretches {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    let f : ℂ → ℂ := fun z ↦ (α : ℂ) * z + conj ((β : ℂ) * z)
    HarmonicOnNhd f (ball (0 : ℂ) 1) ∧ (∀ z : ℂ, planarWirtingerDeriv f z = (α : ℂ)) ∧
      (∀ z : ℂ, planarWirtingerDerivBar f z = (β : ℂ)) ∧
      (∀ z : ℂ, complexJacobian f z = α ^ 2 - β ^ 2) ∧
      (∀ z : ℂ, maxDirectionalStretch f z = α + β) ∧
      (∀ z : ℂ, minDirectionalStretch f z = |α - β|) := by
  intro f
  have hharm : HarmonicOnNhd f (ball (0 : ℂ) 1) :=
    harmonicOnNhd_add_conj_of_analyticOnNhd (analyticOnNhd_const.mul analyticOnNhd_id)
      (analyticOnNhd_const.mul analyticOnNhd_id)
  have hd_lin : ∀ (c : ℂ) (z : ℂ), deriv (fun w : ℂ ↦ c * w) z = c := fun c z ↦ by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul c).deriv
  have hdz : ∀ z : ℂ, planarWirtingerDeriv f z = (α : ℂ) := fun z ↦ by
    rw [planarWirtingerDeriv_add_conj (differentiableAt_fun_id.const_mul _)
      (differentiableAt_fun_id.const_mul _), hd_lin]
  have hdzb : ∀ z : ℂ, planarWirtingerDerivBar f z = (β : ℂ) := fun z ↦ by
    rw [planarWirtingerDerivBar_add_conj (differentiableAt_fun_id.const_mul _)
      (differentiableAt_fun_id.const_mul _), hd_lin, conj_ofReal]
  refine ⟨hharm, hdz, hdzb, ?_, ?_, ?_⟩ <;> intro z
  · rw [complexJacobian_apply, hdz, hdzb, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
  · rw [maxDirectionalStretch_apply, hdz, hdzb, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
  · rw [minDirectionalStretch_apply, hdz, hdzb, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]

/-- Joint non-vacuity witness instantiating all six prior Landau-type theorems on genuine
non-holomorphic harmonic mappings on `Metric.ball 0 1`:
* `fA(z) = z + (1 / 2) conj(z ^ 2)` (`M = 2`, `∂_{\bar z} fA(1 / 2) ≠ 0`);
* `fC(z) = (5 / 4) z + conj((3 / 4) z)` (`J_{fC}(0) = 1`, `M = 2`, `∂_{\bar z} fC(0) ≠ 0`);
* `fQR(z) = (4 / 3) z + conj((1 / 3) z)` (`K = 2`, `M_h = 4 / 3`, `Λ = 5 / 3`, `k = 1 / 4`,
  `∂_{\bar z} fQR(0) ≠ 0`). -/
theorem nonvacuity_prior_estimates :
    let fA : ℂ → ℂ := fun z ↦ z + (1 / 2 : ℂ) * conj (z ^ 2)
    let fC : ℂ → ℂ := fun z ↦ (((5 / 4 : ℝ) : ℂ) * z + conj (((3 / 4 : ℝ) : ℂ) * z))
    let fQR : ℂ → ℂ := fun z ↦ (((4 / 3 : ℝ) : ℂ) * z + conj (((1 / 3 : ℝ) : ℂ) * z))
    (planarWirtingerDerivBar fA (1 / 2 : ℂ) ≠ 0 ∧
      IsSchlichtDisk fA 0 (Real.pi ^ 2 / (64 * chenGauthierMin))) ∧
    (planarWirtingerDerivBar fC 0 ≠ 0 ∧ IsSchlichtDisk fC 0 (grigoryanBoundedSchlichtRadius 2)) ∧
    (planarWirtingerDerivBar fQR 0 ≠ 0 ∧
      IsSchlichtDisk fQR 0 (Real.pi / (8 * (1 + 5 / 3))) ∧
      IsSchlichtDisk fQR 0 (1 - (5 / 3 : ℝ) * Real.log (1 + 1 / (5 / 3 : ℝ))) ∧
      IsSchlichtDisk fQR 0 (wangZhongSchlichtRadius (5 / 3) (1 / 4)) ∧
      IsSchlichtDisk fQR 0 (liuXuSchlichtRadius 2 (4 / 3))) := by
  intro fA fC fQR
  have hA : planarWirtingerDerivBar fA (1 / 2 : ℂ) ≠ 0 ∧
      IsSchlichtDisk fA 0 (Real.pi ^ 2 / (64 * chenGauthierMin)) := by
    let g1 : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * z ^ 2
    have hg1_an : AnalyticOnNhd ℂ g1 (ball (0 : ℂ) 1) :=
      analyticOnNhd_const.mul (analyticOnNhd_id.pow 2)
    have hfA_eq : ∀ z : ℂ, fA z = z + conj (g1 z) := fun z ↦ by
      dsimp only [fA, g1]; rw [map_mul, map_div₀, map_one, map_ofNat]
    have hfA_harm : HarmonicOnNhd fA (ball (0 : ℂ) 1) := by
      simpa only [← hfA_eq] using
        harmonicOnNhd_add_conj_of_analyticOnNhd (analyticOnNhd_id (s := ball (0 : ℂ) 1)) hg1_an
    have hdg1 : ∀ z : ℂ, deriv g1 z = z := fun z ↦ by
      have hd : HasDerivAt g1 ((1 / 2 : ℂ) * (2 * z ^ 1)) z :=
        (hasDerivAt_pow 2 z).const_mul (1 / 2 : ℂ)
      rw [hd.deriv]; ring
    have hg1_diff : ∀ z : ℂ, DifferentiableAt ℂ g1 z :=
      fun _ ↦ (differentiableAt_fun_id.pow 2).const_mul (1 / 2 : ℂ)
    have hbar_eq : ∀ z : ℂ, planarWirtingerDerivBar fA z = conj z := fun z ↦ by
      have hp := planarWirtingerDerivBar_add_conj differentiableAt_fun_id (hg1_diff z)
      simpa only [← hfA_eq, hdg1] using hp
    have hz0 : planarWirtingerDeriv fA 0 = 1 := by
      have hp := planarWirtingerDeriv_add_conj differentiableAt_fun_id (hg1_diff 0)
      simpa only [← hfA_eq, deriv_id''] using hp
    have hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖fA z‖ < 2 := fun z hz ↦ by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, norm_conj, norm_pow]; norm_num; nlinarith [norm_nonneg z]
    obtain ⟨_, hσ_eq, _, _, hsch⟩ := injOn_and_isSchlichtDisk_chenGauthier_bounded hfA_harm
      (by dsimp only [fA]; simp) (by rw [hbar_eq]; simp) hz0 hbound
    rw [hσ_eq, show (32 : ℝ) * chenGauthierMin * 2 = 64 * chenGauthierMin by ring] at hsch
    exact ⟨by rw [hbar_eq]; norm_num, hsch⟩
  have hC : planarWirtingerDerivBar fC 0 ≠ 0 ∧
      IsSchlichtDisk fC 0 (grigoryanBoundedSchlichtRadius 2) := by
    obtain ⟨hharm, _, hdzb, hJ, _, _⟩ := affine_harmonic_stretches (α := 5 / 4) (β := 3 / 4)
      (by norm_num) (by norm_num)
    have hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖fC z‖ < 2 := fun z hz ↦ by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_conj, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
      norm_num; linarith
    obtain ⟨_, _, _, _, _, _, hsch⟩ := injOn_and_isSchlichtDisk_grigoryan_bounded hharm
      (by simp) (by rw [hJ]; norm_num) hbound
    exact ⟨by rw [hdzb]; norm_num, hsch⟩
  have hQR : planarWirtingerDerivBar fQR 0 ≠ 0 ∧
      IsSchlichtDisk fQR 0 (Real.pi / (8 * (1 + 5 / 3))) ∧
      IsSchlichtDisk fQR 0 (1 - (5 / 3 : ℝ) * Real.log (1 + 1 / (5 / 3 : ℝ))) ∧
      IsSchlichtDisk fQR 0 (wangZhongSchlichtRadius (5 / 3) (1 / 4)) ∧
      IsSchlichtDisk fQR 0 (liuXuSchlichtRadius 2 (4 / 3)) := by
    obtain ⟨hharm, hdz, hdzb, _, hmax, hmin⟩ := affine_harmonic_stretches (α := 4 / 3) (β := 1 / 3)
      (by norm_num) (by norm_num)
    have hmax' : ∀ z : ℂ, maxDirectionalStretch fQR z = 5 / 3 := fun z ↦ by rw [hmax]; norm_num
    have hmin' : ∀ z : ℂ, minDirectionalStretch fQR z = 1 := fun z ↦ by rw [hmin]; norm_num
    have hqr : IsQuasiregularHarmonicOn 2 fQR (ball (0 : ℂ) 1) :=
      ⟨by norm_num, fun z _ ↦ by rw [hdz, hdzb]; norm_num, hharm,
        fun z _ ↦ by rw [hmax', hmin']; norm_num⟩
    obtain ⟨_, hσ1_eq, _, _, _, _, hschB⟩ :=
      injOn_and_isSchlichtDisk_chenGauthier_stretch hharm (by simp) (hmin' 0)
        (fun z _ ↦ (hmax' z).le)
    rw [hσ1_eq] at hschB
    obtain ⟨_, _, _, _, hschD⟩ :=
      injOn_and_isSchlichtDisk_grigoryan_stretch hharm (by simp) (hmin' 0)
        (fun z _ ↦ (hmax' z).le)
    let h3 : ℂ → ℂ := fun z ↦ ((4 / 3 : ℝ) : ℂ) * z
    let g3 : ℂ → ℂ := fun z ↦ ((1 / 3 : ℝ) : ℂ) * z
    have hdh3 : ∀ z : ℂ, deriv h3 z = ((4 / 3 : ℝ) : ℂ) := fun z ↦ by
      simpa only [mul_one] using ((hasDerivAt_id' z).const_mul ((4 / 3 : ℝ) : ℂ)).deriv
    have hdg3 : ∀ z : ℂ, deriv g3 z = ((1 / 3 : ℝ) : ℂ) := fun z ↦ by
      simpa only [mul_one] using ((hasDerivAt_id' z).const_mul ((1 / 3 : ℝ) : ℂ)).deriv
    let a : ℕ → ℂ := fun n ↦ if n = 1 then ((4 / 3 : ℝ) : ℂ) else 0
    let b : ℕ → ℂ := fun n ↦ if n = 1 then ((1 / 3 : ℝ) : ℂ) else 0
    have ha_sum : ∀ z ∈ ball (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ a (n + 1) * z ^ (n + 1)) (h3 z) := fun z _ ↦
      (hasSum_ite_eq (0 : ℕ) (((4 / 3 : ℝ) : ℂ) * z)).congr_fun fun n ↦ by
        rcases n with _ | n <;> simp [a]
    have hb_sum : ∀ z ∈ ball (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ b (n + 1) * z ^ (n + 1)) (g3 z) := fun z _ ↦
      (hasSum_ite_eq (0 : ℕ) (((1 / 3 : ℝ) : ℂ) * z)).congr_fun fun n ↦ by
        rcases n with _ | n <;> simp [b]
    obtain ⟨_, _, _, _, _, hschE⟩ := injOn_and_isSchlichtDisk_wangZhong_of_hasSum ha_sum hb_sum
      (fun _ _ ↦ rfl) (k := 1 / 4) ⟨by norm_num, by norm_num⟩
      (fun z _ ↦ by rw [hdh3, hdg3, Complex.norm_real, Complex.norm_real]; norm_num)
      (fun z _ ↦ (hmax' z).le) (by rw [hmin' 0]; norm_num)
    obtain ⟨_, _, _, _, _, hschF⟩ := injOn_and_isSchlichtDisk_liuXu hqr
      (by dsimp only [fQR]; simp) (hmin' 0) (differentiableOn_id.const_mul _)
      (differentiableOn_id.const_mul _) (fun _ _ ↦ rfl) (fun z hz ↦ by
        have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
        change ‖((4 / 3 : ℝ) : ℂ) * z‖ ≤ 4 / 3
        rw [norm_mul, Complex.norm_real]; norm_num; linarith)
    exact ⟨by rw [hdzb]; norm_num, hschB, hschD, hschE, hschF⟩
  exact ⟨hA, hC, hQR⟩

end NonVacuity

end Papers.arxiv_2607_04377
